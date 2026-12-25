-- Self-contained Peanis certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace Peanis
-- The default constructor .injEq helpers use propositional extensionality.
set_option genInjectivity false

inductive Term where
  | var (i : Nat)
  | zero
  | succ (a : Term)
  | add (a b : Term)
  | mul (a b : Term)
  deriving DecidableEq, Repr

inductive Form where
  | bot
  | eq (a b : Term)
  | mem (a : Term) (i : Nat)
  | imp (a b : Form)
  | allN (body : Form)
  | allS (body : Form)
  deriving DecidableEq, Repr

def push {α : Type} (x : α) (xs : Nat → α) : Nat → α
  | 0 => x
  | n+1 => xs n

def Term.sub (σ : Nat → Term) : Term → Term
  | .var i => σ i
  | .zero => .zero
  | .succ t => .succ (t.sub σ)
  | .add t u => .add (t.sub σ) (u.sub σ)
  | .mul t u => .mul (t.sub σ) (u.sub σ)

def Term.up (t : Term) := t.sub (fun i => .var (i+1))

structure Sub where
  num : Nat → Term := Term.var
  set : Nat → Nat := id

def Sub.liftN (σ : Sub) : Sub :=
  { σ with num := push (.var 0) (fun i => (σ.num i).up) }

def Sub.liftS (σ : Sub) : Sub :=
  { σ with set := push 0 (fun i => σ.set i + 1) }

def Form.sub (σ : Sub) : Form → Form
  | .bot => .bot
  | .eq a b => .eq (a.sub σ.num) (b.sub σ.num)
  | .mem a i => .mem (a.sub σ.num) (σ.set i)
  | .imp a b => .imp (a.sub σ) (b.sub σ)
  | .allN p => .allN (p.sub σ.liftN)
  | .allS p => .allS (p.sub σ.liftS)

namespace Form
def upN (p : Form) := p.sub { num := fun i => .var (i+1) }
def upS (p : Form) := p.sub { set := Nat.succ }
def atN (p : Form) (t : Term) := p.sub { num := push t Term.var }
def atS (p : Form) (i : Nat) := p.sub { set := push i id }
def step (p : Form) := p.sub { num := push (.succ (.var 0)) (fun i => .var (i+1)) }

def neg (a : Form) := imp a bot
def conj (a b : Form) := (imp a b.neg).neg
def iff (a b : Form) := conj (imp a b) (imp b a)
def exN (p : Form) := (allN p.neg).neg
def exS (p : Form) := (allS p.neg).neg

/-- Set parameters are legal. Bound set variables are not. -/
def arith : Form → Bool
  | .imp a b => a.arith && b.arith
  | .allN p => p.arith
  | .allS _ => false
  | .eq .. | .bot | .mem .. => true

/-- The smaller signature of first-order PA also excludes membership. -/
def firstOrder : Form → Bool
  | .imp a b => a.firstOrder && b.firstOrder
  | .allN p => p.firstOrder
  | .allS _ | .mem .. => false
  | .eq .. | .bot => true

def inductionAx (p : Form) :=
  imp (p.atN .zero) (imp (allN (imp p p.step)) (allN p))

/-- The new set cannot occur in its defining formula. -/
def comprehension (p : Form) :=
  exS (allN (iff (mem (.var 0) 0) p.upS))
end Form

def Term.scoped (n : Nat) : Term → Bool
  | .var i => decide (i < n)
  | .zero => true
  | .succ a => a.scoped n
  | .add a b | .mul a b => a.scoped n && b.scoped n

def Form.scoped (n s : Nat) : Form → Bool
  | .bot => true
  | .eq a b => a.scoped n && b.scoped n
  | .mem a i => a.scoped n && decide (i < s)
  | .imp a b => a.scoped n s && b.scoped n s
  | .allN p => p.scoped (n+1) s
  | .allS p => p.scoped n (s+1)

end Peanis



namespace Peanis
set_option genInjectivity false

inductive Theory where
  | pa
  | aca0
  deriving DecidableEq, Repr

def Theory.permits (m : Theory) (p : Form) : Bool :=
  match m with
  | .pa => p.firstOrder
  | .aca0 => true

inductive Law where
  | refl (t : Term)
  | injective (a b : Term)
  | nonzero (a : Term)
  | addZero (a : Term)
  | addSucc (a b : Term)
  | mulZero (a : Term)
  | mulSucc (a b : Term)
  deriving Repr

def Law.claim : Law → Form
  | .refl a => .eq a a
  | .injective a b => .imp (.eq a.succ b.succ) (.eq a b)
  | .nonzero a => .neg (.eq a.succ .zero)
  | .addZero a => .eq (.add a .zero) a
  | .addSucc a b => .eq (.add a b.succ) (.succ (.add a b))
  | .mulZero a => .eq (.mul a .zero) .zero
  | .mulSucc a b => .eq (.mul a b.succ) (.add (.mul a b) a)

/-- Declarative calculus. A fresh variable is introduced by shifting all
    hypotheses. The extra slot in a rewrite motive is a number variable. -/
inductive Derives (m : Theory) : List Form → Form → Prop where
  | hyp : p ∈ Γ → Derives m Γ p
  | law (l : Law) : Derives m Γ l.claim
  | intro : m.permits a → Derives m (a :: Γ) b → Derives m Γ (.imp a b)
  | app : m.permits a → Derives m Γ (.imp a b) → Derives m Γ a → Derives m Γ b
  | dne : Derives m Γ p.neg.neg → Derives m Γ p
  | genN : Derives m (Γ.map Form.upN) p → Derives m Γ (.allN p)
  | genS : m = .aca0 → Derives m (Γ.map Form.upS) p → Derives m Γ (.allS p)
  | specN (t : Term) : m.permits p → Derives m Γ (.allN p) → Derives m Γ (p.atN t)
  | specS (i : Nat) : m = .aca0 → Derives m Γ (.allS p) → Derives m Γ (p.atS i)
  | subst (p : Form) : m.permits p → Derives m Γ (.eq a b) →
      Derives m Γ (p.atN a) → Derives m Γ (p.atN b)
  | ind (p : Form) : m.permits p → p.arith → Derives m Γ p.inductionAx
  | comp (p : Form) : m = .aca0 → p.arith → Derives m Γ p.comprehension

/-- Finite certificates with no embedded Lean proofs, functions or oracles. -/
inductive Proof where
  | hole
  | hyp
  | law (l : Law)
  | intro (body : Proof)
  | app (a : Form) (f x : Proof)
  | dne (d : Proof)
  | genN (d : Proof)
  | genS (d : Proof)
  | specN (p : Form) (t : Term) (d : Proof)
  | specS (p : Form) (i : Nat) (d : Proof)
  | subst (p : Form) (a b : Term) (e d : Proof)
  | ind (p : Form)
  | comp (p : Form)
  deriving Repr

/-- Keep membership computational without the axioms of the generic instance. -/
def decHyp (p : Form) : (l : List Form) → Decidable (p ∈ l)
  | [] => isFalse (fun h => nomatch h)
  | q :: qs =>
    if e : p = q then isTrue (e.symm ▸ List.Mem.head _)
    else match decHyp p qs with
      | isTrue h => isTrue (.tail _ h)
      | isFalse h => isFalse (fun mem => by
          cases mem with
          | head => exact e rfl
          | tail _ ht => exact h ht)

def check (m : Theory) (Γ : List Form) (goal : Form) : Proof → Bool
  | .hole => false
  | .hyp => @decide _ (decHyp goal Γ)
  | .law l => decide (goal = l.claim)
  | .intro d => match goal with
    | .imp a b => m.permits a && check m (a :: Γ) b d
    | .bot | .eq .. | .mem .. | .allN .. | .allS .. => false
  | .app a f x => m.permits a && check m Γ (.imp a goal) f && check m Γ a x
  | .dne d => check m Γ goal.neg.neg d
  | .genN d => match goal with
    | .allN p => check m (Γ.map Form.upN) p d
    | .bot | .eq .. | .mem .. | .imp .. | .allS .. => false
  | .genS d => match goal with
    | .allS p => decide (m = .aca0) && check m (Γ.map Form.upS) p d
    | .bot | .eq .. | .mem .. | .imp .. | .allN .. => false
  | .specN p t d => m.permits p && decide (goal = p.atN t) && check m Γ (.allN p) d
  | .specS p i d => decide (m = .aca0) && decide (goal = p.atS i) && check m Γ (.allS p) d
  | .subst p a b e d => m.permits p && decide (goal = p.atN b) &&
      check m Γ (.eq a b) e && check m Γ (p.atN a) d
  | .ind p => m.permits p && p.arith && decide (goal = p.inductionAx)
  | .comp p => decide (m = .aca0) && p.arith && decide (goal = p.comprehension)

/-- Only closed sentences with no outstanding hypotheses are theorems. -/
def accept (m : Theory) (goal : Form) (d : Proof) : Bool :=
  goal.scoped 0 0 && m.permits goal && check m [] goal d

end Peanis



namespace Peanis
set_option genInjectivity false

structure Env where
  num : Nat → Nat
  set : Nat → Nat → Prop

def Env.withN (ρ : Env) (n : Nat) : Env := { ρ with num := push n ρ.num }
def Env.withS (ρ : Env) (X : Nat → Prop) : Env := { ρ with set := push X ρ.set }

def Term.eval (ρ : Env) : Term → Nat
  | .var i => ρ.num i
  | .zero => 0
  | .succ a => (a.eval ρ).succ
  | .add a b => a.eval ρ + b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

/-- Negative interpretation of classical logic. Equality on naturals is
    decidable. Membership in an arbitrary Lean predicate need not be. -/
def Holds (ρ : Env) : Form → Prop
  | .bot => False
  | .eq a b => a.eval ρ = b.eval ρ
  | .mem a i => ¬¬ρ.set i (a.eval ρ)
  | .imp a b => Holds ρ a → Holds ρ b
  | .allN p => ∀ n, Holds (ρ.withN n) p
  | .allS p => ∀ X, Holds (ρ.withS X) p

theorem stable (ρ : Env) (p : Form) : (¬¬Holds ρ p) → Holds ρ p := by
  induction p generalizing ρ with
  | bot => exact fun h => h id
  | eq a b => unfold Holds; exact fun h => Decidable.byContradiction h
  | mem a i => exact fun h k => h (fun m => m k)
  | imp a b _ ih => exact fun h x => ih ρ (fun k => h (fun f => k (f x)))
  | allN a ih => exact fun h n => ih _ (fun k => h (fun f => k (f n)))
  | allS a ih => exact fun h X => ih _ (fun k => h (fun f => k (f X)))

theorem Term.eval_sub (t : Term) (σ : Nat → Term) (ρ δ : Env)
    (h : ∀ i, (σ i).eval ρ = δ.num i) : (t.sub σ).eval ρ = t.eval δ := by
  induction t with
  | var i => exact h i
  | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih
  | add a b ih ik => exact (congr (congrArg Nat.add ih) ik : Nat.add _ _ = Nat.add _ _)
  | mul a b ih ik => exact (congr (congrArg Nat.mul ih) ik : Nat.mul _ _ = Nat.mul _ _)

theorem Term.eval_withS (t : Term) (ρ : Env) (X : Nat → Prop) :
    t.eval (ρ.withS X) = t.eval ρ := by
  induction t with
  | var | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih
  | add a b ih ik => exact (congr (congrArg Nat.add ih) ik : Nat.add _ _ = Nat.add _ _)
  | mul a b ih ik => exact (congr (congrArg Nat.mul ih) ik : Nat.mul _ _ = Nat.mul _ _)

/-- Pointwise agreement avoids any need to identify environments as functions. -/
theorem holds_sub (p : Form) (σ : Sub) (ρ δ : Env)
    (hn : ∀ i, (σ.num i).eval ρ = δ.num i)
    (hs : ∀ i, ρ.set (σ.set i) = δ.set i) :
    Holds ρ (p.sub σ) ↔ Holds δ p := by
  induction p generalizing σ ρ δ with
  | bot => exact Iff.rfl
  | eq a b =>
    change ((a.sub _).eval _ = (b.sub _).eval _) ↔ (a.eval _ = b.eval _)
    rw [a.eval_sub σ.num ρ δ hn, b.eval_sub σ.num ρ δ hn]
  | mem a i =>
    change (¬¬ρ.set _ ((a.sub _).eval _)) ↔ (¬¬δ.set _ (a.eval _))
    rw [a.eval_sub σ.num ρ δ hn, hs i]
  | imp a b ia ib =>
    exact imp_congr (ia σ ρ δ hn hs) (ib σ ρ δ hn hs)
  | allN p ih =>
    apply forall_congr'
    intro n
    apply ih σ.liftN (ρ.withN n) (δ.withN n) _ hs
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      exact ((σ.num j).eval_sub (fun k => .var (k+1)) (ρ.withN n) ρ
        (fun _ => rfl)).trans (hn j)
  | allS p ih =>
    apply forall_congr'
    intro X
    apply ih σ.liftS (ρ.withS X) (δ.withS X)
    · exact fun i => ((σ.num i).eval_withS ρ X).trans (hn i)
    · intro i
      cases i with
      | zero => rfl
      | succ j => exact hs j

theorem holds_upN (ρ : Env) (n : Nat) (p : Form) :
    Holds (ρ.withN n) p.upN ↔ Holds ρ p :=
  holds_sub p { num := fun i => .var (i+1) } _ _ (fun _ => rfl) (fun _ => rfl)

theorem holds_upS (ρ : Env) (X : Nat → Prop) (p : Form) :
    Holds (ρ.withS X) p.upS ↔ Holds ρ p :=
  holds_sub p { set := Nat.succ } _ _ (fun _ => rfl) (fun _ => rfl)

theorem holds_atN (ρ : Env) (t : Term) (p : Form) :
    Holds ρ (p.atN t) ↔ Holds (ρ.withN (t.eval ρ)) p := by
  apply holds_sub p { num := push t Term.var } ρ (ρ.withN (t.eval ρ)) _ (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem holds_atS (ρ : Env) (j : Nat) (p : Form) :
    Holds ρ (p.atS j) ↔ Holds (ρ.withS (ρ.set j)) p := by
  apply holds_sub p { set := push j id } ρ (ρ.withS (ρ.set j)) (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem holds_step (ρ : Env) (n : Nat) (p : Form) :
    Holds (ρ.withN n) p.step ↔ Holds (ρ.withN (n+1)) p := by
  apply holds_sub p { num := push (.succ (.var 0)) (fun i => .var (i+1)) }
    (ρ.withN n) (ρ.withN (n+1)) _ (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem induction_valid (ρ : Env) (p : Form) : Holds ρ p.inductionAx := by
  intro base step n
  induction n with
  | zero => exact (holds_atN ρ .zero p).mp base
  | succ n ih => exact (holds_step ρ n p).mp (step n ih)

theorem comprehension_valid (ρ : Env) (p : Form) : Holds ρ p.comprehension := by
  let X := fun n => Holds (ρ.withN n) p
  intro reject
  apply reject X
  intro n k
  have h := holds_upS (ρ.withN n) X p
  exact k (fun m => h.mpr (stable _ _ m)) (fun b c => c (h.mp b))

end Peanis



namespace Peanis

variable {m : Theory} {Γ : List Form} {p : Form} {d : Proof}

private theorem splitAnd {a b : Bool} (h : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | contradiction

private theorem joinAnd {a b : Bool} (ha : a) (hb : b) : (a && b) = true :=
  ha.symm ▸ hb.symm ▸ (show (true && true) = true from rfl)

theorem check_correct (h : check m Γ p d) : Derives m Γ p := by
  induction d generalizing Γ p with
  | hole => exact nomatch h
  | hyp => exact .hyp (@of_decide_eq_true _ (decHyp p Γ) h)
  | law l =>
    have e : p = l.claim := of_decide_eq_true h
    exact e.symm ▸ Derives.law l
  | intro d ih =>
    cases p <;> try (change false = true at h; contradiction)
    obtain ⟨ha, hb⟩ := splitAnd h
    exact .intro ha (ih hb)
  | app a f x ih ik =>
    obtain ⟨hfx, hx⟩ := splitAnd h
    obtain ⟨ha, hf⟩ := splitAnd hfx
    exact .app ha (ih hf) (ik hx)
  | dne d ih => exact .dne (ih h)
  | genN d ih =>
    cases p <;> try (change false = true at h; contradiction)
    exact .genN (ih h)
  | genS d ih =>
    cases p <;> try (change false = true at h; contradiction)
    obtain ⟨ok, hd⟩ := splitAnd h
    exact .genS (of_decide_eq_true ok) (ih hd)
  | specN a t d ih =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨ok, eq⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .specN t ok (ih hd)
  | specS a i d ih =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨ok, eq⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .specS i (of_decide_eq_true ok) (ih hd)
  | subst a t u e d ih ik =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨okEq, he⟩ := splitAnd guard
    obtain ⟨ok, eq⟩ := splitAnd okEq
    rw [of_decide_eq_true eq]
    exact .subst a ok (ih he) (ik hd)
  | ind a =>
    obtain ⟨guard, eq⟩ := splitAnd h
    obtain ⟨ok, ar⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .ind a ok ar
  | comp a =>
    obtain ⟨guard, eq⟩ := splitAnd h
    obtain ⟨ok, ar⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .comp a (of_decide_eq_true ok) ar

theorem check_complete (h : Derives m Γ p) : ∃ d, check m Γ p d := by
  induction h with
  | hyp h => exact ⟨.hyp, @decide_eq_true _ (decHyp _ _) h⟩
  | law l => exact ⟨.law l, decide_eq_true rfl⟩
  | intro ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.intro d, joinAnd ok h⟩
  | @app a b Γ ok _ _ ih ik =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨x, hx⟩ := ik
    exact ⟨.app a f x, joinAnd (joinAnd ok hf) hx⟩
  | dne _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.dne d, h⟩
  | genN _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.genN d, h⟩
  | genS ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.genS d, joinAnd (decide_eq_true ok) h⟩
  | @specN a Γ t ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.specN a t d, joinAnd (joinAnd ok (decide_eq_true rfl)) h⟩
  | @specS Γ a i ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.specS a i d, joinAnd (joinAnd (decide_eq_true ok) (decide_eq_true rfl)) h⟩
  | @subst Γ t u a ok _ _ ih ik =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨d, hd⟩ := ik
    exact ⟨.subst a t u e d, joinAnd (joinAnd (joinAnd ok (decide_eq_true rfl)) he) hd⟩
  | ind a ok ar => exact ⟨.ind a, joinAnd (joinAnd ok ar) (decide_eq_true rfl)⟩
  | comp a ok ar => exact ⟨.comp a, joinAnd (joinAnd (decide_eq_true ok) ar) (decide_eq_true rfl)⟩

theorem accept_iff :
    (∃ d, accept m p d) ↔ p.scoped 0 0 ∧ m.permits p ∧ Derives m [] p := by
  constructor
  · rintro ⟨d, h⟩
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨sc, ok⟩ := splitAnd guard
    exact ⟨sc, ok, check_correct hd⟩
  · rintro ⟨sc, ok, der⟩
    obtain ⟨d, h⟩ := check_complete der
    exact ⟨d, joinAnd (joinAnd sc ok) h⟩

theorem Law.valid (ρ : Env) (l : Law) : Holds ρ l.claim := by
  cases l with
  | injective a b => exact fun e => Nat.succ.inj e
  | nonzero a => exact fun e => nomatch e
  | _ => rfl

private theorem mapOrigin {a : Form} {f : Form → Form} (h : a ∈ Γ.map f) :
    ∃ b ∈ Γ, f b = a := by
  induction Γ with
  | nil => exact nomatch h
  | cons x xs ih =>
    change a ∈ f x :: xs.map f at h
    cases h with
    | head => exact ⟨x, .head _, rfl⟩
    | tail _ ht =>
      obtain ⟨b, hb, eq⟩ := ih ht
      exact ⟨b, .tail _ hb, eq⟩

theorem sound (h : Derives m Γ p) (ρ : Env)
    (ctx : ∀ a ∈ Γ, Holds ρ a) : Holds ρ p := by
  induction h generalizing ρ with
  | hyp h => exact ctx _ h
  | law l => exact l.valid ρ
  | intro _ _ ih =>
    intro ha
    apply ih
    intro c hc
    cases hc with
    | head => exact ha
    | tail _ mem => exact ctx _ mem
  | app _ _ _ ih ik => exact ih ρ ctx (ik ρ ctx)
  | dne _ ih => exact stable _ _ (ih ρ ctx)
  | genN _ ih =>
    intro n
    apply ih
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mapOrigin hc
    exact (holds_upN ρ n a).mpr (ctx _ ha)
  | genS _ _ ih =>
    intro X
    apply ih
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mapOrigin hc
    exact (holds_upS ρ X a).mpr (ctx _ ha)
  | specN t _ _ ih => exact (holds_atN ρ t _).mpr (ih ρ ctx (t.eval ρ))
  | specS i _ _ ih => exact (holds_atS ρ i _).mpr (ih ρ ctx (ρ.set i))
  | @subst Γ a b q _ _ _ ih ik =>
    have eq : a.eval ρ = b.eval ρ := ih ρ ctx
    apply (holds_atN ρ b q).mpr
    rw [← eq]
    exact (holds_atN ρ a q).mp (ik ρ ctx)
  | ind a _ _ => exact induction_valid ρ a
  | comp a _ _ => exact comprehension_valid ρ a

theorem accept_sound (h : accept m p d) (ρ : Env) : Holds ρ p :=
  sound (accept_iff.mp ⟨d, h⟩).2.2 ρ (fun _ mem => nomatch mem)

def emptyEnv : Env := ⟨fun _ => 0, fun _ _ => False⟩

theorem consistent (m : Theory) : ¬ Derives m [] .bot :=
  fun h => sound h emptyEnv (fun _ mem => nomatch mem)

theorem rejectsFalse (m : Theory) (d : Proof) : ¬ accept m .bot d :=
  fun h => accept_sound h emptyEnv

end Peanis



namespace Peanis
set_option genInjectivity false

-- Avoid axiom dependencies introduced by optimized sparse matchers.
set_option backward.match.sparseCases false

/-- Readable connectives for Lean. The core stores conjunction and existence
    via negation, so a proof of the recovered statement uses classical logic. -/
inductive Surface where
  | bot
  | eq (a b : Term)
  | mem (a : Term) (i : Nat)
  | imp (a b : Surface)
  | allN (p : Surface)
  | allS (p : Surface)
  | conj (a b : Surface)
  | exN (p : Surface)
  | exS (p : Surface)

def Surface.lower : Surface → Form
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .mem t i
  | .imp a b => .imp a.lower b.lower
  | .allN p => .allN p.lower
  | .allS p => .allS p.lower
  | .conj a b => .conj a.lower b.lower
  | .exN p => .exN p.lower
  | .exS p => .exS p.lower

/-- Recover connectives only when they encode exactly the same core syntax. -/
def Surface.arrow : Surface → Surface → Surface
  | .allN (.imp a .bot), .bot => .exN a
  | .allS (.imp a .bot), .bot => .exS a
  | .imp a (.imp b .bot), .bot => .conj a b
  | a, b => .imp a b

def translate : Form → Surface
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .mem t i
  | .imp a b => .arrow (translate a) (translate b)
  | .allN p => .allN (translate p)
  | .allS p => .allS (translate p)

theorem roundtrip (p : Form) : (translate p).lower = p := by
  induction p with
  | bot | eq | mem => rfl
  | imp a b ha hb =>
    have arrow (x y : Surface) : (x.arrow y).lower = .imp x.lower y.lower := by
      unfold Surface.arrow
      split <;> rfl
    exact (arrow (translate a) (translate b)).trans
      (congr (congrArg Form.imp ha) hb)
  | allN p h => exact congrArg Form.allN h
  | allS p h => exact congrArg Form.allS h

def Surface.denote (ρ : Env) : Surface → Prop
  | .bot => False
  | .eq a b => a.eval ρ = b.eval ρ
  | .mem t i => ρ.set i (t.eval ρ)
  | .imp a b => a.denote ρ → b.denote ρ
  | .allN p => ∀ n, p.denote (ρ.withN n)
  | .allS p => ∀ X, p.denote (ρ.withS X)
  | .conj a b => a.denote ρ ∧ b.denote ρ
  | .exN p => ∃ n, p.denote (ρ.withN n)
  | .exS p => ∃ X, p.denote (ρ.withS X)

/-- The unconditional export preserves the negative interpretation of
    membership. This translation is also used by the standalone printer. -/
def negative : Form → Surface
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .imp (.imp (.mem t i) .bot) .bot
  | .imp a b => .imp (negative a) (negative b)
  | .allN p => .allN (negative p)
  | .allS p => .allS (negative p)

theorem negative_iff (p : Form) (ρ : Env) :
    Holds ρ p ↔ (negative p).denote ρ := by
  induction p generalizing ρ with
  | bot | eq | mem => exact Iff.rfl
  | imp a b ha hb => exact imp_congr (ha ρ) (hb ρ)
  | allN p h => exact forall_congr' (fun n => h (ρ.withN n))
  | allS p h => exact forall_congr' (fun X => h (ρ.withS X))

theorem export_negative {m : Theory} {p : Form} {d : Proof}
    (accepted : accept m p d) (ρ : Env) : (negative p).denote ρ :=
  (negative_iff p ρ).mp (accept_sound accepted ρ)

private theorem recover {P : Prop} (em : ∀ Q : Prop, Q ∨ ¬Q) (h : ¬¬P) : P :=
  (em P).elim id (fun no => False.elim (h no))

theorem Surface.equivalent (em : ∀ Q : Prop, Q ∨ ¬Q) (p : Surface) (ρ : Env) :
    Holds ρ p.lower ↔ p.denote ρ := by
  induction p generalizing ρ with
  | bot | eq => exact Iff.rfl
  | mem t i => exact ⟨recover em, fun h k => k h⟩
  | imp a b ha hb => exact imp_congr (ha ρ) (hb ρ)
  | allN p h => exact forall_congr' (fun n => h (ρ.withN n))
  | allS p h => exact forall_congr' (fun X => h (ρ.withS X))
  | conj a b ha hb =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun x y => k ⟨(ha ρ).mp x, (hb ρ).mp y⟩))
    · intro h k
      exact k ((ha ρ).mpr h.1) ((hb ρ).mpr h.2)
  | exN p h =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun n hn => k ⟨n, (h _).mp hn⟩))
    · rintro ⟨n, hn⟩ k
      exact k n ((h _).mpr hn)
  | exS p h =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun X hx => k ⟨X, (h _).mp hx⟩))
    · rintro ⟨X, hx⟩ k
      exact k X ((h _).mpr hx)

theorem translation_iff (em : ∀ Q : Prop, Q ∨ ¬Q) (p : Form) (ρ : Env) :
    Holds ρ p ↔ (translate p).denote ρ := by
  have h := (translate p).equivalent em ρ
  rw [roundtrip] at h
  exact h

theorem export_correct {m : Theory} {p : Form} {d : Proof}
    (accepted : accept m p d) (ρ : Env) (em : ∀ Q : Prop, Q ∨ ¬Q) :
    (translate p).denote ρ :=
  (translation_iff em p ρ).mp (accept_sound accepted ρ)

end Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``Peanis.Term.var
  | "z" => some ``Peanis.Term.zero
  | "s" => some ``Peanis.Term.succ
  | "+" => some ``Peanis.Term.add
  | "*" => some ``Peanis.Term.mul
  | "bot" => some ``Peanis.Form.bot
  | "=" => some ``Peanis.Form.eq
  | "in" => some ``Peanis.Form.mem
  | "imp" => some ``Peanis.Form.imp
  | "all" => some ``Peanis.Form.allN
  | "allS" => some ``Peanis.Form.allS
  | "refl" => some ``Peanis.Law.refl
  | "inj" => some ``Peanis.Law.injective
  | "nz" => some ``Peanis.Law.nonzero
  | "add0" => some ``Peanis.Law.addZero
  | "addS" => some ``Peanis.Law.addSucc
  | "mul0" => some ``Peanis.Law.mulZero
  | "mulS" => some ``Peanis.Law.mulSucc
  | "?" => some ``Peanis.Proof.hole
  | "hyp" => some ``Peanis.Proof.hyp
  | "law" => some ``Peanis.Proof.law
  | "intro" => some ``Peanis.Proof.intro
  | "mp" => some ``Peanis.Proof.app
  | "dne" => some ``Peanis.Proof.dne
  | "gen" => some ``Peanis.Proof.genN
  | "genS" => some ``Peanis.Proof.genS
  | "spec" => some ``Peanis.Proof.specN
  | "specS" => some ``Peanis.Proof.specS
  | "subst" => some ``Peanis.Proof.subst
  | "ind" => some ``Peanis.Proof.ind
  | "comp" => some ``Peanis.Proof.comp
  | _ => none

def readTable (resolve : String → Option Name) (table : String) : Elab.Term.TermElabM Expr := do
  let mut nodes : Array Expr := #[]
  for line in table.splitOn "\n" do
    let op :: args := line.splitOn " " | throwError "missing constructor"
    let some name := resolve op | throwError "unknown constructor {op}"
    let mut e := mkConst name
    for arg in args do
      if arg.startsWith "n" then
        let some n := (arg.drop 1).toString.toNat? | throwError "bad index literal"
        e := mkApp e (mkRawNatLit n)
      else
        let some i := arg.toNat? | throwError "bad reference"
        let some a := nodes[i]? | throwError "forward reference"
        e := mkApp e a
    nodes := nodes.push e
  let some result := nodes.back? | throwError "empty table"
  return result

elab "peanis_table% " table:str : term => readTable constructorName table.getString

end Peanis.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace Peanis.ReplayBlock
set_option genInjectivity false
set_option backward.match.sparseCases false

structure State where
  ctx : List Form
  cert : Proof

structure Block where
  rest : State
  passed : Bool

def start (d : Proof) : State := ⟨[],d⟩
def done (m : Theory) (p : Form) (s : State) : Bool := check m s.ctx p s.cert
def allowed (m : Theory) (p : Form) : Bool := p.scoped 0 0 && m.permits p

def take (m : Theory) (s : State) : Nat → Block
  | 0 => ⟨s,true⟩
  | k+1 => match s.cert with
    | .app q (.intro body) arg =>
      let next := take m ⟨q :: s.ctx,body⟩ k
      ⟨next.rest, m.permits q && check m s.ctx q arg && next.passed⟩
    | _ => ⟨s,true⟩

private theorem both {a b : Bool} (h : a) (g : b) : (a && b) = true :=
  h.symm ▸ g.symm ▸ (show (true && true) = true from rfl)

private theorem parts {a b : Bool} (e : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- Exact for every theory, context, proof, target and block length. -/
theorem exactness (m : Theory) (p : Form) (s : State) (k : Nat) :
    done m p s ↔ (take m s k).passed ∧ done m p (take m s k).rest := by
  induction k generalizing s with
  | zero => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | succ k ih =>
    obtain ⟨Γ,d⟩ := s
    cases d <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
    case app q f arg =>
      cases f <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
      case intro body =>
        let next : State := ⟨q :: Γ,body⟩
        constructor
        · intro h
          have h₁ := parts (parts h).1
          have h₂ := (ih next).mp (parts h₁.2).2
          exact ⟨both (both h₁.1 (parts h).2) h₂.1,h₂.2⟩
        · intro h
          have hs := parts h.1
          obtain ⟨permitted,argOk⟩ := parts hs.1
          have bodyOk := (ih next).mpr ⟨hs.2,h.2⟩
          exact both (both permitted (both permitted bodyOk)) argOk

theorem link (m : Theory) (p : Form) (s : State) (k : Nat)
    (h : (take m s k).passed) (tail : done m p (take m s k).rest) : done m p s :=
  (exactness m p s k).mpr ⟨h,tail⟩

theorem finish (m : Theory) (p : Form) (d : Proof)
    (goal : allowed m p) (last : done m p (start d)) : accept m p d :=
  both goal last

end Peanis.ReplayBlock


namespace Replay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
v n0
* 0 1
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
= 2 9
imp 10 5
all 11
imp 12 5
v n1
* 14 1
v n5
= 15 16
imp 17 5
all 18
imp 19 5
= 15 3
imp 21 5
all 22
imp 23 5
= 15 9
imp 25 5
all 26
imp 27 5
imp 24 28
imp 20 29
all 30
imp 31 5
imp 13 32
imp 33 5
imp 34 5
imp 8 35
imp 36 5
= 15 0
imp 38 5
all 39
imp 40 5
imp 20 41
imp 24 42
all 43
imp 44 5
imp 24 45
imp 46 5
imp 47 5
imp 28 48
imp 49 5
= 14 1
imp 50 51
imp 37 52
all 53
all 54
all 55
all 56"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
+ 17 1
+ 25 5
= 19 26
all 27
all 28
all 29
+ 5 25
= 20 31
all 32
all 33
all 34
= 25 8
= 17 5
imp 36 37
all 38
all 39
all 40
+ 1 17
= 42 13
imp 43 37
all 44
all 45
all 46
* 0 1
= 48 0
all 49
s 0
* 1 51
= 52 1
all 53
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
* 122 17
+ 128 1
* 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
= 7 5
imp 141 89
all 142
imp 143 89
imp 144 89
all 145
= 1 0
imp 147 89
s 1
= 5 149
imp 150 89
all 151
imp 152 89
imp 148 153
all 154
imp 99 89
s 17
+ 157 1
= 158 5
imp 159 89
all 160
imp 161 89
imp 156 162
imp 103 163
all 164
all 165
= 8 17
imp 167 89
all 168
imp 169 89
imp 170 99
imp 103 171
all 172
all 173
+ 51 1
= 175 5
imp 176 89
all 177
imp 178 89
= 25 69
imp 180 89
all 181
imp 182 89
imp 179 183
all 184
all 185
= 70 5
imp 187 89
all 188
imp 189 89
imp 148 103
imp 190 191
all 192
all 193
= 48 5
imp 195 89
all 196
imp 197 89
imp 198 147
all 199
= 59 17
imp 201 89
all 202
imp 203 89
imp 204 99
imp 190 205
all 206
all 207
= 70 122
imp 209 89
all 210
imp 211 89
= 70 107
imp 213 89
all 214
imp 215 89
v n5
= 59 217
imp 218 89
all 219
imp 220 89
= 59 122
imp 222 89
all 223
imp 224 89
= 59 107
imp 226 89
all 227
imp 228 89
imp 225 229
imp 221 230
all 231
imp 232 89
imp 216 233
imp 234 89
imp 235 89
imp 212 236
imp 237 89
imp 225 204
imp 221 239
all 240
imp 241 89
imp 229 242
imp 243 89
imp 244 89
imp 225 245
imp 246 89
imp 247 99
imp 238 248
all 249
all 250
all 251
all 252
imp 229 204
imp 225 254
all 255
imp 256 89
imp 204 257
imp 258 89
imp 259 89
imp 229 260
imp 261 89
imp 229 239
all 263
imp 264 89
imp 229 265
imp 266 89
imp 267 89
imp 204 268
imp 269 89
imp 262 270
all 271
all 272
all 273
* 107 1
= 275 217
imp 276 89
all 277
imp 278 89
= 275 122
imp 280 89
all 281
imp 282 89
v n6
= 59 284
imp 285 89
all 286
imp 287 89
imp 221 225
imp 288 289
all 290
imp 291 89
imp 283 292
imp 293 89
imp 294 89
imp 279 295
imp 296 89
imp 221 204
imp 288 298
all 299
imp 300 89
imp 225 301
imp 302 89
imp 303 89
imp 221 304
imp 305 89
= 17 1
imp 306 307
imp 297 308
= 70 284
imp 310 89
all 311
imp 312 89
= 70 217
imp 314 89
all 315
imp 316 89
v n7
= 59 318
imp 319 89
all 320
imp 321 89
imp 288 229
imp 322 323
all 324
imp 325 89
imp 317 326
imp 327 89
imp 328 89
imp 313 329
imp 330 89
imp 288 204
imp 322 332
all 333
imp 334 89
imp 221 335
imp 336 89
imp 337 89
imp 288 338
imp 339 89
imp 340 99
imp 331 341
all 342
= 70 318
imp 344 89
all 345
imp 346 89
v n8
= 59 348
imp 349 89
all 350
imp 351 89
imp 352 230
all 353
imp 354 89
imp 216 355
imp 356 89
imp 357 89
imp 347 358
imp 359 89
imp 352 239
all 361
imp 362 89
imp 229 363
imp 364 89
imp 365 89
imp 322 366
imp 367 89
imp 368 99
imp 360 369
all 370
all 371
hyp
spec 252 107 373
spec 372 17 374
spec 343 5 375
spec 309 1 376
mp 238 377 373
imp 225 298
all 379
imp 380 89
imp 225 381
imp 382 89
imp 383 89
imp 229 384
imp 385 89
imp 221 332
all 387
imp 388 89
imp 221 389
imp 390 89
imp 391 89
imp 225 392
imp 393 89
imp 394 306
imp 288 254
all 396
imp 397 89
imp 204 398
imp 399 89
imp 400 89
imp 221 401
imp 402 89
imp 229 332
all 404
imp 405 89
imp 221 406
imp 407 89
imp 408 89
imp 204 409
imp 410 89
imp 403 411
all 412
spec 273 17 373
spec 413 107 414
spec 395 1 415
mp 386 416 373
mp 247 378 417
intro 418
intro 419
gen 420
gen 421
gen 422
gen 423
intro 424
mp 259 373 373
intro 426
intro 427
mp 261 373 428
intro 429
dne 430
mp 204 373 373
intro 432
intro 433
mp 258 431 434
intro 435
dne 436
mp 204 373 437
mp 229 373 373
intro 439
intro 440
mp 261 373 441
intro 442
dne 443
mp 229 373 444
mp 235 373 373
intro 446
intro 447
mp 237 373 448
intro 449
dne 450
mp 232 373 373
intro 452
intro 453
mp 234 451 454
intro 455
dne 456
spec 231 1 457
mp 225 458 373
mp 229 459 373
intro 460
intro 461
gen 462
mp 264 445 463
intro 464
mp 267 438 465
intro 466
intro 467
gen 468
gen 469
gen 470
mp 274 425 471
intro 472
= 275 5
imp 474 89
all 475
imp 476 89
imp 229 307
imp 477 478
spec 207 5 373
spec 479 1 480
mp 244 373 373
intro 482
intro 483
mp 246 373 484
intro 485
dne 486
mp 241 373 373
intro 488
intro 489
mp 243 487 490
intro 491
dne 492
spec 240 5 493
mp 212 373 373
intro 495
intro 496
mp 237 373 497
intro 498
dne 499
mp 212 494 500
mp 216 373 373
intro 502
intro 503
mp 234 451 504
intro 505
dne 506
mp 216 501 507
mp 190 481 508
mp 225 373 373
intro 510
intro 511
mp 246 373 512
intro 513
dne 514
mp 225 458 515
mp 243 487 441
intro 517
dne 518
mp 229 516 519
mp 204 509 520
intro 521
intro 522
gen 523
gen 524
gen 525
gen 526
mp 253 473 527
intro 528
= 5 0
imp 530 89
= 8 107
imp 532 89
all 533
imp 534 89
imp 535 307
imp 116 536
spec 173 5 373
spec 537 1 538
imp 148 116
imp 477 540
spec 193 5 373
spec 541 1 542
mp 190 543 373
mp 148 544 373
mp 103 539 545
spec 193 1 373
spec 192 5 547
mp 204 548 373
mp 531 549 373
mp 170 546 550
mp 99 373 551
intro 552
= 1 5
= 1 17
refl 5
law 556
subst 555 5 0 373 557
subst 99 0 5 558 373
intro 559
= 48 17
imp 561 89
all 562
imp 563 89
spec 199 5 373
subst 229 1 0 373 373
mp 564 565 566
mp 530 560 567
refl 1
law 569
subst 554 1 5 568 570
mp 99 373 571
intro 572
mp 148 553 573
intro 574
dne 575
mp 99 373 576
intro 577
subst 554 1 0 373 570
subst 307 0 1 579 373
intro 580
spec 199 1 373
subst 204 5 0 373 373
mp 198 582 583
mp 147 581 584
mp 99 373 585
intro 586
mp 531 578 587
intro 588
dne 589
intro 590
intro 591
gen 592
gen 593
mp 208 529 594
intro 595
spec 49 1 373
* 0 5
= 1 598
refl 48
law 600
subst 599 48 5 373 601
subst 307 48 0 597 602
mp 530 373 603
intro 604
gen 605
mp 197 373 606
intro 607
dne 608
intro 609
gen 610
mp 200 596 611
intro 612
+ 130 1
= 614 17
imp 615 89
all 616
imp 617 89
= 108 130
imp 619 89
all 620
imp 621 89
= 123 128
imp 623 89
all 624
imp 625 89
= 129 5
imp 627 89
all 628
imp 629 89
= 123 5
imp 631 89
all 632
imp 633 89
imp 630 634
imp 626 635
+ 217 1
= 637 17
imp 638 89
all 639
imp 640 89
= 637 5
imp 642 89
all 643
imp 644 89
imp 103 645
imp 641 646
all 647
spec 120 17 373
spec 648 70 649
spec 636 5 650
* 122 5
= 123 652
imp 653 89
all 654
imp 655 89
imp 179 656
spec 185 17 373
spec 657 1 658
= 0 1
imp 660 89
imp 661 179
imp 97 662
spec 165 0 373
spec 663 1 664
spec 97 1 373
mp 97 665 666
refl 0
law 668
subst 147 0 1 373 669
mp 147 373 670
intro 671
mp 661 667 672
mp 179 659 673
mp 622 651 674
= 130 1
imp 676 630
spec 105 70 373
spec 677 5 678
mp 187 679 373
mp 618 675 680
intro 681
* 17 0
mul0 17
law 684
= 130 275
refl 70
law 687
subst 686 1 0 373 688
subst 676 683 0 685 689
= 1 130
subst 691 70 5 373 688
subst 307 70 0 690 692
mp 530 373 693
intro 694
mp 148 682 695
mp 112 373 696
intro 697
gen 698
mp 189 373 699
intro 700
dne 701
intro 702
intro 703
gen 704
gen 705
mp 194 613 706
intro 707
* 17 51
+ 709 1
= 710 69
imp 711 89
all 712
imp 713 89
= 25 709
imp 715 89
all 716
imp 717 89
* 107 51
= 108 719
imp 720 89
all 721
imp 722 89
+ 719 1
= 724 5
imp 725 89
all 726
imp 727 89
imp 728 116
imp 723 729
= 123 17
imp 731 89
all 732
imp 733 89
imp 103 634
imp 734 735
all 736
* 5 51
spec 120 5 373
spec 737 738 739
spec 730 59 740
= 5 738
imp 307 116
spec 105 5 373
spec 743 738 744
= 1 709
spec 53 5 373
refl 738
law 748
subst 746 738 5 747 749
mp 742 745 750
mp 718 741 751
= 25 17
imp 753 89
all 754
imp 755 89
= 108 107
imp 757 89
all 758
imp 759 89
= 724 130
imp 761 89
all 762
imp 763 89
imp 179 764
imp 760 765
= 123 122
imp 767 89
all 768
imp 769 89
= 129 652
imp 771 89
all 772
imp 773 89
imp 103 774
imp 770 775
all 776
= 637 107
imp 778 89
all 779
imp 780 89
* 217 17
+ 782 1
= 783 130
imp 784 89
all 785
imp 786 89
imp 103 787
imp 781 788
all 789
all 790
spec 139 5 373
spec 791 5 792
spec 777 51 793
spec 766 1 794
spec 92 5 373
mp 756 795 796
mp 179 797 373
mp 714 752 798
intro 799
gen 800
gen 801
mp 186 708 802
intro 803
= 158 17
imp 805 89
all 806
imp 807 89
spec 145 5 373
s 107
+ 810 1
= 811 17
imp 812 89
all 813
imp 814 89
= 811 5
imp 816 89
all 817
imp 818 89
imp 103 819
imp 815 820
s 122
+ 822 1
= 823 17
imp 824 89
all 825
imp 826 89
= 823 5
imp 828 89
all 829
imp 830 89
imp 103 831
imp 827 832
all 833
spec 120 6 373
spec 834 1 835
spec 821 5 836
imp 307 89
imp 838 819
imp 116 839
spec 165 5 373
spec 840 1 841
mp 103 842 373
mp 156 843 373
mp 162 837 844
mp 170 845 373
mp 808 809 846
intro 847
dne 848
intro 849
intro 850
gen 851
gen 852
mp 174 804 853
intro 854
spec 154 1 373
mp 148 856 373
= 823 107
imp 858 89
all 859
imp 860 89
spec 859 1 373
+ 822 5
= 863 1
+ 107 5
= 1 107
+ 122 17
= 1 867
refl 865
law 869
subst 868 865 17 373 870
refl 17
law 872
subst 866 17 865 871 873
= 863 123
subst 555 5 149 373 557
+ 1 107
+ 51 877
+ 107 149
+ 122 6
= 1 880
= 880 1
+ 107 175
+ 51 5
+ 122 884
= 885 1
+ 51 108
+ 122 5
+ 51 888
= 889 175
+ 1 122
= 123 891
spec 15 107 373
spec 892 1 893
refl 887
law 895
subst 890 108 877 894 896
+ 122 175
+ 51 123
= 898 899
+ 217 8
+ 5 637
= 901 902
all 903
spec 34 107 373
spec 904 51 905
spec 900 1 906
subst 886 887 878 897 907
= 880 123
= 6 1
+ 1 51
spec 15 1 373
spec 14 51 912
+ 5 51
= 1 914
= 914 1
+ 1 0
s 917
+ 5 0
s 919
= 920 149
add0 1
law 922
refl 918
law 924
subst 921 917 1 923 925
addS 1 0
law 927
subst 916 918 149 926 928
refl 911
law 930
subst 915 911 149 929 931
subst 910 911 175 913 932
refl 879
law 934
subst 909 149 175 933 935
subst 882 883 878 908 936
subst 881 879 878 937 935
+ 51 107
+ 939 1
+ 51 122
+ 941 5
= 942 1
+ 941 1
= 944 899
+ 884 1
+ 51 8
= 946 947
all 948
spec 23 51 373
spec 949 107 950
spec 945 1 951
subst 943 887 878 897 952
= 863 13
= 822 1
+ 107 51
spec 892 51 893
+ 122 51
= 1 958
= 958 1
+ 107 0
s 961
+ 122 0
s 963
= 964 149
add0 107
law 966
refl 962
law 968
subst 965 961 107 967 969
addS 107 0
law 971
subst 960 962 810 970 972
refl 956
law 974
subst 959 956 810 973 975
subst 955 956 939 957 976
refl 811
law 978
subst 954 810 939 977 979
subst 864 940 878 953 980
subst 864 878 879 938 981
subst 875 149 5 876 982
subst 864 865 17 874 983
mp 812 862 984
intro 985
mp 861 373 986
intro 987
gen 988
mp 152 857 989
intro 990
dne 991
mp 815 373 992
intro 993
= 107 1
= 107 108
= 1 961
+ 17 0
add0 17
law 999
refl 998
law 1001
subst 997 998 17 1000 1002
subst 996 0 1 579 1003
subst 995 25 5 373 1004
mp 37 373 1005
intro 1006
dne 1007
mp 815 373 1008
intro 1009
mp 148 994 1010
intro 1011
dne 1012
mp 815 373 1013
intro 1014
gen 1015
mp 102 373 1016
intro 1017
dne 1018
intro 1019
intro 1020
gen 1021
gen 1022
mp 166 855 1023
intro 1024
= 149 0
imp 1026 89
= 6 149
imp 1028 89
all 1029
imp 1030 89
imp 1027 1031
imp 154 1032
all 1033
= 0 0
imp 1035 89
= 0 149
imp 1037 89
all 1038
imp 1039 89
imp 1036 1040
ind 154
mp 1035 373 669
intro 1043
dne 1044
intro 1045
mp 1041 1042 1046
= 149 149
spec 1029 1 373
refl 149
law 1050
mp 1048 1049 1051
intro 1052
intro 1053
intro 1054
gen 1055
mp 1034 1047 1056
mp 155 1025 1057
intro 1058
nz 1
law 1060
+ 5 149
= 1062 919
+ 1 6
= 1064 917
= 6 0
imp 1065 1066
+ 1 157
= 1068 13
= 157 5
imp 1069 1070
all 1071
spec 46 149 373
spec 1072 0 1073
spec 1067 5 1074
+ 17 6
= 1076 1
+ 157 5
= 1078 1
= 1 998
add0 5
law 1081
refl 919
law 1083
subst 1080 919 5 1082 1084
subst 1079 5 919 1085 373
+ 51 13
= 1 1078
+ 51 17
+ 1089 5
= 1090 1
+ 51 18
= 1092 175
= 25 42
spec 15 5 373
spec 1094 1 1095
refl 947
law 1097
subst 1093 8 13 1096 1098
+ 1089 1
+ 51 25
= 1100 1101
spec 949 5 950
spec 1102 1 1103
subst 1091 947 1087 1099 1104
= 1078 13
= 157 1
spec 1094 51 1095
+ 17 51
= 1 1109
= 1109 1
s 998
= 1112 149
refl 920
law 1114
subst 1113 919 5 1082 1115
addS 5 0
law 1117
subst 1111 920 6 1116 1118
refl 914
law 1120
subst 1110 914 6 1119 1121
subst 1107 914 884 1108 1122
refl 7
law 1124
subst 1106 6 884 1123 1125
subst 1079 946 1087 1105 1126
subst 1088 7 1087 1127 1125
+ 5 175
+ 17 884
= 1130 1
+ 17 175
= 1132 1101
+ 107 8
+ 5 108
= 1134 1135
all 1136
spec 34 5 373
spec 1137 51 1138
spec 1133 1 1139
subst 1131 947 1087 1099 1140
= 1076 25
refl 1062
law 1143
subst 1142 149 175 933 1144
subst 1077 1129 1087 1141 1145
subst 1077 1087 7 1128 1146
subst 1077 7 919 1086 1147
mp 1063 1075 1148
mp 1026 1061 1149
mp 89 373 1150
intro 1151
gen 1152
mp 143 373 1153
intro 1154
dne 1155
intro 1156
gen 1157
mp 146 1059 1158
intro 1159
* 217 107
+ 1161 1
= 1162 128
imp 1163 89
all 1164
imp 1165 89
* 284 122
+ 1167 1
= 1168 1161
imp 1169 89
all 1170
imp 1171 89
* 5 107
* 122 1
+ 1173 1174
+ 1161 1175
= 1176 128
spec 1170 1175 373
* 17 122
+ 1179 64
+ 1167 1180
* 1 107
= 1181 1182
+ 217 5
= 1 217
+ 284 17
= 1 1186
refl 1184
law 1188
subst 1187 1184 122 373 1189
refl 122
law 1191
subst 1185 122 1184 1190 1192
* 1186 5
+ 1179 1194
+ 1167 1195
* 1186 1
= 1196 1197
= 1 888
refl 108
law 1200
subst 1199 108 17 373 1201
subst 866 17 108 1202 873
= 1196 1
* 1 217
* 107 217
+ 1173 1206
+ 1205 1207
+ 64 1208
* 1184 108
* 1186 888
= 1 1211
= 1211 1
+ 5 217
* 1214 877
+ 17 284
+ 5 122
* 1216 1217
= 1218 1
+ 64 1173
+ 1205 1206
+ 1220 1221
* 5 17
+ 1223 1179
* 5 284
* 122 284
+ 1225 1226
+ 1224 1227
= 1228 1
+ 1173 1221
+ 64 1230
+ 1179 1227
+ 1223 1232
+ 1223 1
= 1233 1234
+ 1225 1
+ 1179 1236
+ 1179 1
+ 1225 1238
= 1237 1239
+ 1206 8
+ 1206 1
+ 5 1242
= 1241 1243
all 1244
spec 34 1173 373
spec 1245 1205 1246
spec 1240 1206 1247
refl 1231
law 1249
subst 1235 1230 1208 1248 1250
+ 1224 1
+ 1223 1238
= 1252 1253
* 17 107
+ 1255 5
+ 1256 1
+ 1255 8
= 1257 1258
all 1259
spec 23 64 373
spec 1260 1173 1261
spec 1254 1221 1262
subst 1229 1231 1209 1251 1263
* 5 877
* 217 877
+ 1265 1266
* 17 1217
* 284 1217
+ 1268 1269
= 1270 1
+ 1220 1266
+ 1224 1269
= 1273 1252
= 1269 1
* 217 1
+ 1276 1161
* 284 5
+ 1278 1167
= 1279 1
+ 1205 1161
+ 1225 1167
= 1282 1236
* 284 1
* 1 284
= 1284 1285
spec 66 217 373
spec 1286 107 1287
refl 1281
law 1289
subst 1283 1161 1206 1288 1290
+ 1 1167
= 1279 1292
spec 1286 1 1287
refl 1277
law 1295
subst 1293 1276 1205 1294 1296
subst 1280 1281 1221 1291 1297
* 284 8
+ 1278 1284
= 1299 1300
* 318 8
* 318 5
* 318 1
+ 1303 1304
= 1302 1305
all 1306
spec 74 217 373
spec 1307 1 1308
spec 1301 107 1309
subst 1275 1277 1221 1298 1310
refl 1272
law 1312
subst 1274 1266 1221 1311 1313
+ 1 1269
= 1270 1315
= 1268 1
+ 59 1173
+ 69 1179
+ 1 1179
= 1319 1320
* 1 17
= 70 1322
spec 66 5 373
spec 1323 1 1324
refl 1318
law 1326
subst 1321 59 64 1325 1327
* 107 8
+ 130 275
= 1329 1330
all 1331
spec 74 5 373
spec 1332 1 1333
spec 72 107 1334
subst 1317 1318 1220 1328 1335
refl 1267
law 1337
subst 1316 1265 1220 1336 1338
subst 1271 1272 1222 1314 1339
* 1216 1
+ 70 1284
= 1341 1342
* 865 1
+ 275 59
= 1344 1345
all 1346
spec 80 5 373
spec 1347 217 1348
spec 1343 877 1349
subst 1219 1267 1222 1340 1350
subst 1219 1222 1209 1264 1351
* 1214 108
* 1216 888
= 1354 1341
refl 1353
law 1356
subst 1355 108 877 894 1357
* 1 888
= 1211 1359
+ 284 1
+ 1 284
= 1361 1362
spec 15 217 373
spec 1363 5 1364
refl 1210
law 1366
subst 1360 1184 1214 1365 1367
subst 1213 1353 1215 1358 1368
subst 1213 1215 1209 1352 1369
subst 1212 1210 1209 1370 1367
+ 1205 1173
+ 64 1372
+ 1206 1373
+ 1225 1179
+ 1223 1375
+ 1226 1376
= 1377 1
+ 1206 1372
+ 64 1379
+ 1226 1375
+ 1223 1381
= 1382 1234
= 1381 1
+ 1206 1173
+ 1205 1385
+ 1226 1179
+ 1225 1387
= 1388 1236
+ 1226 1
+ 1 1226
= 1390 1391
spec 15 1206 373
spec 1392 1173 1393
refl 1386
law 1395
subst 1389 1385 1207 1394 1396
+ 1226 1236
+ 1225 1390
= 1398 1399
* 217 318
+ 1401 8
+ 1401 1
+ 5 1403
= 1402 1404
all 1405
spec 34 1206 373
spec 1406 1205 1407
spec 1400 1173 1408
subst 1384 1386 1208 1397 1409
refl 1380
law 1411
subst 1383 1379 1208 1410 1412
+ 1226 1234
+ 1223 1390
= 1414 1415
spec 1406 64 1407
spec 1416 1372 1417
subst 1378 1380 1209 1413 1418
* 1184 1
+ 1173 1420
+ 1206 1421
+ 1226 1195
= 1423 1390
= 1195 1
+ 64 1205
+ 1173 1426
+ 1223 1225
+ 1179 1428
= 1429 1
+ 1173 1205
+ 64 1431
+ 1179 1225
+ 1223 1433
= 1434 1234
= 1238 1320
spec 15 1173 373
spec 1436 1205 1437
refl 1432
law 1439
subst 1435 1431 1372 1438 1440
+ 1179 1234
= 1442 1253
spec 1245 64 1246
spec 1443 1205 1444
subst 1430 1432 1373 1441 1445
= 1195 1238
= 1194 1
* 1214 1
* 1216 5
= 1450 1
+ 59 1276
+ 69 1278
= 1453 1
+ 64 1276
+ 1223 1278
= 1456 1234
refl 1455
law 1458
subst 1457 1276 1205 1294 1459
+ 1 1278
= 1453 1461
refl 1452
law 1463
subst 1462 59 64 1325 1464
subst 1454 1455 1426 1460 1465
spec 1343 1 1349
subst 1451 1452 1426 1466 1467
= 1194 64
refl 1420
law 1470
subst 1469 1184 1214 1365 1471
subst 1448 1449 1426 1468 1472
refl 1421
law 1474
subst 1447 1420 1426 1473 1475
subst 1425 1427 1373 1446 1476
refl 1422
law 1478
subst 1424 1421 1373 1477 1479
+ 1 1195
= 1196 1481
+ 1161 1421
refl 1483
law 1484
subst 1482 1161 1206 1288 1485
subst 1204 1422 1374 1480 1486
subst 1204 1374 1209 1419 1487
subst 1204 1209 1210 1371 1488
subst 1198 108 17 1203 1489
subst 1183 1184 122 1193 1490
mp 1177 1178 1491
intro 1492
mp 1172 373 1493
intro 1494
gen 1495
mp 111 373 1496
intro 1497
dne 1498
mp 1166 373 1499
intro 1500
gen 1501
mp 126 373 1502
intro 1503
dne 1504
intro 1505
intro 1506
gen 1507
gen 1508
gen 1509
gen 1510
mp 140 1160 1511
intro 1512
+ 122 8
= 1514 17
spec 779 8 373
+ 217 18
= 1517 1
= 1517 13
= 1 122
+ 217 17
= 1 1521
refl 888
law 1523
subst 1522 888 107 373 1524
refl 107
law 1526
subst 1520 107 888 1525 1527
+ 1 1217
+ 888 1
+ 1521 5
= 1 1531
= 1531 1
+ 1217 1
+ 17 217
+ 1535 5
= 1536 1
+ 5 891
spec 1137 1 1138
spec 32 122 1539
+ 5 123
+ 17 1184
= 1542 25
+ 1 217
= 637 1544
spec 15 122 373
spec 1545 1 1546
refl 1541
law 1548
subst 1543 123 891 1547 1549
+ 1535 1
+ 17 637
= 1551 1552
+ 865 1
= 1554 1134
all 1555
spec 23 5 373
spec 1556 122 1557
spec 1553 1 1558
subst 1537 1541 1538 1550 1559
subst 1537 1538 1529 1540 1560
= 1531 13
spec 1545 5 1546
refl 1530
law 1564
subst 1562 888 1217 1563 1565
subst 1533 1534 1529 1561 1566
subst 1532 1530 1529 1567 1565
+ 122 13
+ 5 17
+ 217 1570
= 1571 1
+ 1 888
+ 5 1521
= 1574 8
refl 1573
law 1576
subst 1575 888 1217 1563 1577
+ 284 8
+ 5 1361
= 1579 1580
all 1581
spec 34 122 373
spec 1582 1 1583
spec 903 5 1584
subst 1572 1573 1529 1578 1585
= 1517 637
refl 1514
law 1588
subst 1587 8 13 1096 1589
subst 1518 1569 1529 1586 1590
subst 1518 1529 1530 1568 1591
subst 1519 888 107 1528 1592
subst 1518 108 17 1203 1593
mp 1515 1516 1594
intro 1595
mp 781 373 1596
intro 1597
gen 1598
mp 111 373 1599
intro 1600
dne 1601
mp 734 373 1602
intro 1603
gen 1604
mp 111 373 1605
intro 1606
dne 1607
intro 1608
intro 1609
gen 1610
gen 1611
gen 1612
mp 121 1513 1613
intro 1614
= 919 1
spec 101 0 373
= 998 1
subst 1618 5 1 373 1082
mp 1616 1617 1619
intro 1620
intro 1621
gen 1622
gen 1623
mp 106 1615 1624
intro 1625
spec 95 1 373
spec 3 1 373
mp 3 1627 1628
intro 1629
gen 1630
mp 98 1626 1631
intro 1632
= 917 1
spec 90 0 373
mp 1634 1635 923
intro 1636
gen 1637
mp 93 1633 1638
intro 1639
* 69 149
* 5 149
* 17 1642
= 1641 1643
imp 84 1644
all 1645
* 59 0
* 1 0
* 5 1648
= 1647 1649
ind 84
* 69 0
= 1652 1
* 5 0
= 683 70
= 1 1654
mul0 1
law 1657
refl 1648
law 1659
subst 1656 1648 0 1658 1660
refl 1654
law 1662
subst 1655 0 1648 1661 1663
= 1 683
mul0 5
law 1666
subst 1665 1654 0 1667 1663
subst 660 1654 1649 1664 1668
mul0 59
law 1670
subst 1653 0 1649 1669 1671
mp 1650 1651 1672
* 107 17
* 1674 6
= 1675 1
+ 82 69
* 1674 5
+ 1678 1674
= 1679 1
+ 83 69
* 107 69
+ 1682 1674
= 1683 1
+ 59 5
* 17 1685
+ 69 17
* 107 1687
= 1688 275
* 17 6
= 1 1690
mulS 5 1
law 1692
refl 1642
law 1694
subst 1691 1642 1685 1693 1695
refl 1686
law 1697
subst 1689 1685 1642 1696 1698
= 1 1688
+ 69 1
* 107 1701
+ 1682 275
= 1702 1703
* 122 8
+ 652 1174
= 1705 1706
all 1707
spec 74 17 373
spec 1708 59 1709
spec 1704 5 1710
subst 1700 1686 1681 1711 1698
subst 1684 1686 1643 1699 1712
+ 1 1674
= 1679 1714
refl 1677
law 1716
subst 1715 82 83 373 1717
subst 1680 1681 1643 1713 1718
mulS 69 1
law 1720
subst 1676 1677 1643 1719 1721
intro 1722
gen 1723
mp 1646 1673 1724
gen 1725
gen 1726
mp 87 1640 1727
intro 1728
+ 107 17
* 1730 5
= 1731 1
* 1 18
* 5 1730
= 1734 1
+ 1322 64
+ 1173 1223
= 1737 1
+ 70 64
+ 130 1223
= 1740 614
spec 66 1 373
spec 65 5 1742
refl 1739
law 1744
subst 1741 64 59 1743 1745
+ 1 1223
= 1737 1747
spec 65 17 1742
refl 1736
law 1750
subst 1748 1322 70 1749 1751
subst 1738 1739 77 1746 1752
* 5 108
+ 1173 59
= 1754 1755
spec 74 1 373
spec 73 17 1757
spec 1756 5 1758
subst 1735 1736 77 1753 1759
* 1730 1
* 1 1730
= 1761 1762
spec 66 18 373
spec 1763 1 1764
subst 1732 1733 77 1760 1765
gen 1766
gen 1767
gen 1768
mp 81 1729 1769
intro 1770
* 17 1062
* 17 149
+ 69 1773
= 1772 1774
imp 72 1775
all 1776
* 5 917
+ 59 1654
= 1778 1779
ind 72
* 17 919
= 1782 1
= 69 1
+ 59 0
+ 69 0
= 1786 1701
refl 1785
law 1788
subst 1787 0 1654 1668 1789
= 1 1786
add0 59
law 1792
subst 1791 1785 59 1793 1789
subst 1784 1785 1779 1790 1794
= 1782 70
refl 1778
law 1797
subst 1796 917 1 923 1798
subst 1783 59 1779 1795 1799
mp 1780 1781 1800
* 107 1076
= 1802 1
* 17 9
s 18
* 107 1805
= 1806 1
+ 68 17
* 107 18
+ 1809 107
= 1810 1
+ 71 17
+ 1674 130
+ 1813 107
= 1814 1
+ 70 17
+ 69 1816
+ 130 107
+ 1674 1818
+ 1674 1
= 1819 1820
* 107 6
= 1 1822
mulS 17 1
law 1824
refl 1773
law 1826
subst 1823 1773 1816 1825 1827
refl 1817
law 1829
subst 1821 1816 1773 1828 1830
+ 1813 1
+ 1674 614
= 1832 1833
* 122 107
+ 1835 5
+ 1836 1
+ 1835 8
= 1837 1838
all 1839
spec 23 69 373
spec 1840 70 1841
spec 1834 17 1842
subst 1815 1817 1774 1831 1843
= 1810 877
refl 1808
law 1846
subst 1845 68 71 373 1847
subst 1811 1812 1774 1844 1848
mulS 17 8
law 1850
subst 1807 1808 1774 1849 1851
= 1802 275
addS 5 1
law 1854
refl 1772
law 1856
subst 1853 1062 9 1855 1857
subst 1803 1804 1774 1852 1858
intro 1859
gen 1860
mp 1777 1801 1861
gen 1862
gen 1863
mp 75 1771 1864
intro 1865
* 149 5
= 1642 1867
imp 65 1868
all 1869
= 1648 48
ind 65
= 1654 1
subst 599 48 0 597 601
subst 1873 0 48 1874 1658
mp 1871 1872 1875
= 1690 1
= 1687 1
+ 64 5
* 6 17
= 1 1880
spec 62 1 373
spec 61 5 1882
refl 1867
law 1884
subst 1881 1867 1879 1883 1885
= 1687 42
refl 1685
law 1888
subst 1887 59 64 373 1889
subst 1878 1879 1867 1886 1890
subst 1877 1685 1867 1891 1693
intro 1892
gen 1893
mp 1870 1876 1894
gen 1895
mp 67 1866 1896
intro 1897
* 6 149
+ 1642 149
= 1899 1900
imp 61 1901
all 1902
* 149 0
+ 1648 0
= 1904 1905
ind 61
* 6 0
= 1908 1
+ 1654 0
= 1 1910
add0 1648
law 1912
refl 1905
law 1914
subst 1911 1905 1648 1913 1915
subst 660 1648 1905 1916 1661
mul0 149
law 1918
subst 1909 0 1905 1917 1919
mp 1906 1907 1920
* 157 6
= 1922 1
+ 58 6
* 157 5
+ 1925 157
= 1926 1
+ 60 6
+ 69 5
+ 1929 157
= 1930 1
+ 60 5
s 1932
+ 1929 17
s 1934
= 1935 1
+ 1685 1
s 1937
+ 1687 5
s 1939
= 1940 1
+ 1685 149
+ 1687 6
= 1943 1064
refl 1942
law 1945
subst 1944 1685 1642 1696 1946
= 1 1943
addS 1685 1
law 1949
subst 1948 1942 1938 1950 1946
subst 1941 1942 1900 1947 1951
= 1935 149
+ 1929 1
+ 1701 5
= 1954 1955
+ 1674 5
+ 1957 1
+ 1820 5
= 1958 1959
all 1960
spec 29 59 373
spec 1961 1 1962
spec 1956 5 1963
refl 1933
law 1965
subst 1953 1932 1937 1964 1966
subst 1936 1938 1900 1952 1967
addS 60 5
law 1969
subst 1931 1933 1900 1968 1970
= 1926 1068
refl 1924
law 1973
subst 1972 58 60 373 1974
subst 1927 1928 1900 1971 1975
mulS 6 1
law 1977
subst 1923 1924 1900 1976 1978
intro 1979
gen 1980
mp 1903 1921 1981
gen 1982
mp 63 1898 1983
intro 1984
* 51 149
= 1986 149
imp 56 1987
all 1988
* 51 0
= 1990 0
ind 56
mul0 51
law 1993
mp 1991 1992 1994
* 51 6
= 1996 1
+ 55 51
* 51 5
+ 1999 51
= 2000 1
+ 55 0
s 2002
+ 1999 0
s 2004
= 2005 1
s 55
s 1999
= 2008 149
refl 2007
law 2010
subst 2009 55 1 373 2011
= 2005 149
add0 55
law 2014
refl 2003
law 2016
subst 2013 2002 55 2015 2017
subst 2006 2007 149 2012 2018
addS 55 0
law 2020
subst 2001 2003 149 2019 2021
mulS 51 1
law 2023
subst 1997 1998 149 2022 2024
intro 2025
gen 2026
mp 1989 1995 2027
mp 57 1985 2028
intro 2029
= 738 1
+ 1648 1
+ 1654 5
= 2033 1
= 2033 13
refl 2032
law 2036
subst 2035 1648 0 1658 2037
subst 2034 2 1 1628 2038
mulS 1 0
law 2040
subst 2031 2032 1 2039 2041
gen 2042
mp 54 2030 2043
intro 2044
* 0 149
= 2046 0
imp 49 2047
all 2048
* 0 0
= 2050 0
ind 49
mul0 0
law 2053
mp 2051 2052 2054
* 0 6
= 2056 1
+ 48 0
+ 598 0
= 2059 1
add0 48
law 2061
subst 2060 48 0 373 2062
mulS 0 1
law 2064
subst 2057 2058 0 2063 2065
intro 2066
gen 2067
mp 2049 2055 2068
mp 50 2045 2069
intro 2070
= 108 25
= 107 17
imp 2072 2073
= 123 8
= 122 5
imp 2075 2076
all 2077
spec 40 17 373
spec 2078 5 2079
spec 2074 1 2080
= 865 1
+ 5 107
= 2083 1
spec 14 5 912
subst 2084 13 8 2085 373
= 108 877
spec 15 17 373
spec 2087 1 2088
subst 2082 42 8 2086 2089
mp 36 2081 2090
intro 2091
gen 2092
gen 2093
gen 2094
mp 47 2071 2095
intro 2096
+ 17 149
= 2098 1062
imp 2099 37
imp 38 2100
all 2101
= 919 917
imp 2103 99
ind 38
subst 1618 917 1 923 373
subst 307 919 1 2106 1085
intro 2107
mp 2104 2105 2108
s 25
= 2110 9
inj 25 8
law 2112
s 865
= 2114 1
+ 107 6
= 2116 1
subst 2117 1062 9 1855 373
= 1 2116
addS 17 1
law 2120
refl 2098
law 2122
subst 2119 2098 2110 2121 2123
subst 2115 2098 9 2118 2124
mp 2111 2113 2125
mp 36 373 2126
intro 2127
intro 2128
gen 2129
mp 2102 2109 2130
gen 2131
gen 2132
mp 41 2097 2133
intro 2134
+ 107 18
= 2136 1
+ 1730 5
= 2138 1
+ 1570 1
+ 17 107
+ 2141 1
+ 17 108
= 2142 2143
spec 1556 17 1557
spec 2144 1 2145
= 2138 13
spec 2087 5 2088
refl 19
law 2149
subst 2147 18 1570 2148 2150
subst 2139 2140 31 2146 2151
= 1 2138
+ 1730 1
+ 107 25
= 2154 2155
= 1530 1514
all 2157
spec 23 17 373
spec 2158 5 2159
spec 2156 1 2160
subst 2153 19 20 2161 2150
subst 2137 19 31 2152 2162
gen 2163
gen 2164
gen 2165
mp 35 2135 2166
intro 2167
+ 17 13
+ 865 17
= 1 2170
spec 2158 1 2159
spec 1555 5 2172
refl 26
law 2174
subst 2171 26 2169 2173 2175
= 2136 108
refl 20
law 2178
subst 2177 8 13 1096 2179
subst 2137 2169 26 2176 2180
subst 2139 20 26 2181 2161
gen 2182
gen 2183
gen 2184
mp 30 2168 2185
intro 2186
+ 18 149
+ 17 1062
= 2188 2189
imp 21 2190
all 2191
+ 8 0
+ 5 917
= 2193 2194
ind 21
+ 18 0
= 2197 1
= 18 25
= 1 919
refl 917
law 2201
subst 2200 917 1 923 2202
refl 8
law 2204
subst 2199 1 917 2203 2205
add0 8
law 2207
subst 2198 8 2194 2206 2208
mp 2195 2196 2209
+ 1730 6
= 2211 1
s 19
s 2138
= 2214 1
s 20
s 2136
= 2217 1
+ 17 9
+ 107 1805
= 2220 108
= 1 1076
subst 2222 1062 9 1855 1144
refl 2219
law 2224
subst 2221 9 1062 2223 2225
= 1 2220
addS 17 8
law 2228
subst 2227 2219 2216 2229 2225
subst 2218 2219 2189 2226 2230
= 2214 149
refl 2213
law 2233
subst 2232 19 20 373 2234
subst 2215 2216 2189 2231 2235
addS 18 1
law 2237
subst 2212 2213 2189 2236 2238
intro 2239
gen 2240
mp 2192 2210 2241
gen 2242
gen 2243
mp 24 2187 2244
intro 2245
+ 149 5
= 1062 2247
imp 14 2248
all 2249
= 917 2
ind 14
+ 0 5
= 1 2253
refl 2
law 2255
subst 2254 2 1 1628 2256
subst 1616 1 2 2257 923
mp 2251 2252 2258
= 1805 1
s 13
+ 6 17
= 1 2262
spec 11 1 373
spec 10 5 2264
refl 2247
law 2266
subst 2263 2247 2261 2265 2267
= 1805 149
refl 9
law 2270
subst 2269 8 13 373 2271
subst 2260 2261 2247 2268 2272
subst 1077 9 2247 2273 1855
intro 2274
gen 2275
mp 2250 2259 2276
gen 2277
mp 16 2246 2278
intro 2279
+ 6 149
s 1062
= 2281 2282
imp 10 2283
all 2284
+ 149 0
= 2286 918
ind 10
+ 6 0
= 2289 1
subst 1028 1 917 2203 1051
add0 149
law 2292
subst 2290 149 918 2291 2293
mp 2287 2288 2294
+ 157 6
= 2296 1
s 7
s 1078
= 2299 1
s 9
s 1805
= 2302 149
refl 2301
law 2304
subst 2303 9 1062 2223 2305
= 2299 149
refl 2298
law 2308
subst 2307 7 9 373 2309
subst 2300 2301 2282 2306 2310
addS 6 1
law 2312
subst 2297 2298 2282 2311 2313
intro 2314
gen 2315
mp 2285 2295 2316
gen 2317
mp 12 2280 2318
intro 2319
+ 0 149
= 2321 149
imp 3 2322
all 2323
+ 0 0
= 2325 0
ind 3
add0 0
law 2328
mp 2326 2327 2329
+ 0 6
= 2331 1
s 2
s 2253
= 2334 149
refl 2333
law 2336
subst 2335 2 1 373 2337
addS 0 1
law 2339
subst 2332 2333 149 2338 2340
intro 2341
gen 2342
mp 2324 2330 2343
mp 4 2320 2344"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)))) → False)) → False) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n2))))))) → (((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → ((∃ n5 : Nat, ((n4 * n5) = n0)) → (∃ n5 : Nat, ((n4 * n5) = n3))))))) → (n2 = n3))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Replay
open Peanis

theorem paProof :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨certificate, verified⟩

theorem paSound (ρ : Env) : Holds ρ target :=
  accept_sound verified ρ

theorem paConsistent : ¬ Derives .pa [] .bot :=
  consistent .pa

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent

open Lean in
run_cmd do
  for n in [``verified, ``paProof, ``paSound, ``paConsistent] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"

end Replay
