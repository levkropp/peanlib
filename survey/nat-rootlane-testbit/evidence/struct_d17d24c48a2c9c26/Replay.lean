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
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 5 2
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
s 32
+ 72 3
s 39
* 74 5
s 75
= 73 76
imp 77 9
all 78
imp 79 9
* 3 76
+ 81 32
= 13 82
imp 83 9
all 84
imp 85 9
imp 86 9
imp 80 87
imp 88 9
imp 89 9
imp 71 90
imp 91 9
imp 92 9
imp 22 93
imp 94 9
imp 95 9
all 96
imp 97 9
imp 98 9
all 99
imp 100 9
= 73 5
imp 102 9
all 103
imp 104 9
imp 101 105
all 106
v n8
= 24 108
imp 109 9
all 110
imp 111 9
imp 112 68
all 113
all 114
v n5
s 116
+ 117 3
s 25
* 119 5
s 120
= 118 121
imp 122 9
all 123
imp 124 9
* 3 121
+ 126 116
= 13 127
imp 128 9
all 129
imp 130 9
imp 131 9
imp 125 132
imp 133 9
imp 134 9
imp 115 135
imp 136 9
imp 137 9
imp 22 138
imp 139 9
imp 140 9
all 141
imp 142 9
imp 143 9
all 144
imp 145 9
= 13 0
= 5 0
imp 147 148
+ 1 3
= 150 32
imp 151 9
all 152
imp 153 9
= 31 39
imp 155 9
all 156
imp 157 9
* 32 13
+ 159 3
= 160 116
imp 161 9
imp 158 162
imp 163 9
imp 164 9
all 165
imp 166 9
imp 154 167
imp 168 9
imp 149 169
imp 170 9
= 2 0
= 3 5
imp 172 173
= 150 2
imp 175 9
all 176
imp 177 9
= 31 2
imp 179 9
all 180
imp 181 9
* 2 3
+ 183 5
= 184 13
imp 185 9
all 186
imp 187 9
imp 188 9
imp 182 189
imp 190 9
imp 178 191
imp 192 9
imp 174 193
imp 194 9
= 3 0
imp 195 196
imp 171 197
imp 146 198
all 199
all 200
all 201
imp 107 202
all 203
all 204"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 142 5
imp 156 76
all 157
imp 158 76
imp 86 76
imp 159 160
all 161
all 162
= 1 0
imp 164 76
s 1
= 5 166
imp 167 76
all 168
imp 169 76
imp 165 170
all 171
imp 90 76
= 8 17
imp 174 76
all 175
imp 176 76
imp 173 177
all 178
all 179
imp 160 159
imp 90 181
all 182
all 183
imp 177 86
imp 90 185
all 186
all 187
s 0
+ 189 1
= 190 5
imp 191 76
all 192
imp 193 76
imp 194 170
all 195
= 7 17
imp 197 76
all 198
imp 199 76
imp 173 200
all 201
all 202
s 109
+ 204 1
v n5
s 206
= 205 207
imp 208 76
all 209
imp 210 76
* 204 5
+ 212 94
= 213 206
* 204 1
+ 215 17
= 216 206
imp 217 177
imp 214 218
imp 211 219
all 220
all 221
all 222
all 223
all 224
all 225
s 94
+ 227 1
= 228 206
imp 229 76
all 230
imp 231 76
* 109 94
+ 233 17
= 234 206
imp 235 76
imp 232 236
imp 237 76
= 7 206
imp 239 76
all 240
imp 241 76
* 109 5
+ 243 1
= 244 206
imp 245 76
imp 242 246
imp 247 76
= 94 5
= 17 1
imp 250 76
imp 249 251
imp 252 76
imp 248 253
imp 238 254
all 255
all 256
all 257
all 258
all 259
all 260
= 17 0
= 5 94
imp 262 263
= 190 94
imp 265 76
all 266
imp 267 76
= 142 94
imp 269 76
all 270
imp 271 76
* 94 1
+ 273 17
= 274 109
imp 275 76
all 276
imp 277 76
imp 278 76
imp 272 279
imp 280 76
imp 268 281
imp 282 76
imp 264 283
imp 284 76
= 1 94
imp 262 286
= 7 94
imp 288 76
all 289
imp 290 76
+ 273 5
= 292 109
imp 293 76
all 294
imp 295 76
imp 296 76
imp 291 297
imp 298 76
imp 268 299
imp 300 76
imp 287 301
imp 302 76
imp 303 86
imp 285 304
all 305
all 306
all 307
all 308
= 5 0
imp 310 164
= 190 17
imp 312 76
all 313
imp 314 76
+ 63 5
= 316 0
imp 317 76
all 318
imp 319 76
imp 320 76
imp 200 321
imp 322 76
imp 315 323
imp 324 76
imp 311 325
imp 326 76
imp 327 164
all 328
all 329
imp 262 310
= 7 109
imp 332 76
all 333
imp 334 76
* 94 17
+ 336 1
= 337 109
imp 338 76
imp 335 339
imp 340 76
imp 341 76
all 342
imp 343 76
imp 268 344
imp 345 76
imp 331 346
imp 347 76
imp 262 164
+ 130 1
= 350 109
imp 351 76
imp 335 352
imp 353 76
imp 354 76
all 355
imp 356 76
imp 268 357
imp 358 76
imp 349 359
imp 360 76
imp 361 86
imp 348 362
all 363
all 364
all 365
all 366
+ 62 1
= 368 94
imp 369 76
imp 291 370
imp 371 76
imp 372 348
all 373
all 374
all 375
all 376
s 189
+ 378 1
* 189 5
s 380
= 379 381
imp 382 76
all 383
imp 384 76
* 1 381
+ 386 189
= 17 387
imp 388 76
all 389
imp 390 76
imp 391 76
imp 385 392
imp 393 76
v n8
= 142 395
imp 396 76
all 397
imp 398 76
* 141 94
s 400
= 7 401
imp 402 76
all 403
imp 404 76
* 1 401
+ 406 5
= 109 407
imp 408 76
all 409
imp 410 76
imp 411 76
imp 405 412
imp 413 76
* 5 378
s 415
+ 416 1
s 141
* 418 94
s 419
= 417 420
imp 421 76
all 422
imp 423 76
* 1 420
+ 425 415
= 109 426
imp 427 76
all 428
imp 429 76
imp 430 76
imp 424 431
imp 432 76
imp 414 433
imp 399 434
all 435
all 436
+ 207 1
v n6
s 439
* 440 5
s 441
= 438 442
imp 443 76
all 444
imp 445 76
* 1 442
+ 447 206
= 17 448
imp 449 76
all 450
imp 451 76
imp 452 76
imp 446 453
imp 454 76
imp 455 76
imp 437 456
imp 457 76
imp 458 76
imp 394 459
imp 460 76
imp 461 76
all 462
imp 463 76
imp 464 76
all 465
imp 466 76
= 438 94
imp 468 76
all 469
imp 470 76
= 337 206
imp 472 76
imp 335 473
imp 474 76
imp 475 76
all 476
imp 477 76
imp 268 478
imp 479 76
imp 331 480
imp 481 76
= 378 0
= 1 5
imp 483 484
= 190 378
imp 486 76
all 487
imp 488 76
= 7 378
imp 490 76
all 491
imp 492 76
* 378 1
+ 494 5
= 495 17
imp 496 76
all 497
imp 498 76
imp 499 76
imp 493 500
imp 501 76
imp 489 502
imp 503 76
imp 485 504
imp 505 76
imp 506 164
imp 482 507
imp 471 508
imp 467 509
all 510
all 511
all 512
all 513
all 514
v n9
= 142 516
imp 517 76
all 518
imp 519 76
imp 520 434
all 521
all 522
+ 440 1
v n7
s 525
* 526 5
s 527
= 524 528
imp 529 76
all 530
imp 531 76
* 1 528
+ 533 439
= 17 534
imp 535 76
all 536
imp 537 76
imp 538 76
imp 532 539
imp 540 76
imp 541 76
imp 523 542
imp 543 76
imp 544 76
imp 394 545
imp 546 76
imp 547 76
all 548
imp 549 76
imp 550 76
all 551
imp 552 76
= 524 109
imp 554 76
all 555
imp 556 76
= 94 0
imp 558 262
= 190 109
imp 560 76
all 561
imp 562 76
+ 233 1
= 564 439
imp 565 76
imp 242 566
imp 567 76
imp 568 76
all 569
imp 570 76
imp 563 571
imp 572 76
imp 559 573
imp 574 76
= 1 17
imp 483 576
= 495 94
imp 578 76
all 579
imp 580 76
imp 581 76
imp 493 582
imp 583 76
imp 489 584
imp 585 76
imp 577 586
imp 587 76
imp 588 164
imp 575 589
imp 557 590
imp 553 591
v n10
= 142 593
imp 594 76
all 595
imp 596 76
imp 597 434
all 598
all 599
+ 526 1
s 395
* 602 5
s 603
= 601 604
imp 605 76
all 606
imp 607 76
* 1 604
+ 609 525
= 17 610
imp 611 76
all 612
imp 613 76
imp 614 76
imp 608 615
imp 616 76
imp 617 76
imp 600 618
imp 619 76
imp 620 76
imp 394 621
imp 622 76
imp 623 76
all 624
imp 625 76
imp 626 76
all 627
imp 628 76
= 601 206
imp 630 76
all 631
imp 632 76
= 109 0
imp 634 310
= 190 206
imp 636 76
all 637
imp 638 76
= 7 439
imp 640 76
all 641
imp 642 76
* 206 17
+ 644 1
= 645 525
imp 646 76
imp 643 647
imp 648 76
imp 649 76
all 650
imp 651 76
imp 639 652
imp 653 76
imp 635 654
imp 655 76
imp 656 507
imp 633 657
imp 629 658
all 659
v n11
= 142 661
imp 662 76
all 663
imp 664 76
imp 665 434
all 666
all 667
s 516
* 669 5
s 670
= 438 671
imp 672 76
all 673
imp 674 76
* 1 671
+ 676 206
= 17 677
imp 678 76
all 679
imp 680 76
imp 681 76
imp 675 682
imp 683 76
imp 684 76
imp 668 685
imp 686 76
imp 687 76
imp 394 688
imp 689 76
imp 690 76
all 691
imp 692 76
imp 693 76
all 694
imp 695 76
+ 602 1
= 697 94
imp 698 76
all 699
imp 700 76
= 337 395
imp 702 76
imp 335 703
imp 704 76
imp 705 76
all 706
imp 707 76
imp 268 708
imp 709 76
imp 331 710
imp 711 76
imp 712 507
imp 701 713
imp 696 714
all 715
all 716
+ 669 1
= 718 94
imp 719 76
all 720
imp 721 76
= 337 516
imp 723 76
imp 335 724
imp 725 76
imp 726 76
all 727
imp 728 76
imp 268 729
imp 730 76
imp 331 731
imp 732 76
imp 733 507
imp 722 734
imp 467 735
all 736
all 737
all 738
hyp
spec 514 109 740
spec 739 94 741
spec 717 17 742
spec 660 5 743
spec 592 1 744
mp 467 745 740
= 228 528
imp 747 76
all 748
imp 749 76
+ 533 94
= 17 751
imp 752 76
all 753
imp 754 76
imp 755 76
imp 750 756
imp 757 76
imp 758 76
imp 523 759
imp 760 76
imp 761 76
imp 394 762
imp 763 76
imp 764 76
all 765
imp 766 76
imp 767 76
all 768
imp 769 76
= 524 5
imp 771 76
all 772
imp 773 76
imp 770 774
spec 775 17 740
mp 467 776 740
mp 471 746 777
mp 482 778 740
mp 506 779 740
intro 780
intro 781
intro 782
gen 783
gen 784
gen 785
intro 786
gen 787
gen 788
intro 789
imp 483 164
= 495 0
imp 792 76
all 793
imp 794 76
imp 795 76
imp 493 796
imp 797 76
imp 489 798
imp 799 76
imp 791 800
imp 801 76
imp 802 164
spec 329 378 740
spec 803 1 804
imp 483 86
= 142 378
imp 807 76
all 808
imp 809 76
+ 494 17
= 811 5
imp 812 76
all 813
imp 814 76
imp 815 76
imp 810 816
imp 817 76
imp 489 818
imp 819 76
imp 806 820
imp 821 76
= 0 0
imp 262 823
* 94 0
+ 825 1
= 826 206
imp 827 76
imp 335 828
imp 829 76
imp 830 76
all 831
imp 832 76
imp 268 833
imp 834 76
imp 824 835
imp 836 76
imp 558 164
= 244 439
imp 839 76
imp 242 840
imp 841 76
imp 842 76
all 843
imp 844 76
imp 563 845
imp 846 76
imp 838 847
imp 848 76
imp 849 250
imp 575 850
imp 634 164
* 206 5
+ 853 1
= 854 525
imp 855 76
imp 643 856
imp 857 76
imp 858 76
all 859
imp 860 76
imp 639 861
imp 862 76
imp 852 863
imp 864 76
imp 865 86
imp 656 866
all 867
= 350 395
imp 869 76
imp 335 870
imp 871 76
imp 872 76
all 873
imp 874 76
imp 268 875
imp 876 76
imp 349 877
imp 878 76
imp 879 86
imp 712 880
all 881
all 882
spec 366 109 740
spec 883 17 884
spec 868 5 885
spec 851 0 886
mp 482 887 740
* 17 0
+ 889 109
= 890 109
imp 891 76
imp 471 892
imp 893 76
imp 558 823
* 109 0
+ 896 1
= 897 439
imp 898 76
imp 242 899
imp 900 76
imp 901 76
all 902
imp 903 76
imp 563 904
imp 905 76
imp 895 906
imp 907 76
imp 830 908
imp 842 656
all 910
= 368 525
imp 912 76
imp 291 913
imp 914 76
imp 915 712
all 916
all 917
spec 376 109 740
spec 918 17 919
spec 911 0 920
spec 909 109 921
mp 471 740 740
+ 825 206
= 924 1
+ 0 109
spec 3 109 740
+ 1 206
= 924 928
mul0 17
law 930
refl 890
law 932
subst 929 889 0 931 933
subst 925 926 109 927 934
mp 891 923 935
intro 936
mp 894 922 937
mp 837 888 938
subst 822 5 0 939 740
mp 802 805 940
intro 941
intro 942
intro 943
intro 944
gen 945
gen 946
gen 947
gen 948
gen 949
mp 515 790 950
intro 951
= 0 17
= 0 1
imp 954 76
imp 194 955
spec 162 0 740
spec 956 17 957
= 190 6
imp 959 76
all 960
imp 961 76
= 190 141
imp 963 76
all 964
imp 965 76
imp 159 194
imp 966 967
imp 90 194
imp 315 969
all 970
spec 107 189 740
spec 971 166 972
spec 968 17 973
imp 84 962
spec 148 0 740
spec 975 1 976
spec 84 1 740
mp 84 977 978
mp 962 974 979
mp 291 740 740
intro 981
intro 982
mp 371 740 983
intro 984
dne 985
mp 291 980 986
mp 268 958 987
refl 17
law 989
subst 286 17 0 740 990
mp 953 988 991
intro 992
dne 993
intro 994
mp 331 740 995
spec 342 1 740
mp 372 997 740
intro 998
intro 999
mp 345 996 1000
intro 1001
intro 1002
gen 1003
gen 1004
gen 1005
gen 1006
mp 377 952 1007
intro 1008
imp 262 76
mp 345 740 740
intro 1011
intro 1012
mp 347 740 1013
intro 1014
dne 1015
imp 953 76
= 2 94
imp 1018 76
all 1019
imp 1020 76
imp 955 194
imp 84 1022
spec 183 0 740
spec 1023 17 1024
spec 84 17 740
mp 1021 1025 1026
refl 0
law 1028
subst 164 0 17 740 1029
mp 262 740 1030
intro 1031
mp 1017 1027 1032
mp 268 1016 1033
= 129 206
imp 1035 76
imp 242 1036
imp 1037 76
imp 1038 76
all 1039
imp 558 310
imp 1040 76
imp 563 1042
imp 1043 76
imp 1041 1044
mp 1043 740 740
intro 1046
intro 1047
mp 1045 740 1048
intro 1049
dne 1050
= 0 94
imp 1052 76
= 2 109
imp 1054 76
all 1055
imp 1056 76
spec 1023 94 1024
spec 84 94 740
mp 1057 1058 1059
subst 164 0 94 740 1029
mp 558 740 1061
intro 1062
mp 1053 1060 1063
mp 563 1051 1064
= 94 17
imp 1066 160
= 142 206
imp 1068 76
all 1069
imp 1070 76
+ 233 5
= 1072 206
imp 1073 76
imp 1071 1074
imp 1075 76
= 228 439
imp 1077 76
all 1078
imp 1079 76
* 206 109
+ 1081 17
= 1082 439
imp 1083 76
imp 1080 1084
imp 1085 76
* 206 94
+ 1087 1
= 1088 439
imp 1089 76
imp 643 1090
imp 1091 76
= 109 94
imp 1093 251
imp 1094 76
imp 1092 1095
imp 1086 1096
= 205 525
imp 1098 76
all 1099
imp 1100 76
* 439 206
+ 1102 94
= 1103 525
imp 1104 76
imp 1101 1105
imp 1106 76
= 7 525
imp 1108 76
all 1109
imp 1110 76
* 439 5
+ 1112 1
= 1113 525
imp 1114 76
imp 1111 1115
imp 1116 76
= 206 5
= 94 1
imp 1119 76
imp 1118 1120
imp 1121 76
imp 1117 1122
imp 1107 1123
all 1124
= 228 395
imp 1126 76
all 1127
imp 1128 76
* 525 439
+ 1130 17
= 1131 395
imp 1132 76
imp 1129 1133
imp 1134 76
= 7 395
imp 1136 76
all 1137
imp 1138 76
* 525 5
+ 1140 1
= 1141 395
imp 1142 76
imp 1139 1143
imp 1144 76
= 439 5
imp 1146 251
imp 1147 76
imp 1145 1148
imp 1135 1149
all 1150
all 1151
= 228 516
imp 1153 76
all 1154
imp 1155 76
* 395 94
+ 1157 17
= 1158 516
imp 1159 76
imp 1156 1160
imp 1161 76
= 7 516
imp 1163 76
all 1164
imp 1165 76
* 395 5
+ 1167 1
= 1168 516
imp 1169 76
imp 1166 1170
imp 1171 76
imp 1172 253
imp 1162 1173
all 1174
all 1175
all 1176
= 234 593
imp 1178 76
imp 232 1179
imp 1180 76
= 244 593
imp 1182 76
imp 242 1183
imp 1184 76
imp 1185 253
imp 1181 1186
all 1187
all 1188
all 1189
all 1190
spec 260 206 740
spec 1191 109 1192
spec 1177 94 1193
spec 1152 5 1194
spec 1125 17 1195
spec 1097 1 1196
mp 1076 1197 740
mp 1038 1198 740
mp 1066 740 740
intro 1200
intro 1201
mp 1067 1199 1202
intro 1203
dne 1204
intro 1205
mp 1035 740 740
intro 1207
intro 1208
mp 1037 740 1209
intro 1210
dne 1211
mp 1035 1206 1212
intro 1213
mp 242 740 740
intro 1215
intro 1216
mp 1037 740 1217
intro 1218
dne 1219
mp 242 1214 1220
intro 1221
mp 1038 1222 740
mp 1066 740 1223
intro 1224
gen 1225
mp 1040 1065 1226
intro 1227
dne 1228
intro 1229
mp 338 740 740
intro 1231
intro 1232
mp 340 740 1233
intro 1234
dne 1235
mp 338 1230 1236
intro 1237
mp 335 740 740
intro 1239
intro 1240
mp 340 740 1241
intro 1242
dne 1243
mp 335 1238 1244
intro 1245
mp 341 1246 740
mp 37 740 1247
intro 1248
gen 1249
mp 343 1034 1250
intro 1251
dne 1252
mp 86 740 1253
intro 1254
mp 349 740 740
intro 1256
intro 1257
mp 360 740 1258
intro 1259
dne 1260
mp 262 1261 740
refl 1
law 1263
subst 484 1 0 1262 1264
mp 331 740 740
intro 1266
intro 1267
mp 347 740 1268
intro 1269
dne 1270
mp 262 1271 740
subst 250 0 1 1265 1272
mp 86 740 1273
intro 1274
mp 1010 1255 1275
intro 1276
dne 1277
intro 1278
intro 1279
gen 1280
gen 1281
gen 1282
gen 1283
mp 367 1009 1284
intro 1285
imp 310 823
+ 63 0
= 1288 0
imp 1289 76
all 1290
imp 1291 76
imp 1292 76
imp 315 1293
imp 1294 76
imp 315 1295
imp 1296 76
imp 1287 1297
imp 1298 76
= 274 0
imp 1300 76
all 1301
imp 1302 76
imp 1303 76
imp 272 1304
imp 1305 76
imp 268 1306
imp 1307 76
imp 331 1308
imp 1309 76
= 292 0
imp 1311 76
all 1312
imp 1313 76
imp 1314 76
imp 291 1315
imp 1316 76
imp 268 1317
imp 1318 76
imp 349 1319
imp 1320 76
imp 1321 86
imp 1310 1322
= 142 109
imp 1324 76
all 1325
imp 1326 76
* 109 1
+ 1328 17
= 1329 0
imp 1330 76
all 1331
imp 1332 76
imp 1333 76
imp 1327 1334
imp 1335 76
imp 563 1336
imp 1337 76
imp 1041 1338
imp 1339 76
+ 1328 5
= 1341 0
imp 1342 76
all 1343
imp 1344 76
imp 1345 76
imp 335 1346
imp 1347 76
imp 563 1348
imp 1349 76
imp 838 1350
imp 1351 76
imp 1352 86
imp 1340 1353
all 1354
all 1323
all 1356
spec 308 0 740
spec 1357 5 1358
spec 1355 1 1359
spec 1323 0 1360
mp 327 1361 740
intro 1029
mp 1287 740 1363
mp 315 740 740
* 5 0
+ 1366 0
= 1367 0
spec 1290 0 740
+ 889 0
= 1370 1
+ 0 0
add0 0
law 1373
+ 1 0
= 1370 1375
mul0 5
law 1377
refl 1367
law 1379
subst 1376 1366 0 1378 1380
subst 1371 1372 0 1374 1381
mp 1368 1369 1382
intro 1383
mp 1292 1365 1384
intro 1385
intro 1386
mp 1296 1364 1387
intro 1388
mp 1299 1362 1389
intro 1390
gen 1391
gen 1392
mp 330 1286 1393
intro 1394
= 228 109
imp 1396 76
all 1397
imp 1398 76
imp 1399 276
imp 1400 76
= 1329 206
imp 1402 76
all 1403
imp 1404 76
imp 1405 76
imp 1327 1406
imp 1407 76
imp 232 1403
imp 1409 76
imp 1066 76
imp 86 1411
= 205 206
imp 1413 76
all 1414
imp 1415 76
+ 243 94
= 1417 206
imp 1418 76
imp 1416 1419
imp 1420 76
= 438 439
imp 1422 76
all 1423
imp 1424 76
+ 644 109
= 1426 439
imp 1427 76
imp 1425 1428
imp 1429 76
= 854 439
imp 1431 76
imp 643 1432
imp 1433 76
= 109 1
imp 1435 76
imp 37 1436
imp 1437 76
imp 1434 1438
imp 1430 1439
= 524 525
imp 1441 76
all 1442
imp 1443 76
* 439 94
+ 1445 206
= 1446 525
imp 1447 76
imp 1444 1448
imp 1449 76
= 206 1
imp 1451 76
imp 249 1452
imp 1453 76
imp 1117 1454
imp 1450 1455
all 1456
* 525 109
+ 1458 17
= 1459 395
imp 1460 76
imp 1129 1461
imp 1462 76
= 109 5
imp 1464 251
imp 1465 76
imp 1145 1466
imp 1463 1467
all 1468
all 1469
spec 1177 5 1193
spec 1470 94 1471
spec 1457 1 1472
spec 1440 17 1473
mp 1421 1474 740
mp 1410 1475 740
mp 1412 1476 1202
intro 1477
dne 1478
intro 1479
mp 232 740 740
mp 1402 1481 740
intro 1482
mp 1410 1480 1483
mp 1066 740 1484
intro 1485
gen 1486
mp 1404 740 1487
intro 1488
dne 1489
intro 1490
mp 1405 740 740
intro 1492
intro 1493
mp 1407 740 1494
intro 1495
dne 1496
mp 1405 1491 1497
intro 1498
mp 1327 740 740
intro 1500
intro 1501
mp 1407 740 1502
intro 1503
dne 1504
mp 1327 1499 1505
intro 1506
= 5 109
imp 558 1508
imp 563 1408
imp 1510 76
imp 1509 1511
mp 1510 740 740
intro 1513
intro 1514
mp 1512 740 1515
intro 1516
dne 1517
mp 563 1518 1064
mp 1408 1507 1519
intro 1520
mp 1399 740 740
mp 275 1522 740
intro 1523
mp 1401 1521 1524
mp 37 740 1525
intro 1526
gen 1527
mp 277 740 1528
intro 1529
dne 1530
intro 1531
mp 278 740 740
intro 1533
intro 1534
mp 280 740 1535
intro 1536
dne 1537
mp 278 1532 1538
intro 1539
mp 272 740 740
intro 1541
intro 1542
mp 280 740 1543
intro 1544
dne 1545
mp 272 1540 1546
intro 1547
mp 282 740 740
intro 1549
intro 1550
mp 284 740 1551
intro 1552
dne 1553
mp 268 1554 1033
mp 281 1548 1555
mp 86 740 1556
intro 1557
mp 287 740 740
intro 1559
intro 1560
mp 302 740 1561
intro 1562
dne 1563
mp 262 1564 740
subst 484 1 94 1565 1264
mp 264 740 740
intro 1567
intro 1568
mp 284 740 1569
intro 1570
dne 1571
mp 262 1572 740
subst 250 94 1 1566 1573
mp 86 740 1574
intro 1575
mp 1010 1558 1576
intro 1577
dne 1578
intro 1579
intro 1580
gen 1581
gen 1582
gen 1583
gen 1584
mp 309 1395 1585
intro 1586
= 206 166
imp 1588 76
all 1589
spec 195 109 740
= 190 227
imp 1592 76
all 1593
imp 1594 76
= 190 204
imp 1596 76
all 1597
imp 1598 76
= 205 5
imp 1600 76
all 1601
imp 1602 76
imp 1603 194
imp 1599 1604
spec 971 141 972
spec 1605 109 1606
spec 975 17 976
mp 1021 1608 1026
mp 1595 1607 1609
intro 1481
intro 1611
mp 237 740 1612
intro 1613
dne 1614
mp 232 1610 1615
mp 639 1591 1616
= 109 17
imp 249 76
imp 1618 1619
imp 1620 76
= 205 6
imp 1622 76
all 1623
imp 1624 76
* 166 109
+ 1626 94
= 1627 439
imp 1628 76
imp 1625 1629
imp 1630 76
* 166 17
+ 1632 5
= 1633 439
imp 1634 76
imp 146 1635
imp 1636 76
= 95 206
imp 1638 76
all 1639
imp 1640 76
+ 206 1
= 1642 94
imp 1643 76
all 1644
imp 1645 76
+ 439 1
= 1647 5
imp 1648 76
all 1649
imp 1650 76
= 8 439
imp 1652 76
all 1653
imp 1654 76
imp 1655 1451
imp 1651 1656
spec 187 109 740
spec 1657 17 1658
= 228 141
imp 1660 76
all 1661
imp 1662 76
* 6 94
+ 1664 17
= 1665 525
+ 51 109
= 1667 525
= 8 109
imp 1669 76
all 1670
imp 1671 76
imp 1668 1672
imp 1666 1673
imp 1663 1674
= 205 227
imp 1676 76
all 1677
imp 1678 76
* 141 5
+ 1680 94
= 1681 395
* 141 1
+ 1683 206
= 1684 395
imp 1685 177
imp 1682 1686
imp 1679 1687
all 1688
= 438 204
imp 1690 76
all 1691
imp 1692 76
* 227 5
+ 1694 109
= 1695 516
* 227 1
+ 1697 17
= 1698 516
imp 1699 177
imp 1696 1700
imp 1693 1701
all 1702
all 1703
= 213 593
= 216 593
imp 1706 177
imp 1705 1707
imp 211 1708
all 1709
all 1710
all 1711
= 213 661
= 216 661
imp 1714 177
imp 1713 1715
imp 211 1716
all 1717
all 1718
all 1719
all 1720
spec 225 439 740
spec 1721 1 1722
spec 1712 5 1723
spec 1704 94 1724
spec 1689 17 1725
spec 1675 109 1726
mp 146 1727 740
mp 1634 1728 740
mp 1628 1729 740
mp 1646 1659 1730
= 438 141
imp 1732 76
all 1733
imp 1734 76
* 6 206
+ 1736 109
= 1737 525
+ 51 17
= 1739 525
imp 1740 1655
imp 1738 1741
imp 1735 1742
= 524 227
imp 1744 76
all 1745
imp 1746 76
+ 1680 206
= 1748 395
+ 1683 94
= 1750 395
imp 1751 177
imp 1749 1752
imp 1747 1753
all 1754
= 601 204
imp 1756 76
all 1757
imp 1758 76
+ 1694 439
= 1760 516
imp 1761 1700
imp 1759 1762
all 1763
all 1764
spec 1712 94 1723
spec 1765 5 1766
spec 1755 109 1767
spec 1743 17 1768
mp 1625 1769 740
mp 1628 1770 740
mp 1634 1771 740
mp 1641 1731 1772
mp 1618 740 1773
+ 1626 5
= 1627 1775
+ 1 109
= 1777 42
imp 1778 1618
= 928 13
imp 1780 1118
all 1781
spec 46 94 740
spec 1782 5 1783
spec 1779 1626 1784
= 1737 1
= 525 1
= 1665 1739
= 1 206
refl 109
law 1790
subst 1789 109 17 1773 1791
refl 1633
law 1793
subst 1788 17 109 1792 1794
= 1 1665
subst 1796 1633 439 740 1794
subst 1787 1633 1775 1795 1797
subst 1786 439 1775 1798 740
mp 1776 1785 1799
mp 249 1774 1800
intro 1801
intro 1802
mp 1634 740 740
intro 1804
intro 1805
mp 1636 740 1806
intro 1807
dne 1808
mp 1634 1803 1809
intro 1810
mp 146 740 740
intro 1812
intro 1813
mp 1636 740 1814
intro 1815
dne 1816
mp 146 1811 1817
intro 1818
= 228 5
imp 1820 76
all 1821
imp 1822 76
* 1 94
+ 1824 17
= 1825 525
imp 1826 76
imp 1823 1827
imp 1828 76
subst 1829 206 166 740 740
mp 1637 1819 1830
intro 1831
mp 1628 740 740
intro 1833
intro 1834
mp 1630 740 1835
intro 1836
dne 1837
mp 1628 1832 1838
intro 1839
mp 1625 740 740
intro 1841
intro 1842
mp 1630 740 1843
intro 1844
dne 1845
mp 1625 1840 1846
intro 1847
= 438 5
imp 1849 76
all 1850
imp 1851 76
* 1 206
+ 1853 109
= 1854 525
imp 1855 76
imp 1852 1856
imp 1857 76
subst 1858 206 166 740 740
mp 1631 1848 1859
mp 1621 740 1860
intro 1861
gen 1862
mp 1590 1617 1863
intro 1864
dne 1865
intro 1866
intro 1867
gen 1868
gen 1869
gen 1870
gen 1871
gen 1872
gen 1873
mp 261 1587 1874
intro 1875
* 207 17
+ 1877 109
s 1878
+ 1879 1
= 1880 1878
imp 1881 76
all 1882
imp 1883 76
spec 154 213 740
* 207 5
+ 1886 94
+ 1887 1
= 1888 1878
imp 1889 76
all 1890
imp 1891 76
= 1880 1887
imp 1893 76
all 1894
imp 1895 76
* 440 94
+ 1897 206
s 1898
+ 1899 1
* 440 17
+ 1901 109
= 1900 1902
imp 1903 76
all 1904
imp 1905 76
+ 1902 1
= 1907 5
imp 1908 76
all 1909
imp 1910 76
= 1900 5
imp 1912 76
all 1913
imp 1914 76
imp 1911 1915
imp 1906 1916
* 526 109
+ 1918 439
s 1919
+ 1920 1
= 1921 17
imp 1922 76
all 1923
imp 1924 76
= 1921 5
imp 1926 76
all 1927
imp 1928 76
imp 90 1929
imp 1925 1930
all 1931
s 213
spec 107 1933 740
spec 1932 216 1934
spec 1917 213 1935
+ 1877 207
+ 1937 1
= 1938 1887
imp 1939 76
all 1940
imp 1941 76
= 1880 1937
imp 1943 76
all 1944
imp 1945 76
+ 1897 440
= 1900 1947
imp 1948 76
all 1949
imp 1950 76
+ 1947 1
= 1952 5
imp 1953 76
all 1954
imp 1955 76
imp 1956 1915
imp 1951 1957
+ 212 204
spec 1932 1959 1934
spec 1958 216 1960
+ 1877 204
+ 1962 1
= 1963 1937
imp 1964 76
all 1965
imp 1966 76
= 1880 1962
imp 1968 76
all 1969
imp 1970 76
+ 1897 207
= 1900 1972
imp 1973 76
all 1974
imp 1975 76
+ 1972 1
= 1977 5
imp 1978 76
all 1979
imp 1980 76
imp 1981 1915
imp 1976 1982
+ 212 227
spec 1932 1984 1934
spec 1983 1959 1985
= 1933 1984
= 1879 1
imp 1988 1915
spec 92 1933 740
spec 1989 1984 1990
= 1 1962
addS 212 94
law 1993
refl 1984
law 1995
subst 1992 1984 1933 1994 1996
mp 1987 1991 1997
mp 1971 1986 1998
+ 1877 1
= 2000 1877
imp 2001 76
all 2002
imp 2003 76
+ 1897 1
= 2005 1897
imp 2006 76
all 2007
imp 2008 76
+ 1897 5
= 1977 2010
imp 2011 76
all 2012
imp 2013 76
imp 1852 2014
imp 2009 2015
+ 1918 1
= 2017 1918
imp 2018 76
all 2019
imp 2020 76
+ 1918 17
+ 2022 1
+ 1918 5
= 2023 2024
imp 2025 76
all 2026
imp 2027 76
imp 90 2028
imp 2021 2029
all 2030
* 602 206
+ 2032 1
= 2033 94
imp 2034 76
all 2035
imp 2036 76
+ 2032 17
+ 2038 1
= 2039 117
imp 2040 76
all 2041
imp 2042 76
imp 90 2043
imp 2037 2044
all 2045
all 2046
spec 126 212 740
spec 2047 212 2048
spec 2031 227 2049
spec 2016 204 2050
spec 79 212 740
mp 2004 2051 2052
mp 211 2053 740
mp 1967 1999 2054
mp 1946 1961 2055
+ 1886 1
= 2057 1887
imp 2058 76
all 2059
imp 2060 76
= 1938 1886
imp 2062 76
all 2063
imp 2064 76
= 1952 1901
imp 2066 76
all 2067
imp 2068 76
+ 1901 1
= 2070 5
imp 2071 76
all 2072
imp 2073 76
imp 2074 1956
imp 2069 2075
+ 1918 526
+ 2077 1
= 2078 17
imp 2079 76
all 2080
imp 2081 76
= 2078 5
imp 2083 76
all 2084
imp 2085 76
imp 90 2086
imp 2082 2087
all 2088
spec 107 1959 740
spec 2089 215 2090
spec 2076 216 2091
* 207 141
+ 2093 1
= 2094 1886
imp 2095 76
all 2096
imp 2097 76
= 1938 2093
imp 2099 76
all 2100
imp 2101 76
* 440 227
= 1952 2103
imp 2104 76
all 2105
imp 2106 76
+ 2103 1
= 2108 5
imp 2109 76
all 2110
imp 2111 76
imp 2112 1956
imp 2107 2113
* 204 6
spec 2089 2115 2090
spec 2114 215 2116
= 1959 2115
= 1937 1
imp 2119 1956
spec 92 1959 740
spec 2120 2115 2121
= 1 2093
mulS 204 5
law 2124
refl 2115
law 2126
subst 2123 2115 1959 2125 2127
mp 2118 2122 2128
mp 2102 2117 2129
= 438 207
imp 2131 76
all 2132
imp 2133 76
= 524 440
imp 2135 76
all 2136
imp 2137 76
= 2108 441
imp 2139 76
all 2140
imp 2141 76
imp 1823 2142
imp 2138 2143
= 601 526
imp 2145 76
all 2146
imp 2147 76
* 526 17
+ 2149 1
= 2150 527
imp 2151 76
all 2152
imp 2153 76
imp 90 2154
imp 2148 2155
all 2156
* 602 17
+ 2158 1
= 2159 130
imp 2160 76
all 2161
imp 2162 76
imp 90 2163
imp 701 2164
all 2165
all 2166
spec 139 204 740
spec 2167 204 2168
spec 2157 6 2169
spec 2144 1 2170
spec 79 204 740
mp 2134 2171 2172
mp 159 2173 740
mp 2098 2130 2174
mp 2065 2092 2175
= 216 216
spec 2059 17 740
refl 216
law 2179
mp 2177 2178 2180
intro 2181
mp 2061 2176 2182
mp 1942 2056 2183
mp 1896 1936 2184
= 216 213
= 1887 1
imp 2187 1911
spec 92 216 740
spec 2188 213 2189
= 1 1878
refl 213
law 2192
subst 2191 213 206 740 2193
subst 2187 206 213 2194 740
mp 2186 2190 2195
mp 1892 2185 2196
mp 1884 1885 2197
intro 2198
imp 177 76
spec 202 1 740
spec 201 5 2201
mp 2200 2202 740
mp 159 2199 2203
intro 2204
dne 2205
intro 2206
intro 2207
intro 2208
gen 2209
gen 2210
gen 2211
gen 2212
gen 2213
gen 2214
mp 226 1876 2215
intro 2216
imp 484 76
spec 183 1 740
spec 182 5 2219
imp 103 76
= 8 94
imp 2222 76
all 2223
imp 2224 76
imp 2221 2225
spec 179 5 740
spec 2226 1 2227
mp 173 2228 740
mp 177 2220 2229
imp 250 103
spec 92 5 740
spec 2231 1 2232
subst 484 1 5 740 1264
mp 86 2233 2234
mp 90 740 2235
intro 2236
mp 2218 2230 2237
intro 2238
gen 2239
gen 2240
mp 203 2217 2241
intro 2242
spec 171 1 740
spec 956 1 957
mp 194 2245 740
subst 484 1 0 740 1264
mp 954 2246 2247
intro 2248
mp 165 2244 2249
intro 2250
gen 2251
mp 196 2243 2252
intro 2253
= 142 17
imp 2255 76
all 2256
imp 2257 76
spec 154 5 740
= 228 17
imp 2260 76
all 2261
imp 2262 76
imp 90 1823
imp 2263 2264
= 205 17
imp 2266 76
all 2267
imp 2268 76
imp 90 1603
imp 2269 2270
all 2271
spec 107 6 740
spec 2272 1 2273
spec 2265 5 2274
imp 251 1823
imp 103 2276
spec 183 5 740
spec 2277 1 2278
mp 90 2279 740
mp 160 2280 740
mp 159 2275 2281
mp 177 2282 740
mp 2258 2259 2283
intro 2284
dne 2285
intro 2286
intro 2287
gen 2288
gen 2289
mp 188 2254 2290
intro 2291
mp 165 2244 740
= 205 94
imp 2294 76
all 2295
imp 2296 76
spec 2295 1 740
+ 204 5
= 2299 1
= 1 115
refl 117
law 2302
subst 2301 117 17 740 2303
subst 286 17 117 2304 990
= 2299 110
refl 5
law 2307
subst 576 5 166 740 2308
+ 1 94
+ 189 2310
+ 94 166
+ 109 6
= 1 2313
= 2313 1
+ 94 190
+ 189 5
+ 109 2317
= 2318 1
+ 189 95
+ 109 5
+ 189 2321
= 2322 190
= 110 1777
spec 15 94 740
spec 2324 1 2325
refl 2320
law 2327
subst 2323 95 2310 2326 2328
+ 109 190
+ 189 110
= 2330 2331
+ 206 8
+ 5 1642
= 2333 2334
all 2335
spec 34 94 740
spec 2336 189 2337
spec 2332 1 2338
subst 2319 2320 2311 2329 2339
= 2313 110
= 6 1
+ 1 189
spec 15 1 740
spec 14 189 2344
+ 5 189
= 1 2346
= 2346 1
s 1375
+ 5 0
s 2350
= 2351 166
add0 1
law 2353
refl 2349
law 2355
subst 2352 1375 1 2354 2356
addS 1 0
law 2358
subst 2348 2349 166 2357 2359
refl 2343
law 2361
subst 2347 2343 166 2360 2362
subst 2342 2343 190 2345 2363
refl 2312
law 2365
subst 2341 166 190 2364 2366
subst 2315 2316 2311 2340 2367
subst 2314 2312 2311 2368 2366
+ 189 94
+ 2370 1
+ 189 109
+ 2372 5
= 2373 1
+ 2372 1
= 2375 2331
+ 2317 1
+ 189 8
= 2377 2378
all 2379
spec 23 189 740
spec 2380 94 2381
spec 2376 1 2382
subst 2374 2320 2311 2329 2383
= 2299 13
= 204 1
+ 94 189
spec 2324 189 2325
+ 109 189
= 1 2389
= 2389 1
+ 94 0
s 2392
+ 109 0
s 2394
= 2395 166
add0 94
law 2397
refl 2393
law 2399
subst 2396 2392 94 2398 2400
addS 94 0
law 2402
subst 2391 2393 227 2401 2403
refl 2387
law 2405
subst 2390 2387 227 2404 2406
subst 2386 2387 2370 2388 2407
refl 228
law 2409
subst 2385 227 2370 2408 2410
subst 2300 2371 2311 2384 2411
subst 2300 2311 2312 2369 2412
subst 2306 166 5 2309 2413
subst 2300 117 17 2305 2414
mp 2260 2298 2415
intro 2416
mp 2297 740 2417
intro 2418
gen 2419
mp 169 2293 2420
intro 2421
dne 2422
mp 2263 740 2423
intro 2424
= 94 95
= 1 2392
+ 17 0
add0 17
law 2429
refl 2428
law 2431
subst 2427 2428 17 2430 2432
subst 2426 0 1 2247 2433
subst 1119 25 5 740 2434
mp 37 740 2435
intro 2436
dne 2437
mp 2263 740 2438
intro 2439
mp 165 2425 2440
intro 2441
dne 2442
mp 2263 740 2443
intro 2444
gen 2445
mp 89 740 2446
intro 2447
dne 2448
intro 2449
intro 2450
gen 2451
gen 2452
mp 184 2292 2453
intro 2454
imp 159 76
= 8 141
imp 2457 76
all 2458
imp 2459 76
imp 2456 2460
all 2461
imp 179 2462
all 2463
imp 84 76
= 8 0
imp 2466 76
all 2467
imp 2468 76
imp 2465 2469
all 2470
ind 179
mp 84 740 978
intro 2473
dne 2474
intro 2475
gen 2476
mp 2471 2472 2477
= 25 227
imp 2479 76
all 2480
imp 2481 76
= 8 204
imp 2483 76
all 2484
imp 2485 76
spec 148 1 740
spec 147 17 2487
= 110 5
imp 2489 76
all 2490
imp 2491 76
imp 2492 76
imp 2493 1672
spec 2494 1 740
imp 2492 1625
spec 148 17 740
spec 2496 1 2497
mp 103 2498 740
subst 1603 166 5 2309 2499
mp 2263 740 2500
intro 2501
mp 2221 2495 2502
mp 2225 2488 2503
subst 2486 166 5 2309 2504
mp 2482 740 2505
intro 2506
gen 2507
mp 169 2293 2508
intro 2509
dne 2510
mp 2460 740 2511
intro 2512
= 8 227
imp 2514 76
all 2515
imp 2516 76
spec 84 6 740
subst 2517 0 1 2247 2518
mp 2460 740 2519
intro 2520
mp 165 2513 2521
intro 2522
dne 2523
intro 2524
gen 2525
intro 2526
gen 2527
mp 2464 2478 2528
mp 180 2455 2529
intro 2530
= 166 0
imp 2532 76
= 6 166
imp 2534 76
all 2535
imp 2536 76
imp 2533 2537
imp 171 2538
all 2539
imp 823 76
= 0 166
imp 2542 76
all 2543
imp 2544 76
imp 2541 2545
ind 171
mp 823 740 1029
intro 2548
dne 2549
intro 2550
mp 2546 2547 2551
= 166 166
spec 2535 1 740
refl 166
law 2555
mp 2553 2554 2556
intro 2557
intro 2558
intro 2559
gen 2560
mp 2540 2552 2561
mp 172 2531 2562
intro 2563
mp 159 2275 740
spec 92 1 740
spec 91 5 2566
subst 576 5 1 740 2308
mp 484 2567 2568
mp 177 2565 2569
mp 2258 2259 2570
intro 2571
intro 2572
gen 2573
gen 2574
mp 163 2564 2575
intro 2576
nz 1
law 2578
+ 5 166
= 2580 2350
+ 1 6
= 2582 1375
= 6 0
imp 2583 2584
+ 1 141
= 2586 13
= 141 5
imp 2587 2588
all 2589
spec 46 166 740
spec 2590 0 2591
spec 2585 5 2592
+ 17 6
= 2594 1
+ 141 5
= 2596 1
= 1 2428
add0 5
law 2599
refl 2350
law 2601
subst 2598 2350 5 2600 2602
subst 2597 5 2350 2603 740
+ 189 13
= 1 2596
+ 189 17
+ 2607 5
= 2608 1
+ 189 18
= 2610 190
= 25 42
spec 15 5 740
spec 2612 1 2613
refl 2378
law 2615
subst 2611 8 13 2614 2616
+ 2607 1
+ 189 25
= 2618 2619
spec 2380 5 2381
spec 2620 1 2621
subst 2609 2378 2605 2617 2622
= 2596 13
= 141 1
spec 2612 189 2613
+ 17 189
= 1 2627
= 2627 1
s 2428
= 2630 166
refl 2351
law 2632
subst 2631 2350 5 2600 2633
addS 5 0
law 2635
subst 2629 2351 6 2634 2636
refl 2346
law 2638
subst 2628 2346 6 2637 2639
subst 2625 2346 2317 2626 2640
refl 7
law 2642
subst 2624 6 2317 2641 2643
subst 2597 2377 2605 2623 2644
subst 2606 7 2605 2645 2643
+ 5 190
+ 17 2317
= 2648 1
+ 17 190
= 2650 2619
+ 94 8
+ 5 95
= 2652 2653
all 2654
spec 34 5 740
spec 2655 189 2656
spec 2651 1 2657
subst 2649 2378 2605 2617 2658
= 2594 25
refl 2580
law 2661
subst 2660 166 190 2364 2662
subst 2595 2647 2605 2659 2663
subst 2595 2605 7 2646 2664
subst 2595 7 2350 2604 2665
mp 2581 2593 2666
mp 2532 2579 2667
mp 76 740 2668
intro 2669
gen 2670
mp 152 740 2671
intro 2672
dne 2673
intro 2674
gen 2675
mp 155 2577 2676
intro 2677
spec 1661 1 740
+ 227 5
= 2680 166
= 1 117
refl 25
law 2683
subst 2682 25 5 740 2684
subst 576 5 25 2685 2308
= 2680 1
+ 189 42
s 25
s 117
= 1 2690
= 2690 1
+ 42 189
+ 5 94
+ 2694 189
= 2695 1
+ 1 2607
= 2647 2378
spec 34 1 740
spec 33 189 2699
spec 2698 17 2700
+ 1 2627
+ 5 2387
= 2703 8
= 95 2310
spec 15 17 740
spec 2705 189 2706
refl 2702
law 2708
subst 2704 2627 2607 2707 2709
+ 2694 1
= 2711 2653
spec 23 1 740
spec 22 17 2713
spec 2712 189 2714
subst 2696 2702 2697 2710 2715
subst 2696 2697 2688 2701 2716
s 42
= 1 2695
+ 42 0
s 2720
+ 2694 0
s 2722
= 2723 166
add0 42
law 2725
refl 2721
law 2727
subst 2724 2720 42 2726 2728
addS 42 0
law 2730
subst 2696 2721 2718 2729 2731
refl 2693
law 2733
subst 2719 2693 2718 2732 2734
= 2690 166
spec 2705 1 2706
refl 2689
law 2738
subst 2736 25 42 2737 2739
subst 2692 2718 2693 2735 2740
subst 2692 2693 2688 2717 2741
subst 2691 2689 2688 2742 2739
+ 2370 5
= 2744 1
+ 189 117
= 2746 190
refl 2619
law 2748
subst 2747 25 42 2737 2749
= 2371 2320
spec 2380 17 2381
spec 2751 1 2752
subst 2745 2619 2688 2750 2753
= 2680 13
= 227 1
= 1 2387
= 2387 1
= 2393 166
refl 2630
law 2760
subst 2759 2428 17 2430 2761
addS 17 0
law 2763
subst 2758 2630 141 2762 2764
refl 2627
law 2766
subst 2757 2627 141 2765 2767
subst 2756 2627 2607 2707 2768
refl 142
law 2770
subst 2755 141 2607 2769 2771
subst 2687 2618 2688 2754 2772
subst 2687 2688 2689 2743 2773
subst 2681 25 5 2686 2774
mp 143 2679 2775
intro 2776
mp 1663 740 2777
intro 2778
gen 2779
mp 89 740 2780
intro 2781
dne 2782
intro 2783
gen 2784
gen 2785
mp 149 2678 2786
intro 2787
= 1088 128
imp 2789 76
all 2790
imp 2791 76
* 439 109
+ 2793 1
= 2794 1087
imp 2795 76
all 2796
imp 2797 76
* 5 94
+ 2799 1328
+ 1087 2800
= 2801 128
spec 2796 2800 740
* 17 109
+ 2804 57
+ 2793 2805
= 2806 1824
+ 206 5
+ 439 17
= 1 2809
refl 2808
law 2811
subst 2810 2808 109 740 2812
subst 1789 109 2808 2813 1791
* 2809 5
+ 2804 2815
+ 2793 2816
* 2809 1
= 2817 2818
= 1 2321
refl 95
law 2821
subst 2820 95 17 740 2822
subst 286 17 95 2823 990
= 2817 1
* 94 206
+ 2799 2826
+ 1853 2827
+ 57 2828
* 2808 95
* 2809 2321
= 1 2831
= 2831 1
+ 5 206
* 2834 2310
+ 17 439
+ 5 109
* 2836 2837
= 2838 1
+ 57 2799
+ 1853 2826
+ 2840 2841
* 5 17
+ 2843 2804
* 5 439
* 109 439
+ 2845 2846
+ 2844 2847
= 2848 1
+ 2799 2841
+ 57 2850
+ 2804 2847
+ 2843 2852
+ 2843 1
= 2853 2854
+ 2845 1
+ 2804 2856
+ 2804 1
+ 2845 2858
= 2857 2859
+ 2826 8
+ 2826 1
+ 5 2862
= 2861 2863
all 2864
spec 34 2799 740
spec 2865 1853 2866
spec 2860 2826 2867
refl 2851
law 2869
subst 2855 2850 2828 2868 2870
+ 2844 1
+ 2843 2858
= 2872 2873
* 17 94
+ 2875 5
+ 2876 1
+ 2875 8
= 2877 2878
all 2879
spec 23 57 740
spec 2880 2799 2881
spec 2874 2841 2882
subst 2849 2851 2829 2871 2883
* 5 2310
* 206 2310
+ 2885 2886
* 17 2837
* 439 2837
+ 2888 2889
= 2890 1
+ 2840 2886
+ 2844 2889
= 2893 2872
= 2889 1
* 206 1
+ 2896 1087
+ 1112 2793
= 2898 1
+ 1853 1087
+ 2845 2793
= 2901 2856
* 439 1
* 1 439
= 2903 2904
spec 59 206 740
spec 2905 94 2906
refl 2900
law 2908
subst 2902 1087 2826 2907 2909
+ 1 2793
= 2898 2911
spec 2905 1 2906
refl 2897
law 2914
subst 2912 2896 1853 2913 2915
subst 2899 2900 2841 2910 2916
* 439 8
+ 1112 2903
= 2918 2919
* 525 8
* 525 1
+ 1140 2922
= 2921 2923
all 2924
spec 67 206 740
spec 2925 1 2926
spec 2920 94 2927
subst 2895 2897 2841 2917 2928
refl 2892
law 2930
subst 2894 2886 2841 2929 2931
+ 1 2889
= 2890 2933
= 2888 1
+ 52 2799
+ 62 2804
+ 1 2804
= 2937 2938
* 1 17
= 63 2940
spec 59 5 740
spec 2941 1 2942
refl 2936
law 2944
subst 2939 52 57 2943 2945
* 94 8
+ 130 273
= 2947 2948
all 2949
spec 67 5 740
spec 2950 1 2951
spec 65 94 2952
subst 2935 2936 2840 2946 2953
refl 2887
law 2955
subst 2934 2885 2840 2954 2956
subst 2891 2892 2842 2932 2957
* 2836 1
+ 63 2903
= 2959 2960
* 117 1
+ 273 52
= 2962 2963
all 2964
spec 73 5 740
spec 2965 206 2966
spec 2961 2310 2967
subst 2839 2887 2842 2958 2968
subst 2839 2842 2829 2884 2969
* 2834 95
* 2836 2321
= 2972 2959
refl 2971
law 2974
subst 2973 95 2310 2326 2975
* 1 2321
= 2831 2977
+ 1 439
= 1647 2979
spec 15 206 740
spec 2980 5 2981
refl 2830
law 2983
subst 2978 2808 2834 2982 2984
subst 2833 2971 2835 2976 2985
subst 2833 2835 2829 2970 2986
subst 2832 2830 2829 2987 2984
+ 1853 2799
+ 57 2989
+ 2826 2990
+ 2845 2804
+ 2843 2992
+ 2846 2993
= 2994 1
+ 2826 2989
+ 57 2996
+ 2846 2992
+ 2843 2998
= 2999 2854
= 2998 1
+ 2826 2799
+ 1853 3002
+ 2846 2804
+ 2845 3004
= 3005 2856
+ 2846 1
+ 1 2846
= 3007 3008
spec 15 2826 740
spec 3009 2799 3010
refl 3003
law 3012
subst 3006 3002 2827 3011 3013
+ 2846 2856
+ 2845 3007
= 3015 3016
* 206 525
+ 3018 8
+ 3018 1
+ 5 3020
= 3019 3021
all 3022
spec 34 2826 740
spec 3023 1853 3024
spec 3017 2799 3025
subst 3001 3003 2828 3014 3026
refl 2997
law 3028
subst 3000 2996 2828 3027 3029
+ 2846 2854
+ 2843 3007
= 3031 3032
spec 3023 57 3024
spec 3033 2989 3034
subst 2995 2997 2829 3030 3035
* 2808 1
+ 2799 3037
+ 2826 3038
+ 2846 2816
= 3040 3007
= 2816 1
+ 57 1853
+ 2799 3043
+ 2843 2845
+ 2804 3045
= 3046 1
+ 2799 1853
+ 57 3048
+ 2804 2845
+ 2843 3050
= 3051 2854
= 2858 2938
spec 15 2799 740
spec 3053 1853 3054
refl 3049
law 3056
subst 3052 3048 2989 3055 3057
+ 2804 2854
= 3059 2873
spec 2865 57 2866
spec 3060 1853 3061
subst 3047 3049 2990 3058 3062
= 2816 2858
= 2815 1
* 2834 1
* 2836 5
= 3067 1
+ 52 2896
+ 62 1112
= 3070 1
+ 57 2896
+ 2843 1112
= 3073 2854
refl 3072
law 3075
subst 3074 2896 1853 2913 3076
+ 1 1112
= 3070 3078
refl 3069
law 3080
subst 3079 52 57 2943 3081
subst 3071 3072 3043 3077 3082
spec 2961 1 2967
subst 3068 3069 3043 3083 3084
= 2815 57
refl 3037
law 3087
subst 3086 2808 2834 2982 3088
subst 3065 3066 3043 3085 3089
refl 3038
law 3091
subst 3064 3037 3043 3090 3092
subst 3042 3044 2990 3063 3093
refl 3039
law 3095
subst 3041 3038 2990 3094 3096
+ 1 2816
= 2817 3098
+ 1087 3038
refl 3100
law 3101
subst 3099 1087 2826 2907 3102
subst 2825 3039 2991 3097 3103
subst 2825 2991 2829 3036 3104
subst 2825 2829 2830 2988 3105
subst 2819 95 17 2824 3106
subst 2807 2808 109 2814 3107
mp 2802 2803 3108
intro 3109
mp 2798 740 3110
intro 3111
gen 3112
mp 98 740 3113
intro 3114
dne 3115
mp 2792 740 3116
intro 3117
gen 3118
mp 113 740 3119
intro 3120
dne 3121
intro 3122
intro 3123
gen 3124
gen 3125
gen 3126
gen 3127
mp 140 2788 3128
intro 3129
+ 206 94
+ 3131 1
= 3132 115
imp 3133 76
all 3134
imp 3135 76
+ 439 109
+ 3137 1
= 3138 3131
imp 3139 76
all 3140
imp 3141 76
+ 3131 8
= 3143 115
spec 3140 8 740
+ 3137 18
= 3146 2310
+ 2809 1
= 3146 3148
= 3146 1
+ 94 206
+ 5 3151
+ 1 3152
+ 2808 95
+ 2809 2321
= 1 3155
= 3155 1
+ 2834 2310
+ 2836 2837
= 3159 1
+ 1 3151
+ 5 3161
spec 2655 1 2656
spec 32 3151 3163
+ 206 2310
+ 5 3165
+ 439 2837
+ 17 3167
= 3168 25
= 3167 1
+ 1 3131
+ 5 3137
= 3172 8
spec 2980 94 2981
refl 3171
law 3175
subst 3173 3131 3151 3174 3176
+ 439 8
+ 5 1647
= 3178 3179
+ 525 8
+ 525 1
+ 5 3182
= 3181 3183
all 3184
spec 34 206 740
spec 3185 1 3186
spec 3180 94 3187
subst 3170 3171 3161 3177 3188
refl 3166
law 3190
subst 3169 3165 3161 3189 3191
+ 2836 1
+ 17 1647
= 3193 3194
+ 117 1
= 3196 2652
all 3197
spec 23 5 740
spec 3198 206 3199
spec 3195 2310 3200
subst 3160 3166 3162 3192 3201
subst 3160 3162 3153 3164 3202
+ 2834 95
+ 2836 2321
= 3205 3193
refl 3204
law 3207
subst 3206 95 2310 2326 3208
+ 1 2321
= 3155 3210
refl 3154
law 3212
subst 3211 2808 2834 2982 3213
subst 3157 3204 3158 3209 3214
subst 3157 3158 3153 3203 3215
subst 3156 3154 3153 3216 3213
+ 3151 13
+ 109 439
+ 5 17
+ 3219 3220
= 3221 1
+ 1 2834
+ 94 3223
+ 5 2836
+ 109 3225
= 3226 1
+ 94 2834
+ 1 3228
+ 109 2836
+ 5 3230
= 3231 8
+ 109 25
+ 17 110
= 3233 3234
spec 2336 5 2337
spec 3235 206 3236
refl 3229
law 3238
subst 3232 3228 3152 3237 3239
+ 109 8
+ 5 110
= 3241 3242
spec 2336 1 2337
spec 3243 2834 3244
subst 3227 3229 3153 3240 3245
+ 206 13
+ 94 3247
+ 439 3220
+ 109 3249
= 3250 110
= 3249 1
+ 1 2808
+ 5 2809
= 3254 8
refl 3253
law 3256
subst 3255 2808 2834 2982 3257
spec 3180 5 3187
subst 3252 3253 3223 3258 3259
refl 3248
law 3261
subst 3251 3247 3223 3260 3262
+ 3219 1
+ 109 1647
= 3264 3265
+ 2808 1
= 3267 2333
all 3268
spec 23 94 740
spec 3269 206 3270
spec 3266 13 3271
subst 3222 3248 3224 3263 3272
subst 3222 3224 3153 3246 3273
+ 3151 8
+ 3219 18
= 3276 3264
refl 3275
law 3278
subst 3277 8 13 2614 3279
+ 1 18
= 3146 3281
refl 3143
law 3283
subst 3282 3131 3151 3174 3284
subst 3150 3275 3218 3280 3285
subst 3150 3218 3153 3274 3286
subst 3150 3153 3154 3217 3287
subst 3149 95 17 2824 3288
subst 3147 2808 109 2814 3289
mp 3144 3145 3290
intro 3291
mp 3142 740 3292
intro 3293
gen 3294
mp 98 740 3295
intro 3296
dne 3297
mp 3136 740 3298
intro 3299
gen 3300
mp 113 740 3301
intro 3302
dne 3303
intro 3304
intro 3305
gen 3306
gen 3307
gen 3308
gen 3309
mp 127 3130 3310
intro 3311
= 110 17
imp 3313 76
all 3314
imp 3315 76
= 3241 17
spec 1644 8 740
+ 206 18
= 3319 1
= 3319 13
= 1 109
+ 206 17
= 1 3323
refl 2321
law 3325
subst 3324 2321 94 740 3326
refl 94
law 3328
subst 3322 94 2321 3327 3329
+ 1 2837
+ 2321 1
+ 3323 5
= 1 3333
= 3333 1
+ 2837 1
+ 17 206
+ 3337 5
= 3338 1
+ 5 1777
spec 32 109 3163
+ 17 2808
= 3342 25
= 1642 928
spec 15 109 740
spec 3344 1 3345
refl 3242
law 3347
subst 3343 110 1777 3346 3348
+ 3337 1
+ 17 1642
= 3350 3351
spec 3198 109 3199
spec 3352 1 3353
subst 3339 3242 3340 3349 3354
subst 3339 3340 3331 3341 3355
= 3333 13
spec 3344 5 3345
refl 3332
law 3359
subst 3357 2321 2837 3358 3360
subst 3335 3336 3331 3356 3361
subst 3334 3332 3331 3362 3360
+ 109 13
+ 206 3220
= 3365 1
+ 5 3323
= 3367 8
refl 3210
law 3369
subst 3368 2321 2837 3358 3370
all 3180
spec 34 109 740
spec 3372 1 3373
spec 2335 5 3374
subst 3366 3210 3331 3371 3375
= 3319 1642
refl 3241
law 3378
subst 3377 8 13 2614 3379
subst 3320 3364 3331 3376 3380
subst 3320 3331 3332 3363 3381
subst 3321 2321 94 3330 3382
subst 3320 95 17 2824 3383
mp 3317 3318 3384
intro 3385
mp 1646 740 3386
intro 3387
gen 3388
mp 98 740 3389
intro 3390
dne 3391
mp 3316 740 3392
intro 3393
gen 3394
mp 98 740 3395
intro 3396
dne 3397
intro 3398
intro 3399
gen 3400
gen 3401
gen 3402
mp 108 3312 3403
intro 3404
= 2350 1
spec 88 0 740
= 2428 1
subst 3408 5 1 740 2600
mp 3406 3407 3409
intro 3410
intro 3411
gen 3412
gen 3413
mp 93 3405 3414
intro 3415
spec 82 1 740
spec 3 1 740
mp 3 3417 3418
intro 3419
gen 3420
mp 85 3416 3421
intro 3422
= 1375 1
spec 77 0 740
mp 3424 3425 2354
intro 3426
gen 3427
mp 80 3423 3428
intro 3429
+ 94 17
* 3431 5
= 3432 1
* 1 18
* 5 3431
= 3435 1
+ 2940 57
+ 2799 2843
= 3438 1
+ 63 57
+ 130 2843
= 3441 350
spec 59 1 740
spec 58 5 3443
refl 3440
law 3445
subst 3442 57 52 3444 3446
+ 1 2843
= 3438 3448
spec 58 17 3443
refl 3437
law 3451
subst 3449 2940 63 3450 3452
subst 3439 3440 70 3447 3453
* 5 95
+ 2799 52
= 3455 3456
spec 67 1 740
spec 66 17 3458
spec 3457 5 3459
subst 3436 3437 70 3454 3460
* 3431 1
* 1 3431
= 3462 3463
spec 59 18 740
spec 3464 1 3465
subst 3433 3434 70 3461 3466
gen 3467
gen 3468
gen 3469
mp 74 3430 3470
intro 3471
* 17 2580
* 17 166
+ 62 3474
= 3473 3475
imp 65 3476
all 3477
* 5 1375
+ 52 1366
= 3479 3480
ind 65
* 17 2350
= 3483 1
= 62 1
+ 52 0
+ 62 0
= 3487 368
= 1 889
refl 1366
law 3490
subst 3489 1366 0 1378 3491
refl 3486
law 3493
subst 3488 0 1366 3492 3494
= 1 3487
add0 52
law 3497
subst 3496 3486 52 3498 3494
subst 3485 3486 3480 3495 3499
= 3483 63
refl 3479
law 3502
subst 3501 1375 1 2354 3503
subst 3484 52 3480 3500 3504
mp 3481 3482 3505
* 94 2594
= 3507 1
* 17 9
s 18
* 94 3510
= 3511 1
+ 61 17
* 94 18
+ 3514 94
= 3515 1
+ 64 17
+ 336 130
+ 3518 94
= 3519 1
+ 63 17
+ 62 3521
+ 130 94
+ 336 3523
= 3524 337
* 94 6
= 1 3526
mulS 17 1
law 3528
refl 3474
law 3530
subst 3527 3474 3521 3529 3531
refl 3522
law 3533
subst 3525 3521 3474 3532 3534
+ 3518 1
+ 336 350
= 3536 3537
+ 1072 1
+ 233 8
= 3539 3540
all 3541
spec 23 62 740
spec 3542 63 3543
spec 3538 17 3544
subst 3520 3522 3475 3535 3545
= 3515 2310
refl 3513
law 3548
subst 3547 61 64 740 3549
subst 3516 3517 3475 3546 3550
mulS 17 8
law 3552
subst 3512 3513 3475 3551 3553
= 3507 273
addS 5 1
law 3556
refl 3473
law 3558
subst 3555 2580 9 3557 3559
subst 3508 3509 3475 3554 3560
intro 3561
gen 3562
mp 3478 3506 3563
gen 3564
gen 3565
mp 68 3472 3566
intro 3567
* 5 166
* 166 5
= 3569 3570
imp 58 3571
all 3572
* 1 0
= 3574 48
ind 58
= 1366 1
* 0 5
= 1 3578
spec 49 1 740
refl 48
law 3581
subst 3579 48 0 3580 3582
mul0 1
law 3584
subst 3577 0 48 3583 3585
mp 3575 3576 3586
* 17 6
= 3588 1
+ 52 5
+ 62 17
= 3591 1
+ 57 5
* 6 17
= 1 3594
spec 55 1 740
spec 54 5 3596
refl 3570
law 3598
subst 3595 3570 3593 3597 3599
= 3591 42
refl 3590
law 3602
subst 3601 52 57 740 3603
subst 3592 3593 3570 3600 3604
mulS 5 1
law 3606
subst 3589 3590 3570 3605 3607
intro 3608
gen 3609
mp 3573 3587 3610
gen 3611
mp 60 3568 3612
intro 3613
* 6 166
+ 3569 166
= 3615 3616
imp 54 3617
all 3618
* 166 0
+ 3574 0
= 3620 3621
ind 54
* 6 0
= 3624 1
= 1 1367
add0 3574
law 3627
refl 3621
law 3629
subst 3626 3621 3574 3628 3630
= 1 1366
refl 3574
law 3633
subst 3632 3574 0 3585 3634
subst 954 3574 3621 3631 3635
mul0 166
law 3637
subst 3625 0 3621 3636 3638
mp 3622 3623 3639
* 141 6
= 3641 1
+ 51 6
+ 1680 141
= 3644 1
+ 53 6
+ 62 5
+ 3647 141
= 3648 1
+ 53 5
s 3650
+ 3647 17
s 3652
= 3653 1
+ 3590 1
s 3655
+ 3591 5
s 3657
= 3658 1
+ 3590 166
+ 3591 6
= 3661 2582
= 1 3588
refl 3569
law 3664
subst 3663 3569 3590 3607 3665
refl 3660
law 3667
subst 3662 3590 3569 3666 3668
= 1 3661
addS 3590 1
law 3671
subst 3670 3660 3656 3672 3668
subst 3659 3660 3616 3669 3673
= 3653 166
+ 3647 1
+ 368 5
= 3676 3677
+ 336 5
+ 3679 1
+ 337 5
= 3680 3681
all 3682
spec 29 52 740
spec 3683 1 3684
spec 3678 5 3685
refl 3651
law 3687
subst 3675 3650 3655 3686 3688
subst 3654 3656 3616 3674 3689
addS 53 5
law 3691
subst 3649 3651 3616 3690 3692
= 3644 2586
refl 3643
law 3695
subst 3694 51 53 740 3696
subst 3645 3646 3616 3693 3697
mulS 6 1
law 3699
subst 3642 3643 3616 3698 3700
intro 3701
gen 3702
mp 3619 3640 3703
gen 3704
mp 56 3614 3705
intro 3706
* 0 166
= 3708 0
imp 49 3709
all 3710
* 0 0
= 3712 0
ind 49
mul0 0
law 3715
mp 3713 3714 3716
* 0 6
= 3718 1
+ 48 0
+ 3578 0
= 3721 1
add0 48
law 3723
subst 3722 48 0 740 3724
mulS 0 1
law 3726
subst 3719 3720 0 3725 3727
intro 3728
gen 3729
mp 3711 3717 3730
mp 50 3707 3731
intro 3732
= 95 25
imp 3734 1066
= 110 8
imp 3736 1464
all 3737
spec 40 17 740
spec 3738 5 3739
spec 3735 1 3740
= 117 1
= 2694 1
spec 14 5 2344
subst 3743 13 8 3744 740
subst 3742 42 8 3745 2737
mp 36 3741 3746
intro 3747
gen 3748
gen 3749
gen 3750
mp 47 3733 3751
intro 3752
+ 17 166
= 3754 2580
imp 3755 37
imp 38 3756
all 3757
= 2350 1375
imp 3759 86
ind 38
subst 3408 1375 1 2354 740
subst 250 2350 1 3762 2603
intro 3763
mp 3760 3761 3764
= 2689 9
inj 25 8
law 3767
+ 94 6
= 3769 1
subst 3770 2580 9 3557 740
= 1 3769
addS 17 1
law 3773
refl 3754
law 3775
subst 3772 3754 2689 3774 3776
subst 2692 3754 9 3771 3777
mp 3766 3768 3778
mp 36 740 3779
intro 3780
intro 3781
gen 3782
mp 3758 3765 3783
gen 3784
gen 3785
mp 41 3753 3786
intro 3787
+ 94 18
= 3789 1
+ 3431 5
= 3791 1
+ 3220 1
+ 17 94
+ 3794 1
+ 17 95
= 3795 3796
spec 3198 17 3199
spec 3797 1 3798
= 3791 13
spec 2705 5 2706
refl 19
law 3802
subst 3800 18 3220 3801 3803
subst 3792 3793 31 3799 3804
= 1 3791
+ 3431 1
+ 94 25
= 3807 3808
= 3332 3241
all 3810
spec 23 17 740
spec 3811 5 3812
spec 3809 1 3813
subst 3806 19 20 3814 3803
subst 3790 19 31 3805 3815
gen 3816
gen 3817
gen 3818
mp 35 3788 3819
intro 3820
+ 17 13
+ 117 17
= 1 3823
spec 3811 1 3812
spec 3197 5 3825
refl 26
law 3827
subst 3824 26 3822 3826 3828
= 3789 95
refl 20
law 3831
subst 3830 8 13 2614 3832
subst 3790 3822 26 3829 3833
subst 3792 20 26 3834 3814
gen 3835
gen 3836
gen 3837
mp 30 3821 3838
intro 3839
+ 18 166
+ 17 2580
= 3841 3842
imp 21 3843
all 3844
+ 8 0
+ 5 1375
= 3846 3847
ind 21
+ 18 0
= 3850 1
= 18 25
= 1 2350
refl 1375
law 3854
subst 3853 1375 1 2354 3855
refl 8
law 3857
subst 3852 1 1375 3856 3858
add0 8
law 3860
subst 3851 8 3847 3859 3861
mp 3848 3849 3862
+ 3431 6
= 3864 1
s 19
s 3791
= 3867 1
s 20
s 3789
= 3870 1
+ 17 9
+ 94 3510
= 3873 95
= 1 2594
subst 3875 2580 9 3557 2662
refl 3872
law 3877
subst 3874 9 2580 3876 3878
= 1 3873
addS 17 8
law 3881
subst 3880 3872 3869 3882 3878
subst 3871 3872 3842 3879 3883
= 3867 166
refl 3866
law 3886
subst 3885 19 20 740 3887
subst 3868 3869 3842 3884 3888
addS 18 1
law 3890
subst 3865 3866 3842 3889 3891
intro 3892
gen 3893
mp 3845 3863 3894
gen 3895
gen 3896
mp 24 3840 3897
intro 3898
+ 166 5
= 2580 3900
imp 14 3901
all 3902
= 1375 2
ind 14
+ 0 5
= 1 3906
refl 2
law 3908
subst 3907 2 1 3418 3909
subst 3406 1 2 3910 2354
mp 3904 3905 3911
= 3510 1
s 13
+ 6 17
= 1 3915
spec 11 1 740
spec 10 5 3917
refl 3900
law 3919
subst 3916 3900 3914 3918 3920
= 3510 166
refl 9
law 3923
subst 3922 8 13 740 3924
subst 3913 3914 3900 3921 3925
subst 2595 9 3900 3926 3557
intro 3927
gen 3928
mp 3903 3912 3929
gen 3930
mp 16 3899 3931
intro 3932
+ 6 166
s 2580
= 3934 3935
imp 10 3936
all 3937
+ 166 0
= 3939 2349
ind 10
+ 6 0
= 3942 1
subst 2534 1 1375 3856 2556
add0 166
law 3945
subst 3943 166 2349 3944 3946
mp 3940 3941 3947
+ 141 6
= 3949 1
s 7
s 2596
= 3952 1
s 9
s 3510
= 3955 166
refl 3954
law 3957
subst 3956 9 2580 3876 3958
= 3952 166
refl 3951
law 3961
subst 3960 7 9 740 3962
subst 3953 3954 3935 3959 3963
addS 6 1
law 3965
subst 3950 3951 3935 3964 3966
intro 3967
gen 3968
mp 3938 3948 3969
gen 3970
mp 12 3933 3971
intro 3972
+ 0 166
= 3974 166
imp 3 3975
all 3976
= 1372 0
ind 3
mp 3978 3979 1374
+ 0 6
= 3981 1
s 2
s 3906
= 3984 166
refl 3983
law 3986
subst 3985 2 1 740 3987
addS 0 1
law 3989
subst 3982 3983 166 3988 3990
intro 3991
gen 3992
mp 3977 3980 3993
mp 4 3973 3994"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → ((((n2 * n3) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n3)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n4) = n3) → False)) → False) → False)) → False)) → False)) → False) → (n4 = 0)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n2)))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)))))))) → ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (((n2 * n3) + n5) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n3)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n4) = n3))))) → (n4 = 0)))))))))) :=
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
