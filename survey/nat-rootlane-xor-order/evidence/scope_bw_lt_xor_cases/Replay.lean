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
v n12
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
v n9
s 72
+ 73 3
v n10
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 72
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 71 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
v n6
= 104 0
v n5
= 106 0
imp 105 107
+ 1 3
v n7
= 109 110
imp 111 9
all 112
imp 113 9
v n8
= 31 115
imp 116 9
all 117
imp 118 9
* 110 104
+ 120 3
v n16
= 121 122
imp 123 9
imp 119 124
imp 125 9
imp 126 9
all 127
imp 128 9
imp 114 129
imp 130 9
imp 108 131
imp 132 9
= 39 0
imp 105 134
* 110 106
+ 136 3
v n15
= 137 138
imp 139 9
imp 119 140
imp 141 9
imp 142 9
all 143
imp 144 9
imp 114 145
imp 146 9
imp 135 147
imp 148 9
= 32 0
imp 105 150
* 110 39
+ 152 3
v n13
= 153 154
imp 155 9
imp 119 156
imp 157 9
imp 158 9
all 159
imp 160 9
imp 114 161
imp 162 9
imp 151 163
imp 164 9
= 2 0
= 13 106
imp 166 167
= 109 2
imp 169 9
all 170
imp 171 9
s 32
+ 173 3
= 174 2
imp 175 9
all 176
imp 177 9
* 2 3
+ 179 32
= 180 104
imp 181 9
all 182
imp 183 9
imp 184 9
imp 178 185
imp 186 9
imp 172 187
imp 188 9
imp 168 189
imp 190 9
= 5 39
imp 166 192
= 24 2
imp 194 9
all 195
imp 196 9
+ 179 13
= 198 106
imp 199 9
all 200
imp 201 9
imp 202 9
imp 197 203
imp 204 9
imp 172 205
imp 206 9
imp 193 207
imp 208 9
= 3 32
imp 166 210
= 31 2
imp 212 9
all 213
imp 214 9
+ 179 5
= 216 39
imp 217 9
all 218
imp 219 9
imp 220 9
imp 215 221
imp 222 9
imp 172 223
imp 224 9
imp 211 225
imp 226 9
= 3 6
imp 107 228
* 1 13
= 3 230
imp 134 231
imp 107 9
imp 134 9
= 13 0
= 5 0
= 3 0
imp 236 237
imp 235 238
imp 234 239
imp 233 240
= 5 1
= 3 1
imp 242 243
imp 235 244
imp 234 245
imp 233 246
= 13 1
imp 236 243
imp 248 249
imp 234 250
imp 233 251
imp 242 237
imp 248 253
imp 234 254
imp 233 255
imp 256 9
imp 252 257
imp 258 9
imp 259 9
imp 247 260
imp 261 9
imp 262 9
imp 241 263
imp 264 9
imp 265 9
imp 232 266
imp 267 9
imp 268 9
imp 229 269
imp 270 9
imp 227 271
imp 209 272
imp 191 273
imp 165 274
imp 149 275
imp 133 276
imp 103 277
all 278
all 279
all 280
all 281
all 282
all 283
all 284
all 285
= 121 138
imp 287 9
imp 119 288
imp 289 9
imp 290 9
all 291
imp 292 9
imp 114 293
imp 294 9
imp 108 295
imp 296 9
v n14
= 137 298
imp 299 9
imp 119 300
imp 301 9
imp 302 9
all 303
imp 304 9
imp 114 305
imp 306 9
imp 135 307
imp 308 9
= 153 25
imp 310 9
imp 119 311
imp 312 9
imp 313 9
all 314
imp 315 9
imp 114 316
imp 317 9
imp 151 318
imp 319 9
imp 320 274
imp 309 321
imp 297 322
imp 103 323
all 324
all 325
all 326
all 327
all 328
all 329
all 330
all 331
= 121 298
imp 333 9
imp 119 334
imp 335 9
imp 336 9
all 337
imp 338 9
imp 114 339
imp 340 9
imp 108 341
imp 342 9
= 137 122
imp 344 9
imp 119 345
imp 346 9
imp 347 9
all 348
imp 349 9
imp 114 350
imp 351 9
imp 135 352
imp 353 9
v n11
= 153 355
imp 356 9
imp 119 357
imp 358 9
imp 359 9
all 360
imp 361 9
imp 114 362
imp 363 9
imp 151 364
imp 365 9
imp 366 274
imp 354 367
imp 343 368
imp 103 369
all 370
all 371
all 372
all 373
all 374
all 375
all 376
all 377
= 121 154
imp 379 9
imp 119 380
imp 381 9
imp 382 9
all 383
imp 384 9
imp 114 385
imp 386 9
imp 108 387
imp 388 9
= 153 75
imp 390 9
imp 119 391
imp 392 9
imp 393 9
all 394
imp 395 9
imp 114 396
imp 397 9
imp 151 398
imp 399 9
imp 400 274
imp 309 401
imp 389 402
imp 103 403
all 404
all 405
all 406
all 407
all 408
all 409
all 410
all 411
= 153 72
imp 413 9
imp 119 414
imp 415 9
imp 416 9
all 417
imp 418 9
imp 114 419
imp 420 9
imp 151 421
imp 422 9
imp 423 274
imp 309 424
imp 133 425
imp 103 426
all 427
all 428
all 429
all 430
all 431
all 432
all 433
all 434
s 115
+ 436 3
= 437 39
imp 438 9
all 439
imp 440 9
= 31 110
imp 442 9
all 443
imp 444 9
imp 445 9
s 106
+ 447 3
= 448 104
imp 449 9
all 450
imp 451 9
imp 452 9
imp 453 9
imp 446 454
imp 441 455
imp 435 456
imp 412 457
imp 378 458
imp 332 459
imp 286 460
all 461
all 462
all 463
all 464
all 465
all 466
all 467
all 468"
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
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
= 7 17
imp 289 89
all 290
imp 291 89
= 25 51
imp 293 89
all 294
imp 295 89
= 0 0
imp 296 297
imp 191 297
= 217 17
imp 300 89
all 301
imp 302 89
+ 51 1
= 304 5
imp 305 89
all 306
imp 307 89
v n7
* 5 309
s 310
+ 311 1
= 312 258
imp 313 89
all 314
imp 315 89
+ 263 310
= 127 317
imp 318 89
all 319
imp 320 89
imp 321 89
imp 316 322
imp 323 89
imp 251 324
imp 236 325
all 326
all 327
s 112
+ 329 1
= 330 219
imp 331 89
all 332
imp 333 89
+ 224 112
= 17 335
imp 336 89
all 337
imp 338 89
imp 339 89
imp 334 340
imp 341 89
imp 342 89
imp 328 343
imp 344 89
imp 345 89
imp 232 346
imp 347 89
imp 348 89
all 349
imp 350 89
imp 351 89
all 352
imp 353 89
* 5 112
= 169 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 204 360
imp 361 89
imp 362 89
imp 354 363
imp 364 89
imp 365 89
all 366
imp 367 89
imp 308 368
imp 303 369
imp 370 89
imp 299 371
imp 372 89
imp 373 89
imp 298 374
imp 375 89
imp 292 376
all 377
all 378
= 217 112
imp 380 89
all 381
imp 382 89
= 304 17
imp 384 89
all 385
imp 386 89
= 113 51
imp 388 89
all 389
imp 390 89
imp 391 191
= 5 0
imp 393 191
v n6
= 169 395
imp 396 89
all 397
imp 398 89
v n8
* 5 400
s 401
+ 402 1
= 403 258
imp 404 89
all 405
imp 406 89
+ 263 401
= 127 408
imp 409 89
all 410
imp 411 89
imp 412 89
imp 407 413
imp 414 89
imp 251 415
imp 399 416
all 417
all 418
s 127
* 420 5
s 421
= 330 422
imp 423 89
all 424
imp 425 89
* 1 422
+ 427 112
= 17 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 426 433
imp 434 89
imp 435 89
imp 419 436
imp 437 89
imp 438 89
imp 232 439
imp 440 89
imp 441 89
all 442
imp 443 89
imp 444 89
all 445
imp 446 89
= 8 112
imp 448 89
all 449
imp 450 89
* 5 127
= 330 452
imp 453 89
all 454
imp 455 89
imp 456 89
imp 451 457
imp 458 89
imp 459 89
imp 447 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 387 465
imp 383 466
imp 467 89
imp 394 468
imp 469 89
imp 470 89
imp 392 471
imp 472 89
imp 473 465
imp 387 474
imp 383 475
all 476
all 477
all 478
= 304 6
imp 480 89
all 481
imp 482 89
all 483
imp 200 292
all 485
all 486
imp 186 89
imp 488 204
all 489
all 490
= 217 127
imp 492 89
all 493
imp 494 89
= 304 112
imp 496 89
all 497
imp 498 89
= 128 51
imp 500 89
all 501
imp 502 89
imp 503 393
= 17 0
imp 505 393
= 169 309
imp 507 89
all 508
imp 509 89
v n9
* 5 511
s 512
+ 513 1
= 514 258
imp 515 89
all 516
imp 517 89
+ 263 512
= 127 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 518 524
imp 525 89
imp 251 526
imp 510 527
all 528
all 529
s 252
* 531 5
s 532
= 330 533
imp 534 89
all 535
imp 536 89
* 1 533
+ 538 112
= 17 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
imp 546 89
imp 530 547
imp 548 89
imp 549 89
imp 232 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 555 89
all 556
imp 557 89
= 8 127
imp 559 89
all 560
imp 561 89
+ 420 1
= 563 253
imp 564 89
all 565
imp 566 89
imp 567 89
imp 562 568
imp 569 89
imp 570 89
imp 558 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 499 576
imp 495 577
imp 578 89
imp 506 579
imp 580 89
imp 581 89
imp 504 582
imp 583 89
imp 456 584
imp 451 585
imp 447 586
imp 499 587
imp 495 588
all 589
all 590
all 591
all 592
= 563 531
imp 594 89
all 595
imp 596 89
+ 421 112
= 598 252
* 420 1
+ 600 17
= 601 252
imp 602 204
imp 599 603
imp 597 604
all 605
all 606
all 607
all 608
all 609
all 610
= 169 329
imp 612 89
all 613
imp 614 89
* 329 1
+ 616 17
= 617 127
imp 618 89
all 619
imp 620 89
imp 621 89
imp 615 622
imp 623 89
= 7 329
imp 625 89
all 626
imp 627 89
+ 616 5
= 629 127
imp 630 89
all 631
imp 632 89
imp 633 89
imp 628 634
imp 635 89
imp 636 104
imp 624 637
all 638
all 639
all 640
all 641
* 238 1
+ 643 5
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 242 649
imp 650 89
imp 251 651
all 652
all 653
all 654
all 655
* 329 127
s 657
= 169 658
imp 659 89
all 660
imp 661 89
* 1 658
+ 663 17
= 252 664
imp 665 89
all 666
imp 667 89
imp 668 89
imp 662 669
imp 670 89
= 7 658
imp 672 89
all 673
imp 674 89
+ 663 5
= 252 676
imp 677 89
all 678
imp 679 89
imp 680 89
imp 675 681
imp 682 89
imp 683 104
imp 671 684
all 685
all 686
all 687
all 688
all 689
* 5 395
s 691
+ 692 1
= 693 258
imp 694 89
all 695
imp 696 89
+ 263 691
= 127 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
imp 251 705
imp 236 706
all 707
all 708
imp 709 343
imp 710 89
imp 711 89
imp 232 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 717 89
all 718
imp 719 89
= 1 51
imp 720 721
all 722
all 723
= 629 17
imp 725 89
all 726
imp 727 89
imp 728 89
imp 628 729
imp 730 89
imp 731 89
all 732
imp 733 89
all 734
all 735
imp 651 251
all 737
all 738
all 739
all 740
imp 251 89
all 742
imp 743 89
all 744
all 745
all 746
s 395
= 169 748
imp 749 89
all 750
imp 751 89
imp 752 325
all 753
all 754
s 420
* 756 5
s 757
= 330 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 112
= 17 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
imp 771 89
imp 755 772
imp 773 89
imp 774 89
imp 232 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 510 416
all 784
all 785
imp 786 547
imp 787 89
imp 788 89
imp 232 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 794 89
all 795
imp 796 89
* 1 112
= 5 798
imp 799 89
imp 797 800
imp 801 89
imp 802 89
all 803
imp 804 89
imp 783 805
all 806
all 807
all 808
= 304 69
imp 810 89
all 811
imp 812 89
imp 308 813
imp 387 814
all 815
all 816
imp 399 325
all 818
all 819
imp 820 436
imp 821 89
imp 822 89
imp 232 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 831 308
all 832
all 833
imp 308 834
all 835
= 563 112
imp 837 89
all 838
imp 839 89
s 146
+ 841 1
= 842 148
imp 843 89
all 844
imp 845 89
imp 108 846
imp 387 847
imp 840 848
all 849
all 850
all 851
all 852
imp 391 393
imp 191 393
= 169 452
imp 856 89
all 857
imp 858 89
imp 859 89
imp 204 860
imp 861 89
imp 862 89
imp 797 863
imp 864 89
imp 865 89
all 866
imp 867 89
imp 308 868
imp 383 869
imp 870 89
imp 855 871
imp 872 89
imp 873 89
imp 854 874
imp 875 89
imp 831 876
imp 383 877
all 878
all 879
all 880
* 112 1
= 882 17
imp 883 89
all 884
imp 885 89
= 882 69
imp 887 89
all 888
imp 889 89
imp 886 890
all 891
all 892
all 893
imp 173 108
all 895
all 896
= 25 69
imp 898 89
all 899
imp 900 89
imp 308 901
all 902
all 903
= 59 17
imp 905 89
all 906
imp 907 89
imp 451 908
imp 308 909
all 910
imp 121 89
imp 911 912
imp 913 89
imp 914 89
imp 308 915
imp 916 89
imp 917 89
all 918
imp 919 89
all 920
all 921
imp 308 197
all 923
* 5 5
* 5 925
s 926
= 58 927
imp 928 89
all 929
imp 930 89
imp 308 931
all 932
* 112 17
* 934 59
* 148 70
= 935 936
all 937
all 938
all 939
all 940
= 304 127
imp 942 89
all 943
imp 944 89
= 59 252
imp 946 89
all 947
imp 948 89
imp 562 949
imp 308 950
all 951
= 25 112
imp 953 89
all 954
imp 955 89
* 168 252
s 957
* 958 5
* 329 252
s 960
* 961 1
s 962
= 959 963
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 292 970
imp 956 971
imp 952 972
imp 945 973
all 974
all 975
all 976
all 977
s 70
* 5 979
+ 980 1
* 17 981
s 982
s 69
* 984 979
= 983 985
all 986
all 987
all 988
= 59 112
imp 990 89
all 991
imp 992 89
imp 204 993
imp 308 994
all 995
= 7 112
imp 997 89
all 998
imp 999 89
* 6 127
s 1001
* 1002 1
* 658 17
s 1004
= 1003 1005
imp 1006 89
all 1007
imp 1008 89
imp 1000 1009
all 1010
imp 1011 89
all 1012
imp 1013 89
imp 996 1014
imp 387 1015
all 1016
all 1017
s 616
+ 934 5
* 1019 1020
+ 17 1021
* 1 1020
+ 1023 17
* 1024 329
+ 1025 5
= 1022 1026
all 1027
all 1028
all 1029
all 1030
* 658 1
= 1032 5
imp 1033 89
all 1034
imp 1035 89
+ 252 5
= 1037 664
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 662 1042
imp 1043 89
imp 1036 1044
imp 671 1045
all 1046
all 1047
all 1048
all 1049
all 1050
= 59 127
imp 1052 89
all 1053
imp 1054 89
imp 451 1055
imp 308 1056
all 1057
= 5 664
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 662 1063
imp 1064 89
= 169 252
imp 1066 89
all 1067
imp 1068 89
* 168 395
s 1070
= 7 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 5
= 309 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
= 112 1077
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1075 1089
imp 1090 89
imp 1084 1091
imp 1069 1092
all 1093
all 1094
imp 1095 89
imp 1065 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 451 1101
imp 1058 1102
imp 499 1103
all 1104
all 1105
all 1106
all 1107
imp 251 562
all 1109
all 1110
all 1111
all 1112
= 128 5
imp 1114 89
all 1115
imp 1116 89
* 168 127
s 1118
= 7 1119
imp 1120 89
all 1121
imp 1122 89
* 1 1119
+ 1124 5
= 112 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1123 1130
imp 1131 89
imp 1084 1132
imp 1069 1133
all 1134
all 1135
imp 1136 89
all 1137
imp 1138 89
imp 1117 1139
imp 911 1140
imp 308 1141
all 1142
all 1143
all 1144
all 1145
* 168 309
s 1147
= 7 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 5
= 400 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1161 251
imp 399 1162
all 1163
all 1164
imp 1165 89
imp 435 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
all 1174
all 1175
all 1176
all 1177
* 168 400
s 1179
= 7 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 5
= 511 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
imp 1193 1084
imp 1069 1194
all 1195
all 1196
= 169 112
imp 1198 89
all 1199
imp 1200 89
= 252 1125
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1123 1206
imp 1207 89
imp 1208 1084
imp 1201 1209
imp 1197 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
all 1217
* 112 252
s 1219
+ 1220 1
= 1221 758
imp 1222 89
all 1223
imp 1224 89
+ 763 1219
= 17 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1225 1231
imp 1232 89
imp 1233 89
imp 755 1234
imp 1235 89
imp 1236 89
imp 232 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 831 1245
all 1246
all 1247
all 1248
= 217 5
imp 1250 89
all 1251
imp 1252 89
= 6 0
imp 1254 191
= 304 168
imp 1256 89
all 1257
imp 1258 89
= 8 329
imp 1260 89
all 1261
imp 1262 89
s 329
+ 1264 1
= 1265 452
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 447 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1259 1278
imp 383 1279
imp 1280 89
imp 1255 1281
imp 1282 89
imp 1283 89
imp 392 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
all 1289
imp 1253 1290
all 1291
= 8 51
imp 1293 89
all 1294
imp 1295 89
imp 1296 297
imp 297 297
= 304 0
imp 1299 89
all 1300
imp 1301 89
= 8 0
imp 1303 89
all 1304
imp 1305 89
* 5 17
= 304 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 1314 89
imp 720 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1302 1320
imp 1253 1321
imp 1322 89
imp 1298 1323
imp 1324 89
imp 1325 89
imp 1297 1326
imp 1327 89
all 1328
imp 296 376
all 1330
all 1331
imp 473 89
all 1333
imp 1334 89
all 1335
all 1336
imp 831 89
all 1338
imp 1339 89
all 1340
all 1341
+ 69 1
= 1343 112
imp 1344 89
imp 1000 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 308 1353
all 1354
all 1355
= 7 127
imp 1357 89
all 1358
imp 1359 89
+ 934 1
= 1361 127
imp 1362 89
imp 1360 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 499 1368
imp 1369 89
imp 506 1370
imp 1371 89
imp 1347 1372
all 1373
all 1374
all 1375
all 1376
imp 387 1350
imp 1378 89
imp 394 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
all 1384
all 1385
= 1 112
imp 505 1387
+ 882 5
= 1389 127
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1000 1394
imp 1395 89
imp 499 1396
imp 1397 89
imp 1388 1398
imp 1399 89
imp 1347 1400
all 1401
all 1402
all 1403
all 1404
= 1 17
imp 393 1406
+ 70 5
= 1408 112
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 292 1413
imp 1414 89
imp 387 1415
imp 1416 89
imp 1407 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
all 1422
all 1423
+ 309 1
= 1425 51
imp 1426 89
all 1427
imp 1428 89
+ 395 1
= 1430 51
imp 1431 89
all 1432
imp 1433 89
+ 252 1
= 1435 51
imp 1436 89
all 1437
imp 1438 89
= 395 0
= 252 0
= 112 0
imp 1441 1442
imp 1440 1443
= 252 51
= 112 51
imp 1445 1446
imp 1440 1447
= 395 51
imp 1441 1446
imp 1449 1450
imp 1445 1442
imp 1449 1452
imp 1453 89
imp 1451 1454
imp 1455 89
imp 1456 89
imp 1448 1457
imp 1458 89
imp 1459 89
imp 1444 1460
imp 1461 89
= 127 0
imp 1463 505
imp 1441 1464
= 127 51
= 17 51
imp 1466 1467
imp 1441 1468
imp 1463 1467
imp 1445 1470
imp 1466 505
imp 1445 1472
imp 1473 89
imp 1471 1474
imp 1475 89
imp 1476 89
imp 1469 1477
imp 1478 89
imp 1479 89
imp 1465 1480
imp 1481 89
imp 1440 393
imp 1463 1483
= 5 51
imp 1449 1485
imp 1463 1486
imp 1440 1485
imp 1466 1488
imp 1449 393
imp 1466 1490
imp 1491 89
imp 1489 1492
imp 1493 89
imp 1494 89
imp 1487 1495
imp 1496 89
imp 1497 89
imp 1484 1498
imp 1499 89
imp 1463 191
imp 1442 1501
imp 1466 721
imp 1442 1503
imp 1463 721
imp 1446 1505
imp 1466 191
imp 1446 1507
imp 1508 89
imp 1506 1509
imp 1510 89
imp 1511 89
imp 1504 1512
imp 1513 89
imp 1514 89
imp 1502 1515
imp 1516 89
imp 505 89
imp 1449 1518
imp 1519 89
imp 1520 89
imp 393 89
imp 1445 1522
imp 1523 89
imp 1524 89
imp 1442 89
imp 1466 1526
imp 1527 89
imp 1528 89
imp 1529 89
imp 1525 1530
imp 1521 1531
imp 721 1532
imp 1517 1533
imp 1500 1534
imp 1482 1535
imp 1462 1536
imp 1439 1537
imp 1434 1538
imp 1429 1539
all 1540
all 1541
all 1542
all 1543
all 1544
all 1545
all 1546
= 330 252
imp 1548 89
all 1549
imp 1550 89
* 127 112
+ 1552 17
= 1553 252
imp 1554 89
imp 1551 1555
imp 1556 89
= 7 252
imp 1558 89
all 1559
imp 1560 89
* 127 5
+ 1562 1
= 1563 252
imp 1564 89
imp 1561 1565
imp 1566 89
= 112 5
= 17 1
imp 1569 89
imp 1568 1570
imp 1571 89
imp 1567 1572
imp 1557 1573
all 1574
all 1575
all 1576
all 1577
all 1578
all 1579
= 5 112
imp 505 1581
+ 882 17
= 1583 127
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1201 1588
imp 1589 89
imp 499 1590
imp 1591 89
imp 1582 1592
imp 1593 89
imp 1400 104
imp 1594 1595
all 1596
all 1597
all 1598
all 1599
= 1408 0
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 292 1605
imp 1606 89
imp 387 1607
imp 1608 89
imp 394 1609
imp 1610 89
imp 1611 191
all 1612
all 1613
= 400 0
= 216 0
= 17 127
imp 1616 1617
= 304 216
imp 1619 89
all 1620
imp 1621 89
= 330 216
imp 1623 89
all 1624
imp 1625 89
* 216 1
+ 1627 112
= 1628 252
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1626 1633
imp 1634 89
imp 1622 1635
imp 1636 89
imp 1618 1637
imp 1638 89
imp 1616 1581
= 169 216
imp 1641 89
all 1642
imp 1643 89
+ 1627 17
= 1645 127
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1644 1650
imp 1651 89
imp 1622 1652
imp 1653 89
imp 1640 1654
imp 1655 89
* 309 5
= 1 1657
imp 1463 1658
* 395 17
= 1 1660
imp 1442 1661
imp 1463 89
= 1 400
imp 393 1664
imp 505 1665
imp 1526 1666
imp 1663 1667
= 1 309
imp 1485 1669
imp 505 1670
imp 1526 1671
imp 1663 1672
= 1 395
imp 393 1674
imp 1467 1675
imp 1526 1676
imp 1663 1677
= 1 252
imp 1485 1679
imp 1467 1680
imp 1526 1681
imp 1663 1682
imp 1683 89
imp 1678 1684
imp 1685 89
imp 1686 89
imp 1673 1687
imp 1688 89
imp 1689 89
imp 1668 1690
imp 1691 89
imp 1692 89
imp 1662 1693
imp 1694 89
imp 1695 89
imp 1659 1696
imp 1697 89
imp 1681 89
imp 1676 1699
imp 1700 89
imp 1701 89
imp 1671 1702
imp 1703 89
imp 1704 89
imp 1666 1705
imp 1706 89
imp 1698 1707
imp 1656 1708
imp 1639 1709
imp 1615 1710
all 1711
all 1712
all 1713
all 1714
all 1715
all 1716
all 1717
all 1718
all 1719
v n12
= 169 1721
imp 1722 89
all 1723
imp 1724 89
* 5 216
s 1726
+ 1727 1
= 1728 258
imp 1729 89
all 1730
imp 1731 89
+ 263 1726
= 127 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
imp 1732 1738
imp 1739 89
imp 251 1740
imp 1725 1741
all 1742
all 1743
s 511
+ 1745 1
v n10
s 1747
* 1748 5
s 1749
= 1746 1750
imp 1751 89
all 1752
imp 1753 89
* 1 1750
+ 1755 511
= 17 1756
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
imp 1754 1761
imp 1762 89
imp 1763 89
imp 1744 1764
imp 1765 89
imp 1766 89
imp 232 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1440 1441
= 304 309
imp 1777 89
all 1778
imp 1779 89
= 7 400
imp 1781 89
all 1782
imp 1783 89
* 309 395
+ 1785 1
v n31
= 1786 1787
imp 1788 89
imp 1784 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1780 1794
imp 1795 89
imp 1776 1796
imp 1797 89
imp 1440 1463
* 309 252
+ 1800 1
v n30
= 1801 1802
imp 1803 89
imp 1784 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1780 1809
imp 1810 89
imp 1799 1811
imp 1812 89
imp 1440 1442
* 309 127
+ 1815 1
v n28
= 1816 1817
imp 1818 89
imp 1784 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1780 1824
imp 1825 89
imp 1814 1826
imp 1827 89
= 17 252
imp 1616 1829
= 1628 395
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1626 1835
imp 1836 89
imp 1622 1837
imp 1838 89
imp 1830 1839
imp 1840 89
= 5 127
imp 1616 1842
= 1645 252
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 1644 1848
imp 1849 89
imp 1622 1850
imp 1851 89
imp 1843 1852
imp 1853 89
imp 1616 1387
= 7 216
imp 1856 89
all 1857
imp 1858 89
+ 1627 5
= 1860 127
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 1859 1865
imp 1866 89
imp 1622 1867
imp 1868 89
imp 1855 1869
imp 1870 89
= 1 218
imp 1441 1872
* 51 17
= 1 1874
imp 1463 1875
imp 1441 89
imp 505 394
imp 1663 1878
imp 1877 1879
imp 1485 721
imp 505 1881
imp 1663 1882
imp 1877 1883
imp 393 721
imp 1467 1885
imp 1663 1886
imp 1877 1887
imp 1485 191
imp 1467 1889
imp 1663 1890
imp 1877 1891
imp 1892 89
imp 1888 1893
imp 1894 89
imp 1895 89
imp 1884 1896
imp 1897 89
imp 1898 89
imp 1880 1899
imp 1900 89
imp 1901 89
imp 1876 1902
imp 1903 89
imp 1904 89
imp 1873 1905
imp 1906 89
imp 1871 1907
imp 1854 1908
imp 1841 1909
imp 1828 1910
imp 1813 1911
imp 1798 1912
imp 1775 1913
all 1914
all 1915
all 1916
all 1917
all 1918
all 1919
all 1920
all 1921
= 1786 1802
imp 1923 89
imp 1784 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1780 1929
imp 1930 89
imp 1776 1931
imp 1932 89
v n29
= 1801 1934
imp 1935 89
imp 1784 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1780 1941
imp 1942 89
imp 1799 1943
imp 1944 89
v n27
= 1816 1946
imp 1947 89
imp 1784 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1780 1953
imp 1954 89
imp 1814 1955
imp 1956 89
imp 1957 1910
imp 1945 1958
imp 1933 1959
imp 1775 1960
all 1961
all 1962
all 1963
all 1964
all 1965
all 1966
all 1967
all 1968
= 1786 1934
imp 1970 89
imp 1784 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1780 1976
imp 1977 89
imp 1776 1978
imp 1979 89
= 1801 1787
imp 1981 89
imp 1784 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1780 1987
imp 1988 89
imp 1799 1989
imp 1990 89
v n26
= 1816 1992
imp 1993 89
imp 1784 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1780 1999
imp 2000 89
imp 1814 2001
imp 2002 89
imp 2003 1910
imp 1991 2004
imp 1980 2005
imp 1775 2006
all 2007
all 2008
all 2009
all 2010
all 2011
all 2012
all 2013
all 2014
= 1786 1817
imp 2016 89
imp 1784 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 1780 2022
imp 2023 89
imp 1776 2024
imp 2025 89
v n25
= 1816 2027
imp 2028 89
imp 1784 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 1780 2034
imp 2035 89
imp 1814 2036
imp 2037 89
imp 2038 1910
imp 1945 2039
imp 2026 2040
imp 1775 2041
all 2042
all 2043
all 2044
all 2045
all 2046
all 2047
all 2048
all 2049
v n23
= 169 2051
imp 2052 89
all 2053
imp 2054 89
imp 2055 1741
all 2056
all 2057
+ 531 1
v n21
s 2060
* 2061 5
s 2062
= 2059 2063
imp 2064 89
all 2065
imp 2066 89
* 1 2063
+ 2068 252
= 17 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2067 2074
imp 2075 89
imp 2076 89
imp 2058 2077
imp 2078 89
imp 2079 89
imp 232 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
v n20
= 1361 2089
imp 2090 89
imp 1360 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 499 2096
imp 2097 89
imp 506 2098
imp 2099 89
= 1 5
imp 1616 2101
= 1860 17
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 1859 2107
imp 2108 89
imp 1622 2109
imp 2110 89
imp 2102 2111
imp 2112 89
imp 2113 721
imp 2100 2114
imp 2088 2115
all 2116
all 2117
all 2118
= 169 2089
imp 2120 89
all 2121
imp 2122 89
imp 2123 1741
all 2124
all 2125
v n17
s 2127
+ 2128 1
v n18
s 2130
* 2131 5
s 2132
= 2129 2133
imp 2134 89
all 2135
imp 2136 89
* 1 2133
+ 2138 2127
= 17 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2137 2144
imp 2145 89
imp 2146 89
imp 2126 2147
imp 2148 89
imp 2149 89
imp 232 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
v n14
= 2159 0
v n13
= 2161 0
imp 2160 2162
v n15
= 304 2164
imp 2165 89
all 2166
imp 2167 89
v n16
= 7 2169
imp 2170 89
all 2171
imp 2172 89
* 2164 2159
+ 2174 1
= 2175 2051
imp 2176 89
imp 2173 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2168 2182
imp 2183 89
imp 2163 2184
imp 2185 89
= 1721 0
imp 2160 2187
* 2164 2161
+ 2189 1
v n22
= 2190 2191
imp 2192 89
imp 2173 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2168 2198
imp 2199 89
imp 2188 2200
imp 2201 89
v n11
= 2203 0
imp 2160 2204
* 2164 1721
+ 2206 1
= 2207 2060
imp 2208 89
imp 2173 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2168 2214
imp 2215 89
imp 2205 2216
imp 2217 89
= 1747 0
imp 2160 2219
* 2164 2203
+ 2221 1
= 2222 2089
imp 2223 89
imp 2173 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2168 2229
imp 2230 89
imp 2220 2231
imp 2232 89
= 511 0
imp 2160 2234
* 2164 1747
+ 2236 1
v n19
= 2237 2238
imp 2239 89
imp 2173 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2168 2245
imp 2246 89
imp 2235 2247
imp 2248 89
imp 2160 1615
* 2164 511
+ 2251 1
= 2252 2130
imp 2253 89
imp 2173 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2168 2259
imp 2260 89
imp 2250 2261
imp 2262 89
= 309 0
imp 2160 2264
* 2164 400
+ 2266 1
= 2267 2127
imp 2268 89
imp 2173 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2168 2274
imp 2275 89
imp 2265 2276
imp 2277 89
= 395 2161
imp 1616 2279
s 309
+ 2281 1
= 2282 216
imp 2283 89
all 2284
imp 2285 89
+ 1627 309
= 2287 2159
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 2286 2292
imp 2293 89
imp 1622 2294
imp 2295 89
imp 2280 2296
imp 2297 89
= 252 1721
imp 1616 2299
+ 748 1
= 2301 216
imp 2302 89
all 2303
imp 2304 89
+ 1627 395
= 2306 2161
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 2305 2311
imp 2312 89
imp 1622 2313
imp 2314 89
imp 2300 2315
imp 2316 89
= 127 2203
imp 1616 2318
= 2059 216
imp 2320 89
all 2321
imp 2322 89
+ 1627 252
= 2324 1721
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2323 2329
imp 2330 89
imp 1622 2331
imp 2332 89
imp 2319 2333
imp 2334 89
= 112 1747
imp 1616 2336
= 563 216
imp 2338 89
all 2339
imp 2340 89
+ 1627 127
= 2342 2203
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2341 2347
imp 2348 89
imp 1622 2349
imp 2350 89
imp 2337 2351
imp 2352 89
= 17 511
imp 1616 2354
= 1628 1747
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 1626 2360
imp 2361 89
imp 1622 2362
imp 2363 89
imp 2355 2364
imp 2365 89
= 5 400
imp 1616 2367
= 1645 511
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 1644 2373
imp 2374 89
imp 1622 2375
imp 2376 89
imp 2368 2377
imp 2378 89
imp 1616 1669
= 1860 400
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 1859 2385
imp 2386 89
imp 1622 2387
imp 2388 89
imp 2380 2389
imp 2390 89
imp 2391 1532
imp 2379 2392
imp 2366 2393
imp 2353 2394
imp 2335 2395
imp 2317 2396
imp 2298 2397
imp 2278 2398
imp 2263 2399
imp 2249 2400
imp 2233 2401
imp 2218 2402
imp 2202 2403
imp 2186 2404
imp 2158 2405
imp 2119 2406
imp 2050 2407
imp 2015 2408
imp 1969 2409
imp 1922 2410
all 2411
all 2412
all 2413
all 2414
all 2415
all 2416
all 2417
all 2418
all 2419
all 2420
all 2421
all 2422
all 2423
all 2424
all 2425
all 2426
all 2427
all 2428
all 2429
all 2430
all 2431
all 2432
all 2433
imp 1616 721
= 1860 51
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 1859 2440
imp 2441 89
imp 1622 2442
imp 2443 89
imp 2435 2444
imp 2445 89
imp 2446 721
all 2447
= 70 5
imp 2449 89
all 2450
imp 2451 89
imp 192 108
imp 2452 2453
all 2454
all 2455
= 563 533
imp 2457 89
all 2458
imp 2459 89
+ 538 127
= 17 2461
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
imp 2460 2466
imp 2467 89
imp 2468 89
imp 786 2469
imp 2470 89
imp 2471 89
imp 232 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 797 104
imp 2480 2481
all 2482
all 2483
all 2484
all 2485
imp 399 527
all 2487
all 2488
imp 2489 436
imp 2490 89
imp 2491 89
imp 232 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
+ 400 395
= 169 2501
imp 2502 89
all 2503
imp 2504 89
imp 2505 527
all 2506
all 2507
* 252 112
s 2509
+ 2510 1
+ 395 127
s 2512
* 2513 5
s 2514
= 2511 2515
imp 2516 89
all 2517
imp 2518 89
* 1 2515
+ 2520 2509
= 17 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
imp 2519 2526
imp 2527 89
imp 2528 89
imp 2508 2529
imp 2530 89
imp 2531 89
imp 232 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2500 2540
all 2541
all 2542
imp 831 2543
all 2544
all 2545
all 2546
= 169 400
imp 2548 89
all 2549
imp 2550 89
imp 2551 527
all 2552
all 2553
* 748 5
s 2555
= 563 2556
imp 2557 89
all 2558
imp 2559 89
* 1 2556
+ 2561 127
= 17 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 2560 2567
imp 2568 89
imp 2569 89
imp 2554 2570
imp 2571 89
imp 2572 89
imp 232 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 558 2452
imp 2581 2582
imp 132 2583
all 2584
all 2585
all 2586
all 2587
all 2588
= 304 252
imp 2590 89
all 2591
imp 2592 89
imp 558 108
imp 2581 2594
imp 132 2595
imp 2593 2596
all 2597
all 2598
all 2599
all 2600
all 2601
= 217 252
imp 2603 89
all 2604
imp 2605 89
imp 1439 505
imp 1442 505
* 5 1747
s 2609
+ 2610 1
= 2611 258
imp 2612 89
all 2613
imp 2614 89
+ 263 2609
= 127 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2615 2621
imp 2622 89
imp 251 2623
imp 2551 2624
all 2625
all 2626
= 330 2556
imp 2628 89
all 2629
imp 2630 89
+ 2561 112
= 17 2632
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
imp 2631 2637
imp 2638 89
imp 2639 89
imp 2627 2640
imp 2641 89
imp 2642 89
imp 232 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
= 8 252
imp 2652 89
all 2653
imp 2654 89
= 2059 691
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 2655 2660
imp 2661 89
imp 2662 89
imp 2651 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 945 2668
imp 2606 2669
imp 2670 89
imp 2608 2671
imp 2672 89
imp 2673 89
imp 2607 2674
imp 2675 89
= 330 17
imp 2677 89
all 2678
imp 2679 89
= 563 5
imp 2681 89
all 2682
imp 2683 89
imp 2500 2684
imp 2680 2685
imp 2676 2686
imp 945 2687
imp 2606 2688
all 2689
all 2690
all 2691
all 2692
all 2693
imp 562 956
imp 2500 2695
imp 2676 2696
imp 2606 2697
all 2698
all 2699
all 2700
all 2701
all 2702
imp 2606 2687
all 2704
all 2705
all 2706
all 2707
all 2708
imp 1400 1347
imp 1372 2710
imp 499 2711
all 2712
all 2713
all 2714
all 2715
imp 1400 1344
imp 1372 2717
all 2718
all 2719
all 2720
all 2721
all 1345
imp 2723 89
imp 1381 2724
all 2725
all 2726
all 2727
s 133
+ 2729 1
= 2730 135
imp 2731 89
all 2732
imp 2733 89
imp 108 2734
imp 840 2735
all 2736
all 2737
all 2738
all 2739
* 17 6
= 330 2741
imp 2742 89
all 2743
imp 2744 89
imp 1381 2745
imp 387 2746
all 2747
all 2748
all 2749
+ 148 1
= 2751 127
imp 2752 89
all 2753
imp 2754 89
imp 204 2755
imp 2755 204
imp 2757 89
imp 2756 2758
imp 2759 89
imp 1372 2760
imp 499 2761
all 2762
all 2763
all 2764
all 2765
imp 2500 562
imp 956 2767
imp 2676 2768
imp 945 2769
imp 2606 2770
all 2771
all 2772
all 2773
all 2774
all 2775
imp 1306 191
all 2777
imp 473 191
imp 391 2779
all 2780
all 2781
all 2782
all 2770
all 2784
all 2785
all 2786
all 2787
= 217 51
imp 2789 89
all 2790
imp 2791 89
imp 2792 191
= 217 216
imp 2794 89
all 2795
imp 2796 89
imp 399 1741
all 2798
all 2799
imp 2800 436
imp 2801 89
imp 2802 89
imp 232 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
= 330 1726
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
imp 451 2816
imp 2817 89
imp 2818 89
imp 2811 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 387 2824
imp 2797 2825
imp 2826 89
imp 394 2827
imp 2828 89
imp 2829 89
imp 2793 2830
imp 2831 89
imp 2551 1741
all 2833
all 2834
= 2059 2556
imp 2836 89
all 2837
imp 2838 89
+ 2561 252
= 17 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 2839 2845
imp 2846 89
imp 2847 89
imp 2835 2848
imp 2849 89
imp 2850 89
imp 232 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
= 1361 252
imp 2860 89
imp 1360 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 499 2866
imp 2867 89
imp 506 2868
imp 2869 89
imp 2870 2114
imp 2859 2871
all 2872
all 2873
all 2874
imp 2832 2875
imp 1522 2876
all 2877
all 2878
imp 505 191
imp 1360 2753
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 499 2885
imp 2886 89
imp 2880 2887
imp 2888 89
imp 2889 104
imp 1372 2890
all 2891
all 2892
all 2893
all 2894
imp 1442 393
= 147 252
imp 2897 89
imp 1561 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 945 2903
imp 2904 89
imp 2896 2905
imp 2906 89
= 2751 17
imp 2908 89
imp 1360 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 499 2914
imp 2915 89
imp 2880 2916
imp 2917 89
= 934 0
imp 2919 191
= 304 1552
imp 2921 89
all 2922
imp 2923 89
* 252 127
= 7 2925
imp 2926 89
all 2927
imp 2928 89
* 1552 5
+ 2930 1
= 2931 252
imp 2932 89
imp 2929 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2924 2938
imp 2939 89
imp 2920 2940
imp 2941 89
imp 2918 2942
imp 2907 2943
imp 499 2944
imp 945 2945
all 2946
all 2947
all 2948
all 2949
all 2950
s 400
+ 2952 1
= 2953 1750
imp 2954 89
all 2955
imp 2956 89
+ 1755 400
= 17 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2957 2963
imp 2964 89
imp 2965 89
imp 1744 2966
imp 2967 89
imp 2968 89
imp 232 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 1441 1463
= 304 395
imp 2979 89
all 2980
imp 2981 89
= 7 309
imp 2983 89
all 2984
imp 2985 89
* 395 252
+ 2987 1
= 2988 511
imp 2989 89
imp 2986 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2982 2995
imp 2996 89
imp 2978 2997
imp 2998 89
= 169 2203
imp 3000 89
all 3001
imp 3002 89
imp 3003 1741
all 3004
all 3005
* 1745 5
s 3007
= 2301 3008
imp 3009 89
all 3010
imp 3011 89
* 1 3008
+ 3013 395
= 17 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 3012 3019
imp 3020 89
imp 3021 89
imp 3006 3022
imp 3023 89
imp 3024 89
imp 232 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
+ 1552 1
= 3034 252
imp 3035 89
imp 1561 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 945 3041
imp 3042 89
imp 2608 3043
imp 3044 89
+ 1721 2203
= 169 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 1741
all 3051
all 3052
+ 1747 511
s 3054
* 3055 5
s 3056
= 563 3057
imp 3058 89
all 3059
imp 3060 89
* 1 3057
+ 3062 127
= 17 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 3061 3068
imp 3069 89
imp 3070 89
imp 3053 3071
imp 3072 89
imp 3073 89
imp 232 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
= 1343 511
imp 3083 89
imp 1000 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 387 3089
imp 3090 89
imp 394 3091
imp 3092 89
imp 3093 1569
imp 3082 3094
imp 3045 3095
imp 3033 3096
imp 2999 3097
imp 2977 3098
all 3099
all 3100
all 3101
all 3102
all 3103
all 3104
all 3105
all 3106
all 3107
= 1361 395
imp 3109 89
imp 1360 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 499 3115
imp 3116 89
imp 506 3117
imp 3118 89
= 2751 252
imp 3120 89
imp 1360 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 499 3126
imp 3127 89
imp 2880 3128
imp 3129 89
+ 2164 2203
= 169 3131
imp 3132 89
all 3133
imp 3134 89
imp 3135 1741
all 3136
all 3137
+ 2161 511
s 3139
* 3140 5
s 3141
= 2953 3142
imp 3143 89
all 3144
imp 3145 89
* 1 3142
+ 3147 400
= 17 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 3146 3153
imp 3154 89
imp 3155 89
imp 3138 3156
imp 3157 89
imp 3158 89
imp 232 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
= 2988 2161
imp 3168 89
imp 2986 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 2982 3174
imp 3175 89
imp 2978 3176
imp 3177 89
= 112 127
imp 1616 3179
= 2342 252
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 2341 3185
imp 3186 89
imp 1622 3187
imp 3188 89
imp 3180 3189
imp 3190 89
= 2059 3142
imp 3192 89
all 3193
imp 3194 89
+ 3147 252
= 17 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3195 3201
imp 3202 89
imp 3203 89
imp 3138 3204
imp 3205 89
imp 3206 89
imp 232 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
= 1361 1721
imp 3216 89
imp 1360 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 499 3222
imp 3223 89
imp 506 3224
imp 3225 89
= 112 1
imp 2113 3227
imp 3226 3228
imp 3215 3229
imp 3191 3230
imp 3178 3231
imp 3167 3232
all 3233
all 3234
all 3235
all 3236
all 3237
all 3238
all 3239
= 2953 3008
imp 3241 89
all 3242
imp 3243 89
+ 3013 400
= 17 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3244 3250
imp 3251 89
imp 3252 89
imp 3006 3253
imp 3254 89
imp 3255 89
imp 232 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
= 2059 3008
imp 3265 89
all 3266
imp 3267 89
+ 3013 252
= 17 3269
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
imp 3268 3274
imp 3275 89
imp 3276 89
imp 3006 3277
imp 3278 89
imp 3279 89
imp 232 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
= 1361 400
imp 3289 89
imp 1360 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 499 3295
imp 3296 89
imp 506 3297
imp 3298 89
imp 3299 3228
imp 3288 3300
imp 3191 3301
imp 2999 3302
imp 3264 3303
all 3304
all 3305
all 3306
all 3307
all 3308
all 3309
all 3310
imp 3240 3311
imp 3130 3312
imp 3119 3313
imp 2859 3314
all 3315
all 3316
all 3317
all 3318
all 3319
all 3320
= 169 51
imp 3322 89
all 3323
imp 3324 89
imp 3325 272
all 3326
all 3327
* 216 5
s 3329
= 330 3330
imp 3331 89
all 3332
imp 3333 89
* 1 3330
+ 3335 112
= 17 3336
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
imp 3334 3341
imp 3342 89
imp 3343 89
imp 3328 3344
imp 3345 89
imp 3346 89
imp 232 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
all 3355
imp 2113 191
imp 2870 3357
imp 2859 3358
all 3359
all 3360
all 3361
all 3362
imp 3363 191
all 3364
= 1343 0
imp 3366 89
imp 1000 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 387 3372
imp 3373 89
imp 394 3374
imp 3375 89
imp 3376 191
all 3377
all 3378
= 2988 0
imp 3380 89
imp 2986 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 2982 3386
imp 3387 89
imp 2978 3388
imp 3389 89
imp 3390 3302
imp 3264 3391
all 3392
all 3393
all 3394
all 3395
all 3396
all 3397
all 3398
= 0 1
imp 3399 3400
all 3401
imp 3311 104
all 3403
all 3404
imp 3119 3357
imp 2859 3406
all 3407
all 3408
all 3409
= 2988 1747
imp 3411 89
imp 2986 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 2982 3417
imp 3418 89
imp 2978 3419
imp 3420 89
= 1361 511
imp 3422 89
imp 1360 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 499 3428
imp 3429 89
imp 506 3430
imp 3431 89
imp 3432 3228
imp 3288 3433
imp 3191 3434
imp 3421 3435
imp 3264 3436
all 3437
all 3438
all 3439
all 3440
all 3441
all 3442
imp 186 3443
all 3444
imp 3445 2680
imp 2875 3446
imp 3410 3447
all 3448
all 3449
all 3450
= 169 511
imp 3452 89
all 3453
imp 3454 89
imp 3455 1741
all 3456
all 3457
* 2281 5
s 3459
= 2301 3460
imp 3461 89
all 3462
imp 3463 89
* 1 3460
+ 3465 395
= 17 3466
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
imp 3464 3471
imp 3472 89
imp 3473 89
imp 3458 3474
imp 3475 89
imp 3476 89
imp 232 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
= 3034 395
imp 3486 89
imp 1561 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 945 3492
imp 3493 89
imp 2608 3494
imp 3495 89
= 5 17
imp 1616 3497
= 1645 112
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 1644 3503
imp 3504 89
imp 1622 3505
imp 3506 89
imp 3498 3507
imp 3508 89
= 2059 1750
imp 3510 89
all 3511
imp 3512 89
+ 1755 252
= 17 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3513 3519
imp 3520 89
imp 3521 89
imp 1744 3522
imp 3523 89
imp 3524 89
imp 232 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 2113 1387
imp 3432 3534
imp 3533 3535
all 3536
all 3537
all 3538
imp 104 3539
imp 3509 3540
imp 3496 3541
imp 3485 3542
all 3543
all 3544
all 3545
all 3546
all 3547
all 3548
= 17 395
= 5 252
imp 3179 89
imp 3551 3552
imp 3553 89
imp 3554 89
imp 3550 3555
imp 3556 89
imp 191 3557
imp 1517 3558
imp 1500 3559
imp 1482 3560
imp 1462 3561
imp 1439 3562
imp 1434 3563
imp 1429 3564
all 3565
all 3566
all 3567
all 3568
all 3569
all 3570
all 3571
imp 2100 3357
imp 2088 3573
all 3574
all 3575
all 3576
imp 2391 3557
imp 2379 3578
imp 2366 3579
imp 2353 3580
imp 2335 3581
imp 2317 3582
imp 2298 3583
imp 2278 3584
imp 2263 3585
imp 2249 3586
imp 2233 3587
imp 2218 3588
imp 2202 3589
imp 2186 3590
imp 2158 3591
imp 3577 3592
imp 2050 3593
imp 2015 3594
imp 1969 3595
imp 1922 3596
all 3597
all 3598
all 3599
all 3600
all 3601
all 3602
all 3603
all 3604
all 3605
all 3606
all 3607
all 3608
all 3609
all 3610
all 3611
all 3612
all 3613
all 3614
all 3615
all 3616
all 3617
all 3618
all 3619
= 1786 2169
imp 3621 89
imp 1784 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 1780 3627
imp 3628 89
imp 1776 3629
imp 3630 89
= 1801 2164
imp 3632 89
imp 1784 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 1780 3638
imp 3639 89
imp 1799 3640
imp 3641 89
= 1816 2161
imp 3643 89
imp 1784 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 1780 3649
imp 3650 89
imp 1814 3651
imp 3652 89
imp 3653 1910
imp 3642 3654
imp 3631 3655
imp 1775 3656
all 3657
all 3658
all 3659
all 3660
all 3661
all 3662
all 3663
all 3664
= 1786 2164
imp 3666 89
imp 1784 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 1780 3672
imp 3673 89
imp 1776 3674
imp 3675 89
= 1801 2159
imp 3677 89
imp 1784 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 1780 3683
imp 3684 89
imp 1799 3685
imp 3686 89
= 1816 1721
imp 3688 89
imp 1784 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 1780 3694
imp 3695 89
imp 1814 3696
imp 3697 89
imp 3698 1910
imp 3687 3699
imp 3676 3700
imp 1775 3701
all 3702
all 3703
all 3704
all 3705
all 3706
all 3707
all 3708
all 3709
= 1786 2159
imp 3711 89
imp 1784 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 1780 3717
imp 3718 89
imp 1776 3719
imp 3720 89
= 1801 2169
imp 3722 89
imp 1784 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 1780 3728
imp 3729 89
imp 1799 3730
imp 3731 89
= 1816 2203
imp 3733 89
imp 1784 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 1780 3739
imp 3740 89
imp 1814 3741
imp 3742 89
imp 3743 1910
imp 3732 3744
imp 3721 3745
imp 1775 3746
all 3747
all 3748
all 3749
all 3750
all 3751
all 3752
all 3753
all 3754
= 1786 2161
imp 3756 89
imp 1784 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 1780 3762
imp 3763 89
imp 1776 3764
imp 3765 89
= 1816 1747
imp 3767 89
imp 1784 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 1780 3773
imp 3774 89
imp 1814 3775
imp 3776 89
imp 3777 1910
imp 3687 3778
imp 3766 3779
imp 1775 3780
all 3781
all 3782
all 3783
all 3784
all 3785
all 3786
all 3787
all 3788
= 1361 2159
imp 3790 89
imp 1360 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 499 3796
imp 3797 89
imp 506 3798
imp 3799 89
imp 3800 3228
imp 3288 3801
imp 3191 3802
imp 3421 3803
imp 3264 3804
all 3805
all 3806
all 3807
all 3808
all 3809
all 3810
imp 3362 3811
imp 3789 3812
imp 3755 3813
imp 3710 3814
imp 3665 3815
all 3816
all 3817
all 3818
all 3819
all 3820
all 3821
all 3822
all 3823
= 2059 112
imp 3825 89
all 3826
imp 3827 89
imp 3828 3358
imp 2859 3829
all 3830
all 3831
all 3832
all 3833
all 3834
= 330 5
imp 3836 89
all 3837
imp 3838 89
imp 2811 3839
all 3840
imp 3841 3362
all 3842
all 3843
= 1361 2161
imp 3845 89
imp 1360 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 499 3851
imp 3852 89
imp 506 3853
imp 3854 89
imp 3855 3228
imp 3288 3856
imp 3191 3857
imp 2999 3858
imp 3264 3859
all 3860
all 3861
all 3862
all 3863
all 3864
all 3865
imp 3362 3866
imp 3789 3867
imp 3755 3868
imp 3710 3869
imp 3665 3870
all 3871
all 3872
all 3873
all 3874
all 3875
all 3876
all 3877
all 3878
= 2988 2203
imp 3880 89
imp 2986 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 2982 3886
imp 3887 89
imp 2978 3888
imp 3889 89
imp 3288 3229
imp 3191 3891
imp 3890 3892
imp 3264 3893
all 3894
all 3895
all 3896
all 3897
all 3898
all 3899
imp 3362 3900
imp 3789 3901
imp 3755 3902
imp 3710 3903
imp 3665 3904
all 3905
all 3906
all 3907
all 3908
all 3909
all 3910
all 3911
all 3912
= 1801 2161
imp 3914 89
imp 1784 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 1780 3920
imp 3921 89
imp 1799 3922
imp 3923 89
imp 3924 3744
imp 3721 3925
imp 1775 3926
all 3927
all 3928
all 3929
all 3930
all 3931
all 3932
all 3933
all 3934
imp 3642 3778
imp 3766 3936
imp 1775 3937
all 3938
all 3939
all 3940
all 3941
all 3942
all 3943
all 3944
all 3945
= 1786 1721
imp 3947 89
imp 1784 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 1780 3953
imp 3954 89
imp 1776 3955
imp 3956 89
= 1816 511
imp 3958 89
imp 1784 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 1780 3964
imp 3965 89
imp 1814 3966
imp 3967 89
imp 3968 1910
imp 3924 3969
imp 3957 3970
imp 1775 3971
all 3972
all 3973
all 3974
all 3975
all 3976
all 3977
all 3978
all 3979
= 330 309
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 399 89
= 563 252
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
imp 3991 89
imp 3986 3992
imp 3985 3993
imp 192 3994
imp 3980 3995
imp 3946 3996
imp 3935 3997
imp 3710 3998
all 3999
all 4000
all 4001
all 4002
all 4003
all 4004
all 4005
= 400 309
* 400 17
= 5 4008
imp 1441 4009
* 309 112
= 5 4011
imp 1463 4012
= 5 511
imp 505 4014
imp 1442 4015
imp 1663 4016
imp 1877 4017
imp 1467 2367
imp 1442 4019
imp 1663 4020
imp 1877 4021
= 5 309
imp 505 4023
imp 1446 4024
imp 1663 4025
imp 1877 4026
= 5 395
imp 1467 4028
imp 1446 4029
imp 1663 4030
imp 1877 4031
imp 4032 89
imp 4027 4033
imp 4034 89
imp 4035 89
imp 4022 4036
imp 4037 89
imp 4038 89
imp 4018 4039
imp 4040 89
imp 4041 89
imp 4013 4042
imp 4043 89
imp 4044 89
imp 4010 4045
imp 4046 89
* 400 112
= 1 4048
imp 1463 4049
* 309 17
= 1 4051
imp 1441 4052
= 1 511
imp 1442 4054
imp 505 4055
imp 1877 4056
imp 1663 4057
imp 1446 1664
imp 505 4059
imp 1877 4060
imp 1663 4061
imp 1442 1669
imp 1467 4063
imp 1877 4064
imp 1663 4065
imp 1446 1674
imp 1467 4067
imp 1877 4068
imp 1663 4069
imp 4070 89
imp 4066 4071
imp 4072 89
imp 4073 89
imp 4062 4074
imp 4075 89
imp 4076 89
imp 4058 4077
imp 4078 89
imp 4079 89
imp 4053 4080
imp 4081 89
imp 4082 89
imp 4050 4083
imp 4084 89
imp 4085 104
imp 4047 4086
imp 391 4087
imp 503 4088
imp 4007 4089
all 4090
all 4091
all 4092
all 4093
all 4094
all 4095
all 4096
all 4097
all 4098
all 4099
= 395 252
= 1801 2203
imp 4102 89
imp 1784 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 1780 4108
imp 4109 89
imp 1799 4110
imp 4111 89
* 2159 5
= 1 4113
imp 1441 4114
* 2161 17
= 1 4116
imp 1463 4117
= 1 2164
imp 393 4119
imp 505 4120
imp 1663 4121
imp 1877 4122
= 1 2159
imp 1485 4124
imp 505 4125
imp 1663 4126
imp 1877 4127
= 1 2161
imp 393 4129
imp 1467 4130
imp 1663 4131
imp 1877 4132
= 1 1721
imp 1485 4134
imp 1467 4135
imp 1663 4136
imp 1877 4137
imp 4138 89
imp 4133 4139
imp 4140 89
imp 4141 89
imp 4128 4142
imp 4143 89
imp 4144 89
imp 4123 4145
imp 4146 89
imp 4147 89
imp 4118 4148
imp 4149 89
imp 4150 89
imp 4115 4151
imp 4152 89
imp 1871 4153
imp 1854 4154
imp 1841 4155
imp 3777 4156
imp 4112 4157
imp 3957 4158
imp 1775 4159
all 4160
all 4161
all 4162
all 4163
all 4164
all 4165
all 4166
all 4167
= 1786 2203
imp 4169 89
imp 1784 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 1780 4175
imp 4176 89
imp 1776 4177
imp 4178 89
= 1801 1721
imp 4180 89
imp 1784 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 1780 4186
imp 4187 89
imp 1799 4188
imp 4189 89
imp 3968 4156
imp 4190 4191
imp 4179 4192
imp 1775 4193
all 4194
all 4195
all 4196
all 4197
all 4198
all 4199
all 4200
all 4201
imp 4202 104
imp 4168 4203
imp 4101 4204
all 4205
all 4206
all 4207
all 4208
all 4209
all 4210
all 4211
all 4212
= 2059 395
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
= 563 400
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
= 1786 2127
imp 4224 89
imp 1784 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 1780 4230
imp 4231 89
imp 1776 4232
imp 4233 89
= 1816 2159
imp 4235 89
imp 1784 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 1780 4241
imp 4242 89
imp 1814 4243
imp 4244 89
imp 4245 1910
imp 3732 4246
imp 4234 4247
imp 1775 4248
all 4249
all 4250
all 4251
all 4252
all 4253
all 4254
all 4255
all 4256
= 1801 2127
imp 4258 89
imp 1784 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 1780 4264
imp 4265 89
imp 1799 4266
imp 4267 89
imp 4268 3699
imp 3676 4269
imp 1775 4270
all 4271
all 4272
all 4273
all 4274
all 4275
all 4276
all 4277
all 4278
imp 3642 3969
imp 3721 4280
imp 1775 4281
all 4282
all 4283
all 4284
all 4285
all 4286
all 4287
all 4288
all 4289
= 2059 511
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
= 2301 309
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
imp 4300 89
imp 4223 4301
imp 4295 4302
imp 192 4303
imp 4290 4304
imp 4279 4305
imp 3665 4306
imp 4257 4307
= 1786 2130
imp 4309 89
imp 1784 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 1780 4315
imp 4316 89
imp 1776 4317
imp 4318 89
= 1816 2164
imp 4320 89
imp 1784 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 1780 4326
imp 4327 89
imp 1814 4328
imp 4329 89
imp 4330 1910
imp 4268 4331
imp 4319 4332
imp 1775 4333
all 4334
all 4335
all 4336
all 4337
all 4338
all 4339
all 4340
all 4341
= 1801 2130
imp 4343 89
imp 1784 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 1780 4349
imp 4350 89
imp 1799 4351
imp 4352 89
imp 4353 3778
imp 3631 4354
imp 1775 4355
all 4356
all 4357
all 4358
all 4359
all 4360
all 4361
all 4362
all 4363
imp 3732 3969
imp 3676 4365
imp 1775 4366
all 4367
all 4368
all 4369
all 4370
all 4371
all 4372
all 4373
all 4374
= 2301 1747
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
imp 3455 89
= 2282 400
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 4386 89
imp 4381 4387
imp 4380 4388
imp 192 4389
imp 4375 4390
imp 4364 4391
imp 4257 4392
imp 4342 4393
all 4394
= 1786 2238
imp 4396 89
imp 1784 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 1780 4402
imp 4403 89
imp 1776 4404
imp 4405 89
= 1816 2169
imp 4407 89
imp 1784 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 1780 4413
imp 4414 89
imp 1814 4415
imp 4416 89
imp 4417 1910
imp 4353 4418
imp 4406 4419
imp 1775 4420
all 4421
all 4422
all 4423
all 4424
all 4425
all 4426
all 4427
all 4428
imp 4268 3744
imp 4319 4430
imp 1775 4431
all 4432
all 4433
all 4434
all 4435
all 4436
all 4437
all 4438
all 4439
= 1801 2238
imp 4441 89
imp 1784 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 1780 4447
imp 4448 89
imp 1799 4449
imp 4450 89
imp 4451 3778
imp 4234 4452
imp 1775 4453
all 4454
all 4455
all 4456
all 4457
all 4458
all 4459
all 4460
all 4461
imp 4268 3969
imp 3631 4463
imp 1775 4464
all 4465
all 4466
all 4467
all 4468
all 4469
all 4470
all 4471
all 4472
= 330 2203
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
= 169 1747
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
= 2953 511
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 4488 89
imp 4483 4489
imp 4478 4490
imp 192 4491
imp 4473 4492
imp 4462 4493
imp 4440 4494
imp 4429 4495
all 4496
all 4497
= 1786 2089
imp 4499 89
imp 1784 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 1780 4505
imp 4506 89
imp 1776 4507
imp 4508 89
imp 4451 3699
imp 4509 4510
imp 1775 4511
all 4512
all 4513
all 4514
all 4515
all 4516
all 4517
all 4518
all 4519
imp 4353 3744
imp 4406 4521
imp 1775 4522
all 4523
all 4524
all 4525
all 4526
all 4527
all 4528
all 4529
all 4530
= 1801 2089
imp 4532 89
imp 1784 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 1780 4538
imp 4539 89
imp 1799 4540
imp 4541 89
imp 4542 3778
imp 4319 4543
imp 1775 4544
all 4545
all 4546
all 4547
all 4548
all 4549
all 4550
all 4551
all 4552
imp 4353 3969
imp 3957 4554
imp 1775 4555
all 4556
all 4557
all 4558
all 4559
all 4560
all 4561
all 4562
all 4563
= 330 1721
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 3003 89
= 563 1747
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 4575 89
imp 4570 4576
imp 4569 4577
imp 192 4578
imp 4564 4579
imp 4553 4580
imp 4531 4581
imp 4520 4582
all 4583
all 4584
all 4585
= 1786 2060
imp 4587 89
imp 1784 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 1780 4593
imp 4594 89
imp 1776 4595
imp 4596 89
imp 4542 3699
imp 4597 4598
imp 1775 4599
all 4600
all 4601
all 4602
all 4603
all 4604
all 4605
all 4606
all 4607
imp 4509 3925
imp 1775 4609
all 4610
all 4611
all 4612
all 4613
all 4614
all 4615
all 4616
all 4617
= 1801 2060
imp 4619 89
imp 1784 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 1780 4625
imp 4626 89
imp 1799 4627
imp 4628 89
imp 4629 3778
imp 3766 4630
imp 1775 4631
all 4632
all 4633
all 4634
all 4635
all 4636
all 4637
all 4638
all 4639
= 330 2161
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 1725 89
imp 4646 3992
imp 4645 4647
imp 192 4648
imp 3980 4649
imp 4640 4650
imp 4618 4651
imp 4608 4652
all 4653
all 4654
all 4655
all 4656
= 1786 2191
imp 4658 89
imp 1784 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 1780 4664
imp 4665 89
imp 1776 4666
imp 4667 89
imp 4668 3700
imp 1775 4669
all 4670
all 4671
all 4672
all 4673
all 4674
all 4675
all 4676
all 4677
= 1801 2191
imp 4679 89
imp 1784 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 1780 4685
imp 4686 89
imp 1799 4687
imp 4688 89
imp 4689 3778
imp 3766 4690
imp 1775 4691
all 4692
all 4693
all 4694
all 4695
all 4696
all 4697
all 4698
all 4699
= 330 2159
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 4705 3993
imp 192 4706
imp 3980 4707
imp 4700 4708
imp 3935 4709
imp 4678 4710
all 4711
all 4712
all 4713
all 4714
all 4715
hyp
spec 4005 309 4717
spec 4716 395 4718
spec 4657 252 4719
spec 4586 127 4720
spec 4498 112 4721
spec 4395 17 4722
spec 4308 5 4723
mp 3665 4724 4717
mp 3710 4725 4717
mp 3755 4726 4717
mp 3789 4727 4717
= 2953 400
imp 4729 89
all 4730
imp 4731 89
spec 181 309 4717
= 1746 5
imp 4734 89
all 4735
imp 4736 89
= 1361 2164
imp 4738 89
imp 1360 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 499 4744
imp 4745 89
imp 506 4746
imp 4747 89
imp 4748 3228
imp 3288 4749
imp 3191 4750
imp 3890 4751
imp 3264 4752
all 4753
all 4754
all 4755
all 4756
all 4757
all 4758
all 4759
= 2988 1721
imp 4761 89
imp 2986 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 2982 4767
imp 4768 89
imp 2978 4769
imp 4770 89
imp 4771 3302
imp 3264 4772
all 4773
all 4774
all 4775
all 4776
all 4777
all 4778
all 4779
= 127 1
imp 4780 4781
spec 3404 112 4717
spec 4782 309 4783
imp 3642 3744
imp 3721 4785
imp 1775 4786
all 4787
all 4788
all 4789
all 4790
all 4791
all 4792
all 4793
all 4794
imp 4353 3654
imp 3631 4796
imp 1775 4797
all 4798
all 4799
all 4800
all 4801
all 4802
all 4803
all 4804
all 4805
imp 3732 3699
imp 3676 4807
imp 1775 4808
all 4809
all 4810
all 4811
all 4812
all 4813
all 4814
all 4815
all 4816
= 1361 309
imp 4818 89
imp 1360 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 499 4824
imp 4825 89
imp 506 4826
imp 4827 89
imp 4828 3357
imp 2859 4829
all 4830
all 4831
all 4832
= 1361 2169
imp 4834 89
imp 1360 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 499 4840
imp 4841 89
imp 506 4842
imp 4843 89
imp 4844 3228
imp 3288 4845
imp 3191 4846
imp 4771 4847
imp 3264 4848
all 4849
all 4850
all 4851
all 4852
all 4853
all 4854
imp 4833 4855
imp 4817 4856
imp 4806 4857
imp 4257 4858
imp 4342 4859
imp 4451 4246
imp 4234 4861
imp 1775 4862
all 4863
all 4864
all 4865
all 4866
all 4867
all 4868
all 4869
all 4870
imp 4268 3778
imp 3631 4872
imp 1775 4873
all 4874
all 4875
all 4876
all 4877
all 4878
all 4879
all 4880
all 4881
= 1361 2127
imp 4883 89
imp 1360 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 499 4889
imp 4890 89
imp 506 4891
imp 4892 89
imp 4893 3228
imp 3288 4894
imp 3191 4895
imp 3178 4896
imp 3264 4897
all 4898
all 4899
all 4900
all 4901
all 4902
all 4903
imp 3362 4904
imp 4882 4905
imp 4871 4906
imp 4342 4907
imp 4429 4908
all 4909
= 1816 2127
imp 4911 89
imp 1784 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 1780 4917
imp 4918 89
imp 1814 4919
imp 4920 89
imp 4921 1910
imp 4451 4922
imp 4509 4923
imp 1775 4924
all 4925
all 4926
all 4927
all 4928
all 4929
all 4930
all 4931
all 4932
imp 4542 3744
imp 4319 4934
imp 1775 4935
all 4936
all 4937
all 4938
all 4939
all 4940
all 4941
all 4942
all 4943
imp 4234 4354
imp 1775 4945
all 4946
all 4947
all 4948
all 4949
all 4950
all 4951
all 4952
all 4953
= 2988 2159
imp 4955 89
imp 2986 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 2982 4961
imp 4962 89
imp 2978 4963
imp 4964 89
= 1361 2130
imp 4966 89
imp 1360 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 499 4972
imp 4973 89
imp 506 4974
imp 4975 89
imp 4976 3228
imp 3288 4977
imp 3191 4978
imp 4965 4979
imp 3264 4980
all 4981
all 4982
all 4983
all 4984
all 4985
all 4986
imp 3362 4987
imp 4954 4988
imp 4944 4989
imp 4429 4990
imp 4933 4991
all 4992
all 4993
= 1816 2130
imp 4995 89
imp 1784 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 1780 5001
imp 5002 89
imp 1814 5003
imp 5004 89
imp 5005 1910
imp 4542 5006
imp 4597 5007
imp 1775 5008
all 5009
all 5010
all 5011
all 5012
all 5013
all 5014
all 5015
all 5016
imp 4629 3744
imp 4406 5018
imp 1775 5019
all 5020
all 5021
all 5022
all 5023
all 5024
all 5025
all 5026
all 5027
imp 4319 4452
imp 1775 5029
all 5030
all 5031
all 5032
all 5033
all 5034
all 5035
all 5036
all 5037
= 1361 2238
imp 5039 89
imp 1360 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 499 5045
imp 5046 89
imp 506 5047
imp 5048 89
imp 5049 3228
imp 3288 5050
imp 3191 5051
imp 3421 5052
imp 3264 5053
all 5054
all 5055
all 5056
all 5057
all 5058
all 5059
imp 3362 5060
imp 5038 5061
imp 5028 5062
imp 4520 5063
imp 5017 5064
all 5065
all 5066
all 5067
imp 4629 3654
imp 4668 5069
imp 1775 5070
all 5071
all 5072
all 5073
all 5074
all 5075
all 5076
all 5077
all 5078
imp 4689 3744
imp 4509 5080
imp 1775 5081
all 5082
all 5083
all 5084
all 5085
all 5086
all 5087
all 5088
all 5089
imp 3766 4543
imp 1775 5091
all 5092
all 5093
all 5094
all 5095
all 5096
all 5097
all 5098
all 5099
imp 2100 3228
imp 3288 5101
imp 3191 5102
imp 3421 5103
imp 3264 5104
all 5105
all 5106
all 5107
all 5108
all 5109
all 5110
imp 3362 5111
imp 5100 5112
imp 5090 5113
imp 4608 5114
imp 5079 5115
all 5116
all 5117
all 5118
all 5119
= 1786 2051
imp 5121 89
imp 1784 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 1780 5127
imp 5128 89
imp 1776 5129
imp 5130 89
imp 4689 3654
imp 5131 5132
imp 1775 5133
all 5134
all 5135
all 5136
all 5137
all 5138
all 5139
all 5140
all 5141
= 1801 2051
imp 5143 89
imp 1784 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 1780 5149
imp 5150 89
imp 1799 5151
imp 5152 89
imp 5153 3744
imp 3721 5154
imp 1775 5155
all 5156
all 5157
all 5158
all 5159
all 5160
all 5161
all 5162
all 5163
= 1361 2060
imp 5165 89
imp 1360 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 499 5171
imp 5172 89
imp 506 5173
imp 5174 89
imp 5175 3228
imp 3288 5176
imp 3191 5177
imp 3421 5178
imp 3264 5179
all 5180
all 5181
all 5182
all 5183
all 5184
all 5185
imp 3362 5186
imp 3789 5187
imp 5164 5188
imp 4678 5189
imp 5142 5190
all 5191
all 5192
all 5193
all 5194
all 5195
v n24
= 1786 5197
imp 5198 89
imp 1784 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 1780 5204
imp 5205 89
imp 1776 5206
imp 5207 89
imp 5208 3655
imp 1775 5209
all 5210
all 5211
all 5212
all 5213
all 5214
all 5215
all 5216
all 5217
= 1801 5197
imp 5219 89
imp 1784 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 1780 5225
imp 5226 89
imp 1799 5227
imp 5228 89
imp 5229 3744
imp 3721 5230
imp 1775 5231
all 5232
all 5233
all 5234
all 5235
all 5236
all 5237
all 5238
all 5239
= 1361 2191
imp 5241 89
imp 1360 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 499 5247
imp 5248 89
imp 506 5249
imp 5250 89
imp 5251 3228
imp 3288 5252
imp 3191 5253
imp 3421 5254
imp 3264 5255
all 5256
all 5257
all 5258
all 5259
all 5260
all 5261
imp 3362 5262
imp 3789 5263
imp 5240 5264
imp 3710 5265
imp 5218 5266
all 5267
all 5268
all 5269
all 5270
all 5271
all 5272
spec 3823 400 4717
spec 5273 309 5274
spec 5196 395 5275
spec 5120 252 5276
spec 5068 127 5277
spec 4994 112 5278
spec 4910 17 5279
spec 4860 1 5280
mp 4257 5281 4717
mp 3665 5282 4717
mp 4279 5283 4717
mp 4795 5284 4717
imp 1616 191
= 1860 0
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 1859 5291
imp 5292 89
imp 1622 5293
imp 5294 89
imp 5286 5295
imp 5296 89
imp 5297 191
spec 1613 216 4717
spec 5298 1 5299
imp 1616 104
= 1645 5
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 1644 5306
imp 5307 89
imp 1622 5308
imp 5309 89
imp 5301 5310
imp 5311 89
= 1361 0
imp 5313 89
imp 1360 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 499 5319
imp 5320 89
imp 506 5321
imp 5322 89
imp 1442 191
= 1563 0
imp 5325 89
imp 1561 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 945 5331
imp 5332 89
imp 5324 5333
imp 5334 89
imp 5335 191
spec 3378 17 4717
spec 5336 5 5337
= 3034 5
imp 5339 89
imp 1561 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 945 5345
imp 5346 89
imp 2608 5347
imp 5348 89
subst 5349 395 0 4717 4717
mp 5323 5338 5350
subst 5312 5 0 5351 4717
mp 5297 5300 5352
intro 5353
intro 5354
intro 5355
gen 5356
gen 5357
gen 5358
gen 5359
spec 4833 1 5360
mp 3410 5285 5361
gen 5362
mp 4760 4784 5363
subst 4737 112 309 5364 4717
mp 4732 4733 5365
intro 5366
mp 1522 4728 5367
= 128 400
imp 5369 89
all 5370
imp 5371 89
= 2953 127
imp 5373 89
all 5374
imp 5375 89
= 1746 252
imp 5377 89
all 5378
imp 5379 89
= 1435 5
imp 5381 89
all 5382
imp 5383 89
imp 5384 4737
imp 5380 5385
+ 1748 1
= 5387 17
imp 5388 89
all 5389
imp 5390 89
= 5387 5
imp 5392 89
all 5393
imp 5394 89
imp 108 5395
imp 5391 5396
all 5397
spec 125 2281 4717
spec 5398 112 5399
spec 5386 309 5400
mp 5376 5401 4717
= 128 420
imp 5403 89
all 5404
imp 5405 89
= 1435 531
imp 5407 89
all 5408
imp 5409 89
= 2059 5
imp 5411 89
all 5412
imp 5413 89
imp 5414 5384
imp 5410 5415
= 1430 17
imp 5417 89
all 5418
imp 5419 89
= 1430 5
imp 5421 89
all 5422
imp 5423 89
imp 108 5424
imp 5420 5425
all 5426
spec 125 112 4717
spec 5427 329 5428
spec 5416 309 5429
spec 102 112 4717
mp 5406 5430 5431
mp 4222 5432 4717
mp 5372 5402 5433
mp 4732 4733 5434
intro 5435
mp 4223 5368 5436
imp 3687 3969
imp 3631 5438
imp 1775 5439
all 5440
all 5441
all 5442
all 5443
all 5444
all 5445
all 5446
all 5447
= 51 51
imp 4234 4280
imp 1775 5450
all 5451
all 5452
all 5453
all 5454
all 5455
all 5456
all 5457
all 5458
imp 5459 3227
imp 4279 5460
imp 5449 5461
imp 4319 4365
imp 1775 5463
all 5464
all 5465
all 5466
all 5467
all 5468
all 5469
all 5470
all 5471
imp 5472 104
imp 4364 5473
imp 5449 5474
all 5475
imp 4112 3778
imp 4234 5477
imp 1775 5478
all 5479
all 5480
all 5481
all 5482
all 5483
all 5484
all 5485
all 5486
imp 4179 4463
imp 1775 5488
all 5489
all 5490
all 5491
all 5492
all 5493
all 5494
all 5495
all 5496
imp 5497 104
imp 5487 5498
imp 5449 5499
all 5500
all 5501
imp 3957 5477
imp 1775 5503
all 5504
all 5505
all 5506
all 5507
all 5508
all 5509
all 5510
all 5511
imp 4190 3969
imp 4179 5513
imp 1775 5514
all 5515
all 5516
all 5517
all 5518
all 5519
all 5520
all 5521
all 5522
imp 5523 104
imp 5512 5524
imp 5449 5525
all 5526
all 5527
all 5528
imp 1888 4139
imp 5530 89
imp 5531 89
imp 1884 5532
imp 5533 89
imp 5534 89
imp 1880 5535
imp 5536 89
imp 5537 89
imp 1876 5538
imp 5539 89
imp 5540 89
imp 1873 5541
imp 5542 89
imp 1871 5543
imp 1854 5544
imp 1841 5545
imp 3777 5546
imp 4112 5547
imp 3957 5548
imp 1775 5549
all 5550
all 5551
all 5552
all 5553
all 5554
all 5555
all 5556
all 5557
imp 3968 5546
imp 4190 5559
imp 4179 5560
imp 1775 5561
all 5562
all 5563
all 5564
all 5565
all 5566
all 5567
all 5568
all 5569
imp 5570 104
imp 5558 5571
imp 5449 5572
all 5573
all 5574
all 5575
all 5576
= 51 252
imp 1884 4142
imp 5579 89
imp 5580 89
imp 1880 5581
imp 5582 89
imp 5583 89
imp 4118 5584
imp 5585 89
imp 5586 89
imp 1873 5587
imp 5588 89
imp 1871 5589
imp 1854 5590
imp 1841 5591
imp 3777 5592
imp 4112 5593
imp 3957 5594
imp 1775 5595
all 5596
all 5597
all 5598
all 5599
all 5600
all 5601
all 5602
all 5603
imp 3968 5592
imp 4190 5605
imp 4179 5606
imp 1775 5607
all 5608
all 5609
all 5610
all 5611
all 5612
all 5613
all 5614
all 5615
imp 5616 104
imp 5604 5617
imp 5578 5618
all 5619
all 5620
all 5621
all 5622
all 5623
imp 1880 4145
imp 5625 89
imp 5626 89
imp 4118 5627
imp 5628 89
imp 5629 89
imp 4115 5630
imp 5631 89
imp 1871 5632
imp 1854 5633
imp 1841 5634
imp 3777 5635
imp 4112 5636
imp 3957 5637
imp 1775 5638
all 5639
all 5640
all 5641
all 5642
all 5643
all 5644
all 5645
all 5646
imp 3968 5635
imp 4190 5648
imp 4179 5649
imp 1775 5650
all 5651
all 5652
all 5653
all 5654
all 5655
all 5656
all 5657
all 5658
imp 5659 104
imp 5647 5660
imp 4101 5661
all 5662
all 5663
all 5664
all 5665
all 5666
all 5667
spec 4212 0 4717
spec 5668 51 5669
spec 5624 51 5670
spec 5577 0 5671
spec 5529 252 5672
spec 5502 309 5673
spec 5476 17 5674
spec 5462 1 5675
refl 51
law 5677
mp 5449 5676 5678
mp 3755 5679 4717
mp 5448 5680 4717
subst 1784 17 1 5681 4717
mp 2986 4717 5682
intro 5683
mp 3985 5437 5684
mp 4218 5685 4717
intro 5686
intro 5687
intro 5688
intro 5689
intro 5690
intro 5691
intro 5692
intro 5693
gen 5694
gen 5695
gen 5696
gen 5697
gen 5698
gen 5699
gen 5700
gen 5701
intro 5702
imp 3421 3302
imp 3264 5704
all 5705
all 5706
all 5707
all 5708
all 5709
all 5710
all 5711
imp 5712 1569
spec 3404 5 4717
spec 5713 1 5714
imp 1440 191
+ 1657 1
= 5717 1721
imp 5718 89
imp 1784 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 1780 5724
imp 5725 89
imp 5716 5726
imp 5727 89
imp 5728 89
all 5729
= 1343 2161
imp 5731 89
imp 1000 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 387 5737
imp 5738 89
imp 394 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
spec 1385 1747 4717
spec 5744 252 5745
= 127 5
imp 2264 191
= 304 400
imp 5749 89
all 5750
imp 5751 89
= 7 511
imp 5753 89
all 5754
imp 5755 89
* 400 5
+ 5757 1
= 5758 1721
imp 5759 89
imp 5756 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 5752 5765
imp 5766 89
imp 5748 5767
imp 5768 89
imp 5769 89
all 5770
spec 5744 395 5745
= 252 17
imp 1616 1406
= 1860 112
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
imp 1859 5779
imp 5780 89
imp 1622 5781
imp 5782 89
imp 5774 5783
imp 5784 89
imp 5785 89
all 5786
imp 393 1387
= 1408 127
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
imp 292 5793
imp 5794 89
imp 387 5795
imp 5796 89
imp 5788 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
spec 1423 5 4717
spec 5802 216 5803
= 395 112
= 309 127
* 2127 5
= 127 5807
imp 505 5808
* 2169 1
= 127 5810
imp 1442 5811
= 127 2130
imp 393 5813
imp 191 5814
imp 1526 5815
imp 1518 5816
= 127 2127
imp 1485 5818
imp 191 5819
imp 1526 5820
imp 1518 5821
= 127 2169
imp 393 5823
imp 721 5824
imp 1526 5825
imp 1518 5826
= 127 2164
imp 1485 5828
imp 721 5829
imp 1526 5830
imp 1518 5831
imp 5832 89
imp 5827 5833
imp 5834 89
imp 5835 89
imp 5822 5836
imp 5837 89
imp 5838 89
imp 5817 5839
imp 5840 89
imp 5841 89
imp 5812 5842
imp 5843 89
imp 5844 89
imp 5809 5845
imp 5846 89
* 2127 1
= 309 5848
imp 1442 5849
* 2169 5
= 309 5851
imp 505 5852
= 309 2130
imp 191 5854
imp 393 5855
imp 1518 5856
imp 1526 5857
= 309 2127
imp 721 5859
imp 393 5860
imp 1518 5861
imp 1526 5862
= 309 2169
imp 191 5864
imp 1485 5865
imp 1518 5866
imp 1526 5867
= 309 2164
imp 721 5869
imp 1485 5870
imp 1518 5871
imp 1526 5872
imp 5873 89
imp 5868 5874
imp 5875 89
imp 5876 89
imp 5863 5877
imp 5878 89
imp 5879 89
imp 5858 5880
imp 5881 89
imp 5882 89
imp 5853 5883
imp 5884 89
imp 5885 89
imp 5850 5886
imp 5887 89
= 2127 2169
= 2130 2127
* 2130 5
= 400 5891
imp 1463 5892
* 2127 17
= 400 5894
imp 1442 5895
= 400 2238
imp 393 5897
imp 505 5898
imp 1526 5899
imp 1663 5900
= 400 2130
imp 1485 5902
imp 505 5903
imp 1526 5904
imp 1663 5905
= 400 2127
imp 393 5907
imp 1467 5908
imp 1526 5909
imp 1663 5910
= 400 2169
imp 1485 5912
imp 1467 5913
imp 1526 5914
imp 1663 5915
imp 5916 89
imp 5911 5917
imp 5918 89
imp 5919 89
imp 5906 5920
imp 5921 89
imp 5922 89
imp 5901 5923
imp 5924 89
imp 5925 89
imp 5896 5926
imp 5927 89
imp 5928 89
imp 5893 5929
imp 5930 89
* 2130 17
= 1 5932
imp 1442 5933
= 1 5807
imp 1463 5935
= 1 2238
imp 505 5937
imp 393 5938
imp 1663 5939
imp 1526 5940
= 1 2130
imp 1467 5942
imp 393 5943
imp 1663 5944
imp 1526 5945
= 1 2127
imp 505 5947
imp 1485 5948
imp 1663 5949
imp 1526 5950
= 1 2169
imp 1467 5952
imp 1485 5953
imp 1663 5954
imp 1526 5955
imp 5956 89
imp 5951 5957
imp 5958 89
imp 5959 89
imp 5946 5960
imp 5961 89
imp 5962 89
imp 5941 5963
imp 5964 89
imp 5965 89
imp 5936 5966
imp 5967 89
imp 5968 89
imp 5934 5969
imp 5970 89
= 400 1
imp 5971 5972
imp 5931 5973
imp 296 5974
imp 391 5975
imp 5890 5976
= 2238 2130
* 2238 17
= 5 5979
imp 1441 5980
* 2130 112
= 5 5982
imp 1463 5983
= 5 2089
imp 505 5985
imp 1442 5986
imp 1663 5987
imp 1877 5988
= 5 2238
imp 1467 5990
imp 1442 5991
imp 1663 5992
imp 1877 5993
= 5 2130
imp 505 5995
imp 1446 5996
imp 1663 5997
imp 1877 5998
= 5 2127
imp 1467 6000
imp 1446 6001
imp 1663 6002
imp 1877 6003
imp 6004 89
imp 5999 6005
imp 6006 89
imp 6007 89
imp 5994 6008
imp 6009 89
imp 6010 89
imp 5989 6011
imp 6012 89
imp 6013 89
imp 5984 6014
imp 6015 89
imp 6016 89
imp 5981 6017
imp 6018 89
* 2238 112
= 1 6020
imp 1463 6021
imp 1441 5933
= 1 2089
imp 1442 6024
imp 505 6025
imp 1877 6026
imp 1663 6027
imp 1446 5937
imp 505 6029
imp 1877 6030
imp 1663 6031
imp 1442 5942
imp 1467 6033
imp 1877 6034
imp 1663 6035
imp 1446 5947
imp 1467 6037
imp 1877 6038
imp 1663 6039
imp 6040 89
imp 6036 6041
imp 6042 89
imp 6043 89
imp 6032 6044
imp 6045 89
imp 6046 89
imp 6028 6047
imp 6048 89
imp 6049 89
imp 6023 6050
imp 6051 89
imp 6052 89
imp 6022 6053
imp 6054 89
imp 6055 104
imp 6019 6056
imp 391 6057
imp 503 6058
imp 5978 6059
all 6060
= 2089 2238
* 2089 17
= 5 6063
imp 1440 6064
* 2238 127
= 5 6066
imp 1441 6067
imp 1440 89
= 5 2060
imp 505 6070
imp 1463 6071
imp 1877 6072
imp 6069 6073
imp 1467 5985
imp 1463 6075
imp 1877 6076
imp 6069 6077
imp 505 5990
imp 1466 6079
imp 1877 6080
imp 6069 6081
imp 1467 5995
imp 1466 6083
imp 1877 6084
imp 6069 6085
imp 6086 89
imp 6082 6087
imp 6088 89
imp 6089 89
imp 6078 6090
imp 6091 89
imp 6092 89
imp 6074 6093
imp 6094 89
imp 6095 89
imp 6068 6096
imp 6097 89
imp 6098 89
imp 6065 6099
imp 6100 89
* 2089 127
= 1 6102
imp 1441 6103
= 1 5979
imp 1440 6105
= 1 2060
imp 1463 6107
imp 505 6108
imp 6069 6109
imp 1877 6110
imp 1466 6024
imp 505 6112
imp 6069 6113
imp 1877 6114
imp 1463 5937
imp 1467 6116
imp 6069 6117
imp 1877 6118
imp 1466 5942
imp 1467 6120
imp 6069 6121
imp 1877 6122
imp 6123 89
imp 6119 6124
imp 6125 89
imp 6126 89
imp 6115 6127
imp 6128 89
imp 6129 89
imp 6111 6130
imp 6131 89
imp 6132 89
imp 6106 6133
imp 6134 89
imp 6135 89
imp 6104 6136
imp 6137 89
imp 6138 104
imp 6101 6139
imp 391 6140
imp 1439 6141
imp 6062 6142
all 6143
all 6144
= 2060 2089
* 2060 17
= 5 6147
imp 2264 6148
* 2089 112
= 5 6150
imp 1440 6151
imp 2264 89
= 5 2191
imp 505 6154
imp 1442 6155
imp 6069 6156
imp 6153 6157
imp 1467 6070
imp 1442 6159
imp 6069 6160
imp 6153 6161
imp 1446 5986
imp 6069 6163
imp 6153 6164
imp 1446 5991
imp 6069 6166
imp 6153 6167
imp 6168 89
imp 6165 6169
imp 6170 89
imp 6171 89
imp 6162 6172
imp 6173 89
imp 6174 89
imp 6158 6175
imp 6176 89
imp 6177 89
imp 6152 6178
imp 6179 89
imp 6180 89
imp 6149 6181
imp 6182 89
* 2060 112
= 1 6184
imp 1440 6185
= 1 6063
imp 2264 6187
= 1 2191
imp 1442 6189
imp 505 6190
imp 6153 6191
imp 6069 6192
imp 1446 6107
imp 505 6194
imp 6153 6195
imp 6069 6196
imp 1467 6025
imp 6153 6198
imp 6069 6199
imp 1467 6029
imp 6153 6201
imp 6069 6202
imp 6203 89
imp 6200 6204
imp 6205 89
imp 6206 89
imp 6197 6207
imp 6208 89
imp 6209 89
imp 6193 6210
imp 6211 89
imp 6212 89
imp 6188 6213
imp 6214 89
imp 6215 89
imp 6186 6216
imp 6217 89
imp 6218 104
imp 6183 6219
imp 391 6220
imp 503 6221
imp 6146 6222
all 6223
all 6224
all 6225
= 2191 2060
* 2191 17
= 5 6228
imp 1615 6229
= 5 6184
imp 1463 6231
imp 1615 89
= 5 2051
imp 505 6234
imp 1442 6235
imp 1663 6236
imp 6233 6237
imp 1467 6154
imp 1442 6239
imp 1663 6240
imp 6233 6241
imp 1446 6071
imp 1663 6243
imp 6233 6244
imp 1446 6075
imp 1663 6246
imp 6233 6247
imp 6248 89
imp 6245 6249
imp 6250 89
imp 6251 89
imp 6242 6252
imp 6253 89
imp 6254 89
imp 6238 6255
imp 6256 89
imp 6257 89
imp 6232 6258
imp 6259 89
imp 6260 89
imp 6230 6261
imp 6262 89
* 2191 112
= 1 6264
imp 1463 6265
= 1 6147
imp 1615 6267
= 1 2051
imp 1442 6269
imp 505 6270
imp 6233 6271
imp 1663 6272
imp 1446 6189
imp 505 6274
imp 6233 6275
imp 1663 6276
imp 1442 6107
imp 1467 6278
imp 6233 6279
imp 1663 6280
imp 1446 6024
imp 1467 6282
imp 6233 6283
imp 1663 6284
imp 6285 89
imp 6281 6286
imp 6287 89
imp 6288 89
imp 6277 6289
imp 6290 89
imp 6291 89
imp 6273 6292
imp 6293 89
imp 6294 89
imp 6268 6295
imp 6296 89
imp 6297 89
imp 6266 6298
imp 6299 89
imp 6300 104
imp 6263 6301
imp 391 6302
imp 503 6303
imp 6227 6304
all 6305
all 6306
all 6307
all 6308
= 2051 2191
* 2051 17
= 5 6311
imp 1441 6312
= 5 6264
imp 1463 6314
= 5 5197
imp 505 6316
imp 1442 6317
imp 1663 6318
imp 1877 6319
imp 1467 6234
imp 1442 6321
imp 1663 6322
imp 1877 6323
imp 1446 6155
imp 1663 6325
imp 1877 6326
imp 1446 6159
imp 1663 6328
imp 1877 6329
imp 6330 89
imp 6327 6331
imp 6332 89
imp 6333 89
imp 6324 6334
imp 6335 89
imp 6336 89
imp 6320 6337
imp 6338 89
imp 6339 89
imp 6315 6340
imp 6341 89
imp 6342 89
imp 6313 6343
imp 6344 89
* 2051 112
= 1 6346
imp 1463 6347
= 1 6228
imp 1441 6349
= 1 5197
imp 1442 6351
imp 505 6352
imp 1877 6353
imp 1663 6354
imp 1446 6269
imp 505 6356
imp 1877 6357
imp 1663 6358
imp 1467 6190
imp 1877 6360
imp 1663 6361
imp 1467 6194
imp 1877 6363
imp 1663 6364
imp 6365 89
imp 6362 6366
imp 6367 89
imp 6368 89
imp 6359 6369
imp 6370 89
imp 6371 89
imp 6355 6372
imp 6373 89
imp 6374 89
imp 6350 6375
imp 6376 89
imp 6377 89
imp 6348 6378
imp 6379 89
imp 6380 104
imp 6345 6381
imp 391 6382
imp 503 6383
imp 6310 6384
all 6385
all 6386
all 6387
all 6388
all 6389
= 5197 2051
* 5197 17
= 5 6392
imp 1441 6393
= 5 6346
imp 1463 6395
= 5 2027
imp 505 6397
imp 1442 6398
imp 1663 6399
imp 1877 6400
imp 1467 6316
imp 1442 6402
imp 1663 6403
imp 1877 6404
imp 1446 6235
imp 1663 6406
imp 1877 6407
imp 6408 4033
imp 6409 89
imp 6410 89
imp 6405 6411
imp 6412 89
imp 6413 89
imp 6401 6414
imp 6415 89
imp 6416 89
imp 6396 6417
imp 6418 89
imp 6419 89
imp 6394 6420
imp 6421 89
* 5197 112
= 1 6423
imp 1463 6424
= 1 6311
imp 1441 6426
= 1 2027
imp 1442 6428
imp 505 6429
imp 1877 6430
imp 1663 6431
imp 1446 6351
imp 505 6433
imp 1877 6434
imp 1663 6435
imp 1467 6270
imp 1877 6437
imp 1663 6438
imp 6439 4071
imp 6440 89
imp 6441 89
imp 6436 6442
imp 6443 89
imp 6444 89
imp 6432 6445
imp 6446 89
imp 6447 89
imp 6427 6448
imp 6449 89
imp 6450 89
imp 6425 6451
imp 6452 89
imp 6453 104
imp 6422 6454
imp 391 6455
imp 503 6456
imp 6391 6457
all 6458
all 6459
all 6460
all 6461
all 6462
all 6463
= 2027 309
* 2027 17
= 5 6466
imp 1441 6467
= 5 1992
imp 505 6469
imp 1442 6470
imp 1663 6471
imp 1877 6472
imp 1467 6397
imp 1442 6474
imp 1663 6475
imp 1877 6476
imp 6477 4036
imp 6478 89
imp 6479 89
imp 6473 6480
imp 6481 89
imp 6482 89
imp 4013 6483
imp 6484 89
imp 6485 89
imp 6468 6486
imp 6487 89
* 2027 112
= 1 6489
imp 1463 6490
= 1 1992
imp 1442 6492
imp 505 6493
imp 1877 6494
imp 1663 6495
imp 1446 6428
imp 505 6497
imp 1877 6498
imp 1663 6499
imp 6500 4074
imp 6501 89
imp 6502 89
imp 6496 6503
imp 6504 89
imp 6505 89
imp 4053 6506
imp 6507 89
imp 6508 89
imp 6491 6509
imp 6510 89
imp 6511 104
imp 6488 6512
imp 391 6513
imp 503 6514
imp 6465 6515
all 6516
all 6517
all 6518
all 6519
all 6520
all 6521
all 6522
= 5 1946
imp 505 6524
imp 1442 6525
imp 1663 6526
imp 1877 6527
imp 6528 4039
imp 6529 89
imp 6530 89
imp 4013 6531
imp 6532 89
imp 6533 89
imp 4010 6534
imp 6535 89
= 1 1946
imp 1442 6537
imp 505 6538
imp 1877 6539
imp 1663 6540
imp 6541 4077
imp 6542 89
imp 6543 89
imp 4053 6544
imp 6545 89
imp 6546 89
imp 4050 6547
imp 6548 89
imp 6549 104
imp 6536 6550
imp 391 6551
imp 503 6552
imp 4007 6553
all 6554
all 6555
all 6556
all 6557
all 6558
all 6559
all 6560
all 6561
spec 4099 2130 4717
spec 6562 2127 6563
spec 6523 2169 6564
spec 6464 2164 6565
spec 6390 112 6566
spec 6309 17 6567
spec 6226 5 6568
spec 6145 1 6569
spec 6061 309 6570
spec 5977 127 6571
mp 5889 6572 4717
= 330 6
imp 6574 89
all 6575
imp 6576 89
imp 6577 121
spec 896 5 4717
spec 6578 51 6579
mp 1653 4717 4717
intro 6581
intro 6582
mp 1655 4717 6583
intro 6584
dne 6585
spec 483 51 4717
mp 1622 6586 6587
mp 1644 4717 4717
intro 6589
intro 6590
mp 1651 6588 6591
intro 6592
dne 6593
mp 1644 6580 6594
mp 296 6573 6595
spec 896 1 4717
spec 895 51 6597
mp 5782 4717 4717
intro 6599
intro 6600
mp 5784 4717 6601
intro 6602
dne 6603
mp 1622 6604 6587
mp 1859 4717 4717
intro 6606
intro 6607
mp 5780 6605 6608
intro 6609
dne 6610
mp 1859 6598 6611
mp 1296 6596 6612
= 309 400
imp 1616 6614
= 2953 216
imp 6616 89
all 6617
imp 6618 89
+ 1627 400
= 6620 511
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
imp 6619 6625
imp 6626 89
imp 1622 6627
imp 6628 89
imp 6615 6629
imp 6630 89
imp 2234 1615
= 304 1747
imp 6633 89
all 6634
imp 6635 89
= 7 2203
imp 6637 89
all 6638
imp 6639 89
* 1747 511
+ 6641 1
= 6642 2161
imp 6643 89
imp 6640 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6636 6649
imp 6650 89
imp 6632 6651
imp 6652 89
imp 2234 505
* 1747 112
+ 6655 1
= 6656 2159
imp 6657 89
imp 6640 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6636 6663
imp 6664 89
imp 6654 6665
imp 6666 89
imp 2234 1442
* 1747 127
+ 6669 1
= 6670 2164
imp 6671 89
imp 6640 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6636 6677
imp 6678 89
imp 6668 6679
imp 6680 89
= 169 2164
imp 6682 89
all 6683
imp 6684 89
imp 6685 1741
all 6686
all 6687
s 1721
+ 6689 1
s 2161
* 6691 5
s 6692
= 6690 6693
imp 6694 89
all 6695
imp 6696 89
* 1 6693
+ 6698 1721
= 17 6699
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
imp 6697 6704
imp 6705 89
imp 6706 89
imp 6688 6707
imp 6708 89
imp 6709 89
imp 232 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
= 169 2169
imp 6719 89
all 6720
imp 6721 89
imp 6722 1741
all 6723
all 6724
+ 6691 1
s 2159
* 6727 5
s 6728
= 6726 6729
imp 6730 89
all 6731
imp 6732 89
* 1 6729
+ 6734 2161
= 17 6735
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
imp 6733 6740
imp 6741 89
imp 6742 89
imp 6725 6743
imp 6744 89
imp 6745 89
imp 232 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 2219 1463
= 304 2203
imp 6756 89
all 6757
imp 6758 89
= 7 1721
imp 6760 89
all 6761
imp 6762 89
* 2203 252
+ 6764 1
= 6765 2169
imp 6766 89
imp 6763 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6759 6772
imp 6773 89
imp 6755 6774
imp 6775 89
imp 2219 1442
* 2203 127
+ 6778 1
= 6779 2164
imp 6780 89
imp 6763 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 6759 6786
imp 6787 89
imp 6777 6788
imp 6789 89
imp 2219 2234
* 2203 1747
+ 6792 1
= 6793 2159
imp 6794 89
imp 6763 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6759 6800
imp 6801 89
imp 6791 6802
imp 6803 89
imp 1616 4054
= 1860 1747
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
imp 1859 6810
imp 6811 89
imp 1622 6812
imp 6813 89
imp 6805 6814
imp 6815 89
= 1 5891
imp 1463 6817
= 1 5894
imp 1442 6819
imp 393 5937
imp 505 6821
imp 1526 6822
imp 1663 6823
imp 1485 5942
imp 505 6825
imp 1526 6826
imp 1663 6827
imp 393 5947
imp 1467 6829
imp 1526 6830
imp 1663 6831
imp 1485 5952
imp 1467 6833
imp 1526 6834
imp 1663 6835
imp 6836 89
imp 6832 6837
imp 6838 89
imp 6839 89
imp 6828 6840
imp 6841 89
imp 6842 89
imp 6824 6843
imp 6844 89
imp 6845 89
imp 6820 6846
imp 6847 89
imp 6848 89
imp 6818 6849
imp 6850 89
imp 6816 6851
imp 1656 6852
imp 1639 6853
imp 6804 6854
imp 6790 6855
imp 6776 6856
imp 6754 6857
= 169 2127
imp 6859 89
all 6860
imp 6861 89
imp 6862 1741
all 6863
all 6864
+ 6727 1
s 2164
* 6867 5
s 6868
= 6866 6869
imp 6870 89
all 6871
imp 6872 89
* 1 6869
+ 6874 2159
= 17 6875
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
imp 6873 6880
imp 6881 89
imp 6882 89
imp 6865 6883
imp 6884 89
imp 6885 89
imp 232 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
imp 2204 1441
= 304 1721
imp 6896 89
all 6897
imp 6898 89
= 7 2161
imp 6900 89
all 6901
imp 6902 89
* 1721 395
+ 6904 1
= 6905 2127
imp 6906 89
imp 6903 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6899 6912
imp 6913 89
imp 6895 6914
imp 6915 89
imp 2204 1463
* 1721 252
+ 6918 1
= 6919 2169
imp 6920 89
imp 6903 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 6899 6926
imp 6927 89
imp 6917 6928
imp 6929 89
imp 2204 2219
* 1721 2203
+ 6932 1
= 6933 2164
imp 6934 89
imp 6903 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6899 6940
imp 6941 89
imp 6931 6942
imp 6943 89
= 112 252
imp 1616 6945
= 2342 395
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
imp 2341 6951
imp 6952 89
imp 1622 6953
imp 6954 89
imp 6946 6955
imp 6956 89
= 1 1747
imp 1616 6958
= 1860 2203
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
imp 1859 6964
imp 6965 89
imp 1622 6966
imp 6967 89
imp 6959 6968
imp 6969 89
* 2238 5
= 1 6971
imp 1441 6972
= 1 5982
imp 1463 6974
imp 393 6024
imp 1442 6976
imp 1663 6977
imp 1877 6978
imp 1485 5937
imp 1442 6980
imp 1663 6981
imp 1877 6982
imp 393 5942
imp 1446 6984
imp 1663 6985
imp 1877 6986
imp 1485 5947
imp 1446 6988
imp 1663 6989
imp 1877 6990
imp 6991 89
imp 6987 6992
imp 6993 89
imp 6994 89
imp 6983 6995
imp 6996 89
imp 6997 89
imp 6979 6998
imp 6999 89
imp 7000 89
imp 6975 7001
imp 7002 89
imp 7003 89
imp 6973 7004
imp 7005 89
imp 6970 7006
imp 1854 7007
imp 6957 7008
imp 6944 7009
imp 6930 7010
imp 6916 7011
imp 6894 7012
all 7013
= 169 2130
imp 7015 89
all 7016
imp 7017 89
imp 7018 1741
all 7019
all 7020
+ 6867 1
s 2169
* 7023 5
s 7024
= 7022 7025
imp 7026 89
all 7027
imp 7028 89
* 1 7025
+ 7030 2164
= 17 7031
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
imp 7029 7036
imp 7037 89
imp 7038 89
imp 7021 7039
imp 7040 89
imp 7041 89
imp 232 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 2187 1440
= 304 2161
imp 7052 89
all 7053
imp 7054 89
= 7 2159
imp 7056 89
all 7057
imp 7058 89
* 2161 309
+ 7060 1
= 7061 2130
imp 7062 89
imp 7059 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 7055 7068
imp 7069 89
imp 7051 7070
imp 7071 89
imp 2187 1441
* 2161 395
+ 7074 1
= 7075 2127
imp 7076 89
imp 7059 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
imp 7055 7082
imp 7083 89
imp 7073 7084
imp 7085 89
imp 2187 2204
* 2161 1721
+ 7088 1
= 7089 2169
imp 7090 89
imp 7059 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 7055 7096
imp 7097 89
imp 7087 7098
imp 7099 89
imp 1616 3550
= 1628 309
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
imp 1626 7106
imp 7107 89
imp 1622 7108
imp 7109 89
imp 7101 7110
imp 7111 89
imp 1616 3551
= 1645 395
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
imp 1644 7118
imp 7119 89
imp 1622 7120
imp 7121 89
imp 7113 7122
imp 7123 89
= 1 2203
imp 1616 7125
= 1860 1721
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 1859 7131
imp 7132 89
imp 1622 7133
imp 7134 89
imp 7126 7135
imp 7136 89
* 2089 5
= 1 7138
imp 1440 7139
imp 1441 6105
imp 393 6107
imp 505 7142
imp 1877 7143
imp 6069 7144
imp 1485 6024
imp 505 7146
imp 1877 7147
imp 6069 7148
imp 1467 6821
imp 1877 7150
imp 6069 7151
imp 1467 6825
imp 1877 7153
imp 6069 7154
imp 7155 89
imp 7152 7156
imp 7157 89
imp 7158 89
imp 7149 7159
imp 7160 89
imp 7161 89
imp 7145 7162
imp 7163 89
imp 7164 89
imp 7141 7165
imp 7166 89
imp 7167 89
imp 7140 7168
imp 7169 89
imp 7137 7170
imp 7124 7171
imp 7112 7172
imp 7100 7173
imp 7086 7174
imp 7072 7175
imp 7050 7176
all 7177
all 7178
= 169 2238
imp 7180 89
all 7181
imp 7182 89
imp 7183 1741
all 7184
all 7185
+ 7023 1
* 2128 5
s 7188
= 7187 7189
imp 7190 89
all 7191
imp 7192 89
* 1 7189
+ 7194 2169
= 17 7195
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
imp 7193 7200
imp 7201 89
imp 7202 89
imp 7186 7203
imp 7204 89
imp 7205 89
imp 232 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
imp 2162 2264
= 304 2159
imp 7216 89
all 7217
imp 7218 89
= 7 2164
imp 7220 89
all 7221
imp 7222 89
* 2159 400
+ 7224 1
= 7225 2238
imp 7226 89
imp 7223 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 7219 7232
imp 7233 89
imp 7215 7234
imp 7235 89
imp 2162 1440
* 2159 309
+ 7238 1
= 7239 2130
imp 7240 89
imp 7223 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 7219 7246
imp 7247 89
imp 7237 7248
imp 7249 89
imp 2162 1442
* 2159 127
+ 7252 1
= 7253 2127
imp 7254 89
imp 7223 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 7219 7260
imp 7261 89
imp 7251 7262
imp 7263 89
= 17 309
imp 1616 7265
= 1628 400
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 1626 7271
imp 7272 89
imp 1622 7273
imp 7274 89
imp 7266 7275
imp 7276 89
imp 1616 4028
= 1645 309
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 1644 7283
imp 7284 89
imp 1622 7285
imp 7286 89
imp 7278 7287
imp 7288 89
* 2060 5
= 1 7290
imp 2264 7291
imp 1440 6187
imp 393 6189
imp 505 7294
imp 6069 7295
imp 6153 7296
imp 1485 6107
imp 505 7298
imp 6069 7299
imp 6153 7300
imp 1467 6976
imp 6069 7302
imp 6153 7303
imp 1467 6980
imp 6069 7305
imp 6153 7306
imp 7307 89
imp 7304 7308
imp 7309 89
imp 7310 89
imp 7301 7311
imp 7312 89
imp 7313 89
imp 7297 7314
imp 7315 89
imp 7316 89
imp 7293 7317
imp 7318 89
imp 7319 89
imp 7292 7320
imp 7321 89
imp 1871 7322
imp 7289 7323
imp 7277 7324
imp 7264 7325
imp 7250 7326
imp 7236 7327
imp 7214 7328
all 7329
all 7330
all 7331
= 2252 2089
imp 7333 89
imp 2173 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 2168 7339
imp 7340 89
imp 2250 7341
imp 7342 89
imp 2160 1463
* 2164 252
+ 7345 1
= 7346 2238
imp 7347 89
imp 2173 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 2168 7353
imp 7354 89
imp 7344 7355
imp 7356 89
imp 2160 1442
* 2164 127
+ 7359 1
= 7360 2130
imp 7361 89
imp 2173 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 2168 7367
imp 7368 89
imp 7358 7369
imp 7370 89
= 17 400
imp 1616 7372
= 1628 511
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
imp 1626 7378
imp 7379 89
imp 1622 7380
imp 7381 89
imp 7373 7382
imp 7383 89
* 2191 5
= 1 7385
imp 1615 7386
imp 1463 6267
imp 393 6269
imp 505 7389
imp 1663 7390
imp 6233 7391
imp 1485 6189
imp 505 7393
imp 1663 7394
imp 6233 7395
imp 1467 7142
imp 1663 7397
imp 6233 7398
imp 1467 7146
imp 1663 7400
imp 6233 7401
imp 7402 89
imp 7399 7403
imp 7404 89
imp 7405 89
imp 7396 7406
imp 7407 89
imp 7408 89
imp 7392 7409
imp 7410 89
imp 7411 89
imp 7388 7412
imp 7413 89
imp 7414 89
imp 7387 7415
imp 7416 89
imp 1871 7417
imp 1854 7418
imp 7384 7419
imp 7371 7420
imp 7357 7421
imp 7343 7422
imp 2158 7423
all 7424
all 7425
all 7426
all 7427
= 169 2060
imp 7429 89
all 7430
imp 7431 89
imp 7432 1741
all 7433
all 7434
+ 2131 1
s 2238
* 7437 5
s 7438
= 7436 7439
imp 7440 89
all 7441
imp 7442 89
* 1 7439
+ 7444 2130
= 17 7445
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 7443 7450
imp 7451 89
imp 7452 89
imp 7435 7453
imp 7454 89
imp 7455 89
imp 232 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
= 2164 0
imp 7465 1441
= 304 2169
imp 7467 89
all 7468
imp 7469 89
= 7 2127
imp 7471 89
all 7472
imp 7473 89
* 2169 395
+ 7475 1
= 7476 2060
imp 7477 89
imp 7474 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7470 7483
imp 7484 89
imp 7466 7485
imp 7486 89
imp 7465 1463
* 2169 252
+ 7489 1
= 7490 2089
imp 7491 89
imp 7474 7492
imp 7493 89
imp 7494 89
all 7495
imp 7496 89
imp 7470 7497
imp 7498 89
imp 7488 7499
imp 7500 89
imp 7465 1442
* 2169 127
+ 7503 1
= 7504 2238
imp 7505 89
imp 7474 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7470 7511
imp 7512 89
imp 7502 7513
imp 7514 89
* 2051 5
= 1 7516
imp 1441 7517
imp 1463 6349
imp 393 6351
imp 505 7520
imp 1663 7521
imp 1877 7522
imp 1485 6269
imp 505 7524
imp 1663 7525
imp 1877 7526
imp 1467 7294
imp 1663 7528
imp 1877 7529
imp 1467 7298
imp 1663 7531
imp 1877 7532
imp 7533 89
imp 7530 7534
imp 7535 89
imp 7536 89
imp 7527 7537
imp 7538 89
imp 7539 89
imp 7523 7540
imp 7541 89
imp 7542 89
imp 7519 7543
imp 7544 89
imp 7545 89
imp 7518 7546
imp 7547 89
imp 1871 7548
imp 1854 7549
imp 1841 7550
imp 7515 7551
imp 7501 7552
imp 7487 7553
imp 7464 7554
all 7555
all 7556
all 7557
all 7558
all 7559
= 169 2191
imp 7561 89
all 7562
imp 7563 89
imp 7564 1741
all 7565
all 7566
s 2089
* 7568 5
s 7569
= 1746 7570
imp 7571 89
all 7572
imp 7573 89
* 1 7570
+ 7575 511
= 17 7576
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
imp 7574 7581
imp 7582 89
imp 7583 89
imp 7567 7584
imp 7585 89
imp 7586 89
imp 232 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
= 1816 2089
imp 7596 89
imp 1784 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 1780 7602
imp 7603 89
imp 1814 7604
imp 7605 89
* 5197 5
= 1 7607
imp 1441 7608
imp 1463 6426
imp 393 6428
imp 505 7611
imp 1663 7612
imp 1877 7613
imp 1485 6351
imp 505 7615
imp 1663 7616
imp 1877 7617
imp 1467 7389
imp 1663 7619
imp 1877 7620
imp 1467 7393
imp 1663 7622
imp 1877 7623
imp 7624 89
imp 7621 7625
imp 7626 89
imp 7627 89
imp 7618 7628
imp 7629 89
imp 7630 89
imp 7614 7631
imp 7632 89
imp 7633 89
imp 7610 7634
imp 7635 89
imp 7636 89
imp 7609 7637
imp 7638 89
imp 1871 7639
imp 1854 7640
imp 1841 7641
imp 7606 7642
imp 4629 7643
imp 4668 7644
imp 7595 7645
all 7646
all 7647
all 7648
all 7649
all 7650
all 7651
= 1816 2060
imp 7653 89
imp 1784 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 1780 7659
imp 7660 89
imp 1814 7661
imp 7662 89
* 2027 5
= 1 7664
imp 1441 7665
= 1 6392
imp 1463 7667
imp 393 6492
imp 505 7669
imp 1663 7670
imp 1877 7671
imp 1485 6428
imp 505 7673
imp 1663 7674
imp 1877 7675
imp 1467 7520
imp 1663 7677
imp 1877 7678
imp 1467 7524
imp 1663 7680
imp 1877 7681
imp 7682 89
imp 7679 7683
imp 7684 89
imp 7685 89
imp 7676 7686
imp 7687 89
imp 7688 89
imp 7672 7689
imp 7690 89
imp 7691 89
imp 7668 7692
imp 7693 89
imp 7694 89
imp 7666 7695
imp 7696 89
imp 1871 7697
imp 1854 7698
imp 1841 7699
imp 7663 7700
imp 4689 7701
imp 5131 7702
imp 1775 7703
all 7704
all 7705
all 7706
all 7707
all 7708
all 7709
all 7710
spec 7711 1747 4717
spec 7652 511 7712
spec 7560 112 7713
spec 7428 17 7714
spec 7332 400 7715
spec 7179 5 7716
spec 7014 1 7717
spec 6858 309 7718
mp 6718 7719 4717
mp 6681 7720 4717
mp 6667 7721 4717
mp 6653 7722 4717
mp 1656 7723 4717
mp 5785 7724 4717
mp 6631 7725 4717
mp 5888 6613 7726
= 127 252
imp 1616 7728
= 2324 395
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
imp 2323 7734
imp 7735 89
imp 1622 7736
imp 7737 89
imp 7729 7738
imp 7739 89
imp 2234 1441
* 1747 395
+ 7742 1
= 7743 1721
imp 7744 89
imp 6640 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 6636 7750
imp 7751 89
imp 7741 7752
imp 7753 89
imp 2219 1440
* 2203 309
+ 7756 1
= 7757 2161
imp 7758 89
imp 6763 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 6759 7764
imp 7765 89
imp 7755 7766
imp 7767 89
imp 1616 1674
= 1860 309
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
imp 1859 7774
imp 7775 89
imp 1622 7776
imp 7777 89
imp 7769 7778
imp 7779 89
imp 7780 5971
imp 1639 7781
imp 1656 7782
imp 7768 7783
imp 6776 7784
imp 6790 7785
imp 6754 7786
imp 2204 2264
* 1721 400
+ 7789 1
= 7790 2159
imp 7791 89
imp 6903 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 6899 7797
imp 7798 89
imp 7788 7799
imp 7800 89
imp 1463 6972
imp 505 6976
imp 1877 7803
imp 1663 7804
imp 505 6980
imp 1877 7806
imp 1663 7807
imp 1467 6984
imp 1877 7809
imp 1663 7810
imp 1467 6988
imp 1877 7812
imp 1663 7813
imp 7814 89
imp 7811 7815
imp 7816 89
imp 7817 89
imp 7808 7818
imp 7819 89
imp 7820 89
imp 7805 7821
imp 7822 89
imp 7823 89
imp 6023 7824
imp 7825 89
imp 7826 89
imp 7802 7827
imp 7828 89
imp 2391 7829
imp 7124 7830
imp 1639 7831
imp 7801 7832
imp 6916 7833
imp 6930 7834
imp 6894 7835
all 7836
imp 2187 1615
* 2161 511
+ 7839 1
= 7840 2164
imp 7841 89
imp 7059 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 7055 7847
imp 7848 89
imp 7838 7849
imp 7850 89
imp 1616 1664
= 1860 511
imp 7853 89
all 7854
imp 7855 89
imp 7856 89
imp 1859 7857
imp 7858 89
imp 1622 7859
imp 7860 89
imp 7852 7861
imp 7862 89
imp 1441 7139
imp 6069 7143
imp 1877 7865
imp 6069 7147
imp 1877 7867
imp 6069 7150
imp 1877 7869
imp 6069 7153
imp 1877 7871
imp 7872 89
imp 7870 7873
imp 7874 89
imp 7875 89
imp 7868 7876
imp 7877 89
imp 7878 89
imp 7866 7879
imp 7880 89
imp 7881 89
imp 6106 7882
imp 7883 89
imp 7884 89
imp 7864 7885
imp 7886 89
imp 7863 7887
imp 7289 7888
imp 1841 7889
imp 7851 7890
imp 7072 7891
imp 7086 7892
imp 7050 7893
all 7894
all 7895
= 7253 2169
imp 7897 89
imp 7223 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7219 7903
imp 7904 89
imp 7251 7905
imp 7906 89
imp 1616 4023
= 1645 400
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
imp 1644 7913
imp 7914 89
imp 1622 7915
imp 7916 89
imp 7908 7917
imp 7918 89
imp 1440 7291
imp 6153 7295
imp 6069 7921
imp 6153 7299
imp 6069 7923
imp 6153 7302
imp 6069 7925
imp 6153 7305
imp 6069 7927
imp 7928 89
imp 7926 7929
imp 7930 89
imp 7931 89
imp 7924 7932
imp 7933 89
imp 7934 89
imp 7922 7935
imp 7936 89
imp 7937 89
imp 6188 7938
imp 7939 89
imp 7940 89
imp 7920 7941
imp 7942 89
imp 1871 7943
imp 7919 7944
imp 7112 7945
imp 7907 7946
imp 7236 7947
imp 7250 7948
imp 7214 7949
all 7950
all 7951
all 7952
= 2267 2238
imp 7954 89
imp 2173 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 2168 7960
imp 7961 89
imp 2265 7962
imp 7963 89
= 7346 2089
imp 7965 89
imp 2173 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 2168 7971
imp 7972 89
imp 7344 7973
imp 7974 89
= 7360 2127
imp 7976 89
imp 2173 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 2168 7982
imp 7983 89
imp 7358 7984
imp 7985 89
imp 2264 7386
imp 6153 7391
imp 6153 7395
imp 6153 7398
imp 6153 7401
imp 7991 89
imp 7990 7992
imp 7993 89
imp 7994 89
imp 7989 7995
imp 7996 89
imp 7997 89
imp 7988 7998
imp 7999 89
imp 8000 89
imp 7388 8001
imp 8002 89
imp 8003 89
imp 7987 8004
imp 8005 89
imp 1871 8006
imp 1854 8007
imp 7277 8008
imp 7986 8009
imp 7975 8010
imp 7964 8011
imp 2158 8012
all 8013
all 8014
all 8015
all 8016
= 7476 2089
imp 8018 89
imp 7474 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
imp 7470 8024
imp 8025 89
imp 7466 8026
imp 8027 89
= 7490 2060
imp 8029 89
imp 7474 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
imp 7470 8035
imp 8036 89
imp 7488 8037
imp 8038 89
= 7504 2130
imp 8040 89
imp 7474 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
imp 7470 8046
imp 8047 89
imp 7502 8048
imp 8049 89
imp 8050 7551
imp 8039 8051
imp 8028 8052
imp 7464 8053
all 8054
all 8055
all 8056
all 8057
all 8058
= 1816 2238
imp 8060 89
imp 1784 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 1780 8066
imp 8067 89
imp 1814 8068
imp 8069 89
imp 8070 7642
imp 4689 8071
imp 4597 8072
imp 7595 8073
all 8074
all 8075
all 8076
all 8077
all 8078
all 8079
imp 7606 7700
imp 5153 8081
imp 4668 8082
imp 1775 8083
all 8084
all 8085
all 8086
all 8087
all 8088
all 8089
all 8090
spec 8091 1747 4717
spec 8080 511 8092
spec 8059 17 8093
spec 8017 112 8094
spec 7953 252 8095
spec 7896 1 8096
spec 7837 5 8097
spec 7787 127 8098
mp 6718 8099 4717
mp 6667 8100 4717
mp 6681 8101 4717
imp 191 1440
+ 310 1
= 8104 2161
imp 8105 89
imp 292 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 308 8111
imp 8112 89
imp 8103 8113
imp 8114 89
= 1746 6693
imp 8116 89
all 8117
imp 8118 89
+ 6698 511
= 17 8120
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
imp 8119 8125
imp 8126 89
imp 8127 89
imp 6688 8128
imp 8129 89
imp 8130 89
imp 232 8131
imp 8132 89
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
all 8137
imp 8138 89
= 5387 6729
imp 8140 89
all 8141
imp 8142 89
+ 6734 1747
= 17 8144
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
imp 8143 8149
imp 8150 89
imp 8151 89
imp 6725 8152
imp 8153 89
imp 8154 89
imp 232 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
= 330 6729
imp 8164 89
all 8165
imp 8166 89
+ 6734 112
= 17 8168
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
imp 8167 8173
imp 8174 89
imp 8175 89
imp 6725 8176
imp 8177 89
imp 8178 89
imp 232 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
= 309 1
imp 8187 8188
imp 8163 8189
= 563 6869
imp 8191 89
all 8192
imp 8193 89
+ 6874 127
= 17 8195
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
imp 8194 8200
imp 8201 89
imp 8202 89
imp 6865 8203
imp 8204 89
imp 8205 89
imp 232 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
= 330 6869
imp 8215 89
all 8216
imp 8217 89
+ 6874 112
= 17 8219
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
imp 8218 8224
imp 8225 89
imp 8226 89
imp 6865 8227
imp 8228 89
imp 8229 89
imp 232 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8238 104
imp 8214 8239
all 8240
imp 510 1741
all 8242
all 8243
imp 8244 2469
imp 8245 89
imp 8246 89
imp 232 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8244 547
imp 8256 89
imp 8257 89
imp 232 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8266 104
imp 8255 8267
all 8268
all 8269
spec 2485 216 4717
spec 8270 1747 8271
spec 8241 395 8272
spec 8190 511 8273
mp 8139 8274 4717
mp 6718 8275 4717
subst 8115 395 511 8276 4717
mp 7754 8102 8277
mp 5785 8278 4717
mp 1656 8279 4717
mp 7740 8280 4717
mp 5847 7727 8281
mp 5806 4717 8282
intro 8283
gen 8284
mp 5787 5804 8285
intro 8286
dne 8287
mp 5805 4717 8288
intro 8289
gen 8290
mp 5787 5804 8291
intro 8292
dne 8293
mp 5773 4717 8294
intro 8295
gen 8296
mp 5771 5772 8297
intro 8298
dne 8299
mp 5747 4717 8300
intro 8301
gen 8302
mp 5730 5746 8303
intro 8304
dne 8305
intro 8306
intro 8307
intro 8308
intro 8309
intro 8310
intro 8311
gen 8312
gen 8313
gen 8314
gen 8315
gen 8316
gen 8317
gen 8318
mp 3311 5715 8319
intro 8320
intro 8321
intro 8322
gen 8323
gen 8324
gen 8325
gen 8326
gen 8327
gen 8328
gen 8329
gen 8330
mp 4213 5703 8331
intro 8332
mp 4082 4717 4717
intro 8334
intro 8335
mp 4084 4717 8336
intro 8337
dne 8338
mp 4079 4717 4717
intro 8340
intro 8341
mp 4081 8339 8342
intro 8343
dne 8344
mp 4076 4717 4717
intro 8346
intro 8347
mp 4078 8345 8348
intro 8349
dne 8350
mp 4073 4717 4717
intro 8352
intro 8353
mp 4075 8351 8354
intro 8355
dne 8356
mp 4070 4717 4717
intro 8358
intro 8359
mp 4072 8357 8360
intro 8361
dne 8362
mp 1663 8363 4717
mp 1877 8364 4717
mp 1467 8365 4717
mp 1446 8366 4717
refl 1
law 8368
subst 2101 1 395 8367 8369
refl 395
law 8371
subst 8188 395 1 8370 8372
mp 4044 4717 4717
intro 8374
intro 8375
mp 4046 4717 8376
intro 8377
dne 8378
mp 4041 4717 4717
intro 8380
intro 8381
mp 4043 8379 8382
intro 8383
dne 8384
mp 4038 4717 4717
intro 8386
intro 8387
mp 4040 8385 8388
intro 8389
dne 8390
mp 4035 4717 4717
intro 8392
intro 8393
mp 4037 8391 8394
intro 8395
dne 8396
mp 4032 4717 4717
intro 8398
intro 8399
mp 4034 8397 8400
intro 8401
dne 8402
mp 1877 8403 4717
mp 1663 8404 4717
mp 1446 8405 4717
mp 1467 8406 4717
subst 1569 395 1 8373 8407
intro 8408
imp 562 3227
imp 1117 8410
spec 214 17 4717
spec 8411 51 8412
mp 391 8413 4717
= 0 17
imp 8415 89
= 2 112
imp 8417 89
all 8418
imp 8419 89
imp 3400 89
imp 8421 308
imp 97 8422
spec 210 0 4717
spec 8423 17 8424
spec 97 17 4717
mp 8420 8425 8426
refl 0
law 8428
subst 191 0 17 4717 8429
mp 505 4717 8430
intro 8431
mp 8416 8427 8432
mp 499 8414 8433
mp 1467 8409 8434
mp 104 4717 8435
intro 8436
mp 4062 4717 4717
intro 8438
intro 8439
mp 4075 8351 8440
intro 8441
dne 8442
mp 1663 8443 4717
mp 1877 8444 4717
mp 505 8445 4717
mp 1446 8446 4717
subst 2101 1 400 8447 8369
refl 400
law 8449
subst 4054 400 309 4717 8450
subst 5972 400 1 8448 8451
mp 4027 4717 4717
intro 8453
intro 8454
mp 4034 8397 8455
intro 8456
dne 8457
mp 1877 8458 4717
mp 1663 8459 4717
mp 1446 8460 4717
mp 505 8461 4717
subst 1569 309 1 8452 8462
mp 104 4717 8463
intro 8464
mp 1518 8437 8465
intro 8466
dne 8467
intro 8468
imp 2655 4781
imp 5384 8470
spec 214 112 4717
spec 8471 51 8472
mp 503 8473 4717
= 0 112
imp 8475 89
= 2 127
imp 8477 89
all 8478
imp 8479 89
spec 8423 112 8424
spec 97 112 4717
mp 8480 8481 8482
subst 191 0 112 4717 8429
mp 1442 4717 8484
intro 8485
mp 8476 8483 8486
mp 945 8474 8487
mp 1446 8469 8488
mp 104 4717 8489
intro 8490
= 511 1
mp 4066 4717 4717
intro 8493
intro 8494
mp 4072 8357 8495
intro 8496
dne 8497
mp 1663 8498 4717
mp 1877 8499 4717
mp 1467 8500 4717
mp 1442 8501 4717
subst 2101 1 309 8502 8369
subst 8492 309 1 8503 4717
mp 4022 4717 4717
intro 8505
intro 8506
mp 4037 8391 8507
intro 8508
dne 8509
mp 1877 8510 4717
mp 1663 8511 4717
mp 1442 8512 4717
mp 1467 8513 4717
subst 1569 400 1 8504 8514
intro 8515
mp 1467 8516 8434
mp 104 4717 8517
intro 8518
= 1747 1
mp 4058 4717 4717
intro 8521
intro 8522
mp 4078 8345 8523
intro 8524
dne 8525
mp 1663 8526 4717
mp 1877 8527 4717
mp 505 8528 4717
mp 1442 8529 4717
subst 2101 1 511 8530 8369
refl 511
law 8532
subst 8520 511 1 8531 8533
mp 4018 4717 4717
intro 8535
intro 8536
mp 4040 8385 8537
intro 8538
dne 8539
mp 1877 8540 4717
mp 1663 8541 4717
mp 1442 8542 4717
mp 505 8543 4717
subst 1569 511 1 8534 8544
mp 104 4717 8545
intro 8546
mp 1518 8519 8547
intro 8548
dne 8549
mp 104 4717 8550
intro 8551
mp 1526 8491 8552
intro 8553
dne 8554
mp 104 4717 8555
intro 8556
* 400 127
= 8558 1
mp 4050 4717 4717
intro 8560
intro 8561
mp 4084 4717 8562
intro 8563
dne 8564
mp 1463 8565 4717
subst 2101 1 4048 8566 8369
* 1 127
* 511 127
= 8568 8569
refl 309
law 8571
subst 1664 309 400 8451 8572
refl 4048
law 8574
subst 8570 400 309 8573 8575
subst 8559 4048 1 8567 8576
mp 4013 4717 4717
intro 8578
intro 8579
mp 4043 8379 8580
intro 8581
dne 8582
mp 1463 8583 4717
subst 1569 4011 1 8577 8584
mp 104 4717 8585
intro 8586
mp 1663 8557 8587
intro 8588
dne 8589
mp 104 4717 8590
intro 8591
* 511 112
= 8593 1
mp 4053 4717 4717
intro 8595
intro 8596
mp 4081 8339 8597
intro 8598
dne 8599
mp 1441 8600 4717
subst 2101 1 4051 8601 8369
= 798 4048
refl 4051
law 8604
subst 8603 309 400 8451 8605
subst 8594 4051 1 8602 8606
mp 4010 4717 4717
intro 8608
intro 8609
mp 4046 4717 8610
intro 8611
dne 8612
mp 1441 8613 4717
subst 1569 4008 1 8607 8614
mp 104 4717 8615
intro 8616
mp 1877 8592 8617
intro 8618
dne 8619
intro 8620
intro 8621
intro 8622
intro 8623
intro 8624
gen 8625
gen 8626
gen 8627
gen 8628
gen 8629
gen 8630
gen 8631
gen 8632
gen 8633
gen 8634
mp 4100 8333 8635
intro 8636
imp 2832 89
all 8638
imp 8639 89
spec 1336 216 4717
spec 8640 1 8641
imp 2811 89
all 8643
imp 8644 89
spec 1341 216 4717
spec 8645 1 8646
= 1343 1747
imp 8648 89
imp 1000 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
imp 387 8654
imp 8655 89
imp 394 8656
imp 8657 89
imp 8658 89
all 8659
= 1343 2203
imp 8661 89
imp 1000 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 387 8667
imp 8668 89
imp 394 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
spec 1385 400 4717
spec 8674 1 8675
imp 2113 89
all 8677
spec 1423 1 4717
spec 1422 216 8679
= 1563 2203
imp 8681 89
imp 1561 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 945 8687
imp 8688 89
imp 5324 8689
imp 8690 89
imp 8691 89
all 8692
= 1343 1721
imp 8694 89
imp 1000 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 387 8700
imp 8701 89
imp 394 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
spec 1385 511 4717
spec 8707 17 8708
imp 1441 191
* 395 5
+ 8711 1
= 8712 1721
imp 8713 89
imp 2986 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 2982 8719
imp 8720 89
imp 8710 8721
imp 8722 89
imp 8723 89
all 8724
spec 5744 127 5745
= 5758 2161
imp 8727 89
imp 5756 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
imp 5752 8733
imp 8734 89
imp 5748 8735
imp 8736 89
imp 8737 89
all 8738
= 1343 2159
imp 8740 89
imp 1000 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
imp 387 8746
imp 8747 89
imp 394 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
spec 1385 2203 4717
spec 8753 395 8754
imp 2234 191
* 1747 5
+ 8757 1
= 8758 2159
imp 8759 89
imp 6640 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 6636 8765
imp 8766 89
imp 8756 8767
imp 8768 89
imp 8769 89
all 8770
= 1343 2164
imp 8772 89
imp 1000 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 387 8778
imp 8779 89
imp 394 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
spec 1385 1721 4717
spec 8785 400 8786
imp 2204 191
* 1721 5
+ 8789 1
= 8790 2164
imp 8791 89
imp 6903 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 6899 8797
imp 8798 89
imp 8788 8799
imp 8800 89
imp 8801 89
all 8802
= 1343 2169
imp 8804 89
imp 1000 8805
imp 8806 89
imp 8807 89
all 8808
imp 8809 89
imp 387 8810
imp 8811 89
imp 394 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
spec 1385 2161 4717
spec 8817 1747 8818
imp 2162 191
+ 4113 1
= 8821 2169
imp 8822 89
imp 7223 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
imp 7219 8828
imp 8829 89
imp 8820 8830
imp 8831 89
imp 8832 89
all 8833
= 1343 2127
imp 8835 89
imp 1000 8836
imp 8837 89
imp 8838 89
all 8839
imp 8840 89
imp 387 8841
imp 8842 89
imp 394 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
spec 1385 2159 4717
spec 8848 1721 8849
= 400 51
imp 8851 6069
imp 8852 89
imp 8853 89
= 1747 51
imp 8855 1518
imp 8856 89
imp 8857 89
= 1721 51
imp 8859 1663
imp 8860 89
imp 8861 89
= 17 112
imp 1616 8863
= 1628 127
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
imp 1626 8869
imp 8870 89
imp 1622 8871
imp 8872 89
imp 8864 8873
imp 8874 89
= 395 309
imp 1616 8876
= 2287 400
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 2286 8882
imp 8883 89
imp 1622 8884
imp 8885 89
imp 8877 8886
imp 8887 89
= 400 511
imp 1616 8889
= 1746 216
imp 8891 89
all 8892
imp 8893 89
+ 1627 511
= 8895 1747
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
imp 8894 8900
imp 8901 89
imp 1622 8902
imp 8903 89
imp 8890 8904
imp 8905 89
= 1747 2203
imp 1616 8907
s 2203
+ 8909 1
= 8910 216
imp 8911 89
all 8912
imp 8913 89
+ 1627 2203
= 8915 1721
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
imp 8914 8920
imp 8921 89
imp 1622 8922
imp 8923 89
imp 8908 8924
imp 8925 89
= 1721 2161
imp 1616 8927
= 6726 216
imp 8929 89
all 8930
imp 8931 89
+ 1627 2161
= 8933 2159
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
imp 8932 8938
imp 8939 89
imp 1622 8940
imp 8941 89
imp 8928 8942
imp 8943 89
imp 2160 393
* 2164 17
+ 8946 1
= 8947 2127
imp 8948 89
imp 2173 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
imp 2168 8954
imp 8955 89
imp 8945 8956
imp 8957 89
imp 2160 1441
* 2164 395
+ 8960 1
= 8961 2238
imp 8962 89
imp 2173 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 2168 8968
imp 8969 89
imp 8959 8970
imp 8971 89
= 2267 2089
imp 8973 89
imp 2173 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 2168 8979
imp 8980 89
imp 2265 8981
imp 8982 89
= 2237 2060
imp 8984 89
imp 2173 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 2168 8990
imp 8991 89
imp 2235 8992
imp 8993 89
= 2207 2191
imp 8995 89
imp 2173 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 2168 9001
imp 9002 89
imp 2205 9003
imp 9004 89
v n32
= 1786 9006
imp 9007 89
imp 1784 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
imp 1780 9013
imp 9014 89
imp 1776 9015
imp 9016 89
= 1816 1934
imp 9018 89
imp 1784 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 1780 9024
imp 9025 89
imp 1814 9026
imp 9027 89
imp 9028 1910
imp 1991 9029
imp 9017 9030
imp 1775 9031
all 9032
all 9033
all 9034
all 9035
all 9036
all 9037
all 9038
all 9039
= 1801 9006
imp 9041 89
imp 1784 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 1780 9047
imp 9048 89
imp 1799 9049
imp 9050 89
imp 9051 1958
imp 1933 9052
imp 1775 9053
all 9054
all 9055
all 9056
all 9057
all 9058
all 9059
all 9060
all 9061
imp 1813 2004
imp 1980 9063
imp 1775 9064
all 9065
all 9066
all 9067
all 9068
all 9069
all 9070
all 9071
all 9072
= 169 5197
imp 9074 89
all 9075
imp 9076 89
imp 9077 1741
all 9078
all 9079
s 2191
* 9081 5
s 9082
= 2059 9083
imp 9084 89
all 9085
imp 9086 89
* 1 9083
+ 9088 252
= 17 9089
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
imp 9087 9094
imp 9095 89
imp 9096 89
imp 9080 9097
imp 9098 89
imp 9099 89
imp 232 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
all 9106
imp 9107 89
imp 5175 2114
imp 9108 9109
all 9110
all 9111
all 9112
imp 7465 2160
* 2169 2164
+ 9115 1
= 9116 5197
imp 9117 89
imp 7474 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
imp 7470 9123
imp 9124 89
imp 9114 9125
imp 9126 89
imp 7465 2187
* 2169 2161
+ 9129 1
= 9130 2051
imp 9131 89
imp 7474 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
imp 7470 9137
imp 9138 89
imp 9128 9139
imp 9140 89
imp 7465 2219
* 2169 2203
+ 9143 1
= 9144 2191
imp 9145 89
imp 7474 9146
imp 9147 89
imp 9148 89
all 9149
imp 9150 89
imp 7470 9151
imp 9152 89
imp 9142 9153
imp 9154 89
imp 7465 1615
* 2169 511
+ 9157 1
= 9158 2060
imp 9159 89
imp 7474 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 7470 9165
imp 9166 89
imp 9156 9167
imp 9168 89
imp 7465 1440
* 2169 309
+ 9171 1
= 9172 2089
imp 9173 89
imp 7474 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 7470 9179
imp 9180 89
imp 9170 9181
imp 9182 89
= 7490 2238
imp 9184 89
imp 7474 9185
imp 9186 89
imp 9187 89
all 9188
imp 9189 89
imp 7470 9190
imp 9191 89
imp 7488 9192
imp 9193 89
imp 7465 505
* 2169 112
+ 9196 1
= 9197 2130
imp 9198 89
imp 7474 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
imp 7470 9204
imp 9205 89
imp 9195 9206
imp 9207 89
= 2161 2159
imp 1616 9209
= 6866 216
imp 9211 89
all 9212
imp 9213 89
+ 1627 2159
= 9215 2164
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
imp 9214 9220
imp 9221 89
imp 1622 9222
imp 9223 89
imp 9210 9224
imp 9225 89
= 2203 1721
imp 1616 9227
= 6690 216
imp 9229 89
all 9230
imp 9231 89
+ 1627 1721
= 9233 2161
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
imp 9232 9238
imp 9239 89
imp 1622 9240
imp 9241 89
imp 9228 9242
imp 9243 89
= 511 1747
imp 1616 9245
= 5387 216
imp 9247 89
all 9248
imp 9249 89
+ 1627 1747
= 9251 2203
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
imp 9250 9256
imp 9257 89
imp 1622 9258
imp 9259 89
imp 9246 9260
imp 9261 89
= 252 395
imp 1616 9263
= 2306 309
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
imp 2305 9269
imp 9270 89
imp 1622 9271
imp 9272 89
imp 9264 9273
imp 9274 89
= 2161 51
imp 9276 1877
imp 9277 89
imp 9278 89
= 2203 51
imp 9280 1526
imp 9281 89
imp 9282 89
= 511 51
imp 9284 6153
imp 9285 89
imp 9286 89
imp 9287 89
imp 9283 9288
imp 9279 9289
imp 5785 9290
imp 3191 9291
imp 9275 9292
imp 6631 9293
imp 9262 9294
imp 9244 9295
imp 9226 9296
imp 9208 9297
imp 9194 9298
imp 9183 9299
imp 9169 9300
imp 9155 9301
imp 9141 9302
imp 9127 9303
imp 7464 9304
imp 9113 9305
imp 9073 9306
imp 9062 9307
imp 1922 9308
imp 9040 9309
v n33
= 1786 9311
imp 9312 89
imp 1784 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 1780 9318
imp 9319 89
imp 1776 9320
imp 9321 89
= 1816 1802
imp 9323 89
imp 1784 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
imp 1780 9329
imp 9330 89
imp 1814 9331
imp 9332 89
imp 9333 1910
imp 9051 9334
imp 9322 9335
imp 1775 9336
all 9337
all 9338
all 9339
all 9340
all 9341
all 9342
all 9343
all 9344
= 1801 9311
imp 9346 89
imp 1784 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 1780 9352
imp 9353 89
imp 1799 9354
imp 9355 89
imp 9356 1911
imp 1798 9357
imp 1775 9358
all 9359
all 9360
all 9361
all 9362
all 9363
all 9364
all 9365
all 9366
imp 1991 1958
imp 1933 9368
imp 1775 9369
all 9370
all 9371
all 9372
all 9373
all 9374
all 9375
all 9376
all 9377
= 169 2027
imp 9379 89
all 9380
imp 9381 89
imp 9382 1741
all 9383
all 9384
s 2051
* 9386 5
s 9387
= 2059 9388
imp 9389 89
all 9390
imp 9391 89
* 1 9388
+ 9393 252
= 17 9394
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
imp 9392 9399
imp 9400 89
imp 9401 89
imp 9385 9402
imp 9403 89
imp 9404 89
imp 232 9405
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
imp 5251 2114
imp 9413 9414
all 9415
all 9416
all 9417
+ 7437 1
= 9419 7570
imp 9420 89
all 9421
imp 9422 89
+ 7575 2238
= 17 9424
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
imp 9423 9429
imp 9430 89
imp 9431 89
imp 7567 9432
imp 9433 89
imp 9434 89
imp 232 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
= 2169 0
imp 9444 7465
= 304 2127
imp 9446 89
all 9447
imp 9448 89
= 7 2130
imp 9450 89
all 9451
imp 9452 89
* 2127 2169
+ 9454 1
= 9455 2027
imp 9456 89
imp 9453 9457
imp 9458 89
imp 9459 89
all 9460
imp 9461 89
imp 9449 9462
imp 9463 89
imp 9445 9464
imp 9465 89
imp 9444 2162
* 2127 2159
+ 9468 1
= 9469 5197
imp 9470 89
imp 9453 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 9449 9476
imp 9477 89
imp 9467 9478
imp 9479 89
imp 9444 2204
* 2127 1721
+ 9482 1
= 9483 2051
imp 9484 89
imp 9453 9485
imp 9486 89
imp 9487 89
all 9488
imp 9489 89
imp 9449 9490
imp 9491 89
imp 9481 9492
imp 9493 89
imp 9444 2234
* 2127 1747
+ 9496 1
= 9497 2191
imp 9498 89
imp 9453 9499
imp 9500 89
imp 9501 89
all 9502
imp 9503 89
imp 9449 9504
imp 9505 89
imp 9495 9506
imp 9507 89
imp 9444 2264
* 2127 400
+ 9510 1
= 9511 2060
imp 9512 89
imp 9453 9513
imp 9514 89
imp 9515 89
all 9516
imp 9517 89
imp 9449 9518
imp 9519 89
imp 9509 9520
imp 9521 89
imp 9444 1441
* 2127 395
+ 9524 1
= 9525 2089
imp 9526 89
imp 9453 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 9449 9532
imp 9533 89
imp 9523 9534
imp 9535 89
imp 9444 1442
* 2127 127
+ 9538 1
= 9539 2238
imp 9540 89
imp 9453 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
imp 9449 9546
imp 9547 89
imp 9537 9548
imp 9549 89
= 2159 2164
imp 1616 9551
= 7022 216
imp 9553 89
all 9554
imp 9555 89
+ 1627 2164
= 9557 2169
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
imp 9556 9562
imp 9563 89
imp 1622 9564
imp 9565 89
imp 9552 9566
imp 9567 89
= 2159 51
imp 9569 6069
imp 9570 89
imp 9571 89
imp 8859 1522
imp 9573 89
imp 9574 89
imp 8855 6233
imp 9576 89
imp 9577 89
imp 9578 89
imp 9575 9579
imp 9572 9580
imp 1871 9581
imp 7124 9582
imp 8888 9583
imp 8906 9584
imp 8926 9585
imp 8944 9586
imp 9568 9587
imp 9550 9588
imp 9536 9589
imp 9522 9590
imp 9508 9591
imp 9494 9592
imp 9480 9593
imp 9466 9594
imp 9443 9595
imp 9418 9596
imp 9378 9597
imp 9367 9598
imp 9040 9599
imp 9345 9600
all 9601
v n34
= 1786 9603
imp 9604 89
imp 1784 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 1780 9610
imp 9611 89
imp 1776 9612
imp 9613 89
= 1816 1787
imp 9615 89
imp 1784 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
imp 1780 9621
imp 9622 89
imp 1814 9623
imp 9624 89
imp 9625 1910
imp 9356 9626
imp 9614 9627
imp 1775 9628
all 9629
all 9630
all 9631
all 9632
all 9633
all 9634
all 9635
all 9636
= 1801 9603
imp 9638 89
imp 1784 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 1780 9644
imp 9645 89
imp 1799 9646
imp 9647 89
imp 9648 9029
imp 9017 9649
imp 1775 9650
all 9651
all 9652
all 9653
all 9654
all 9655
all 9656
all 9657
all 9658
imp 9051 1911
imp 1798 9660
imp 1775 9661
all 9662
all 9663
all 9664
all 9665
all 9666
all 9667
all 9668
all 9669
= 169 1992
imp 9671 89
all 9672
imp 9673 89
imp 9674 1741
all 9675
all 9676
s 5197
* 9678 5
s 9679
= 2059 9680
imp 9681 89
all 9682
imp 9683 89
* 1 9680
+ 9685 252
= 17 9686
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
imp 9684 9691
imp 9692 89
imp 9693 89
imp 9677 9694
imp 9695 89
imp 9696 89
imp 232 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
imp 9702 89
all 9703
imp 9704 89
= 1361 2051
imp 9706 89
imp 1360 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
imp 499 9712
imp 9713 89
imp 506 9714
imp 9715 89
imp 9716 2114
imp 9705 9717
all 9718
all 9719
all 9720
+ 7568 1
= 9722 2063
imp 9723 89
all 9724
imp 9725 89
+ 2068 2089
= 17 9727
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
imp 9726 9732
imp 9733 89
imp 9734 89
imp 2058 9735
imp 9736 89
imp 9737 89
imp 232 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
all 9744
imp 9745 89
= 2127 0
imp 9747 9444
= 304 2130
imp 9749 89
all 9750
imp 9751 89
= 7 2238
imp 9753 89
all 9754
imp 9755 89
* 2130 2127
+ 9757 1
= 9758 1992
imp 9759 89
imp 9756 9760
imp 9761 89
imp 9762 89
all 9763
imp 9764 89
imp 9752 9765
imp 9766 89
imp 9748 9767
imp 9768 89
imp 9747 2160
* 2130 2164
+ 9771 1
= 9772 2027
imp 9773 89
imp 9756 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
imp 9752 9779
imp 9780 89
imp 9770 9781
imp 9782 89
imp 9747 2187
* 2130 2161
+ 9785 1
= 9786 5197
imp 9787 89
imp 9756 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
imp 9752 9793
imp 9794 89
imp 9784 9795
imp 9796 89
imp 9747 2219
* 2130 2203
+ 9799 1
= 9800 2051
imp 9801 89
imp 9756 9802
imp 9803 89
imp 9804 89
all 9805
imp 9806 89
imp 9752 9807
imp 9808 89
imp 9798 9809
imp 9810 89
imp 9747 1615
* 2130 511
+ 9813 1
= 9814 2191
imp 9815 89
imp 9756 9816
imp 9817 89
imp 9818 89
all 9819
imp 9820 89
imp 9752 9821
imp 9822 89
imp 9812 9823
imp 9824 89
imp 9747 1440
* 2130 309
+ 9827 1
= 9828 2060
imp 9829 89
imp 9756 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
imp 9752 9835
imp 9836 89
imp 9826 9837
imp 9838 89
imp 9747 1463
* 2130 252
+ 9841 1
= 9842 2089
imp 9843 89
imp 9756 9844
imp 9845 89
imp 9846 89
all 9847
imp 9848 89
imp 9752 9849
imp 9850 89
imp 9840 9851
imp 9852 89
= 2164 2169
imp 1616 9854
= 7187 216
imp 9856 89
all 9857
imp 9858 89
+ 1627 2169
= 9860 2127
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
imp 9859 9865
imp 9866 89
imp 1622 9867
imp 9868 89
imp 9855 9869
imp 9870 89
= 1 127
imp 1616 9872
= 1860 252
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
imp 1859 9878
imp 9879 89
imp 1622 9880
imp 9881 89
imp 9873 9882
imp 9883 89
= 2164 51
imp 9885 1518
imp 9886 89
imp 9887 89
imp 9276 1522
imp 9889 89
imp 9890 89
imp 2234 89
imp 9280 9892
imp 9893 89
imp 9894 89
imp 9895 89
imp 9891 9896
imp 9888 9897
imp 9884 9898
imp 7289 9899
imp 7384 9900
imp 9262 9901
imp 9244 9902
imp 9226 9903
imp 9871 9904
imp 9853 9905
imp 9839 9906
imp 9825 9907
imp 9811 9908
imp 9797 9909
imp 9783 9910
imp 9769 9911
imp 9746 9912
imp 9721 9913
imp 9670 9914
imp 9659 9915
imp 9345 9916
imp 9637 9917
all 9918
all 9919
v n35
= 1786 9921
imp 9922 89
imp 1784 9923
imp 9924 89
imp 9925 89
all 9926
imp 9927 89
imp 1780 9928
imp 9929 89
imp 1776 9930
imp 9931 89
= 1816 9006
imp 9933 89
imp 1784 9934
imp 9935 89
imp 9936 89
all 9937
imp 9938 89
imp 1780 9939
imp 9940 89
imp 1814 9941
imp 9942 89
imp 9943 1910
imp 9648 9944
imp 9932 9945
imp 1775 9946
all 9947
all 9948
all 9949
all 9950
all 9951
all 9952
all 9953
all 9954
= 1801 9921
imp 9956 89
imp 1784 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
imp 1780 9962
imp 9963 89
imp 1799 9964
imp 9965 89
imp 9966 9334
imp 9322 9967
imp 1775 9968
all 9969
all 9970
all 9971
all 9972
all 9973
all 9974
all 9975
all 9976
imp 9356 9029
imp 9017 9978
imp 1775 9979
all 9980
all 9981
all 9982
all 9983
all 9984
all 9985
all 9986
all 9987
= 169 1946
imp 9989 89
all 9990
imp 9991 89
imp 9992 1741
all 9993
all 9994
s 2027
* 9996 5
s 9997
= 2059 9998
imp 9999 89
all 10000
imp 10001 89
* 1 9998
+ 10003 252
= 17 10004
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
imp 10002 10009
imp 10010 89
imp 10011 89
imp 9995 10012
imp 10013 89
imp 10014 89
imp 232 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
= 1361 5197
imp 10024 89
imp 1360 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
imp 499 10030
imp 10031 89
imp 506 10032
imp 10033 89
imp 10034 2114
imp 10023 10035
all 10036
all 10037
all 10038
+ 2061 1
= 10040 9083
imp 10041 89
all 10042
imp 10043 89
+ 9088 2060
= 17 10045
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
imp 10044 10050
imp 10051 89
imp 10052 89
imp 9080 10053
imp 10054 89
imp 10055 89
imp 232 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
= 2130 0
imp 10065 9747
= 304 2238
imp 10067 89
all 10068
imp 10069 89
= 7 2089
imp 10071 89
all 10072
imp 10073 89
* 2238 2130
+ 10075 1
= 10076 1946
imp 10077 89
imp 10074 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
imp 10070 10083
imp 10084 89
imp 10066 10085
imp 10086 89
imp 10065 7465
* 2238 2169
+ 10089 1
= 10090 1992
imp 10091 89
imp 10074 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10070 10097
imp 10098 89
imp 10088 10099
imp 10100 89
imp 10065 2162
* 2238 2159
+ 10103 1
= 10104 2027
imp 10105 89
imp 10074 10106
imp 10107 89
imp 10108 89
all 10109
imp 10110 89
imp 10070 10111
imp 10112 89
imp 10102 10113
imp 10114 89
imp 10065 2204
* 2238 1721
+ 10117 1
= 10118 5197
imp 10119 89
imp 10074 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 10070 10125
imp 10126 89
imp 10116 10127
imp 10128 89
imp 10065 2234
* 2238 1747
+ 10131 1
= 10132 2051
imp 10133 89
imp 10074 10134
imp 10135 89
imp 10136 89
all 10137
imp 10138 89
imp 10070 10139
imp 10140 89
imp 10130 10141
imp 10142 89
imp 10065 2264
* 2238 400
+ 10145 1
= 10146 2191
imp 10147 89
imp 10074 10148
imp 10149 89
imp 10150 89
all 10151
imp 10152 89
imp 10070 10153
imp 10154 89
imp 10144 10155
imp 10156 89
imp 10065 1441
* 2238 395
+ 10159 1
= 10160 2060
imp 10161 89
imp 10074 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 10070 10167
imp 10168 89
imp 10158 10169
imp 10170 89
= 2169 2127
imp 1616 10172
= 2129 216
imp 10174 89
all 10175
imp 10176 89
+ 1627 2127
= 10178 2130
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
imp 10177 10183
imp 10184 89
imp 1622 10185
imp 10186 89
imp 10173 10187
imp 10188 89
= 112 2203
imp 1616 10190
= 2342 1721
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
imp 2341 10196
imp 10197 89
imp 1622 10198
imp 10199 89
imp 10191 10200
imp 10201 89
imp 1616 1679
= 1860 395
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
imp 1859 10208
imp 10209 89
imp 1622 10210
imp 10211 89
imp 10203 10212
imp 10213 89
= 2169 51
imp 10215 1518
imp 10216 89
imp 10217 89
imp 9569 1522
imp 10219 89
imp 10220 89
imp 8859 1526
imp 10222 89
imp 10223 89
imp 10224 89
imp 10221 10225
imp 10218 10226
imp 10214 10227
imp 7919 10228
imp 2366 10229
imp 10202 10230
imp 8944 10231
imp 9568 10232
imp 10189 10233
imp 10171 10234
imp 10157 10235
imp 10143 10236
imp 10129 10237
imp 10115 10238
imp 10101 10239
imp 10087 10240
imp 10064 10241
imp 10039 10242
imp 9988 10243
imp 9977 10244
imp 9637 10245
imp 9955 10246
all 10247
all 10248
all 10249
v n36
= 1786 10251
imp 10252 89
imp 1784 10253
imp 10254 89
imp 10255 89
all 10256
imp 10257 89
imp 1780 10258
imp 10259 89
imp 1776 10260
imp 10261 89
= 1816 9311
imp 10263 89
imp 1784 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
imp 1780 10269
imp 10270 89
imp 1814 10271
imp 10272 89
imp 10273 1910
imp 9966 10274
imp 10262 10275
imp 1775 10276
all 10277
all 10278
all 10279
all 10280
all 10281
all 10282
all 10283
all 10284
= 1801 10251
imp 10286 89
imp 1784 10287
imp 10288 89
imp 10289 89
all 10290
imp 10291 89
imp 1780 10292
imp 10293 89
imp 1799 10294
imp 10295 89
imp 10296 9626
imp 9614 10297
imp 1775 10298
all 10299
all 10300
all 10301
all 10302
all 10303
all 10304
all 10305
all 10306
imp 9648 9334
imp 9322 10308
imp 1775 10309
all 10310
all 10311
all 10312
all 10313
all 10314
all 10315
all 10316
all 10317
= 169 1817
imp 10319 89
all 10320
imp 10321 89
imp 10322 1741
all 10323
all 10324
s 1992
* 10326 5
s 10327
= 2059 10328
imp 10329 89
all 10330
imp 10331 89
* 1 10328
+ 10333 252
= 17 10334
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
imp 10332 10339
imp 10340 89
imp 10341 89
imp 10325 10342
imp 10343 89
imp 10344 89
imp 232 10345
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
= 1361 2027
imp 10354 89
imp 1360 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 499 10360
imp 10361 89
imp 506 10362
imp 10363 89
imp 10364 2114
imp 10353 10365
all 10366
all 10367
all 10368
+ 9081 1
= 10370 9388
imp 10371 89
all 10372
imp 10373 89
+ 9393 2191
= 17 10375
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
imp 10374 10380
imp 10381 89
imp 10382 89
imp 9385 10383
imp 10384 89
imp 10385 89
imp 232 10386
imp 10387 89
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
= 2238 0
imp 10395 10065
= 304 2089
imp 10397 89
all 10398
imp 10399 89
= 7 2060
imp 10401 89
all 10402
imp 10403 89
* 2089 2238
+ 10405 1
= 10406 1817
imp 10407 89
imp 10404 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10400 10413
imp 10414 89
imp 10396 10415
imp 10416 89
imp 10395 9444
* 2089 2127
+ 10419 1
= 10420 1946
imp 10421 89
imp 10404 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
imp 10400 10427
imp 10428 89
imp 10418 10429
imp 10430 89
imp 10395 2160
* 2089 2164
+ 10433 1
= 10434 1992
imp 10435 89
imp 10404 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10400 10441
imp 10442 89
imp 10432 10443
imp 10444 89
imp 10395 2187
* 2089 2161
+ 10447 1
= 10448 2027
imp 10449 89
imp 10404 10450
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
imp 10400 10455
imp 10456 89
imp 10446 10457
imp 10458 89
imp 10395 2219
* 2089 2203
+ 10461 1
= 10462 5197
imp 10463 89
imp 10404 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 10400 10469
imp 10470 89
imp 10460 10471
imp 10472 89
imp 10395 1615
* 2089 511
+ 10475 1
= 10476 2051
imp 10477 89
imp 10404 10478
imp 10479 89
imp 10480 89
all 10481
imp 10482 89
imp 10400 10483
imp 10484 89
imp 10474 10485
imp 10486 89
imp 10395 1440
* 2089 309
+ 10489 1
= 10490 2191
imp 10491 89
imp 10404 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
imp 10400 10497
imp 10498 89
imp 10488 10499
imp 10500 89
= 2127 2130
imp 1616 10502
= 7436 216
imp 10504 89
all 10505
imp 10506 89
+ 1627 2130
= 10508 2238
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
imp 10507 10513
imp 10514 89
imp 1622 10515
imp 10516 89
imp 10503 10517
imp 10518 89
= 127 2159
imp 1616 10520
= 2324 2164
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
imp 2323 10526
imp 10527 89
imp 1622 10528
imp 10529 89
imp 10521 10530
imp 10531 89
= 112 1721
imp 1616 10533
= 2342 2161
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
imp 2341 10539
imp 10540 89
imp 1622 10541
imp 10542 89
imp 10534 10543
imp 10544 89
= 17 1747
imp 1616 10546
= 1628 2203
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
imp 1626 10552
imp 10553 89
imp 1622 10554
imp 10555 89
imp 10547 10556
imp 10557 89
= 2127 51
imp 10559 1518
imp 10560 89
imp 10561 89
imp 9885 1522
imp 10563 89
imp 10564 89
imp 10565 1530
imp 10562 10566
imp 7780 10567
imp 2379 10568
imp 10558 10569
imp 10545 10570
imp 10532 10571
imp 9871 10572
imp 10519 10573
imp 10501 10574
imp 10487 10575
imp 10473 10576
imp 10459 10577
imp 10445 10578
imp 10431 10579
imp 10417 10580
imp 10394 10581
imp 10369 10582
imp 10318 10583
imp 10307 10584
imp 9955 10585
imp 10285 10586
all 10587
all 10588
all 10589
all 10590
v n37
= 1786 10592
imp 10593 89
imp 1784 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
imp 1780 10599
imp 10600 89
imp 1776 10601
imp 10602 89
= 1816 9603
imp 10604 89
imp 1784 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
imp 1780 10610
imp 10611 89
imp 1814 10612
imp 10613 89
imp 10614 1910
imp 10296 10615
imp 10603 10616
imp 1775 10617
all 10618
all 10619
all 10620
all 10621
all 10622
all 10623
all 10624
all 10625
= 1801 10592
imp 10627 89
imp 1784 10628
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
imp 1780 10633
imp 10634 89
imp 1799 10635
imp 10636 89
imp 10637 9944
imp 9932 10638
imp 1775 10639
all 10640
all 10641
all 10642
all 10643
all 10644
all 10645
all 10646
all 10647
imp 9966 9626
imp 9614 10649
imp 1775 10650
all 10651
all 10652
all 10653
all 10654
all 10655
all 10656
all 10657
all 10658
= 169 1934
imp 10660 89
all 10661
imp 10662 89
imp 10663 1741
all 10664
all 10665
s 1946
* 10667 5
s 10668
= 2059 10669
imp 10670 89
all 10671
imp 10672 89
* 1 10669
+ 10674 252
= 17 10675
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
imp 10673 10680
imp 10681 89
imp 10682 89
imp 10666 10683
imp 10684 89
imp 10685 89
imp 232 10686
imp 10687 89
imp 10688 89
all 10689
imp 10690 89
imp 10691 89
all 10692
imp 10693 89
= 1361 1992
imp 10695 89
imp 1360 10696
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
imp 499 10701
imp 10702 89
imp 506 10703
imp 10704 89
imp 10705 2114
imp 10694 10706
all 10707
all 10708
all 10709
+ 9386 1
= 10711 9680
imp 10712 89
all 10713
imp 10714 89
+ 9685 2051
= 17 10716
imp 10717 89
all 10718
imp 10719 89
imp 10720 89
imp 10715 10721
imp 10722 89
imp 10723 89
imp 9677 10724
imp 10725 89
imp 10726 89
imp 232 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
imp 10732 89
all 10733
imp 10734 89
= 2089 0
imp 10736 10395
= 304 2060
imp 10738 89
all 10739
imp 10740 89
= 7 2191
imp 10742 89
all 10743
imp 10744 89
* 2060 2089
+ 10746 1
= 10747 1934
imp 10748 89
imp 10745 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
imp 10741 10754
imp 10755 89
imp 10737 10756
imp 10757 89
imp 10736 9747
* 2060 2130
+ 10760 1
= 10761 1817
imp 10762 89
imp 10745 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 10741 10768
imp 10769 89
imp 10759 10770
imp 10771 89
imp 10736 7465
* 2060 2169
+ 10774 1
= 10775 1946
imp 10776 89
imp 10745 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 10741 10782
imp 10783 89
imp 10773 10784
imp 10785 89
imp 10736 2162
* 2060 2159
+ 10788 1
= 10789 1992
imp 10790 89
imp 10745 10791
imp 10792 89
imp 10793 89
all 10794
imp 10795 89
imp 10741 10796
imp 10797 89
imp 10787 10798
imp 10799 89
imp 10736 2204
* 2060 1721
+ 10802 1
= 10803 2027
imp 10804 89
imp 10745 10805
imp 10806 89
imp 10807 89
all 10808
imp 10809 89
imp 10741 10810
imp 10811 89
imp 10801 10812
imp 10813 89
imp 10736 2234
* 2060 1747
+ 10816 1
= 10817 5197
imp 10818 89
imp 10745 10819
imp 10820 89
imp 10821 89
all 10822
imp 10823 89
imp 10741 10824
imp 10825 89
imp 10815 10826
imp 10827 89
imp 10736 2264
* 2060 400
+ 10830 1
= 10831 2051
imp 10832 89
imp 10745 10833
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
imp 10741 10838
imp 10839 89
imp 10829 10840
imp 10841 89
= 2130 2238
imp 1616 10843
= 9419 216
imp 10845 89
all 10846
imp 10847 89
+ 1627 2238
= 10849 2089
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
imp 10848 10854
imp 10855 89
imp 1622 10856
imp 10857 89
imp 10844 10858
imp 10859 89
= 252 2127
imp 1616 10861
= 2306 2130
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
imp 2305 10867
imp 10868 89
imp 1622 10869
imp 10870 89
imp 10862 10871
imp 10872 89
imp 1616 5828
= 2324 2169
imp 10875 89
all 10876
imp 10877 89
imp 10878 89
imp 2323 10879
imp 10880 89
imp 1622 10881
imp 10882 89
imp 10874 10883
imp 10884 89
= 112 2161
imp 1616 10886
= 2342 2159
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
imp 2341 10892
imp 10893 89
imp 1622 10894
imp 10895 89
imp 10887 10896
imp 10897 89
= 17 2203
imp 1616 10899
= 1628 1721
imp 10901 89
all 10902
imp 10903 89
imp 10904 89
imp 1626 10905
imp 10906 89
imp 1622 10907
imp 10908 89
imp 10900 10909
imp 10910 89
imp 1616 4014
= 1645 1747
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
imp 1644 10917
imp 10918 89
imp 1622 10919
imp 10920 89
imp 10912 10921
imp 10922 89
= 2130 51
imp 10924 1518
imp 10925 89
imp 10926 89
imp 10927 1531
imp 2391 10928
imp 10923 10929
imp 10911 10930
imp 10898 10931
imp 10885 10932
imp 10873 10933
imp 10860 10934
imp 10842 10935
imp 10828 10936
imp 10814 10937
imp 10800 10938
imp 10786 10939
imp 10772 10940
imp 10758 10941
imp 10735 10942
imp 10710 10943
imp 10659 10944
imp 10648 10945
imp 10285 10946
imp 10626 10947
all 10948
all 10949
all 10950
all 10951
all 10952
v n38
= 1786 10954
imp 10955 89
imp 1784 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
imp 1780 10961
imp 10962 89
imp 1776 10963
imp 10964 89
= 1816 9921
imp 10966 89
imp 1784 10967
imp 10968 89
imp 10969 89
all 10970
imp 10971 89
imp 1780 10972
imp 10973 89
imp 1814 10974
imp 10975 89
imp 10976 1910
imp 10637 10977
imp 10965 10978
imp 1775 10979
all 10980
all 10981
all 10982
all 10983
all 10984
all 10985
all 10986
all 10987
= 1801 10954
imp 10989 89
imp 1784 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
imp 1780 10995
imp 10996 89
imp 1799 10997
imp 10998 89
imp 10999 10274
imp 10262 11000
imp 1775 11001
all 11002
all 11003
all 11004
all 11005
all 11006
all 11007
all 11008
all 11009
imp 10296 9944
imp 9932 11011
imp 1775 11012
all 11013
all 11014
all 11015
all 11016
all 11017
all 11018
all 11019
all 11020
= 169 1802
imp 11022 89
all 11023
imp 11024 89
imp 11025 1741
all 11026
all 11027
s 1817
* 11029 5
s 11030
= 2059 11031
imp 11032 89
all 11033
imp 11034 89
* 1 11031
+ 11036 252
= 17 11037
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
imp 11035 11042
imp 11043 89
imp 11044 89
imp 11028 11045
imp 11046 89
imp 11047 89
imp 232 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
all 11054
imp 11055 89
= 1361 1946
imp 11057 89
imp 1360 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
imp 499 11063
imp 11064 89
imp 506 11065
imp 11066 89
imp 11067 2114
imp 11056 11068
all 11069
all 11070
all 11071
+ 9678 1
= 11073 9998
imp 11074 89
all 11075
imp 11076 89
+ 10003 5197
= 17 11078
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
imp 11077 11083
imp 11084 89
imp 11085 89
imp 9995 11086
imp 11087 89
imp 11088 89
imp 232 11089
imp 11090 89
imp 11091 89
all 11092
imp 11093 89
imp 11094 89
all 11095
imp 11096 89
= 2060 0
imp 11098 10736
= 304 2191
imp 11100 89
all 11101
imp 11102 89
= 7 2051
imp 11104 89
all 11105
imp 11106 89
* 2191 2060
+ 11108 1
= 11109 1802
imp 11110 89
imp 11107 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
imp 11103 11116
imp 11117 89
imp 11099 11118
imp 11119 89
imp 11098 10065
* 2191 2238
+ 11122 1
= 11123 1934
imp 11124 89
imp 11107 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
imp 11103 11130
imp 11131 89
imp 11121 11132
imp 11133 89
imp 11098 9444
* 2191 2127
+ 11136 1
= 11137 1817
imp 11138 89
imp 11107 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
imp 11103 11144
imp 11145 89
imp 11135 11146
imp 11147 89
imp 11098 2160
* 2191 2164
+ 11150 1
= 11151 1946
imp 11152 89
imp 11107 11153
imp 11154 89
imp 11155 89
all 11156
imp 11157 89
imp 11103 11158
imp 11159 89
imp 11149 11160
imp 11161 89
imp 11098 2187
* 2191 2161
+ 11164 1
= 11165 1992
imp 11166 89
imp 11107 11167
imp 11168 89
imp 11169 89
all 11170
imp 11171 89
imp 11103 11172
imp 11173 89
imp 11163 11174
imp 11175 89
imp 11098 2219
* 2191 2203
+ 11178 1
= 11179 2027
imp 11180 89
imp 11107 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
imp 11103 11186
imp 11187 89
imp 11177 11188
imp 11189 89
imp 11098 1615
* 2191 511
+ 11192 1
= 11193 5197
imp 11194 89
imp 11107 11195
imp 11196 89
imp 11197 89
all 11198
imp 11199 89
imp 11103 11200
imp 11201 89
imp 11191 11202
imp 11203 89
= 395 2089
imp 1616 11205
= 2287 2060
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
imp 2286 11211
imp 11212 89
imp 1622 11213
imp 11214 89
imp 11206 11215
imp 11216 89
= 252 2130
imp 1616 11218
= 2306 2238
imp 11220 89
all 11221
imp 11222 89
imp 11223 89
imp 2305 11224
imp 11225 89
imp 1622 11226
imp 11227 89
imp 11219 11228
imp 11229 89
imp 1616 5823
= 2324 2127
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
imp 2323 11236
imp 11237 89
imp 1622 11238
imp 11239 89
imp 11231 11240
imp 11241 89
= 112 2159
imp 1616 11243
= 2342 2164
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
imp 2341 11249
imp 11250 89
imp 1622 11251
imp 11252 89
imp 11244 11253
imp 11254 89
= 17 1721
imp 1616 11256
= 1628 2161
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
imp 1626 11262
imp 11263 89
imp 1622 11264
imp 11265 89
imp 11257 11266
imp 11267 89
= 5 1747
imp 1616 11269
= 1645 2203
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
imp 1644 11275
imp 11276 89
imp 1622 11277
imp 11278 89
imp 11270 11279
imp 11280 89
imp 7863 1532
imp 11281 11282
imp 11268 11283
imp 11255 11284
imp 11242 11285
imp 11230 11286
imp 11217 11287
imp 11204 11288
imp 11190 11289
imp 11176 11290
imp 11162 11291
imp 11148 11292
imp 11134 11293
imp 11120 11294
imp 11097 11295
imp 11072 11296
imp 11021 11297
imp 11010 11298
imp 10626 11299
imp 10988 11300
all 11301
all 11302
all 11303
all 11304
all 11305
all 11306
v n39
= 1786 11308
imp 11309 89
imp 1784 11310
imp 11311 89
imp 11312 89
all 11313
imp 11314 89
imp 1780 11315
imp 11316 89
imp 1776 11317
imp 11318 89
= 1816 10251
imp 11320 89
imp 1784 11321
imp 11322 89
imp 11323 89
all 11324
imp 11325 89
imp 1780 11326
imp 11327 89
imp 1814 11328
imp 11329 89
imp 11330 1910
imp 10999 11331
imp 11319 11332
imp 1775 11333
all 11334
all 11335
all 11336
all 11337
all 11338
all 11339
all 11340
all 11341
= 1801 11308
imp 11343 89
imp 1784 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
imp 1780 11349
imp 11350 89
imp 1799 11351
imp 11352 89
imp 11353 10615
imp 10603 11354
imp 1775 11355
all 11356
all 11357
all 11358
all 11359
all 11360
all 11361
all 11362
all 11363
imp 10637 10274
imp 10262 11365
imp 1775 11366
all 11367
all 11368
all 11369
all 11370
all 11371
all 11372
all 11373
all 11374
= 169 1787
imp 11376 89
all 11377
imp 11378 89
imp 11379 1741
all 11380
all 11381
s 1934
* 11383 5
s 11384
= 2059 11385
imp 11386 89
all 11387
imp 11388 89
* 1 11385
+ 11390 252
= 17 11391
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
imp 11389 11396
imp 11397 89
imp 11398 89
imp 11382 11399
imp 11400 89
imp 11401 89
imp 232 11402
imp 11403 89
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
= 1361 1817
imp 11411 89
imp 1360 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
imp 499 11417
imp 11418 89
imp 506 11419
imp 11420 89
imp 11421 2114
imp 11410 11422
all 11423
all 11424
all 11425
+ 9996 1
= 11427 10328
imp 11428 89
all 11429
imp 11430 89
+ 10333 2027
= 17 11432
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
imp 11431 11437
imp 11438 89
imp 11439 89
imp 10325 11440
imp 11441 89
imp 11442 89
imp 232 11443
imp 11444 89
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
all 11449
imp 11450 89
= 2191 0
imp 11452 11098
= 304 2051
imp 11454 89
all 11455
imp 11456 89
= 7 5197
imp 11458 89
all 11459
imp 11460 89
* 2051 2191
+ 11462 1
= 11463 1787
imp 11464 89
imp 11461 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
imp 11457 11470
imp 11471 89
imp 11453 11472
imp 11473 89
imp 11452 10395
* 2051 2089
+ 11476 1
= 11477 1802
imp 11478 89
imp 11461 11479
imp 11480 89
imp 11481 89
all 11482
imp 11483 89
imp 11457 11484
imp 11485 89
imp 11475 11486
imp 11487 89
imp 11452 9747
* 2051 2130
+ 11490 1
= 11491 1934
imp 11492 89
imp 11461 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 11457 11498
imp 11499 89
imp 11489 11500
imp 11501 89
imp 11452 7465
* 2051 2169
+ 11504 1
= 11505 1817
imp 11506 89
imp 11461 11507
imp 11508 89
imp 11509 89
all 11510
imp 11511 89
imp 11457 11512
imp 11513 89
imp 11503 11514
imp 11515 89
imp 11452 2162
* 2051 2159
+ 11518 1
= 11519 1946
imp 11520 89
imp 11461 11521
imp 11522 89
imp 11523 89
all 11524
imp 11525 89
imp 11457 11526
imp 11527 89
imp 11517 11528
imp 11529 89
imp 11452 2204
* 2051 1721
+ 11532 1
= 11533 1992
imp 11534 89
imp 11461 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
imp 11457 11540
imp 11541 89
imp 11531 11542
imp 11543 89
imp 11452 2264
* 2051 400
+ 11546 1
= 11547 2027
imp 11548 89
imp 11461 11549
imp 11550 89
imp 11551 89
all 11552
imp 11553 89
imp 11457 11554
imp 11555 89
imp 11545 11556
imp 11557 89
= 395 2060
imp 1616 11559
= 2287 2191
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
imp 2286 11565
imp 11566 89
imp 1622 11567
imp 11568 89
imp 11560 11569
imp 11570 89
= 252 2238
imp 1616 11572
= 2306 2089
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
imp 2305 11578
imp 11579 89
imp 1622 11580
imp 11581 89
imp 11573 11582
imp 11583 89
imp 1616 5818
= 2324 2130
imp 11586 89
all 11587
imp 11588 89
imp 11589 89
imp 2323 11590
imp 11591 89
imp 1622 11592
imp 11593 89
imp 11585 11594
imp 11595 89
= 112 2164
imp 1616 11597
= 2342 2169
imp 11599 89
all 11600
imp 11601 89
imp 11602 89
imp 2341 11603
imp 11604 89
imp 1622 11605
imp 11606 89
imp 11598 11607
imp 11608 89
= 17 2161
imp 1616 11610
= 1628 2159
imp 11612 89
all 11613
imp 11614 89
imp 11615 89
imp 1626 11616
imp 11617 89
imp 1622 11618
imp 11619 89
imp 11611 11620
imp 11621 89
= 5 2203
imp 1616 11623
= 1645 1721
imp 11625 89
all 11626
imp 11627 89
imp 11628 89
imp 1644 11629
imp 11630 89
imp 1622 11631
imp 11632 89
imp 11624 11633
imp 11634 89
imp 11635 2392
imp 11622 11636
imp 11609 11637
imp 11596 11638
imp 11584 11639
imp 11571 11640
imp 11558 11641
imp 11544 11642
imp 11530 11643
imp 11516 11644
imp 11502 11645
imp 11488 11646
imp 11474 11647
imp 11451 11648
imp 11426 11649
imp 11375 11650
imp 11364 11651
imp 10988 11652
imp 11342 11653
all 11654
all 11655
all 11656
all 11657
all 11658
all 11659
all 11660
v n40
= 1786 11662
imp 11663 89
imp 1784 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
imp 1780 11669
imp 11670 89
imp 1776 11671
imp 11672 89
= 1816 10592
imp 11674 89
imp 1784 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 1780 11680
imp 11681 89
imp 1814 11682
imp 11683 89
imp 11684 1910
imp 11353 11685
imp 11673 11686
imp 1775 11687
all 11688
all 11689
all 11690
all 11691
all 11692
all 11693
all 11694
all 11695
= 1801 11662
imp 11697 89
imp 1784 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
imp 1780 11703
imp 11704 89
imp 1799 11705
imp 11706 89
imp 11707 10977
imp 10965 11708
imp 1775 11709
all 11710
all 11711
all 11712
all 11713
all 11714
all 11715
all 11716
all 11717
imp 10999 10615
imp 10603 11719
imp 1775 11720
all 11721
all 11722
all 11723
all 11724
all 11725
all 11726
all 11727
all 11728
= 169 9006
imp 11730 89
all 11731
imp 11732 89
imp 11733 1741
all 11734
all 11735
s 1802
* 11737 5
s 11738
= 2059 11739
imp 11740 89
all 11741
imp 11742 89
* 1 11739
+ 11744 252
= 17 11745
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
imp 11743 11750
imp 11751 89
imp 11752 89
imp 11736 11753
imp 11754 89
imp 11755 89
imp 232 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
imp 11761 89
all 11762
imp 11763 89
= 1361 1934
imp 11765 89
imp 1360 11766
imp 11767 89
imp 11768 89
all 11769
imp 11770 89
imp 499 11771
imp 11772 89
imp 506 11773
imp 11774 89
imp 11775 2114
imp 11764 11776
all 11777
all 11778
all 11779
+ 10326 1
= 11781 10669
imp 11782 89
all 11783
imp 11784 89
+ 10674 1992
= 17 11786
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
imp 11785 11791
imp 11792 89
imp 11793 89
imp 10666 11794
imp 11795 89
imp 11796 89
imp 232 11797
imp 11798 89
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
= 2051 0
imp 11806 11452
= 304 5197
imp 11808 89
all 11809
imp 11810 89
= 7 2027
imp 11812 89
all 11813
imp 11814 89
* 5197 2051
+ 11816 1
= 11817 9006
imp 11818 89
imp 11815 11819
imp 11820 89
imp 11821 89
all 11822
imp 11823 89
imp 11811 11824
imp 11825 89
imp 11807 11826
imp 11827 89
imp 11806 10736
* 5197 2060
+ 11830 1
= 11831 1787
imp 11832 89
imp 11815 11833
imp 11834 89
imp 11835 89
all 11836
imp 11837 89
imp 11811 11838
imp 11839 89
imp 11829 11840
imp 11841 89
imp 11806 10065
* 5197 2238
+ 11844 1
= 11845 1802
imp 11846 89
imp 11815 11847
imp 11848 89
imp 11849 89
all 11850
imp 11851 89
imp 11811 11852
imp 11853 89
imp 11843 11854
imp 11855 89
imp 11806 9444
* 5197 2127
+ 11858 1
= 11859 1934
imp 11860 89
imp 11815 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
imp 11811 11866
imp 11867 89
imp 11857 11868
imp 11869 89
imp 11806 2160
* 5197 2164
+ 11872 1
= 11873 1817
imp 11874 89
imp 11815 11875
imp 11876 89
imp 11877 89
all 11878
imp 11879 89
imp 11811 11880
imp 11881 89
imp 11871 11882
imp 11883 89
imp 11806 1615
* 5197 511
+ 11886 1
= 11887 1946
imp 11888 89
imp 11815 11889
imp 11890 89
imp 11891 89
all 11892
imp 11893 89
imp 11811 11894
imp 11895 89
imp 11885 11896
imp 11897 89
imp 11806 2264
* 5197 400
+ 11900 1
= 11901 1992
imp 11902 89
imp 11815 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
imp 11811 11908
imp 11909 89
imp 11899 11910
imp 11911 89
= 395 2191
imp 1616 11913
= 2287 2051
imp 11915 89
all 11916
imp 11917 89
imp 11918 89
imp 2286 11919
imp 11920 89
imp 1622 11921
imp 11922 89
imp 11914 11923
imp 11924 89
= 252 2089
imp 1616 11926
= 2306 2060
imp 11928 89
all 11929
imp 11930 89
imp 11931 89
imp 2305 11932
imp 11933 89
imp 1622 11934
imp 11935 89
imp 11927 11936
imp 11937 89
imp 1616 5813
= 2324 2238
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
imp 2323 11944
imp 11945 89
imp 1622 11946
imp 11947 89
imp 11939 11948
imp 11949 89
= 112 2169
imp 1616 11951
= 2342 2127
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
imp 2341 11957
imp 11958 89
imp 1622 11959
imp 11960 89
imp 11952 11961
imp 11962 89
= 17 2159
imp 1616 11964
= 1628 2164
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
imp 1626 11970
imp 11971 89
imp 1622 11972
imp 11973 89
imp 11965 11974
imp 11975 89
imp 11976 2393
imp 11963 11977
imp 11950 11978
imp 11938 11979
imp 11925 11980
imp 11912 11981
imp 11898 11982
imp 11884 11983
imp 11870 11984
imp 11856 11985
imp 11842 11986
imp 11828 11987
imp 11805 11988
imp 11780 11989
imp 11729 11990
imp 11718 11991
imp 11342 11992
imp 11696 11993
all 11994
all 11995
all 11996
all 11997
all 11998
all 11999
all 12000
all 12001
v n41
= 1786 12003
imp 12004 89
imp 1784 12005
imp 12006 89
imp 12007 89
all 12008
imp 12009 89
imp 1780 12010
imp 12011 89
imp 1776 12012
imp 12013 89
= 1816 10954
imp 12015 89
imp 1784 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
imp 1780 12021
imp 12022 89
imp 1814 12023
imp 12024 89
imp 12025 1910
imp 11707 12026
imp 12014 12027
imp 1775 12028
all 12029
all 12030
all 12031
all 12032
all 12033
all 12034
all 12035
all 12036
= 1801 12003
imp 12038 89
imp 1784 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
imp 1780 12044
imp 12045 89
imp 1799 12046
imp 12047 89
imp 12048 11331
imp 11319 12049
imp 1775 12050
all 12051
all 12052
all 12053
all 12054
all 12055
all 12056
all 12057
all 12058
imp 11353 10977
imp 10965 12060
imp 1775 12061
all 12062
all 12063
all 12064
all 12065
all 12066
all 12067
all 12068
all 12069
= 169 9311
imp 12071 89
all 12072
imp 12073 89
imp 12074 1741
all 12075
all 12076
s 1787
* 12078 5
s 12079
= 2059 12080
imp 12081 89
all 12082
imp 12083 89
* 1 12080
+ 12085 252
= 17 12086
imp 12087 89
all 12088
imp 12089 89
imp 12090 89
imp 12084 12091
imp 12092 89
imp 12093 89
imp 12077 12094
imp 12095 89
imp 12096 89
imp 232 12097
imp 12098 89
imp 12099 89
all 12100
imp 12101 89
imp 12102 89
all 12103
imp 12104 89
= 1361 1802
imp 12106 89
imp 1360 12107
imp 12108 89
imp 12109 89
all 12110
imp 12111 89
imp 499 12112
imp 12113 89
imp 506 12114
imp 12115 89
imp 12116 2114
imp 12105 12117
all 12118
all 12119
all 12120
+ 10667 1
= 12122 11031
imp 12123 89
all 12124
imp 12125 89
+ 11036 1946
= 17 12127
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
imp 12126 12132
imp 12133 89
imp 12134 89
imp 11028 12135
imp 12136 89
imp 12137 89
imp 232 12138
imp 12139 89
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
all 12144
imp 12145 89
= 5197 0
imp 12147 11806
= 304 2027
imp 12149 89
all 12150
imp 12151 89
= 7 1992
imp 12153 89
all 12154
imp 12155 89
* 2027 5197
+ 12157 1
= 12158 9311
imp 12159 89
imp 12156 12160
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
imp 12152 12165
imp 12166 89
imp 12148 12167
imp 12168 89
imp 12147 11098
* 2027 2191
+ 12171 1
= 12172 9006
imp 12173 89
imp 12156 12174
imp 12175 89
imp 12176 89
all 12177
imp 12178 89
imp 12152 12179
imp 12180 89
imp 12170 12181
imp 12182 89
imp 12147 10395
* 2027 2089
+ 12185 1
= 12186 1787
imp 12187 89
imp 12156 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
imp 12152 12193
imp 12194 89
imp 12184 12195
imp 12196 89
imp 12147 9747
* 2027 2130
+ 12199 1
= 12200 1802
imp 12201 89
imp 12156 12202
imp 12203 89
imp 12204 89
all 12205
imp 12206 89
imp 12152 12207
imp 12208 89
imp 12198 12209
imp 12210 89
imp 12147 2234
* 2027 1747
+ 12213 1
= 12214 1934
imp 12215 89
imp 12156 12216
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
imp 12152 12221
imp 12222 89
imp 12212 12223
imp 12224 89
imp 12147 1615
* 2027 511
+ 12227 1
= 12228 1817
imp 12229 89
imp 12156 12230
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
imp 12152 12235
imp 12236 89
imp 12226 12237
imp 12238 89
imp 12147 2264
* 2027 400
+ 12241 1
= 12242 1946
imp 12243 89
imp 12156 12244
imp 12245 89
imp 12246 89
all 12247
imp 12248 89
imp 12152 12249
imp 12250 89
imp 12240 12251
imp 12252 89
= 395 2051
imp 1616 12254
= 2287 5197
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
imp 2286 12260
imp 12261 89
imp 1622 12262
imp 12263 89
imp 12255 12264
imp 12265 89
= 252 2060
imp 1616 12267
= 2306 2191
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
imp 2305 12273
imp 12274 89
imp 1622 12275
imp 12276 89
imp 12268 12277
imp 12278 89
= 127 2238
imp 1616 12280
= 2324 2089
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
imp 2323 12286
imp 12287 89
imp 1622 12288
imp 12289 89
imp 12281 12290
imp 12291 89
= 112 2127
imp 1616 12293
= 2342 2130
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
imp 2341 12299
imp 12300 89
imp 1622 12301
imp 12302 89
imp 12294 12303
imp 12304 89
imp 12305 2394
imp 12292 12306
imp 12279 12307
imp 12266 12308
imp 12253 12309
imp 12239 12310
imp 12225 12311
imp 12211 12312
imp 12197 12313
imp 12183 12314
imp 12169 12315
imp 12146 12316
imp 12121 12317
imp 12070 12318
imp 12059 12319
imp 11696 12320
imp 12037 12321
all 12322
all 12323
all 12324
all 12325
all 12326
all 12327
all 12328
all 12329
all 12330
v n42
= 1786 12332
imp 12333 89
imp 1784 12334
imp 12335 89
imp 12336 89
all 12337
imp 12338 89
imp 1780 12339
imp 12340 89
imp 1776 12341
imp 12342 89
= 1816 11308
imp 12344 89
imp 1784 12345
imp 12346 89
imp 12347 89
all 12348
imp 12349 89
imp 1780 12350
imp 12351 89
imp 1814 12352
imp 12353 89
imp 12354 1910
imp 12048 12355
imp 12343 12356
imp 1775 12357
all 12358
all 12359
all 12360
all 12361
all 12362
all 12363
all 12364
all 12365
= 1801 12332
imp 12367 89
imp 1784 12368
imp 12369 89
imp 12370 89
all 12371
imp 12372 89
imp 1780 12373
imp 12374 89
imp 1799 12375
imp 12376 89
imp 12377 11685
imp 11673 12378
imp 1775 12379
all 12380
all 12381
all 12382
all 12383
all 12384
all 12385
all 12386
all 12387
imp 11707 11331
imp 11319 12389
imp 1775 12390
all 12391
all 12392
all 12393
all 12394
all 12395
all 12396
all 12397
all 12398
= 169 9603
imp 12400 89
all 12401
imp 12402 89
imp 12403 1741
all 12404
all 12405
s 9006
* 12407 5
s 12408
= 2059 12409
imp 12410 89
all 12411
imp 12412 89
* 1 12409
+ 12414 252
= 17 12415
imp 12416 89
all 12417
imp 12418 89
imp 12419 89
imp 12413 12420
imp 12421 89
imp 12422 89
imp 12406 12423
imp 12424 89
imp 12425 89
imp 232 12426
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
= 1361 1787
imp 12435 89
imp 1360 12436
imp 12437 89
imp 12438 89
all 12439
imp 12440 89
imp 499 12441
imp 12442 89
imp 506 12443
imp 12444 89
imp 12445 2114
imp 12434 12446
all 12447
all 12448
all 12449
+ 11029 1
= 12451 11385
imp 12452 89
all 12453
imp 12454 89
+ 11390 1817
= 17 12456
imp 12457 89
all 12458
imp 12459 89
imp 12460 89
imp 12455 12461
imp 12462 89
imp 12463 89
imp 11382 12464
imp 12465 89
imp 12466 89
imp 232 12467
imp 12468 89
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
all 12473
imp 12474 89
= 2027 0
imp 12476 12147
= 304 1992
imp 12478 89
all 12479
imp 12480 89
= 7 1946
imp 12482 89
all 12483
imp 12484 89
* 1992 2027
+ 12486 1
= 12487 9603
imp 12488 89
imp 12485 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
imp 12481 12494
imp 12495 89
imp 12477 12496
imp 12497 89
imp 12476 11452
* 1992 2051
+ 12500 1
= 12501 9311
imp 12502 89
imp 12485 12503
imp 12504 89
imp 12505 89
all 12506
imp 12507 89
imp 12481 12508
imp 12509 89
imp 12499 12510
imp 12511 89
imp 12476 10736
* 1992 2060
+ 12514 1
= 12515 9006
imp 12516 89
imp 12485 12517
imp 12518 89
imp 12519 89
all 12520
imp 12521 89
imp 12481 12522
imp 12523 89
imp 12513 12524
imp 12525 89
imp 12476 2219
* 1992 2203
+ 12528 1
= 12529 1787
imp 12530 89
imp 12485 12531
imp 12532 89
imp 12533 89
all 12534
imp 12535 89
imp 12481 12536
imp 12537 89
imp 12527 12538
imp 12539 89
imp 12476 2234
* 1992 1747
+ 12542 1
= 12543 1802
imp 12544 89
imp 12485 12545
imp 12546 89
imp 12547 89
all 12548
imp 12549 89
imp 12481 12550
imp 12551 89
imp 12541 12552
imp 12553 89
imp 12476 1615
* 1992 511
+ 12556 1
= 12557 1934
imp 12558 89
imp 12485 12559
imp 12560 89
imp 12561 89
all 12562
imp 12563 89
imp 12481 12564
imp 12565 89
imp 12555 12566
imp 12567 89
imp 12476 2264
* 1992 400
+ 12570 1
= 12571 1817
imp 12572 89
imp 12485 12573
imp 12574 89
imp 12575 89
all 12576
imp 12577 89
imp 12481 12578
imp 12579 89
imp 12569 12580
imp 12581 89
= 395 5197
imp 1616 12583
= 2287 2027
imp 12585 89
all 12586
imp 12587 89
imp 12588 89
imp 2286 12589
imp 12590 89
imp 1622 12591
imp 12592 89
imp 12584 12593
imp 12594 89
= 252 2191
imp 1616 12596
= 2306 2051
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
imp 2305 12602
imp 12603 89
imp 1622 12604
imp 12605 89
imp 12597 12606
imp 12607 89
= 127 2089
imp 1616 12609
= 2324 2060
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
imp 2323 12615
imp 12616 89
imp 1622 12617
imp 12618 89
imp 12610 12619
imp 12620 89
imp 12621 2395
imp 12608 12622
imp 12595 12623
imp 12582 12624
imp 12568 12625
imp 12554 12626
imp 12540 12627
imp 12526 12628
imp 12512 12629
imp 12498 12630
imp 12475 12631
imp 12450 12632
imp 12399 12633
imp 12388 12634
imp 12037 12635
imp 12366 12636
all 12637
all 12638
all 12639
all 12640
all 12641
all 12642
all 12643
all 12644
all 12645
all 12646
v n43
= 1786 12648
imp 12649 89
imp 1784 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 1780 12655
imp 12656 89
imp 1776 12657
imp 12658 89
= 1816 11662
imp 12660 89
imp 1784 12661
imp 12662 89
imp 12663 89
all 12664
imp 12665 89
imp 1780 12666
imp 12667 89
imp 1814 12668
imp 12669 89
imp 12670 1910
imp 12377 12671
imp 12659 12672
imp 1775 12673
all 12674
all 12675
all 12676
all 12677
all 12678
all 12679
all 12680
all 12681
= 1801 12648
imp 12683 89
imp 1784 12684
imp 12685 89
imp 12686 89
all 12687
imp 12688 89
imp 1780 12689
imp 12690 89
imp 1799 12691
imp 12692 89
imp 12693 12026
imp 12014 12694
imp 1775 12695
all 12696
all 12697
all 12698
all 12699
all 12700
all 12701
all 12702
all 12703
imp 12048 11685
imp 11673 12705
imp 1775 12706
all 12707
all 12708
all 12709
all 12710
all 12711
all 12712
all 12713
all 12714
= 169 9921
imp 12716 89
all 12717
imp 12718 89
imp 12719 1741
all 12720
all 12721
s 9311
* 12723 5
s 12724
= 2059 12725
imp 12726 89
all 12727
imp 12728 89
* 1 12725
+ 12730 252
= 17 12731
imp 12732 89
all 12733
imp 12734 89
imp 12735 89
imp 12729 12736
imp 12737 89
imp 12738 89
imp 12722 12739
imp 12740 89
imp 12741 89
imp 232 12742
imp 12743 89
imp 12744 89
all 12745
imp 12746 89
imp 12747 89
all 12748
imp 12749 89
= 1361 9006
imp 12751 89
imp 1360 12752
imp 12753 89
imp 12754 89
all 12755
imp 12756 89
imp 499 12757
imp 12758 89
imp 506 12759
imp 12760 89
imp 12761 2114
imp 12750 12762
all 12763
all 12764
all 12765
+ 11383 1
= 12767 11739
imp 12768 89
all 12769
imp 12770 89
+ 11744 1934
= 17 12772
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
imp 12771 12777
imp 12778 89
imp 12779 89
imp 11736 12780
imp 12781 89
imp 12782 89
imp 232 12783
imp 12784 89
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
all 12789
imp 12790 89
= 1992 0
imp 12792 12476
= 304 1946
imp 12794 89
all 12795
imp 12796 89
= 7 1817
imp 12798 89
all 12799
imp 12800 89
* 1946 1992
+ 12802 1
= 12803 9921
imp 12804 89
imp 12801 12805
imp 12806 89
imp 12807 89
all 12808
imp 12809 89
imp 12797 12810
imp 12811 89
imp 12793 12812
imp 12813 89
imp 12792 11806
* 1946 5197
+ 12816 1
= 12817 9603
imp 12818 89
imp 12801 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
imp 12797 12824
imp 12825 89
imp 12815 12826
imp 12827 89
imp 12792 2204
* 1946 1721
+ 12830 1
= 12831 9311
imp 12832 89
imp 12801 12833
imp 12834 89
imp 12835 89
all 12836
imp 12837 89
imp 12797 12838
imp 12839 89
imp 12829 12840
imp 12841 89
imp 12792 2219
* 1946 2203
+ 12844 1
= 12845 9006
imp 12846 89
imp 12801 12847
imp 12848 89
imp 12849 89
all 12850
imp 12851 89
imp 12797 12852
imp 12853 89
imp 12843 12854
imp 12855 89
imp 12792 2234
* 1946 1747
+ 12858 1
= 12859 1787
imp 12860 89
imp 12801 12861
imp 12862 89
imp 12863 89
all 12864
imp 12865 89
imp 12797 12866
imp 12867 89
imp 12857 12868
imp 12869 89
imp 12792 1615
* 1946 511
+ 12872 1
= 12873 1802
imp 12874 89
imp 12801 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
imp 12797 12880
imp 12881 89
imp 12871 12882
imp 12883 89
imp 12792 2264
* 1946 400
+ 12886 1
= 12887 1934
imp 12888 89
imp 12801 12889
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
imp 12797 12894
imp 12895 89
imp 12885 12896
imp 12897 89
= 395 2027
imp 1616 12899
= 2287 1992
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
imp 2286 12905
imp 12906 89
imp 1622 12907
imp 12908 89
imp 12900 12909
imp 12910 89
= 252 2051
imp 1616 12912
= 2306 5197
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
imp 2305 12918
imp 12919 89
imp 1622 12920
imp 12921 89
imp 12913 12922
imp 12923 89
imp 12924 2396
imp 12911 12925
imp 12898 12926
imp 12884 12927
imp 12870 12928
imp 12856 12929
imp 12842 12930
imp 12828 12931
imp 12814 12932
imp 12791 12933
imp 12766 12934
imp 12715 12935
imp 12704 12936
imp 12366 12937
imp 12682 12938
all 12939
all 12940
all 12941
all 12942
all 12943
all 12944
all 12945
all 12946
all 12947
all 12948
all 12949
v n44
= 1786 12951
imp 12952 89
imp 1784 12953
imp 12954 89
imp 12955 89
all 12956
imp 12957 89
imp 1780 12958
imp 12959 89
imp 1776 12960
imp 12961 89
= 1816 12003
imp 12963 89
imp 1784 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 1780 12969
imp 12970 89
imp 1814 12971
imp 12972 89
imp 12973 1910
imp 12693 12974
imp 12962 12975
imp 1775 12976
all 12977
all 12978
all 12979
all 12980
all 12981
all 12982
all 12983
all 12984
= 1801 12951
imp 12986 89
imp 1784 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 1780 12992
imp 12993 89
imp 1799 12994
imp 12995 89
imp 12996 12355
imp 12343 12997
imp 1775 12998
all 12999
all 13000
all 13001
all 13002
all 13003
all 13004
all 13005
all 13006
imp 12377 12026
imp 12014 13008
imp 1775 13009
all 13010
all 13011
all 13012
all 13013
all 13014
all 13015
all 13016
all 13017
= 169 10251
imp 13019 89
all 13020
imp 13021 89
imp 13022 1741
all 13023
all 13024
s 9603
* 13026 5
s 13027
= 2059 13028
imp 13029 89
all 13030
imp 13031 89
* 1 13028
+ 13033 252
= 17 13034
imp 13035 89
all 13036
imp 13037 89
imp 13038 89
imp 13032 13039
imp 13040 89
imp 13041 89
imp 13025 13042
imp 13043 89
imp 13044 89
imp 232 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
= 1361 9311
imp 13054 89
imp 1360 13055
imp 13056 89
imp 13057 89
all 13058
imp 13059 89
imp 499 13060
imp 13061 89
imp 506 13062
imp 13063 89
imp 13064 2114
imp 13053 13065
all 13066
all 13067
all 13068
+ 11737 1
= 13070 12080
imp 13071 89
all 13072
imp 13073 89
+ 12085 1802
= 17 13075
imp 13076 89
all 13077
imp 13078 89
imp 13079 89
imp 13074 13080
imp 13081 89
imp 13082 89
imp 12077 13083
imp 13084 89
imp 13085 89
imp 232 13086
imp 13087 89
imp 13088 89
all 13089
imp 13090 89
imp 13091 89
all 13092
imp 13093 89
= 1946 0
imp 13095 12792
= 304 1817
imp 13097 89
all 13098
imp 13099 89
= 7 1934
imp 13101 89
all 13102
imp 13103 89
* 1817 1946
+ 13105 1
= 13106 10251
imp 13107 89
imp 13104 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
imp 13100 13113
imp 13114 89
imp 13096 13115
imp 13116 89
imp 13095 2187
* 1817 2161
+ 13119 1
= 13120 9921
imp 13121 89
imp 13104 13122
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
imp 13100 13127
imp 13128 89
imp 13118 13129
imp 13130 89
imp 13095 2204
* 1817 1721
+ 13133 1
= 13134 9603
imp 13135 89
imp 13104 13136
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
imp 13100 13141
imp 13142 89
imp 13132 13143
imp 13144 89
imp 13095 2219
* 1817 2203
+ 13147 1
= 13148 9311
imp 13149 89
imp 13104 13150
imp 13151 89
imp 13152 89
all 13153
imp 13154 89
imp 13100 13155
imp 13156 89
imp 13146 13157
imp 13158 89
imp 13095 2234
* 1817 1747
+ 13161 1
= 13162 9006
imp 13163 89
imp 13104 13164
imp 13165 89
imp 13166 89
all 13167
imp 13168 89
imp 13100 13169
imp 13170 89
imp 13160 13171
imp 13172 89
imp 13095 1615
* 1817 511
+ 13175 1
= 13176 1787
imp 13177 89
imp 13104 13178
imp 13179 89
imp 13180 89
all 13181
imp 13182 89
imp 13100 13183
imp 13184 89
imp 13174 13185
imp 13186 89
imp 13095 2264
* 1817 400
+ 13189 1
= 13190 1802
imp 13191 89
imp 13104 13192
imp 13193 89
imp 13194 89
all 13195
imp 13196 89
imp 13100 13197
imp 13198 89
imp 13188 13199
imp 13200 89
= 395 1992
imp 1616 13202
= 2287 1946
imp 13204 89
all 13205
imp 13206 89
imp 13207 89
imp 2286 13208
imp 13209 89
imp 1622 13210
imp 13211 89
imp 13203 13212
imp 13213 89
imp 13214 2397
imp 13201 13215
imp 13187 13216
imp 13173 13217
imp 13159 13218
imp 13145 13219
imp 13131 13220
imp 13117 13221
imp 13094 13222
imp 13069 13223
imp 13018 13224
imp 13007 13225
imp 12682 13226
imp 12985 13227
all 13228
all 13229
all 13230
all 13231
all 13232
all 13233
all 13234
all 13235
all 13236
all 13237
all 13238
all 13239
v n45
= 1786 13241
imp 13242 89
imp 1784 13243
imp 13244 89
imp 13245 89
all 13246
imp 13247 89
imp 1780 13248
imp 13249 89
imp 1776 13250
imp 13251 89
= 1816 12332
imp 13253 89
imp 1784 13254
imp 13255 89
imp 13256 89
all 13257
imp 13258 89
imp 1780 13259
imp 13260 89
imp 1814 13261
imp 13262 89
imp 13263 1910
imp 12996 13264
imp 13252 13265
imp 1775 13266
all 13267
all 13268
all 13269
all 13270
all 13271
all 13272
all 13273
all 13274
= 1801 13241
imp 13276 89
imp 1784 13277
imp 13278 89
imp 13279 89
all 13280
imp 13281 89
imp 1780 13282
imp 13283 89
imp 1799 13284
imp 13285 89
imp 13286 12671
imp 12659 13287
imp 1775 13288
all 13289
all 13290
all 13291
all 13292
all 13293
all 13294
all 13295
all 13296
imp 12693 12355
imp 12343 13298
imp 1775 13299
all 13300
all 13301
all 13302
all 13303
all 13304
all 13305
all 13306
all 13307
= 169 10592
imp 13309 89
all 13310
imp 13311 89
imp 13312 1741
all 13313
all 13314
s 9921
* 13316 5
s 13317
= 2059 13318
imp 13319 89
all 13320
imp 13321 89
* 1 13318
+ 13323 252
= 17 13324
imp 13325 89
all 13326
imp 13327 89
imp 13328 89
imp 13322 13329
imp 13330 89
imp 13331 89
imp 13315 13332
imp 13333 89
imp 13334 89
imp 232 13335
imp 13336 89
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
all 13341
imp 13342 89
= 1361 9603
imp 13344 89
imp 1360 13345
imp 13346 89
imp 13347 89
all 13348
imp 13349 89
imp 499 13350
imp 13351 89
imp 506 13352
imp 13353 89
imp 13354 2114
imp 13343 13355
all 13356
all 13357
all 13358
+ 12078 1
= 13360 12409
imp 13361 89
all 13362
imp 13363 89
+ 12414 1787
= 17 13365
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
imp 13364 13370
imp 13371 89
imp 13372 89
imp 12406 13373
imp 13374 89
imp 13375 89
imp 232 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
all 13382
imp 13383 89
= 1817 0
imp 13385 2162
= 304 1934
imp 13387 89
all 13388
imp 13389 89
= 7 1802
imp 13391 89
all 13392
imp 13393 89
* 1934 2159
+ 13395 1
= 13396 10592
imp 13397 89
imp 13394 13398
imp 13399 89
imp 13400 89
all 13401
imp 13402 89
imp 13390 13403
imp 13404 89
imp 13386 13405
imp 13406 89
imp 13385 2187
* 1934 2161
+ 13409 1
= 13410 10251
imp 13411 89
imp 13394 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
imp 13390 13417
imp 13418 89
imp 13408 13419
imp 13420 89
imp 13385 2204
* 1934 1721
+ 13423 1
= 13424 9921
imp 13425 89
imp 13394 13426
imp 13427 89
imp 13428 89
all 13429
imp 13430 89
imp 13390 13431
imp 13432 89
imp 13422 13433
imp 13434 89
imp 13385 2219
* 1934 2203
+ 13437 1
= 13438 9603
imp 13439 89
imp 13394 13440
imp 13441 89
imp 13442 89
all 13443
imp 13444 89
imp 13390 13445
imp 13446 89
imp 13436 13447
imp 13448 89
imp 13385 2234
* 1934 1747
+ 13451 1
= 13452 9311
imp 13453 89
imp 13394 13454
imp 13455 89
imp 13456 89
all 13457
imp 13458 89
imp 13390 13459
imp 13460 89
imp 13450 13461
imp 13462 89
imp 13385 1615
* 1934 511
+ 13465 1
= 13466 9006
imp 13467 89
imp 13394 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
imp 13390 13473
imp 13474 89
imp 13464 13475
imp 13476 89
imp 13385 2264
* 1934 400
+ 13479 1
= 13480 1787
imp 13481 89
imp 13394 13482
imp 13483 89
imp 13484 89
all 13485
imp 13486 89
imp 13390 13487
imp 13488 89
imp 13478 13489
imp 13490 89
imp 13491 2398
imp 13477 13492
imp 13463 13493
imp 13449 13494
imp 13435 13495
imp 13421 13496
imp 13407 13497
imp 13384 13498
imp 13359 13499
imp 13308 13500
imp 13297 13501
imp 12985 13502
imp 13275 13503
all 13504
all 13505
all 13506
all 13507
all 13508
all 13509
all 13510
all 13511
all 13512
all 13513
all 13514
all 13515
all 13516
v n46
= 1786 13518
imp 13519 89
imp 1784 13520
imp 13521 89
imp 13522 89
all 13523
imp 13524 89
imp 1780 13525
imp 13526 89
imp 1776 13527
imp 13528 89
= 1816 12648
imp 13530 89
imp 1784 13531
imp 13532 89
imp 13533 89
all 13534
imp 13535 89
imp 1780 13536
imp 13537 89
imp 1814 13538
imp 13539 89
imp 13540 1910
imp 13286 13541
imp 13529 13542
imp 1775 13543
all 13544
all 13545
all 13546
all 13547
all 13548
all 13549
all 13550
all 13551
= 1801 13518
imp 13553 89
imp 1784 13554
imp 13555 89
imp 13556 89
all 13557
imp 13558 89
imp 1780 13559
imp 13560 89
imp 1799 13561
imp 13562 89
imp 13563 12974
imp 12962 13564
imp 1775 13565
all 13566
all 13567
all 13568
all 13569
all 13570
all 13571
all 13572
all 13573
imp 12996 12671
imp 12659 13575
imp 1775 13576
all 13577
all 13578
all 13579
all 13580
all 13581
all 13582
all 13583
all 13584
= 169 10954
imp 13586 89
all 13587
imp 13588 89
imp 13589 1741
all 13590
all 13591
s 10251
* 13593 5
s 13594
= 2059 13595
imp 13596 89
all 13597
imp 13598 89
* 1 13595
+ 13600 252
= 17 13601
imp 13602 89
all 13603
imp 13604 89
imp 13605 89
imp 13599 13606
imp 13607 89
imp 13608 89
imp 13592 13609
imp 13610 89
imp 13611 89
imp 232 13612
imp 13613 89
imp 13614 89
all 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
= 1361 9921
imp 13621 89
imp 1360 13622
imp 13623 89
imp 13624 89
all 13625
imp 13626 89
imp 499 13627
imp 13628 89
imp 506 13629
imp 13630 89
imp 13631 2114
imp 13620 13632
all 13633
all 13634
all 13635
= 2129 12725
imp 13637 89
all 13638
imp 13639 89
+ 12730 2127
= 17 13641
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
imp 13640 13646
imp 13647 89
imp 13648 89
imp 12722 13649
imp 13650 89
imp 13651 89
imp 232 13652
imp 13653 89
imp 13654 89
all 13655
imp 13656 89
imp 13657 89
all 13658
imp 13659 89
= 2175 10954
imp 13661 89
imp 2173 13662
imp 13663 89
imp 13664 89
all 13665
imp 13666 89
imp 2168 13667
imp 13668 89
imp 2163 13669
imp 13670 89
= 2190 10592
imp 13672 89
imp 2173 13673
imp 13674 89
imp 13675 89
all 13676
imp 13677 89
imp 2168 13678
imp 13679 89
imp 2188 13680
imp 13681 89
= 2207 10251
imp 13683 89
imp 2173 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 2168 13689
imp 13690 89
imp 2205 13691
imp 13692 89
= 2222 9921
imp 13694 89
imp 2173 13695
imp 13696 89
imp 13697 89
all 13698
imp 13699 89
imp 2168 13700
imp 13701 89
imp 2220 13702
imp 13703 89
= 2237 9603
imp 13705 89
imp 2173 13706
imp 13707 89
imp 13708 89
all 13709
imp 13710 89
imp 2168 13711
imp 13712 89
imp 2235 13713
imp 13714 89
= 2252 9311
imp 13716 89
imp 2173 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
imp 2168 13722
imp 13723 89
imp 2250 13724
imp 13725 89
= 2267 9006
imp 13727 89
imp 2173 13728
imp 13729 89
imp 13730 89
all 13731
imp 13732 89
imp 2168 13733
imp 13734 89
imp 2265 13735
imp 13736 89
imp 13737 2398
imp 13726 13738
imp 13715 13739
imp 13704 13740
imp 13693 13741
imp 13682 13742
imp 13671 13743
imp 13660 13744
imp 13636 13745
imp 13585 13746
imp 13574 13747
imp 13275 13748
imp 13552 13749
all 13750
all 13751
all 13752
all 13753
all 13754
all 13755
all 13756
all 13757
all 13758
all 13759
all 13760
all 13761
all 13762
all 13763
v n47
= 1786 13765
imp 13766 89
imp 1784 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
imp 1780 13772
imp 13773 89
imp 1776 13774
imp 13775 89
= 1816 12951
imp 13777 89
imp 1784 13778
imp 13779 89
imp 13780 89
all 13781
imp 13782 89
imp 1780 13783
imp 13784 89
imp 1814 13785
imp 13786 89
imp 13787 1910
imp 13563 13788
imp 13776 13789
imp 1775 13790
all 13791
all 13792
all 13793
all 13794
all 13795
all 13796
all 13797
all 13798
= 1801 13765
imp 13800 89
imp 1784 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
imp 1780 13806
imp 13807 89
imp 1799 13808
imp 13809 89
imp 13810 13264
imp 13252 13811
imp 1775 13812
all 13813
all 13814
all 13815
all 13816
all 13817
all 13818
all 13819
all 13820
imp 13286 12974
imp 12962 13822
imp 1775 13823
all 13824
all 13825
all 13826
all 13827
all 13828
all 13829
all 13830
all 13831
= 1361 10251
imp 13833 89
imp 1360 13834
imp 13835 89
imp 13836 89
all 13837
imp 13838 89
imp 499 13839
imp 13840 89
imp 506 13841
imp 13842 89
imp 13843 2114
imp 2088 13844
all 13845
all 13846
all 13847
= 2175 11308
imp 13849 89
imp 2173 13850
imp 13851 89
imp 13852 89
all 13853
imp 13854 89
imp 2168 13855
imp 13856 89
imp 2163 13857
imp 13858 89
= 2190 10954
imp 13860 89
imp 2173 13861
imp 13862 89
imp 13863 89
all 13864
imp 13865 89
imp 2168 13866
imp 13867 89
imp 2188 13868
imp 13869 89
= 2207 10592
imp 13871 89
imp 2173 13872
imp 13873 89
imp 13874 89
all 13875
imp 13876 89
imp 2168 13877
imp 13878 89
imp 2205 13879
imp 13880 89
= 2222 10251
imp 13882 89
imp 2173 13883
imp 13884 89
imp 13885 89
all 13886
imp 13887 89
imp 2168 13888
imp 13889 89
imp 2220 13890
imp 13891 89
= 2237 9921
imp 13893 89
imp 2173 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
imp 2168 13899
imp 13900 89
imp 2235 13901
imp 13902 89
= 2252 9603
imp 13904 89
imp 2173 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
imp 2168 13910
imp 13911 89
imp 2250 13912
imp 13913 89
= 2267 9311
imp 13915 89
imp 2173 13916
imp 13917 89
imp 13918 89
all 13919
imp 13920 89
imp 2168 13921
imp 13922 89
imp 2265 13923
imp 13924 89
imp 13925 2398
imp 13914 13926
imp 13903 13927
imp 13892 13928
imp 13881 13929
imp 13870 13930
imp 13859 13931
imp 2158 13932
imp 13848 13933
imp 13832 13934
imp 13821 13935
imp 13552 13936
imp 13799 13937
all 13938
all 13939
all 13940
all 13941
all 13942
all 13943
all 13944
all 13945
all 13946
all 13947
all 13948
all 13949
all 13950
all 13951
all 13952
v n48
= 1786 13954
imp 13955 89
imp 1784 13956
imp 13957 89
imp 13958 89
all 13959
imp 13960 89
imp 1780 13961
imp 13962 89
imp 1776 13963
imp 13964 89
= 1816 13241
imp 13966 89
imp 1784 13967
imp 13968 89
imp 13969 89
all 13970
imp 13971 89
imp 1780 13972
imp 13973 89
imp 1814 13974
imp 13975 89
imp 13976 1910
imp 13810 13977
imp 13965 13978
imp 1775 13979
all 13980
all 13981
all 13982
all 13983
all 13984
all 13985
all 13986
all 13987
= 1801 13954
imp 13989 89
imp 1784 13990
imp 13991 89
imp 13992 89
all 13993
imp 13994 89
imp 1780 13995
imp 13996 89
imp 1799 13997
imp 13998 89
imp 13999 13541
imp 13529 14000
imp 1775 14001
all 14002
all 14003
all 14004
all 14005
all 14006
all 14007
all 14008
all 14009
imp 13563 2039
imp 13252 14011
imp 1775 14012
all 14013
all 14014
all 14015
all 14016
all 14017
all 14018
all 14019
all 14020
= 2175 11662
imp 14022 89
imp 2173 14023
imp 14024 89
imp 14025 89
all 14026
imp 14027 89
imp 2168 14028
imp 14029 89
imp 2163 14030
imp 14031 89
= 2190 11308
imp 14033 89
imp 2173 14034
imp 14035 89
imp 14036 89
all 14037
imp 14038 89
imp 2168 14039
imp 14040 89
imp 2188 14041
imp 14042 89
= 2207 10954
imp 14044 89
imp 2173 14045
imp 14046 89
imp 14047 89
all 14048
imp 14049 89
imp 2168 14050
imp 14051 89
imp 2205 14052
imp 14053 89
= 2222 10592
imp 14055 89
imp 2173 14056
imp 14057 89
imp 14058 89
all 14059
imp 14060 89
imp 2168 14061
imp 14062 89
imp 2220 14063
imp 14064 89
= 2237 10251
imp 14066 89
imp 2173 14067
imp 14068 89
imp 14069 89
all 14070
imp 14071 89
imp 2168 14072
imp 14073 89
imp 2235 14074
imp 14075 89
= 2252 9921
imp 14077 89
imp 2173 14078
imp 14079 89
imp 14080 89
all 14081
imp 14082 89
imp 2168 14083
imp 14084 89
imp 2250 14085
imp 14086 89
imp 14087 2399
imp 14076 14088
imp 14065 14089
imp 14054 14090
imp 14043 14091
imp 14032 14092
imp 2158 14093
imp 2119 14094
imp 14021 14095
imp 14010 14096
imp 13799 14097
imp 13988 14098
all 14099
all 14100
all 14101
all 14102
all 14103
all 14104
all 14105
all 14106
all 14107
all 14108
all 14109
all 14110
all 14111
all 14112
all 14113
all 14114
v n49
= 1786 14116
imp 14117 89
imp 1784 14118
imp 14119 89
imp 14120 89
all 14121
imp 14122 89
imp 1780 14123
imp 14124 89
imp 1776 14125
imp 14126 89
= 1816 13518
imp 14128 89
imp 1784 14129
imp 14130 89
imp 14131 89
all 14132
imp 14133 89
imp 1780 14134
imp 14135 89
imp 1814 14136
imp 14137 89
imp 14138 1910
imp 13999 14139
imp 14127 14140
imp 1775 14141
all 14142
all 14143
all 14144
all 14145
all 14146
all 14147
all 14148
all 14149
= 1801 14116
imp 14151 89
imp 1784 14152
imp 14153 89
imp 14154 89
all 14155
imp 14156 89
imp 1780 14157
imp 14158 89
imp 1799 14159
imp 14160 89
imp 14161 2004
imp 13776 14162
imp 1775 14163
all 14164
all 14165
all 14166
all 14167
all 14168
all 14169
all 14170
all 14171
imp 13810 2039
imp 13529 14173
imp 1775 14174
all 14175
all 14176
all 14177
all 14178
all 14179
all 14180
all 14181
all 14182
= 2175 12003
imp 14184 89
imp 2173 14185
imp 14186 89
imp 14187 89
all 14188
imp 14189 89
imp 2168 14190
imp 14191 89
imp 2163 14192
imp 14193 89
= 2190 11662
imp 14195 89
imp 2173 14196
imp 14197 89
imp 14198 89
all 14199
imp 14200 89
imp 2168 14201
imp 14202 89
imp 2188 14203
imp 14204 89
= 2207 11308
imp 14206 89
imp 2173 14207
imp 14208 89
imp 14209 89
all 14210
imp 14211 89
imp 2168 14212
imp 14213 89
imp 2205 14214
imp 14215 89
= 2222 10954
imp 14217 89
imp 2173 14218
imp 14219 89
imp 14220 89
all 14221
imp 14222 89
imp 2168 14223
imp 14224 89
imp 2220 14225
imp 14226 89
= 2237 10592
imp 14228 89
imp 2173 14229
imp 14230 89
imp 14231 89
all 14232
imp 14233 89
imp 2168 14234
imp 14235 89
imp 2235 14236
imp 14237 89
imp 14238 2400
imp 14227 14239
imp 14216 14240
imp 14205 14241
imp 14194 14242
imp 2158 14243
imp 2119 14244
imp 14183 14245
imp 14172 14246
imp 13988 14247
imp 14150 14248
all 14249
all 14250
all 14251
all 14252
all 14253
all 14254
all 14255
all 14256
all 14257
all 14258
all 14259
all 14260
all 14261
all 14262
all 14263
all 14264
all 14265
v n50
= 1786 14267
imp 14268 89
imp 1784 14269
imp 14270 89
imp 14271 89
all 14272
imp 14273 89
imp 1780 14274
imp 14275 89
imp 1776 14276
imp 14277 89
= 1816 13765
imp 14279 89
imp 1784 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
imp 1780 14285
imp 14286 89
imp 1814 14287
imp 14288 89
imp 14289 1910
imp 14161 14290
imp 14278 14291
imp 1775 14292
all 14293
all 14294
all 14295
all 14296
all 14297
all 14298
all 14299
all 14300
imp 13999 1958
imp 14127 14302
imp 1775 14303
all 14304
all 14305
all 14306
all 14307
all 14308
all 14309
all 14310
all 14311
= 1801 14267
imp 14313 89
imp 1784 14314
imp 14315 89
imp 14316 89
all 14317
imp 14318 89
imp 1780 14319
imp 14320 89
imp 1799 14321
imp 14322 89
imp 14323 2004
imp 13965 14324
imp 1775 14325
all 14326
all 14327
all 14328
all 14329
all 14330
all 14331
all 14332
all 14333
imp 13999 2039
imp 13776 14335
imp 1775 14336
all 14337
all 14338
all 14339
all 14340
all 14341
all 14342
all 14343
all 14344
= 2175 12332
imp 14346 89
imp 2173 14347
imp 14348 89
imp 14349 89
all 14350
imp 14351 89
imp 2168 14352
imp 14353 89
imp 2163 14354
imp 14355 89
= 2190 12003
imp 14357 89
imp 2173 14358
imp 14359 89
imp 14360 89
all 14361
imp 14362 89
imp 2168 14363
imp 14364 89
imp 2188 14365
imp 14366 89
= 2207 11662
imp 14368 89
imp 2173 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 2168 14374
imp 14375 89
imp 2205 14376
imp 14377 89
= 2222 11308
imp 14379 89
imp 2173 14380
imp 14381 89
imp 14382 89
all 14383
imp 14384 89
imp 2168 14385
imp 14386 89
imp 2220 14387
imp 14388 89
imp 14389 2401
imp 14378 14390
imp 14367 14391
imp 14356 14392
imp 2158 14393
imp 2119 14394
imp 14345 14395
imp 14334 14396
imp 14312 14397
imp 14301 14398
all 14399
all 14400
all 14401
all 14402
all 14403
all 14404
all 14405
all 14406
all 14407
all 14408
all 14409
all 14410
all 14411
all 14412
all 14413
all 14414
all 14415
all 14416
v n51
= 1786 14418
imp 14419 89
imp 1784 14420
imp 14421 89
imp 14422 89
all 14423
imp 14424 89
imp 1780 14425
imp 14426 89
imp 1776 14427
imp 14428 89
imp 14323 1911
imp 14429 14430
imp 1775 14431
all 14432
all 14433
all 14434
all 14435
all 14436
all 14437
all 14438
all 14439
imp 14161 1958
imp 14278 14441
imp 1775 14442
all 14443
all 14444
all 14445
all 14446
all 14447
all 14448
all 14449
all 14450
= 1801 14418
imp 14452 89
imp 1784 14453
imp 14454 89
imp 14455 89
all 14456
imp 14457 89
imp 1780 14458
imp 14459 89
imp 1799 14460
imp 14461 89
imp 14462 2004
imp 14127 14463
imp 1775 14464
all 14465
all 14466
all 14467
all 14468
all 14469
all 14470
all 14471
all 14472
imp 14161 2039
imp 2026 14474
imp 1775 14475
all 14476
all 14477
all 14478
all 14479
all 14480
all 14481
all 14482
all 14483
= 2175 12648
imp 14485 89
imp 2173 14486
imp 14487 89
imp 14488 89
all 14489
imp 14490 89
imp 2168 14491
imp 14492 89
imp 2163 14493
imp 14494 89
= 2190 12332
imp 14496 89
imp 2173 14497
imp 14498 89
imp 14499 89
all 14500
imp 14501 89
imp 2168 14502
imp 14503 89
imp 2188 14504
imp 14505 89
= 2207 12003
imp 14507 89
imp 2173 14508
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
imp 2168 14513
imp 14514 89
imp 2205 14515
imp 14516 89
imp 14517 2402
imp 14506 14518
imp 14495 14519
imp 2158 14520
imp 2119 14521
imp 14484 14522
imp 14473 14523
imp 14451 14524
imp 14440 14525
all 14526
all 14527
all 14528
all 14529
all 14530
all 14531
all 14532
all 14533
all 14534
all 14535
all 14536
all 14537
all 14538
all 14539
all 14540
all 14541
all 14542
all 14543
all 14544
v n52
= 1786 14546
imp 14547 89
imp 1784 14548
imp 14549 89
imp 14550 89
all 14551
imp 14552 89
imp 1780 14553
imp 14554 89
imp 1776 14555
imp 14556 89
imp 14462 1911
imp 14557 14558
imp 1775 14559
all 14560
all 14561
all 14562
all 14563
all 14564
all 14565
all 14566
all 14567
imp 14429 1959
imp 1775 14569
all 14570
all 14571
all 14572
all 14573
all 14574
all 14575
all 14576
all 14577
= 1801 14546
imp 14579 89
imp 1784 14580
imp 14581 89
imp 14582 89
all 14583
imp 14584 89
imp 1780 14585
imp 14586 89
imp 1799 14587
imp 14588 89
imp 14589 2004
imp 1980 14590
imp 1775 14591
all 14592
all 14593
all 14594
all 14595
all 14596
all 14597
all 14598
all 14599
= 2175 12951
imp 14601 89
imp 2173 14602
imp 14603 89
imp 14604 89
all 14605
imp 14606 89
imp 2168 14607
imp 14608 89
imp 2163 14609
imp 14610 89
= 2190 12648
imp 14612 89
imp 2173 14613
imp 14614 89
imp 14615 89
all 14616
imp 14617 89
imp 2168 14618
imp 14619 89
imp 2188 14620
imp 14621 89
imp 14622 2403
imp 14611 14623
imp 2158 14624
imp 2119 14625
imp 2050 14626
imp 14600 14627
imp 14578 14628
imp 14568 14629
all 14630
all 14631
all 14632
all 14633
all 14634
all 14635
all 14636
all 14637
all 14638
all 14639
all 14640
all 14641
all 14642
all 14643
all 14644
all 14645
all 14646
all 14647
all 14648
all 14649
v n53
= 1786 14651
imp 14652 89
imp 1784 14653
imp 14654 89
imp 14655 89
all 14656
imp 14657 89
imp 1780 14658
imp 14659 89
imp 1776 14660
imp 14661 89
imp 14662 1912
imp 1775 14663
all 14664
all 14665
all 14666
all 14667
all 14668
all 14669
all 14670
all 14671
= 1801 14651
imp 14673 89
imp 1784 14674
imp 14675 89
imp 14676 89
all 14677
imp 14678 89
imp 1780 14679
imp 14680 89
imp 1799 14681
imp 14682 89
imp 14683 2004
imp 1980 14684
imp 1775 14685
all 14686
all 14687
all 14688
all 14689
all 14690
all 14691
all 14692
all 14693
= 2175 13241
imp 14695 89
imp 2173 14696
imp 14697 89
imp 14698 89
all 14699
imp 14700 89
imp 2168 14701
imp 14702 89
imp 2163 14703
imp 14704 89
imp 14705 2404
imp 2158 14706
imp 2119 14707
imp 2050 14708
imp 14694 14709
imp 1969 14710
imp 14672 14711
all 14712
all 14713
all 14714
all 14715
all 14716
all 14717
all 14718
all 14719
all 14720
all 14721
all 14722
all 14723
all 14724
all 14725
all 14726
all 14727
all 14728
all 14729
all 14730
all 14731
all 14732
spec 2433 2191 4717
spec 14733 2060 14734
spec 14650 2089 14735
spec 14545 2238 14736
spec 14417 2130 14737
spec 14266 2127 14738
spec 14115 2169 14739
spec 13953 2164 14740
spec 13764 2159 14741
spec 13517 2161 14742
spec 13240 2203 14743
spec 12950 511 14744
spec 12647 309 14745
spec 12331 252 14746
spec 12002 112 14747
spec 11661 5 14748
spec 11307 1721 14749
spec 10953 1747 14750
spec 10591 400 14751
spec 10250 395 14752
spec 9920 127 14753
spec 9602 17 14754
spec 9310 1 14755
mp 1922 14756 4717
mp 1969 14757 4717
mp 2015 14758 4717
mp 2050 14759 4717
imp 2792 7465
= 330 7439
imp 14762 89
all 14763
imp 14764 89
+ 7444 112
= 17 14766
imp 14767 89
all 14768
imp 14769 89
imp 14770 89
imp 14765 14771
imp 14772 89
imp 14773 89
imp 7435 14774
imp 14775 89
imp 14776 89
imp 232 14777
imp 14778 89
imp 14779 89
all 14780
imp 14781 89
imp 14782 89
all 14783
imp 14784 89
= 8 2130
imp 14786 89
all 14787
imp 14788 89
= 7436 1726
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
imp 14789 14794
imp 14795 89
imp 14796 89
imp 14785 14797
imp 14798 89
imp 14799 89
all 14800
imp 14801 89
imp 9449 14802
imp 2797 14803
imp 14804 89
imp 9445 14805
imp 14806 89
imp 14807 89
imp 14761 14808
imp 14809 89
imp 9444 89
imp 9747 89
imp 9747 191
= 8 2238
imp 14814 89
all 14815
imp 14816 89
= 9419 1726
imp 14818 89
all 14819
imp 14820 89
imp 14821 89
imp 14817 14822
imp 14823 89
imp 14824 89
imp 2811 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
imp 9752 14830
imp 2797 14831
imp 14832 89
imp 14813 14833
imp 14834 89
imp 14835 89
imp 2793 14836
imp 14837 89
imp 2859 9109
all 14839
all 14840
all 14841
imp 14838 14842
imp 14812 14843
spec 2878 2169 4717
spec 14844 2164 14845
mp 14811 14846 4717
mp 14810 14847 4717
mp 2119 14760 14848
mp 2158 14849 4717
mp 2186 14850 4717
mp 9005 14851 4717
mp 8994 14852 4717
mp 8983 14853 4717
mp 8972 14854 4717
mp 7371 14855 4717
mp 8958 14856 4717
mp 8944 14857 4717
mp 8926 14858 4717
mp 8906 14859 4717
mp 8888 14860 4717
mp 7740 14861 4717
mp 8875 14862 4717
mp 2113 14863 4717
= 9419 2051
imp 14865 89
all 14866
imp 14867 89
= 2129 5
imp 14869 89
all 14870
imp 14871 89
= 2988 1992
imp 14873 89
imp 2986 14874
imp 14875 89
imp 14876 89
all 14877
imp 14878 89
imp 2982 14879
imp 14880 89
imp 2978 14881
imp 14882 89
imp 12116 3228
imp 3288 14884
imp 3191 14885
imp 14883 14886
imp 3264 14887
all 14888
all 14889
all 14890
all 14891
all 14892
all 14893
imp 14872 14894
all 14895
imp 2088 10706
all 14897
all 14898
all 14899
imp 5251 3357
imp 2088 14901
all 14902
all 14903
all 14904
imp 9716 3357
imp 2859 14906
all 14907
all 14908
all 14909
imp 2859 11068
all 14911
all 14912
all 14913
= 2988 1946
imp 14915 89
imp 2986 14916
imp 14917 89
imp 14918 89
all 14919
imp 14920 89
imp 2982 14921
imp 14922 89
imp 2978 14923
imp 14924 89
imp 12445 3228
imp 3288 14926
imp 3191 14927
imp 14925 14928
imp 3264 14929
all 14930
all 14931
all 14932
all 14933
all 14934
all 14935
imp 186 14936
all 14937
= 9722 5197
imp 14939 89
all 14940
imp 14941 89
imp 14938 14942
imp 14914 14943
imp 14910 14944
imp 10034 3357
imp 2859 14946
all 14947
all 14948
all 14949
= 2988 1817
imp 14951 89
imp 2986 14952
imp 14953 89
imp 14954 89
all 14955
imp 14956 89
imp 2982 14957
imp 14958 89
imp 2978 14959
imp 14960 89
imp 14961 3435
imp 3264 14962
all 14963
all 14964
all 14965
all 14966
all 14967
all 14968
imp 186 14969
all 14970
= 10040 17
imp 14972 89
all 14973
imp 14974 89
imp 14971 14975
imp 2875 14976
imp 14950 14977
all 14978
spec 3450 2130 4717
spec 14979 2191 14980
spec 14945 2164 14981
= 252 1
imp 9716 3534
imp 9108 14984
all 14985
all 14986
all 14987
imp 14983 14988
imp 9275 14989
imp 9183 14990
imp 7464 14991
imp 10034 3534
imp 9413 14993
all 14994
all 14995
all 14996
imp 104 14997
imp 7919 14998
imp 9522 14999
imp 9443 15000
all 15001
imp 9747 505
+ 5982 1
= 15004 2191
imp 15005 89
imp 9756 15006
imp 15007 89
imp 15008 89
all 15009
imp 15010 89
imp 9752 15011
imp 15012 89
imp 15003 15013
imp 15014 89
imp 10364 3534
imp 9705 15016
all 15017
all 15018
all 15019
imp 104 15020
imp 3509 15021
imp 15015 15022
imp 9746 15023
all 15024
all 15025
= 2301 9083
imp 15027 89
all 15028
imp 15029 89
+ 9088 395
= 17 15031
imp 15032 89
all 15033
imp 15034 89
imp 15035 89
imp 15030 15036
imp 15037 89
imp 15038 89
imp 9080 15039
imp 15040 89
imp 15041 89
imp 232 15042
imp 15043 89
imp 15044 89
all 15045
imp 15046 89
imp 15047 89
all 15048
imp 15049 89
= 3034 2051
imp 15051 89
imp 1561 15052
imp 15053 89
imp 15054 89
all 15055
imp 15056 89
imp 945 15057
imp 15058 89
imp 2608 15059
imp 15060 89
imp 10705 3534
imp 10023 15062
all 15063
all 15064
all 15065
imp 104 15066
imp 3509 15067
imp 15061 15068
imp 15050 15069
all 15070
all 15071
all 15072
= 3034 5197
imp 15074 89
imp 1561 15075
imp 15076 89
imp 15077 89
all 15078
imp 15079 89
imp 945 15080
imp 15081 89
imp 2608 15082
imp 15083 89
imp 11067 3534
imp 3533 15085
all 15086
all 15087
all 15088
imp 104 15089
imp 3509 15090
imp 15084 15091
imp 3485 15092
all 15093
all 15094
all 15095
all 15096
spec 3548 2130 4717
spec 15097 2164 15098
spec 15073 2159 15099
spec 15026 252 15100
spec 15002 127 15101
spec 14992 0 15102
mp 2158 15103 4717
mp 8972 15104 4717
mp 7740 15105 4717
mp 1463 4717 4717
intro 15107
intro 15108
mp 8860 4717 15109
intro 15110
dne 15111
mp 1463 15106 15112
mp 14905 14982 15113
= 2161 1
imp 9108 15085
all 15116
all 15117
all 15118
imp 15115 15119
imp 9226 15120
imp 9127 15121
imp 7464 15122
= 5 2164
imp 1616 15124
= 1645 2169
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
imp 1644 15130
imp 15131 89
imp 1622 15132
imp 15133 89
imp 15125 15134
imp 15135 89
imp 11421 3534
imp 9413 15137
all 15138
all 15139
all 15140
imp 104 15141
imp 15136 15142
imp 9466 15143
imp 9443 15144
all 15145
= 15004 1992
imp 15147 89
imp 9756 15148
imp 15149 89
imp 15150 89
all 15151
imp 15152 89
imp 9752 15153
imp 15154 89
imp 15003 15155
imp 15156 89
imp 11775 3534
imp 9705 15158
all 15159
all 15160
all 15161
imp 104 15162
imp 3509 15163
imp 15157 15164
imp 9746 15165
all 15166
all 15167
= 3034 1946
imp 15169 89
imp 1561 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 945 15175
imp 15176 89
imp 2608 15177
imp 15178 89
imp 12116 3534
imp 10023 15180
all 15181
all 15182
all 15183
imp 104 15184
imp 3509 15185
imp 15179 15186
imp 15050 15187
all 15188
all 15189
all 15190
= 3034 1817
imp 15192 89
imp 1561 15193
imp 15194 89
imp 15195 89
all 15196
imp 15197 89
imp 945 15198
imp 15199 89
imp 2608 15200
imp 15201 89
imp 12445 3534
imp 3533 15203
all 15204
all 15205
all 15206
imp 104 15207
imp 3509 15208
imp 15202 15209
imp 3485 15210
all 15211
all 15212
all 15213
all 15214
spec 3548 2191 4717
spec 15215 2164 15216
spec 15191 2159 15217
spec 15168 2161 15218
spec 15146 1721 15219
spec 15123 51 15220
mp 2158 15221 4717
mp 2186 15222 4717
mp 8944 15223 4717
mp 8859 4717 4717
intro 15225
intro 15226
mp 8860 4717 15227
intro 15228
dne 15229
mp 8859 15224 15230
mp 14900 15114 15231
imp 5175 3357
imp 2859 15233
all 15234
all 15235
all 15236
imp 2859 14901
all 15238
all 15239
all 15240
imp 15241 14936
imp 9378 15242
imp 9367 15243
imp 9040 15244
imp 9345 15245
imp 9051 3778
imp 1798 15247
imp 1775 15248
all 15249
all 15250
all 15251
all 15252
all 15253
all 15254
all 15255
all 15256
imp 12761 3228
imp 3288 15258
imp 3191 15259
imp 14961 15260
imp 3264 15261
all 15262
all 15263
all 15264
all 15265
all 15266
all 15267
imp 3362 15268
imp 15257 15269
imp 9659 15270
imp 9345 15271
imp 9637 15272
all 15273
imp 9966 3744
imp 9322 15275
imp 1775 15276
all 15277
all 15278
all 15279
all 15280
all 15281
all 15282
all 15283
all 15284
imp 9356 3778
imp 9017 15286
imp 1775 15287
all 15288
all 15289
all 15290
all 15291
all 15292
all 15293
all 15294
all 15295
= 2988 1934
imp 15297 89
imp 2986 15298
imp 15299 89
imp 15300 89
all 15301
imp 15302 89
imp 2982 15303
imp 15304 89
imp 2978 15305
imp 15306 89
imp 13064 3228
imp 3288 15308
imp 3191 15309
imp 15307 15310
imp 3264 15311
all 15312
all 15313
all 15314
all 15315
all 15316
all 15317
imp 3362 15318
imp 15296 15319
imp 15285 15320
imp 9637 15321
imp 9955 15322
all 15323
all 15324
imp 9648 3699
imp 9932 15326
imp 1775 15327
all 15328
all 15329
all 15330
all 15331
all 15332
all 15333
all 15334
all 15335
imp 10296 3744
imp 9614 15337
imp 1775 15338
all 15339
all 15340
all 15341
all 15342
all 15343
all 15344
all 15345
all 15346
imp 9648 3778
imp 9322 15348
imp 1775 15349
all 15350
all 15351
all 15352
all 15353
all 15354
all 15355
all 15356
all 15357
imp 13354 3228
imp 3288 15359
imp 3191 15360
imp 3421 15361
imp 3264 15362
all 15363
all 15364
all 15365
all 15366
all 15367
all 15368
imp 3362 15369
imp 15358 15370
imp 15347 15371
imp 15336 15372
imp 10285 15373
all 15374
all 15375
all 15376
imp 10296 3654
imp 10603 15378
imp 1775 15379
all 15380
all 15381
all 15382
all 15383
all 15384
all 15385
all 15386
all 15387
imp 9966 3699
imp 10262 15389
imp 1775 15390
all 15391
all 15392
all 15393
all 15394
all 15395
all 15396
all 15397
all 15398
imp 10637 3744
imp 9932 15400
imp 1775 15401
all 15402
all 15403
all 15404
all 15405
all 15406
all 15407
all 15408
all 15409
imp 9966 3778
imp 3766 15411
imp 1775 15412
all 15413
all 15414
all 15415
all 15416
all 15417
all 15418
all 15419
all 15420
imp 13631 3228
imp 3288 15422
imp 3191 15423
imp 3421 15424
imp 3264 15425
all 15426
all 15427
all 15428
all 15429
all 15430
all 15431
imp 3362 15432
imp 15421 15433
imp 15410 15434
imp 15399 15435
imp 15388 15436
all 15437
all 15438
all 15439
all 15440
imp 10637 3654
imp 10965 15442
imp 1775 15443
all 15444
all 15445
all 15446
all 15447
all 15448
all 15449
all 15450
all 15451
imp 10603 3700
imp 1775 15453
all 15454
all 15455
all 15456
all 15457
all 15458
all 15459
all 15460
all 15461
imp 10999 3744
imp 3721 15463
imp 1775 15464
all 15465
all 15466
all 15467
all 15468
all 15469
all 15470
all 15471
all 15472
imp 13843 3228
imp 3288 15474
imp 3191 15475
imp 3421 15476
imp 3264 15477
all 15478
all 15479
all 15480
all 15481
all 15482
all 15483
imp 3362 15484
imp 3789 15485
imp 15473 15486
imp 15462 15487
imp 15452 15488
all 15489
all 15490
all 15491
all 15492
all 15493
imp 11319 3655
imp 1775 15495
all 15496
all 15497
all 15498
all 15499
all 15500
all 15501
all 15502
all 15503
imp 11353 3744
imp 3721 15505
imp 1775 15506
all 15507
all 15508
all 15509
all 15510
all 15511
all 15512
all 15513
all 15514
= 1361 10592
imp 15516 89
imp 1360 15517
imp 15518 89
imp 15519 89
all 15520
imp 15521 89
imp 499 15522
imp 15523 89
imp 506 15524
imp 15525 89
imp 15526 3228
imp 3288 15527
imp 3191 15528
imp 3421 15529
imp 3264 15530
all 15531
all 15532
all 15533
all 15534
all 15535
all 15536
imp 3362 15537
imp 3789 15538
imp 15515 15539
imp 3710 15540
imp 15504 15541
all 15542
all 15543
all 15544
all 15545
all 15546
all 15547
spec 3823 2051 4717
spec 15548 2191 15549
spec 15494 2060 15550
spec 15441 2089 15551
spec 15377 2238 15552
spec 15325 2130 15553
spec 15274 2127 15554
spec 15246 1 15555
mp 9040 15556 4717
mp 1922 15557 4717
mp 9062 15558 4717
mp 9073 15559 4717
= 9419 5
imp 15561 89
all 15562
imp 15563 89
imp 2811 15564
all 15565
= 9722 5
imp 15567 89
all 15568
imp 15569 89
imp 2811 15570
all 15571
imp 15572 15241
spec 3843 2127 4717
spec 15573 1 15574
= 7436 17
imp 15576 89
all 15577
imp 15578 89
imp 2792 9747
= 330 2063
imp 15581 89
all 15582
imp 15583 89
+ 2068 112
= 17 15585
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
imp 15584 15590
imp 15591 89
imp 15592 89
imp 2058 15593
imp 15594 89
imp 15595 89
imp 232 15596
imp 15597 89
imp 15598 89
all 15599
imp 15600 89
imp 15601 89
all 15602
imp 15603 89
= 8 2089
imp 15605 89
all 15606
imp 15607 89
= 9722 1726
imp 15609 89
all 15610
imp 15611 89
imp 15612 89
imp 15608 15613
imp 15614 89
imp 15615 89
imp 15604 15616
imp 15617 89
imp 15618 89
all 15619
imp 15620 89
imp 10070 15621
imp 2797 15622
imp 15623 89
imp 10066 15624
imp 15625 89
imp 15626 89
imp 15580 15627
imp 15628 89
imp 2792 10065
= 330 9083
imp 15631 89
all 15632
imp 15633 89
+ 9088 112
= 17 15635
imp 15636 89
all 15637
imp 15638 89
imp 15639 89
imp 15634 15640
imp 15641 89
imp 15642 89
imp 9080 15643
imp 15644 89
imp 15645 89
imp 232 15646
imp 15647 89
imp 15648 89
all 15649
imp 15650 89
imp 15651 89
all 15652
imp 15653 89
= 8 2060
imp 15655 89
all 15656
imp 15657 89
= 10040 1726
imp 15659 89
all 15660
imp 15661 89
imp 15662 89
imp 15658 15663
imp 15664 89
imp 15665 89
imp 15654 15666
imp 15667 89
imp 15668 89
all 15669
imp 15670 89
imp 10400 15671
imp 2797 15672
imp 15673 89
imp 10396 15674
imp 15675 89
imp 15676 89
imp 15630 15677
imp 15678 89
= 9419 112
imp 15680 89
all 15681
imp 15682 89
imp 8266 15570
imp 15683 15684
imp 15679 15685
imp 2797 15686
imp 2792 10395
= 330 9388
imp 15689 89
all 15690
imp 15691 89
+ 9393 112
= 17 15693
imp 15694 89
all 15695
imp 15696 89
imp 15697 89
imp 15692 15698
imp 15699 89
imp 15700 89
imp 9385 15701
imp 15702 89
imp 15703 89
imp 232 15704
imp 15705 89
imp 15706 89
all 15707
imp 15708 89
imp 15709 89
all 15710
imp 15711 89
= 8 2191
imp 15713 89
all 15714
imp 15715 89
= 10370 1726
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
imp 15716 15721
imp 15722 89
imp 15723 89
imp 15712 15724
imp 15725 89
imp 15726 89
all 15727
imp 15728 89
imp 10741 15729
imp 2797 15730
imp 15731 89
imp 10737 15732
imp 15733 89
imp 15734 89
imp 15688 15735
imp 15736 89
= 9722 17
imp 15738 89
all 15739
imp 15740 89
= 10040 5
imp 15742 89
all 15743
imp 15744 89
imp 2811 15745
imp 15741 15746
imp 15737 15747
imp 2797 15748
all 15749
imp 2792 505
imp 11098 505
imp 2835 2640
imp 15753 89
imp 15754 89
imp 232 15755
imp 15756 89
imp 15757 89
all 15758
imp 15759 89
imp 15760 89
all 15761
imp 15762 89
= 8 2051
imp 15764 89
all 15765
imp 15766 89
= 10711 1726
imp 15768 89
all 15769
imp 15770 89
imp 15771 89
imp 15767 15772
imp 15773 89
imp 15774 89
imp 15763 15775
imp 15776 89
imp 15777 89
all 15778
imp 15779 89
imp 11103 15780
imp 2797 15781
imp 15782 89
imp 15752 15783
imp 15784 89
imp 15785 89
imp 15751 15786
imp 15787 89
= 10370 5
imp 15789 89
all 15790
imp 15791 89
imp 2811 15792
imp 2680 15793
imp 15788 15794
imp 2797 15795
all 15796
all 15797
= 2059 1726
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
imp 2655 15803
imp 15804 89
imp 15805 89
imp 15763 15806
imp 15807 89
imp 15808 89
all 15809
imp 15810 89
imp 945 15811
imp 2797 15812
imp 15813 89
imp 2608 15814
imp 15815 89
imp 15816 89
imp 15751 15817
imp 15818 89
imp 2811 2684
imp 2680 15820
imp 15819 15821
imp 2797 15822
all 15823
all 15824
all 15825
spec 2708 216 4717
spec 15826 2130 15827
spec 15798 2127 15828
spec 15750 5 15829
spec 15687 1 15830
spec 92 216 4717
mp 2797 15831 15832
mp 15629 15833 4717
mp 15579 15834 4717
mp 2811 15835 4717
intro 15836
gen 15837
mp 15566 15575 15838
mp 15237 15560 15839
intro 15840
gen 15841
mp 14896 15232 15842
mp 14868 4717 15843
intro 15844
mp 8862 14864 15845
= 7436 2191
imp 15847 89
all 15848
imp 15849 89
= 2988 2027
imp 15851 89
imp 2986 15852
imp 15853 89
imp 15854 89
all 15855
imp 15856 89
imp 2982 15857
imp 15858 89
imp 2978 15859
imp 15860 89
imp 11775 3228
imp 3288 15862
imp 3191 15863
imp 15861 15864
imp 3264 15865
all 15866
all 15867
all 15868
all 15869
all 15870
all 15871
imp 14872 15872
all 15873
imp 2088 10365
all 15875
all 15876
all 15877
imp 2088 15233
all 15879
all 15880
all 15881
imp 2859 10706
all 15883
all 15884
all 15885
imp 186 14894
all 15887
imp 15888 14868
imp 15886 15889
imp 15241 15890
imp 14925 3435
imp 3264 15892
all 15893
all 15894
all 15895
all 15896
all 15897
all 15898
imp 186 15899
all 15900
imp 15901 15741
imp 2875 15902
imp 14910 15903
all 15904
spec 3450 2127 4717
spec 15905 2060 15906
spec 15891 2164 15907
imp 5251 3534
imp 9108 15909
all 15910
all 15911
all 15912
imp 3227 15913
imp 3191 15914
imp 9194 15915
imp 7464 15916
imp 9413 14984
all 15918
all 15919
all 15920
imp 104 15921
imp 7124 15922
imp 9536 15923
imp 9443 15924
all 15925
= 15004 2060
imp 15927 89
imp 9756 15928
imp 15929 89
imp 15930 89
all 15931
imp 15932 89
imp 9752 15933
imp 15934 89
imp 15003 15935
imp 15936 89
imp 9705 14993
all 15938
all 15939
all 15940
imp 104 15941
imp 3509 15942
imp 15937 15943
imp 9746 15944
all 15945
all 15946
= 3034 2191
imp 15948 89
imp 1561 15949
imp 15950 89
imp 15951 89
all 15952
imp 15953 89
imp 945 15954
imp 15955 89
imp 2608 15956
imp 15957 89
imp 10023 15016
all 15959
all 15960
all 15961
imp 104 15962
imp 3509 15963
imp 15958 15964
imp 15050 15965
all 15966
all 15967
all 15968
imp 3533 15062
all 15970
all 15971
all 15972
imp 104 15973
imp 3509 15974
imp 15061 15975
imp 3485 15976
all 15977
all 15978
all 15979
all 15980
spec 3548 2127 4717
spec 15981 2164 15982
spec 15969 2159 15983
spec 15947 112 15984
spec 15926 17 15985
spec 15917 0 15986
mp 2158 15987 4717
mp 7371 15988 4717
mp 8875 15989 4717
mp 505 4717 4717
intro 15991
intro 15992
mp 8856 4717 15993
intro 15994
dne 15995
mp 505 15990 15996
mp 15882 15908 15997
= 2203 1
imp 9108 15062
all 16000
all 16001
all 16002
imp 15999 16003
imp 9244 16004
imp 9141 16005
imp 7464 16006
= 5 2161
imp 1616 16008
= 1645 2159
imp 16010 89
all 16011
imp 16012 89
imp 16013 89
imp 1644 16014
imp 16015 89
imp 1622 16016
imp 16017 89
imp 16009 16018
imp 16019 89
imp 9413 15085
all 16021
all 16022
all 16023
imp 104 16024
imp 16020 16025
imp 9480 16026
imp 9443 16027
all 16028
= 15004 2027
imp 16030 89
imp 9756 16031
imp 16032 89
imp 16033 89
all 16034
imp 16035 89
imp 9752 16036
imp 16037 89
imp 15003 16038
imp 16039 89
imp 9705 15137
all 16041
all 16042
all 16043
imp 104 16044
imp 3509 16045
imp 16040 16046
imp 9746 16047
all 16048
all 16049
= 3034 1992
imp 16051 89
imp 1561 16052
imp 16053 89
imp 16054 89
all 16055
imp 16056 89
imp 945 16057
imp 16058 89
imp 2608 16059
imp 16060 89
imp 10023 15158
all 16062
all 16063
all 16064
imp 104 16065
imp 3509 16066
imp 16061 16067
imp 15050 16068
all 16069
all 16070
all 16071
imp 3533 15180
all 16073
all 16074
all 16075
imp 104 16076
imp 3509 16077
imp 15179 16078
imp 3485 16079
all 16080
all 16081
all 16082
all 16083
spec 3548 2060 4717
spec 16084 2164 16085
spec 16072 2159 16086
spec 16050 2203 16087
spec 16029 1747 16088
spec 16007 51 16089
mp 2158 16090 4717
mp 9005 16091 4717
mp 8926 16092 4717
mp 8855 4717 4717
intro 16094
intro 16095
mp 8856 4717 16096
intro 16097
dne 16098
mp 8855 16093 16099
mp 15878 15998 16100
imp 15241 14894
imp 9378 16102
imp 9367 16103
imp 9040 16104
imp 9345 16105
imp 3362 14936
imp 15257 16107
imp 9659 16108
imp 9345 16109
imp 9637 16110
all 16111
imp 2999 15260
imp 3264 16113
all 16114
all 16115
all 16116
all 16117
all 16118
all 16119
imp 3362 16120
imp 15296 16121
imp 15285 16122
imp 9637 16123
imp 9955 16124
all 16125
all 16126
imp 2999 15310
imp 3264 16128
all 16129
all 16130
all 16131
all 16132
all 16133
all 16134
imp 3362 16135
imp 15358 16136
imp 15347 16137
imp 15336 16138
imp 10285 16139
all 16140
all 16141
all 16142
imp 2999 15361
imp 3264 16144
all 16145
all 16146
all 16147
all 16148
all 16149
all 16150
imp 3362 16151
imp 15421 16152
imp 15410 16153
imp 15399 16154
imp 15388 16155
all 16156
all 16157
all 16158
all 16159
imp 2999 15424
imp 3264 16161
all 16162
all 16163
all 16164
all 16165
all 16166
all 16167
imp 3362 16168
imp 3789 16169
imp 15473 16170
imp 15462 16171
imp 15452 16172
all 16173
all 16174
all 16175
all 16176
all 16177
imp 15515 3868
imp 3710 16179
imp 15504 16180
all 16181
all 16182
all 16183
all 16184
all 16185
all 16186
spec 3878 2051 4717
spec 16187 2191 16188
spec 16178 2060 16189
spec 16160 2089 16190
spec 16143 2238 16191
spec 16127 2130 16192
spec 16112 2127 16193
spec 16106 1 16194
mp 9040 16195 4717
mp 1922 16196 4717
mp 9062 16197 4717
mp 9073 16198 4717
mp 15237 16199 15839
intro 16200
gen 16201
mp 15874 16101 16202
mp 15850 4717 16203
intro 16204
mp 8858 15846 16205
= 9722 2060
imp 16207 89
all 16208
imp 16209 89
imp 11421 3228
imp 3288 16211
imp 3191 16212
imp 14925 16213
imp 3264 16214
all 16215
all 16216
all 16217
all 16218
all 16219
all 16220
imp 14872 16221
all 16222
imp 2088 10035
all 16224
all 16225
all 16226
imp 2088 14906
all 16228
all 16229
all 16230
imp 2859 10365
all 16232
all 16233
all 16234
imp 14961 15864
imp 3264 16236
all 16237
all 16238
all 16239
all 16240
all 16241
all 16242
imp 186 16243
all 16244
= 10040 2191
imp 16246 89
all 16247
imp 16248 89
imp 16245 16249
imp 16235 16250
imp 14950 16251
imp 10364 3357
imp 2859 16253
all 16254
all 16255
all 16256
imp 15307 3435
imp 3264 16258
all 16259
all 16260
all 16261
all 16262
all 16263
all 16264
imp 186 16265
all 16266
= 10370 17
imp 16268 89
all 16269
imp 16270 89
imp 16267 16271
imp 2875 16272
imp 16257 16273
all 16274
spec 3450 2238 4717
spec 16275 2089 16276
spec 16252 2164 16277
imp 9108 14993
all 16279
all 16280
all 16281
imp 8188 16282
imp 6631 16283
imp 9169 16284
imp 7464 16285
imp 9413 15016
all 16287
all 16288
all 16289
imp 104 16290
imp 10923 16291
imp 9508 16292
imp 9443 16293
all 16294
= 15004 2051
imp 16296 89
imp 9756 16297
imp 16298 89
imp 16299 89
all 16300
imp 16301 89
imp 9752 16302
imp 16303 89
imp 15003 16304
imp 16305 89
imp 9705 15062
all 16307
all 16308
all 16309
imp 104 16310
imp 3509 16311
imp 16306 16312
imp 9746 16313
all 16314
all 16315
imp 10023 15085
all 16317
all 16318
all 16319
imp 104 16320
imp 3509 16321
imp 15084 16322
imp 15050 16323
all 16324
all 16325
all 16326
= 3034 2027
imp 16328 89
imp 1561 16329
imp 16330 89
imp 16331 89
all 16332
imp 16333 89
imp 945 16334
imp 16335 89
imp 2608 16336
imp 16337 89
imp 3533 15137
all 16339
all 16340
all 16341
imp 104 16342
imp 3509 16343
imp 16338 16344
imp 3485 16345
all 16346
all 16347
all 16348
all 16349
spec 3548 2238 4717
spec 16350 2164 16351
spec 16327 2159 16352
spec 16316 309 16353
spec 16295 395 16354
spec 16286 0 16355
mp 2158 16356 4717
mp 8983 16357 4717
mp 8888 16358 4717
mp 1440 4717 4717
intro 16360
intro 16361
mp 8852 4717 16362
intro 16363
dne 16364
mp 1440 16359 16365
mp 16231 16278 16366
imp 9108 15016
all 16368
all 16369
all 16370
imp 8492 16371
imp 9262 16372
imp 9155 16373
imp 7464 16374
imp 9413 15062
all 16376
all 16377
all 16378
imp 104 16379
imp 11635 16380
imp 9494 16381
imp 9443 16382
all 16383
= 15004 5197
imp 16385 89
imp 9756 16386
imp 16387 89
imp 16388 89
all 16389
imp 16390 89
imp 9752 16391
imp 16392 89
imp 15003 16393
imp 16394 89
imp 9705 15085
all 16396
all 16397
all 16398
imp 104 16399
imp 3509 16400
imp 16395 16401
imp 9746 16402
all 16403
all 16404
imp 10023 15137
all 16406
all 16407
all 16408
imp 104 16409
imp 3509 16410
imp 16338 16411
imp 15050 16412
all 16413
all 16414
all 16415
imp 3533 15158
all 16417
all 16418
all 16419
imp 104 16420
imp 3509 16421
imp 16061 16422
imp 3485 16423
all 16424
all 16425
all 16426
all 16427
spec 3548 2089 4717
spec 16428 2164 16429
spec 16416 2159 16430
spec 16405 511 16431
spec 16384 400 16432
spec 16375 51 16433
mp 2158 16434 4717
mp 8994 16435 4717
mp 8906 16436 4717
mp 8851 4717 4717
intro 16438
intro 16439
mp 8852 4717 16440
intro 16441
dne 16442
mp 8851 16437 16443
mp 16227 16367 16444
imp 15241 16243
imp 9378 16446
imp 9367 16447
imp 9040 16448
imp 9345 16449
imp 15307 14886
imp 3264 16451
all 16452
all 16453
all 16454
all 16455
all 16456
all 16457
imp 3362 16458
imp 15257 16459
imp 9659 16460
imp 9345 16461
imp 9637 16462
all 16463
= 2988 1802
imp 16465 89
imp 2986 16466
imp 16467 89
imp 16468 89
all 16469
imp 16470 89
imp 2982 16471
imp 16472 89
imp 2978 16473
imp 16474 89
imp 16475 14928
imp 3264 16476
all 16477
all 16478
all 16479
all 16480
all 16481
all 16482
imp 3362 16483
imp 15296 16484
imp 15285 16485
imp 9637 16486
imp 9955 16487
all 16488
all 16489
= 2988 1787
imp 16491 89
imp 2986 16492
imp 16493 89
imp 16494 89
all 16495
imp 16496 89
imp 2982 16497
imp 16498 89
imp 2978 16499
imp 16500 89
imp 16501 15260
imp 3264 16502
all 16503
all 16504
all 16505
all 16506
all 16507
all 16508
imp 3362 16509
imp 15358 16510
imp 15347 16511
imp 15336 16512
imp 10285 16513
all 16514
all 16515
all 16516
imp 3890 15310
imp 3264 16518
all 16519
all 16520
all 16521
all 16522
all 16523
all 16524
imp 3362 16525
imp 15421 16526
imp 15410 16527
imp 15399 16528
imp 15388 16529
all 16530
all 16531
all 16532
all 16533
imp 15473 3902
imp 15462 16535
imp 15452 16536
all 16537
all 16538
all 16539
all 16540
all 16541
imp 15515 3902
imp 3710 16543
imp 15504 16544
all 16545
all 16546
all 16547
all 16548
all 16549
all 16550
spec 3912 2051 4717
spec 16551 2191 16552
spec 16542 2060 16553
spec 16534 2089 16554
spec 16517 2238 16555
spec 16490 2130 16556
spec 16464 2127 16557
spec 16450 1 16558
mp 9040 16559 4717
mp 1922 16560 4717
mp 9062 16561 4717
mp 9073 16562 4717
mp 15237 16563 15839
intro 16564
gen 16565
mp 16223 16445 16566
mp 16210 4717 16567
intro 16568
mp 8854 16206 16569
mp 89 4717 16570
intro 16571
gen 16572
mp 8678 8680 16573
intro 16574
dne 16575
mp 89 4717 16576
intro 16577
gen 16578
mp 8834 8850 16579
intro 16580
dne 16581
mp 89 4717 16582
intro 16583
gen 16584
mp 8678 8680 16585
intro 16586
dne 16587
mp 89 4717 16588
intro 16589
gen 16590
mp 8803 8819 16591
intro 16592
dne 16593
mp 89 4717 16594
intro 16595
gen 16596
mp 8678 8680 16597
intro 16598
dne 16599
mp 89 4717 16600
intro 16601
gen 16602
mp 8771 8787 16603
intro 16604
dne 16605
mp 89 4717 16606
intro 16607
gen 16608
mp 8678 8680 16609
intro 16610
dne 16611
mp 89 4717 16612
intro 16613
gen 16614
mp 8739 8755 16615
intro 16616
dne 16617
mp 89 4717 16618
intro 16619
gen 16620
mp 8678 8680 16621
intro 16622
dne 16623
mp 89 4717 16624
intro 16625
gen 16626
mp 8725 8726 16627
intro 16628
dne 16629
mp 89 4717 16630
intro 16631
gen 16632
mp 8678 8680 16633
intro 16634
dne 16635
mp 89 4717 16636
intro 16637
gen 16638
mp 8693 8709 16639
intro 16640
dne 16641
mp 89 4717 16642
intro 16643
gen 16644
mp 8678 8680 16645
intro 16646
dne 16647
mp 89 4717 16648
intro 16649
gen 16650
mp 8660 8676 16651
intro 16652
dne 16653
mp 89 4717 16654
intro 16655
gen 16656
mp 8644 8647 16657
intro 16658
dne 16659
mp 89 4717 16660
intro 16661
gen 16662
mp 8639 8642 16663
intro 16664
dne 16665
intro 16666
intro 16667
intro 16668
intro 16669
intro 16670
intro 16671
intro 16672
intro 16673
gen 16674
gen 16675
gen 16676
gen 16677
gen 16678
gen 16679
gen 16680
mp 4006 8637 16681
intro 16682
imp 1441 393
+ 1660 1
= 16685 1721
imp 16686 89
imp 2986 16687
imp 16688 89
imp 16689 89
all 16690
imp 16691 89
imp 2982 16692
imp 16693 89
imp 16684 16694
imp 16695 89
= 5717 2164
imp 16697 89
imp 1784 16698
imp 16699 89
imp 16700 89
all 16701
imp 16702 89
imp 1780 16703
imp 16704 89
imp 5716 16705
imp 16706 89
imp 16707 89
all 16708
spec 8817 252 8818
imp 1615 191
= 304 511
imp 16712 89
all 16713
imp 16714 89
= 7 1747
imp 16716 89
all 16717
imp 16718 89
* 511 5
+ 16720 1
= 16721 2169
imp 16722 89
imp 16719 16723
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
imp 16715 16728
imp 16729 89
imp 16711 16730
imp 16731 89
imp 16732 89
all 16733
spec 8848 309 8849
imp 2219 191
* 2203 5
+ 16737 1
= 16738 2164
imp 16739 89
imp 6763 16740
imp 16741 89
imp 16742 89
all 16743
imp 16744 89
imp 6759 16745
imp 16746 89
imp 16736 16747
imp 16748 89
imp 16749 89
all 16750
spec 8817 511 8818
= 400 252
= 511 395
imp 2187 191
* 2161 5
+ 16756 1
= 16757 2169
imp 16758 89
imp 7059 16759
imp 16760 89
imp 16761 89
all 16762
imp 16763 89
imp 7055 16764
imp 16765 89
imp 16755 16766
imp 16767 89
imp 16768 89
all 16769
spec 8848 2203 8849
= 1747 309
= 2203 400
imp 2160 191
* 2164 5
+ 16775 1
= 16776 2127
imp 16777 89
imp 2173 16778
imp 16779 89
imp 16780 89
all 16781
imp 16782 89
imp 2168 16783
imp 16784 89
imp 16774 16785
imp 16786 89
imp 16787 89
all 16788
= 1343 2130
imp 16790 89
imp 1000 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
imp 387 16796
imp 16797 89
imp 394 16798
imp 16799 89
imp 16800 89
all 16801
imp 16802 89
spec 1385 2164 4717
spec 16803 2161 16804
= 1721 511
= 2161 1747
imp 16807 89
imp 3550 16808
= 127 400
imp 16809 89
imp 16811 89
imp 16810 16812
imp 7465 393
* 2169 17
+ 16815 1
= 16816 2130
imp 16817 89
imp 7474 16818
imp 16819 89
imp 16820 89
all 16821
imp 16822 89
imp 7470 16823
imp 16824 89
imp 16814 16825
imp 16826 89
= 9116 2060
imp 16828 89
imp 7474 16829
imp 16830 89
imp 16831 89
all 16832
imp 16833 89
imp 7470 16834
imp 16835 89
imp 9114 16836
imp 16837 89
imp 7465 2204
* 2169 1721
+ 16840 1
= 16841 2191
imp 16842 89
imp 7474 16843
imp 16844 89
imp 16845 89
all 16846
imp 16847 89
imp 7470 16848
imp 16849 89
imp 16839 16850
imp 16851 89
imp 7465 2264
* 2169 400
+ 16854 1
= 16855 2051
imp 16856 89
imp 7474 16857
imp 16858 89
imp 16859 89
all 16860
imp 16861 89
imp 7470 16862
imp 16863 89
imp 16853 16864
imp 16865 89
imp 7465 2234
* 2169 1747
+ 16868 1
= 16869 5197
imp 16870 89
imp 7474 16871
imp 16872 89
imp 16873 89
all 16874
imp 16875 89
imp 7470 16876
imp 16877 89
imp 16867 16878
imp 16879 89
imp 9108 15233
all 16881
all 16882
all 16883
imp 9413 14901
all 16885
all 16886
all 16887
imp 9444 2219
* 2127 2203
+ 16890 1
= 16891 2027
imp 16892 89
imp 9453 16893
imp 16894 89
imp 16895 89
all 16896
imp 16897 89
imp 9449 16898
imp 16899 89
imp 16889 16900
imp 16901 89
imp 9444 1615
* 2127 511
+ 16904 1
= 16905 5197
imp 16906 89
imp 9453 16907
imp 16908 89
imp 16909 89
all 16910
imp 16911 89
imp 9449 16912
imp 16913 89
imp 16903 16914
imp 16915 89
imp 9444 2187
* 2127 2161
+ 16918 1
= 16919 2051
imp 16920 89
imp 9453 16921
imp 16922 89
imp 16923 89
all 16924
imp 16925 89
imp 9449 16926
imp 16927 89
imp 16917 16928
imp 16929 89
= 9455 2191
imp 16931 89
imp 9453 16932
imp 16933 89
imp 16934 89
all 16935
imp 16936 89
imp 9449 16937
imp 16938 89
imp 9445 16939
imp 16940 89
imp 9444 1440
* 2127 309
+ 16943 1
= 16944 2060
imp 16945 89
imp 9453 16946
imp 16947 89
imp 16948 89
all 16949
imp 16950 89
imp 9449 16951
imp 16952 89
imp 16942 16953
imp 16954 89
imp 9444 1463
* 2127 252
+ 16957 1
= 16958 2089
imp 16959 89
imp 9453 16960
imp 16961 89
imp 16962 89
all 16963
imp 16964 89
imp 9449 16965
imp 16966 89
imp 16956 16967
imp 16968 89
imp 9444 505
* 2127 112
+ 16971 1
= 16972 2238
imp 16973 89
imp 9453 16974
imp 16975 89
imp 16976 89
all 16977
imp 16978 89
imp 9449 16979
imp 16980 89
imp 16970 16981
imp 16982 89
= 252 511
= 112 309
= 2159 2203
imp 16986 89
imp 16985 16987
imp 16988 89
imp 16989 89
imp 16984 16990
imp 16991 89
imp 5785 16992
imp 3191 16993
imp 9275 16994
imp 9568 16995
imp 9244 16996
imp 6631 16997
imp 9262 16998
imp 16983 16999
imp 16969 17000
imp 16955 17001
imp 16941 17002
imp 16930 17003
imp 16916 17004
imp 16902 17005
imp 9443 17006
imp 16888 17007
imp 9378 17008
imp 9367 17009
imp 9040 17010
imp 9345 17011
imp 9705 14906
all 17013
all 17014
all 17015
imp 9747 2204
* 2130 1721
+ 17018 1
= 17019 1992
imp 17020 89
imp 9756 17021
imp 17022 89
imp 17023 89
all 17024
imp 17025 89
imp 9752 17026
imp 17027 89
imp 17017 17028
imp 17029 89
imp 9747 2234
* 2130 1747
+ 17032 1
= 17033 2027
imp 17034 89
imp 9756 17035
imp 17036 89
imp 17037 89
all 17038
imp 17039 89
imp 9752 17040
imp 17041 89
imp 17031 17042
imp 17043 89
imp 9747 2162
* 2130 2159
+ 17046 1
= 17047 5197
imp 17048 89
imp 9756 17049
imp 17050 89
imp 17051 89
all 17052
imp 17053 89
imp 9752 17054
imp 17055 89
imp 17045 17056
imp 17057 89
= 9758 2051
imp 17059 89
imp 9756 17060
imp 17061 89
imp 17062 89
all 17063
imp 17064 89
imp 9752 17065
imp 17066 89
imp 9748 17067
imp 17068 89
imp 9747 2264
* 2130 400
+ 17071 1
= 17072 2191
imp 17073 89
imp 9756 17074
imp 17075 89
imp 17076 89
all 17077
imp 17078 89
imp 9752 17079
imp 17080 89
imp 17070 17081
imp 17082 89
imp 9747 1441
* 2130 395
+ 17085 1
= 17086 2060
imp 17087 89
imp 9756 17088
imp 17089 89
imp 17090 89
all 17091
imp 17092 89
imp 9752 17093
imp 17094 89
imp 17084 17095
imp 17096 89
imp 9747 1442
* 2130 127
+ 17099 1
= 17100 2089
imp 17101 89
imp 9756 17102
imp 17103 89
imp 17104 89
all 17105
imp 17106 89
imp 9752 17107
imp 17108 89
imp 17098 17109
imp 17110 89
= 395 1747
= 2164 1721
imp 17113 89
imp 2367 17114
imp 17115 89
imp 17116 89
imp 17112 17117
imp 17118 89
imp 1871 17119
imp 7124 17120
imp 8888 17121
imp 9871 17122
imp 8944 17123
imp 8906 17124
imp 8926 17125
imp 17111 17126
imp 17097 17127
imp 17083 17128
imp 17069 17129
imp 17058 17130
imp 17044 17131
imp 17030 17132
imp 9746 17133
imp 17016 17134
imp 9670 17135
imp 9659 17136
imp 9345 17137
imp 9637 17138
all 17139
imp 10023 14946
all 17141
all 17142
all 17143
imp 10065 2187
* 2238 2161
+ 17146 1
= 17147 1946
imp 17148 89
imp 10074 17149
imp 17150 89
imp 17151 89
all 17152
imp 17153 89
imp 10070 17154
imp 17155 89
imp 17145 17156
imp 17157 89
imp 10065 2219
* 2238 2203
+ 17160 1
= 17161 1992
imp 17162 89
imp 10074 17163
imp 17164 89
imp 17165 89
all 17166
imp 17167 89
imp 10070 17168
imp 17169 89
imp 17159 17170
imp 17171 89
imp 10065 2160
* 2238 2164
+ 17174 1
= 17175 2027
imp 17176 89
imp 10074 17177
imp 17178 89
imp 17179 89
all 17180
imp 17181 89
imp 10070 17182
imp 17183 89
imp 17173 17184
imp 17185 89
= 10076 5197
imp 17187 89
imp 10074 17188
imp 17189 89
imp 17190 89
all 17191
imp 17192 89
imp 10070 17193
imp 17194 89
imp 10066 17195
imp 17196 89
imp 10065 1615
* 2238 511
+ 17199 1
= 17200 2051
imp 17201 89
imp 10074 17202
imp 17203 89
imp 17204 89
all 17205
imp 17206 89
imp 10070 17207
imp 17208 89
imp 17198 17209
imp 17210 89
imp 10065 1440
* 2238 309
+ 17213 1
= 17214 2191
imp 17215 89
imp 10074 17216
imp 17217 89
imp 17218 89
all 17219
imp 17220 89
imp 10070 17221
imp 17222 89
imp 17212 17223
imp 17224 89
imp 10065 1463
* 2238 252
+ 17227 1
= 17228 2060
imp 17229 89
imp 10074 17230
imp 17231 89
imp 17232 89
all 17233
imp 17234 89
imp 10070 17235
imp 17236 89
imp 17226 17237
imp 17238 89
= 2169 2161
imp 17240 89
imp 4014 17241
imp 17242 89
imp 17243 89
imp 10899 17244
imp 17245 89
imp 9884 17246
imp 7289 17247
imp 7384 17248
imp 10189 17249
imp 9226 17250
imp 9262 17251
imp 9244 17252
imp 17239 17253
imp 17225 17254
imp 17211 17255
imp 17197 17256
imp 17186 17257
imp 17172 17258
imp 17158 17259
imp 10064 17260
imp 17144 17261
imp 9988 17262
imp 9977 17263
imp 9637 17264
imp 9955 17265
all 17266
all 17267
imp 10353 16253
all 17269
all 17270
all 17271
imp 10395 2162
* 2089 2159
+ 17274 1
= 17275 1817
imp 17276 89
imp 10404 17277
imp 17278 89
imp 17279 89
all 17280
imp 17281 89
imp 10400 17282
imp 17283 89
imp 17273 17284
imp 17285 89
imp 10395 2204
* 2089 1721
+ 17288 1
= 17289 1946
imp 17290 89
imp 10404 17291
imp 17292 89
imp 17293 89
all 17294
imp 17295 89
imp 10400 17296
imp 17297 89
imp 17287 17298
imp 17299 89
imp 10395 7465
* 2089 2169
+ 17302 1
= 17303 1992
imp 17304 89
imp 10404 17305
imp 17306 89
imp 17307 89
all 17308
imp 17309 89
imp 10400 17310
imp 17311 89
imp 17301 17312
imp 17313 89
= 10406 2027
imp 17315 89
imp 10404 17316
imp 17317 89
imp 17318 89
all 17319
imp 17320 89
imp 10400 17321
imp 17322 89
imp 10396 17323
imp 17324 89
imp 10395 2234
* 2089 1747
+ 17327 1
= 17328 5197
imp 17329 89
imp 10404 17330
imp 17331 89
imp 17332 89
all 17333
imp 17334 89
imp 10400 17335
imp 17336 89
imp 17326 17337
imp 17338 89
imp 10395 2264
* 2089 400
+ 17341 1
= 17342 2051
imp 17343 89
imp 10404 17344
imp 17345 89
imp 17346 89
all 17347
imp 17348 89
imp 10400 17349
imp 17350 89
imp 17340 17351
imp 17352 89
imp 10395 1441
* 2089 395
+ 17355 1
= 17356 2191
imp 17357 89
imp 10404 17358
imp 17359 89
imp 17360 89
all 17361
imp 17362 89
imp 10400 17363
imp 17364 89
imp 17354 17365
imp 17366 89
= 112 2130
imp 1616 17368
= 2342 2238
imp 17370 89
all 17371
imp 17372 89
imp 17373 89
imp 2341 17374
imp 17375 89
imp 1622 17376
imp 17377 89
imp 17369 17378
imp 17379 89
imp 11243 89
imp 11269 17381
imp 17382 89
imp 17383 89
imp 11256 17384
imp 17385 89
imp 10214 17386
imp 7919 17387
imp 2366 17388
imp 17380 17389
imp 9568 17390
imp 8926 17391
imp 8944 17392
imp 17367 17393
imp 17353 17394
imp 17339 17395
imp 17325 17396
imp 17314 17397
imp 17300 17398
imp 17286 17399
imp 10394 17400
imp 17272 17401
imp 10318 17402
imp 10307 17403
imp 9955 17404
imp 10285 17405
all 17406
all 17407
all 17408
imp 10705 3357
imp 10694 17410
all 17411
all 17412
all 17413
imp 10736 2160
* 2060 2164
+ 17416 1
= 17417 1934
imp 17418 89
imp 10745 17419
imp 17420 89
imp 17421 89
all 17422
imp 17423 89
imp 10741 17424
imp 17425 89
imp 17415 17426
imp 17427 89
imp 10736 2187
* 2060 2161
+ 17430 1
= 17431 1817
imp 17432 89
imp 10745 17433
imp 17434 89
imp 17435 89
all 17436
imp 17437 89
imp 10741 17438
imp 17439 89
imp 17429 17440
imp 17441 89
imp 10736 9444
* 2060 2127
+ 17444 1
= 17445 1946
imp 17446 89
imp 10745 17447
imp 17448 89
imp 17449 89
all 17450
imp 17451 89
imp 10741 17452
imp 17453 89
imp 17443 17454
imp 17455 89
= 10747 1992
imp 17457 89
imp 10745 17458
imp 17459 89
imp 17460 89
all 17461
imp 17462 89
imp 10741 17463
imp 17464 89
imp 10737 17465
imp 17466 89
imp 10736 2219
* 2060 2203
+ 17469 1
= 17470 2027
imp 17471 89
imp 10745 17472
imp 17473 89
imp 17474 89
all 17475
imp 17476 89
imp 10741 17477
imp 17478 89
imp 17468 17479
imp 17480 89
imp 10736 1615
* 2060 511
+ 17483 1
= 17484 5197
imp 17485 89
imp 10745 17486
imp 17487 89
imp 17488 89
all 17489
imp 17490 89
imp 10741 17491
imp 17492 89
imp 17482 17493
imp 17494 89
imp 10736 1440
* 2060 309
+ 17497 1
= 17498 2051
imp 17499 89
imp 10745 17500
imp 17501 89
imp 17502 89
all 17503
imp 17504 89
imp 10741 17505
imp 17506 89
imp 17496 17507
imp 17508 89
= 112 2238
imp 1616 17510
= 2342 2089
imp 17512 89
all 17513
imp 17514 89
imp 17515 89
imp 2341 17516
imp 17517 89
imp 1622 17518
imp 17519 89
imp 17511 17520
imp 17521 89
imp 11623 3552
imp 17523 89
imp 17524 89
imp 11610 17525
imp 17526 89
imp 7780 17527
imp 2379 17528
imp 10558 17529
imp 17522 17530
imp 11242 17531
imp 9244 17532
imp 9226 17533
imp 17509 17534
imp 17495 17535
imp 17481 17536
imp 17467 17537
imp 17456 17538
imp 17442 17539
imp 17428 17540
imp 10735 17541
imp 17414 17542
imp 10659 17543
imp 10648 17544
imp 10285 17545
imp 10626 17546
all 17547
all 17548
all 17549
all 17550
imp 11067 3357
imp 11056 17552
all 17553
all 17554
all 17555
imp 11098 7465
* 2191 2169
+ 17558 1
= 17559 1802
imp 17560 89
imp 11107 17561
imp 17562 89
imp 17563 89
all 17564
imp 17565 89
imp 11103 17566
imp 17567 89
imp 17557 17568
imp 17569 89
imp 11098 2162
* 2191 2159
+ 17572 1
= 17573 1934
imp 17574 89
imp 11107 17575
imp 17576 89
imp 17577 89
all 17578
imp 17579 89
imp 11103 17580
imp 17581 89
imp 17571 17582
imp 17583 89
imp 11098 9747
* 2191 2130
+ 17586 1
= 17587 1817
imp 17588 89
imp 11107 17589
imp 17590 89
imp 17591 89
all 17592
imp 17593 89
imp 11103 17594
imp 17595 89
imp 17585 17596
imp 17597 89
= 11109 1946
imp 17599 89
imp 11107 17600
imp 17601 89
imp 17602 89
all 17603
imp 17604 89
imp 11103 17605
imp 17606 89
imp 11099 17607
imp 17608 89
imp 11098 2204
* 2191 1721
+ 17611 1
= 17612 1992
imp 17613 89
imp 11107 17614
imp 17615 89
imp 17616 89
all 17617
imp 17618 89
imp 11103 17619
imp 17620 89
imp 17610 17621
imp 17622 89
imp 11098 2234
* 2191 1747
+ 17625 1
= 17626 2027
imp 17627 89
imp 11107 17628
imp 17629 89
imp 17630 89
all 17631
imp 17632 89
imp 11103 17633
imp 17634 89
imp 17624 17635
imp 17636 89
imp 11098 2264
* 2191 400
+ 17639 1
= 17640 5197
imp 17641 89
imp 11107 17642
imp 17643 89
imp 17644 89
all 17645
imp 17646 89
imp 11103 17647
imp 17648 89
imp 17638 17649
imp 17650 89
= 252 2161
imp 1616 17652
= 2306 2159
imp 17654 89
all 17655
imp 17656 89
imp 17657 89
imp 2305 17658
imp 17659 89
imp 1622 17660
imp 17661 89
imp 17653 17662
imp 17663 89
= 112 2089
imp 1616 17665
= 2342 2060
imp 17667 89
all 17668
imp 17669 89
imp 17670 89
imp 2341 17671
imp 17672 89
imp 1622 17673
imp 17674 89
imp 17666 17675
imp 17676 89
imp 11964 3555
imp 17678 89
imp 2391 17679
imp 10923 17680
imp 10911 17681
imp 17677 17682
imp 11596 17683
imp 17664 17684
imp 9568 17685
imp 17651 17686
imp 17637 17687
imp 17623 17688
imp 17609 17689
imp 17598 17690
imp 17584 17691
imp 17570 17692
imp 11097 17693
imp 17556 17694
imp 11021 17695
imp 11010 17696
imp 10626 17697
imp 10988 17698
all 17699
all 17700
all 17701
all 17702
all 17703
imp 11421 3357
imp 11410 17705
all 17706
all 17707
all 17708
imp 11452 9444
* 2051 2127
+ 17711 1
= 17712 1787
imp 17713 89
imp 11461 17714
imp 17715 89
imp 17716 89
all 17717
imp 17718 89
imp 11457 17719
imp 17720 89
imp 17710 17721
imp 17722 89
imp 11452 2160
* 2051 2164
+ 17725 1
= 17726 1802
imp 17727 89
imp 11461 17728
imp 17729 89
imp 17730 89
all 17731
imp 17732 89
imp 11457 17733
imp 17734 89
imp 17724 17735
imp 17736 89
imp 11452 10065
* 2051 2238
+ 17739 1
= 17740 1934
imp 17741 89
imp 11461 17742
imp 17743 89
imp 17744 89
all 17745
imp 17746 89
imp 11457 17747
imp 17748 89
imp 17738 17749
imp 17750 89
= 11463 1817
imp 17752 89
imp 11461 17753
imp 17754 89
imp 17755 89
all 17756
imp 17757 89
imp 11457 17758
imp 17759 89
imp 11453 17760
imp 17761 89
imp 11452 2187
* 2051 2161
+ 17764 1
= 17765 1946
imp 17766 89
imp 11461 17767
imp 17768 89
imp 17769 89
all 17770
imp 17771 89
imp 11457 17772
imp 17773 89
imp 17763 17774
imp 17775 89
imp 11452 2219
* 2051 2203
+ 17778 1
= 17779 1992
imp 17780 89
imp 11461 17781
imp 17782 89
imp 17783 89
all 17784
imp 17785 89
imp 11457 17786
imp 17787 89
imp 17777 17788
imp 17789 89
imp 11452 1615
* 2051 511
+ 17792 1
= 17793 2027
imp 17794 89
imp 11461 17795
imp 17796 89
imp 17797 89
all 17798
imp 17799 89
imp 11457 17800
imp 17801 89
imp 17791 17802
imp 17803 89
= 395 2169
imp 1616 17805
= 2287 2127
imp 17807 89
all 17808
imp 17809 89
imp 17810 89
imp 2286 17811
imp 17812 89
imp 1622 17813
imp 17814 89
imp 17806 17815
imp 17816 89
= 252 2159
imp 1616 17818
= 2306 2164
imp 17820 89
all 17821
imp 17822 89
imp 17823 89
imp 2305 17824
imp 17825 89
imp 1622 17826
imp 17827 89
imp 17819 17828
imp 17829 89
= 112 2060
imp 1616 17831
= 2342 2191
imp 17833 89
all 17834
imp 17835 89
imp 17836 89
imp 2341 17837
imp 17838 89
imp 1622 17839
imp 17840 89
imp 17832 17841
imp 17842 89
imp 7863 3557
imp 11281 17844
imp 11268 17845
imp 17843 17846
imp 11950 17847
imp 17830 17848
imp 17817 17849
imp 17804 17850
imp 17790 17851
imp 17776 17852
imp 17762 17853
imp 17751 17854
imp 17737 17855
imp 17723 17856
imp 11451 17857
imp 17709 17858
imp 11375 17859
imp 11364 17860
imp 10988 17861
imp 11342 17862
all 17863
all 17864
all 17865
all 17866
all 17867
all 17868
imp 11775 3357
imp 11764 17870
all 17871
all 17872
all 17873
imp 11806 9747
* 5197 2130
+ 17876 1
= 17877 9006
imp 17878 89
imp 11815 17879
imp 17880 89
imp 17881 89
all 17882
imp 17883 89
imp 11811 17884
imp 17885 89
imp 17875 17886
imp 17887 89
imp 11806 7465
* 5197 2169
+ 17890 1
= 17891 1787
imp 17892 89
imp 11815 17893
imp 17894 89
imp 17895 89
all 17896
imp 17897 89
imp 11811 17898
imp 17899 89
imp 17889 17900
imp 17901 89
imp 11806 10395
* 5197 2089
+ 17904 1
= 17905 1802
imp 17906 89
imp 11815 17907
imp 17908 89
imp 17909 89
all 17910
imp 17911 89
imp 11811 17912
imp 17913 89
imp 17903 17914
imp 17915 89
= 11817 1934
imp 17917 89
imp 11815 17918
imp 17919 89
imp 17920 89
all 17921
imp 17922 89
imp 11811 17923
imp 17924 89
imp 11807 17925
imp 17926 89
imp 11806 2162
* 5197 2159
+ 17929 1
= 17930 1817
imp 17931 89
imp 11815 17932
imp 17933 89
imp 17934 89
all 17935
imp 17936 89
imp 11811 17937
imp 17938 89
imp 17928 17939
imp 17940 89
imp 11806 2204
* 5197 1721
+ 17943 1
= 17944 1946
imp 17945 89
imp 11815 17946
imp 17947 89
imp 17948 89
all 17949
imp 17950 89
imp 11811 17951
imp 17952 89
imp 17942 17953
imp 17954 89
= 395 2127
imp 1616 17956
= 2287 2130
imp 17958 89
all 17959
imp 17960 89
imp 17961 89
imp 2286 17962
imp 17963 89
imp 1622 17964
imp 17965 89
imp 17957 17966
imp 17967 89
= 252 2164
imp 1616 17969
= 2306 2169
imp 17971 89
all 17972
imp 17973 89
imp 17974 89
imp 2305 17975
imp 17976 89
imp 1622 17977
imp 17978 89
imp 17970 17979
imp 17980 89
= 112 2191
imp 1616 17982
= 2342 2051
imp 17984 89
all 17985
imp 17986 89
imp 17987 89
imp 2341 17988
imp 17989 89
imp 1622 17990
imp 17991 89
imp 17983 17992
imp 17993 89
imp 11635 3578
imp 11622 17995
imp 17994 17996
imp 12292 17997
imp 17981 17998
imp 17968 17999
imp 11912 18000
imp 17955 18001
imp 17941 18002
imp 17927 18003
imp 17916 18004
imp 17902 18005
imp 17888 18006
imp 11805 18007
imp 17874 18008
imp 11729 18009
imp 11718 18010
imp 11342 18011
imp 11696 18012
all 18013
all 18014
all 18015
all 18016
all 18017
all 18018
all 18019
imp 12116 3357
imp 12105 18021
all 18022
all 18023
all 18024
imp 12147 10065
* 2027 2238
+ 18027 1
= 18028 9311
imp 18029 89
imp 12156 18030
imp 18031 89
imp 18032 89
all 18033
imp 18034 89
imp 12152 18035
imp 18036 89
imp 18026 18037
imp 18038 89
imp 12147 9444
* 2027 2127
+ 18041 1
= 18042 9006
imp 18043 89
imp 12156 18044
imp 18045 89
imp 18046 89
all 18047
imp 18048 89
imp 12152 18049
imp 18050 89
imp 18040 18051
imp 18052 89
imp 12147 10736
* 2027 2060
+ 18055 1
= 18056 1787
imp 18057 89
imp 12156 18058
imp 18059 89
imp 18060 89
all 18061
imp 18062 89
imp 12152 18063
imp 18064 89
imp 18054 18065
imp 18066 89
= 12158 1802
imp 18068 89
imp 12156 18069
imp 18070 89
imp 18071 89
all 18072
imp 18073 89
imp 12152 18074
imp 18075 89
imp 12148 18076
imp 18077 89
imp 12147 2160
* 2027 2164
+ 18080 1
= 18081 1934
imp 18082 89
imp 12156 18083
imp 18084 89
imp 18085 89
all 18086
imp 18087 89
imp 12152 18088
imp 18089 89
imp 18079 18090
imp 18091 89
= 395 2130
imp 1616 18093
= 2287 2238
imp 18095 89
all 18096
imp 18097 89
imp 18098 89
imp 2286 18099
imp 18100 89
imp 1622 18101
imp 18102 89
imp 18094 18103
imp 18104 89
= 252 2169
imp 1616 18106
= 2306 2127
imp 18108 89
all 18109
imp 18110 89
imp 18111 89
imp 2305 18112
imp 18113 89
imp 1622 18114
imp 18115 89
imp 18107 18116
imp 18117 89
= 112 2051
imp 1616 18119
= 2342 5197
imp 18121 89
all 18122
imp 18123 89
imp 18124 89
imp 2341 18125
imp 18126 89
imp 1622 18127
imp 18128 89
imp 18120 18129
imp 18130 89
imp 11976 3579
imp 18131 18132
imp 12621 18133
imp 18118 18134
imp 18105 18135
imp 12253 18136
imp 12239 18137
imp 18092 18138
imp 18078 18139
imp 18067 18140
imp 18053 18141
imp 18039 18142
imp 12146 18143
imp 18025 18144
imp 12070 18145
imp 12059 18146
imp 11696 18147
imp 12037 18148
all 18149
all 18150
all 18151
all 18152
all 18153
all 18154
all 18155
all 18156
imp 12445 3357
imp 12434 18158
all 18159
all 18160
all 18161
imp 12476 10395
* 1992 2089
+ 18164 1
= 18165 9603
imp 18166 89
imp 12485 18167
imp 18168 89
imp 18169 89
all 18170
imp 18171 89
imp 12481 18172
imp 18173 89
imp 18163 18174
imp 18175 89
imp 12476 9747
* 1992 2130
+ 18178 1
= 18179 9311
imp 18180 89
imp 12485 18181
imp 18182 89
imp 18183 89
all 18184
imp 18185 89
imp 12481 18186
imp 18187 89
imp 18177 18188
imp 18189 89
imp 12476 11098
* 1992 2191
+ 18192 1
= 18193 9006
imp 18194 89
imp 12485 18195
imp 18196 89
imp 18197 89
all 18198
imp 18199 89
imp 12481 18200
imp 18201 89
imp 18191 18202
imp 18203 89
= 12487 1787
imp 18205 89
imp 12485 18206
imp 18207 89
imp 18208 89
all 18209
imp 18210 89
imp 12481 18211
imp 18212 89
imp 12477 18213
imp 18214 89
= 395 2238
imp 1616 18216
= 2287 2089
imp 18218 89
all 18219
imp 18220 89
imp 18221 89
imp 2286 18222
imp 18223 89
imp 1622 18224
imp 18225 89
imp 18217 18226
imp 18227 89
= 127 2060
imp 1616 18229
= 2324 2191
imp 18231 89
all 18232
imp 18233 89
imp 18234 89
imp 2323 18235
imp 18236 89
imp 1622 18237
imp 18238 89
imp 18230 18239
imp 18240 89
= 112 5197
imp 1616 18242
= 2342 2027
imp 18244 89
all 18245
imp 18246 89
imp 18247 89
imp 2341 18248
imp 18249 89
imp 1622 18250
imp 18251 89
imp 18243 18252
imp 18253 89
imp 18254 3580
imp 18241 18255
imp 10873 18256
imp 18228 18257
imp 12582 18258
imp 12568 18259
imp 12554 18260
imp 18215 18261
imp 18204 18262
imp 18190 18263
imp 18176 18264
imp 12475 18265
imp 18162 18266
imp 12399 18267
imp 12388 18268
imp 12037 18269
imp 12366 18270
all 18271
all 18272
all 18273
all 18274
all 18275
all 18276
all 18277
all 18278
all 18279
imp 12761 3357
imp 12750 18281
all 18282
all 18283
all 18284
imp 12792 10736
* 1946 2060
+ 18287 1
= 18288 9921
imp 18289 89
imp 12801 18290
imp 18291 89
imp 18292 89
all 18293
imp 18294 89
imp 12797 18295
imp 18296 89
imp 18286 18297
imp 18298 89
imp 12792 10065
* 1946 2238
+ 18301 1
= 18302 9603
imp 18303 89
imp 12801 18304
imp 18305 89
imp 18306 89
all 18307
imp 18308 89
imp 12797 18309
imp 18310 89
imp 18300 18311
imp 18312 89
imp 12792 11452
* 1946 2051
+ 18315 1
= 18316 9311
imp 18317 89
imp 12801 18318
imp 18319 89
imp 18320 89
all 18321
imp 18322 89
imp 12797 18323
imp 18324 89
imp 18314 18325
imp 18326 89
= 127 2191
imp 1616 18328
= 2324 2051
imp 18330 89
all 18331
imp 18332 89
imp 18333 89
imp 2323 18334
imp 18335 89
imp 1622 18336
imp 18337 89
imp 18329 18338
imp 18339 89
imp 18340 3581
imp 11230 18341
imp 11217 18342
imp 12898 18343
imp 12884 18344
imp 12870 18345
imp 12856 18346
imp 18327 18347
imp 18313 18348
imp 18299 18349
imp 12791 18350
imp 18285 18351
imp 12715 18352
imp 12704 18353
imp 12366 18354
imp 12682 18355
all 18356
all 18357
all 18358
all 18359
all 18360
all 18361
all 18362
all 18363
all 18364
all 18365
imp 13064 3357
imp 13053 18367
all 18368
all 18369
all 18370
imp 13095 11098
* 1817 2191
+ 18373 1
= 18374 10251
imp 18375 89
imp 13104 18376
imp 18377 89
imp 18378 89
all 18379
imp 18380 89
imp 13100 18381
imp 18382 89
imp 18372 18383
imp 18384 89
imp 13095 10395
* 1817 2089
+ 18387 1
= 18388 9921
imp 18389 89
imp 13104 18390
imp 18391 89
imp 18392 89
all 18393
imp 18394 89
imp 13100 18395
imp 18396 89
imp 18386 18397
imp 18398 89
imp 11584 3582
imp 11571 18400
imp 13201 18401
imp 13187 18402
imp 13173 18403
imp 13159 18404
imp 13145 18405
imp 18399 18406
imp 18385 18407
imp 13094 18408
imp 18371 18409
imp 13018 18410
imp 13007 18411
imp 12682 18412
imp 12985 18413
all 18414
all 18415
all 18416
all 18417
all 18418
all 18419
all 18420
all 18421
all 18422
all 18423
all 18424
imp 13354 3357
imp 13343 18426
all 18427
all 18428
all 18429
imp 13385 11452
* 1934 2051
+ 18432 1
= 18433 10592
imp 18434 89
imp 13394 18435
imp 18436 89
imp 18437 89
all 18438
imp 18439 89
imp 13390 18440
imp 18441 89
imp 18431 18442
imp 18443 89
imp 11925 3583
imp 13491 18445
imp 13477 18446
imp 13463 18447
imp 13449 18448
imp 13435 18449
imp 13421 18450
imp 18444 18451
imp 13384 18452
imp 18430 18453
imp 13308 18454
imp 13297 18455
imp 12985 18456
imp 13275 18457
all 18458
all 18459
all 18460
all 18461
all 18462
all 18463
all 18464
all 18465
all 18466
all 18467
all 18468
all 18469
imp 13631 3357
imp 13620 18471
all 18472
all 18473
all 18474
+ 12407 1
= 18476 12725
imp 18477 89
all 18478
imp 18479 89
+ 12730 9006
= 17 18481
imp 18482 89
all 18483
imp 18484 89
imp 18485 89
imp 18480 18486
imp 18487 89
imp 18488 89
imp 12722 18489
imp 18490 89
imp 18491 89
imp 232 18492
imp 18493 89
imp 18494 89
all 18495
imp 18496 89
imp 18497 89
all 18498
imp 18499 89
= 1934 0
imp 18501 2162
= 304 1802
imp 18503 89
all 18504
imp 18505 89
= 7 1787
imp 18507 89
all 18508
imp 18509 89
* 1802 2159
+ 18511 1
= 18512 10954
imp 18513 89
imp 18510 18514
imp 18515 89
imp 18516 89
all 18517
imp 18518 89
imp 18506 18519
imp 18520 89
imp 18502 18521
imp 18522 89
imp 18501 2187
* 1802 2161
+ 18525 1
= 18526 10592
imp 18527 89
imp 18510 18528
imp 18529 89
imp 18530 89
all 18531
imp 18532 89
imp 18506 18533
imp 18534 89
imp 18524 18535
imp 18536 89
imp 18501 2204
* 1802 1721
+ 18539 1
= 18540 10251
imp 18541 89
imp 18510 18542
imp 18543 89
imp 18544 89
all 18545
imp 18546 89
imp 18506 18547
imp 18548 89
imp 18538 18549
imp 18550 89
imp 18501 2219
* 1802 2203
+ 18553 1
= 18554 9921
imp 18555 89
imp 18510 18556
imp 18557 89
imp 18558 89
all 18559
imp 18560 89
imp 18506 18561
imp 18562 89
imp 18552 18563
imp 18564 89
imp 18501 2234
* 1802 1747
+ 18567 1
= 18568 9603
imp 18569 89
imp 18510 18570
imp 18571 89
imp 18572 89
all 18573
imp 18574 89
imp 18506 18575
imp 18576 89
imp 18566 18577
imp 18578 89
imp 18501 1615
* 1802 511
+ 18581 1
= 18582 9311
imp 18583 89
imp 18510 18584
imp 18585 89
imp 18586 89
all 18587
imp 18588 89
imp 18506 18589
imp 18590 89
imp 18580 18591
imp 18592 89
imp 18501 2264
* 1802 400
+ 18595 1
= 18596 9006
imp 18597 89
imp 18510 18598
imp 18599 89
imp 18600 89
all 18601
imp 18602 89
imp 18506 18603
imp 18604 89
imp 18594 18605
imp 18606 89
imp 18607 3584
imp 18593 18608
imp 18579 18609
imp 18565 18610
imp 18551 18611
imp 18537 18612
imp 18523 18613
imp 18500 18614
imp 18475 18615
imp 13585 18616
imp 13574 18617
imp 13275 18618
imp 13552 18619
all 18620
all 18621
all 18622
all 18623
all 18624
all 18625
all 18626
all 18627
all 18628
all 18629
all 18630
all 18631
all 18632
= 169 11308
imp 18634 89
all 18635
imp 18636 89
imp 18637 1741
all 18638
all 18639
s 10592
* 18641 5
s 18642
= 2059 18643
imp 18644 89
all 18645
imp 18646 89
* 1 18643
+ 18648 252
= 17 18649
imp 18650 89
all 18651
imp 18652 89
imp 18653 89
imp 18647 18654
imp 18655 89
imp 18656 89
imp 18640 18657
imp 18658 89
imp 18659 89
imp 232 18660
imp 18661 89
imp 18662 89
all 18663
imp 18664 89
imp 18665 89
all 18666
imp 18667 89
imp 13843 3357
imp 18668 18669
all 18670
all 18671
all 18672
= 2129 13028
imp 18674 89
all 18675
imp 18676 89
+ 13033 2127
= 17 18678
imp 18679 89
all 18680
imp 18681 89
imp 18682 89
imp 18677 18683
imp 18684 89
imp 18685 89
imp 13025 18686
imp 18687 89
imp 18688 89
imp 232 18689
imp 18690 89
imp 18691 89
all 18692
imp 18693 89
imp 18694 89
all 18695
imp 18696 89
imp 13925 3584
imp 13914 18698
imp 13903 18699
imp 13892 18700
imp 13881 18701
imp 13870 18702
imp 13859 18703
imp 18697 18704
imp 18673 18705
imp 13832 18706
imp 13821 18707
imp 13552 18708
imp 13799 18709
all 18710
all 18711
all 18712
all 18713
all 18714
all 18715
all 18716
all 18717
all 18718
all 18719
all 18720
all 18721
all 18722
all 18723
imp 13563 13264
imp 13252 18725
imp 1775 18726
all 18727
all 18728
all 18729
all 18730
all 18731
all 18732
all 18733
all 18734
imp 15526 3357
imp 2088 18736
all 18737
all 18738
all 18739
= 2267 9603
imp 18741 89
imp 2173 18742
imp 18743 89
imp 18744 89
all 18745
imp 18746 89
imp 2168 18747
imp 18748 89
imp 2265 18749
imp 18750 89
imp 18751 3584
imp 14087 18752
imp 14076 18753
imp 14065 18754
imp 14054 18755
imp 14043 18756
imp 14032 18757
imp 2158 18758
imp 18740 18759
imp 18735 18760
imp 14010 18761
imp 13799 18762
imp 13988 18763
all 18764
all 18765
all 18766
all 18767
all 18768
all 18769
all 18770
all 18771
all 18772
all 18773
all 18774
all 18775
all 18776
all 18777
all 18778
imp 14161 13788
imp 13776 18780
imp 1775 18781
all 18782
all 18783
all 18784
all 18785
all 18786
all 18787
all 18788
all 18789
= 2252 10251
imp 18791 89
imp 2173 18792
imp 18793 89
imp 18794 89
all 18795
imp 18796 89
imp 2168 18797
imp 18798 89
imp 2250 18799
imp 18800 89
imp 18801 3585
imp 14238 18802
imp 14227 18803
imp 14216 18804
imp 14205 18805
imp 14194 18806
imp 2158 18807
imp 3577 18808
imp 14183 18809
imp 18790 18810
imp 13988 18811
imp 14150 18812
all 18813
all 18814
all 18815
all 18816
all 18817
all 18818
all 18819
all 18820
all 18821
all 18822
all 18823
all 18824
all 18825
all 18826
all 18827
all 18828
= 2237 10954
imp 18830 89
imp 2173 18831
imp 18832 89
imp 18833 89
all 18834
imp 18835 89
imp 2168 18836
imp 18837 89
imp 2235 18838
imp 18839 89
imp 18840 3586
imp 14389 18841
imp 14378 18842
imp 14367 18843
imp 14356 18844
imp 2158 18845
imp 3577 18846
imp 14345 18847
imp 14334 18848
imp 14150 18849
imp 14301 18850
all 18851
all 18852
all 18853
all 18854
all 18855
all 18856
all 18857
all 18858
all 18859
all 18860
all 18861
all 18862
all 18863
all 18864
all 18865
all 18866
all 18867
= 1816 13954
imp 18869 89
imp 1784 18870
imp 18871 89
imp 18872 89
all 18873
imp 18874 89
imp 1780 18875
imp 18876 89
imp 1814 18877
imp 18878 89
imp 18879 1910
imp 14323 18880
imp 14429 18881
imp 1775 18882
all 18883
all 18884
all 18885
all 18886
all 18887
all 18888
all 18889
all 18890
imp 13965 14474
imp 1775 18892
all 18893
all 18894
all 18895
all 18896
all 18897
all 18898
all 18899
all 18900
= 2222 11662
imp 18902 89
imp 2173 18903
imp 18904 89
imp 18905 89
all 18906
imp 18907 89
imp 2168 18908
imp 18909 89
imp 2220 18910
imp 18911 89
imp 18912 3587
imp 14517 18913
imp 14506 18914
imp 14495 18915
imp 2158 18916
imp 3577 18917
imp 18901 18918
imp 14473 18919
imp 14451 18920
imp 18891 18921
all 18922
all 18923
all 18924
all 18925
all 18926
all 18927
all 18928
all 18929
all 18930
all 18931
all 18932
all 18933
all 18934
all 18935
all 18936
all 18937
all 18938
all 18939
imp 14323 1958
imp 14429 18941
imp 1775 18942
all 18943
all 18944
all 18945
all 18946
all 18947
all 18948
all 18949
all 18950
imp 14278 14590
imp 1775 18952
all 18953
all 18954
all 18955
all 18956
all 18957
all 18958
all 18959
all 18960
imp 14323 2039
imp 2026 18962
imp 1775 18963
all 18964
all 18965
all 18966
all 18967
all 18968
all 18969
all 18970
all 18971
= 2207 12332
imp 18973 89
imp 2173 18974
imp 18975 89
imp 18976 89
all 18977
imp 18978 89
imp 2168 18979
imp 18980 89
imp 2205 18981
imp 18982 89
imp 18983 3588
imp 14622 18984
imp 14611 18985
imp 2158 18986
imp 3577 18987
imp 18972 18988
imp 18961 18989
imp 18951 18990
imp 14568 18991
all 18992
all 18993
all 18994
all 18995
all 18996
all 18997
all 18998
all 18999
all 19000
all 19001
all 19002
all 19003
all 19004
all 19005
all 19006
all 19007
all 19008
all 19009
all 19010
imp 14589 1911
imp 14662 19012
imp 1775 19013
all 19014
all 19015
all 19016
all 19017
all 19018
all 19019
all 19020
all 19021
imp 14557 1959
imp 1775 19023
all 19024
all 19025
all 19026
all 19027
all 19028
all 19029
all 19030
all 19031
= 2190 12951
imp 19033 89
imp 2173 19034
imp 19035 89
imp 19036 89
all 19037
imp 19038 89
imp 2168 19039
imp 19040 89
imp 2188 19041
imp 19042 89
imp 19043 3589
imp 14705 19044
imp 2158 19045
imp 3577 19046
imp 2050 19047
imp 14694 19048
imp 19032 19049
imp 19022 19050
all 19051
all 19052
all 19053
all 19054
all 19055
all 19056
all 19057
all 19058
all 19059
all 19060
all 19061
all 19062
all 19063
all 19064
all 19065
all 19066
all 19067
all 19068
all 19069
all 19070
v n54
= 1786 19072
imp 19073 89
imp 1784 19074
imp 19075 89
imp 19076 89
all 19077
imp 19078 89
imp 1780 19079
imp 19080 89
imp 1776 19081
imp 19082 89
imp 19083 1912
imp 1775 19084
all 19085
all 19086
all 19087
all 19088
all 19089
all 19090
all 19091
all 19092
= 1801 19072
imp 19094 89
imp 1784 19095
imp 19096 89
imp 19097 89
all 19098
imp 19099 89
imp 1780 19100
imp 19101 89
imp 1799 19102
imp 19103 89
imp 19104 2004
imp 1980 19105
imp 1775 19106
all 19107
all 19108
all 19109
all 19110
all 19111
all 19112
all 19113
all 19114
= 2175 13518
imp 19116 89
imp 2173 19117
imp 19118 89
imp 19119 89
all 19120
imp 19121 89
imp 2168 19122
imp 19123 89
imp 2163 19124
imp 19125 89
imp 19126 3590
imp 2158 19127
imp 3577 19128
imp 2050 19129
imp 19115 19130
imp 1969 19131
imp 19093 19132
all 19133
all 19134
all 19135
all 19136
all 19137
all 19138
all 19139
all 19140
all 19141
all 19142
all 19143
all 19144
all 19145
all 19146
all 19147
all 19148
all 19149
all 19150
all 19151
all 19152
all 19153
spec 3619 2051 4717
spec 19154 2191 19155
spec 19071 2060 19156
spec 19011 2089 19157
spec 18940 2238 19158
spec 18868 2130 19159
spec 18829 2127 19160
spec 18779 2169 19161
spec 18724 2164 19162
spec 18633 511 19163
spec 18470 309 19164
spec 18425 2203 19165
spec 18366 2159 19166
spec 18280 252 19167
spec 18157 112 19168
spec 18020 5 19169
spec 17869 400 19170
spec 17704 395 19171
spec 17551 1747 19172
spec 17409 2161 19173
spec 17268 127 19174
spec 17140 17 19175
spec 17012 1 19176
mp 9040 19177 4717
mp 1922 19178 4717
mp 9062 19179 4717
mp 9073 19180 4717
mp 16884 19181 4717
mp 7464 19182 4717
mp 16880 19183 4717
mp 16866 19184 4717
mp 16852 19185 4717
mp 16838 19186 4717
mp 8028 19187 4717
mp 7515 19188 4717
mp 16827 19189 4717
mp 8906 19190 4717
mp 8888 19191 4717
mp 8926 19192 4717
mp 9226 19193 4717
mp 7740 19194 4717
mp 8875 19195 4717
mp 2113 19196 4717
mp 16811 4717 4717
intro 19198
intro 19199
mp 16813 19197 19200
intro 19201
dne 19202
mp 16807 4717 4717
intro 19204
intro 19205
mp 16809 19203 19206
intro 19207
dne 19208
mp 16807 4717 19209
intro 19210
gen 19211
mp 8678 8680 19212
intro 19213
dne 19214
mp 16806 4717 19215
intro 19216
gen 19217
mp 16789 16805 19218
intro 19219
dne 19220
mp 16773 4717 19221
intro 19222
gen 19223
mp 8678 8680 19224
intro 19225
dne 19226
mp 16772 4717 19227
intro 19228
gen 19229
mp 16770 16771 19230
intro 19231
dne 19232
mp 16754 4717 19233
intro 19234
gen 19235
mp 8678 8680 19236
intro 19237
dne 19238
mp 16753 4717 19239
intro 19240
gen 19241
mp 16751 16752 19242
intro 19243
dne 19244
mp 5806 4717 19245
intro 19246
gen 19247
mp 8678 8680 19248
intro 19249
dne 19250
mp 5805 4717 19251
intro 19252
gen 19253
mp 16734 16735 19254
intro 19255
dne 19256
mp 5773 4717 19257
intro 19258
gen 19259
mp 8678 8680 19260
intro 19261
dne 19262
mp 5747 4717 19263
intro 19264
gen 19265
mp 16709 16710 19266
intro 19267
dne 19268
intro 19269
imp 191 505
+ 355 1
= 19272 2161
imp 19273 89
imp 292 19274
imp 19275 89
imp 19276 89
all 19277
imp 19278 89
imp 308 19279
imp 19280 89
imp 19271 19281
imp 19282 89
= 2301 1750
imp 19284 89
all 19285
imp 19286 89
+ 1755 395
= 17 19288
imp 19289 89
all 19290
imp 19291 89
imp 19292 89
imp 19287 19293
imp 19294 89
imp 19295 89
imp 1744 19296
imp 19297 89
imp 19298 89
imp 232 19299
imp 19300 89
imp 19301 89
all 19302
imp 19303 89
imp 19304 89
all 19305
imp 19306 89
= 330 1750
imp 19308 89
all 19309
imp 19310 89
+ 1755 112
= 17 19312
imp 19313 89
all 19314
imp 19315 89
imp 19316 89
imp 19311 19317
imp 19318 89
imp 19319 89
imp 1744 19320
imp 19321 89
imp 19322 89
imp 232 19323
imp 19324 89
imp 19325 89
all 19326
imp 19327 89
imp 19328 89
all 19329
imp 19330 89
imp 19331 3227
imp 19307 19332
= 169 2161
imp 19334 89
all 19335
imp 19336 89
imp 19337 1741
all 19338
all 19339
* 8909 5
s 19341
= 563 19342
imp 19343 89
all 19344
imp 19345 89
* 1 19342
+ 19347 127
= 17 19348
imp 19349 89
all 19350
imp 19351 89
imp 19352 89
imp 19346 19353
imp 19354 89
imp 19355 89
imp 19340 19356
imp 19357 89
imp 19358 89
imp 232 19359
imp 19360 89
imp 19361 89
all 19362
imp 19363 89
imp 19364 89
all 19365
imp 19366 89
= 330 19342
imp 19368 89
all 19369
imp 19370 89
+ 19347 112
= 17 19372
imp 19373 89
all 19374
imp 19375 89
imp 19376 89
imp 19371 19377
imp 19378 89
imp 19379 89
imp 19340 19380
imp 19381 89
imp 19382 89
imp 232 19383
imp 19384 89
imp 19385 89
all 19386
imp 19387 89
imp 19388 89
all 19389
imp 19390 89
imp 19391 104
imp 19367 19392
all 19393
spec 8270 395 8271
spec 19394 17 19395
spec 19333 252 19396
mp 3288 19397 4717
mp 3264 19398 4717
subst 19283 17 252 19399 4717
mp 16696 19270 19400
intro 19401
intro 19402
intro 19403
intro 19404
intro 19405
intro 19406
gen 19407
gen 19408
gen 19409
gen 19410
gen 19411
gen 19412
intro 19413
intro 19414
intro 19415
intro 19416
intro 19417
gen 19418
gen 19419
gen 19420
gen 19421
gen 19422
gen 19423
gen 19424
gen 19425
mp 3913 16683 19426
intro 19427
= 16685 2161
imp 19429 89
imp 2986 19430
imp 19431 89
imp 19432 89
all 19433
imp 19434 89
imp 2982 19435
imp 19436 89
imp 16684 19437
imp 19438 89
= 16721 2164
imp 19440 89
imp 16719 19441
imp 19442 89
imp 19443 89
all 19444
imp 19445 89
imp 16715 19446
imp 19447 89
imp 16711 19448
imp 19449 89
imp 19450 89
all 19451
spec 8817 309 8818
= 16738 2169
imp 19454 89
imp 6763 19455
imp 19456 89
imp 19457 89
all 19458
imp 19459 89
imp 6759 19460
imp 19461 89
imp 16736 19462
imp 19463 89
imp 19464 89
all 19465
spec 8848 511 8849
= 16757 2127
imp 19468 89
imp 7059 19469
imp 19470 89
imp 19471 89
all 19472
imp 19473 89
imp 7055 19474
imp 19475 89
imp 16755 19476
imp 19477 89
imp 19478 89
all 19479
spec 16803 2203 16804
= 127 395
imp 19482 89
imp 16807 19483
imp 19484 89
imp 19485 89
imp 7372 19486
= 9116 2238
imp 19488 89
imp 7474 19489
imp 19490 89
imp 19491 89
all 19492
imp 19493 89
imp 7470 19494
imp 19495 89
imp 9114 19496
imp 19497 89
= 7504 2089
imp 19499 89
imp 7474 19500
imp 19501 89
imp 19502 89
all 19503
imp 19504 89
imp 7470 19505
imp 19506 89
imp 7502 19507
imp 19508 89
= 16855 2191
imp 19510 89
imp 7474 19511
imp 19512 89
imp 19513 89
all 19514
imp 19515 89
imp 7470 19516
imp 19517 89
imp 16853 19518
imp 19519 89
= 16841 2051
imp 19521 89
imp 7474 19522
imp 19523 89
imp 19524 89
all 19525
imp 19526 89
imp 7470 19527
imp 19528 89
imp 16839 19529
imp 19530 89
= 16919 5197
imp 19532 89
imp 9453 19533
imp 19534 89
imp 19535 89
all 19536
imp 19537 89
imp 9449 19538
imp 19539 89
imp 16917 19540
imp 19541 89
= 16905 2051
imp 19543 89
imp 9453 19544
imp 19545 89
imp 19546 89
all 19547
imp 19548 89
imp 9449 19549
imp 19550 89
imp 16903 19551
imp 19552 89
= 16944 2191
imp 19554 89
imp 9453 19555
imp 19556 89
imp 19557 89
all 19558
imp 19559 89
imp 9449 19560
imp 19561 89
imp 16942 19562
imp 19563 89
= 16958 2060
imp 19565 89
imp 9453 19566
imp 19567 89
imp 19568 89
all 19569
imp 19570 89
imp 9449 19571
imp 19572 89
imp 16956 19573
imp 19574 89
= 9455 2089
imp 19576 89
imp 9453 19577
imp 19578 89
imp 19579 89
all 19580
imp 19581 89
imp 9449 19582
imp 19583 89
imp 9445 19584
imp 19585 89
= 112 511
= 252 309
imp 19588 89
imp 16986 19589
imp 19590 89
imp 19591 89
imp 19587 19592
imp 19593 89
imp 5785 19594
imp 9568 19595
imp 3191 19596
imp 9275 19597
imp 6631 19598
imp 9244 19599
imp 9262 19600
imp 16983 19601
imp 19586 19602
imp 19575 19603
imp 19564 19604
imp 19553 19605
imp 19542 19606
imp 16902 19607
imp 9443 19608
imp 16888 19609
imp 9378 19610
imp 9367 19611
imp 9040 19612
imp 9345 19613
= 17047 2027
imp 19615 89
imp 9756 19616
imp 19617 89
imp 19618 89
all 19619
imp 19620 89
imp 9752 19621
imp 19622 89
imp 17045 19623
imp 19624 89
= 17033 5197
imp 19626 89
imp 9756 19627
imp 19628 89
imp 19629 89
all 19630
imp 19631 89
imp 9752 19632
imp 19633 89
imp 17031 19634
imp 19635 89
= 17072 2051
imp 19637 89
imp 9756 19638
imp 19639 89
imp 19640 89
all 19641
imp 19642 89
imp 9752 19643
imp 19644 89
imp 17070 19645
imp 19646 89
= 17086 2191
imp 19648 89
imp 9756 19649
imp 19650 89
imp 19651 89
all 19652
imp 19653 89
imp 9752 19654
imp 19655 89
imp 17084 19656
imp 19657 89
= 9758 2060
imp 19659 89
imp 9756 19660
imp 19661 89
imp 19662 89
all 19663
imp 19664 89
imp 9752 19665
imp 19666 89
imp 9748 19667
imp 19668 89
= 5 2169
imp 1616 19670
= 1645 2127
imp 19672 89
all 19673
imp 19674 89
imp 19675 89
imp 1644 19676
imp 19677 89
imp 1622 19678
imp 19679 89
imp 19671 19680
imp 19681 89
= 127 1747
= 5 1721
= 395 400
imp 19685 89
imp 19684 19686
imp 19687 89
imp 19688 89
imp 19683 19689
imp 19690 89
imp 1871 19691
imp 19682 19692
imp 7740 19693
imp 8888 19694
imp 8906 19695
imp 8944 19696
imp 8926 19697
imp 17111 19698
imp 19669 19699
imp 19658 19700
imp 19647 19701
imp 19636 19702
imp 19625 19703
imp 17030 19704
imp 9746 19705
imp 17016 19706
imp 9670 19707
imp 9659 19708
imp 9345 19709
imp 9637 19710
all 19711
= 17175 1992
imp 19713 89
imp 10074 19714
imp 19715 89
imp 19716 89
all 19717
imp 19718 89
imp 10070 19719
imp 19720 89
imp 17173 19721
imp 19722 89
= 17161 2027
imp 19724 89
imp 10074 19725
imp 19726 89
imp 19727 89
all 19728
imp 19729 89
imp 10070 19730
imp 19731 89
imp 17159 19732
imp 19733 89
= 17200 5197
imp 19735 89
imp 10074 19736
imp 19737 89
imp 19738 89
all 19739
imp 19740 89
imp 10070 19741
imp 19742 89
imp 17198 19743
imp 19744 89
= 17214 2051
imp 19746 89
imp 10074 19747
imp 19748 89
imp 19749 89
all 19750
imp 19751 89
imp 10070 19752
imp 19753 89
imp 17212 19754
imp 19755 89
= 10076 2191
imp 19757 89
imp 10074 19758
imp 19759 89
imp 19760 89
all 19761
imp 19762 89
imp 10070 19763
imp 19764 89
imp 10066 19765
imp 19766 89
imp 1616 6000
= 1645 2130
imp 19769 89
all 19770
imp 19771 89
imp 19772 89
imp 1644 19773
imp 19774 89
imp 1622 19775
imp 19776 89
imp 19768 19777
imp 19778 89
= 309 511
imp 19780 89
imp 16008 19781
imp 19782 89
imp 19783 89
imp 10899 19784
imp 19785 89
imp 9884 19786
imp 19779 19787
imp 7112 19788
imp 6631 19789
imp 9262 19790
imp 9226 19791
imp 9244 19792
imp 17239 19793
imp 19767 19794
imp 19756 19795
imp 19745 19796
imp 19734 19797
imp 19723 19798
imp 17158 19799
imp 10064 19800
imp 17144 19801
imp 9988 19802
imp 9977 19803
imp 9637 19804
imp 9955 19805
all 19806
all 19807
= 17303 1946
imp 19809 89
imp 10404 19810
imp 19811 89
imp 19812 89
all 19813
imp 19814 89
imp 10400 19815
imp 19816 89
imp 17301 19817
imp 19818 89
= 17289 1992
imp 19820 89
imp 10404 19821
imp 19822 89
imp 19823 89
all 19824
imp 19825 89
imp 10400 19826
imp 19827 89
imp 17287 19828
imp 19829 89
= 17328 2027
imp 19831 89
imp 10404 19832
imp 19833 89
imp 19834 89
all 19835
imp 19836 89
imp 10400 19837
imp 19838 89
imp 17326 19839
imp 19840 89
= 17342 5197
imp 19842 89
imp 10404 19843
imp 19844 89
imp 19845 89
all 19846
imp 19847 89
imp 10400 19848
imp 19849 89
imp 17340 19850
imp 19851 89
= 10406 2051
imp 19853 89
imp 10404 19854
imp 19855 89
imp 19856 89
all 19857
imp 19858 89
imp 10400 19859
imp 19860 89
imp 10396 19861
imp 19862 89
imp 1616 19587
= 2342 1747
imp 19865 89
all 19866
imp 19867 89
imp 19868 89
imp 2341 19869
imp 19870 89
imp 1622 19871
imp 19872 89
imp 19864 19873
imp 19874 89
imp 1616 5995
= 1645 2238
imp 19877 89
all 19878
imp 19879 89
imp 19880 89
imp 1644 19881
imp 19882 89
imp 1622 19883
imp 19884 89
imp 19876 19885
imp 19886 89
= 5 2159
imp 2336 89
imp 19888 19889
imp 19890 89
imp 19891 89
imp 11256 19892
imp 19893 89
imp 10214 19894
imp 19887 19895
imp 7277 19896
imp 19875 19897
imp 8926 19898
imp 9568 19899
imp 8944 19900
imp 17367 19901
imp 19863 19902
imp 19852 19903
imp 19841 19904
imp 19830 19905
imp 19819 19906
imp 17286 19907
imp 10394 19908
imp 17272 19909
imp 10318 19910
imp 10307 19911
imp 9955 19912
imp 10285 19913
all 19914
all 19915
all 19916
= 17445 1817
imp 19918 89
imp 10745 19919
imp 19920 89
imp 19921 89
all 19922
imp 19923 89
imp 10741 19924
imp 19925 89
imp 17443 19926
imp 19927 89
= 17431 1946
imp 19929 89
imp 10745 19930
imp 19931 89
imp 19932 89
all 19933
imp 19934 89
imp 10741 19935
imp 19936 89
imp 17429 19937
imp 19938 89
= 17470 1992
imp 19940 89
imp 10745 19941
imp 19942 89
imp 19943 89
all 19944
imp 19945 89
imp 10741 19946
imp 19947 89
imp 17468 19948
imp 19949 89
= 17484 2027
imp 19951 89
imp 10745 19952
imp 19953 89
imp 19954 89
all 19955
imp 19956 89
imp 10741 19957
imp 19958 89
imp 17482 19959
imp 19960 89
= 10747 5197
imp 19962 89
imp 10745 19963
imp 19964 89
imp 19965 89
all 19966
imp 19967 89
imp 10741 19968
imp 19969 89
imp 10737 19970
imp 19971 89
= 127 1721
imp 1616 19973
= 2324 2161
imp 19975 89
all 19976
imp 19977 89
imp 19978 89
imp 2323 19979
imp 19980 89
imp 1622 19981
imp 19982 89
imp 19974 19983
imp 19984 89
imp 1616 5990
= 1645 2089
imp 19987 89
all 19988
imp 19989 89
imp 19990 89
imp 1644 19991
imp 19992 89
imp 1622 19993
imp 19994 89
imp 19986 19995
imp 19996 89
imp 15124 3552
imp 19998 89
imp 19999 89
imp 11610 20000
imp 20001 89
imp 7780 20002
imp 19997 20003
imp 7384 20004
imp 2353 20005
imp 19985 20006
imp 9871 20007
imp 9226 20008
imp 17509 20009
imp 19972 20010
imp 19961 20011
imp 19950 20012
imp 19939 20013
imp 19928 20014
imp 17428 20015
imp 10735 20016
imp 17414 20017
imp 10659 20018
imp 10648 20019
imp 10285 20020
imp 10626 20021
all 20022
all 20023
all 20024
all 20025
= 17587 1934
imp 20027 89
imp 11107 20028
imp 20029 89
imp 20030 89
all 20031
imp 20032 89
imp 11103 20033
imp 20034 89
imp 17585 20035
imp 20036 89
= 17573 1817
imp 20038 89
imp 11107 20039
imp 20040 89
imp 20041 89
all 20042
imp 20043 89
imp 11103 20044
imp 20045 89
imp 17571 20046
imp 20047 89
= 17612 1946
imp 20049 89
imp 11107 20050
imp 20051 89
imp 20052 89
all 20053
imp 20054 89
imp 11103 20055
imp 20056 89
imp 17610 20057
imp 20058 89
= 17626 1992
imp 20060 89
imp 11107 20061
imp 20062 89
imp 20063 89
all 20064
imp 20065 89
imp 11103 20066
imp 20067 89
imp 17624 20068
imp 20069 89
= 11109 2027
imp 20071 89
imp 11107 20072
imp 20073 89
imp 20074 89
all 20075
imp 20076 89
imp 11103 20077
imp 20078 89
imp 11099 20079
imp 20080 89
= 127 2161
imp 1616 20082
= 2324 2159
imp 20084 89
all 20085
imp 20086 89
imp 20087 89
imp 2323 20088
imp 20089 89
imp 1622 20090
imp 20091 89
imp 20083 20092
imp 20093 89
imp 1616 5985
= 1645 2060
imp 20096 89
all 20097
imp 20098 89
imp 20099 89
imp 1644 20100
imp 20101 89
imp 1622 20102
imp 20103 89
imp 20095 20104
imp 20105 89
imp 20106 17680
imp 2366 20107
imp 10202 20108
imp 20094 20109
imp 10873 20110
imp 9568 20111
imp 17651 20112
imp 20081 20113
imp 20070 20114
imp 20059 20115
imp 20048 20116
imp 20037 20117
imp 17570 20118
imp 11097 20119
imp 17556 20120
imp 11021 20121
imp 11010 20122
imp 10626 20123
imp 10988 20124
all 20125
all 20126
all 20127
all 20128
all 20129
= 17740 1802
imp 20131 89
imp 11461 20132
imp 20133 89
imp 20134 89
all 20135
imp 20136 89
imp 11457 20137
imp 20138 89
imp 17738 20139
imp 20140 89
= 17726 1934
imp 20142 89
imp 11461 20143
imp 20144 89
imp 20145 89
all 20146
imp 20147 89
imp 11457 20148
imp 20149 89
imp 17724 20150
imp 20151 89
= 17765 1817
imp 20153 89
imp 11461 20154
imp 20155 89
imp 20156 89
all 20157
imp 20158 89
imp 11457 20159
imp 20160 89
imp 17763 20161
imp 20162 89
= 17779 1946
imp 20164 89
imp 11461 20165
imp 20166 89
imp 20167 89
all 20168
imp 20169 89
imp 11457 20170
imp 20171 89
imp 17777 20172
imp 20173 89
= 11463 1992
imp 20175 89
imp 11461 20176
imp 20177 89
imp 20178 89
all 20179
imp 20180 89
imp 11457 20181
imp 20182 89
imp 11453 20183
imp 20184 89
imp 1616 6070
= 1645 2191
imp 20187 89
all 20188
imp 20189 89
imp 20190 89
imp 1644 20191
imp 20192 89
imp 1622 20193
imp 20194 89
imp 20186 20195
imp 20196 89
imp 20197 17844
imp 10558 20198
imp 10545 20199
imp 10532 20200
imp 11230 20201
imp 17817 20202
imp 17804 20203
imp 20185 20204
imp 20174 20205
imp 20163 20206
imp 20152 20207
imp 20141 20208
imp 17723 20209
imp 11451 20210
imp 17709 20211
imp 11375 20212
imp 11364 20213
imp 10988 20214
imp 11342 20215
all 20216
all 20217
all 20218
all 20219
all 20220
all 20221
= 17905 1787
imp 20223 89
imp 11815 20224
imp 20225 89
imp 20226 89
all 20227
imp 20228 89
imp 11811 20229
imp 20230 89
imp 17903 20231
imp 20232 89
= 17891 1802
imp 20234 89
imp 11815 20235
imp 20236 89
imp 20237 89
all 20238
imp 20239 89
imp 11811 20240
imp 20241 89
imp 17889 20242
imp 20243 89
= 17930 1934
imp 20245 89
imp 11815 20246
imp 20247 89
imp 20248 89
all 20249
imp 20250 89
imp 11811 20251
imp 20252 89
imp 17928 20253
imp 20254 89
= 17944 1817
imp 20256 89
imp 11815 20257
imp 20258 89
imp 20259 89
all 20260
imp 20261 89
imp 11811 20262
imp 20263 89
imp 17942 20264
imp 20265 89
= 11817 1946
imp 20267 89
imp 11815 20268
imp 20269 89
imp 20270 89
all 20271
imp 20272 89
imp 11811 20273
imp 20274 89
imp 11807 20275
imp 20276 89
imp 1616 6154
= 1645 2051
imp 20279 89
all 20280
imp 20281 89
imp 20282 89
imp 1644 20283
imp 20284 89
imp 1622 20285
imp 20286 89
imp 20278 20287
imp 20288 89
imp 20289 3578
imp 10911 20290
imp 10898 20291
imp 10885 20292
imp 11584 20293
imp 17968 20294
imp 11912 20295
imp 20277 20296
imp 20266 20297
imp 20255 20298
imp 20244 20299
imp 20233 20300
imp 17888 20301
imp 11805 20302
imp 17874 20303
imp 11729 20304
imp 11718 20305
imp 11342 20306
imp 11696 20307
all 20308
all 20309
all 20310
all 20311
all 20312
all 20313
all 20314
= 18056 9006
imp 20316 89
imp 12156 20317
imp 20318 89
imp 20319 89
all 20320
imp 20321 89
imp 12152 20322
imp 20323 89
imp 18054 20324
imp 20325 89
= 18042 1787
imp 20327 89
imp 12156 20328
imp 20329 89
imp 20330 89
all 20331
imp 20332 89
imp 12152 20333
imp 20334 89
imp 18040 20335
imp 20336 89
= 18081 1802
imp 20338 89
imp 12156 20339
imp 20340 89
imp 20341 89
all 20342
imp 20343 89
imp 12152 20344
imp 20345 89
imp 18079 20346
imp 20347 89
imp 12147 2187
* 2027 2161
+ 20350 1
= 20351 1934
imp 20352 89
imp 12156 20353
imp 20354 89
imp 20355 89
all 20356
imp 20357 89
imp 12152 20358
imp 20359 89
imp 20349 20360
imp 20361 89
imp 11268 3579
imp 11255 20363
imp 11242 20364
imp 11938 20365
imp 18105 20366
imp 12253 20367
imp 12239 20368
imp 20362 20369
imp 20348 20370
imp 20337 20371
imp 20326 20372
imp 18039 20373
imp 12146 20374
imp 18025 20375
imp 12070 20376
imp 12059 20377
imp 11696 20378
imp 12037 20379
all 20380
all 20381
all 20382
all 20383
all 20384
all 20385
all 20386
all 20387
= 18193 9311
imp 20389 89
imp 12485 20390
imp 20391 89
imp 20392 89
all 20393
imp 20394 89
imp 12481 20395
imp 20396 89
imp 18191 20397
imp 20398 89
= 18179 9006
imp 20400 89
imp 12485 20401
imp 20402 89
imp 20403 89
all 20404
imp 20405 89
imp 12481 20406
imp 20407 89
imp 18177 20408
imp 20409 89
imp 12476 7465
* 1992 2169
+ 20412 1
= 20413 1787
imp 20414 89
imp 12485 20415
imp 20416 89
imp 20417 89
all 20418
imp 20419 89
imp 12481 20420
imp 20421 89
imp 20411 20422
imp 20423 89
imp 11609 3580
imp 11596 20425
imp 12279 20426
imp 18228 20427
imp 12582 20428
imp 12568 20429
imp 12554 20430
imp 20424 20431
imp 20410 20432
imp 20399 20433
imp 18176 20434
imp 12475 20435
imp 18162 20436
imp 12399 20437
imp 12388 20438
imp 12037 20439
imp 12366 20440
all 20441
all 20442
all 20443
all 20444
all 20445
all 20446
all 20447
all 20448
all 20449
= 18316 9603
imp 20451 89
imp 12801 20452
imp 20453 89
imp 20454 89
all 20455
imp 20456 89
imp 12797 20457
imp 20458 89
imp 18314 20459
imp 20460 89
= 18302 9311
imp 20462 89
imp 12801 20463
imp 20464 89
imp 20465 89
all 20466
imp 20467 89
imp 12797 20468
imp 20469 89
imp 18300 20470
imp 20471 89
imp 11950 3581
imp 12608 20473
imp 11217 20474
imp 12898 20475
imp 12884 20476
imp 12870 20477
imp 12856 20478
imp 20472 20479
imp 20461 20480
imp 18299 20481
imp 12791 20482
imp 18285 20483
imp 12715 20484
imp 12704 20485
imp 12366 20486
imp 12682 20487
all 20488
all 20489
all 20490
all 20491
all 20492
all 20493
all 20494
all 20495
all 20496
all 20497
imp 13095 11806
* 1817 5197
+ 20500 1
= 20501 9921
imp 20502 89
imp 13104 20503
imp 20504 89
imp 20505 89
all 20506
imp 20507 89
imp 13100 20508
imp 20509 89
imp 20499 20510
imp 20511 89
imp 12924 3582
imp 11571 20513
imp 13201 20514
imp 13187 20515
imp 13173 20516
imp 13159 20517
imp 13145 20518
imp 20512 20519
imp 18385 20520
imp 13094 20521
imp 18371 20522
imp 13018 20523
imp 13007 20524
imp 12682 20525
imp 12985 20526
all 20527
all 20528
all 20529
all 20530
all 20531
all 20532
all 20533
all 20534
all 20535
all 20536
all 20537
spec 18470 2203 19164
spec 20538 309 20539
spec 20498 252 20540
spec 20450 112 20541
spec 20388 2159 20542
spec 20315 5 20543
spec 20222 400 20544
spec 20130 1747 20545
spec 20026 395 20546
spec 19917 127 20547
spec 19808 17 20548
spec 19712 2161 20549
spec 19614 1 20550
mp 9040 20551 4717
mp 1922 20552 4717
mp 9062 20553 4717
mp 9073 20554 4717
mp 16884 20555 4717
mp 7464 20556 4717
mp 16880 20557 4717
mp 19531 20558 4717
mp 19520 20559 4717
mp 7487 20560 4717
mp 19509 20561 4717
mp 19498 20562 4717
mp 16827 20563 4717
mp 8906 20564 4717
mp 8926 20565 4717
mp 8888 20566 4717
mp 7740 20567 4717
mp 8875 20568 4717
mp 9226 20569 4717
mp 2113 20570 4717
mp 19485 4717 4717
intro 20572
intro 20573
mp 19487 20571 20574
intro 20575
dne 20576
mp 19484 20577 19206
intro 20578
dne 20579
mp 16807 4717 20580
intro 20581
gen 20582
mp 8678 8680 20583
intro 20584
dne 20585
mp 16806 4717 20586
intro 20587
gen 20588
mp 16789 16805 20589
intro 20590
dne 20591
mp 16773 4717 20592
intro 20593
gen 20594
mp 8678 8680 20595
intro 20596
dne 20597
mp 16772 4717 20598
intro 20599
gen 20600
mp 19480 19481 20601
intro 20602
dne 20603
mp 16754 4717 20604
intro 20605
gen 20606
mp 8678 8680 20607
intro 20608
dne 20609
mp 16753 4717 20610
intro 20611
gen 20612
mp 19466 19467 20613
intro 20614
dne 20615
mp 5806 4717 20616
intro 20617
gen 20618
mp 8678 8680 20619
intro 20620
dne 20621
mp 5805 4717 20622
intro 20623
gen 20624
mp 19452 19453 20625
intro 20626
dne 20627
mp 5773 4717 20628
intro 20629
gen 20630
mp 8678 8680 20631
intro 20632
dne 20633
mp 5747 4717 20634
intro 20635
gen 20636
mp 16709 16710 20637
intro 20638
dne 20639
intro 20640
= 19272 2159
imp 20642 89
imp 292 20643
imp 20644 89
imp 20645 89
all 20646
imp 20647 89
imp 308 20648
imp 20649 89
imp 19271 20650
imp 20651 89
subst 20652 17 252 19399 4717
mp 19439 20641 20653
intro 20654
intro 20655
intro 20656
intro 20657
intro 20658
intro 20659
gen 20660
gen 20661
gen 20662
gen 20663
gen 20664
gen 20665
intro 20666
intro 20667
intro 20668
intro 20669
intro 20670
gen 20671
gen 20672
gen 20673
gen 20674
gen 20675
gen 20676
gen 20677
gen 20678
mp 3879 19428 20679
intro 20680
= 2301 127
imp 20682 89
all 20683
imp 20684 89
imp 5785 191
imp 3496 20686
imp 20685 20687
imp 3485 20688
imp 4482 1741
all 20690
all 20691
* 2952 5
s 20693
= 2282 20694
imp 20695 89
all 20696
imp 20697 89
* 1 20694
+ 20699 309
= 17 20700
imp 20701 89
all 20702
imp 20703 89
imp 20704 89
imp 20698 20705
imp 20706 89
imp 20707 89
imp 20692 20708
imp 20709 89
imp 20710 89
imp 232 20711
imp 20712 89
imp 20713 89
all 20714
imp 20715 89
imp 20716 89
all 20717
imp 20718 89
= 2282 252
imp 20720 89
all 20721
imp 20722 89
imp 1463 393
= 7 395
imp 20725 89
all 20726
imp 20727 89
* 252 17
+ 20729 1
= 20730 309
imp 20731 89
imp 20728 20732
imp 20733 89
imp 20734 89
all 20735
imp 20736 89
imp 2593 20737
imp 20738 89
imp 20724 20739
imp 20740 89
imp 20741 3357
imp 20723 20742
imp 20719 20743
all 20744
= 2953 112
imp 20746 89
all 20747
imp 20748 89
imp 3299 3357
imp 20749 20750
imp 3288 20751
all 20752
all 20753
= 1746 112
imp 20755 89
all 20756
imp 20757 89
imp 3432 3357
imp 20758 20759
imp 2859 20760
all 20761
all 20762
all 20763
spec 3834 127 4717
spec 20764 112 20765
spec 20754 17 20766
spec 20745 5 20767
spec 20689 1 20768
mp 2859 20769 4717
= 330 3460
imp 20771 89
all 20772
imp 20773 89
+ 3465 112
= 17 20775
imp 20776 89
all 20777
imp 20778 89
imp 20779 89
imp 20774 20780
imp 20781 89
imp 20782 89
imp 3458 20783
imp 20784 89
imp 20785 89
imp 232 20786
imp 20787 89
imp 20788 89
all 20789
imp 20790 89
imp 20791 89
all 20792
imp 20793 89
= 2301 5
imp 20795 89
all 20796
imp 20797 89
imp 20794 20798
spec 20799 17 4717
mp 2859 20800 4717
mp 3828 20770 20801
mp 2870 20802 4717
mp 2113 20803 4717
intro 20804
intro 20805
intro 20806
gen 20807
gen 20808
gen 20809
intro 20810
gen 20811
gen 20812
mp 3844 20681 20813
intro 20814
imp 505 297
* 112 0
+ 20817 1
= 20818 252
imp 20819 89
imp 1360 20820
imp 20821 89
imp 20822 89
all 20823
imp 20824 89
imp 499 20825
imp 20826 89
imp 20816 20827
imp 20828 89
= 1563 395
imp 20830 89
imp 1561 20831
imp 20832 89
imp 20833 89
all 20834
imp 20835 89
imp 945 20836
imp 20837 89
imp 5324 20838
imp 20839 89
imp 20840 1569
imp 3496 20841
* 252 5
+ 20843 1
= 20844 309
imp 20845 89
imp 20728 20846
imp 20847 89
imp 20848 89
all 20849
imp 20850 89
imp 2593 20851
imp 20852 89
imp 1501 20853
imp 20854 89
imp 20855 104
imp 20741 20856
all 20857
= 2751 400
imp 20859 89
imp 1360 20860
imp 20861 89
imp 20862 89
all 20863
imp 20864 89
imp 499 20865
imp 20866 89
imp 2880 20867
imp 20868 89
imp 20869 104
imp 3299 20870
all 20871
all 20872
spec 2894 127 4717
spec 20873 17 20874
spec 20858 5 20875
spec 20842 0 20876
mp 2870 20877 4717
* 17 0
+ 20879 127
= 20880 127
imp 20881 89
imp 3828 20882
imp 20883 89
imp 1442 297
* 127 0
+ 20886 1
= 20887 395
imp 20888 89
imp 1561 20889
imp 20890 89
imp 20891 89
all 20892
imp 20893 89
imp 945 20894
imp 20895 89
imp 20885 20896
imp 20897 89
imp 20822 20898
imp 20833 20741
all 20900
= 1343 309
imp 20902 89
imp 1000 20903
imp 20904 89
imp 20905 3299
all 20906
all 20907
spec 1376 127 4717
spec 20908 17 20909
spec 20901 0 20910
spec 20899 127 20911
mp 3828 4717 4717
+ 20817 252
= 20914 1
+ 0 127
spec 3 127 4717
+ 1 252
= 20914 20918
mul0 17
law 20920
refl 20880
law 20922
subst 20919 20879 0 20921 20923
subst 20915 20916 127 20917 20924
mp 20881 20913 20925
intro 20926
mp 20884 20912 20927
mp 20829 20878 20928
subst 5312 5 0 20929 4717
mp 5297 5300 20930
intro 20931
intro 20932
intro 20933
intro 20934
gen 20935
gen 20936
gen 20937
gen 20938
gen 20939
mp 3835 20815 20940
intro 20941
= 16685 2159
imp 20943 89
imp 2986 20944
imp 20945 89
imp 20946 89
all 20947
imp 20948 89
imp 2982 20949
imp 20950 89
imp 16684 20951
imp 20952 89
= 5717 2159
imp 20954 89
imp 1784 20955
imp 20956 89
imp 20957 89
all 20958
imp 20959 89
imp 1780 20960
imp 20961 89
imp 5716 20962
imp 20963 89
imp 20964 89
all 20965
spec 8785 252 8786
imp 7372 19483
imp 20968 89
imp 20969 89
imp 16807 20970
= 9116 2089
imp 20972 89
imp 7474 20973
imp 20974 89
imp 20975 89
all 20976
imp 20977 89
imp 7470 20978
imp 20979 89
imp 9114 20980
imp 20981 89
= 16869 2051
imp 20983 89
imp 7474 20984
imp 20985 89
imp 20986 89
all 20987
imp 20988 89
imp 7470 20989
imp 20990 89
imp 16867 20991
imp 20992 89
= 16841 5197
imp 20994 89
imp 7474 20995
imp 20996 89
imp 20997 89
all 20998
imp 20999 89
imp 7470 21000
imp 21001 89
imp 16839 21002
imp 21003 89
= 16919 2027
imp 21005 89
imp 9453 21006
imp 21007 89
imp 21008 89
all 21009
imp 21010 89
imp 9449 21011
imp 21012 89
imp 16917 21013
imp 21014 89
= 16891 5197
imp 21016 89
imp 9453 21017
imp 21018 89
imp 21019 89
all 21020
imp 21021 89
imp 9449 21022
imp 21023 89
imp 16889 21024
imp 21025 89
= 9455 2060
imp 21027 89
imp 9453 21028
imp 21029 89
imp 21030 89
all 21031
imp 21032 89
imp 9449 21033
imp 21034 89
imp 9445 21035
imp 21036 89
imp 19587 19589
imp 21038 89
imp 21039 89
imp 16986 21040
imp 21041 89
imp 5785 21042
imp 3191 21043
imp 9568 21044
imp 9275 21045
imp 6631 21046
imp 9262 21047
imp 9244 21048
imp 16983 21049
imp 16969 21050
imp 21037 21051
imp 19564 21052
imp 19553 21053
imp 21026 21054
imp 21015 21055
imp 9443 21056
imp 16888 21057
imp 9378 21058
imp 9367 21059
imp 9040 21060
imp 9345 21061
= 17047 1992
imp 21063 89
imp 9756 21064
imp 21065 89
imp 21066 89
all 21067
imp 21068 89
imp 9752 21069
imp 21070 89
imp 17045 21071
imp 21072 89
= 17019 2027
imp 21074 89
imp 9756 21075
imp 21076 89
imp 21077 89
all 21078
imp 21079 89
imp 9752 21080
imp 21081 89
imp 17017 21082
imp 21083 89
= 9758 2191
imp 21085 89
imp 9756 21086
imp 21087 89
imp 21088 89
all 21089
imp 21090 89
imp 9752 21091
imp 21092 89
imp 9748 21093
imp 21094 89
imp 11269 19686
imp 21096 89
imp 21097 89
imp 17113 21098
imp 21099 89
imp 1871 21100
imp 7124 21101
imp 9871 21102
imp 8888 21103
imp 8906 21104
imp 8926 21105
imp 8944 21106
imp 17111 21107
imp 17097 21108
imp 21095 21109
imp 19647 21110
imp 19636 21111
imp 21084 21112
imp 21073 21113
imp 9746 21114
imp 17016 21115
imp 9670 21116
imp 9659 21117
imp 9345 21118
imp 9637 21119
all 21120
= 17175 1946
imp 21122 89
imp 10074 21123
imp 21124 89
imp 21125 89
all 21126
imp 21127 89
imp 10070 21128
imp 21129 89
imp 17173 21130
imp 21131 89
= 17147 1992
imp 21133 89
imp 10074 21134
imp 21135 89
imp 21136 89
all 21137
imp 21138 89
imp 10070 21139
imp 21140 89
imp 17145 21141
imp 21142 89
= 10076 2051
imp 21144 89
imp 10074 21145
imp 21146 89
imp 21147 89
all 21148
imp 21149 89
imp 10070 21150
imp 21151 89
imp 10066 21152
imp 21153 89
= 17 2127
imp 1616 21155
= 1628 2130
imp 21157 89
all 21158
imp 21159 89
imp 21160 89
imp 1626 21161
imp 21162 89
imp 1622 21163
imp 21164 89
imp 21156 21165
imp 21166 89
imp 11623 19781
imp 21168 89
imp 21169 89
imp 11610 21170
imp 21171 89
imp 9884 21172
imp 7289 21173
imp 21167 21174
imp 6631 21175
imp 9262 21176
imp 9244 21177
imp 9226 21178
imp 17239 21179
imp 17225 21180
imp 21154 21181
imp 19745 21182
imp 19734 21183
imp 21143 21184
imp 21132 21185
imp 10064 21186
imp 17144 21187
imp 9988 21188
imp 9977 21189
imp 9637 21190
imp 9955 21191
all 21192
all 21193
= 17303 1817
imp 21195 89
imp 10404 21196
imp 21197 89
imp 21198 89
all 21199
imp 21200 89
imp 10400 21201
imp 21202 89
imp 17301 21203
imp 21204 89
= 17275 1946
imp 21206 89
imp 10404 21207
imp 21208 89
imp 21209 89
all 21210
imp 21211 89
imp 10400 21212
imp 21213 89
imp 17273 21214
imp 21215 89
= 10406 5197
imp 21217 89
imp 10404 21218
imp 21219 89
imp 21220 89
all 21221
imp 21222 89
imp 10400 21223
imp 21224 89
imp 10396 21225
imp 21226 89
= 17 2130
imp 1616 21228
= 1628 2238
imp 21230 89
all 21231
imp 21232 89
imp 21233 89
imp 1626 21234
imp 21235 89
imp 1622 21236
imp 21237 89
imp 21229 21238
imp 21239 89
imp 19684 19889
imp 21241 89
imp 21242 89
imp 11964 21243
imp 21244 89
imp 10214 21245
imp 7919 21246
imp 21240 21247
imp 19875 21248
imp 8926 21249
imp 8944 21250
imp 9568 21251
imp 17367 21252
imp 17353 21253
imp 21227 21254
imp 19841 21255
imp 19830 21256
imp 21216 21257
imp 21205 21258
imp 10394 21259
imp 17272 21260
imp 10318 21261
imp 10307 21262
imp 9955 21263
imp 10285 21264
all 21265
all 21266
all 21267
= 17445 1934
imp 21269 89
imp 10745 21270
imp 21271 89
imp 21272 89
all 21273
imp 21274 89
imp 10741 21275
imp 21276 89
imp 17443 21277
imp 21278 89
= 17417 1817
imp 21280 89
imp 10745 21281
imp 21282 89
imp 21283 89
all 21284
imp 21285 89
imp 10741 21286
imp 21287 89
imp 17415 21288
imp 21289 89
= 10747 2027
imp 21291 89
imp 10745 21292
imp 21293 89
imp 21294 89
all 21295
imp 21296 89
imp 10741 21297
imp 21298 89
imp 10737 21299
imp 21300 89
= 17 2238
imp 1616 21302
= 1628 2089
imp 21304 89
all 21305
imp 21306 89
imp 21307 89
imp 1626 21308
imp 21309 89
imp 1622 21310
imp 21311 89
imp 21303 21312
imp 21313 89
= 17 2164
imp 16008 3552
imp 21316 89
imp 21317 89
imp 21315 21318
imp 21319 89
imp 7780 21320
imp 2379 21321
imp 21314 21322
imp 2353 21323
imp 19985 21324
imp 9226 21325
imp 9871 21326
imp 17509 21327
imp 17495 21328
imp 21301 21329
imp 19950 21330
imp 19939 21331
imp 21290 21332
imp 21279 21333
imp 10735 21334
imp 17414 21335
imp 10659 21336
imp 10648 21337
imp 10285 21338
imp 10626 21339
all 21340
all 21341
all 21342
all 21343
= 17587 1802
imp 21345 89
imp 11107 21346
imp 21347 89
imp 21348 89
all 21349
imp 21350 89
imp 11103 21351
imp 21352 89
imp 17585 21353
imp 21354 89
= 17559 1934
imp 21356 89
imp 11107 21357
imp 21358 89
imp 21359 89
all 21360
imp 21361 89
imp 11103 21362
imp 21363 89
imp 17557 21364
imp 21365 89
= 11109 1992
imp 21367 89
imp 11107 21368
imp 21369 89
imp 21370 89
all 21371
imp 21372 89
imp 11103 21373
imp 21374 89
imp 11099 21375
imp 21376 89
= 17 2089
imp 1616 21378
= 1628 2060
imp 21380 89
all 21381
imp 21382 89
imp 21383 89
imp 1626 21384
imp 21385 89
imp 1622 21386
imp 21387 89
imp 21379 21388
imp 21389 89
= 17 2169
imp 21391 3555
imp 21392 89
imp 2391 21393
imp 10923 21394
imp 21390 21395
imp 10202 21396
imp 20094 21397
imp 17981 21398
imp 10189 21399
imp 17651 21400
imp 17637 21401
imp 21377 21402
imp 20059 21403
imp 20048 21404
imp 21366 21405
imp 21355 21406
imp 11097 21407
imp 17556 21408
imp 11021 21409
imp 11010 21410
imp 10626 21411
imp 10988 21412
all 21413
all 21414
all 21415
all 21416
all 21417
= 17740 1787
imp 21419 89
imp 11461 21420
imp 21421 89
imp 21422 89
all 21423
imp 21424 89
imp 11457 21425
imp 21426 89
imp 17738 21427
imp 21428 89
= 17712 1802
imp 21430 89
imp 11461 21431
imp 21432 89
imp 21433 89
all 21434
imp 21435 89
imp 11457 21436
imp 21437 89
imp 17710 21438
imp 21439 89
= 11463 1946
imp 21441 89
imp 11461 21442
imp 21443 89
imp 21444 89
all 21445
imp 21446 89
imp 11457 21447
imp 21448 89
imp 11453 21449
imp 21450 89
= 17 2060
imp 1616 21452
= 1628 2191
imp 21454 89
all 21455
imp 21456 89
imp 21457 89
imp 1626 21458
imp 21459 89
imp 1622 21460
imp 21461 89
imp 21453 21462
imp 21463 89
imp 21464 17845
imp 10545 21465
imp 10532 21466
imp 18118 21467
imp 18105 21468
imp 17804 21469
imp 17790 21470
imp 21451 21471
imp 20163 21472
imp 20152 21473
imp 21440 21474
imp 21429 21475
imp 11451 21476
imp 17709 21477
imp 11375 21478
imp 11364 21479
imp 10988 21480
imp 11342 21481
all 21482
all 21483
all 21484
all 21485
all 21486
all 21487
= 17905 9006
imp 21489 89
imp 11815 21490
imp 21491 89
imp 21492 89
all 21493
imp 21494 89
imp 11811 21495
imp 21496 89
imp 17903 21497
imp 21498 89
= 17877 1787
imp 21500 89
imp 11815 21501
imp 21502 89
imp 21503 89
all 21504
imp 21505 89
imp 11811 21506
imp 21507 89
imp 17875 21508
imp 21509 89
= 11817 1817
imp 21511 89
imp 11815 21512
imp 21513 89
imp 21514 89
all 21515
imp 21516 89
imp 11811 21517
imp 21518 89
imp 11807 21519
imp 21520 89
= 17 2191
imp 1616 21522
= 1628 2051
imp 21524 89
all 21525
imp 21526 89
imp 21527 89
imp 1626 21528
imp 21529 89
imp 1622 21530
imp 21531 89
imp 21523 21532
imp 21533 89
imp 21534 17995
imp 10898 21535
imp 10885 21536
imp 10873 21537
imp 18228 21538
imp 11912 21539
imp 17955 21540
imp 21521 21541
imp 20255 21542
imp 20244 21543
imp 21510 21544
imp 21499 21545
imp 11805 21546
imp 17874 21547
imp 11729 21548
imp 11718 21549
imp 11342 21550
imp 11696 21551
all 21552
all 21553
all 21554
all 21555
all 21556
all 21557
all 21558
= 18056 9311
imp 21560 89
imp 12156 21561
imp 21562 89
imp 21563 89
all 21564
imp 21565 89
imp 12152 21566
imp 21567 89
imp 18054 21568
imp 21569 89
= 18028 9006
imp 21571 89
imp 12156 21572
imp 21573 89
imp 21574 89
all 21575
imp 21576 89
imp 12152 21577
imp 21578 89
imp 18026 21579
imp 21580 89
= 12158 1934
imp 21582 89
imp 12156 21583
imp 21584 89
imp 21585 89
all 21586
imp 21587 89
imp 12152 21588
imp 21589 89
imp 12148 21590
imp 21591 89
= 17 2051
imp 1616 21593
= 1628 5197
imp 21595 89
all 21596
imp 21597 89
imp 21598 89
imp 1626 21599
imp 21600 89
imp 1622 21601
imp 21602 89
imp 21594 21603
imp 21604 89
imp 21605 3579
imp 11255 21606
imp 11242 21607
imp 11230 21608
imp 11217 21609
imp 12253 21610
imp 12239 21611
imp 21592 21612
imp 20348 21613
imp 20337 21614
imp 21581 21615
imp 21570 21616
imp 12146 21617
imp 18025 21618
imp 12070 21619
imp 12059 21620
imp 11696 21621
imp 12037 21622
all 21623
all 21624
all 21625
all 21626
all 21627
all 21628
all 21629
all 21630
= 18193 9603
imp 21632 89
imp 12485 21633
imp 21634 89
imp 21635 89
all 21636
imp 21637 89
imp 12481 21638
imp 21639 89
imp 18191 21640
imp 21641 89
= 18165 9311
imp 21643 89
imp 12485 21644
imp 21645 89
imp 21646 89
all 21647
imp 21648 89
imp 12481 21649
imp 21650 89
imp 18163 21651
imp 21652 89
imp 11584 20426
imp 11571 21654
imp 12582 21655
imp 12568 21656
imp 12554 21657
imp 20424 21658
imp 20410 21659
imp 21653 21660
imp 21642 21661
imp 12475 21662
imp 18162 21663
imp 12399 21664
imp 12388 21665
imp 12037 21666
imp 12366 21667
all 21668
all 21669
all 21670
all 21671
all 21672
all 21673
all 21674
all 21675
all 21676
= 18316 9921
imp 21678 89
imp 12801 21679
imp 21680 89
imp 21681 89
all 21682
imp 21683 89
imp 12797 21684
imp 21685 89
imp 18314 21686
imp 21687 89
= 18288 9603
imp 21689 89
imp 12801 21690
imp 21691 89
imp 21692 89
all 21693
imp 21694 89
imp 12797 21695
imp 21696 89
imp 18286 21697
imp 21698 89
imp 11938 20473
imp 11925 21700
imp 12898 21701
imp 12884 21702
imp 12870 21703
imp 12856 21704
imp 20472 21705
imp 21699 21706
imp 21688 21707
imp 12791 21708
imp 18285 21709
imp 12715 21710
imp 12704 21711
imp 12366 21712
imp 12682 21713
all 21714
all 21715
all 21716
all 21717
all 21718
all 21719
all 21720
all 21721
all 21722
all 21723
= 20501 10251
imp 21725 89
imp 13104 21726
imp 21727 89
imp 21728 89
all 21729
imp 21730 89
imp 13100 21731
imp 21732 89
imp 20499 21733
imp 21734 89
= 18374 9921
imp 21736 89
imp 13104 21737
imp 21738 89
imp 21739 89
all 21740
imp 21741 89
imp 13100 21742
imp 21743 89
imp 18372 21744
imp 21745 89
imp 12279 3582
imp 12266 21747
imp 13201 21748
imp 13187 21749
imp 13173 21750
imp 13159 21751
imp 13145 21752
imp 21746 21753
imp 21735 21754
imp 13094 21755
imp 18371 21756
imp 13018 21757
imp 13007 21758
imp 12682 21759
imp 12985 21760
all 21761
all 21762
all 21763
all 21764
all 21765
all 21766
all 21767
all 21768
all 21769
all 21770
all 21771
imp 13385 12147
* 1934 2027
+ 21774 1
= 21775 10592
imp 21776 89
imp 13394 21777
imp 21778 89
imp 21779 89
all 21780
imp 21781 89
imp 13390 21782
imp 21783 89
imp 21773 21784
imp 21785 89
imp 12595 3583
imp 13491 21787
imp 13477 21788
imp 13463 21789
imp 13449 21790
imp 13435 21791
imp 13421 21792
imp 21786 21793
imp 13384 21794
imp 18430 21795
imp 13308 21796
imp 13297 21797
imp 12985 21798
imp 13275 21799
all 21800
all 21801
all 21802
all 21803
all 21804
all 21805
all 21806
all 21807
all 21808
all 21809
all 21810
all 21811
spec 18633 2203 19163
spec 21812 511 21813
spec 21772 309 21814
spec 21724 252 21815
spec 21677 2159 21816
spec 21631 112 21817
spec 21559 5 21818
spec 21488 1747 21819
spec 21418 400 21820
spec 21344 395 21821
spec 21268 127 21822
spec 21194 2161 21823
spec 21121 17 21824
spec 21062 1 21825
mp 9040 21826 4717
mp 1922 21827 4717
mp 9062 21828 4717
mp 9073 21829 4717
mp 16884 21830 4717
mp 7464 21831 4717
mp 21004 21832 4717
mp 20993 21833 4717
mp 19520 21834 4717
mp 7487 21835 4717
mp 20982 21836 4717
mp 7515 21837 4717
mp 16827 21838 4717
mp 8926 21839 4717
mp 8906 21840 4717
mp 8888 21841 4717
mp 7740 21842 4717
mp 9226 21843 4717
mp 8875 21844 4717
mp 2113 21845 4717
mp 20971 21846 19206
intro 21847
dne 21848
mp 16807 4717 21849
intro 21850
gen 21851
mp 8678 8680 21852
intro 21853
dne 21854
mp 16806 4717 21855
intro 21856
gen 21857
mp 16789 16805 21858
intro 21859
dne 21860
mp 16773 4717 21861
intro 21862
gen 21863
mp 8678 8680 21864
intro 21865
dne 21866
mp 16772 4717 21867
intro 21868
gen 21869
mp 16770 16771 21870
intro 21871
dne 21872
mp 16754 4717 21873
intro 21874
gen 21875
mp 8678 8680 21876
intro 21877
dne 21878
mp 16753 4717 21879
intro 21880
gen 21881
mp 19466 19467 21882
intro 21883
dne 21884
mp 5806 4717 21885
intro 21886
gen 21887
mp 8678 8680 21888
intro 21889
dne 21890
mp 5805 4717 21891
intro 21892
gen 21893
mp 19452 19453 21894
intro 21895
dne 21896
mp 5773 4717 21897
intro 21898
gen 21899
mp 8678 8680 21900
intro 21901
dne 21902
mp 5747 4717 21903
intro 21904
gen 21905
mp 20966 20967 21906
intro 21907
dne 21908
intro 21909
= 19272 2164
imp 21911 89
imp 292 21912
imp 21913 89
imp 21914 89
all 21915
imp 21916 89
imp 308 21917
imp 21918 89
imp 19271 21919
imp 21920 89
subst 21921 17 252 19399 4717
mp 20953 21910 21922
intro 21923
intro 21924
intro 21925
intro 21926
intro 21927
intro 21928
gen 21929
gen 21930
gen 21931
gen 21932
gen 21933
gen 21934
intro 21935
intro 21936
intro 21937
intro 21938
intro 21939
gen 21940
gen 21941
gen 21942
gen 21943
gen 21944
gen 21945
gen 21946
gen 21947
mp 3824 20942 21948
intro 21949
+ 400 1
= 21951 51
imp 21952 89
all 21953
imp 21954 89
imp 2264 1799
imp 1449 1466
imp 2264 21957
= 309 51
imp 1440 1466
imp 21959 21960
imp 1449 1463
imp 21959 21962
imp 21963 89
imp 21961 21964
imp 21965 89
imp 21966 89
imp 21958 21967
imp 21968 89
imp 21969 89
imp 21956 21970
imp 21971 89
imp 2264 505
imp 1441 21973
imp 21959 1467
imp 1441 21975
imp 2264 1467
imp 1445 21977
imp 21959 505
imp 1445 21979
imp 21980 89
imp 21978 21981
imp 21982 89
imp 21983 89
imp 21976 21984
imp 21985 89
imp 21986 89
imp 21974 21987
imp 21988 89
imp 1463 8710
imp 1445 721
imp 1463 21991
imp 1441 721
imp 1466 21993
imp 1445 191
imp 1466 21995
imp 21996 89
imp 21994 21997
imp 21998 89
imp 21999 89
imp 21992 22000
imp 22001 89
imp 22002 89
imp 21990 22003
imp 22004 89
imp 7728 89
imp 3550 22006
imp 22007 89
imp 22008 89
imp 16985 22009
imp 22010 89
imp 191 22011
imp 22005 22012
imp 21989 22013
imp 1462 22014
imp 21972 22015
imp 1434 22016
imp 1429 22017
imp 21955 22018
+ 511 1
= 22020 51
imp 22021 89
all 22022
imp 22023 89
imp 2264 1441
imp 1615 22025
imp 21959 1445
imp 1615 22027
imp 2264 1445
imp 8851 22029
imp 21959 1441
imp 8851 22031
imp 22032 89
imp 22030 22033
imp 22034 89
imp 22035 89
imp 22028 22036
imp 22037 89
imp 22038 89
imp 22026 22039
imp 22040 89
imp 1615 393
imp 1440 22042
imp 8851 1485
imp 1440 22044
imp 1615 1485
imp 1449 22046
imp 8851 393
imp 1449 22048
imp 22049 89
imp 22047 22050
imp 22051 89
imp 22052 89
imp 22045 22053
imp 22054 89
imp 22055 89
imp 22043 22056
imp 22057 89
imp 1441 5716
imp 1449 721
imp 1441 22060
imp 1440 721
imp 1445 22062
imp 1449 191
imp 1445 22064
imp 22065 89
imp 22063 22066
imp 22067 89
imp 22068 89
imp 22061 22069
imp 22070 89
imp 22071 89
imp 22059 22072
imp 22073 89
imp 9263 89
imp 4023 22075
imp 22076 89
imp 22077 89
imp 16810 22078
imp 22079 89
imp 191 22080
imp 22074 22081
imp 22058 22082
imp 21972 22083
imp 22041 22084
imp 1429 22085
imp 21955 22086
imp 22024 22087
all 22088
+ 1747 1
= 22090 51
imp 22091 89
all 22092
imp 22093 89
imp 1615 1440
imp 2234 22095
imp 8851 1449
imp 2234 22097
imp 1615 1449
imp 9284 22099
imp 8851 1440
imp 9284 22101
imp 22102 89
imp 22100 22103
imp 22104 89
imp 22105 89
imp 22098 22106
imp 22107 89
imp 22108 89
imp 22096 22109
imp 22110 89
imp 1615 21973
imp 1615 21975
imp 8851 21977
imp 8851 21979
imp 22115 89
imp 22114 22116
imp 22117 89
imp 22118 89
imp 22113 22119
imp 22120 89
imp 22121 89
imp 22112 22122
imp 22123 89
imp 2234 393
imp 2264 22125
imp 9284 1485
imp 2264 22127
imp 2234 1485
imp 21959 22129
imp 9284 393
imp 21959 22131
imp 22132 89
imp 22130 22133
imp 22134 89
imp 22135 89
imp 22128 22136
imp 22137 89
imp 22138 89
imp 22126 22139
imp 22140 89
imp 1440 5748
imp 21959 721
imp 1440 22143
imp 2264 721
imp 1449 22145
imp 21959 191
imp 1449 22147
imp 22148 89
imp 22146 22149
imp 22150 89
imp 22151 89
imp 22144 22152
imp 22153 89
imp 22154 89
imp 22142 22155
imp 22156 89
imp 8876 89
imp 2367 22158
imp 22159 89
imp 22160 89
imp 2354 22161
imp 22162 89
imp 191 22163
imp 22157 22164
imp 22141 22165
imp 22124 22166
imp 22111 22167
imp 21955 22168
imp 22024 22169
imp 22094 22170
all 22171
all 22172
+ 2203 1
= 22174 51
imp 22175 89
all 22176
imp 22177 89
imp 2219 6668
imp 9284 1446
imp 2219 22180
imp 2234 1446
imp 8855 22182
imp 9284 1442
imp 8855 22184
imp 22185 89
imp 22183 22186
imp 22187 89
imp 22188 89
imp 22181 22189
imp 22190 89
imp 22191 89
imp 22179 22192
imp 22193 89
imp 1615 505
imp 2234 22195
imp 8851 1467
imp 2234 22197
imp 1615 1467
imp 9284 22199
imp 8851 505
imp 9284 22201
imp 22202 89
imp 22200 22203
imp 22204 89
imp 22205 89
imp 22198 22206
imp 22207 89
imp 22208 89
imp 22196 22209
imp 22210 89
imp 2219 393
imp 1615 22212
imp 8855 1485
imp 1615 22214
imp 2219 1485
imp 8851 22216
imp 8855 393
imp 8851 22218
imp 22219 89
imp 22217 22220
imp 22221 89
imp 22222 89
imp 22215 22223
imp 22224 89
imp 22225 89
imp 22213 22226
imp 22227 89
imp 1442 16711
imp 8851 721
imp 1442 22230
imp 1615 721
imp 1446 22232
imp 8851 191
imp 1446 22234
imp 22235 89
imp 22233 22236
imp 22237 89
imp 22238 89
imp 22231 22239
imp 22240 89
imp 22241 89
imp 22229 22242
imp 22243 89
= 112 400
imp 22245 89
imp 4014 22246
imp 22247 89
imp 22248 89
imp 10546 22249
imp 22250 89
imp 191 22251
imp 22244 22252
imp 22228 22253
imp 22211 22254
imp 22194 22255
imp 22024 22256
imp 22094 22257
imp 22178 22258
all 22259
all 22260
all 22261
+ 1721 1
= 22263 51
imp 22264 89
all 22265
imp 22266 89
imp 2204 6777
imp 8855 1446
imp 2204 22269
imp 2219 1446
imp 9280 22271
imp 8855 1442
imp 9280 22273
imp 22274 89
imp 22272 22275
imp 22276 89
imp 22277 89
imp 22270 22278
imp 22279 89
imp 22280 89
imp 22268 22281
imp 22282 89
imp 2219 1464
imp 2219 1468
imp 8855 1470
imp 8855 1472
imp 22287 89
imp 22286 22288
imp 22289 89
imp 22290 89
imp 22285 22291
imp 22292 89
imp 22293 89
imp 22284 22294
imp 22295 89
imp 2204 393
imp 1463 22297
imp 9280 1485
imp 1463 22299
imp 2204 1485
imp 1466 22301
imp 9280 393
imp 1466 22303
imp 22304 89
imp 22302 22305
imp 22306 89
imp 22307 89
imp 22300 22308
imp 22309 89
imp 22310 89
imp 22298 22311
imp 22312 89
imp 11269 3552
imp 22314 89
imp 22315 89
imp 10899 22316
imp 22317 89
imp 191 22318
imp 1517 22319
imp 22313 22320
imp 22296 22321
imp 22283 22322
imp 1439 22323
imp 22178 22324
imp 22267 22325
all 22326
all 22327
all 22328
all 22329
+ 2161 1
= 22331 51
imp 22332 89
all 22333
imp 22334 89
imp 2187 1443
imp 2187 1447
imp 8859 1450
imp 8859 1452
imp 22339 89
imp 22338 22340
imp 22341 89
imp 22342 89
imp 22337 22343
imp 22344 89
imp 22345 89
imp 22336 22346
imp 22347 89
imp 2187 393
imp 1463 22349
imp 8859 1485
imp 1463 22351
imp 2187 1485
imp 1466 22353
imp 8859 393
imp 1466 22355
imp 22356 89
imp 22354 22357
imp 22358 89
imp 22359 89
imp 22352 22360
imp 22361 89
imp 22362 89
imp 22350 22363
imp 22364 89
imp 11256 3555
imp 22366 89
imp 191 22367
imp 1517 22368
imp 22365 22369
imp 1482 22370
imp 22348 22371
imp 1439 22372
imp 1434 22373
imp 22335 22374
all 22375
all 22376
all 22377
all 22378
all 22379
spec 3571 395 4717
spec 22380 252 22381
spec 22330 127 22382
spec 22262 112 22383
spec 22173 17 22384
spec 22089 5 22385
spec 22019 1 22386
= 2953 6
imp 22388 89
all 22389
imp 22390 89
= 21951 5
imp 22392 89
all 22393
imp 22394 89
imp 22391 22395
spec 896 395 4717
spec 22396 51 22397
mp 2295 4717 4717
intro 22399
intro 22400
mp 2297 4717 22401
intro 22402
dne 22403
mp 1622 22404 6587
mp 2286 4717 4717
intro 22406
intro 22407
mp 2293 22405 22408
intro 22409
dne 22410
mp 2286 22398 22411
mp 1429 22387 22412
= 2282 6
imp 22414 89
all 22415
imp 22416 89
= 1425 5
imp 22418 89
all 22419
imp 22420 89
imp 22417 22421
spec 896 252 4717
spec 22422 51 22423
mp 2314 4717 4717
intro 22425
intro 22426
mp 2316 4717 22427
intro 22428
dne 22429
mp 1622 22430 6587
mp 2305 4717 4717
intro 22432
intro 22433
mp 2312 22431 22434
intro 22435
dne 22436
mp 2305 22424 22437
mp 1434 22413 22438
= 2301 6
imp 22440 89
all 22441
imp 22442 89
imp 22443 5424
spec 896 127 4717
spec 22444 51 22445
mp 2332 4717 4717
intro 22447
intro 22448
mp 2334 4717 22449
intro 22450
dne 22451
mp 1622 22452 6587
mp 2323 4717 4717
intro 22454
intro 22455
mp 2330 22453 22456
intro 22457
dne 22458
mp 2323 22446 22459
mp 1439 22439 22460
* 51 252
= 112 22462
imp 2162 22463
* 51 395
= 112 22465
imp 2187 22466
imp 2162 89
imp 2187 89
imp 22469 1444
imp 22468 22470
imp 22469 1448
imp 22468 22472
imp 22469 1451
imp 22468 22474
imp 22469 1453
imp 22468 22476
imp 22477 89
imp 22475 22478
imp 22479 89
imp 22480 89
imp 22473 22481
imp 22482 89
imp 22483 89
imp 22471 22484
imp 22485 89
imp 22486 89
imp 22467 22487
imp 22488 89
imp 22489 89
imp 22464 22490
imp 22491 89
= 309 2159
imp 1616 22493
= 6620 2164
imp 22495 89
all 22496
imp 22497 89
imp 22498 89
imp 6619 22499
imp 22500 89
imp 1622 22501
imp 22502 89
imp 22494 22503
imp 22504 89
= 1 22465
imp 2160 22506
* 51 309
= 1 22508
imp 2162 22509
imp 2160 89
imp 2264 5716
imp 22468 22512
imp 22511 22513
imp 2264 22060
imp 22468 22515
imp 22511 22516
imp 21959 22062
imp 22468 22518
imp 22511 22519
imp 21959 22064
imp 22468 22521
imp 22511 22522
imp 22523 89
imp 22520 22524
imp 22525 89
imp 22526 89
imp 22517 22527
imp 22528 89
imp 22529 89
imp 22514 22530
imp 22531 89
imp 22532 89
imp 22510 22533
imp 22534 89
imp 22535 89
imp 22507 22536
imp 22537 89
imp 22521 89
imp 22518 22539
imp 22540 89
imp 22541 89
imp 22515 22542
imp 22543 89
imp 22544 89
imp 22512 22545
imp 22546 89
imp 22538 22547
imp 2298 22548
imp 22505 22549
imp 297 22550
= 400 2164
imp 1616 22552
= 8895 2169
imp 22554 89
all 22555
imp 22556 89
imp 22557 89
imp 8894 22558
imp 22559 89
imp 1622 22560
imp 22561 89
imp 22553 22562
imp 22563 89
imp 1616 19888
= 1645 2164
imp 22566 89
all 22567
imp 22568 89
imp 22569 89
imp 1644 22570
imp 22571 89
imp 1622 22572
imp 22573 89
imp 22565 22574
imp 22575 89
imp 7465 1872
* 51 400
= 1 22578
imp 2160 22579
imp 7465 89
imp 1615 394
imp 22511 22582
imp 22581 22583
imp 1615 1881
imp 22511 22585
imp 22581 22586
imp 8851 1885
imp 22511 22588
imp 22581 22589
imp 8851 1889
imp 22511 22591
imp 22581 22592
imp 22593 89
imp 22590 22594
imp 22595 89
imp 22596 89
imp 22587 22597
imp 22598 89
imp 22599 89
imp 22584 22600
imp 22601 89
imp 22602 89
imp 22580 22603
imp 22604 89
imp 22605 89
imp 22577 22606
imp 22607 89
imp 22591 89
imp 22588 22609
imp 22610 89
imp 22611 89
imp 22585 22612
imp 22613 89
imp 22614 89
imp 22582 22615
imp 22616 89
imp 22608 22617
imp 22576 22618
imp 22564 22619
imp 297 22620
all 22621
imp 1616 21391
= 1628 2127
imp 22624 89
all 22625
imp 22626 89
imp 22627 89
imp 1626 22628
imp 22629 89
imp 1622 22630
imp 22631 89
imp 22623 22632
imp 22633 89
imp 9444 1872
imp 7465 1875
imp 22581 1878
imp 14811 22637
imp 22581 1882
imp 14811 22639
imp 22581 1886
imp 14811 22641
imp 22581 1890
imp 14811 22643
imp 22644 89
imp 22642 22645
imp 22646 89
imp 22647 89
imp 22640 22648
imp 22649 89
imp 22650 89
imp 22638 22651
imp 22652 89
imp 22653 89
imp 22636 22654
imp 22655 89
imp 22656 89
imp 22635 22657
imp 22658 89
imp 1890 89
imp 1886 22660
imp 22661 89
imp 22662 89
imp 1882 22663
imp 22664 89
imp 22665 89
imp 1878 22666
imp 22667 89
imp 22659 22668
imp 15136 22669
imp 22634 22670
imp 297 22671
all 22672
all 22673
imp 9747 1872
imp 1442 1875
imp 1526 1878
imp 14812 22677
imp 1526 1882
imp 14812 22679
imp 1526 1886
imp 14812 22681
imp 1526 1890
imp 14812 22683
imp 22684 89
imp 22682 22685
imp 22686 89
imp 22687 89
imp 22680 22688
imp 22689 89
imp 22690 89
imp 22678 22691
imp 22692 89
imp 22693 89
imp 22676 22694
imp 22695 89
imp 22696 89
imp 22675 22697
imp 22698 89
imp 22699 22668
imp 1656 22700
imp 21167 22701
imp 297 22702
all 22703
all 22704
all 22705
imp 1463 1872
imp 1663 22677
imp 1663 22679
imp 1663 22681
imp 1663 22683
imp 22711 89
imp 22710 22712
imp 22713 89
imp 22714 89
imp 22709 22715
imp 22716 89
imp 22717 89
imp 22708 22718
imp 22719 89
imp 22720 89
imp 22676 22721
imp 22722 89
imp 22723 89
imp 22707 22724
imp 22725 89
imp 22726 22668
imp 1656 22727
imp 1639 22728
imp 297 22729
all 22730
all 22731
all 22732
all 22733
imp 22710 1684
imp 22735 89
imp 22736 89
imp 22709 22737
imp 22738 89
imp 22739 89
imp 22708 22740
imp 22741 89
imp 22742 89
imp 22676 22743
imp 22744 89
imp 22745 89
imp 22707 22746
imp 22747 89
imp 1886 1699
imp 22749 89
imp 22750 89
imp 1882 22751
imp 22752 89
imp 22753 89
imp 1878 22754
imp 22755 89
imp 22748 22756
imp 1656 22757
imp 1639 22758
imp 297 22759
all 22760
all 22761
all 22762
all 22763
all 22764
imp 22709 1687
imp 22766 89
imp 22767 89
imp 22708 22768
imp 22769 89
imp 22770 89
imp 1662 22771
imp 22772 89
imp 22773 89
imp 22707 22774
imp 22775 89
imp 1882 1702
imp 22777 89
imp 22778 89
imp 1878 22779
imp 22780 89
imp 22776 22781
imp 1656 22782
imp 1639 22783
imp 297 22784
all 22785
all 22786
all 22787
all 22788
all 22789
all 22790
imp 22708 1690
imp 22792 89
imp 22793 89
imp 1662 22794
imp 22795 89
imp 22796 89
imp 1659 22797
imp 22798 89
imp 1878 1705
imp 22800 89
imp 22799 22801
imp 1656 22802
imp 1639 22803
imp 297 22804
all 22805
all 22806
all 22807
all 22808
all 22809
all 22810
all 22811
spec 1719 0 4717
spec 22812 51 22813
spec 22791 51 22814
spec 22765 0 22815
spec 22734 2161 22816
spec 22706 1721 22817
spec 22674 395 22818
spec 22622 252 22819
spec 22551 112 22820
mp 297 22821 8429
mp 2298 22822 4717
mp 2317 22823 4717
imp 7465 2162
* 2169 2159
+ 22826 1
= 22827 2051
imp 22828 89
imp 7474 22829
imp 22830 89
imp 22831 89
all 22832
imp 22833 89
imp 7470 22834
imp 22835 89
imp 22825 22836
imp 22837 89
= 16841 2060
imp 22839 89
imp 7474 22840
imp 22841 89
imp 22842 89
all 22843
imp 22844 89
imp 7470 22845
imp 22846 89
imp 16839 22847
imp 22848 89
imp 7137 22538
imp 2298 22850
imp 22505 22851
imp 22849 22852
imp 22838 22853
imp 9127 22854
imp 7464 22855
imp 9444 2160
* 2127 2164
+ 22858 1
= 22859 5197
imp 22860 89
imp 9453 22861
imp 22862 89
imp 22863 89
all 22864
imp 22865 89
imp 9449 22866
imp 22867 89
imp 22857 22868
imp 22869 89
= 16919 2191
imp 22871 89
imp 9453 22872
imp 22873 89
imp 22874 89
all 22875
imp 22876 89
imp 9449 22877
imp 22878 89
imp 16917 22879
imp 22880 89
imp 1616 4134
= 1860 2161
imp 22883 89
all 22884
imp 22885 89
imp 22886 89
imp 1859 22887
imp 22888 89
imp 1622 22889
imp 22890 89
imp 22882 22891
imp 22892 89
imp 22893 22608
imp 22576 22894
imp 22564 22895
imp 22881 22896
imp 22870 22897
imp 9466 22898
imp 9443 22899
all 22900
imp 9747 7465
* 2130 2169
+ 22903 1
= 22904 2027
imp 22905 89
imp 9756 22906
imp 22907 89
imp 22908 89
all 22909
imp 22910 89
imp 9752 22911
imp 22912 89
imp 22902 22913
imp 22914 89
= 17047 2051
imp 22916 89
imp 9756 22917
imp 22918 89
imp 22919 89
all 22920
imp 22921 89
imp 9752 22922
imp 22923 89
imp 17045 22924
imp 22925 89
imp 1616 4129
= 1860 2159
imp 22928 89
all 22929
imp 22930 89
imp 22931 89
imp 1859 22932
imp 22933 89
imp 1622 22934
imp 22935 89
imp 22927 22936
imp 22937 89
imp 22938 22659
imp 15136 22939
imp 22634 22940
imp 22926 22941
imp 22915 22942
imp 9769 22943
imp 9746 22944
all 22945
all 22946
imp 10065 9444
* 2238 2127
+ 22949 1
= 22950 1992
imp 22951 89
imp 10074 22952
imp 22953 89
imp 22954 89
all 22955
imp 22956 89
imp 10070 22957
imp 22958 89
imp 22948 22959
imp 22960 89
imp 10065 1442
+ 6066 1
= 22963 5197
imp 22964 89
imp 10074 22965
imp 22966 89
imp 22967 89
all 22968
imp 22969 89
imp 10070 22970
imp 22971 89
imp 22962 22972
imp 22973 89
imp 9444 1875
imp 14811 1878
imp 14812 22976
imp 14811 1882
imp 14812 22978
imp 14811 1886
imp 14812 22980
imp 14811 1890
imp 14812 22982
imp 22983 89
imp 22981 22984
imp 22985 89
imp 22986 89
imp 22979 22987
imp 22988 89
imp 22989 89
imp 22977 22990
imp 22991 89
imp 22992 89
imp 22975 22993
imp 22994 89
imp 22995 89
imp 22675 22996
imp 22997 89
imp 1871 22998
imp 19682 22999
imp 21167 23000
imp 22974 23001
imp 22961 23002
imp 10087 23003
imp 10064 23004
all 23005
all 23006
all 23007
imp 10395 1463
* 2089 252
+ 23010 1
= 23011 1946
imp 23012 89
imp 10404 23013
imp 23014 89
imp 23015 89
all 23016
imp 23017 89
imp 10400 23018
imp 23019 89
imp 23009 23020
imp 23021 89
imp 10395 1442
+ 6102 1
= 23024 2027
imp 23025 89
imp 10404 23026
imp 23027 89
imp 23028 89
all 23029
imp 23030 89
imp 10400 23031
imp 23032 89
imp 23023 23033
imp 23034 89
imp 10065 1872
imp 10065 89
imp 23037 1879
imp 23037 1883
imp 23037 1887
imp 23037 1891
imp 23041 89
imp 23040 23042
imp 23043 89
imp 23044 89
imp 23039 23045
imp 23046 89
imp 23047 89
imp 23038 23048
imp 23049 89
imp 23050 89
imp 1876 23051
imp 23052 89
imp 23053 89
imp 23036 23054
imp 23055 89
imp 1871 23056
imp 1854 23057
imp 21240 23058
imp 23035 23059
imp 23022 23060
imp 10417 23061
imp 10394 23062
all 23063
all 23064
all 23065
all 23066
imp 10736 1441
* 2060 395
+ 23069 1
= 23070 1934
imp 23071 89
imp 10745 23072
imp 23073 89
imp 23074 89
all 23075
imp 23076 89
imp 10741 23077
imp 23078 89
imp 23068 23079
imp 23080 89
imp 10736 1463
* 2060 252
+ 23083 1
= 23084 1817
imp 23085 89
imp 10745 23086
imp 23087 89
imp 23088 89
all 23089
imp 23090 89
imp 10741 23091
imp 23092 89
imp 23082 23093
imp 23094 89
imp 10736 1442
* 2060 127
+ 23097 1
= 23098 1992
imp 23099 89
imp 10745 23100
imp 23101 89
imp 23102 89
all 23103
imp 23104 89
imp 10741 23105
imp 23106 89
imp 23096 23107
imp 23108 89
imp 23109 1910
imp 23095 23110
imp 23081 23111
imp 10735 23112
all 23113
all 23114
all 23115
all 23116
all 23117
= 1746 9998
imp 23119 89
all 23120
imp 23121 89
+ 10003 511
= 17 23123
imp 23124 89
all 23125
imp 23126 89
imp 23127 89
imp 23122 23128
imp 23129 89
imp 23130 89
imp 9995 23131
imp 23132 89
imp 23133 89
imp 232 23134
imp 23135 89
imp 23136 89
all 23137
imp 23138 89
imp 23139 89
all 23140
imp 23141 89
imp 23142 1960
all 23143
all 23144
all 23145
all 23146
all 23147
all 23148
spec 1921 2164 4717
spec 23149 2159 23150
spec 23118 2161 23151
spec 23067 1721 23152
spec 23008 1747 23153
spec 22947 395 23154
spec 22901 252 23155
spec 22856 112 23156
mp 2158 23157 4717
mp 2186 23158 4717
mp 2202 23159 4717
mp 2233 23160 4717
mp 2298 23161 4717
mp 2317 23162 4717
mp 2353 23163 4717
mp 22492 22824 23164
mp 1462 22461 23165
* 51 127
= 17 23167
imp 2187 23168
= 17 22462
imp 2204 23170
imp 2204 89
imp 23172 1465
imp 22469 23173
imp 23172 1469
imp 22469 23175
imp 23172 1471
imp 22469 23177
imp 23172 1473
imp 22469 23179
imp 23180 89
imp 23178 23181
imp 23182 89
imp 23183 89
imp 23176 23184
imp 23185 89
imp 23186 89
imp 23174 23187
imp 23188 89
imp 23189 89
imp 23171 23190
imp 23191 89
imp 23192 89
imp 23169 23193
imp 23194 89
= 1 22462
imp 2162 23196
imp 2187 22506
imp 1440 8710
imp 22469 23199
imp 22468 23200
imp 1440 21991
imp 22469 23202
imp 22468 23203
imp 1449 21993
imp 22469 23205
imp 22468 23206
imp 1449 21995
imp 22469 23208
imp 22468 23209
imp 23210 89
imp 23207 23211
imp 23212 89
imp 23213 89
imp 23204 23214
imp 23215 89
imp 23216 89
imp 23201 23217
imp 23218 89
imp 23219 89
imp 23198 23220
imp 23221 89
imp 23222 89
imp 23197 23223
imp 23224 89
imp 23208 89
imp 23205 23226
imp 23227 89
imp 23228 89
imp 23202 23229
imp 23230 89
imp 23231 89
imp 23199 23232
imp 23233 89
imp 23225 23234
imp 2317 23235
imp 2298 23236
imp 297 23237
imp 2160 1872
imp 2264 394
imp 22468 23240
imp 22511 23241
imp 2264 1881
imp 22468 23243
imp 22511 23244
imp 21959 1885
imp 22468 23246
imp 22511 23247
imp 21959 1889
imp 22468 23249
imp 22511 23250
imp 23251 89
imp 23248 23252
imp 23253 89
imp 23254 89
imp 23245 23255
imp 23256 89
imp 23257 89
imp 23242 23258
imp 23259 89
imp 23260 89
imp 22510 23261
imp 23262 89
imp 23263 89
imp 23239 23264
imp 23265 89
imp 23249 89
imp 23246 23267
imp 23268 89
imp 23269 89
imp 23243 23270
imp 23271 89
imp 23272 89
imp 23240 23273
imp 23274 89
imp 23266 23275
imp 16020 23276
imp 22505 23277
imp 297 23278
all 23279
imp 1616 21315
= 1628 2169
imp 23282 89
all 23283
imp 23284 89
imp 23285 89
imp 1626 23286
imp 23287 89
imp 1622 23288
imp 23289 89
imp 23281 23290
imp 23291 89
imp 2160 1875
imp 22511 1878
imp 22581 23294
imp 22511 1882
imp 22581 23296
imp 22511 1886
imp 22581 23298
imp 22511 1890
imp 22581 23300
imp 23301 89
imp 23299 23302
imp 23303 89
imp 23304 89
imp 23297 23305
imp 23306 89
imp 23307 89
imp 23295 23308
imp 23309 89
imp 23310 89
imp 23293 23311
imp 23312 89
imp 23313 89
imp 22577 23314
imp 23315 89
imp 23316 22668
imp 22576 23317
imp 23292 23318
imp 297 23319
all 23320
all 23321
imp 14811 22677
imp 14811 22679
imp 14811 22681
imp 14811 22683
imp 23326 89
imp 23325 23327
imp 23328 89
imp 23329 89
imp 23324 23330
imp 23331 89
imp 23332 89
imp 23323 23333
imp 23334 89
imp 23335 89
imp 22676 23336
imp 23337 89
imp 23338 89
imp 22635 23339
imp 23340 89
imp 23341 22668
imp 1656 23342
imp 22634 23343
imp 297 23344
all 23345
all 23346
all 23347
spec 22734 1721 22816
spec 23348 2203 23349
spec 23322 252 23350
spec 23280 127 23351
spec 23238 17 23352
mp 297 23353 8429
mp 2317 23354 4717
mp 2335 23355 4717
= 9130 2191
imp 23357 89
imp 7474 23358
imp 23359 89
imp 23360 89
all 23361
imp 23362 89
imp 7470 23363
imp 23364 89
imp 9128 23365
imp 23366 89
= 9144 2089
imp 23368 89
imp 7474 23369
imp 23370 89
imp 23371 89
all 23372
imp 23373 89
imp 7470 23374
imp 23375 89
imp 9142 23376
imp 23377 89
imp 6970 23225
imp 2317 23379
imp 2298 23380
imp 23378 23381
imp 23367 23382
imp 22838 23383
imp 7464 23384
= 9469 2051
imp 23386 89
imp 9453 23387
imp 23388 89
imp 23389 89
all 23390
imp 23391 89
imp 9449 23392
imp 23393 89
imp 9467 23394
imp 23395 89
= 9483 2060
imp 23397 89
imp 9453 23398
imp 23399 89
imp 23400 89
all 23401
imp 23402 89
imp 9449 23403
imp 23404 89
imp 9481 23405
imp 23406 89
imp 7137 23266
imp 16020 23408
imp 22505 23409
imp 23407 23410
imp 23396 23411
imp 22870 23412
imp 9443 23413
all 23414
= 9772 5197
imp 23416 89
imp 9756 23417
imp 23418 89
imp 23419 89
all 23420
imp 23421 89
imp 9752 23422
imp 23423 89
imp 9770 23424
imp 23425 89
= 9786 2191
imp 23427 89
imp 9756 23428
imp 23429 89
imp 23430 89
all 23431
imp 23432 89
imp 9752 23433
imp 23434 89
imp 9784 23435
imp 23436 89
imp 22893 23316
imp 22576 23438
imp 23292 23439
imp 23437 23440
imp 23426 23441
imp 22915 23442
imp 9746 23443
all 23444
all 23445
= 10090 2027
imp 23447 89
imp 10074 23448
imp 23449 89
imp 23450 89
all 23451
imp 23452 89
imp 10070 23453
imp 23454 89
imp 10088 23455
imp 23456 89
= 22963 2051
imp 23458 89
imp 10074 23459
imp 23460 89
imp 23461 89
all 23462
imp 23463 89
imp 10070 23464
imp 23465 89
imp 22962 23466
imp 23467 89
imp 1871 22659
imp 15136 23469
imp 22634 23470
imp 23468 23471
imp 23457 23472
imp 22961 23473
imp 10064 23474
all 23475
all 23476
all 23477
imp 10395 9747
* 2089 2130
+ 23480 1
= 23481 1946
imp 23482 89
imp 10404 23483
imp 23484 89
imp 23485 89
all 23486
imp 23487 89
imp 10400 23488
imp 23489 89
imp 23479 23490
imp 23491 89
= 23011 1992
imp 23493 89
imp 10404 23494
imp 23495 89
imp 23496 89
all 23497
imp 23498 89
imp 10400 23499
imp 23500 89
imp 23009 23501
imp 23502 89
= 23024 5197
imp 23504 89
imp 10404 23505
imp 23506 89
imp 23507 89
all 23508
imp 23509 89
imp 10400 23510
imp 23511 89
imp 23023 23512
imp 23513 89
imp 14812 1879
imp 14812 1883
imp 14812 1887
imp 14812 1891
imp 23518 89
imp 23517 23519
imp 23520 89
imp 23521 89
imp 23516 23522
imp 23523 89
imp 23524 89
imp 23515 23525
imp 23526 89
imp 23527 89
imp 1876 23528
imp 23529 89
imp 23530 89
imp 22675 23531
imp 23532 89
imp 1871 23533
imp 1854 23534
imp 21167 23535
imp 23514 23536
imp 23503 23537
imp 23492 23538
imp 10394 23539
all 23540
all 23541
all 23542
all 23543
= 23070 1817
imp 23545 89
imp 10745 23546
imp 23547 89
imp 23548 89
all 23549
imp 23550 89
imp 10741 23551
imp 23552 89
imp 23068 23553
imp 23554 89
= 23084 1946
imp 23556 89
imp 10745 23557
imp 23558 89
imp 23559 89
all 23560
imp 23561 89
imp 10741 23562
imp 23563 89
imp 23082 23564
imp 23565 89
= 23098 2027
imp 23567 89
imp 10745 23568
imp 23569 89
imp 23570 89
all 23571
imp 23572 89
imp 10741 23573
imp 23574 89
imp 23096 23575
imp 23576 89
imp 23577 1910
imp 23566 23578
imp 23555 23579
imp 10735 23580
all 23581
all 23582
all 23583
all 23584
all 23585
= 1801 1817
imp 23587 89
imp 1784 23588
imp 23589 89
imp 23590 89
all 23591
imp 23592 89
imp 1780 23593
imp 23594 89
imp 1799 23595
imp 23596 89
imp 23597 2004
imp 1980 23598
imp 23142 23599
all 23600
all 23601
all 23602
all 23603
all 23604
all 23605
spec 1968 2164 4717
spec 23606 2159 23607
spec 23586 1721 23608
spec 23544 2203 23609
spec 23478 511 23610
spec 23446 252 23611
spec 23415 127 23612
spec 23385 17 23613
mp 2158 23614 4717
mp 2202 23615 4717
mp 2218 23616 4717
mp 2249 23617 4717
mp 2317 23618 4717
mp 2335 23619 4717
mp 2366 23620 4717
mp 23195 23356 23621
mp 1482 23166 23622
= 5 22465
imp 2204 23624
= 5 23167
imp 2162 23626
imp 22468 1484
imp 23172 23628
imp 22468 1487
imp 23172 23630
imp 22468 1489
imp 23172 23632
imp 22468 1491
imp 23172 23634
imp 23635 89
imp 23633 23636
imp 23637 89
imp 23638 89
imp 23631 23639
imp 23640 89
imp 23641 89
imp 23629 23642
imp 23643 89
imp 23644 89
imp 23627 23645
imp 23646 89
imp 23647 89
imp 23625 23648
imp 23649 89
imp 2187 22509
imp 2160 23196
imp 1441 5748
imp 22511 23653
imp 22469 23654
imp 1441 22143
imp 22511 23656
imp 22469 23657
imp 1445 22145
imp 22511 23659
imp 22469 23660
imp 1445 22147
imp 22511 23662
imp 22469 23663
imp 23664 89
imp 23661 23665
imp 23666 89
imp 23667 89
imp 23658 23668
imp 23669 89
imp 23670 89
imp 23655 23671
imp 23672 89
imp 23673 89
imp 23652 23674
imp 23675 89
imp 23676 89
imp 23651 23677
imp 23678 89
imp 23662 89
imp 23659 23680
imp 23681 89
imp 23682 89
imp 23656 23683
imp 23684 89
imp 23685 89
imp 23653 23686
imp 23687 89
imp 23679 23688
imp 22505 23689
imp 2317 23690
imp 297 23691
imp 2162 1872
imp 7465 22506
imp 1440 394
imp 22581 23695
imp 22468 23696
imp 1440 1881
imp 22581 23698
imp 22468 23699
imp 1449 1885
imp 22581 23701
imp 22468 23702
imp 1449 1889
imp 22581 23704
imp 22468 23705
imp 23706 89
imp 23703 23707
imp 23708 89
imp 23709 89
imp 23700 23710
imp 23711 89
imp 23712 89
imp 23697 23713
imp 23714 89
imp 23715 89
imp 23694 23716
imp 23717 89
imp 23718 89
imp 23693 23719
imp 23720 89
imp 23704 89
imp 23701 23722
imp 23723 89
imp 23724 89
imp 23698 23725
imp 23726 89
imp 23727 89
imp 23695 23728
imp 23729 89
imp 23721 23730
imp 15136 23731
imp 2298 23732
imp 297 23733
all 23734
imp 22511 22976
imp 22511 22978
imp 22511 22980
imp 22511 22982
imp 23739 89
imp 23738 23740
imp 23741 89
imp 23742 89
imp 23737 23743
imp 23744 89
imp 23745 89
imp 23736 23746
imp 23747 89
imp 23748 89
imp 22975 23749
imp 23750 89
imp 23751 89
imp 23239 23752
imp 23753 89
imp 23754 22668
imp 19682 23755
imp 11976 23756
imp 297 23757
all 23758
all 23759
imp 22581 22677
imp 22581 22679
imp 22581 22681
imp 22581 22683
imp 23764 89
imp 23763 23765
imp 23766 89
imp 23767 89
imp 23762 23768
imp 23769 89
imp 23770 89
imp 23761 23771
imp 23772 89
imp 23773 89
imp 22676 23774
imp 23775 89
imp 23776 89
imp 22577 23777
imp 23778 89
imp 23779 22668
imp 1656 23780
imp 23292 23781
imp 297 23782
all 23783
all 23784
all 23785
spec 22734 2203 22816
spec 23786 2161 23787
spec 23760 127 23788
spec 23735 395 23789
spec 23692 5 23790
mp 297 23791 8429
mp 2335 23792 4717
mp 2298 23793 4717
= 16869 2238
imp 23795 89
imp 7474 23796
imp 23797 89
imp 23798 89
all 23799
imp 23800 89
imp 7470 23801
imp 23802 89
imp 16867 23803
imp 23804 89
imp 6816 23679
imp 22505 23806
imp 2317 23807
imp 23805 23808
imp 9127 23809
imp 23367 23810
imp 7464 23811
= 16891 2089
imp 23813 89
imp 9453 23814
imp 23815 89
imp 23816 89
all 23817
imp 23818 89
imp 9449 23819
imp 23820 89
imp 16889 23821
imp 23822 89
imp 6970 23721
imp 15136 23824
imp 2298 23825
imp 23823 23826
imp 9466 23827
imp 23396 23828
imp 9443 23829
all 23830
= 17019 2060
imp 23832 89
imp 9756 23833
imp 23834 89
imp 23835 89
all 23836
imp 23837 89
imp 9752 23838
imp 23839 89
imp 17017 23840
imp 23841 89
imp 7137 23754
imp 19682 23843
imp 11976 23844
imp 23842 23845
imp 9769 23846
imp 23426 23847
imp 9746 23848
all 23849
all 23850
= 22963 2191
imp 23852 89
imp 10074 23853
imp 23854 89
imp 23855 89
all 23856
imp 23857 89
imp 10070 23858
imp 23859 89
imp 22962 23860
imp 23861 89
imp 9747 1875
imp 14812 1878
imp 22581 23864
imp 14812 1882
imp 22581 23866
imp 14812 1886
imp 22581 23868
imp 14812 1890
imp 22581 23870
imp 23871 89
imp 23869 23872
imp 23873 89
imp 23874 89
imp 23867 23875
imp 23876 89
imp 23877 89
imp 23865 23878
imp 23879 89
imp 23880 89
imp 23863 23881
imp 23882 89
imp 23883 89
imp 22577 23884
imp 23885 89
imp 1871 23886
imp 19779 23887
imp 23292 23888
imp 23862 23889
imp 10087 23890
imp 23457 23891
imp 10064 23892
all 23893
all 23894
all 23895
= 10420 1992
imp 23897 89
imp 10404 23898
imp 23899 89
imp 23900 89
all 23901
imp 23902 89
imp 10400 23903
imp 23904 89
imp 10418 23905
imp 23906 89
= 23011 1817
imp 23908 89
imp 10404 23909
imp 23910 89
imp 23911 89
all 23912
imp 23913 89
imp 10400 23914
imp 23915 89
imp 23009 23916
imp 23917 89
= 23024 2051
imp 23919 89
imp 10404 23920
imp 23921 89
imp 23922 89
all 23923
imp 23924 89
imp 10400 23925
imp 23926 89
imp 23023 23927
imp 23928 89
imp 14811 1879
imp 14811 1883
imp 14811 1887
imp 14811 1891
imp 23933 89
imp 23932 23934
imp 23935 89
imp 23936 89
imp 23931 23937
imp 23938 89
imp 23939 89
imp 23930 23940
imp 23941 89
imp 23942 89
imp 1876 23943
imp 23944 89
imp 23945 89
imp 22635 23946
imp 23947 89
imp 1871 23948
imp 1854 23949
imp 22634 23950
imp 23929 23951
imp 23918 23952
imp 23907 23953
imp 10394 23954
all 23955
all 23956
all 23957
all 23958
= 23070 1946
imp 23960 89
imp 10745 23961
imp 23962 89
imp 23963 89
all 23964
imp 23965 89
imp 10741 23966
imp 23967 89
imp 23068 23968
imp 23969 89
= 23084 1934
imp 23971 89
imp 10745 23972
imp 23973 89
imp 23974 89
all 23975
imp 23976 89
imp 10741 23977
imp 23978 89
imp 23082 23979
imp 23980 89
= 23098 5197
imp 23982 89
imp 10745 23983
imp 23984 89
imp 23985 89
all 23986
imp 23987 89
imp 10741 23988
imp 23989 89
imp 23096 23990
imp 23991 89
imp 23992 1910
imp 23981 23993
imp 23970 23994
imp 10735 23995
all 23996
all 23997
all 23998
all 23999
all 24000
imp 1813 2039
imp 2026 24002
imp 23142 24003
all 24004
all 24005
all 24006
all 24007
all 24008
all 24009
spec 2014 2164 4717
spec 24010 2159 24011
spec 24001 2203 24012
spec 23959 2161 24013
spec 23896 400 24014
spec 23851 127 24015
spec 23831 395 24016
spec 23812 5 24017
mp 2158 24018 4717
mp 2218 24019 4717
mp 2186 24020 4717
mp 2263 24021 4717
mp 2335 24022 4717
mp 2298 24023 4717
mp 2379 24024 4717
mp 23650 23794 24025
mp 1500 23623 24026
= 1 23167
imp 2219 24028
* 51 112
= 1 24030
imp 2204 24031
imp 2219 89
imp 23172 1502
imp 24033 24034
imp 23172 1504
imp 24033 24036
imp 23172 1506
imp 24033 24038
imp 23172 1508
imp 24033 24040
imp 24041 89
imp 24039 24042
imp 24043 89
imp 24044 89
imp 24037 24045
imp 24046 89
imp 24047 89
imp 24035 24048
imp 24049 89
imp 24050 89
imp 24032 24051
imp 24052 89
imp 24053 89
imp 24029 24054
imp 24055 89
imp 2204 23196
imp 2187 24028
imp 22469 21990
imp 23172 24059
imp 22469 21992
imp 23172 24061
imp 22469 21994
imp 23172 24063
imp 22469 21996
imp 23172 24065
imp 24066 89
imp 24064 24067
imp 24068 89
imp 24069 89
imp 24062 24070
imp 24071 89
imp 24072 89
imp 24060 24073
imp 24074 89
imp 24075 89
imp 24058 24076
imp 24077 89
imp 24078 89
imp 24057 24079
imp 24080 89
imp 24081 22005
imp 2317 24082
imp 2335 24083
imp 297 24084
imp 2187 1872
imp 1441 394
imp 22468 24087
imp 22469 24088
imp 1441 1881
imp 22468 24090
imp 22469 24091
imp 1445 1885
imp 22468 24093
imp 22469 24094
imp 1445 1889
imp 22468 24096
imp 22469 24097
imp 24098 89
imp 24095 24099
imp 24100 89
imp 24101 89
imp 24092 24102
imp 24103 89
imp 24104 89
imp 24089 24105
imp 24106 89
imp 24107 89
imp 23197 24108
imp 24109 89
imp 24110 89
imp 24086 24111
imp 24112 89
imp 24096 89
imp 24093 24114
imp 24115 89
imp 24116 89
imp 24090 24117
imp 24118 89
imp 24119 89
imp 24087 24120
imp 24121 89
imp 24113 24122
imp 16020 24123
imp 2317 24124
imp 297 24125
all 24126
imp 22468 23294
imp 22468 23296
imp 22468 23298
imp 22468 23300
imp 24131 89
imp 24130 24132
imp 24133 89
imp 24134 89
imp 24129 24135
imp 24136 89
imp 24137 89
imp 24128 24138
imp 24139 89
imp 24140 89
imp 23293 24141
imp 24142 89
imp 24143 89
imp 23693 24144
imp 24145 89
imp 24146 22668
imp 22576 24147
imp 11622 24148
imp 297 24149
all 24150
all 24151
imp 22511 22677
imp 22511 22679
imp 22511 22681
imp 22511 22683
imp 24156 89
imp 24155 24157
imp 24158 89
imp 24159 89
imp 24154 24160
imp 24161 89
imp 24162 89
imp 24153 24163
imp 24164 89
imp 24165 89
imp 22676 24166
imp 24167 89
imp 24168 89
imp 23239 24169
imp 24170 89
imp 24171 22668
imp 1656 24172
imp 11976 24173
imp 297 24174
all 24175
all 24176
all 24177
spec 22734 1747 22816
spec 24178 2203 24179
spec 24152 112 24180
spec 24127 127 24181
spec 24085 1 24182
mp 297 24183 8429
mp 2353 24184 4717
mp 2335 24185 4717
= 9158 2130
imp 24187 89
imp 7474 24188
imp 24189 89
imp 24190 89
all 24191
imp 24192 89
imp 7470 24193
imp 24194 89
imp 9156 24195
imp 24196 89
imp 7863 24081
imp 2317 24198
imp 2335 24199
imp 24197 24200
imp 23367 24201
imp 22849 24202
imp 7464 24203
= 9497 2238
imp 24205 89
imp 9453 24206
imp 24207 89
imp 24208 89
all 24209
imp 24210 89
imp 9449 24211
imp 24212 89
imp 9495 24213
imp 24214 89
imp 6816 24113
imp 16020 24216
imp 2317 24217
imp 24215 24218
imp 23396 24219
imp 22881 24220
imp 9443 24221
all 24222
= 9800 2089
imp 24224 89
imp 9756 24225
imp 24226 89
imp 24227 89
all 24228
imp 24229 89
imp 9752 24230
imp 24231 89
imp 9798 24232
imp 24233 89
imp 6970 24146
imp 22576 24235
imp 11622 24236
imp 24234 24237
imp 23426 24238
imp 22926 24239
imp 9746 24240
all 24241
all 24242
= 17175 5197
imp 24244 89
imp 10074 24245
imp 24246 89
imp 24247 89
all 24248
imp 24249 89
imp 10070 24250
imp 24251 89
imp 17173 24252
imp 24253 89
= 22963 2060
imp 24255 89
imp 10074 24256
imp 24257 89
imp 24258 89
all 24259
imp 24260 89
imp 10070 24261
imp 24262 89
imp 22962 24263
imp 24264 89
imp 22511 22637
imp 22511 22639
imp 22511 22641
imp 22511 22643
imp 24269 89
imp 24268 24270
imp 24271 89
imp 24272 89
imp 24267 24273
imp 24274 89
imp 24275 89
imp 24266 24276
imp 24277 89
imp 24278 89
imp 22636 24279
imp 24280 89
imp 24281 89
imp 23239 24282
imp 24283 89
imp 1871 24284
imp 15136 24285
imp 11976 24286
imp 24265 24287
imp 23457 24288
imp 24254 24289
imp 10064 24290
all 24291
all 24292
all 24293
= 17303 2027
imp 24295 89
imp 10404 24296
imp 24297 89
imp 24298 89
all 24299
imp 24300 89
imp 10400 24301
imp 24302 89
imp 17301 24303
imp 24304 89
= 23024 2191
imp 24306 89
imp 10404 24307
imp 24308 89
imp 24309 89
all 24310
imp 24311 89
imp 10400 24312
imp 24313 89
imp 23023 24314
imp 24315 89
imp 22581 1879
imp 22581 1883
imp 22581 1887
imp 22581 1891
imp 24320 89
imp 24319 24321
imp 24322 89
imp 24323 89
imp 24318 24324
imp 24325 89
imp 24326 89
imp 24317 24327
imp 24328 89
imp 24329 89
imp 1876 24330
imp 24331 89
imp 24332 89
imp 22577 24333
imp 24334 89
imp 1871 24335
imp 1854 24336
imp 23292 24337
imp 24316 24338
imp 23503 24339
imp 24305 24340
imp 10394 24341
all 24342
all 24343
all 24344
all 24345
= 23070 1992
imp 24347 89
imp 10745 24348
imp 24349 89
imp 24350 89
all 24351
imp 24352 89
imp 10741 24353
imp 24354 89
imp 23068 24355
imp 24356 89
= 23098 2051
imp 24358 89
imp 10745 24359
imp 24360 89
imp 24361 89
all 24362
imp 24363 89
imp 10741 24364
imp 24365 89
imp 23096 24366
imp 24367 89
imp 24368 1910
imp 23566 24369
imp 24357 24370
imp 10735 24371
all 24372
all 24373
all 24374
all 24375
all 24376
= 1786 1946
imp 24378 89
imp 1784 24379
imp 24380 89
imp 24381 89
all 24382
imp 24383 89
imp 1780 24384
imp 24385 89
imp 1776 24386
imp 24387 89
= 1816 5197
imp 24389 89
imp 1784 24390
imp 24391 89
imp 24392 89
all 24393
imp 24394 89
imp 1780 24395
imp 24396 89
imp 1814 24397
imp 24398 89
imp 24399 1910
imp 23597 24400
imp 24388 24401
imp 23142 24402
all 24403
all 24404
all 24405
all 24406
all 24407
all 24408
spec 2049 2164 4717
spec 24409 2159 24410
spec 24377 1747 24411
spec 24346 2203 24412
spec 24294 309 24413
spec 24243 112 24414
spec 24223 127 24415
spec 24204 1 24416
mp 2158 24417 4717
mp 2233 24418 4717
mp 2218 24419 4717
mp 2278 24420 4717
mp 2353 24421 4717
mp 2335 24422 4717
mp 2391 24423 4717
mp 24056 24186 24424
mp 1517 24027 24425
imp 7863 191
imp 24197 24427
imp 7464 24428
imp 9444 393
+ 5894 1
= 24431 2238
imp 24432 89
imp 9453 24433
imp 24434 89
imp 24435 89
all 24436
imp 24437 89
imp 9449 24438
imp 24439 89
imp 24430 24440
imp 24441 89
imp 24442 3357
imp 9443 24443
all 24444
spec 3576 2159 4717
spec 24445 309 24446
spec 24429 1 24447
mp 2158 24448 4717
mp 2278 24449 4717
mp 2391 24450 4717
mp 191 24426 24451
intro 24452
intro 24453
intro 24454
intro 24455
intro 24456
intro 24457
intro 24458
intro 24459
intro 24460
intro 24461
intro 24462
intro 24463
intro 24464
intro 24465
intro 24466
intro 24467
intro 24468
intro 24469
intro 24470
intro 24471
gen 24472
gen 24473
gen 24474
gen 24475
gen 24476
gen 24477
gen 24478
gen 24479
gen 24480
gen 24481
gen 24482
gen 24483
gen 24484
gen 24485
gen 24486
gen 24487
gen 24488
gen 24489
gen 24490
gen 24491
gen 24492
gen 24493
gen 24494
mp 3620 21950 24495
intro 24496
= 0 51
= 304 51
imp 24499 89
all 24500
imp 24501 89
imp 308 8421
spec 189 0 4717
spec 24503 51 24504
spec 483 0 4717
mp 24502 24505 24506
subst 2101 1 0 4717 8369
subst 3400 1 51 4717 24508
mp 24498 24507 24509
intro 24510
dne 24511
intro 24512
mp 1514 4717 4717
intro 24514
intro 24515
mp 1516 4717 24516
intro 24517
dne 24518
mp 1504 4717 4717
intro 24520
intro 24521
mp 1513 24519 24522
intro 24523
dne 24524
mp 1442 24525 4717
mp 1466 24526 4717
mp 721 24513 24527
intro 24528
mp 1497 4717 4717
intro 24530
intro 24531
mp 1499 4717 24532
intro 24533
dne 24534
mp 1494 4717 4717
intro 24536
intro 24537
mp 1496 24535 24538
intro 24539
dne 24540
mp 1491 4717 4717
intro 24542
intro 24543
mp 1493 24541 24544
intro 24545
dne 24546
mp 1466 24547 4717
mp 1449 24548 4717
mp 393 24529 24549
intro 24550
mp 1479 4717 4717
intro 24552
intro 24553
mp 1481 4717 24554
intro 24555
dne 24556
mp 1476 4717 4717
intro 24558
intro 24559
mp 1478 24557 24560
intro 24561
dne 24562
mp 1473 4717 4717
intro 24564
intro 24565
mp 1475 24563 24566
intro 24567
dne 24568
mp 1445 24569 4717
mp 1466 24570 4717
mp 505 24551 24571
intro 24572
mp 1459 4717 4717
intro 24574
intro 24575
mp 1461 4717 24576
intro 24577
dne 24578
mp 1456 4717 4717
intro 24580
intro 24581
mp 1458 24579 24582
intro 24583
dne 24584
mp 1453 4717 4717
intro 24586
intro 24587
mp 1455 24585 24588
intro 24589
dne 24590
mp 1449 24591 4717
mp 1445 24592 4717
mp 1442 24573 24593
intro 24594
= 8 395
imp 24596 89
all 24597
imp 24598 89
imp 24599 14983
imp 5424 24600
spec 214 127 4717
spec 24601 51 24602
mp 1439 24603 4717
= 0 127
imp 24605 89
= 2 252
imp 24607 89
all 24608
imp 24609 89
spec 8423 127 8424
spec 97 127 4717
mp 24610 24611 24612
subst 191 0 127 4717 8429
mp 1463 4717 24614
intro 24615
mp 24606 24613 24616
mp 2593 24604 24617
mp 1466 24595 24618
mp 3557 4717 24619
intro 24620
subst 1669 395 51 4717 8372
subst 3227 51 395 24622 4717
mp 3550 4717 24623
refl 252
law 24625
subst 1674 252 51 4717 24626
subst 1569 51 252 24627 4717
mp 3551 4717 24628
refl 127
law 24630
subst 1679 127 0 4717 24631
subst 4781 0 127 24632 4717
mp 3179 24629 24633
intro 24634
mp 3554 24624 24635
intro 24636
intro 24637
mp 1502 4717 4717
intro 24639
intro 24640
mp 1516 4717 24641
intro 24642
dne 24643
mp 1442 24644 4717
mp 1463 24645 4717
mp 191 24638 24646
intro 24647
mp 1487 4717 4717
intro 24649
intro 24650
mp 1496 24535 24651
intro 24652
dne 24653
mp 1463 24654 4717
mp 1449 24655 4717
mp 1485 24648 24656
intro 24657
mp 1471 4717 4717
intro 24659
intro 24660
mp 1475 24563 24661
intro 24662
dne 24663
mp 1445 24664 4717
mp 1463 24665 4717
mp 1467 24658 24666
intro 24667
mp 1442 24668 24593
mp 3557 4717 24669
intro 24670
mp 1663 24621 24671
intro 24672
dne 24673
intro 24674
= 8 309
imp 24676 89
all 24677
imp 24678 89
= 395 1
imp 24679 24680
imp 22421 24681
spec 214 252 4717
spec 24682 51 24683
mp 1434 24684 4717
= 0 252
imp 24686 89
= 2 395
imp 24688 89
all 24689
imp 24690 89
spec 8423 252 8424
spec 97 252 4717
mp 24691 24692 24693
subst 191 0 252 4717 8429
mp 1441 4717 24695
intro 24696
mp 24687 24694 24697
mp 2982 24685 24698
mp 1445 24675 24699
mp 3557 4717 24700
intro 24701
subst 1674 252 0 4717 24626
subst 1569 0 252 24703 4717
mp 3551 4717 24704
subst 1679 127 51 4717 24631
subst 4781 51 127 24706 4717
mp 3179 24705 24707
intro 24708
mp 3554 24624 24709
intro 24710
intro 24711
mp 1511 4717 4717
intro 24713
intro 24714
mp 1513 24519 24715
intro 24716
dne 24717
mp 1508 4717 4717
intro 24719
intro 24720
mp 1510 24718 24721
intro 24722
dne 24723
mp 1446 24724 4717
mp 1466 24725 4717
mp 191 24712 24726
intro 24727
mp 393 24728 24549
intro 24729
mp 1469 4717 4717
intro 24731
intro 24732
mp 1478 24557 24733
intro 24734
dne 24735
mp 1441 24736 4717
mp 1466 24737 4717
mp 1467 24730 24738
intro 24739
mp 1451 4717 4717
intro 24741
intro 24742
mp 1455 24585 24743
intro 24744
dne 24745
mp 1449 24746 4717
mp 1441 24747 4717
mp 1446 24740 24748
intro 24749
mp 1466 24750 24618
mp 3557 4717 24751
intro 24752
mp 1506 4717 4717
intro 24754
intro 24755
mp 1510 24718 24756
intro 24757
dne 24758
mp 1446 24759 4717
mp 1463 24760 4717
mp 721 24513 24761
intro 24762
mp 1485 24763 24656
intro 24764
mp 1465 4717 4717
intro 24766
intro 24767
mp 1481 4717 24768
intro 24769
dne 24770
mp 1441 24771 4717
mp 1463 24772 4717
mp 505 24765 24773
intro 24774
mp 1446 24775 24748
mp 3557 4717 24776
intro 24777
mp 1663 24753 24778
intro 24779
dne 24780
mp 3557 4717 24781
intro 24782
mp 1877 24702 24783
intro 24784
dne 24785
intro 24786
= 8 400
imp 24788 89
all 24789
imp 24790 89
imp 24791 8188
imp 22395 24792
spec 214 395 4717
spec 24793 51 24794
mp 1429 24795 4717
= 0 395
imp 24797 89
= 2 309
imp 24799 89
all 24800
imp 24801 89
spec 8423 395 8424
spec 97 395 4717
mp 24802 24803 24804
subst 191 0 395 4717 8429
mp 1440 4717 24806
intro 24807
mp 24798 24805 24808
mp 1780 24796 24809
mp 1449 24787 24810
mp 3557 4717 24811
intro 24812
subst 1669 395 0 4717 8372
subst 3227 0 395 24814 4717
mp 3550 4717 24815
mp 3179 24629 24707
intro 24817
mp 3554 24816 24818
intro 24819
intro 24820
mp 191 24821 24726
intro 24822
mp 1489 4717 4717
intro 24824
intro 24825
mp 1493 24541 24826
intro 24827
dne 24828
mp 1466 24829 4717
mp 1440 24830 4717
mp 1485 24823 24831
intro 24832
mp 505 24833 24571
intro 24834
mp 1448 4717 4717
intro 24836
intro 24837
mp 1458 24579 24838
intro 24839
dne 24840
mp 1440 24841 4717
mp 1445 24842 4717
mp 1446 24835 24843
intro 24844
mp 1466 24845 24618
mp 3557 4717 24846
intro 24847
mp 1484 4717 4717
intro 24849
intro 24850
mp 1499 4717 24851
intro 24852
dne 24853
mp 1463 24854 4717
mp 1440 24855 4717
mp 393 24763 24856
intro 24857
mp 1467 24858 24666
intro 24859
mp 1446 24860 24843
mp 3557 4717 24861
intro 24862
mp 1663 24848 24863
intro 24864
dne 24865
intro 24866
mp 1445 24867 24699
mp 3557 4717 24868
intro 24869
mp 1485 24529 24831
intro 24871
mp 1467 24872 24738
intro 24873
mp 1444 4717 4717
intro 24875
intro 24876
mp 1461 4717 24877
intro 24878
dne 24879
mp 1440 24880 4717
mp 1441 24881 4717
mp 1442 24874 24882
intro 24883
mp 1466 24884 24618
mp 3557 4717 24885
intro 24886
mp 3179 24705 24633
intro 24888
mp 3554 24816 24889
intro 24890
intro 24891
mp 191 24892 24646
intro 24893
mp 393 24894 24856
intro 24895
mp 505 24896 24773
intro 24897
mp 1442 24898 24882
mp 3557 4717 24899
intro 24900
mp 1663 24887 24901
intro 24902
dne 24903
mp 3557 4717 24904
intro 24905
mp 1877 24870 24906
intro 24907
dne 24908
mp 3557 4717 24909
intro 24910
mp 6069 24813 24911
intro 24912
dne 24913
intro 24914
intro 24915
intro 24916
intro 24917
intro 24918
intro 24919
intro 24920
intro 24921
gen 24922
gen 24923
gen 24924
gen 24925
gen 24926
gen 24927
gen 24928
mp 3572 24497 24929
intro 24930
imp 7780 104
imp 7289 24932
imp 2391 104
imp 7919 24934
all 24935
imp 505 2367
= 1583 511
imp 24938 89
all 24939
imp 24940 89
imp 24941 89
imp 1201 24942
imp 24943 89
imp 499 24944
imp 24945 89
imp 24937 24946
imp 24947 89
imp 505 1664
= 1389 511
imp 24950 89
all 24951
imp 24952 89
imp 24953 89
imp 1000 24954
imp 24955 89
imp 499 24956
imp 24957 89
imp 24949 24958
imp 24959 89
imp 24960 104
imp 24948 24961
all 24962
all 24963
spec 1599 252 4717
spec 24964 216 24965
spec 24936 1 24966
spec 24933 127 24967
= 1786 511
imp 24969 89
imp 1784 24970
imp 24971 89
imp 24972 89
all 24973
imp 24974 89
imp 1780 24975
imp 24976 89
imp 1776 24977
imp 24978 89
+ 4051 1
= 24980 511
imp 24981 89
imp 1784 24982
imp 24983 89
imp 24984 89
all 24985
imp 24986 89
imp 1780 24987
imp 24988 89
imp 1483 24989
imp 24990 89
+ 4048 1
= 24992 1747
imp 24993 89
imp 5756 24994
imp 24995 89
imp 24996 89
all 24997
imp 24998 89
imp 5752 24999
imp 25000 89
imp 21973 25001
imp 25002 89
= 5758 1747
imp 25004 89
imp 5756 25005
imp 25006 89
imp 25007 89
all 25008
imp 25009 89
imp 5752 25010
imp 25011 89
imp 5748 25012
imp 25013 89
imp 25014 1569
imp 25003 25015
* 511 17
+ 25017 1
= 25018 2203
imp 25019 89
imp 16719 25020
imp 25021 89
imp 25022 89
all 25023
imp 25024 89
imp 16715 25025
imp 25026 89
imp 22042 25027
imp 25028 89
= 16721 2203
imp 25030 89
imp 16719 25031
imp 25032 89
imp 25033 89
all 25034
imp 25035 89
imp 16715 25036
imp 25037 89
imp 16711 25038
imp 25039 89
imp 25040 104
imp 25029 25041
all 25042
= 2751 1721
imp 25044 89
imp 1360 25045
imp 25046 89
imp 25047 89
all 25048
imp 25049 89
imp 499 25050
imp 25051 89
imp 2880 25052
imp 25053 89
imp 25054 104
imp 3226 25055
all 25056
all 25057
spec 2894 400 4717
spec 25058 395 25059
spec 25043 5 25060
spec 25016 252 25061
= 19272 1747
imp 25063 89
imp 292 25064
imp 25065 89
imp 25066 89
all 25067
imp 25068 89
imp 308 25069
imp 25070 89
imp 19271 25071
imp 25072 89
= 2301 19342
imp 25074 89
all 25075
imp 25076 89
+ 19347 395
= 17 25078
imp 25079 89
all 25080
imp 25081 89
imp 25082 89
imp 25077 25083
imp 25084 89
imp 25085 89
imp 19340 25086
imp 25087 89
imp 25088 89
imp 232 25089
imp 25090 89
imp 25091 89
all 25092
imp 25093 89
imp 25094 89
all 25095
imp 25096 89
imp 19391 3227
imp 25097 25098
= 169 2159
imp 25100 89
all 25101
imp 25102 89
imp 25103 1741
all 25104
all 25105
* 6689 5
s 25107
= 563 25108
imp 25109 89
all 25110
imp 25111 89
* 1 25108
+ 25113 127
= 17 25114
imp 25115 89
all 25116
imp 25117 89
imp 25118 89
imp 25112 25119
imp 25120 89
imp 25121 89
imp 25106 25122
imp 25123 89
imp 25124 89
imp 232 25125
imp 25126 89
imp 25127 89
all 25128
imp 25129 89
imp 25130 89
all 25131
imp 25132 89
= 330 25108
imp 25134 89
all 25135
imp 25136 89
+ 25113 112
= 17 25138
imp 25139 89
all 25140
imp 25141 89
imp 25142 89
imp 25137 25143
imp 25144 89
imp 25145 89
imp 25106 25146
imp 25147 89
imp 25148 89
imp 232 25149
imp 25150 89
imp 25151 89
all 25152
imp 25153 89
imp 25154 89
all 25155
imp 25156 89
imp 25157 104
imp 25133 25158
all 25159
spec 8270 309 8271
spec 25160 17 25161
spec 25099 395 25162
mp 3533 25163 4717
mp 1775 25164 4717
subst 25073 17 395 25165 4717
mp 24991 25062 25166
mp 24979 25167 4717
subst 5312 5 252 25168 4717
mp 10214 24968 25169
mp 7740 25170 4717
subst 104 127 112 4717 25171
intro 25172
intro 25173
intro 25174
gen 25175
gen 25176
gen 25177
intro 25178
intro 25179
intro 25180
intro 25181
gen 25182
gen 25183
gen 25184
gen 25185
gen 25186
gen 25187
mp 3549 24931 25188
intro 25189
= 1343 252
imp 25191 89
imp 1000 25192
imp 25193 89
imp 25194 89
all 25195
imp 25196 89
imp 387 25197
imp 25198 89
imp 394 25199
imp 25200 89
imp 25201 89
all 25202
= 1343 395
imp 25204 89
imp 1000 25205
imp 25206 89
imp 25207 89
all 25208
imp 25209 89
imp 387 25210
imp 25211 89
imp 394 25212
imp 25213 89
imp 25214 89
all 25215
imp 25216 89
spec 1385 112 4717
spec 25217 1 25218
= 2059 127
imp 25220 89
all 25221
imp 25222 89
= 2301 252
imp 25224 89
all 25225
imp 25226 89
imp 20840 89
all 25228
imp 20905 89
all 25230
imp 25231 89
imp 387 25232
imp 25233 89
imp 394 25234
imp 25235 89
imp 25236 89
all 25237
imp 25238 89
spec 1385 127 4717
spec 25239 17 25240
= 2282 395
imp 25242 89
all 25243
imp 25244 89
= 2953 309
imp 25246 89
all 25247
imp 25248 89
* 252 216
= 25250 0
imp 25251 191
* 395 216
= 304 25253
imp 25254 89
all 25255
imp 25256 89
* 309 216
= 7 25258
imp 25259 89
all 25260
imp 25261 89
* 25253 5
+ 25263 1
= 25264 511
imp 25265 89
imp 25262 25266
imp 25267 89
imp 25268 89
all 25269
imp 25270 89
imp 25257 25271
imp 25272 89
imp 25252 25273
imp 25274 89
imp 25275 89
all 25276
imp 8660 89
* 127 216
spec 1385 309 4717
spec 25278 25279 25280
= 1746 400
imp 25282 89
all 25283
imp 25284 89
= 25253 0
imp 25286 191
= 304 25258
imp 25288 89
all 25289
imp 25290 89
* 400 216
= 7 25292
imp 25293 89
all 25294
imp 25295 89
* 25258 5
+ 25297 1
= 25298 511
imp 25299 89
imp 25296 25300
imp 25301 89
imp 25302 89
all 25303
imp 25304 89
imp 25291 25305
imp 25306 89
imp 25287 25307
imp 25308 89
imp 25309 89
all 25310
spec 25278 25250 25280
= 5387 511
imp 25313 89
all 25314
imp 25315 89
* 309 748
+ 25317 1
= 25318 511
imp 25319 89
all 25320
imp 25321 89
= 5387 25317
imp 25323 89
all 25324
imp 25325 89
* 400 2281
= 8910 25327
imp 25328 89
all 25329
imp 25330 89
+ 25327 1
= 25332 5
imp 25333 89
all 25334
imp 25335 89
= 8910 5
imp 25337 89
all 25338
imp 25339 89
imp 25336 25340
imp 25331 25341
= 6690 17
imp 25343 89
all 25344
imp 25345 89
= 6690 5
imp 25347 89
all 25348
imp 25349 89
imp 108 25350
imp 25346 25351
all 25352
* 395 531
spec 125 1745 4717
spec 25353 25354 25355
spec 25342 400 25356
= 1786 1747
imp 25358 89
imp 1784 25359
imp 25360 89
imp 25361 89
all 25362
imp 25363 89
imp 1780 25364
imp 25365 89
imp 1776 25366
imp 25367 89
= 5758 2203
imp 25369 89
imp 5756 25370
imp 25371 89
imp 25372 89
all 25373
imp 25374 89
imp 5752 25375
imp 25376 89
imp 5748 25377
imp 25378 89
* 400 6
= 8910 25380
imp 25381 89
all 25382
imp 25383 89
imp 25379 25384
imp 5752 25385
= 6690 2741
imp 25387 89
all 25388
imp 25389 89
imp 8704 25390
imp 387 25391
all 25392
spec 2749 511 4717
spec 25393 395 25394
spec 25386 252 25395
imp 19391 308
imp 2811 308
all 25398
spec 835 216 4717
mp 1622 25400 6587
spec 25399 309 25401
spec 25397 395 25402
mp 1775 25403 4717
mp 1780 25396 25404
mp 25368 25405 4717
mp 25326 25357 25406
all 3959
imp 25408 89
= 25318 1815
imp 25410 89
all 25411
imp 25412 89
* 400 252
= 25332 25414
imp 25415 89
all 25416
imp 25417 89
+ 25414 1
= 25419 5
imp 25420 89
all 25421
imp 25422 89
imp 25423 25336
imp 25418 25424
* 511 2952
+ 25426 1
= 25427 17
imp 25428 89
all 25429
imp 25430 89
= 25427 5
imp 25432 89
all 25433
imp 25434 89
imp 108 25435
imp 25431 25436
all 25437
* 395 112
spec 125 25354 4717
spec 25438 25439 25440
spec 25425 400 25441
= 1425 309
imp 25443 89
all 25444
imp 25445 89
= 21951 400
imp 25447 89
all 25448
imp 25449 89
= 2282 5
imp 25451 89
all 25452
imp 25453 89
= 25332 5757
imp 25455 89
all 25456
imp 25457 89
imp 25454 25458
imp 25450 25459
= 22020 511
imp 25461 89
all 25462
imp 25463 89
= 25018 16720
imp 25465 89
all 25466
imp 25467 89
imp 108 25468
imp 25464 25469
all 25470
= 22090 112
imp 25472 89
all 25473
imp 25474 89
* 1747 17
+ 25476 1
= 25477 148
imp 25478 89
all 25479
imp 25480 89
imp 108 25481
imp 25475 25482
all 25483
all 25484
spec 157 395 4717
spec 25485 395 25486
spec 25471 531 25487
spec 25460 112 25488
spec 92 395 4717
mp 25446 25489 25490
+ 1627 51
+ 3329 1
+ 3329 51
= 25493 25494
= 5387 19342
imp 25496 89
all 25497
imp 25498 89
+ 19347 1747
= 17 25500
imp 25501 89
all 25502
imp 25503 89
imp 25504 89
imp 25499 25505
imp 25506 89
imp 25507 89
imp 19340 25508
imp 25509 89
imp 25510 89
imp 232 25511
imp 25512 89
imp 25513 89
all 25514
imp 25515 89
imp 25516 89
all 25517
imp 25518 89
imp 2264 1463
= 25419 1747
imp 25521 89
imp 5756 25522
imp 25523 89
imp 25524 89
all 25525
imp 25526 89
imp 5752 25527
imp 25528 89
imp 25520 25529
imp 25530 89
imp 9884 721
imp 25531 25532
imp 25519 25533
= 8910 25108
imp 25535 89
all 25536
imp 25537 89
+ 25113 2203
= 17 25539
imp 25540 89
all 25541
imp 25542 89
imp 25543 89
imp 25538 25544
imp 25545 89
imp 25546 89
imp 25106 25547
imp 25548 89
imp 25549 89
imp 232 25550
imp 25551 89
imp 25552 89
all 25553
imp 25554 89
imp 25555 89
all 25556
imp 25557 89
imp 25029 2114
imp 25558 25559
all 25560
= 2059 6693
imp 25562 89
all 25563
imp 25564 89
+ 6698 252
= 17 25566
imp 25567 89
all 25568
imp 25569 89
imp 25570 89
imp 25565 25571
imp 25572 89
imp 25573 89
imp 6688 25574
imp 25575 89
imp 25576 89
imp 232 25577
imp 25578 89
imp 25579 89
all 25580
imp 25581 89
imp 25582 89
all 25583
imp 25584 89
imp 3226 2114
imp 25585 25586
all 25587
all 25588
spec 25589 395 4717
spec 25561 112 25590
spec 25534 17 25591
mp 1775 25592 4717
mp 3968 25593 4717
mp 8875 25594 4717
refl 17
law 25596
subst 1387 17 51 25595 25597
refl 25492
law 25599
subst 25495 51 17 25598 25600
+ 3329 112
= 1 25602
= 25493 127
imp 25604 89
imp 1859 25605
imp 25606 89
imp 25607 89
all 25608
imp 25609 89
imp 1622 25610
imp 25611 89
imp 5286 25612
imp 25613 89
imp 1616 393
* 216 17
+ 25616 1
= 25617 252
imp 25618 89
imp 1859 25619
imp 25620 89
imp 25621 89
all 25622
imp 25623 89
imp 1622 25624
imp 25625 89
imp 25615 25626
imp 25627 89
imp 9884 25604
imp 25628 25629
= 25617 395
imp 25631 89
imp 1859 25632
imp 25633 89
imp 25634 89
all 25635
imp 25636 89
imp 1622 25637
imp 25638 89
imp 25615 25639
imp 25640 89
= 25493 252
imp 10214 25642
imp 25641 25643
all 25644
imp 505 1674
= 1389 309
imp 25647 89
all 25648
imp 25649 89
imp 25650 89
imp 1000 25651
imp 25652 89
imp 499 25653
imp 25654 89
imp 25646 25655
imp 25656 89
imp 25657 25204
imp 4828 25658
all 25659
all 25660
spec 2721 112 4717
spec 25661 216 25662
spec 25645 1 25663
spec 25630 17 25664
imp 25642 89
imp 1859 25666
imp 25667 89
imp 25668 89
all 25669
imp 25670 89
imp 1622 25671
imp 25672 89
imp 5286 25673
imp 25674 89
imp 25675 89
all 25676
spec 25217 216 25218
= 25493 395
imp 25679 89
imp 1859 25680
imp 25681 89
imp 25682 89
all 25683
imp 25684 89
imp 1622 25685
imp 25686 89
imp 5286 25687
imp 25688 89
= 25258 0
imp 25690 393
= 304 25292
imp 25692 89
all 25693
imp 25694 89
* 511 216
= 7 25696
imp 25697 89
all 25698
imp 25699 89
* 25292 17
+ 25701 1
= 25702 1747
imp 25703 89
imp 25700 25704
imp 25705 89
imp 25706 89
all 25707
imp 25708 89
imp 25695 25709
imp 25710 89
imp 25691 25711
imp 25712 89
imp 25690 191
* 25292 5
+ 25715 1
= 25716 1747
imp 25717 89
imp 25700 25718
imp 25719 89
imp 25720 89
all 25721
imp 25722 89
imp 25695 25723
imp 25724 89
imp 25714 25725
imp 25726 89
= 25292 0
imp 25728 393
= 304 25696
imp 25730 89
all 25731
imp 25732 89
* 1747 216
= 7 25734
imp 25735 89
all 25736
imp 25737 89
* 25696 17
+ 25739 1
= 25740 2203
imp 25741 89
imp 25738 25742
imp 25743 89
imp 25744 89
all 25745
imp 25746 89
imp 25733 25747
imp 25748 89
imp 25729 25749
imp 25750 89
imp 25728 191
* 25696 5
+ 25753 1
= 25754 2203
imp 25755 89
imp 25738 25756
imp 25757 89
imp 25758 89
all 25759
imp 25760 89
imp 25733 25761
imp 25762 89
imp 25752 25763
imp 25764 89
imp 25765 104
imp 25751 25766
= 25696 0
imp 25768 393
= 304 25734
imp 25770 89
all 25771
imp 25772 89
* 2203 216
= 7 25774
imp 25775 89
all 25776
imp 25777 89
* 25734 17
+ 25779 1
= 25780 1721
imp 25781 89
imp 25778 25782
imp 25783 89
imp 25784 89
all 25785
imp 25786 89
imp 25773 25787
imp 25788 89
imp 25769 25789
imp 25790 89
imp 25768 191
* 25734 5
+ 25793 1
= 25794 1721
imp 25795 89
imp 25778 25796
imp 25797 89
imp 25798 89
all 25799
imp 25800 89
imp 25773 25801
imp 25802 89
imp 25792 25803
imp 25804 89
imp 25805 104
imp 25791 25806
all 25807
= 2751 2161
imp 25809 89
imp 1360 25810
imp 25811 89
imp 25812 89
all 25813
imp 25814 89
imp 499 25815
imp 25816 89
imp 2880 25817
imp 25818 89
imp 25819 104
imp 3855 25820
all 25821
all 25822
spec 2894 511 4717
spec 25823 25258 25824
spec 25808 1 25825
spec 25767 5 25826
imp 1615 1441
* 511 395
+ 25829 1
= 25830 2203
imp 25831 89
imp 16719 25832
imp 25833 89
imp 25834 89
all 25835
imp 25836 89
imp 16715 25837
imp 25838 89
imp 25828 25839
imp 25840 89
imp 25689 25765
imp 25841 25842
imp 1622 25843
imp 16715 25844
= 25477 1721
imp 25846 89
imp 6640 25847
imp 25848 89
imp 25849 89
all 25850
imp 25851 89
imp 6636 25852
imp 25853 89
imp 22125 25854
imp 25855 89
= 25493 17
imp 25857 89
imp 1859 25858
imp 25859 89
imp 25860 89
all 25861
imp 25862 89
imp 1622 25863
imp 25864 89
imp 5286 25865
imp 25866 89
imp 25867 25805
imp 25856 25868
imp 1622 25869
imp 6636 25870
all 25871
* 2203 17
+ 25873 1
= 25874 2161
imp 25875 89
imp 6763 25876
imp 25877 89
imp 25878 89
all 25879
imp 25880 89
imp 6759 25881
imp 25882 89
imp 22212 25883
imp 25884 89
= 25476 0
imp 25886 191
* 2203 112
= 304 25888
imp 25889 89
all 25890
imp 25891 89
* 1721 127
= 7 25893
imp 25894 89
all 25895
imp 25896 89
* 25888 5
+ 25898 1
= 25899 2161
imp 25900 89
imp 25897 25901
imp 25902 89
imp 25903 89
all 25904
imp 25905 89
imp 25892 25906
imp 25907 89
imp 25887 25908
imp 25909 89
imp 2918 25910
imp 25885 25911
imp 499 25912
imp 6759 25913
all 25914
all 25915
= 147 2159
imp 25917 89
imp 1561 25918
imp 25919 89
imp 25920 89
all 25921
imp 25922 89
imp 945 25923
imp 25924 89
imp 2896 25925
imp 25926 89
= 2931 2159
imp 25928 89
imp 2929 25929
imp 25930 89
imp 25931 89
all 25932
imp 25933 89
imp 2924 25934
imp 25935 89
imp 2920 25936
imp 25937 89
imp 2918 25938
imp 25927 25939
imp 499 25940
imp 945 25941
all 25942
all 25943
all 25944
spec 2950 511 4717
spec 25945 309 25946
spec 25916 216 25947
spec 25872 127 25948
spec 25845 1 25949
imp 25157 308
spec 25399 400 25401
spec 25951 309 25952
mp 25519 25953 4717
mp 5752 25950 25954
mp 1622 25955 6587
mp 25531 25956 4717
mp 25675 25957 4717
mp 25727 25827 25958
mp 25713 25959 4717
subst 25689 1 5 25960 4717
mp 25628 4717 25961
intro 25962
gen 25963
mp 25677 25678 25964
intro 25965
dne 25966
mp 25614 25665 25967
mp 8875 25968 4717
refl 1645
law 25970
subst 25603 1645 112 25969 25971
subst 4781 1645 25492 25601 25972
refl 112
law 25974
subst 9872 112 25492 25973 25975
+ 25616 51
= 7 25977
imp 25978 89
all 25979
imp 25980 89
= 25616 1627
+ 7437 2203
= 169 25983
imp 25984 89
all 25985
imp 25986 89
imp 25987 1741
all 25988
all 25989
+ 2128 511
s 25991
* 25992 5
s 25993
= 2953 25994
imp 25995 89
all 25996
imp 25997 89
* 1 25994
+ 25999 400
= 17 26000
imp 26001 89
all 26002
imp 26003 89
imp 26004 89
imp 25998 26005
imp 26006 89
imp 26007 89
imp 25990 26008
imp 26009 89
imp 26010 89
imp 232 26011
imp 26012 89
imp 26013 89
all 26014
imp 26015 89
imp 26016 89
all 26017
imp 26018 89
= 2988 2127
imp 26020 89
imp 2986 26021
imp 26022 89
imp 26023 89
all 26024
imp 26025 89
imp 2982 26026
imp 26027 89
imp 2978 26028
imp 26029 89
= 2059 25994
imp 26031 89
all 26032
imp 26033 89
+ 25999 252
= 17 26035
imp 26036 89
all 26037
imp 26038 89
imp 26039 89
imp 26034 26040
imp 26041 89
imp 26042 89
imp 25990 26043
imp 26044 89
imp 26045 89
imp 232 26046
imp 26047 89
imp 26048 89
all 26049
imp 26050 89
imp 26051 89
all 26052
imp 26053 89
imp 26054 4845
imp 3191 26055
imp 26030 26056
imp 26019 26057
all 26058
all 26059
all 26060
all 26061
all 26062
all 26063
all 26064
imp 25286 393
* 25258 17
+ 26067 1
= 26068 1747
imp 26069 89
imp 25296 26070
imp 26071 89
imp 26072 89
all 26073
imp 26074 89
imp 25291 26075
imp 26076 89
imp 26066 26077
imp 26078 89
= 169 6689
imp 26080 89
all 26081
imp 26082 89
imp 26083 1741
all 26084
all 26085
s 25696
+ 26087 1
s 1748
* 26089 5
s 26090
= 26088 26091
imp 26092 89
all 26093
imp 26094 89
* 1 26091
+ 26096 25696
= 17 26097
imp 26098 89
all 26099
imp 26100 89
imp 26101 89
imp 26095 26102
imp 26103 89
imp 26104 89
imp 26086 26105
imp 26106 89
imp 26107 89
imp 232 26108
imp 26109 89
imp 26110 89
all 26111
imp 26112 89
imp 26113 89
all 26114
imp 26115 89
= 169 6691
imp 26117 89
all 26118
imp 26119 89
imp 26120 1741
all 26121
all 26122
s 25734
+ 26124 1
s 8909
* 26126 5
s 26127
= 26125 26128
imp 26129 89
all 26130
imp 26131 89
* 1 26128
+ 26133 25734
= 17 26134
imp 26135 89
all 26136
imp 26137 89
imp 26138 89
imp 26132 26139
imp 26140 89
imp 26141 89
imp 26123 26142
imp 26143 89
imp 26144 89
imp 232 26145
imp 26146 89
imp 26147 89
all 26148
imp 26149 89
imp 26150 89
all 26151
imp 26152 89
imp 25690 505
* 25292 112
+ 26155 1
= 26156 2203
imp 26157 89
imp 25700 26158
imp 26159 89
imp 26160 89
all 26161
imp 26162 89
imp 25695 26163
imp 26164 89
imp 26154 26165
imp 26166 89
+ 7568 2203
= 169 26168
imp 26169 89
all 26170
imp 26171 89
imp 26172 1741
all 26173
all 26174
+ 2131 511
s 26176
* 26177 5
s 26178
= 2953 26179
imp 26180 89
all 26181
imp 26182 89
* 1 26179
+ 26184 400
= 17 26185
imp 26186 89
all 26187
imp 26188 89
imp 26189 89
imp 26183 26190
imp 26191 89
imp 26192 89
imp 26175 26193
imp 26194 89
imp 26195 89
imp 232 26196
imp 26197 89
imp 26198 89
all 26199
imp 26200 89
imp 26201 89
all 26202
imp 26203 89
= 2988 2130
imp 26205 89
imp 2986 26206
imp 26207 89
imp 26208 89
all 26209
imp 26210 89
imp 2982 26211
imp 26212 89
imp 2978 26213
imp 26214 89
= 2059 26179
imp 26216 89
all 26217
imp 26218 89
+ 26184 252
= 17 26220
imp 26221 89
all 26222
imp 26223 89
imp 26224 89
imp 26219 26225
imp 26226 89
imp 26227 89
imp 26175 26228
imp 26229 89
imp 26230 89
imp 232 26231
imp 26232 89
imp 26233 89
all 26234
imp 26235 89
imp 26236 89
all 26237
imp 26238 89
imp 26239 4894
imp 3191 26240
imp 26215 26241
imp 26204 26242
all 26243
all 26244
all 26245
all 26246
all 26247
all 26248
all 26249
imp 26250 5712
imp 25727 26251
imp 26167 26252
imp 26153 26253
= 169 6727
imp 26255 89
all 26256
imp 26257 89
imp 26258 1741
all 26259
all 26260
s 25774
+ 26262 1
s 6689
* 26264 5
s 26265
= 26263 26266
imp 26267 89
all 26268
imp 26269 89
* 1 26266
+ 26271 25774
= 17 26272
imp 26273 89
all 26274
imp 26275 89
imp 26276 89
imp 26270 26277
imp 26278 89
imp 26279 89
imp 26261 26280
imp 26281 89
imp 26282 89
imp 232 26283
imp 26284 89
imp 26285 89
all 26286
imp 26287 89
imp 26288 89
all 26289
imp 26290 89
= 25740 1721
imp 26292 89
imp 25738 26293
imp 26294 89
imp 26295 89
all 26296
imp 26297 89
imp 25733 26298
imp 26299 89
imp 25729 26300
imp 26301 89
+ 2061 2203
= 169 26303
imp 26304 89
all 26305
imp 26306 89
imp 26307 1741
all 26308
all 26309
+ 7437 511
s 26311
* 26312 5
s 26313
= 2953 26314
imp 26315 89
all 26316
imp 26317 89
* 1 26314
+ 26319 400
= 17 26320
imp 26321 89
all 26322
imp 26323 89
imp 26324 89
imp 26318 26325
imp 26326 89
imp 26327 89
imp 26310 26328
imp 26329 89
imp 26330 89
imp 232 26331
imp 26332 89
imp 26333 89
all 26334
imp 26335 89
imp 26336 89
all 26337
imp 26338 89
= 2988 2238
imp 26340 89
imp 2986 26341
imp 26342 89
imp 26343 89
all 26344
imp 26345 89
imp 2982 26346
imp 26347 89
imp 2978 26348
imp 26349 89
= 2059 26314
imp 26351 89
all 26352
imp 26353 89
+ 26319 252
= 17 26355
imp 26356 89
all 26357
imp 26358 89
imp 26359 89
imp 26354 26360
imp 26361 89
imp 26362 89
imp 26310 26363
imp 26364 89
imp 26365 89
imp 232 26366
imp 26367 89
imp 26368 89
all 26369
imp 26370 89
imp 26371 89
all 26372
imp 26373 89
imp 26374 4977
imp 3191 26375
imp 26350 26376
imp 26339 26377
all 26378
all 26379
all 26380
all 26381
all 26382
all 26383
all 26384
imp 26385 3311
imp 25765 26386
imp 26302 26387
imp 26291 26388
all 26389
= 169 6867
imp 26391 89
all 26392
imp 26393 89
imp 26394 1741
all 26395
all 26396
s 6691
* 26398 5
s 26399
= 2059 26400
imp 26401 89
all 26402
imp 26403 89
* 1 26400
+ 26405 252
= 17 26406
imp 26407 89
all 26408
imp 26409 89
imp 26410 89
imp 26404 26411
imp 26412 89
imp 26413 89
imp 26397 26414
imp 26415 89
imp 26416 89
imp 232 26417
imp 26418 89
imp 26419 89
all 26420
imp 26421 89
imp 26422 89
all 26423
imp 26424 89
+ 9081 2203
= 169 26426
imp 26427 89
all 26428
imp 26429 89
imp 26430 1741
all 26431
all 26432
+ 7568 511
s 26434
* 26435 5
s 26436
= 2953 26437
imp 26438 89
all 26439
imp 26440 89
* 1 26437
+ 26442 400
= 17 26443
imp 26444 89
all 26445
imp 26446 89
imp 26447 89
imp 26441 26448
imp 26449 89
imp 26450 89
imp 26433 26451
imp 26452 89
imp 26453 89
imp 232 26454
imp 26455 89
imp 26456 89
all 26457
imp 26458 89
imp 26459 89
all 26460
imp 26461 89
= 2988 2089
imp 26463 89
imp 2986 26464
imp 26465 89
imp 26466 89
all 26467
imp 26468 89
imp 2982 26469
imp 26470 89
imp 2978 26471
imp 26472 89
= 2059 26437
imp 26474 89
all 26475
imp 26476 89
+ 26442 252
= 17 26478
imp 26479 89
all 26480
imp 26481 89
imp 26482 89
imp 26477 26483
imp 26484 89
imp 26485 89
imp 26433 26486
imp 26487 89
imp 26488 89
imp 232 26489
imp 26490 89
imp 26491 89
all 26492
imp 26493 89
imp 26494 89
all 26495
imp 26496 89
imp 26497 5050
imp 3191 26498
imp 26473 26499
imp 26462 26500
all 26501
all 26502
all 26503
all 26504
all 26505
all 26506
all 26507
imp 26508 3311
imp 25054 26509
imp 3855 26510
imp 26425 26511
all 26512
all 26513
= 2988 2060
imp 26515 89
imp 2986 26516
imp 26517 89
imp 26518 89
all 26519
imp 26520 89
imp 2982 26521
imp 26522 89
imp 2978 26523
imp 26524 89
imp 3215 5101
imp 3191 26526
imp 26525 26527
imp 3167 26528
all 26529
all 26530
all 26531
all 26532
all 26533
all 26534
all 26535
imp 26536 3311
imp 25819 26537
imp 3800 26538
imp 2859 26539
all 26540
all 26541
all 26542
= 2988 2191
imp 26544 89
imp 2986 26545
imp 26546 89
imp 26547 89
all 26548
imp 26549 89
imp 2982 26550
imp 26551 89
imp 2978 26552
imp 26553 89
imp 26554 3231
imp 3167 26555
all 26556
all 26557
all 26558
all 26559
all 26560
all 26561
all 26562
imp 26563 3311
imp 3130 26564
imp 4748 26565
imp 2859 26566
all 26567
all 26568
all 26569
all 26570
spec 3320 511 4717
spec 26571 400 26572
spec 26543 2281 26573
spec 26514 25253 26574
spec 26390 5 26575
spec 26254 1 26576
* 112 216
s 26578
+ 26579 1
= 26580 26128
imp 26581 89
all 26582
imp 26583 89
+ 26133 26578
= 17 26585
imp 26586 89
all 26587
imp 26588 89
imp 26589 89
imp 26584 26590
imp 26591 89
imp 26592 89
imp 26123 26593
imp 26594 89
imp 26595 89
imp 232 26596
imp 26597 89
imp 26598 89
all 26599
imp 26600 89
imp 26601 89
all 26602
imp 26603 89
imp 19391 26604
imp 752 1741
all 26606
all 26607
= 26580 758
imp 26609 89
all 26610
imp 26611 89
+ 763 26578
= 17 26613
imp 26614 89
all 26615
imp 26616 89
imp 26617 89
imp 26612 26618
imp 26619 89
imp 26620 89
imp 26608 26621
imp 26622 89
imp 26623 89
imp 232 26624
imp 26625 89
imp 26626 89
all 26627
imp 26628 89
imp 26629 89
all 26630
imp 26631 89
imp 2811 26632
all 26633
spec 1248 216 4717
spec 26634 309 26635
spec 26605 395 26636
mp 1775 26637 4717
mp 26116 26577 26638
mp 26079 26639 4717
mp 25309 26640 4717
+ 1745 5
= 1746 26642
imp 26643 89
all 26644
imp 26645 89
imp 26215 4896
imp 3264 26647
all 26648
all 26649
all 26650
all 26651
all 26652
all 26653
imp 5395 26654
spec 26655 2953 4717
+ 1745 0
+ 26657 1
= 26658 26642
imp 26659 89
all 26660
imp 26661 89
= 1746 26657
imp 26663 89
all 26664
imp 26665 89
+ 1748 0
= 5387 26667
imp 26668 89
all 26669
imp 26670 89
+ 26667 1
= 26672 5
imp 26673 89
all 26674
imp 26675 89
imp 26676 5395
imp 26671 26677
= 8910 17
imp 26679 89
all 26680
imp 26681 89
imp 108 25340
imp 26682 26683
all 26684
+ 2952 0
spec 125 2952 4717
spec 26685 26686 26687
spec 26678 2953 26688
= 2952 26686
= 1745 1
imp 26691 5395
spec 110 2952 4717
spec 26692 26686 26693
+ 51 400
= 1 26657
= 26657 1
+ 26695 0
add0 26695
law 26699
+ 1 0
= 26657 26701
+ 400 51
+ 1 511
= 22020 26704
spec 15 400 4717
spec 26705 51 26706
+ 511 51
= 1 26708
= 26708 1
+ 400 0
s 26711
+ 511 0
s 26713
= 26714 193
add0 400
law 26716
refl 26712
law 26718
subst 26715 26711 400 26717 26719
addS 400 0
law 26721
subst 26710 26712 2952 26720 26722
refl 26703
law 26724
subst 26709 26703 2952 26723 26725
subst 26691 26703 26695 26707 26726
refl 26686
law 26728
subst 26702 2952 26695 26727 26729
subst 26697 26698 26695 26700 26730
subst 26696 26686 26695 26731 26729
subst 26691 26695 26686 26732 26727
mp 26690 26694 26733
mp 26666 26689 26734
+ 26642 1
= 26736 26642
imp 26737 89
all 26738
imp 26739 89
+ 1748 17
= 26672 26741
imp 26742 89
all 26743
imp 26744 89
+ 26741 1
= 26746 5
imp 26747 89
all 26748
imp 26749 89
imp 26750 26676
imp 26745 26751
+ 8909 0
+ 26753 1
= 26754 17
imp 26755 89
all 26756
imp 26757 89
= 26754 5
imp 26759 89
all 26760
imp 26761 89
imp 108 26762
imp 26758 26763
all 26764
spec 125 26686 4717
spec 26765 2953 26766
spec 26752 2953 26767
= 1746 1745
imp 26769 89
all 26770
imp 26771 89
= 5387 1748
imp 26773 89
all 26774
imp 26775 89
+ 1748 5
= 26672 26777
imp 26778 89
all 26779
imp 26780 89
imp 97 26781
imp 26776 26782
= 8910 8909
imp 26784 89
all 26785
imp 26786 89
+ 8909 17
+ 26788 1
+ 8909 5
= 26789 26790
imp 26791 89
all 26792
imp 26793 89
imp 108 26794
imp 26787 26795
all 26796
= 6690 112
imp 26798 89
all 26799
imp 26800 89
+ 6689 17
+ 26802 1
= 26803 135
imp 26804 89
all 26805
imp 26806 89
imp 108 26807
imp 26801 26808
all 26809
all 26810
spec 144 2952 4717
spec 26811 2952 26812
spec 26797 0 26813
spec 26783 1 26814
spec 92 2952 4717
mp 26772 26815 26816
spec 97 1 4717
mp 97 26817 26818
mp 26662 26768 26819
= 2953 2953
= 26642 1
imp 26822 26750
spec 110 2953 4717
spec 26823 2953 26824
refl 2953
law 26826
mp 26821 26825 26827
mp 26740 26820 26828
mp 26662 26735 26829
mp 26646 26656 26830
gen 26831
mp 26065 26641 26832
mp 3311 5715 26833
refl 3329
law 26835
subst 25982 5 1 26834 26836
+ 3329 127
= 25617 25616
imp 2264 1440
* 400 309
+ 26841 1
= 26842 2203
imp 26843 89
imp 5756 26844
imp 26845 89
imp 26846 89
all 26847
imp 26848 89
imp 5752 26849
imp 26850 89
imp 26840 26851
imp 26852 89
imp 7780 191
imp 26853 26854
imp 25519 26855
= 25018 1721
imp 26857 89
imp 16719 26858
imp 26859 89
imp 26860 89
all 26861
imp 26862 89
imp 16715 26863
imp 26864 89
imp 22042 26865
imp 26866 89
imp 26867 3357
imp 25558 26868
all 26869
imp 3855 3357
imp 25585 26871
all 26872
all 26873
spec 26874 395 4717
spec 26870 252 26875
spec 26856 127 26876
mp 1775 26877 4717
mp 25368 26878 4717
mp 7740 26879 4717
subst 1679 127 0 26880 24631
+ 25616 0
= 26882 1
+ 5 5
= 1 25616
= 25616 1
+ 51 51
* 26887 5
* 26887 17
= 26889 1
+ 218 218
+ 1874 1874
= 26892 1
+ 5 218
+ 17 1874
= 26895 25
spec 56 5 4717
refl 26894
law 26898
subst 26896 218 5 26897 26899
+ 1 1874
= 26892 26901
refl 26891
law 26903
subst 26902 218 5 26897 26904
subst 26893 26894 26884 26900 26905
* 26887 1
+ 55 55
= 26907 26908
+ 51 5
* 26910 1
+ 55 59
= 26911 26912
all 26913
spec 80 51 4717
spec 26914 51 26915
spec 26909 5 26916
subst 26890 26891 26884 26906 26917
* 1 17
= 25616 26919
= 1 26887
= 26887 1
+ 51 0
s 26923
= 26924 193
add0 51
law 26926
refl 26924
law 26928
subst 26925 26923 51 26927 26929
addS 51 0
law 26931
subst 26922 26924 216 26930 26932
refl 26887
law 26934
subst 26921 26887 216 26933 26935
subst 26920 216 26887 26936 26836
subst 26886 26888 26884 26918 26937
subst 26885 3329 26884 26938 26836
+ 26884 0
add0 26884
law 26941
= 26882 26701
+ 3329 0
refl 26944
law 26945
subst 26943 3329 26884 26938 26946
subst 26883 26940 26884 26942 26947
subst 26883 26884 3329 26939 26948
subst 26839 0 127 26881 26949
+ 25616 252
= 1 26951
imp 1616 505
* 216 112
+ 26954 1
= 26955 309
imp 26956 89
imp 1859 26957
imp 26958 89
imp 26959 89
all 26960
imp 26961 89
imp 1622 26962
imp 26963 89
imp 26953 26964
imp 26965 89
imp 7780 25631
imp 26966 26967
= 25617 400
imp 26969 89
imp 1859 26970
imp 26971 89
imp 26972 89
all 26973
imp 26974 89
imp 1622 26975
imp 26976 89
imp 25615 26977
imp 26978 89
= 25493 309
imp 2391 26980
imp 26979 26981
all 26982
= 1343 400
imp 24960 26984
imp 3432 26985
all 26986
all 26987
spec 2721 252 4717
spec 26988 216 26989
spec 26983 5 26990
spec 26968 127 26991
imp 26980 89
imp 1859 26993
imp 26994 89
imp 26995 89
all 26996
imp 26997 89
imp 1622 26998
imp 26999 89
imp 5286 27000
imp 27001 89
imp 27002 89
all 27003
imp 26984 89
imp 1000 27005
imp 27006 89
imp 27007 89
all 27008
imp 27009 89
imp 387 27010
imp 27011 89
imp 394 27012
imp 27013 89
imp 27014 89
all 27015
imp 27016 89
spec 1385 252 4717
spec 27017 216 27018
= 25493 400
imp 27020 89
imp 1859 27021
imp 27022 89
imp 27023 89
all 27024
imp 27025 89
imp 1622 27026
imp 27027 89
imp 5286 27028
imp 27029 89
= 25716 2203
imp 27031 89
imp 25700 27032
imp 27033 89
imp 27034 89
all 27035
imp 27036 89
imp 25695 27037
imp 27038 89
imp 25714 27039
imp 27040 89
= 25754 1721
imp 27042 89
imp 25738 27043
imp 27044 89
imp 27045 89
all 27046
imp 27047 89
imp 25733 27048
imp 27049 89
imp 25752 27050
imp 27051 89
imp 27052 104
imp 26302 27053
= 25780 2161
imp 27055 89
imp 25778 27056
imp 27057 89
imp 27058 89
all 27059
imp 27060 89
imp 25773 27061
imp 27062 89
imp 25769 27063
imp 27064 89
= 25794 2161
imp 27066 89
imp 25778 27067
imp 27068 89
imp 27069 89
all 27070
imp 27071 89
imp 25773 27072
imp 27073 89
imp 25792 27074
imp 27075 89
imp 27076 104
imp 27065 27077
all 27078
= 2751 2159
imp 27080 89
imp 1360 27081
imp 27082 89
imp 27083 89
all 27084
imp 27085 89
imp 499 27086
imp 27087 89
imp 2880 27088
imp 27089 89
imp 27090 104
imp 3800 27091
all 27092
all 27093
spec 2894 1747 4717
spec 27094 25258 27095
spec 27079 1 27096
spec 27054 17 27097
imp 1615 2264
* 511 400
+ 27100 1
= 27101 1721
imp 27102 89
imp 16719 27103
imp 27104 89
imp 27105 89
all 27106
imp 27107 89
imp 16715 27108
imp 27109 89
imp 27099 27110
imp 27111 89
imp 27030 27052
imp 27112 27113
imp 1622 27114
imp 16715 27115
= 25477 2161
imp 27117 89
imp 6640 27118
imp 27119 89
imp 27120 89
all 27121
imp 27122 89
imp 6636 27123
imp 27124 89
imp 22125 27125
imp 27126 89
imp 25867 27076
imp 27127 27128
imp 1622 27129
imp 6636 27130
all 27131
= 25874 2159
imp 27133 89
imp 6763 27134
imp 27135 89
imp 27136 89
all 27137
imp 27138 89
imp 6759 27139
imp 27140 89
imp 22212 27141
imp 27142 89
= 25899 2159
imp 27144 89
imp 25897 27145
imp 27146 89
imp 27147 89
all 27148
imp 27149 89
imp 25892 27150
imp 27151 89
imp 25887 27152
imp 27153 89
imp 2918 27154
imp 27143 27155
imp 499 27156
imp 6759 27157
all 27158
all 27159
= 147 2164
imp 27161 89
imp 1561 27162
imp 27163 89
imp 27164 89
all 27165
imp 27166 89
imp 945 27167
imp 27168 89
imp 2896 27169
imp 27170 89
= 2931 2164
imp 27172 89
imp 2929 27173
imp 27174 89
imp 27175 89
all 27176
imp 27177 89
imp 2924 27178
imp 27179 89
imp 2920 27180
imp 27181 89
imp 2918 27182
imp 27171 27183
imp 499 27184
imp 945 27185
all 27186
all 27187
all 27188
spec 2950 1747 4717
spec 27189 309 27190
spec 27160 216 27191
spec 27132 395 27192
spec 27116 1 27193
mp 5752 27194 25954
mp 1622 27195 6587
mp 26853 27196 4717
mp 27002 27197 4717
mp 27041 27098 27198
mp 26167 27199 4717
subst 27030 1 17 27200 4717
mp 26966 4717 27201
intro 27202
gen 27203
mp 27004 27019 27204
intro 27205
dne 27206
mp 25641 26992 27207
mp 7740 27208 4717
refl 26838
law 27210
subst 26952 26838 252 27209 27211
subst 24680 26838 3329 26950 27212
subst 24680 3329 1627 26837 27213
subst 1674 252 1627 27214 24626
+ 3330 1
= 27216 25494
imp 27217 89
all 27218
imp 27219 89
= 27216 3330
imp 27221 89
all 27222
imp 27223 89
s 25616
+ 27225 1
= 27226 27225
imp 27227 89
all 27228
imp 27229 89
= 27226 5
imp 27231 89
all 27232
imp 27233 89
imp 27234 27234
imp 27230 27235
s 26954
+ 27237 1
= 27238 17
imp 27239 89
all 27240
imp 27241 89
= 27238 5
imp 27243 89
all 27244
imp 27245 89
imp 108 27246
imp 27242 27247
all 27248
s 1627
spec 125 27250 4717
spec 27249 27250 27251
spec 27236 25492 27252
= 27250 27250
= 3330 1
imp 27255 27234
spec 110 27250 4717
spec 27256 27250 27257
refl 27250
law 27259
mp 27254 27258 27260
mp 27224 27253 27261
spec 92 27250 4717
mp 27224 27253 27263
= 27250 25492
spec 27256 25492 27257
+ 1 1
+ 51 27267
= 1 25494
= 25494 1
+ 27267 51
+ 26884 51
= 27272 1
+ 1 304
+ 5 304
+ 51 8
= 27275 27276
spec 34 1 4717
spec 33 51 27278
spec 27277 1 27279
+ 1 51
+ 1 27281
+ 5 51
+ 5 27283
= 27284 8
spec 15 1 4717
spec 14 51 27286
refl 27282
law 27288
subst 27285 27281 304 27287 27289
+ 26884 1
+ 5 8
= 27291 27292
spec 23 1 4717
spec 22 1 27294
spec 27293 51 27295
subst 27273 27282 27274 27290 27296
subst 27273 27274 27268 27280 27297
= 25494 27281
= 3329 1
= 26888 1
= 26891 1
+ 1 55
= 26894 8
spec 56 1 4717
refl 27303
law 27306
subst 27304 55 1 27305 27307
+ 1 218
= 26891 27309
refl 26908
law 27311
subst 27310 55 1 27305 27312
subst 27302 27303 27267 27308 27313
spec 26909 1 26916
subst 27301 26908 27267 27314 27315
= 3329 64
refl 1627
law 27318
subst 27317 216 26887 26936 27319
subst 27300 26907 27267 27316 27320
subst 27299 1627 27267 27321 25600
subst 27270 27271 27268 27298 27322
subst 27269 25492 27268 27323 25600
s 27267
= 1 27272
+ 27267 0
s 27327
s 26940
= 27329 193
add0 27267
law 27331
refl 27328
law 27333
subst 27330 27327 27267 27332 27334
addS 27267 0
law 27336
subst 27273 27328 27325 27335 27337
refl 27271
law 27339
subst 27326 27271 27325 27338 27340
= 3330 193
subst 27342 1627 27267 27321 27260
subst 27255 27325 27271 27341 27343
subst 27255 27271 27268 27298 27344
subst 27255 27268 25492 27324 27345
mp 27265 27266 27346
mp 27220 27264 27347
mp 27220 27262 27348
subst 25981 1627 252 27215 27349
subst 25454 25492 112 25976 27350
mp 20685 25491 27351
mp 25413 25442 27352
all 25005
imp 27354 89
imp 25014 27355
all 8662
imp 27357 89
imp 8671 27358
all 27359
spec 2727 400 4717
spec 27360 395 27361
spec 27356 112 27362
mp 3968 27363 4717
mp 25409 27353 27364
mp 25322 25407 27365
mp 25316 4717 27366
intro 27367
gen 27368
mp 25311 25312 27369
intro 27370
dne 27371
mp 25285 4717 27372
intro 27373
gen 27374
mp 25277 25281 27375
intro 27376
dne 27377
mp 25249 4717 27378
intro 27379
gen 27380
mp 8678 8680 27381
intro 27382
dne 27383
mp 25245 4717 27384
intro 27385
gen 27386
mp 25229 25241 27387
intro 27388
dne 27389
mp 25227 4717 27390
intro 27391
gen 27392
mp 8678 8680 27393
intro 27394
dne 27395
mp 25223 4717 27396
intro 27397
gen 27398
mp 25203 25219 27399
intro 27400
dne 27401
mp 840 4717 27402
intro 27403
gen 27404
mp 8644 8647 27405
intro 27406
dne 27407
intro 27408
intro 27409
intro 27410
gen 27411
gen 27412
gen 27413
mp 3451 25190 27414
intro 27415
imp 292 3404
all 27417
all 27418
= 7 6
imp 27420 89
all 27421
imp 27422 89
= 7 168
imp 27424 89
all 27425
imp 27426 89
imp 27427 3404
spec 27418 193 4717
spec 27428 1 27429
spec 92 193 4717
mp 27423 27430 27431
gen 27432
intro 27433
all 27428
imp 27418 27435
all 27436
= 7 0
imp 27438 89
all 27439
imp 27440 89
imp 27441 3404
all 27442
ind 27418
spec 181 1 4717
imp 97 186
imp 236 27446
imp 108 3839
imp 2680 27448
all 27449
spec 125 193 4717
spec 27450 0 27451
spec 27447 1 27452
mp 27441 27453 4717
mp 97 27454 26818
mp 180 27445 27455
intro 27456
dne 27457
intro 27458
gen 27459
mp 27443 27444 27460
= 25493 112
imp 27462 89
imp 1859 27463
imp 27464 89
imp 27465 89
all 27466
imp 27467 89
imp 1622 27468
imp 27469 89
imp 5286 27470
imp 27471 89
imp 27472 89
all 27473
= 1343 127
imp 27475 89
imp 1000 27476
imp 27477 89
imp 27478 89
all 27479
imp 27480 89
imp 387 27481
imp 27482 89
imp 394 27483
imp 27484 89
imp 27485 89
all 27486
imp 27487 89
spec 1385 5 4717
spec 27488 216 27489
= 112 17
imp 9884 89
all 27492
imp 393 1679
= 1408 395
imp 27495 89
all 27496
imp 27497 89
imp 27498 89
imp 292 27499
imp 27500 89
imp 387 27501
imp 27502 89
imp 27494 27503
imp 27504 89
imp 27505 89
all 27506
imp 27507 89
spec 1423 112 4717
spec 27508 216 27509
= 127 112
= 252 127
+ 26954 5
* 216 127
+ 27514 17
= 27515 1
= 26955 252
imp 27517 89
imp 1859 27518
imp 27519 89
imp 27520 89
all 27521
imp 27522 89
imp 1622 27523
imp 27524 89
imp 26953 27525
imp 27526 89
imp 1616 1442
+ 27514 1
= 27529 395
imp 27530 89
imp 1859 27531
imp 27532 89
imp 27533 89
all 27534
imp 27535 89
imp 1622 27536
imp 27537 89
imp 27528 27538
imp 27539 89
imp 10214 27517
imp 27540 27541
= 25617 309
imp 27543 89
imp 1859 27544
imp 27545 89
imp 27546 89
all 27547
imp 27548 89
imp 1622 27549
imp 27550 89
imp 25615 27551
imp 27552 89
imp 7780 25679
imp 27553 27554
all 27555
imp 505 1669
= 1389 400
imp 27558 89
all 27559
imp 27560 89
imp 27561 89
imp 1000 27562
imp 27563 89
imp 499 27564
imp 27565 89
imp 27557 27566
imp 27567 89
imp 27568 20902
imp 3299 27569
all 27570
all 27571
spec 2721 127 4717
spec 27572 216 27573
spec 27556 17 27574
spec 27542 1 27575
mp 27527 27576 4717
mp 9884 27577 4717
= 1645 27513
= 1361 1747
imp 27580 89
imp 1360 27581
imp 27582 89
imp 27583 89
all 27584
imp 27585 89
imp 499 27586
imp 27587 89
imp 506 27588
imp 27589 89
imp 27590 3228
imp 3288 27591
imp 3191 27592
imp 3890 27593
imp 3264 27594
all 27595
all 27596
all 27597
all 27598
all 27599
all 27600
all 27601
= 563 395
imp 27603 89
all 27604
imp 27605 89
imp 2986 3404
spec 27607 112 4717
all 27531
imp 27609 89
= 563 27514
imp 27611 89
all 27612
imp 27613 89
* 216 252
= 2059 27615
imp 27616 89
all 27617
imp 27618 89
+ 27615 1
= 27620 5
imp 27621 89
all 27622
imp 27623 89
imp 27624 5414
imp 27619 27625
= 2301 17
imp 27627 89
all 27628
imp 27629 89
imp 108 20798
imp 27630 27631
all 27632
spec 125 329 4717
spec 27633 26954 27634
spec 27626 252 27635
s 23167
+ 27637 1
= 27638 27514
imp 27639 89
all 27640
imp 27641 89
= 563 27637
imp 27643 89
all 27644
imp 27645 89
s 22462
= 2059 27647
imp 27648 89
all 27649
imp 27650 89
+ 27647 1
= 27652 5
imp 27653 89
all 27654
imp 27655 89
imp 27656 5414
imp 27651 27657
s 24030
spec 27633 27659 27634
spec 27658 26954 27660
= 329 27659
= 420 1
imp 27663 5414
spec 110 329 4717
spec 27664 27659 27665
+ 51 112
= 1 27637
= 27637 1
+ 112 51
+ 1 127
= 128 27671
spec 15 112 4717
spec 27672 51 27673
+ 127 51
= 1 27675
= 27675 1
+ 112 0
s 27678
+ 127 0
s 27680
= 27681 193
add0 112
law 27683
refl 27679
law 27685
subst 27682 27678 112 27684 27686
addS 112 0
law 27688
subst 27677 27679 329 27687 27689
refl 27670
law 27691
subst 27676 27670 329 27690 27692
= 27637 193
spec 56 112 4717
refl 27659
law 27696
subst 27694 24030 112 27695 27697
subst 27669 329 27670 27693 27698
subst 27669 27670 27667 27674 27699
subst 27668 27659 27667 27700 27697
subst 27663 27670 27667 27674 27693
subst 27663 27667 27659 27701 27702
mp 27662 27666 27703
mp 27646 27661 27704
= 27529 27514
imp 27706 89
all 27707
imp 27708 89
= 27652 27615
imp 27710 89
all 27711
imp 27712 89
imp 27624 27656
imp 27713 27714
s 22465
+ 27716 1
= 27717 17
imp 27718 89
all 27719
imp 27720 89
= 27717 5
imp 27722 89
all 27723
imp 27724 89
imp 108 27725
imp 27721 27726
all 27727
spec 125 27659 4717
spec 27728 26954 27729
spec 27715 26954 27730
= 128 127
imp 27732 89
all 27733
imp 27734 89
= 27652 3329
imp 27736 89
all 27737
imp 27738 89
imp 5384 27739
imp 2593 27740
imp 2797 27741
s 1874
+ 27743 1
= 27744 3329
imp 27745 89
all 27746
imp 27747 89
imp 108 27748
imp 387 27749
imp 2797 27750
all 27751
= 27744 148
imp 27753 89
all 27754
imp 27755 89
imp 108 27756
imp 387 27757
imp 383 27758
all 27759
all 27760
spec 852 51 4717
spec 27761 216 27762
spec 27752 112 27763
spec 27742 112 27764
mp 2797 27765 15832
mp 945 27766 8487
spec 92 112 4717
mp 27735 27767 27768
mp 27642 27731 27769
= 26954 26954
= 27514 1
imp 27772 27624
spec 110 26954 4717
spec 27773 26954 27774
refl 26954
law 27776
mp 27771 27775 27777
mp 27709 27770 27778
mp 27642 27705 27779
mp 27614 27636 27780
all 26993
imp 27782 89
imp 27002 27783
all 27005
imp 27785 89
imp 27014 27786
all 27787
spec 2727 252 4717
spec 27788 216 27789
spec 27784 112 27790
mp 27540 27791 4717
mp 27610 27781 27792
mp 27606 4717 27793
intro 27794
subst 9872 112 0 4717 25975
subst 2986 0 112 27796 24698
mp 27606 4717 27797
intro 27798
mp 1526 27795 27799
intro 27800
dne 27801
mp 27606 27608 27802
spec 4782 17 27803
+ 51 2203
= 169 27805
imp 27806 89
all 27807
imp 27808 89
imp 27809 1741
all 27810
all 27811
+ 51 511
s 27813
* 27814 5
s 27815
= 2953 27816
imp 27817 89
all 27818
imp 27819 89
* 1 27816
+ 27821 400
= 17 27822
imp 27823 89
all 27824
imp 27825 89
imp 27826 89
imp 27820 27827
imp 27828 89
imp 27829 89
imp 27812 27830
imp 27831 89
imp 27832 89
imp 232 27833
imp 27834 89
imp 27835 89
all 27836
imp 27837 89
imp 27838 89
all 27839
imp 27840 89
= 2059 27816
imp 27842 89
all 27843
imp 27844 89
+ 27821 252
= 17 27846
imp 27847 89
all 27848
imp 27849 89
imp 27850 89
imp 27845 27851
imp 27852 89
imp 27853 89
imp 27812 27854
imp 27855 89
imp 27856 89
imp 232 27857
imp 27858 89
imp 27859 89
all 27860
imp 27861 89
imp 27862 89
all 27863
imp 27864 89
imp 27865 3229
imp 3191 27866
imp 3178 27867
imp 27841 27868
all 27869
all 27870
all 27871
all 27872
all 27873
all 27874
all 27875
imp 3325 1741
all 27877
all 27878
s 216
+ 27880 1
= 27881 3330
imp 27882 89
all 27883
imp 27884 89
+ 3335 216
= 17 27886
imp 27887 89
all 27888
imp 27889 89
imp 27890 89
imp 27885 27891
imp 27892 89
imp 27893 89
imp 27879 27894
imp 27895 89
imp 27896 89
imp 232 27897
imp 27898 89
imp 27899 89
all 27900
imp 27901 89
imp 27902 89
all 27903
imp 27904 89
imp 1616 1463
= 27620 309
imp 27907 89
imp 1859 27908
imp 27909 89
imp 27910 89
all 27911
imp 27912 89
imp 1622 27913
imp 27914 89
imp 27906 27915
imp 27916 89
imp 27865 3856
imp 3191 27918
imp 4965 27919
imp 27841 27920
all 27921
all 27922
all 27923
all 27924
all 27925
all 27926
all 27927
imp 27928 4780
imp 25689 27929
imp 27917 27930
imp 27905 27931
= 2988 2164
imp 27933 89
imp 2986 27934
imp 27935 89
imp 27936 89
all 27937
imp 27938 89
imp 2982 27939
imp 27940 89
imp 2978 27941
imp 27942 89
imp 27865 3801
imp 3191 27944
imp 27943 27945
imp 27841 27946
all 27947
all 27948
all 27949
all 27950
all 27951
all 27952
all 27953
imp 27954 3311
imp 27002 27955
imp 26979 27956
imp 27905 27957
all 27958
= 2059 3330
imp 27960 89
all 27961
imp 27962 89
+ 3335 252
= 17 27964
imp 27965 89
all 27966
imp 27967 89
imp 27968 89
imp 27963 27969
imp 27970 89
imp 27971 89
imp 27879 27972
imp 27973 89
imp 27974 89
imp 232 27975
imp 27976 89
imp 27977 89
all 27978
imp 27979 89
imp 27980 89
all 27981
imp 27982 89
= 2988 2169
imp 27984 89
imp 2986 27985
imp 27986 89
imp 27987 89
all 27988
imp 27989 89
imp 2982 27990
imp 27991 89
imp 2978 27992
imp 27993 89
imp 27865 4749
imp 3191 27995
imp 27994 27996
imp 27841 27997
all 27998
all 27999
all 28000
all 28001
all 28002
all 28003
all 28004
imp 28005 3311
imp 20869 28006
imp 3432 28007
imp 27983 28008
all 28009
all 28010
= 2751 511
imp 28012 89
imp 1360 28013
imp 28014 89
imp 28015 89
all 28016
imp 28017 89
imp 499 28018
imp 28019 89
imp 2880 28020
imp 28021 89
imp 3215 4845
imp 3191 28023
imp 26030 28024
imp 3167 28025
all 28026
all 28027
all 28028
all 28029
all 28030
all 28031
all 28032
imp 28033 3311
imp 28022 28034
imp 27590 28035
imp 2859 28036
all 28037
all 28038
all 28039
= 1361 2203
imp 28041 89
imp 1360 28042
imp 28043 89
imp 28044 89
all 28045
imp 28046 89
imp 499 28047
imp 28048 89
imp 506 28049
imp 28050 89
imp 26215 3231
imp 3167 28052
all 28053
all 28054
all 28055
all 28056
all 28057
all 28058
all 28059
imp 28060 3311
imp 3130 28061
imp 28051 28062
imp 2859 28063
all 28064
all 28065
all 28066
all 28067
spec 3320 252 4717
spec 28068 127 28069
spec 28040 51 28070
spec 28011 216 28071
spec 27959 112 28072
spec 27932 17 28073
spec 3355 216 4717
mp 27905 28074 28075
mp 27540 28076 4717
mp 27527 28077 4717
imp 4965 3858
imp 3264 28079
all 28080
all 28081
all 28082
all 28083
all 28084
all 28085
spec 28086 304 4717
gen 28087
mp 27876 28078 28088
mp 27602 27804 28089
subst 9872 112 17 28090 25975
= 26955 27513
= 51 0
imp 28093 1463
= 7 51
imp 28095 89
all 28096
imp 28097 89
+ 22462 1
= 28099 252
imp 28100 89
imp 28098 28101
imp 28102 89
imp 28103 89
all 28104
imp 28105 89
imp 24502 28106
imp 28107 89
imp 28094 28108
imp 28109 89
imp 236 1741
all 28111
all 28112
imp 28113 276
imp 28114 89
imp 28115 89
imp 232 28116
imp 28117 89
imp 28118 89
all 28119
imp 28120 89
imp 28121 89
all 28122
imp 28123 89
imp 28093 1441
+ 22465 1
= 28126 395
imp 28127 89
imp 28098 28128
imp 28129 89
imp 28130 89
all 28131
imp 28132 89
imp 24502 28133
imp 28134 89
imp 28125 28135
imp 28136 89
imp 28093 1440
+ 22508 1
= 28139 309
imp 28140 89
imp 28098 28141
imp 28142 89
imp 28143 89
all 28144
imp 28145 89
imp 24502 28146
imp 28147 89
imp 28138 28148
imp 28149 89
imp 10214 1569
imp 28137 28151
imp 28124 28152
imp 7112 28153
imp 28150 28154
imp 28124 28155
imp 28093 2264
+ 22578 1
= 28158 400
imp 28159 89
imp 28098 28160
imp 28161 89
imp 28162 89
all 28163
imp 28164 89
imp 24502 28165
imp 28166 89
imp 28157 28167
imp 28168 89
imp 1616 16985
= 2342 400
imp 28171 89
all 28172
imp 28173 89
imp 28174 89
imp 2341 28175
imp 28176 89
imp 1622 28177
imp 28178 89
imp 28170 28179
imp 28180 89
imp 28093 393
+ 1874 1
= 28183 309
imp 28184 89
imp 28098 28185
imp 28186 89
imp 28187 89
all 28188
imp 28189 89
imp 24502 28190
imp 28191 89
imp 28182 28192
imp 28193 89
imp 28194 3228
imp 28124 28195
imp 28181 28196
imp 28169 28197
imp 28124 28198
all 28199
imp 28093 1615
* 51 511
+ 28202 1
= 28203 511
imp 28204 89
imp 28098 28205
imp 28206 89
imp 28207 89
all 28208
imp 28209 89
imp 24502 28210
imp 28211 89
imp 28201 28212
imp 28213 89
imp 1616 16810
= 2324 511
imp 28216 89
all 28217
imp 28218 89
imp 28219 89
imp 2323 28220
imp 28221 89
imp 1622 28222
imp 28223 89
imp 28215 28224
imp 28225 89
= 2059 219
imp 28227 89
all 28228
imp 28229 89
+ 224 252
= 17 28231
imp 28232 89
all 28233
imp 28234 89
imp 28235 89
imp 28230 28236
imp 28237 89
imp 28238 89
imp 28113 28239
imp 28240 89
imp 28241 89
imp 232 28242
imp 28243 89
imp 28244 89
all 28245
imp 28246 89
imp 28247 89
all 28248
imp 28249 89
imp 2113 4781
imp 3299 28251
imp 28250 28252
imp 28226 28253
imp 28214 28254
imp 28124 28255
all 28256
all 28257
imp 28093 2234
* 51 1747
+ 28260 1
= 28261 1747
imp 28262 89
imp 28098 28263
imp 28264 89
imp 28265 89
all 28266
imp 28267 89
imp 24502 28268
imp 28269 89
imp 28259 28270
imp 28271 89
imp 28250 3433
imp 19875 28273
imp 28272 28274
imp 28124 28275
all 28276
all 28277
all 28278
= 28099 2203
imp 28280 89
imp 28098 28281
imp 28282 89
imp 28283 89
all 28284
imp 28285 89
imp 24502 28286
imp 28287 89
imp 28094 28288
imp 28289 89
imp 28250 27591
imp 3191 28291
imp 28290 28292
imp 28124 28293
all 28294
all 28295
all 28296
all 28297
= 2953 219
imp 28299 89
all 28300
imp 28301 89
+ 224 400
= 17 28303
imp 28304 89
all 28305
imp 28306 89
imp 28307 89
imp 28302 28308
imp 28309 89
imp 28310 89
imp 28113 28311
imp 28312 89
imp 28313 89
imp 232 28314
imp 28315 89
imp 28316 89
all 28317
imp 28318 89
imp 28319 89
all 28320
imp 28321 89
imp 28051 3228
imp 28250 28323
imp 3191 28324
imp 4771 28325
imp 28322 28326
all 28327
all 28328
all 28329
all 28330
all 28331
imp 3178 3892
imp 3264 28333
all 28334
all 28335
all 28336
all 28337
all 28338
all 28339
spec 28340 0 4717
spec 28332 51 28341
spec 28298 252 28342
spec 28279 5 28343
spec 28258 51 28344
spec 28200 127 28345
spec 28156 1 28346
spec 287 216 4717
mp 28124 28347 28348
+ 22462 0
= 28350 252
imp 28351 89
imp 24502 28352
imp 28353 89
imp 28130 28150
+ 218 1
= 28356 309
imp 28357 89
imp 28098 28358
imp 28359 89
= 28183 400
imp 28361 89
imp 28098 28362
imp 28363 89
imp 28364 89
all 28365
imp 28366 89
imp 24502 28367
imp 28368 89
imp 28182 28369
imp 28370 89
imp 28360 28371
all 28372
imp 27007 3432
all 28374
all 28375
spec 1376 252 4717
spec 28376 51 28377
spec 28373 252 28378
spec 28355 0 28379
mp 24502 4717 24506
+ 22465 0
= 28382 1
+ 252 0
add0 252
law 28385
= 28382 26701
spec 56 252 4717
refl 28350
law 28389
subst 28387 22462 252 28388 28390
subst 28383 28384 252 28386 28391
mp 28351 28381 28392
intro 28393
mp 28354 28380 28394
mp 28137 28349 28395
mp 7124 28396 4717
mp 28124 28397 28348
+ 23167 0
= 28399 127
imp 28400 89
imp 24502 28401
imp 28402 89
imp 28103 28137
= 28356 395
imp 28405 89
imp 28098 28406
imp 28407 89
imp 28408 28194
all 28409
spec 20908 51 20909
spec 28410 127 28411
spec 28404 0 28412
= 28350 1
add0 127
law 28415
= 28350 26701
spec 56 127 4717
refl 28399
law 28419
subst 28417 23167 127 28418 28420
subst 28414 27680 127 28416 28421
mp 28400 28381 28422
intro 28423
mp 28403 28413 28424
mp 28110 28398 28425
mp 9884 28426 4717
refl 5
law 28428
subst 1406 5 1 28427 28429
refl 25617
law 28431
subst 28092 1 5 28430 28432
subst 27579 17 112 28091 28433
subst 27516 25617 127 27578 28434
= 1 27515
imp 7780 27530
imp 27917 28437
spec 26983 112 26990
spec 28438 5 28439
mp 27540 28440 4717
mp 7124 28441 4717
refl 27513
law 28443
subst 28436 27513 252 28442 28444
subst 24680 27513 127 28435 28445
mp 27512 4717 28446
intro 28447
gen 28448
mp 27493 27510 28449
intro 28450
dne 28451
mp 27511 4717 28452
intro 28453
gen 28454
mp 27493 27510 28455
intro 28456
dne 28457
mp 27491 4717 28458
intro 28459
gen 28460
mp 27474 27490 28461
intro 28462
dne 28463
mp 37 4717 28464
intro 28465
gen 28466
mp 27474 27490 28467
intro 28468
dne 28469
mp 104 4717 28470
intro 28471
spec 3401 1 4717
= 2988 400
imp 28474 89
imp 2986 28475
imp 28476 89
imp 28477 89
all 28478
imp 28479 89
imp 2982 28480
imp 28481 89
imp 2978 28482
imp 28483 89
imp 28484 3435
imp 3264 28485
all 28486
all 28487
all 28488
all 28489
all 28490
all 28491
all 28492
subst 28493 5 0 4717 4717
mp 3399 28473 28494
subst 1569 0 1 28495 4717
mp 104 4717 28496
intro 28497
mp 1522 28472 28498
intro 28499
dne 28500
intro 28501
gen 28502
intro 28503
imp 1360 3404
spec 28505 1 4717
imp 121 186
imp 1201 28507
spec 27450 5 27451
spec 28508 17 28509
mp 292 28510 4717
spec 6578 17 6579
mp 615 28512 4717
mp 956 28511 28513
mp 1000 28506 28514
intro 28515
gen 28516
mp 27418 28504 28517
intro 28518
gen 28519
intro 28520
gen 28521
mp 27437 27461 28522
mp 27419 27434 28523
mp 3405 27416 28524
intro 28525
spec 3364 1 4717
imp 20794 89
all 28528
spec 8645 112 8646
imp 3376 89
all 28531
imp 28532 89
spec 1385 0 4717
spec 28533 1 28534
mp 5323 5338 4717
subst 5312 5 0 28536 4717
mp 5297 5300 28537
= 3034 0
imp 28539 89
imp 1561 28540
imp 28541 89
imp 28542 89
all 28543
imp 28544 89
imp 945 28545
imp 28546 89
imp 2608 28547
imp 28548 89
imp 10214 104
imp 24979 28550
imp 1775 28551
imp 3509 28552
imp 28549 28553
imp 19307 28554
= 2282 19342
imp 28556 89
all 28557
imp 28558 89
+ 19347 309
= 17 28560
imp 28561 89
all 28562
imp 28563 89
imp 28564 89
imp 28559 28565
imp 28566 89
imp 28567 89
imp 19340 28568
imp 28569 89
imp 28570 89
imp 232 28571
imp 28572 89
imp 28573 89
all 28574
imp 28575 89
imp 28576 89
all 28577
imp 28578 89
imp 1463 1442
+ 2925 1
= 28581 0
imp 28582 89
imp 20728 28583
imp 28584 89
imp 28585 89
all 28586
imp 28587 89
imp 2593 28588
imp 28589 89
imp 28580 28590
imp 28591 89
imp 2264 393
+ 4008 1
= 28594 1747
imp 28595 89
imp 5756 28596
imp 28597 89
imp 28598 89
all 28599
imp 28600 89
imp 5752 28601
imp 28602 89
imp 28593 28603
imp 28604 89
imp 2113 1569
imp 28605 28606
imp 25519 28607
imp 8875 28608
imp 28592 28609
imp 28579 28610
all 28611
= 2953 25108
imp 28613 89
all 28614
imp 28615 89
+ 25113 400
= 17 28617
imp 28618 89
all 28619
imp 28620 89
imp 28621 89
imp 28616 28622
imp 28623 89
imp 28624 89
imp 25106 28625
imp 28626 89
imp 28627 89
imp 232 28628
imp 28629 89
imp 28630 89
all 28631
imp 28632 89
imp 28633 89
all 28634
imp 28635 89
= 2059 25108
imp 28637 89
all 28638
imp 28639 89
+ 25113 252
= 17 28641
imp 28642 89
all 28643
imp 28644 89
imp 28645 89
imp 28640 28646
imp 28647 89
imp 28648 89
imp 25106 28649
imp 28650 89
imp 28651 89
imp 232 28652
imp 28653 89
imp 28654 89
all 28655
imp 28656 89
imp 28657 89
all 28658
imp 28659 89
imp 28660 28323
imp 3191 28661
imp 3390 28662
imp 28636 28663
all 28664
all 28665
= 1786 0
imp 28667 89
imp 1784 28668
imp 28669 89
imp 28670 89
all 28671
imp 28672 89
imp 1780 28673
imp 28674 89
imp 1776 28675
imp 28676 89
imp 25585 3229
imp 6957 28678
imp 28677 28679
imp 8139 28680
all 28681
all 28682
all 28683
= 25419 0
imp 28685 89
imp 5756 28686
imp 28687 89
imp 28688 89
all 28689
imp 28690 89
imp 5752 28691
imp 28692 89
imp 25520 28693
imp 28694 89
= 2059 6729
imp 28696 89
all 28697
imp 28698 89
+ 6734 252
= 17 28700
imp 28701 89
all 28702
imp 28703 89
imp 28704 89
imp 28699 28705
imp 28706 89
imp 28707 89
imp 6725 28708
imp 28709 89
imp 28710 89
imp 232 28711
imp 28712 89
imp 28713 89
all 28714
imp 28715 89
imp 28716 89
all 28717
imp 28718 89
imp 28719 3856
imp 3191 28720
imp 28695 28721
imp 8163 28722
all 28723
all 28724
all 28725
all 28726
= 2953 6869
imp 28728 89
all 28729
imp 28730 89
+ 6874 400
= 17 28732
imp 28733 89
all 28734
imp 28735 89
imp 28736 89
imp 28731 28737
imp 28738 89
imp 28739 89
imp 6865 28740
imp 28741 89
imp 28742 89
imp 232 28743
imp 28744 89
imp 28745 89
all 28746
imp 28747 89
imp 28748 89
all 28749
imp 28750 89
= 2059 6869
imp 28752 89
all 28753
imp 28754 89
+ 6874 252
= 17 28756
imp 28757 89
all 28758
imp 28759 89
imp 28760 89
imp 28755 28761
imp 28762 89
imp 28763 89
imp 6865 28764
imp 28765 89
imp 28766 89
imp 232 28767
imp 28768 89
imp 28769 89
all 28770
imp 28771 89
imp 28772 89
all 28773
imp 28774 89
imp 28775 3801
imp 3191 28776
imp 3390 28777
imp 28751 28778
all 28779
all 28780
all 28781
all 28782
all 28783
imp 3390 4751
imp 3264 28785
all 28786
all 28787
all 28788
all 28789
all 28790
all 28791
spec 28792 395 4717
spec 28784 17 28793
spec 28727 5 28794
spec 28684 1 28795
spec 28666 252 28796
spec 28612 127 28797
spec 28555 112 28798
mp 3288 28799 4717
mp 5323 28800 4717
mp 2113 28801 4717
mp 3264 28802 4717
mp 28484 28803 4717
mp 3191 28804 4717
subst 2101 1 112 28805 8369
subst 4781 1 0 28538 28806
mp 1442 4717 28807
intro 28808
gen 28809
mp 8678 8680 28810
intro 28811
dne 28812
mp 505 4717 28813
intro 28814
gen 28815
mp 28532 28535 28816
intro 28817
dne 28818
mp 393 4717 28819
intro 28820
gen 28821
mp 28529 28530 28822
intro 28823
dne 28824
intro 28825
intro 28826
intro 28827
gen 28828
gen 28829
gen 28830
gen 28831
mp 3363 28527 28832
subst 2101 1 0 28833 8369
intro 28834
gen 28835
mp 3402 28526 28836
intro 28837
imp 393 297
+ 20879 1
= 28840 0
imp 28841 89
imp 1000 28842
imp 28843 89
imp 28844 89
all 28845
imp 28846 89
imp 387 28847
imp 28848 89
imp 28839 28849
imp 28850 89
= 2751 0
imp 28852 89
imp 1360 28853
imp 28854 89
imp 28855 89
all 28856
imp 28857 89
imp 499 28858
imp 28859 89
imp 2880 28860
imp 28861 89
imp 28862 104
imp 5323 28863
= 147 0
imp 28865 89
imp 1561 28866
imp 28867 89
imp 28868 89
all 28869
imp 28870 89
imp 945 28871
imp 28872 89
imp 2896 28873
imp 28874 89
imp 5335 104
imp 28875 28876
all 28877
all 28864
all 28879
spec 2894 0 4717
spec 28880 5 28881
spec 28878 1 28882
spec 28864 0 28883
mp 3376 28884 4717
intro 8429
mp 28839 4717 28886
* 5 0
+ 28888 0
= 28889 0
imp 28890 89
imp 387 28891
imp 28892 89
spec 28845 0 4717
mp 387 4717 4717
+ 20879 0
= 28896 1
+ 0 0
add0 0
law 28899
= 28896 26701
mul0 5
law 28902
refl 28889
law 28904
subst 28901 28888 0 28903 28905
subst 28897 28898 0 28900 28906
mp 28890 28895 28907
intro 28908
mp 28893 28894 28909
intro 28910
intro 28911
mp 28848 28887 28912
intro 28913
mp 28851 28885 28914
intro 28915
gen 28916
gen 28917
mp 3379 28838 28918
intro 28919
imp 25203 89
spec 1385 17 4717
spec 28921 1 28922
imp 5785 721
imp 3496 28924
imp 3485 28925
imp 20741 2114
imp 20719 28927
all 28928
imp 3299 2114
imp 3288 28930
all 28931
all 28932
imp 2792 1442
= 2301 1726
imp 28935 89
all 28936
imp 28937 89
imp 28938 89
imp 24599 28939
imp 28940 89
imp 28941 89
imp 20794 28942
imp 28943 89
imp 28944 89
all 28945
imp 28946 89
imp 2593 28947
imp 2797 28948
imp 28949 89
imp 28580 28950
imp 28951 89
imp 28952 89
imp 28934 28953
imp 28954 89
= 2282 1726
imp 28956 89
all 28957
imp 28958 89
imp 28959 89
imp 24679 28960
imp 28961 89
imp 28962 89
imp 2811 28963
imp 28964 89
imp 28965 89
all 28966
imp 28967 89
imp 2982 28968
imp 2797 28969
imp 28970 89
imp 8710 28971
imp 28972 89
imp 28973 89
imp 2793 28974
imp 28975 89
imp 3432 2114
imp 2859 28977
all 28978
all 28979
all 28980
imp 28976 28981
imp 1877 28982
spec 2878 127 4717
spec 28983 112 28984
mp 1663 28985 4717
mp 28955 28986 4717
spec 28933 17 28987
spec 28929 5 28988
spec 28926 1 28989
mp 2859 28990 4717
mp 2870 28991 4717
mp 2113 28992 4717
imp 3485 20687
imp 20719 20742
all 28995
imp 3288 20750
all 28997
all 28998
imp 2859 20759
all 29000
all 29001
all 29002
spec 29003 112 4717
spec 28999 17 29004
spec 28996 5 29005
spec 28994 1 29006
mp 2859 29007 4717
mp 2870 29008 4717
mp 2113 29009 4717
subst 2101 1 0 29010 8369
subst 3400 1 51 28993 29011
mp 24498 24507 29012
mp 89 4717 29013
intro 29014
gen 29015
mp 8678 8680 29016
intro 29017
dne 29018
mp 89 4717 29019
intro 29020
gen 29021
mp 27487 28923 29022
intro 29023
dne 29024
mp 89 4717 29025
intro 29026
gen 29027
mp 8644 8647 29028
intro 29029
dne 29030
mp 89 4717 29031
intro 29032
gen 29033
mp 8639 8642 29034
intro 29035
dne 29036
intro 29037
dne 29038
intro 29039
gen 29040
mp 3365 28920 29041
intro 29042
imp 3325 706
all 29044
all 29045
imp 29046 3344
imp 29047 89
imp 29048 89
imp 232 29049
imp 29050 89
imp 29051 89
all 29052
imp 29053 89
imp 29054 89
all 29055
imp 29056 89
* 112 127
s 29058
+ 29059 1
= 29060 3330
imp 29061 89
all 29062
imp 29063 89
+ 3335 29058
= 17 29065
imp 29066 89
all 29067
imp 29068 89
imp 29069 89
imp 29064 29070
imp 29071 89
imp 29072 89
imp 29046 29073
imp 29074 89
imp 29075 89
imp 232 29076
imp 29077 89
imp 29078 89
all 29079
imp 29080 89
imp 29081 89
all 29082
imp 29083 89
imp 720 29084
spec 1248 1 4717
spec 1247 0 29086
spec 29085 51 29087
spec 287 1 4717
mp 287 29088 29089
subst 29057 55 1 27305 29090
gen 29091
mp 3356 29043 29092
intro 29093
+ 2169 1721
= 169 29095
imp 29096 89
all 29097
imp 29098 89
imp 29099 1741
all 29100
all 29101
+ 2159 1747
s 29103
* 29104 5
s 29105
= 330 29106
imp 29107 89
all 29108
imp 29109 89
* 1 29106
+ 29111 112
= 17 29112
imp 29113 89
all 29114
imp 29115 89
imp 29116 89
imp 29110 29117
imp 29118 89
imp 29119 89
imp 29102 29120
imp 29121 89
imp 29122 89
imp 232 29123
imp 29124 89
imp 29125 89
all 29126
imp 29127 89
imp 29128 89
all 29129
imp 29130 89
imp 29131 89
all 29132
+ 1747 395
spec 8645 29134 8646
spec 8817 1 8818
+ 2238 2164
= 169 29137
imp 29138 89
all 29139
imp 29140 89
imp 29141 1741
all 29142
all 29143
+ 2127 2161
s 29145
* 29146 5
s 29147
= 330 29148
imp 29149 89
all 29150
imp 29151 89
* 1 29148
+ 29153 112
= 17 29154
imp 29155 89
all 29156
imp 29157 89
imp 29158 89
imp 29152 29159
imp 29160 89
imp 29161 89
imp 29144 29162
imp 29163 89
imp 29164 89
imp 232 29165
imp 29166 89
imp 29167 89
all 29168
imp 29169 89
imp 29170 89
all 29171
imp 29172 89
imp 29173 89
all 29174
spec 8645 3139 8646
spec 16803 1 16804
= 395 5
imp 1616 29178
= 2287 17
imp 29180 89
all 29181
imp 29182 89
imp 29183 89
imp 2286 29184
imp 29185 89
imp 1622 29186
imp 29187 89
imp 29179 29188
imp 29189 89
= 309 17
imp 1616 29191
= 6620 112
imp 29193 89
all 29194
imp 29195 89
imp 29196 89
imp 6619 29197
imp 29198 89
imp 1622 29199
imp 29200 89
imp 29192 29201
imp 29202 89
imp 5785 8188
imp 29203 29204
imp 1871 104
imp 1656 29206
all 29207
imp 505 1842
= 1583 252
imp 29210 89
all 29211
imp 29212 89
imp 29213 89
imp 1201 29214
imp 29215 89
imp 499 29216
imp 29217 89
imp 29209 29218
imp 29219 89
imp 505 9872
= 1389 252
imp 29222 89
all 29223
imp 29224 89
imp 29225 89
imp 1000 29226
imp 29227 89
imp 499 29228
imp 29229 89
imp 29221 29230
imp 29231 89
imp 29232 104
imp 29220 29233
all 29234
all 29235
spec 1599 5 4717
spec 29236 216 29237
spec 29208 395 29238
spec 29205 1 29239
imp 1616 8188
= 6620 5
imp 29242 89
all 29243
imp 29244 89
imp 29245 89
imp 6619 29246
imp 29247 89
imp 1622 29248
imp 29249 89
imp 29241 29250
imp 29251 89
+ 2060 2127
= 169 29253
imp 29254 89
all 29255
imp 29256 89
imp 29257 1741
all 29258
all 29259
s 29137
* 29261 5
s 29262
= 2059 29263
imp 29264 89
all 29265
imp 29266 89
* 1 29263
+ 29268 252
= 17 29269
imp 29270 89
all 29271
imp 29272 89
imp 29273 89
imp 29267 29274
imp 29275 89
imp 29276 89
imp 29260 29277
imp 29278 89
imp 29279 89
imp 232 29280
imp 29281 89
imp 29282 89
all 29283
imp 29284 89
imp 29285 89
all 29286
imp 29287 89
= 27101 2159
imp 29289 89
imp 16719 29290
imp 29291 89
imp 29292 89
all 29293
imp 29294 89
imp 16715 29295
imp 29296 89
imp 27099 29297
imp 29298 89
= 8910 6869
imp 29300 89
all 29301
imp 29302 89
+ 6874 2203
= 17 29304
imp 29305 89
all 29306
imp 29307 89
imp 29308 89
imp 29303 29309
imp 29310 89
imp 29311 89
imp 6865 29312
imp 29313 89
imp 29314 89
imp 232 29315
imp 29316 89
imp 29317 89
all 29318
imp 29319 89
imp 29320 89
all 29321
imp 29322 89
= 22827 2130
imp 29324 89
imp 7474 29325
imp 29326 89
imp 29327 89
all 29328
imp 29329 89
imp 7470 29330
imp 29331 89
imp 22825 29332
imp 29333 89
= 22859 2238
imp 29335 89
imp 9453 29336
imp 29337 89
imp 29338 89
all 29339
imp 29340 89
imp 9449 29341
imp 29342 89
imp 22857 29343
imp 29344 89
= 6690 7025
imp 29346 89
all 29347
imp 29348 89
+ 7030 1721
= 17 29350
imp 29351 89
all 29352
imp 29353 89
imp 29354 89
imp 29349 29355
imp 29356 89
imp 29357 89
imp 7021 29358
imp 29359 89
imp 29360 89
imp 232 29361
imp 29362 89
imp 29363 89
all 29364
imp 29365 89
imp 29366 89
all 29367
imp 29368 89
= 6642 2164
imp 29370 89
imp 6640 29371
imp 29372 89
imp 29373 89
all 29374
imp 29375 89
imp 6636 29376
imp 29377 89
imp 6632 29378
imp 29379 89
+ 2191 2130
= 169 29381
imp 29382 89
all 29383
imp 29384 89
imp 29385 1741
all 29386
all 29387
+ 2089 2169
s 29389
* 29390 5
s 29391
= 2301 29392
imp 29393 89
all 29394
imp 29395 89
* 1 29392
+ 29397 395
= 17 29398
imp 29399 89
all 29400
imp 29401 89
imp 29402 89
imp 29396 29403
imp 29404 89
imp 29405 89
imp 29388 29406
imp 29407 89
imp 29408 89
imp 232 29409
imp 29410 89
imp 29411 89
all 29412
imp 29413 89
imp 29414 89
all 29415
imp 29416 89
= 1563 2238
imp 29418 89
imp 1561 29419
imp 29420 89
imp 29421 89
all 29422
imp 29423 89
imp 945 29424
imp 29425 89
imp 5324 29426
imp 29427 89
imp 29428 5972
imp 29417 29429
imp 29380 29430
imp 29369 29431
imp 29345 29432
imp 9443 29433
= 22904 2089
imp 29435 89
imp 9756 29436
imp 29437 89
imp 29438 89
all 29439
imp 29440 89
imp 9752 29441
imp 29442 89
imp 22902 29443
imp 29444 89
= 6726 7189
imp 29446 89
all 29447
imp 29448 89
+ 7194 2161
= 17 29450
imp 29451 89
all 29452
imp 29453 89
imp 29454 89
imp 29449 29455
imp 29456 89
imp 29457 89
imp 7186 29458
imp 29459 89
imp 29460 89
imp 232 29461
imp 29462 89
imp 29463 89
all 29464
imp 29465 89
imp 29466 89
all 29467
imp 29468 89
= 6793 2169
imp 29470 89
imp 6763 29471
imp 29472 89
imp 29473 89
all 29474
imp 29475 89
imp 6759 29476
imp 29477 89
imp 6791 29478
imp 29479 89
+ 2051 2238
= 169 29481
imp 29482 89
all 29483
imp 29484 89
imp 29485 1741
all 29486
all 29487
s 29253
* 29489 5
s 29490
= 563 29491
imp 29492 89
all 29493
imp 29494 89
* 1 29491
+ 29496 127
= 17 29497
imp 29498 89
all 29499
imp 29500 89
imp 29501 89
imp 29495 29502
imp 29503 89
imp 29504 89
imp 29488 29505
imp 29506 89
imp 29507 89
imp 232 29508
imp 29509 89
imp 29510 89
all 29511
imp 29512 89
imp 29513 89
all 29514
imp 29515 89
= 1343 2089
imp 29517 89
imp 1000 29518
imp 29519 89
imp 29520 89
all 29521
imp 29522 89
imp 387 29523
imp 29524 89
imp 394 29525
imp 29526 89
imp 29527 8492
imp 29516 29528
imp 29480 29529
imp 29469 29530
imp 29445 29531
imp 9746 29532
all 29533
= 22950 2060
imp 29535 89
imp 10074 29536
imp 29537 89
imp 29538 89
all 29539
imp 29540 89
imp 10070 29541
imp 29542 89
imp 22948 29543
imp 29544 89
= 6866 2133
imp 29546 89
all 29547
imp 29548 89
+ 2138 2159
= 17 29550
imp 29551 89
all 29552
imp 29553 89
imp 29554 89
imp 29549 29555
imp 29556 89
imp 29557 89
imp 2126 29558
imp 29559 89
imp 29560 89
imp 232 29561
imp 29562 89
imp 29563 89
all 29564
imp 29565 89
imp 29566 89
all 29567
imp 29568 89
imp 2204 505
* 1721 112
+ 29571 1
= 29572 2127
imp 29573 89
imp 6903 29574
imp 29575 89
imp 29576 89
all 29577
imp 29578 89
imp 6899 29579
imp 29580 89
imp 29570 29581
imp 29582 89
+ 5197 2089
= 169 29584
imp 29585 89
all 29586
imp 29587 89
imp 29588 1741
all 29589
all 29590
s 29381
* 29592 5
s 29593
= 563 29594
imp 29595 89
all 29596
imp 29597 89
* 1 29594
+ 29599 127
= 17 29600
imp 29601 89
all 29602
imp 29603 89
imp 29604 89
imp 29598 29605
imp 29606 89
imp 29607 89
imp 29591 29608
imp 29609 89
imp 29610 89
imp 232 29611
imp 29612 89
imp 29613 89
all 29614
imp 29615 89
imp 29616 89
all 29617
imp 29618 89
= 1343 2060
imp 29620 89
imp 1000 29621
imp 29622 89
imp 29623 89
all 29624
imp 29625 89
imp 387 29626
imp 29627 89
imp 394 29628
imp 29629 89
imp 29630 1569
imp 29619 29631
imp 29583 29632
imp 29569 29633
imp 29545 29634
imp 10064 29635
all 29636
all 29637
= 23481 2191
imp 29639 89
imp 10404 29640
imp 29641 89
imp 29642 89
all 29643
imp 29644 89
imp 10400 29645
imp 29646 89
imp 23479 29647
imp 29648 89
= 2301 7439
imp 29650 89
all 29651
imp 29652 89
+ 7444 395
= 17 29654
imp 29655 89
all 29656
imp 29657 89
imp 29658 89
imp 29653 29659
imp 29660 89
imp 29661 89
imp 7435 29662
imp 29663 89
imp 29664 89
imp 232 29665
imp 29666 89
imp 29667 89
all 29668
imp 29669 89
imp 29670 89
all 29671
imp 29672 89
= 3034 2130
imp 29674 89
imp 1561 29675
imp 29676 89
imp 29677 89
all 29678
imp 29679 89
imp 945 29680
imp 29681 89
imp 2608 29682
imp 29683 89
+ 2027 2060
= 169 29685
imp 29686 89
all 29687
imp 29688 89
imp 29689 1741
all 29690
all 29691
s 29481
* 29693 5
s 29694
= 563 29695
imp 29696 89
all 29697
imp 29698 89
* 1 29695
+ 29700 127
= 17 29701
imp 29702 89
all 29703
imp 29704 89
imp 29705 89
imp 29699 29706
imp 29707 89
imp 29708 89
imp 29692 29709
imp 29710 89
imp 29711 89
imp 232 29712
imp 29713 89
imp 29714 89
all 29715
imp 29716 89
imp 29717 89
all 29718
imp 29719 89
= 1343 2191
imp 29721 89
imp 1000 29722
imp 29723 89
imp 29724 89
all 29725
imp 29726 89
imp 387 29727
imp 29728 89
imp 394 29729
imp 29730 89
imp 29731 1569
imp 29720 29732
imp 29684 29733
imp 29673 29734
imp 29649 29735
imp 10394 29736
all 29737
all 29738
all 29739
= 23084 2051
imp 29741 89
imp 10745 29742
imp 29743 89
imp 29744 89
all 29745
imp 29746 89
imp 10741 29747
imp 29748 89
imp 23082 29749
imp 29750 89
= 2301 7570
imp 29752 89
all 29753
imp 29754 89
+ 7575 395
= 17 29756
imp 29757 89
all 29758
imp 29759 89
imp 29760 89
imp 29755 29761
imp 29762 89
imp 29763 89
imp 7567 29764
imp 29765 89
imp 29766 89
imp 232 29767
imp 29768 89
imp 29769 89
all 29770
imp 29771 89
imp 29772 89
all 29773
imp 29774 89
+ 1992 2191
= 169 29776
imp 29777 89
all 29778
imp 29779 89
imp 29780 1741
all 29781
all 29782
s 29584
* 29784 5
s 29785
= 563 29786
imp 29787 89
all 29788
imp 29789 89
* 1 29786
+ 29791 127
= 17 29792
imp 29793 89
all 29794
imp 29795 89
imp 29796 89
imp 29790 29797
imp 29798 89
imp 29799 89
imp 29783 29800
imp 29801 89
imp 29802 89
imp 232 29803
imp 29804 89
imp 29805 89
all 29806
imp 29807 89
imp 29808 89
all 29809
imp 29810 89
= 1343 2051
imp 29812 89
imp 1000 29813
imp 29814 89
imp 29815 89
all 29816
imp 29817 89
imp 387 29818
imp 29819 89
imp 394 29820
imp 29821 89
imp 29822 1569
imp 29811 29823
imp 3045 29824
imp 29775 29825
imp 29751 29826
imp 10735 29827
all 29828
all 29829
all 29830
all 29831
= 2953 9998
imp 29833 89
all 29834
imp 29835 89
+ 10003 400
= 17 29837
imp 29838 89
all 29839
imp 29840 89
imp 29841 89
imp 29836 29842
imp 29843 89
imp 29844 89
imp 9995 29845
imp 29846 89
imp 29847 89
imp 232 29848
imp 29849 89
imp 29850 89
all 29851
imp 29852 89
imp 29853 89
all 29854
imp 29855 89
= 2988 5197
imp 29857 89
imp 2986 29858
imp 29859 89
imp 29860 89
all 29861
imp 29862 89
imp 2982 29863
imp 29864 89
imp 2978 29865
imp 29866 89
= 2301 2063
imp 29868 89
all 29869
imp 29870 89
+ 2068 395
= 17 29872
imp 29873 89
all 29874
imp 29875 89
imp 29876 89
imp 29871 29877
imp 29878 89
imp 29879 89
imp 2058 29880
imp 29881 89
imp 29882 89
imp 232 29883
imp 29884 89
imp 29885 89
all 29886
imp 29887 89
imp 29888 89
all 29889
imp 29890 89
+ 1946 2051
= 169 29892
imp 29893 89
all 29894
imp 29895 89
imp 29896 1741
all 29897
all 29898
s 29685
* 29900 5
s 29901
= 563 29902
imp 29903 89
all 29904
imp 29905 89
* 1 29902
+ 29907 127
= 17 29908
imp 29909 89
all 29910
imp 29911 89
imp 29912 89
imp 29906 29913
imp 29914 89
imp 29915 89
imp 29899 29916
imp 29917 89
imp 29918 89
imp 232 29919
imp 29920 89
imp 29921 89
all 29922
imp 29923 89
imp 29924 89
all 29925
imp 29926 89
= 1343 5197
imp 29928 89
imp 1000 29929
imp 29930 89
imp 29931 89
all 29932
imp 29933 89
imp 387 29934
imp 29935 89
imp 394 29936
imp 29937 89
imp 29938 1569
imp 29927 29939
imp 3045 29940
imp 29891 29941
imp 29867 29942
imp 29856 29943
all 29944
all 29945
all 29946
all 29947
all 29948
= 2953 10328
imp 29950 89
all 29951
imp 29952 89
+ 10333 400
= 17 29954
imp 29955 89
all 29956
imp 29957 89
imp 29958 89
imp 29953 29959
imp 29960 89
imp 29961 89
imp 10325 29962
imp 29963 89
imp 29964 89
imp 232 29965
imp 29966 89
imp 29967 89
all 29968
imp 29969 89
imp 29970 89
all 29971
imp 29972 89
+ 1817 2203
= 169 29974
imp 29975 89
all 29976
imp 29977 89
imp 29978 1741
all 29979
all 29980
+ 1992 511
s 29982
* 29983 5
s 29984
= 563 29985
imp 29986 89
all 29987
imp 29988 89
* 1 29985
+ 29990 127
= 17 29991
imp 29992 89
all 29993
imp 29994 89
imp 29995 89
imp 29989 29996
imp 29997 89
imp 29998 89
imp 29981 29999
imp 30000 89
imp 30001 89
imp 232 30002
imp 30003 89
imp 30004 89
all 30005
imp 30006 89
imp 30007 89
all 30008
imp 30009 89
= 1343 2027
imp 30011 89
imp 1000 30012
imp 30013 89
imp 30014 89
all 30015
imp 30016 89
imp 387 30017
imp 30018 89
imp 394 30019
imp 30020 89
imp 30021 1569
imp 30010 30022
imp 3045 30023
imp 3033 30024
imp 15861 30025
imp 29973 30026
all 30027
all 30028
all 30029
all 30030
all 30031
all 30032
= 1343 1992
imp 30034 89
imp 1000 30035
imp 30036 89
imp 30037 89
all 30038
imp 30039 89
imp 387 30040
imp 30041 89
imp 394 30042
imp 30043 89
imp 30044 1569
imp 3082 30045
imp 3045 30046
imp 3033 30047
imp 14883 30048
imp 2977 30049
all 30050
all 30051
all 30052
all 30053
all 30054
all 30055
all 30056
spec 3107 2127 4717
spec 30057 2169 30058
spec 30033 1721 30059
spec 29949 2164 30060
spec 29832 2161 30061
spec 29740 400 30062
spec 29638 309 30063
spec 29534 17 30064
spec 29434 5 30065
mp 7464 30066 4717
mp 29334 30067 4717
mp 29323 30068 4717
mp 29299 30069 4717
mp 29288 30070 4717
mp 4976 30071 4717
subst 29252 309 5 30072 4717
mp 29190 29240 30073
mp 2113 30074 4717
subst 1669 395 1 30075 8372
= 2953 29263
imp 30077 89
all 30078
imp 30079 89
+ 29268 400
= 17 30081
imp 30082 89
all 30083
imp 30084 89
imp 30085 89
imp 30080 30086
imp 30087 89
imp 30088 89
imp 29260 30089
imp 30090 89
imp 30091 89
imp 232 30092
imp 30093 89
imp 30094 89
all 30095
imp 30096 89
imp 30097 89
all 30098
imp 30099 89
= 1746 29392
imp 30101 89
all 30102
imp 30103 89
+ 29397 511
= 17 30105
imp 30106 89
all 30107
imp 30108 89
imp 30109 89
imp 30104 30110
imp 30111 89
imp 30112 89
imp 29388 30113
imp 30114 89
imp 30115 89
imp 232 30116
imp 30117 89
imp 30118 89
all 30119
imp 30120 89
imp 30121 89
all 30122
imp 30123 89
= 3034 2238
imp 30125 89
imp 1561 30126
imp 30127 89
imp 30128 89
all 30129
imp 30130 89
imp 945 30131
imp 30132 89
imp 2608 30133
imp 30134 89
imp 5785 4781
imp 30135 30136
imp 29417 30137
imp 7740 30138
imp 4509 30139
imp 30124 30140
= 5387 29491
imp 30142 89
all 30143
imp 30144 89
+ 29496 1747
= 17 30146
imp 30147 89
all 30148
imp 30149 89
imp 30150 89
imp 30145 30151
imp 30152 89
imp 30153 89
imp 29488 30154
imp 30155 89
imp 30156 89
imp 232 30157
imp 30158 89
imp 30159 89
all 30160
imp 30161 89
imp 30162 89
all 30163
imp 30164 89
= 26842 2060
imp 30166 89
imp 5756 30167
imp 30168 89
imp 30169 89
all 30170
imp 30171 89
imp 5752 30172
imp 30173 89
imp 26840 30174
imp 30175 89
= 2282 29491
imp 30177 89
all 30178
imp 30179 89
+ 29496 309
= 17 30181
imp 30182 89
all 30183
imp 30184 89
imp 30185 89
imp 30180 30186
imp 30187 89
imp 30188 89
imp 29488 30189
imp 30190 89
imp 30191 89
imp 232 30192
imp 30193 89
imp 30194 89
all 30195
imp 30196 89
imp 30197 89
all 30198
imp 30199 89
= 20730 2089
imp 30201 89
imp 20728 30202
imp 30203 89
imp 30204 89
all 30205
imp 30206 89
imp 2593 30207
imp 30208 89
imp 20724 30209
imp 30210 89
imp 2113 14983
imp 30211 30212
imp 30200 30213
imp 9275 30214
imp 30176 30215
imp 30165 30216
all 30217
= 8910 29594
imp 30219 89
all 30220
imp 30221 89
+ 29599 2203
= 17 30223
imp 30224 89
all 30225
imp 30226 89
imp 30227 89
imp 30222 30228
imp 30229 89
imp 30230 89
imp 29591 30231
imp 30232 89
imp 30233 89
imp 232 30234
imp 30235 89
imp 30236 89
all 30237
imp 30238 89
imp 30239 89
all 30240
imp 30241 89
= 27101 2191
imp 30243 89
imp 16719 30244
imp 30245 89
imp 30246 89
all 30247
imp 30248 89
imp 16715 30249
imp 30250 89
imp 27099 30251
imp 30252 89
= 2059 29594
imp 30254 89
all 30255
imp 30256 89
+ 29599 252
= 17 30258
imp 30259 89
all 30260
imp 30261 89
imp 30262 89
imp 30257 30263
imp 30264 89
imp 30265 89
imp 29591 30266
imp 30267 89
imp 30268 89
imp 232 30269
imp 30270 89
imp 30271 89
all 30272
imp 30273 89
imp 30274 89
all 30275
imp 30276 89
imp 2113 24680
imp 5175 30278
imp 30277 30279
imp 8888 30280
imp 30253 30281
imp 30242 30282
all 30283
all 30284
= 6690 29695
imp 30286 89
all 30287
imp 30288 89
+ 29700 1721
= 17 30290
imp 30291 89
all 30292
imp 30293 89
imp 30294 89
imp 30289 30295
imp 30296 89
imp 30297 89
imp 29692 30298
imp 30299 89
imp 30300 89
imp 232 30301
imp 30302 89
imp 30303 89
all 30304
imp 30305 89
imp 30306 89
all 30307
imp 30308 89
= 6642 2051
imp 30310 89
imp 6640 30311
imp 30312 89
imp 30313 89
all 30314
imp 30315 89
imp 6636 30316
imp 30317 89
imp 6632 30318
imp 30319 89
imp 1616 22245
= 2342 511
imp 30322 89
all 30323
imp 30324 89
imp 30325 89
imp 2341 30326
imp 30327 89
imp 1622 30328
imp 30329 89
imp 30321 30330
imp 30331 89
= 2059 29695
imp 30333 89
all 30334
imp 30335 89
+ 29700 252
= 17 30337
imp 30338 89
all 30339
imp 30340 89
imp 30341 89
imp 30336 30342
imp 30343 89
imp 30344 89
imp 29692 30345
imp 30346 89
imp 30347 89
imp 232 30348
imp 30349 89
imp 30350 89
all 30351
imp 30352 89
imp 30353 89
all 30354
imp 30355 89
imp 30356 5252
imp 30332 30357
imp 30320 30358
imp 30309 30359
all 30360
all 30361
all 30362
= 6726 29786
imp 30364 89
all 30365
imp 30366 89
+ 29791 2161
= 17 30368
imp 30369 89
all 30370
imp 30371 89
imp 30372 89
imp 30367 30373
imp 30374 89
imp 30375 89
imp 29783 30376
imp 30377 89
imp 30378 89
imp 232 30379
imp 30380 89
imp 30381 89
all 30382
imp 30383 89
imp 30384 89
all 30385
imp 30386 89
= 6765 5197
imp 30388 89
imp 6763 30389
imp 30390 89
imp 30391 89
all 30392
imp 30393 89
imp 6759 30394
imp 30395 89
imp 6755 30396
imp 30397 89
= 2059 29786
imp 30399 89
all 30400
imp 30401 89
+ 29791 252
= 17 30403
imp 30404 89
all 30405
imp 30406 89
imp 30407 89
imp 30402 30408
imp 30409 89
imp 30410 89
imp 29783 30411
imp 30412 89
imp 30413 89
imp 232 30414
imp 30415 89
imp 30416 89
all 30417
imp 30418 89
imp 30419 89
all 30420
imp 30421 89
imp 9716 3228
imp 30422 30423
imp 3191 30424
imp 30398 30425
imp 30387 30426
all 30427
all 30428
all 30429
all 30430
= 2953 29902
imp 30432 89
all 30433
imp 30434 89
+ 29907 400
= 17 30436
imp 30437 89
all 30438
imp 30439 89
imp 30440 89
imp 30435 30441
imp 30442 89
imp 30443 89
imp 29899 30444
imp 30445 89
imp 30446 89
imp 232 30447
imp 30448 89
imp 30449 89
all 30450
imp 30451 89
imp 30452 89
all 30453
imp 30454 89
= 2059 29902
imp 30456 89
all 30457
imp 30458 89
+ 29907 252
= 17 30460
imp 30461 89
all 30462
imp 30463 89
imp 30464 89
imp 30459 30465
imp 30466 89
imp 30467 89
imp 29899 30468
imp 30469 89
imp 30470 89
imp 232 30471
imp 30472 89
imp 30473 89
all 30474
imp 30475 89
imp 30476 89
all 30477
imp 30478 89
imp 10034 3228
imp 30479 30480
imp 3191 30481
imp 15861 30482
imp 30455 30483
all 30484
all 30485
all 30486
all 30487
all 30488
= 2953 29985
imp 30490 89
all 30491
imp 30492 89
+ 29990 400
= 17 30494
imp 30495 89
all 30496
imp 30497 89
imp 30498 89
imp 30493 30499
imp 30500 89
imp 30501 89
imp 29981 30502
imp 30503 89
imp 30504 89
imp 232 30505
imp 30506 89
imp 30507 89
all 30508
imp 30509 89
imp 30510 89
all 30511
imp 30512 89
= 2059 29985
imp 30514 89
all 30515
imp 30516 89
+ 29990 252
= 17 30518
imp 30519 89
all 30520
imp 30521 89
imp 30522 89
imp 30517 30523
imp 30524 89
imp 30525 89
imp 29981 30526
imp 30527 89
imp 30528 89
imp 232 30529
imp 30530 89
imp 30531 89
all 30532
imp 30533 89
imp 30534 89
all 30535
imp 30536 89
imp 10364 3228
imp 30537 30538
imp 3191 30539
imp 14883 30540
imp 30513 30541
all 30542
all 30543
all 30544
all 30545
all 30546
all 30547
spec 30548 1721 4717
spec 30489 252 30549
spec 30431 127 30550
spec 30363 112 30551
spec 30285 17 30552
spec 30218 5 30553
spec 30141 1 30554
mp 30100 30555 4717
mp 26350 30556 4717
mp 3191 30557 4717
mp 29288 30558 4717
mp 4976 30559 4717
mp 2113 30560 4717
subst 4781 1 395 30076 30561
= 511 127
imp 1616 30563
= 9251 252
imp 30565 89
all 30566
imp 30567 89
imp 30568 89
imp 9250 30569
imp 30570 89
imp 1622 30571
imp 30572 89
imp 30564 30573
imp 30574 89
= 1747 252
imp 1616 30576
= 8915 395
imp 30578 89
all 30579
imp 30580 89
imp 30581 89
imp 8914 30582
imp 30583 89
imp 1622 30584
imp 30585 89
imp 30577 30586
imp 30587 89
imp 10214 8520
imp 30588 30589
all 24933
= 1583 400
imp 30592 89
all 30593
imp 30594 89
imp 30595 89
imp 1201 30596
imp 30597 89
imp 499 30598
imp 30599 89
imp 4024 30600
imp 30601 89
imp 27568 104
imp 30602 30603
all 30604
all 30605
spec 1599 127 4717
spec 30606 216 30607
spec 30591 511 30608
spec 30590 112 30609
imp 1616 8520
= 8915 5
imp 30612 89
all 30613
imp 30614 89
imp 30615 89
imp 8914 30616
imp 30617 89
imp 1622 30618
imp 30619 89
imp 30611 30620
imp 30621 89
= 5717 2089
imp 30623 89
imp 1784 30624
imp 30625 89
imp 30626 89
all 30627
imp 30628 89
imp 1780 30629
imp 30630 89
imp 5716 30631
imp 30632 89
imp 30633 15999
imp 30124 30634
imp 7100 30635
imp 7050 30636
imp 19586 30637
imp 9443 30638
imp 2162 2187
* 2159 2161
+ 30641 1
= 30642 2127
imp 30643 89
imp 7223 30644
imp 30645 89
imp 30646 89
all 30647
imp 30648 89
imp 7219 30649
imp 30650 89
imp 30640 30651
imp 30652 89
= 1721 1
imp 29630 30654
imp 29516 30655
imp 30653 30656
imp 7214 30657
imp 19669 30658
imp 9746 30659
all 30660
imp 2160 505
* 2164 112
+ 30663 1
= 30664 2130
imp 30665 89
imp 2173 30666
imp 30667 89
imp 30668 89
all 30669
imp 30670 89
imp 2168 30671
imp 30672 89
imp 30662 30673
imp 30674 89
imp 29619 29732
imp 30675 30676
imp 2158 30677
imp 19767 30678
imp 10064 30679
all 30680
all 30681
imp 29720 29823
imp 30135 30683
imp 29673 30684
imp 19863 30685
imp 10394 30686
all 30687
all 30688
all 30689
= 23084 5197
imp 30691 89
imp 10745 30692
imp 30693 89
imp 30694 89
all 30695
imp 30696 89
imp 10741 30697
imp 30698 89
imp 23082 30699
imp 30700 89
imp 29811 29939
imp 3045 30702
imp 29775 30703
imp 30701 30704
imp 10735 30705
all 30706
all 30707
all 30708
all 30709
imp 29927 30022
imp 3045 30711
imp 29891 30712
imp 15861 30713
imp 29856 30714
all 30715
all 30716
all 30717
all 30718
all 30719
imp 30010 30045
imp 3045 30721
imp 3033 30722
imp 14883 30723
imp 29973 30724
all 30725
all 30726
all 30727
all 30728
all 30729
all 30730
= 1343 1946
imp 30732 89
imp 1000 30733
imp 30734 89
imp 30735 89
all 30736
imp 30737 89
imp 387 30738
imp 30739 89
imp 394 30740
imp 30741 89
imp 30742 1569
imp 3082 30743
imp 3045 30744
imp 3033 30745
imp 14925 30746
imp 2977 30747
all 30748
all 30749
all 30750
all 30751
all 30752
all 30753
all 30754
spec 3107 2130 4717
spec 30755 2169 30756
spec 30731 1721 30757
spec 30720 2164 30758
spec 30710 2159 30759
spec 30690 2203 30760
spec 30682 1747 30761
spec 30661 252 30762
spec 30639 127 30763
mp 7464 30764 4717
mp 19498 30765 4717
mp 6894 30766 4717
mp 6944 30767 4717
mp 30100 30768 4717
mp 26350 30769 4717
subst 30622 1747 127 30770 4717
mp 30575 30610 30771
mp 3191 30772 4717
subst 8520 112 395 30562 30773
mp 16754 4717 30774
intro 30775
gen 30776
mp 8678 8680 30777
intro 30778
dne 30779
mp 16753 4717 30780
intro 30781
gen 30782
mp 8847 29177 30783
intro 30784
dne 30785
mp 5806 4717 30786
intro 30787
gen 30788
mp 29175 29176 30789
intro 30790
dne 30791
mp 5805 4717 30792
intro 30793
gen 30794
mp 8678 8680 30795
intro 30796
dne 30797
mp 5773 4717 30798
intro 30799
gen 30800
mp 8784 29136 30801
intro 30802
dne 30803
mp 5747 4717 30804
intro 30805
gen 30806
mp 29133 29135 30807
intro 30808
dne 30809
intro 30810
intro 30811
intro 30812
intro 30813
intro 30814
intro 30815
gen 30816
gen 30817
gen 30818
gen 30819
gen 30820
gen 30821
gen 30822
intro 30823
intro 30824
intro 30825
intro 30826
gen 30827
gen 30828
gen 30829
gen 30830
gen 30831
gen 30832
mp 3321 29094 30833
intro 30834
imp 393 505
* 17 112
+ 30837 1
= 30838 511
imp 30839 89
imp 1000 30840
imp 30841 89
imp 30842 89
all 30843
imp 30844 89
imp 387 30845
imp 30846 89
imp 30836 30847
imp 30848 89
imp 505 1442
+ 29058 1
= 30851 1747
imp 30852 89
imp 1360 30853
imp 30854 89
imp 30855 89
all 30856
imp 30857 89
imp 499 30858
imp 30859 89
imp 30850 30860
imp 30861 89
= 2751 1747
imp 30863 89
imp 1360 30864
imp 30865 89
imp 30866 89
all 30867
imp 30868 89
imp 499 30869
imp 30870 89
imp 2880 30871
imp 30872 89
imp 30873 3227
imp 30862 30874
= 147 2203
imp 30876 89
imp 1561 30877
imp 30878 89
imp 30879 89
all 30880
imp 30881 89
imp 945 30882
imp 30883 89
imp 2896 30884
imp 30885 89
imp 8691 104
imp 30886 30887
all 30888
spec 25058 5 25059
spec 30889 17 30890
spec 30875 1 30891
imp 191 1442
+ 452 1
= 30894 1747
imp 30895 89
imp 292 30896
imp 30897 89
imp 30898 89
all 30899
imp 30900 89
imp 308 30901
imp 30902 89
imp 30893 30903
imp 30904 89
* 400 395
s 30906
+ 30907 1
= 30908 3057
imp 30909 89
all 30910
imp 30911 89
+ 3062 30906
= 17 30913
imp 30914 89
all 30915
imp 30916 89
imp 30917 89
imp 30912 30918
imp 30919 89
imp 30920 89
imp 3053 30921
imp 30922 89
imp 30923 89
imp 232 30924
imp 30925 89
imp 30926 89
all 30927
imp 30928 89
imp 30929 89
all 30930
imp 30931 89
+ 2161 1721
= 169 30933
imp 30934 89
all 30935
imp 30936 89
imp 30937 1741
all 30938
all 30939
+ 2203 1747
s 30941
* 30942 5
s 30943
= 2059 30944
imp 30945 89
all 30946
imp 30947 89
* 1 30944
+ 30949 252
= 17 30950
imp 30951 89
all 30952
imp 30953 89
imp 30954 89
imp 30948 30955
imp 30956 89
imp 30957 89
imp 30940 30958
imp 30959 89
imp 30960 89
imp 232 30961
imp 30962 89
imp 30963 89
all 30964
imp 30965 89
imp 30966 89
all 30967
imp 30968 89
= 330 30944
imp 30970 89
all 30971
imp 30972 89
+ 30949 112
= 17 30974
imp 30975 89
all 30976
imp 30977 89
imp 30978 89
imp 30973 30979
imp 30980 89
imp 30981 89
imp 30940 30982
imp 30983 89
imp 30984 89
imp 232 30985
imp 30986 89
imp 30987 89
all 30988
imp 30989 89
imp 30990 89
all 30991
imp 30992 89
imp 30993 1569
imp 30969 30994
+ 2159 2161
= 169 30996
imp 30997 89
all 30998
imp 30999 89
imp 31000 1741
all 31001
all 31002
s 3046
* 31004 5
s 31005
= 563 31006
imp 31007 89
all 31008
imp 31009 89
* 1 31006
+ 31011 127
= 17 31012
imp 31013 89
all 31014
imp 31015 89
imp 31016 89
imp 31010 31017
imp 31018 89
imp 31019 89
imp 31003 31020
imp 31021 89
imp 31022 89
imp 232 31023
imp 31024 89
imp 31025 89
all 31026
imp 31027 89
imp 31028 89
all 31029
imp 31030 89
= 330 31006
imp 31032 89
all 31033
imp 31034 89
+ 31011 112
= 17 31036
imp 31037 89
all 31038
imp 31039 89
imp 31040 89
imp 31035 31041
imp 31042 89
imp 31043 89
imp 31003 31044
imp 31045 89
imp 31046 89
imp 232 31047
imp 31048 89
imp 31049 89
all 31050
imp 31051 89
imp 31052 89
all 31053
imp 31054 89
imp 31055 104
imp 31031 31056
all 31057
+ 309 395
spec 8270 31059 8271
spec 31058 5 31060
spec 30995 2509 31061
mp 3082 31062 4717
s 8593
+ 31064 1
= 31065 30944
imp 31066 89
all 31067
imp 31068 89
+ 30949 8593
= 17 31070
imp 31071 89
all 31072
imp 31073 89
imp 31074 89
imp 31069 31075
imp 31076 89
imp 31077 89
imp 30940 31078
imp 31079 89
imp 31080 89
imp 232 31081
imp 31082 89
imp 31083 89
all 31084
imp 31085 89
imp 31086 89
all 31087
imp 31088 89
imp 19331 31089
+ 2159 395
= 169 31091
imp 31092 89
all 31093
imp 31094 89
imp 31095 1741
all 31096
all 31097
s 6655
+ 31099 1
+ 1721 127
s 31101
* 31102 5
s 31103
= 31100 31104
imp 31105 89
all 31106
imp 31107 89
* 1 31104
+ 31109 6655
= 17 31110
imp 31111 89
all 31112
imp 31113 89
imp 31114 89
imp 31108 31115
imp 31116 89
imp 31117 89
imp 31098 31118
imp 31119 89
imp 31120 89
imp 232 31121
imp 31122 89
imp 31123 89
all 31124
imp 31125 89
imp 31126 89
all 31127
imp 31128 89
imp 2811 31129
all 31130
+ 2164 395
= 169 31132
imp 31133 89
all 31134
imp 31135 89
imp 31136 1741
all 31137
all 31138
+ 2161 127
s 31140
* 31141 5
s 31142
= 2511 31143
imp 31144 89
all 31145
imp 31146 89
* 1 31143
+ 31148 2509
= 17 31149
imp 31150 89
all 31151
imp 31152 89
imp 31153 89
imp 31147 31154
imp 31155 89
imp 31156 89
imp 31139 31157
imp 31158 89
imp 31159 89
imp 232 31160
imp 31161 89
imp 31162 89
all 31163
imp 31164 89
imp 31165 89
all 31166
imp 31167 89
imp 2811 31168
all 31169
all 31170
imp 19391 31171
imp 2505 1741
all 31173
all 31174
imp 31175 2529
imp 31176 89
imp 31177 89
imp 232 31178
imp 31179 89
imp 31180 89
all 31181
imp 31182 89
imp 31183 89
all 31184
imp 31185 89
imp 2811 31186
all 31187
all 31188
imp 2811 31189
all 31190
spec 2546 216 4717
spec 31191 309 31192
spec 31172 252 31193
mp 2977 31194 4717
spec 31131 395 31195
spec 31090 112 31196
mp 3033 31197 4717
mp 30932 31063 31198
subst 1406 5 2509 31199 28429
= 20844 395
imp 31201 89
imp 20728 31202
imp 31203 89
imp 31204 89
all 31205
imp 31206 89
imp 2593 31207
imp 31208 89
imp 1501 31209
imp 31210 89
* 395 127
= 31212 0
imp 31213 191
= 304 1800
imp 31215 89
all 31216
imp 31217 89
= 7 30906
imp 31219 89
all 31220
imp 31221 89
* 1800 5
+ 31223 1
= 31224 1747
imp 31225 89
imp 31222 31226
imp 31227 89
imp 31228 89
all 31229
imp 31230 89
imp 31218 31231
imp 31232 89
imp 31214 31233
imp 31234 89
imp 31211 31235
imp 25368 31236
imp 2593 31237
imp 1780 31238
= 28594 2203
imp 31240 89
imp 5756 31241
imp 31242 89
imp 31243 89
all 31244
imp 31245 89
imp 5752 31246
imp 31247 89
imp 28593 31248
imp 31249 89
= 8712 17
imp 31251 89
imp 2986 31252
imp 31253 89
imp 31254 89
all 31255
imp 31256 89
imp 2982 31257
imp 31258 89
imp 8710 31259
imp 31260 89
= 1800 0
imp 31262 191
= 304 30906
imp 31264 89
all 31265
imp 31266 89
* 511 309
= 7 31268
imp 31269 89
all 31270
imp 31271 89
* 30906 5
+ 31273 1
= 31274 2203
imp 31275 89
imp 31272 31276
imp 31277 89
imp 31278 89
all 31279
imp 31280 89
imp 31267 31281
imp 31282 89
imp 31263 31283
imp 31284 89
imp 31261 31285
imp 31250 31286
imp 2982 31287
imp 5752 31288
all 31289
= 4008 0
imp 31291 191
= 304 8593
imp 31293 89
all 31294
imp 31295 89
= 7 6669
imp 31297 89
all 31298
imp 31299 89
* 8593 5
+ 31301 1
= 31302 1721
imp 31303 89
imp 31300 31304
imp 31305 89
imp 31306 89
all 31307
imp 31308 89
imp 31296 31309
imp 31310 89
imp 31292 31311
imp 31312 89
imp 2918 31313
imp 26867 31314
imp 499 31315
imp 16715 31316
all 31317
all 31318
= 147 2161
imp 31320 89
imp 1561 31321
imp 31322 89
imp 31323 89
all 31324
imp 31325 89
imp 945 31326
imp 31327 89
imp 2896 31328
imp 31329 89
= 2931 2161
imp 31331 89
imp 2929 31332
imp 31333 89
imp 31334 89
all 31335
imp 31336 89
imp 2924 31337
imp 31338 89
imp 2920 31339
imp 31340 89
imp 2918 31341
imp 31330 31342
imp 499 31343
imp 945 31344
all 31345
all 31346
all 31347
spec 2950 400 4717
spec 31348 252 31349
spec 31319 112 31350
spec 31290 127 31351
spec 31239 17 31352
spec 25397 252 25402
mp 2977 31354 4717
mp 2982 31353 31355
imp 19331 308
spec 25399 395 25401
spec 31357 112 31358
mp 3033 31359 4717
mp 945 31356 31360
mp 2999 31361 4717
mp 3045 31362 4717
subst 30905 2509 5 31200 31363
mp 30849 30892 31364
mp 3093 31365 4717
intro 31366
intro 31367
intro 31368
intro 31369
intro 31370
intro 31371
gen 31372
gen 31373
gen 31374
gen 31375
gen 31376
gen 31377
gen 31378
gen 31379
gen 31380
mp 3108 30835 31381
intro 31382
mp 2904 4717 4717
intro 31384
intro 31385
mp 2906 4717 31386
intro 31387
dne 31388
mp 945 31389 4717
= 1552 0
imp 31391 393
= 304 2925
imp 31393 89
all 31394
imp 31395 89
= 7 2987
imp 31397 89
all 31398
imp 31399 89
* 2925 17
+ 31401 1
= 31402 395
imp 31403 89
imp 31400 31404
imp 31405 89
imp 31406 89
all 31407
imp 31408 89
imp 31396 31409
imp 31410 89
imp 31392 31411
imp 31412 89
= 147 112
imp 31414 89
imp 1561 31415
imp 31416 89
imp 31417 89
all 31418
imp 31419 89
imp 945 31420
imp 31421 89
imp 2896 31422
mp 31421 4717 4717
intro 31424
intro 31425
mp 31423 4717 31426
intro 31427
dne 31428
mp 945 31429 4717
= 2925 0
imp 31431 505
= 304 2987
imp 31433 89
all 31434
imp 31435 89
= 7 1785
imp 31437 89
all 31438
imp 31439 89
* 2987 112
+ 31441 1
= 31442 309
imp 31443 89
imp 31440 31444
imp 31445 89
imp 31446 89
all 31447
imp 31448 89
imp 31436 31449
imp 31450 89
imp 31432 31451
imp 31452 89
+ 8711 17
s 31454
+ 31455 1
= 31456 2987
imp 31457 89
all 31458
imp 31459 89
* 252 1
+ 31461 5
+ 31401 31462
= 31463 395
imp 31464 89
imp 31460 31465
imp 31466 89
= 2987 0
imp 31468 1442
= 304 1785
imp 31470 89
all 31471
imp 31472 89
= 7 26841
imp 31474 89
all 31475
imp 31476 89
* 1785 127
+ 31478 1
= 31479 400
imp 31480 89
imp 31477 31481
imp 31482 89
imp 31483 89
all 31484
imp 31485 89
imp 31473 31486
imp 31487 89
imp 31469 31488
imp 31489 89
imp 31446 31490
* 1785 5
+ 31492 1
= 31493 400
imp 31494 89
imp 31477 31495
imp 31496 89
= 1785 0
imp 31498 393
= 304 26841
imp 31500 89
all 31501
imp 31502 89
= 7 27100
imp 31504 89
all 31505
imp 31506 89
* 26841 17
+ 31508 1
= 31509 511
imp 31510 89
imp 31507 31511
imp 31512 89
imp 31513 89
all 31514
imp 31515 89
imp 31503 31516
imp 31517 89
imp 31499 31518
imp 31519 89
imp 31497 31520
all 31521
imp 3086 27590
all 31523
all 31524
spec 1376 395 4717
spec 31525 2925 31526
spec 31522 17 31527
spec 31491 31462 31528
* 395 6
+ 31530 1
= 31531 2987
imp 31532 89
all 31533
imp 31534 89
= 31456 31530
imp 31536 89
all 31537
imp 31538 89
+ 4051 112
s 31540
+ 31541 1
* 309 168
= 31542 31543
imp 31544 89
all 31545
imp 31546 89
+ 31543 1
= 31548 5
imp 31549 89
all 31550
imp 31551 89
= 31542 5
imp 31553 89
all 31554
imp 31555 89
imp 31552 31556
imp 31547 31557
+ 4048 127
s 31559
+ 31560 1
= 31561 17
imp 31562 89
all 31563
imp 31564 89
= 31561 5
imp 31566 89
all 31567
imp 31568 89
imp 108 31569
imp 31565 31570
all 31571
* 252 193
s 31462
spec 125 31574 4717
spec 31572 31573 31575
spec 31558 2925 31576
+ 8711 168
+ 31578 1
= 31579 31530
imp 31580 89
all 31581
imp 31582 89
= 31456 31578
imp 31584 89
all 31585
imp 31586 89
+ 4051 329
= 31542 31588
imp 31589 89
all 31590
imp 31591 89
+ 31588 1
= 31593 5
imp 31594 89
all 31595
imp 31596 89
imp 31597 31556
imp 31592 31598
+ 31461 6
spec 31572 31600 31575
spec 31599 31573 31601
= 31574 31600
= 31455 1
imp 31604 31556
spec 110 31574 4717
spec 31605 31600 31606
* 1 252
+ 31608 5
+ 51 31609
= 1 31578
= 31578 1
+ 31608 26910
+ 691 304
+ 691 1
+ 51 31615
= 31614 31616
* 17 309
+ 31618 8
+ 31618 1
+ 5 31620
= 31619 31621
all 31622
spec 34 31608 4717
spec 31623 51 31624
spec 31617 5 31625
+ 31608 6
+ 691 168
= 31628 31615
= 168 1
= 25 42
spec 15 5 4717
spec 31631 51 31632
+ 17 51
= 1 31634
= 31634 1
+ 5 0
s 31637
+ 17 0
s 31639
= 31640 193
add0 5
law 31642
refl 31638
law 31644
subst 31641 31637 5 31643 31645
addS 5 0
law 31647
subst 31636 31638 6 31646 31648
refl 27283
law 31650
subst 31635 27283 6 31649 31651
subst 31630 27283 26910 31633 31652
refl 31627
law 31654
subst 31629 6 26910 31653 31655
+ 1 168
= 31578 31657
* 395 1
* 1 395
= 31659 31660
spec 66 252 4717
spec 31661 1 31662
refl 31600
law 31664
subst 31658 31461 31608 31663 31665
subst 31612 31627 31613 31656 31666
subst 31612 31613 31610 31626 31667
subst 31611 31600 31610 31668 31665
+ 31609 51
+ 691 17
+ 31671 51
= 31672 1
+ 31608 27283
+ 691 31634
= 31675 31615
refl 31674
law 31677
subst 31676 27283 26910 31633 31678
+ 31671 1
+ 691 25
= 31680 31681
+ 31618 5
+ 31683 1
= 31684 31619
all 31685
spec 23 31608 4717
spec 31686 5 31687
spec 31682 51 31688
subst 31673 31674 31613 31679 31689
subst 31673 31613 31610 31626 31690
s 31609
= 1 31672
+ 31609 0
s 31694
+ 31671 0
s 31696
= 31697 193
add0 31609
law 31699
refl 31695
law 31701
subst 31698 31694 31609 31700 31702
addS 31609 0
law 31704
subst 31673 31695 31692 31703 31705
refl 31670
law 31707
subst 31693 31670 31692 31706 31708
= 31455 193
= 31454 42
refl 31462
law 31712
subst 31711 31461 31608 31663 31713
refl 31574
law 31715
subst 31710 31462 31609 31714 31716
subst 31604 31692 31670 31709 31717
subst 31604 31670 31610 31691 31718
subst 31604 31610 31600 31669 31719
mp 31603 31607 31720
mp 31587 31602 31721
+ 8711 395
+ 31723 1
= 31724 31530
imp 31725 89
all 31726
imp 31727 89
= 31579 31723
imp 31729 89
all 31730
imp 31731 89
+ 4051 309
= 31593 31733
imp 31734 89
all 31735
imp 31736 89
+ 31733 1
= 31738 5
imp 31739 89
all 31740
imp 31741 89
imp 31742 31597
imp 31737 31743
+ 4048 420
+ 31745 1
= 31746 17
imp 31747 89
all 31748
imp 31749 89
= 31746 5
imp 31751 89
all 31752
imp 31753 89
imp 108 31754
imp 31750 31755
all 31756
+ 31461 252
spec 125 31600 4717
spec 31757 31758 31759
spec 31744 31573 31760
= 8712 8711
imp 31762 89
all 31763
imp 31764 89
= 24980 4051
imp 31766 89
all 31767
imp 31768 89
+ 4051 5
= 31593 31770
imp 31771 89
all 31772
imp 31773 89
imp 3839 31774
imp 31769 31775
= 24992 4048
imp 31777 89
all 31778
imp 31779 89
+ 4048 17
+ 31781 1
+ 4048 5
= 31782 31783
imp 31784 89
all 31785
imp 31786 89
imp 108 31787
imp 31780 31788
all 31789
+ 8569 1
= 31791 112
imp 31792 89
all 31793
imp 31794 89
+ 8569 17
+ 31796 1
= 31797 135
imp 31798 89
all 31799
imp 31800 89
imp 108 31801
imp 31795 31802
all 31803
all 31804
spec 144 31461 4717
spec 31805 31461 31806
spec 31790 6 31807
spec 31776 252 31808
spec 92 31461 4717
mp 31765 31809 31810
mp 399 31811 4717
mp 31732 31761 31812
= 31758 31573
= 31723 1
imp 31815 31742
spec 110 31758 4717
spec 31816 31573 31817
+ 31608 252
= 1 31530
= 31530 1
* 252 304
* 395 26910
= 31823 1
+ 252 31608
+ 1 395
= 1430 31826
spec 15 252 4717
spec 31827 31608 31828
* 252 51
+ 31830 31461
* 395 51
+ 31832 8711
= 31833 1
+ 252 31461
+ 395 8711
= 31836 1430
refl 31835
law 31838
subst 31837 31461 31608 31663 31839
+ 1 8711
= 31833 31841
spec 53 252 4717
refl 31831
law 31844
subst 31842 31830 252 31843 31845
subst 31834 31835 31825 31840 31846
* 395 304
+ 31832 31659
= 31848 31849
* 309 8
* 309 1
+ 1657 31852
= 31851 31853
all 31854
spec 74 252 4717
spec 31855 51 31856
spec 31850 1 31857
subst 31824 31831 31825 31847 31858
subst 31824 31825 31819 31829 31859
= 31530 31659
= 6 1
= 1 27283
= 27283 1
s 26701
= 31638 193
add0 1
law 31867
refl 31865
law 31869
subst 31866 26701 1 31868 31870
addS 1 0
law 31872
subst 31864 31865 193 31871 31873
refl 27281
law 31875
subst 31863 27281 193 31874 31876
subst 31862 27281 304 27287 31877
refl 31573
law 31879
subst 31861 193 304 31878 31880
subst 31821 31822 31819 31860 31881
subst 31820 31573 31819 31882 31880
= 31723 31826
refl 31758
law 31885
subst 31884 31461 31608 31663 31886
subst 31815 31819 31573 31883 31887
mp 31814 31818 31888
mp 31728 31813 31889
mp 31583 31722 31890
mp 31539 31577 31891
= 1430 395
imp 31893 89
all 31894
imp 31895 89
= 31548 1657
imp 31897 89
all 31898
imp 31899 89
imp 186 31900
imp 25446 31901
= 28594 5757
imp 31903 89
all 31904
imp 31905 89
imp 108 31906
imp 25450 31907
all 31908
= 22020 112
imp 31910 89
all 31911
imp 31912 89
= 25018 148
imp 31914 89
all 31915
imp 31916 89
imp 108 31917
imp 31913 31918
all 31919
all 31920
spec 157 252 4717
spec 31921 252 31922
spec 31909 193 31923
spec 31902 127 31924
spec 92 252 4717
mp 31896 31925 31926
mp 1561 31927 4717
mp 31535 31892 31928
mp 31460 4717 31929
+ 31441 31454
= 31931 1
* 252 147
+ 31933 5
+ 2509 5
* 395 31935
+ 31936 17
= 31937 1
+ 31659 17
= 31937 31939
refl 31934
law 31941
subst 31940 147 112 4717 31942
subst 31938 31935 395 4717 31943
* 127 252
* 17 31945
+ 5 31946
+ 31608 31947
= 1 31937
+ 31608 31946
+ 31950 5
* 252 395
* 112 31952
+ 691 31953
+ 31954 17
= 31955 1
+ 31946 5
+ 31608 31957
+ 31953 17
+ 691 31959
= 31960 31615
+ 31953 1
+ 1 31953
= 31962 31963
spec 15 31946 4717
spec 31964 5 31965
refl 31958
law 31967
subst 31961 31957 31947 31966 31968
+ 31954 1
+ 691 31962
= 31970 31971
spec 31686 31946 31687
spec 31972 5 31973
subst 31956 31958 31948 31969 31974
= 31937 42
= 31936 1
* 17 127
+ 1 31978
* 252 31979
+ 5 1219
* 395 31981
= 31982 1
* 252 31978
+ 31461 31984
* 395 1219
+ 8711 31986
= 31987 1
+ 31608 31984
+ 691 31986
= 31990 31615
= 31986 1
* 17 2925
* 112 2987
= 31994 882
spec 31661 127 31662
refl 31993
law 31997
subst 31995 2925 31945 31996 31998
* 17 252
* 32000 127
* 112 395
* 32002 1
* 112 31659
= 32003 32004
* 1562 1
* 127 59
= 32006 32007
all 32008
spec 86 17 4717
spec 32009 252 32010
spec 32005 127 32011
* 20729 127
* 25439 252
= 32014 31608
spec 31661 17 31662
refl 32013
law 32017
subst 32015 20729 32000 32016 32018
= 1 32014
* 25439 1
* 395 882
= 32021 32022
* 1657 1
* 309 59
= 32024 32025
all 32026
spec 86 252 4717
spec 32027 17 32028
spec 32023 127 32029
subst 32020 32013 31984 32030 32018
subst 31992 32013 32001 32019 32031
subst 31992 32001 31993 32012 32032
subst 31992 31993 31946 31999 32033
refl 31989
law 32035
subst 31991 31984 31946 32034 32036
+ 1 31986
= 31987 32038
refl 31985
law 32040
subst 32039 31461 31608 31663 32041
subst 31988 31989 31950 32037 32042
* 395 8
+ 8711 31659
= 32044 32045
spec 31855 1 31856
spec 32046 31978 32047
subst 31983 31985 31950 32043 32048
= 31936 31659
= 31935 1
+ 31978 1
+ 1219 1
+ 1 1219
= 32053 32054
spec 15 31978 4717
spec 32055 1 32056
= 31935 13
= 31461 31608
spec 66 127 4717
spec 32059 17 32060
refl 147
law 32062
subst 32058 146 31978 32061 32063
subst 32051 32052 31979 32057 32064
refl 31933
law 32066
subst 32050 147 31979 32065 32067
subst 31977 31980 31950 32049 32068
subst 31976 31933 31950 32069 31942
subst 31938 31951 31948 31975 32070
subst 31949 31934 31948 32071 31942
+ 31946 31609
+ 31953 31671
= 32074 1
+ 31953 31615
= 32076 31971
* 395 309
* 127 32078
+ 32079 8
+ 32079 1
+ 5 32081
= 32080 32082
all 32083
spec 34 31946 4717
spec 32084 31608 32085
spec 32077 5 32086
subst 32075 31958 31948 31969 32087
+ 31946 31462
+ 31953 31454
= 32090 31962
refl 32089
law 32092
subst 32091 31462 31609 31714 32093
+ 1 31454
= 31931 32095
= 31441 1
* 31945 17
* 31952 112
= 32099 1
* 127 32000
* 252 32002
= 32102 1
* 31978 252
* 1219 1
* 112 31461
= 32105 32106
spec 32009 127 32010
spec 32107 252 32108
* 146 252
* 2509 395
= 32111 31660
refl 32110
law 32113
subst 32112 146 31978 32061 32114
= 1 32111
* 2509 1
* 252 882
= 32117 32118
* 8711 1
* 395 59
= 32120 32121
all 32122
spec 86 127 4717
spec 32123 17 32124
spec 32119 252 32125
subst 32116 32110 32101 32126 32114
subst 32103 32110 32104 32115 32127
subst 32103 32104 31946 32109 32128
* 127 20729
* 252 25439
= 32131 31461
refl 32130
law 32133
subst 32132 20729 32000 32016 32134
* 31952 1
* 252 31659
= 32136 32137
spec 32123 252 32124
spec 32138 17 32139
subst 32100 32130 32101 32135 32140
subst 32100 32101 31946 32129 32141
= 31441 798
refl 31401
law 32144
subst 32143 2925 31945 31996 32145
subst 32097 32098 31946 32142 32146
refl 31463
law 32148
subst 32096 31401 31946 32147 32149
subst 31932 32089 32073 32094 32150
subst 31932 32073 31948 32088 32151
subst 31932 31948 31934 32072 32152
subst 31932 31934 395 31944 32153
mp 31464 31930 32154
intro 32155
mp 31467 31529 32156
intro 32157
mp 31414 4717 4717
intro 32159
intro 32160
mp 31416 4717 32161
intro 32162
dne 32163
mp 31414 32158 32164
intro 32165
mp 1561 4717 4717
intro 32167
intro 32168
mp 31416 4717 32169
intro 32170
dne 32171
mp 1561 32166 32172
intro 32173
mp 31417 32174 4717
mp 31453 4717 32175
intro 32176
gen 32177
mp 31419 31430 32178
intro 32179
dne 32180
intro 32181
mp 2897 4717 4717
intro 32183
intro 32184
mp 2899 4717 32185
intro 32186
dne 32187
mp 2897 32182 32188
intro 32189
mp 2899 4717 32169
intro 32191
dne 32192
mp 1561 32190 32193
intro 32194
mp 2900 32195 4717
mp 31413 4717 32196
intro 32197
gen 32198
mp 2902 31390 32199
intro 32200
dne 32201
intro 32202
intro 32203
intro 32204
intro 32205
gen 32206
gen 32207
gen 32208
gen 32209
gen 32210
mp 2951 31383 32211
intro 32212
mp 1369 4717 4717
intro 32214
intro 32215
mp 1371 4717 32216
intro 32217
dne 32218
mp 499 32219 8433
mp 945 31389 8487
imp 27491 187
+ 1552 5
= 32223 252
imp 32224 89
imp 1069 32225
imp 32226 89
= 330 395
imp 32228 89
all 32229
imp 32230 89
+ 2925 17
= 32232 395
imp 32233 89
imp 32231 32234
imp 32235 89
+ 2509 1
= 32237 395
imp 32238 89
imp 20728 32239
imp 32240 89
imp 27511 1570
imp 32242 89
imp 32241 32243
imp 32236 32244
= 563 309
imp 32246 89
all 32247
imp 32248 89
+ 2987 112
= 32250 309
imp 32251 89
imp 32249 32252
imp 32253 89
= 8712 309
imp 32255 89
imp 2986 32256
imp 32257 89
= 252 5
imp 3227 89
imp 32259 32260
imp 32261 89
imp 32258 32262
imp 32254 32263
all 32264
= 330 400
imp 32266 89
all 32267
imp 32268 89
+ 1785 17
= 32270 400
imp 32271 89
imp 32269 32272
imp 32273 89
= 5717 400
imp 32275 89
imp 1784 32276
imp 32277 89
imp 29178 1570
imp 32279 89
imp 32278 32280
imp 32274 32281
all 32282
all 32283
= 330 511
imp 32285 89
all 32286
imp 32287 89
= 31781 511
imp 32289 89
imp 32288 32290
imp 32291 89
= 5758 511
imp 32293 89
imp 5756 32294
imp 32295 89
imp 32296 1572
imp 32292 32297
all 32298
all 32299
all 32300
= 1553 1747
imp 32302 89
imp 1551 32303
imp 32304 89
= 1563 1747
imp 32306 89
imp 1561 32307
imp 32308 89
imp 32309 1572
imp 32305 32310
all 32311
all 32312
all 32313
all 32314
spec 1579 252 4717
spec 32315 127 32316
spec 32301 112 32317
spec 32284 5 32318
spec 32265 17 32319
spec 32245 1 32320
mp 32227 32321 4717
mp 2900 32322 4717
mp 27491 4717 4717
intro 32324
intro 32325
mp 32222 32323 32326
intro 32327
dne 32328
intro 32329
mp 2897 32330 32188
intro 32331
mp 1561 32332 32193
intro 32333
mp 2900 32334 4717
mp 27491 4717 32335
intro 32336
gen 32337
mp 2902 32221 32338
intro 32339
dne 32340
intro 32341
mp 1362 4717 4717
intro 32343
intro 32344
mp 1364 4717 32345
intro 32346
dne 32347
mp 1362 32342 32348
intro 32349
mp 1360 4717 4717
intro 32351
intro 32352
mp 1364 4717 32353
intro 32354
dne 32355
mp 1360 32350 32356
intro 32357
mp 1365 32358 4717
mp 37 4717 32359
intro 32360
gen 32361
mp 1367 32220 32362
intro 32363
dne 32364
mp 104 4717 32365
intro 32366
mp 2880 4717 4717
intro 32368
intro 32369
mp 2888 4717 32370
intro 32371
dne 32372
mp 505 32373 4717
subst 2101 1 0 32374 8369
mp 506 4717 4717
intro 32376
intro 32377
mp 1371 4717 32378
intro 32379
dne 32380
mp 505 32381 4717
subst 1569 0 1 32375 32382
mp 104 4717 32383
intro 32384
mp 1518 32367 32385
intro 32386
dne 32387
intro 32388
intro 32389
gen 32390
gen 32391
gen 32392
gen 32393
mp 2895 32213 32394
intro 32395
spec 2447 1 4717
imp 451 1569
imp 121 32398
spec 214 5 4717
spec 32399 51 32400
imp 303 89
imp 1253 89
imp 32403 1296
spec 490 51 4717
spec 32404 5 32405
= 2059 252
imp 32407 89
all 32408
imp 32409 89
spec 181 127 4717
+ 26578 1
= 32412 252
imp 32413 89
all 32414
imp 32415 89
= 2059 26578
imp 32417 89
all 32418
imp 32419 89
= 2301 25279
imp 32421 89
all 32422
imp 32423 89
+ 25279 1
= 32425 5
imp 32426 89
all 32427
imp 32428 89
imp 32429 20798
imp 32424 32430
= 2282 17
imp 32432 89
all 32433
imp 32434 89
imp 108 25454
imp 32435 32436
all 32437
* 17 216
spec 125 420 4717
spec 32438 32439 32440
spec 32431 127 32441
= 26954 1
+ 17 17
= 1 26578
= 26578 1
* 17 26887
* 112 26887
= 32448 1
* 17 51
+ 32450 32450
* 112 51
+ 32452 32452
= 32453 1
+ 17 32450
+ 112 32452
= 32456 113
spec 53 17 4717
refl 32455
law 32459
subst 32457 32450 17 32458 32460
+ 1 32452
= 32453 32462
refl 32451
law 32464
subst 32463 32450 17 32458 32465
subst 32454 32455 32444 32461 32466
* 112 304
+ 32452 882
= 32468 32469
* 127 8
* 127 1
+ 1562 32472
= 32471 32473
all 32474
spec 74 17 4717
spec 32475 51 32476
spec 32470 51 32477
subst 32449 32451 32444 32467 32478
= 26578 882
refl 32439
law 32481
subst 32480 216 26887 26936 32482
subst 32446 32447 32444 32479 32483
subst 32445 32439 32444 32484 32482
* 26887 112
= 32486 1
+ 24030 24030
= 32488 1
+ 112 24030
= 32490 113
spec 56 17 4717
refl 26895
law 32493
subst 32491 1874 17 32492 32494
+ 1 24030
= 32488 32496
refl 26892
law 32498
subst 32497 1874 17 32492 32499
subst 32489 26895 32444 32495 32500
spec 26909 17 26916
subst 32487 26892 32444 32501 32502
= 26954 798
refl 25616
law 32505
subst 32504 216 26887 26936 32506
subst 32443 26889 32444 32503 32507
subst 32443 32444 32439 32485 32508
= 1 26954
subst 32510 25616 32444 32508 32506
subst 32446 32444 25616 32511 32484
= 169 2952
imp 32513 89
all 32514
imp 32515 89
imp 32516 1741
all 32517
all 32518
s 25250
+ 32520 1
s 748
* 32522 5
s 32523
= 32521 32524
imp 32525 89
all 32526
imp 32527 89
* 1 32524
+ 32529 25250
= 17 32530
imp 32531 89
all 32532
imp 32533 89
imp 32534 89
imp 32528 32535
imp 32536 89
imp 32537 89
imp 32519 32538
imp 32539 89
imp 32540 89
imp 232 32541
imp 32542 89
imp 32543 89
all 32544
imp 32545 89
imp 32546 89
all 32547
imp 32548 89
= 563 420
imp 32550 89
all 32551
imp 32552 89
imp 2792 1463
= 330 20694
imp 32555 89
all 32556
imp 32557 89
+ 20699 112
= 17 32559
imp 32560 89
all 32561
imp 32562 89
imp 32563 89
imp 32558 32564
imp 32565 89
imp 32566 89
imp 20692 32567
imp 32568 89
imp 32569 89
imp 232 32570
imp 32571 89
imp 32572 89
all 32573
imp 32574 89
imp 32575 89
all 32576
imp 32577 89
imp 32578 28963
imp 32579 89
imp 32580 89
all 32581
imp 32582 89
imp 2982 32583
imp 2797 32584
imp 32585 89
imp 2978 32586
imp 32587 89
imp 32588 89
imp 32554 32589
imp 32590 89
= 2059 531
imp 32592 89
all 32593
imp 32594 89
= 169 1745
imp 32596 89
all 32597
imp 32598 89
imp 32599 1741
all 32600
all 32601
s 2281
* 32603 5
s 32604
= 330 32605
imp 32606 89
all 32607
imp 32608 89
* 1 32605
+ 32610 112
= 17 32611
imp 32612 89
all 32613
imp 32614 89
imp 32615 89
imp 32609 32616
imp 32617 89
imp 32618 89
imp 32602 32619
imp 32620 89
imp 32621 89
imp 232 32622
imp 32623 89
imp 32624 89
all 32625
imp 32626 89
imp 32627 89
all 32628
imp 32629 89
imp 32630 20798
imp 32595 32631
imp 32591 32632
imp 2797 32633
imp 2792 1441
= 330 3008
imp 32636 89
all 32637
imp 32638 89
+ 3013 112
= 17 32640
imp 32641 89
all 32642
imp 32643 89
imp 32644 89
imp 32639 32645
imp 32646 89
imp 32647 89
imp 3006 32648
imp 32649 89
imp 32650 89
imp 232 32651
imp 32652 89
imp 32653 89
all 32654
imp 32655 89
imp 32656 89
all 32657
imp 32658 89
= 2953 1726
imp 32660 89
all 32661
imp 32662 89
imp 32663 89
imp 24791 32664
imp 32665 89
imp 32666 89
imp 32659 32667
imp 32668 89
imp 32669 89
all 32670
imp 32671 89
imp 1780 32672
imp 2797 32673
imp 32674 89
imp 1776 32675
imp 32676 89
imp 32677 89
imp 32635 32678
imp 32679 89
imp 2811 25454
imp 27630 32681
imp 32680 32682
imp 2797 32683
all 32684
= 8 511
imp 32686 89
all 32687
imp 32688 89
= 1746 1726
imp 32690 89
all 32691
imp 32692 89
imp 32693 89
imp 32689 32694
imp 32695 89
imp 32696 89
imp 15763 32697
imp 32698 89
imp 32699 89
all 32700
imp 32701 89
imp 5752 32702
imp 2797 32703
imp 32704 89
imp 21973 32705
imp 32706 89
imp 32707 89
imp 15751 32708
imp 32709 89
= 2953 5
imp 32711 89
all 32712
imp 32713 89
imp 2811 32714
imp 2680 32715
imp 32710 32716
imp 2797 32717
all 32718
all 32719
spec 15826 127 15827
spec 32720 112 32721
spec 32685 329 32722
spec 32634 32439 32723
mp 2797 32724 15832
mp 28955 32725 4717
spec 92 329 4717
mp 32553 32726 32727
= 26580 32605
imp 32729 89
all 32730
imp 32731 89
+ 32610 26578
= 17 32733
imp 32734 89
all 32735
imp 32736 89
imp 32737 89
imp 32732 32738
imp 32739 89
imp 32740 89
imp 32602 32741
imp 32742 89
imp 32743 89
imp 232 32744
imp 32745 89
imp 32746 89
all 32747
imp 32748 89
imp 32749 89
all 32750
imp 32751 89
imp 20794 32752
spec 26634 112 26635
spec 32753 17 32754
mp 2859 32755 4717
mp 32549 32728 32756
subst 20798 32439 25616 32512 32757
subst 20798 25616 32439 32509 32758
mp 32420 32442 32759
imp 303 32416
imp 32416 303
imp 32762 89
imp 32761 32763
all 20831
imp 32765 89
imp 451 32766
imp 32766 451
imp 32768 89
imp 32767 32769
imp 32770 89
imp 3496 32771
imp 945 32772
all 20846
imp 32774 89
imp 204 32775
imp 32775 204
imp 32777 89
imp 32776 32778
imp 32779 89
imp 20741 32780
imp 2593 32781
all 32782
all 20860
imp 32784 89
imp 204 32785
imp 32785 204
imp 32787 89
imp 32786 32788
imp 32789 89
imp 3299 32790
imp 499 32791
all 32792
all 32793
spec 2765 127 4717
spec 32794 17 32795
spec 32783 5 32796
spec 32773 216 32797
imp 20794 308
spec 25399 112 25401
spec 32799 17 32800
mp 2859 32801 4717
mp 499 32798 32802
mp 2870 32803 4717
mp 32761 4717 4717
intro 32805
intro 32806
mp 32764 32804 32807
intro 32808
dne 32809
mp 303 32810 4717
mp 32416 32760 32811
mp 32410 32411 32812
intro 32813
mp 32402 32406 32814
mp 296 32401 32815
+ 32452 1
= 32817 252
imp 32818 89
all 32819
imp 32820 89
imp 387 32821
imp 32821 387
imp 32823 89
imp 32822 32824
spec 32773 51 32797
mp 499 32826 32802
mp 2870 32827 4717
mp 32823 4717 4717
intro 32829
intro 32830
mp 32825 32828 32831
intro 32832
dne 32833
= 113 252
imp 32835 89
all 32836
imp 32837 89
= 32817 112
imp 32839 89
all 32840
imp 32841 89
* 127 51
+ 32843 1
= 32844 127
imp 32845 89
all 32846
imp 32847 89
= 32844 5
imp 32849 89
all 32850
imp 32851 89
imp 1117 32852
imp 32848 32853
+ 31830 1
= 32855 17
imp 32856 89
all 32857
imp 32858 89
= 32855 5
imp 32860 89
all 32861
imp 32862 89
imp 108 32863
imp 32859 32864
all 32865
spec 125 32450 4717
spec 32866 17 32867
spec 32854 127 32868
= 32450 17
= 32452 1
imp 32871 32852
spec 110 32450 4717
spec 32872 17 32873
mp 32870 32874 32458
mp 32842 32869 32875
= 1435 252
imp 32877 89
all 32878
imp 32879 89
= 128 395
imp 32881 89
all 32882
imp 32883 89
imp 5424 1117
imp 32884 32885
= 1435 17
imp 32887 89
all 32888
imp 32889 89
imp 108 5384
imp 32890 32891
all 32892
spec 125 17 4717
spec 32893 127 32894
spec 32886 127 32895
imp 20794 24599
imp 32880 32897
imp 32591 32898
imp 2982 32899
= 25 395
imp 32901 89
all 32902
imp 32903 89
imp 2811 24679
imp 32904 32905
imp 32680 32906
imp 1780 32907
all 32908
imp 2811 24791
imp 956 32910
imp 32710 32911
imp 5752 32912
all 32913
all 32914
imp 2811 562
imp 956 32916
imp 15819 32917
imp 945 32918
all 32919
all 32920
all 32921
spec 2787 216 4717
spec 32922 127 32923
spec 32915 112 32924
spec 32909 112 32925
spec 32900 17 32926
mp 2593 32927 24617
mp 28955 32928 4717
mp 27735 32929 27768
mp 2859 32930 4717
mp 32838 32896 32931
= 127 127
imp 14983 5424
spec 110 127 4717
spec 32934 127 32935
mp 32933 32936 24631
mp 32880 32932 32937
mp 32838 32876 32938
mp 32821 32834 32939
mp 387 32816 32940
subst 5312 5 51 32941 4717
mp 2446 32397 32942
intro 32943
intro 32944
intro 32945
gen 32946
gen 32947
gen 32948
intro 32949
intro 32950
gen 32951
gen 32952
mp 2879 32396 32953
intro 32954
imp 1439 89
= 217 395
imp 32957 89
all 32958
imp 32959 89
imp 1434 1442
* 5 2203
s 32962
+ 32963 1
= 32964 258
imp 32965 89
all 32966
imp 32967 89
+ 263 32962
= 127 32969
imp 32970 89
all 32971
imp 32972 89
imp 32973 89
imp 32968 32974
imp 32975 89
imp 251 32976
imp 3455 32977
all 32978
all 32979
imp 32980 20783
imp 32981 89
imp 32982 89
imp 232 32983
imp 32984 89
imp 32985 89
all 32986
imp 32987 89
imp 32988 89
all 32989
imp 32990 89
= 2301 310
imp 32992 89
all 32993
imp 32994 89
imp 32995 89
imp 24599 32996
imp 32997 89
imp 32998 89
imp 32991 32999
imp 33000 89
imp 33001 89
all 33002
imp 33003 89
imp 2593 33004
imp 32960 33005
imp 33006 89
imp 28580 33007
imp 33008 89
imp 33009 89
imp 32961 33010
imp 33011 89
= 113 127
imp 33013 89
all 33014
imp 33015 89
imp 510 2624
all 33017
all 33018
imp 33019 547
imp 33020 89
imp 33021 89
imp 232 33022
imp 33023 89
imp 33024 89
all 33025
imp 33026 89
imp 33027 89
all 33028
imp 33029 89
imp 33030 2655
imp 33016 33031
imp 33012 33032
imp 2593 33033
imp 32960 33034
= 217 309
imp 33036 89
all 33037
imp 33038 89
imp 1429 1463
* 5 1721
s 33041
+ 33042 1
= 33043 258
imp 33044 89
all 33045
imp 33046 89
+ 263 33041
= 127 33048
imp 33049 89
all 33050
imp 33051 89
imp 33052 89
imp 33047 33053
imp 33054 89
imp 251 33055
imp 4482 33056
all 33057
all 33058
imp 33059 32567
imp 33060 89
imp 33061 89
imp 232 33062
imp 33063 89
imp 33064 89
all 33065
imp 33066 89
imp 33067 89
all 33068
imp 33069 89
= 2282 401
imp 33071 89
all 33072
imp 33073 89
imp 33074 89
imp 24679 33075
imp 33076 89
imp 33077 89
imp 33070 33078
imp 33079 89
imp 33080 89
all 33081
imp 33082 89
imp 2982 33083
imp 33039 33084
imp 33085 89
imp 2978 33086
imp 33087 89
imp 33088 89
imp 33040 33089
imp 33090 89
= 25 252
imp 33092 89
all 33093
imp 33094 89
imp 399 32977
all 33096
all 33097
imp 33098 436
imp 33099 89
imp 33100 89
imp 232 33101
imp 33102 89
imp 33103 89
all 33104
imp 33105 89
imp 33106 89
all 33107
imp 33108 89
imp 33109 24599
imp 33095 33110
imp 33091 33111
imp 2982 33112
imp 33039 33113
all 33114
= 217 400
imp 33116 89
all 33117
imp 33118 89
imp 21955 505
imp 1440 505
* 5 2161
s 33122
+ 33123 1
= 33124 258
imp 33125 89
all 33126
imp 33127 89
+ 263 33122
= 127 33129
imp 33130 89
all 33131
imp 33132 89
imp 33133 89
imp 33128 33134
imp 33135 89
imp 251 33136
imp 2551 33137
all 33138
all 33139
imp 33140 2640
imp 33141 89
imp 33142 89
imp 232 33143
imp 33144 89
imp 33145 89
all 33146
imp 33147 89
imp 33148 89
all 33149
imp 33150 89
= 2953 512
imp 33152 89
all 33153
imp 33154 89
imp 33155 89
imp 24791 33156
imp 33157 89
imp 33158 89
imp 33151 33159
imp 33160 89
imp 33161 89
all 33162
imp 33163 89
imp 1780 33164
imp 33119 33165
imp 33166 89
imp 33121 33167
imp 33168 89
imp 33169 89
imp 33120 33170
imp 33171 89
imp 399 33056
all 33173
all 33174
imp 33175 436
imp 33176 89
imp 33177 89
imp 232 33178
imp 33179 89
imp 33180 89
all 33181
imp 33182 89
imp 33183 89
all 33184
imp 33185 89
imp 33186 24679
imp 956 33187
imp 33172 33188
imp 1780 33189
imp 33119 33190
all 33191
all 33192
= 217 511
imp 33194 89
all 33195
imp 33196 89
imp 22024 505
* 5 2159
s 33199
+ 33200 1
= 33201 258
imp 33202 89
all 33203
imp 33204 89
+ 263 33199
= 127 33206
imp 33207 89
all 33208
imp 33209 89
imp 33210 89
imp 33205 33211
imp 33212 89
imp 251 33213
imp 2551 33214
all 33215
all 33216
imp 33217 2640
imp 33218 89
imp 33219 89
imp 232 33220
imp 33221 89
imp 33222 89
all 33223
imp 33224 89
imp 33225 89
all 33226
imp 33227 89
= 2059 2609
imp 33229 89
all 33230
imp 33231 89
imp 33232 89
imp 2655 33233
imp 33234 89
imp 33235 89
imp 33228 33236
imp 33237 89
imp 33238 89
all 33239
imp 33240 89
imp 945 33241
imp 33197 33242
imp 33243 89
imp 2608 33244
imp 33245 89
imp 33246 89
imp 33198 33247
imp 33248 89
imp 399 33137
all 33250
all 33251
imp 33252 436
imp 33253 89
imp 33254 89
imp 232 33255
imp 33256 89
imp 33257 89
all 33258
imp 33259 89
imp 33260 89
all 33261
imp 33262 89
imp 33263 562
imp 956 33264
imp 33249 33265
imp 945 33266
imp 33197 33267
all 33268
all 33269
all 33270
spec 2775 127 4717
spec 33271 112 33272
spec 33193 17 33273
spec 33115 5 33274
spec 33035 1 33275
imp 5424 89
imp 33277 20728
spec 486 127 4717
spec 33278 51 33279
mp 32956 33280 4717
mp 2606 33276 33281
mp 945 33282 4717
mp 2676 33283 4717
mp 956 33284 4717
mp 2500 33285 4717
mp 562 4717 33286
intro 33287
imp 236 527
all 33289
all 33290
imp 33291 343
imp 33292 89
imp 33293 89
imp 232 33294
imp 33295 89
imp 33296 89
all 33297
imp 33298 89
imp 33299 89
all 33300
imp 33301 89
imp 236 2624
all 33303
all 33304
imp 33305 343
imp 33306 89
imp 33307 89
imp 232 33308
imp 33309 89
imp 33310 89
all 33311
imp 33312 89
imp 33313 89
all 33314
imp 33315 89
imp 33316 721
spec 723 127 4717
spec 33317 1 33318
imp 1069 2624
all 33320
all 33321
* 329 5
s 33323
= 563 33324
imp 33325 89
all 33326
imp 33327 89
* 1 33324
+ 33329 127
= 17 33330
imp 33331 89
all 33332
imp 33333 89
imp 33334 89
imp 33328 33335
imp 33336 89
imp 33337 89
imp 33322 33338
imp 33339 89
imp 33340 89
imp 232 33341
imp 33342 89
imp 33343 89
all 33344
imp 33345 89
imp 33346 89
all 33347
imp 33348 89
= 25 0
imp 33350 89
all 33351
imp 33352 89
spec 2777 5 4717
imp 1434 191
imp 33109 32999
imp 33356 89
imp 33357 89
all 33358
imp 33359 89
imp 2593 33360
imp 32960 33361
imp 33362 89
imp 1501 33363
imp 33364 89
imp 33365 89
imp 33355 33366
imp 33367 89
imp 33368 191
imp 1434 33369
imp 1429 191
= 330 401
imp 33372 89
all 33373
imp 33374 89
imp 33375 89
imp 451 33376
imp 33377 89
imp 33378 89
imp 33186 33379
imp 33380 89
imp 33381 89
all 33382
imp 33383 89
imp 387 33384
imp 33039 33385
imp 33386 89
imp 394 33387
imp 33388 89
imp 33389 89
imp 33371 33390
imp 33391 89
imp 33392 191
imp 1429 33393
all 33394
spec 2782 127 4717
spec 33395 112 33396
spec 33370 17 33397
mp 1439 33398 4717
mp 2676 33399 4717
subst 121 17 0 33400 4717
mp 33353 33354 33401
subst 33349 5 0 33402 4717
mp 33302 33319 33403
subst 2101 1 51 33404 8369
subst 2655 51 1 33405 4717
mp 562 4717 33406
intro 33407
mp 32956 33288 33408
intro 33409
dne 33410
intro 33411
intro 33412
intro 33413
intro 33414
gen 33415
gen 33416
gen 33417
gen 33418
gen 33419
mp 2788 32955 33420
intro 33421
mp 392 4717 4717
intro 33423
intro 33424
mp 472 4717 33425
intro 33426
dne 33427
mp 391 33428 4717
intro 33429
intro 33430
gen 33431
gen 33432
gen 33433
mp 2783 33422 33434
intro 33435
spec 214 1 4717
spec 213 0 33437
mp 1306 33438 4717
mp 97 33439 26818
intro 33440
gen 33441
mp 2778 33436 33442
intro 33443
imp 33368 33360
imp 2593 33445
imp 32960 33446
imp 33392 33384
imp 387 33448
imp 33039 33449
all 33450
spec 478 127 4717
spec 33451 112 33452
spec 33447 17 33453
mp 2606 33454 4717
mp 945 33455 4717
mp 2676 33456 4717
= 128 17
imp 33458 89
all 33459
imp 33460 89
imp 108 1117
imp 33461 33462
all 33463
spec 125 5 4717
spec 33464 1 33465
spec 123 127 33466
imp 33019 2469
imp 33468 89
imp 33469 89
imp 232 33470
imp 33471 89
imp 33472 89
all 33473
imp 33474 89
imp 33475 89
all 33476
imp 33477 89
= 128 252
imp 33479 89
all 33480
imp 33481 89
imp 2551 32977
all 33483
all 33484
imp 33485 2848
imp 33486 89
imp 33487 89
imp 232 33488
imp 33489 89
imp 33490 89
all 33491
imp 33492 89
imp 33493 89
all 33494
imp 33495 89
imp 32991 121
imp 33496 33497
imp 33482 33498
imp 1780 33499
= 1435 395
imp 33501 89
all 33502
imp 33503 89
imp 3455 33056
all 33505
all 33506
= 563 3460
imp 33508 89
all 33509
imp 33510 89
+ 3465 127
= 17 33512
imp 33513 89
all 33514
imp 33515 89
imp 33516 89
imp 33511 33517
imp 33518 89
imp 33519 89
imp 33507 33520
imp 33521 89
imp 33522 89
imp 232 33523
imp 33524 89
imp 33525 89
all 33526
imp 33527 89
imp 33528 89
all 33529
imp 33530 89
imp 33070 108
imp 33531 33532
imp 33504 33533
imp 5752 33534
all 33535
= 1430 112
imp 33537 89
all 33538
imp 33539 89
imp 4482 33137
all 33541
all 33542
= 563 20694
imp 33544 89
all 33545
imp 33546 89
+ 20699 127
= 17 33548
imp 33549 89
all 33550
imp 33551 89
imp 33552 89
imp 33547 33553
imp 33554 89
imp 33555 89
imp 33543 33556
imp 33557 89
imp 33558 89
imp 232 33559
imp 33560 89
imp 33561 89
all 33562
imp 33563 89
imp 33564 89
all 33565
imp 33566 89
imp 510 33137
all 33568
all 33569
imp 33570 547
imp 33571 89
imp 33572 89
imp 232 33573
imp 33574 89
imp 33575 89
all 33576
imp 33577 89
imp 33578 89
all 33579
imp 33580 89
imp 33581 108
imp 33567 33582
imp 33540 33583
imp 16715 33584
all 33585
all 33586
imp 33217 2570
imp 33588 89
imp 33589 89
imp 232 33590
imp 33591 89
imp 33592 89
all 33593
imp 33594 89
imp 33595 89
all 33596
imp 33597 89
imp 510 33214
all 33599
all 33600
imp 33601 547
imp 33602 89
imp 33603 89
imp 232 33604
imp 33605 89
imp 33606 89
all 33607
imp 33608 89
imp 33609 89
all 33610
imp 33611 89
imp 33612 108
imp 33598 33613
imp 132 33614
imp 6636 33615
all 33616
all 33617
all 33618
spec 2601 252 4717
spec 33619 17 33620
spec 33587 112 33621
spec 33536 5 33622
spec 33500 1 33623
imp 1253 308
imp 1622 33625
imp 108 308
imp 387 33627
all 33628
spec 125 51 4717
spec 33629 216 33630
spec 33626 252 33631
spec 102 51 4717
mp 1622 33632 33633
mp 32960 33634 4717
mp 2982 33624 33635
mp 33016 33636 4717
mp 33478 33637 4717
mp 2651 33638 4717
mp 108 33467 33639
mp 2655 33640 4717
intro 33641
mp 2659 4717 4717
intro 33643
intro 33644
mp 2661 4717 33645
intro 33646
dne 33647
mp 2659 33642 33648
intro 33649
mp 2655 4717 4717
intro 33651
intro 33652
mp 2661 4717 33653
intro 33654
dne 33655
mp 2655 33650 33656
intro 33657
mp 2662 4717 4717
intro 33659
intro 33660
mp 2664 4717 33661
intro 33662
dne 33663
mp 2662 33658 33664
intro 33665
mp 2651 4717 4717
intro 33667
intro 33668
mp 2664 4717 33669
intro 33670
dne 33671
mp 2651 33666 33672
intro 33673
mp 2665 33674 4717
mp 33095 4717 33675
intro 33676
gen 33677
mp 2667 33457 33678
intro 33679
dne 33680
intro 33681
intro 33682
intro 33683
intro 33684
intro 33685
gen 33686
gen 33687
gen 33688
gen 33689
gen 33690
mp 2776 33444 33691
intro 33692
all 1363
imp 33694 89
= 2751 934
imp 33696 89
all 33697
imp 33698 89
= 147 1552
imp 33700 89
all 33701
imp 33702 89
all 5340
imp 33704 89
= 147 5
imp 33706 89
all 33707
imp 33708 89
imp 33705 33709
imp 33703 33710
= 32237 17
imp 33712 89
all 33713
imp 33714 89
= 32237 5
imp 33716 89
all 33717
imp 33718 89
imp 108 33719
imp 33715 33720
all 33721
spec 125 70 4717
spec 33722 69 33723
spec 33711 112 33724
= 113 112
imp 33726 89
all 33727
imp 33728 89
= 147 1562
imp 33730 89
all 33731
imp 33732 89
imp 108 33733
imp 27735 33734
= 20730 20843
imp 33736 89
all 33737
imp 33738 89
imp 108 33739
imp 32880 33740
all 33741
= 16685 148
imp 33743 89
all 33744
imp 33745 89
imp 108 33746
imp 33540 33747
all 33748
all 33749
spec 157 17 4717
spec 33750 17 33751
spec 33742 1 33752
spec 33735 5 33753
spec 92 17 4717
mp 33729 33754 33755
mp 204 33756 4717
mp 33699 33725 33757
imp 1567 89
all 33759
imp 33760 89
imp 945 33761
imp 33762 89
imp 5324 33763
imp 33764 89
all 1565
imp 33766 89
imp 33765 33767
all 25205
imp 33769 89
imp 25214 33770
all 33771
spec 2727 112 4717
spec 33772 17 33773
spec 33768 5 33774
mp 1372 33775 4717
mp 33695 33758 33776
intro 33777
mp 2756 4717 33778
= 563 127
imp 33780 89
all 33781
imp 33782 89
spec 181 112 4717
= 563 148
imp 33785 89
all 33786
imp 33787 89
= 2059 146
imp 33789 89
all 33790
imp 33791 89
imp 33709 5414
imp 33792 33793
spec 27633 70 27634
spec 33794 112 33795
* 112 168
+ 33797 1
= 33798 148
imp 33799 89
all 33800
imp 33801 89
= 563 33797
imp 33803 89
all 33804
imp 33805 89
* 127 329
= 2059 33807
imp 33808 89
all 33809
imp 33810 89
+ 33807 1
= 33812 5
imp 33813 89
all 33814
imp 33815 89
imp 33816 5414
imp 33811 33817
spec 27633 2741 27634
spec 33818 70 33819
* 127 6
= 2059 33821
imp 33822 89
all 33823
imp 33824 89
imp 33765 33825
imp 945 33826
= 2301 2741
imp 33828 89
all 33829
imp 33830 89
imp 25214 33831
imp 387 33832
all 33833
spec 2749 112 4717
spec 33834 17 33835
spec 33827 5 33836
mp 499 33837 4717
mp 1372 33838 4717
mp 33806 33820 33839
= 33812 1562
imp 33841 89
all 33842
imp 33843 89
imp 3839 33844
imp 27735 33845
spec 33742 6 33752
spec 33846 1 33847
mp 33729 33848 33755
imp 204 89
spec 486 1 4717
spec 485 5 33851
mp 33850 33852 4717
mp 186 33849 33853
mp 33802 33840 33854
mp 33788 33796 33855
mp 2755 33856 4717
mp 33783 33784 33857
intro 33858
dne 33859
intro 33860
mp 2757 33779 33861
intro 33862
intro 33863
intro 33864
gen 33865
gen 33866
gen 33867
gen 33868
mp 2766 33693 33869
intro 33870
mp 1378 4717 4717
intro 33872
intro 33873
mp 1380 4717 33874
intro 33875
dne 33876
mp 387 33877 4717
+ 5 934
s 33879
+ 33880 1
= 33881 33797
imp 33882 89
all 33883
imp 33884 89
= 563 33880
imp 33886 89
all 33887
imp 33888 89
+ 17 1552
s 33890
= 2059 33891
imp 33892 89
all 33893
imp 33894 89
+ 33891 1
= 33896 5
imp 33897 89
all 33898
imp 33899 89
imp 33900 5414
imp 33895 33901
+ 1 69
s 33903
spec 27633 33904 27634
spec 33902 2741 33905
= 329 33904
spec 27664 33904 27665
= 420 193
= 1020 1
+ 1 1307
= 1 33879
= 33879 8
= 882 798
spec 66 17 4717
spec 33914 5 33915
refl 33903
law 33917
subst 33913 69 1307 33916 33918
subst 33912 33903 33911 33919 33918
+ 1307 1
+ 1 30837
= 30838 33922
spec 15 1307 4717
spec 33923 1 33924
= 1020 13
refl 1343
law 33927
subst 33926 69 1307 33916 33928
subst 33910 33921 33911 33925 33929
subst 33910 33911 33903 33920 33930
= 1 1020
subst 33932 1343 112 4717 33928
subst 4781 1343 33903 33931 33933
refl 329
law 33935
subst 33909 112 33903 33934 33936
mp 33907 33908 33937
mp 33889 33906 33938
+ 112 934
+ 33940 1
= 33941 33797
imp 33942 89
all 33943
imp 33944 89
= 33881 33940
imp 33946 89
all 33947
imp 33948 89
+ 127 1552
= 33896 33950
imp 33951 89
all 33952
imp 33953 89
+ 33950 1
= 33955 5
imp 33956 89
all 33957
imp 33958 89
imp 33959 33900
imp 33954 33960
+ 112 2925
s 33962
+ 33963 1
= 33964 17
imp 33965 89
all 33966
imp 33967 89
= 33964 5
imp 33969 89
all 33970
imp 33971 89
imp 108 33972
imp 33968 33973
all 33974
+ 17 69
spec 125 33904 4717
spec 33975 33976 33977
spec 33961 2741 33978
= 1361 934
imp 33980 89
all 33981
imp 33982 89
= 169 127
imp 33984 89
all 33985
imp 33986 89
+ 127 5
= 33896 33988
imp 33989 89
all 33990
imp 33991 89
imp 33705 33992
imp 33987 33993
+ 112 17
s 33995
+ 33996 1
= 33997 1037
imp 33998 89
all 33999
imp 34000 89
imp 108 34001
imp 1551 34002
all 34003
spec 2739 1 4717
spec 2738 17 34005
spec 34004 69 34006
spec 33994 69 34007
mp 1000 34008 4717
spec 92 69 4717
mp 33983 34009 34010
mp 33949 33979 34011
= 33976 2741
= 33940 1
imp 34014 33959
spec 110 33976 4717
spec 34015 2741 34016
+ 1307 17
= 1 33797
= 33797 1
* 17 26910
+ 51 17
* 112 34022
= 34023 1
+ 17 1307
+ 1 112
= 113 34026
spec 15 17 4717
spec 34027 1307 34028
+ 32450 69
+ 32452 934
= 34031 1
= 33940 113
refl 33976
law 34034
subst 34033 69 1307 33916 34035
+ 1 934
= 34031 34037
refl 34030
law 34039
subst 34038 32450 17 32458 34040
subst 34032 33976 34025 34036 34041
spec 32470 5 32477
subst 34024 34030 34025 34042 34043
subst 34024 34025 34018 34029 34044
= 33797 882
refl 2741
law 34047
subst 34046 6 26910 31653 34048
subst 34020 34021 34018 34045 34049
subst 34019 2741 34018 34050 34048
subst 34014 34025 34018 34029 34036
subst 34014 34018 2741 34051 34052
mp 34013 34017 34053
mp 33945 34012 34054
mp 33885 33939 34055
intro 34056
mp 1344 4717 4717
intro 34058
intro 34059
mp 1346 4717 34060
intro 34061
dne 34062
mp 1344 34057 34063
intro 34064
mp 1000 4717 4717
intro 34066
intro 34067
mp 1346 4717 34068
intro 34069
dne 34070
mp 1000 34065 34071
intro 34072
mp 1347 34073 4717
mp 33806 4717 34074
intro 34075
gen 34076
mp 1349 33878 34077
intro 34078
dne 34079
intro 34080
intro 34081
gen 34082
gen 34083
gen 34084
mp 2750 33871 34085
intro 34086
+ 420 17
+ 34088 1
= 34089 135
imp 34090 89
all 34091
imp 34092 89
= 2730 34088
imp 34094 89
all 34095
imp 34096 89
+ 252 112
s 34098
+ 34099 1
+ 531 112
= 34100 34101
imp 34102 89
all 34103
imp 34104 89
+ 34101 1
= 34106 5
imp 34107 89
all 34108
imp 34109 89
= 34100 5
imp 34111 89
all 34112
imp 34113 89
imp 34110 34114
imp 34105 34115
+ 2513 1
= 34117 17
imp 34118 89
all 34119
imp 34120 89
= 34117 5
imp 34122 89
all 34123
imp 34124 89
imp 108 34125
imp 34121 34126
all 34127
+ 329 5
s 135
spec 125 34130 4717
spec 34128 34129 34131
spec 34116 25 34132
= 34130 34129
= 2729 1
imp 34135 34114
spec 110 34130 4717
spec 34136 34129 34137
= 1 34088
s 128
= 563 34140
spec 11 112 4717
spec 34141 5 34142
refl 34129
law 34144
subst 34139 34129 34130 34143 34145
mp 34134 34138 34146
mp 34097 34133 34147
= 34106 33988
imp 34149 89
all 34150
imp 34151 89
imp 121 34152
imp 25223 34153
+ 748 17
+ 34155 1
= 34156 1037
imp 34157 89
all 34158
imp 34159 89
imp 108 34160
imp 25227 34161
all 34162
= 2282 112
imp 34164 89
all 34165
imp 34166 89
+ 2281 17
+ 34168 1
= 34169 135
imp 34170 89
all 34171
imp 34172 89
imp 108 34173
imp 34167 34174
all 34175
all 34176
spec 144 329 4717
spec 34177 17 34178
spec 34163 5 34179
spec 34154 1 34180
mp 840 34181 4717
mp 108 34182 4717
mp 34093 34148 34183
intro 34184
intro 34185
gen 34186
gen 34187
gen 34188
gen 34189
mp 2740 34087 34190
intro 34191
imp 1400 89
all 34193
imp 393 9872
= 1408 252
imp 34196 89
all 34197
imp 34198 89
imp 34199 89
imp 292 34200
imp 34201 89
imp 387 34202
imp 34203 89
imp 34195 34204
imp 34205 89
imp 34206 89
all 34207
imp 34208 89
spec 1423 17 4717
spec 34209 5 34210
spec 1363 1 4717
imp 1442 9872
+ 32472 5
= 34214 252
imp 34215 89
all 34216
imp 34217 89
imp 34218 89
imp 1360 34219
imp 34220 89
imp 945 34221
imp 34222 89
imp 34213 34223
imp 34224 89
imp 34225 1362
imp 3045 34226
= 20730 395
imp 34228 89
imp 20728 34229
imp 34230 89
imp 34231 89
all 34232
imp 34233 89
imp 2593 34234
imp 34235 89
imp 20724 34236
imp 34237 89
imp 1463 1679
= 31462 395
imp 34240 89
all 34241
imp 34242 89
imp 34243 89
imp 1561 34244
imp 34245 89
imp 2593 34246
imp 34247 89
imp 34239 34248
imp 34249 89
imp 34250 1564
imp 34238 34251
all 34252
spec 25661 17 25662
spec 34253 5 34254
spec 34227 1 34255
mp 1372 34256 4717
mp 1400 34257 4717
mp 1344 34212 34258
intro 34259
mp 33695 4717 34260
intro 34261
gen 34262
mp 34194 34211 34263
intro 34264
dne 34265
intro 34266
gen 34267
gen 34268
gen 34269
mp 2728 34192 34270
intro 34271
imp 34225 1365
imp 3045 34273
imp 945 34274
imp 34250 1567
imp 34238 34276
imp 2593 34277
all 34278
imp 25657 25207
imp 4828 34280
imp 499 34281
all 34282
all 34283
spec 2715 112 4717
spec 34284 17 34285
spec 34279 5 34286
spec 34275 1 34287
mp 499 34288 8433
mp 1372 34289 4717
mp 1400 34290 4717
mp 1346 34291 34060
intro 34292
dne 34293
mp 1344 4717 34294
intro 34295
mp 1388 4717 4717
intro 34297
intro 34298
mp 1399 4717 34299
intro 34300
dne 34301
mp 505 34302 4717
spec 3 1 4717
= 934 1
* 0 5
spec 49 5 4717
= 934 26919
refl 69
law 34309
subst 34308 17 0 4717 34310
subst 34305 34306 0 34307 34311
subst 33926 69 0 34312 33928
subst 33910 2 1 34304 34313
subst 33910 1 112 34303 34314
mp 1344 4717 34315
intro 34316
mp 1518 34296 34317
intro 34318
dne 34319
intro 34320
intro 34321
gen 34322
gen 34323
gen 34324
gen 34325
mp 2722 34272 34326
intro 34327
mp 499 32219 4717
= 1020 127
imp 34330 89
imp 33987 34331
imp 34332 89
+ 32472 17
= 34334 252
imp 34335 89
all 34336
imp 34337 89
imp 34338 89
imp 33987 34339
imp 34340 89
imp 1551 34336
imp 34342 89
= 28581 395
imp 34344 89
imp 20728 34345
imp 34346 89
imp 3497 89
imp 3227 34348
imp 5747 1570
imp 34350 89
imp 31204 34351
imp 32236 34352
spec 32265 1 32319
spec 34353 17 34354
mp 32227 34355 4717
mp 34343 34356 4717
mp 3497 4717 4717
intro 34358
intro 34359
mp 34349 34357 34360
intro 34361
dne 34362
subst 34347 5 17 34363 4717
intro 34364
mp 1551 4717 4717
mp 34335 34366 4717
intro 34367
mp 34343 34365 34368
mp 1557 4717 34369
intro 34370
gen 34371
mp 34337 4717 34372
intro 34373
dne 34374
intro 34375
mp 34338 4717 4717
intro 34377
intro 34378
mp 34340 4717 34379
intro 34380
dne 34381
mp 34338 34376 34382
intro 34383
mp 33987 4717 4717
intro 34385
intro 34386
mp 34340 4717 34387
intro 34388
dne 34389
mp 33987 34384 34390
intro 34391
imp 1442 1842
imp 945 34341
imp 34394 89
imp 34393 34395
mp 34394 4717 4717
intro 34397
intro 34398
mp 34396 4717 34399
intro 34400
dne 34401
mp 945 34402 4717
mp 34341 34392 34403
intro 34404
mp 1362 34405 32348
intro 34406
mp 1360 34407 32356
intro 34408
mp 1365 34409 4717
mp 34333 4717 34410
intro 34411
gen 34412
mp 1367 34329 34413
intro 34414
dne 34415
intro 34416
intro 34417
intro 34418
gen 34419
gen 34420
gen 34421
gen 34422
mp 2716 34328 34423
intro 34424
imp 562 89
spec 485 112 33851
= 330 112
imp 34428 89
all 34429
imp 34430 89
spec 181 17 4717
imp 121 2684
imp 840 34433
= 2059 17
imp 34435 89
all 34436
imp 34437 89
imp 108 5414
imp 34438 34439
all 34440
spec 125 168 4717
spec 34441 5 34442
spec 34434 17 34443
mp 2680 34444 4717
imp 2655 33016
imp 33030 34446
imp 33012 34447
imp 32960 34448
imp 24599 33095
imp 33109 34450
imp 33091 34451
imp 33039 34452
all 34453
imp 24679 956
imp 33186 34455
imp 33172 34456
imp 33119 34457
all 34458
all 34459
imp 33263 2695
imp 33249 34461
imp 33197 34462
all 34463
all 34464
all 34465
spec 2702 127 4717
spec 34466 112 34467
spec 34460 17 34468
spec 34454 5 34469
spec 34449 1 34470
mp 2606 34471 4717
mp 2676 34472 4717
mp 2500 34473 4717
mp 562 34474 4717
mp 956 34445 34475
mp 34431 34432 34476
intro 34477
mp 34426 34427 34478
intro 34479
intro 34480
intro 34481
intro 34482
gen 34483
gen 34484
gen 34485
gen 34486
gen 34487
mp 2709 34425 34488
intro 34489
imp 2680 89
imp 2684 89
imp 34492 562
spec 490 17 4717
spec 34493 5 34494
spec 27633 1 27634
spec 34440 112 34496
imp 33030 5414
imp 840 34498
imp 33012 34499
imp 2593 34500
imp 32960 34501
imp 33109 20798
imp 34438 34503
imp 33091 34504
imp 2982 34505
imp 33039 34506
all 34507
imp 33186 25454
imp 2680 34509
imp 33172 34510
imp 1780 34511
imp 33119 34512
all 34513
all 34514
imp 33263 2684
imp 2680 34516
imp 33249 34517
imp 945 34518
imp 33197 34519
all 34520
all 34521
all 34522
spec 2693 127 4717
spec 34523 112 34524
spec 34515 17 34525
spec 34508 5 34526
spec 34502 1 34527
mp 2606 34528 4717
spec 33629 1 33630
spec 33628 112 34530
imp 33030 308
imp 33109 308
all 34533
spec 835 127 4717
spec 33626 127 33631
mp 1622 34536 33633
mp 2606 34537 4717
mp 2593 34535 34538
spec 34534 5 34539
spec 34532 1 34540
mp 2500 34541 4717
mp 308 34531 34542
mp 562 34543 4717
mp 945 34529 34544
mp 2676 34545 4717
mp 2680 34546 4717
mp 2500 34547 4717
mp 2684 34497 34548
mp 562 34549 4717
mp 33783 33784 34550
intro 34551
mp 34491 34495 34552
intro 34553
intro 34554
intro 34555
intro 34556
gen 34557
gen 34558
gen 34559
gen 34560
gen 34561
mp 2703 34490 34562
intro 34563
= 31615 17
imp 34565 89
all 34566
imp 34567 89
= 2301 31618
imp 34569 89
all 34570
imp 34571 89
= 31620 5
imp 34573 89
all 34574
imp 34575 89
imp 34576 20798
imp 34572 34577
spec 32438 31608 32440
spec 34578 5 34579
mp 2659 34580 4717
imp 32516 2624
all 34582
all 34583
* 112 400
s 34585
+ 34586 1
= 34587 32524
imp 34588 89
all 34589
imp 34590 89
+ 32529 34585
= 17 34592
imp 34593 89
all 34594
imp 34595 89
imp 34596 89
imp 34591 34597
imp 34598 89
imp 34599 89
imp 34584 34600
imp 34601 89
imp 34602 89
imp 232 34603
imp 34604 89
imp 34605 89
all 34606
imp 34607 89
imp 34608 89
all 34609
imp 34610 89
imp 32599 32977
all 34612
all 34613
* 127 511
s 34615
+ 34616 1
= 34617 32605
imp 34618 89
all 34619
imp 34620 89
+ 32610 34615
= 17 34622
imp 34623 89
all 34624
imp 34625 89
imp 34626 89
imp 34621 34627
imp 34628 89
imp 34629 89
imp 34614 34630
imp 34631 89
imp 34632 89
imp 232 34633
imp 34634 89
imp 34635 89
all 34636
imp 34637 89
imp 34638 89
all 34639
imp 34640 89
imp 33485 2640
imp 34642 89
imp 34643 89
imp 232 34644
imp 34645 89
imp 34646 89
all 34647
imp 34648 89
imp 34649 89
all 34650
imp 34651 89
imp 34652 34576
imp 34641 34653
imp 25223 34654
imp 1780 34655
= 169 1748
imp 34657 89
all 34658
imp 34659 89
imp 34660 33056
all 34661
all 34662
s 2952
* 34664 5
s 34665
= 563 34666
imp 34667 89
all 34668
imp 34669 89
* 1 34666
+ 34671 127
= 17 34672
imp 34673 89
all 34674
imp 34675 89
imp 34676 89
imp 34670 34677
imp 34678 89
imp 34679 89
imp 34663 34680
imp 34681 89
imp 34682 89
imp 232 34683
imp 34684 89
imp 34685 89
all 34686
imp 34687 89
imp 34688 89
all 34689
imp 34690 89
imp 33507 20783
imp 34692 89
imp 34693 89
imp 232 34694
imp 34695 89
imp 34696 89
all 34697
imp 34698 89
imp 34699 89
all 34700
imp 34701 89
imp 34702 108
imp 34691 34703
imp 25227 34704
imp 5752 34705
all 34706
= 169 8909
imp 34708 89
all 34709
imp 34710 89
imp 34711 33137
all 34712
all 34713
s 1745
* 34715 5
s 34716
= 563 34717
imp 34718 89
all 34719
imp 34720 89
* 1 34717
+ 34722 127
= 17 34723
imp 34724 89
all 34725
imp 34726 89
imp 34727 89
imp 34721 34728
imp 34729 89
imp 34730 89
imp 34714 34731
imp 34732 89
imp 34733 89
imp 232 34734
imp 34735 89
imp 34736 89
all 34737
imp 34738 89
imp 34739 89
all 34740
imp 34741 89
imp 34742 33582
imp 34167 34743
imp 16715 34744
all 34745
all 34746
spec 33619 329 33620
spec 34747 17 34748
spec 34707 31608 34749
spec 34656 5 34750
mp 2982 34751 33635
mp 840 34752 4717
* 112 511
s 34754
+ 34755 1
= 34756 32605
imp 34757 89
all 34758
imp 34759 89
+ 32610 34754
= 17 34761
imp 34762 89
all 34763
imp 34764 89
imp 34765 89
imp 34760 34766
imp 34767 89
imp 34768 89
imp 34614 34769
imp 34770 89
imp 34771 89
imp 232 34772
imp 34773 89
imp 34774 89
all 34775
imp 34776 89
imp 34777 89
all 34778
imp 34779 89
imp 32991 34780
imp 752 33056
all 34782
all 34783
* 112 1747
s 34785
+ 34786 1
= 34787 758
imp 34788 89
all 34789
imp 34790 89
+ 763 34785
= 17 34792
imp 34793 89
all 34794
imp 34795 89
imp 34796 89
imp 34791 34797
imp 34798 89
imp 34799 89
imp 34784 34800
imp 34801 89
imp 34802 89
imp 232 34803
imp 34804 89
imp 34805 89
all 34806
imp 34807 89
imp 34808 89
all 34809
imp 34810 89
imp 33186 34811
all 34812
spec 1248 252 4717
spec 34813 112 34814
spec 34781 1 34815
mp 2651 34816 4717
mp 34611 34753 34817
mp 33478 34818 4717
mp 34568 34581 34819
intro 34820
mp 2659 34821 33648
intro 34822
mp 2655 34823 33656
intro 34824
mp 2662 34825 33664
intro 34826
mp 2651 34827 33672
intro 34828
mp 2665 34829 4717
mp 34438 4717 34830
intro 34831
gen 34832
mp 2667 33457 34833
intro 34834
dne 34835
intro 34836
intro 34837
intro 34838
intro 34839
intro 34840
gen 34841
gen 34842
gen 34843
gen 34844
gen 34845
mp 2694 34564 34846
intro 34847
= 882 5
imp 34849 89
all 34850
imp 34851 89
imp 192 121
imp 34852 34853
spec 2455 5 4717
spec 34854 1 34855
= 1435 127
imp 34857 89
all 34858
imp 34859 89
imp 3455 2624
all 34861
all 34862
= 2059 3460
imp 34864 89
all 34865
imp 34866 89
+ 3465 252
= 17 34868
imp 34869 89
all 34870
imp 34871 89
imp 34872 89
imp 34867 34873
imp 34874 89
imp 34875 89
imp 34863 34876
imp 34877 89
imp 34878 89
imp 232 34879
imp 34880 89
imp 34881 89
all 34882
imp 34883 89
imp 34884 89
all 34885
imp 34886 89
imp 2651 34852
imp 34887 34888
imp 34860 34889
= 1430 252
imp 34891 89
all 34892
imp 34893 89
imp 4482 32977
all 34895
all 34896
imp 34897 33556
imp 34898 89
imp 34899 89
imp 232 34900
imp 34901 89
imp 34902 89
all 34903
imp 34904 89
imp 34905 89
all 34906
imp 34907 89
imp 32991 2452
imp 34908 34909
imp 34894 34910
all 34911
= 1425 112
imp 34913 89
all 34914
imp 34915 89
imp 3003 33056
all 34917
all 34918
= 563 3008
imp 34920 89
all 34921
imp 34922 89
+ 3013 127
= 17 34924
imp 34925 89
all 34926
imp 34927 89
imp 34928 89
imp 34923 34929
imp 34930 89
imp 34931 89
imp 34919 34932
imp 34933 89
imp 34934 89
imp 232 34935
imp 34936 89
imp 34937 89
all 34938
imp 34939 89
imp 34940 89
all 34941
imp 34942 89
imp 510 33056
all 34944
all 34945
imp 34946 547
imp 34947 89
imp 34948 89
imp 232 34949
imp 34950 89
imp 34951 89
all 34952
imp 34953 89
imp 34954 89
all 34955
imp 34956 89
imp 34957 2452
imp 34943 34958
imp 34916 34959
all 34960
all 34961
imp 33140 2570
imp 34963 89
imp 34964 89
imp 232 34965
imp 34966 89
imp 34967 89
all 34968
imp 34969 89
imp 34970 89
all 34971
imp 34972 89
imp 33581 2452
imp 34973 34974
imp 132 34975
all 34976
all 34977
all 34978
spec 2588 127 4717
spec 34979 112 34980
spec 34962 17 34981
spec 34912 5 34982
spec 34890 1 34983
mp 132 34984 4717
mp 2581 34985 4717
mp 558 34986 4717
mp 2452 34856 34987
spec 24503 1 24504
imp 2651 308
mp 2593 34535 4717
spec 34534 17 34991
spec 34990 1 34992
mp 558 34993 4717
mp 308 34989 34994
mp 3400 34995 24508
intro 34996
mp 192 34988 34997
intro 34998
intro 34999
intro 35000
intro 35001
gen 35002
gen 35003
gen 35004
gen 35005
gen 35006
mp 2602 34848 35007
intro 35008
imp 33109 89
all 35010
imp 33186 89
all 35012
imp 35013 89
spec 1341 252 4717
spec 35014 1 35015
= 32472 112
imp 35017 89
all 35018
imp 35019 89
= 31461 5
imp 35021 89
all 35022
imp 35023 89
imp 32980 34876
imp 35025 89
imp 35026 89
imp 232 35027
imp 35028 89
imp 35029 89
all 35030
imp 35031 89
imp 35032 89
all 35033
imp 35034 89
s 25439
+ 35036 1
= 35037 3460
imp 35038 89
all 35039
imp 35040 89
+ 3465 25439
= 17 35042
imp 35043 89
all 35044
imp 35045 89
imp 35046 89
imp 35041 35047
imp 35048 89
imp 35049 89
imp 32980 35050
imp 35051 89
imp 35052 89
imp 232 35053
imp 35054 89
imp 35055 89
all 35056
imp 35057 89
imp 35058 89
all 35059
imp 35060 89
s 1815
+ 35062 1
= 35063 20694
imp 35064 89
all 35065
imp 35066 89
+ 20699 1815
= 17 35068
imp 35069 89
all 35070
imp 35071 89
imp 35072 89
imp 35067 35073
imp 35074 89
imp 35075 89
imp 33059 35076
imp 35077 89
imp 35078 89
imp 232 35079
imp 35080 89
imp 35081 89
all 35082
imp 35083 89
imp 35084 89
all 35085
imp 35086 89
= 1562 1
imp 33070 35088
imp 35087 35089
imp 3003 33137
all 35091
all 35092
imp 35093 34932
imp 35094 89
imp 35095 89
imp 232 35096
imp 35097 89
imp 35098 89
all 35099
imp 35100 89
imp 35101 89
all 35102
imp 35103 89
imp 35093 32648
imp 35105 89
imp 35106 89
imp 232 35107
imp 35108 89
imp 35109 89
all 35110
imp 35111 89
imp 35112 89
all 35113
imp 35114 89
imp 35115 104
imp 35104 35116
all 35117
imp 33601 2469
imp 35119 89
imp 35120 89
imp 232 35121
imp 35122 89
imp 35123 89
all 35124
imp 35125 89
imp 35126 89
all 35127
imp 35128 89
imp 33612 104
imp 35129 35130
all 35131
all 35132
spec 2485 395 4717
spec 35133 127 35134
spec 35118 882 35135
spec 35090 17 35136
imp 1069 33056
all 35138
all 35139
= 35063 33324
imp 35141 89
all 35142
imp 35143 89
+ 33329 1815
= 17 35145
imp 35146 89
all 35147
imp 35148 89
imp 35149 89
imp 35144 35150
imp 35151 89
imp 35152 89
imp 35140 35153
imp 35154 89
imp 35155 89
imp 232 35156
imp 35157 89
imp 35158 89
all 35159
imp 35160 89
imp 35161 89
all 35162
imp 35163 89
+ 2203 309
= 169 35165
imp 35166 89
all 35167
imp 35168 89
imp 35169 33056
all 35170
all 35171
s 4011
+ 35173 1
+ 511 252
s 35175
* 35176 5
s 35177
= 35174 35178
imp 35179 89
all 35180
imp 35181 89
* 1 35178
+ 35183 4011
= 17 35184
imp 35185 89
all 35186
imp 35187 89
imp 35188 89
imp 35182 35189
imp 35190 89
imp 35191 89
imp 35172 35192
imp 35193 89
imp 35194 89
imp 232 35195
imp 35196 89
imp 35197 89
all 35198
imp 35199 89
imp 35200 89
all 35201
imp 35202 89
imp 34957 35203
+ 1721 395
= 169 35205
imp 35206 89
all 35207
imp 35208 89
imp 35209 33137
all 35210
all 35211
s 4048
+ 35213 1
+ 1747 127
s 35215
* 35216 5
s 35217
= 35214 35218
imp 35219 89
all 35220
imp 35221 89
* 1 35218
+ 35223 4048
= 17 35224
imp 35225 89
all 35226
imp 35227 89
imp 35228 89
imp 35222 35229
imp 35230 89
imp 35231 89
imp 35212 35232
imp 35233 89
imp 35234 89
imp 232 35235
imp 35236 89
imp 35237 89
all 35238
imp 35239 89
imp 35240 89
all 35241
imp 35242 89
imp 33263 35243
all 35244
= 2301 20694
imp 35246 89
all 35247
imp 35248 89
+ 20699 395
= 17 35250
imp 35251 89
all 35252
imp 35253 89
imp 35254 89
imp 35249 35255
imp 35256 89
imp 35257 89
imp 34897 35258
imp 35259 89
imp 35260 89
imp 232 35261
imp 35262 89
imp 35263 89
all 35264
imp 35265 89
imp 35266 89
all 35267
imp 35268 89
imp 34919 32648
imp 35270 89
imp 35271 89
imp 232 35272
imp 35273 89
imp 35274 89
all 35275
imp 35276 89
imp 35277 89
all 35278
imp 35279 89
imp 399 33214
all 35281
all 35282
imp 35283 436
imp 35284 89
imp 35285 89
imp 232 35286
imp 35287 89
imp 35288 89
all 35289
imp 35290 89
imp 35291 89
all 35292
imp 35293 89
+ 2161 395
= 169 35295
imp 35296 89
all 35297
imp 35298 89
imp 35299 33214
all 35300
all 35301
+ 2203 127
s 35303
* 35304 5
s 35305
= 2511 35306
imp 35307 89
all 35308
imp 35309 89
* 1 35306
+ 35311 2509
= 17 35312
imp 35313 89
all 35314
imp 35315 89
imp 35316 89
imp 35310 35317
imp 35318 89
imp 35319 89
imp 35302 35320
imp 35321 89
imp 35322 89
imp 232 35323
imp 35324 89
imp 35325 89
all 35326
imp 35327 89
imp 35328 89
all 35329
imp 35330 89
imp 35294 35331
all 35332
all 35333
imp 35280 35334
* 5 2164
s 35336
+ 35337 1
= 35338 258
imp 35339 89
all 35340
imp 35341 89
+ 263 35336
= 127 35343
imp 35344 89
all 35345
imp 35346 89
imp 35347 89
imp 35342 35348
imp 35349 89
imp 251 35350
imp 399 35351
all 35352
all 35353
imp 35354 436
imp 35355 89
imp 35356 89
imp 232 35357
imp 35358 89
imp 35359 89
all 35360
imp 35361 89
imp 35362 89
all 35363
imp 35364 89
imp 2505 35351
all 35366
all 35367
imp 35368 2529
imp 35369 89
imp 35370 89
imp 232 35371
imp 35372 89
imp 35373 89
all 35374
imp 35375 89
imp 35376 89
all 35377
imp 35378 89
imp 35365 35379
all 35380
all 35381
imp 33263 35382
all 35383
spec 2546 395 4717
spec 35384 252 35385
spec 35335 112 35386
mp 35269 35387 4717
spec 35245 5 35388
spec 35204 1 35389
mp 33109 35390 4717
subst 35164 1037 127 4717 35391
mp 35061 35137 35392
mp 35035 35393 4717
= 882 882
= 32472 1562
imp 35396 89
spec 35397 1 4717
refl 882
law 35399
mp 35395 35398 35400
intro 35401
subst 35024 882 17 35394 35402
mp 35020 4717 35403
intro 35404
gen 35405
mp 35011 35016 35406
intro 35407
dne 35408
mp 886 4717 35409
intro 35410
gen 35411
mp 131 4717 35412
intro 35413
dne 35414
intro 35415
intro 35416
intro 35417
gen 35418
gen 35419
gen 35420
gen 35421
gen 35422
mp 2589 35009 35423
intro 35424
imp 752 527
all 35426
all 35427
imp 35428 772
imp 35429 89
imp 35430 89
imp 232 35431
imp 35432 89
imp 35433 89
all 35434
imp 35435 89
imp 35436 89
all 35437
imp 35438 89
+ 400 748
= 169 35440
imp 35441 89
all 35442
imp 35443 89
imp 35444 527
all 35445
all 35446
+ 395 420
s 35448
* 35449 5
s 35450
= 2511 35451
imp 35452 89
all 35453
imp 35454 89
* 1 35451
+ 35456 2509
= 17 35457
imp 35458 89
all 35459
imp 35460 89
imp 35461 89
imp 35455 35462
imp 35463 89
imp 35464 89
imp 35447 35465
imp 35466 89
imp 35467 89
imp 232 35468
imp 35469 89
imp 35470 89
all 35471
imp 35472 89
imp 35473 89
all 35474
imp 35475 89
imp 35439 35476
all 35477
imp 2542 35478
all 35479
imp 236 416
all 35481
all 35482
imp 35483 343
imp 35484 89
imp 35485 89
imp 232 35486
imp 35487 89
imp 35488 89
all 35489
imp 35490 89
imp 35491 89
all 35492
imp 35493 89
+ 309 0
= 169 35495
imp 35496 89
all 35497
imp 35498 89
imp 35499 416
all 35500
all 35501
s 1552
+ 35503 1
s 28384
* 35505 5
s 35506
= 35504 35507
imp 35508 89
all 35509
imp 35510 89
* 1 35507
+ 35512 1552
= 17 35513
imp 35514 89
all 35515
imp 35516 89
imp 35517 89
imp 35511 35518
imp 35519 89
imp 35520 89
imp 35502 35521
imp 35522 89
imp 35523 89
imp 232 35524
imp 35525 89
imp 35526 89
all 35527
imp 35528 89
imp 35529 89
all 35530
imp 35531 89
imp 35494 35532
all 35533
ind 2542
= 169 26711
imp 35536 89
all 35537
imp 35538 89
imp 35539 527
all 35540
all 35541
+ 395 0
s 35543
* 35544 5
s 35545
= 330 35546
imp 35547 89
all 35548
imp 35549 89
* 1 35546
+ 35551 112
= 17 35552
imp 35553 89
all 35554
imp 35555 89
imp 35556 89
imp 35550 35557
imp 35558 89
imp 35559 89
imp 35542 35560
imp 35561 89
imp 35562 89
imp 232 35563
imp 35564 89
imp 35565 89
all 35566
imp 35567 89
imp 35568 89
all 35569
imp 35570 89
= 1 69
= 70 17
imp 33302 721
spec 723 112 4717
spec 35574 1 35575
mp 35494 35576 4717
subst 2101 1 51 35577 8369
spec 53 5 4717
subst 35573 51 1 35578 35579
refl 59
law 35581
subst 35572 59 5 35580 35582
imp 1069 527
all 35584
all 35585
= 2059 33324
imp 35587 89
all 35588
imp 35589 89
+ 33329 252
= 17 35591
imp 35592 89
all 35593
imp 35594 89
imp 35595 89
imp 35590 35596
imp 35597 89
imp 35598 89
imp 35586 35599
imp 35600 89
imp 35601 89
imp 232 35602
imp 35603 89
imp 35604 89
all 35605
imp 35606 89
imp 35607 89
all 35608
imp 35609 89
= 1 27678
add0 17
law 35612
refl 31639
law 35614
subst 35611 31639 17 35613 35615
subst 35610 17 31639 35616 4717
subst 35571 5 59 35583 35617
intro 35618
gen 35619
mp 35534 35535 35620
= 5 31608
imp 35622 89
imp 33030 35623
imp 35624 89
imp 35625 89
all 35626
= 169 2281
imp 35628 89
all 35629
imp 35630 89
imp 35631 2624
all 35632
all 35633
s 531
* 35635 5
s 35636
= 330 35637
imp 35638 89
all 35639
imp 35640 89
* 1 35637
+ 35642 112
= 17 35643
imp 35644 89
all 35645
imp 35646 89
imp 35647 89
imp 35641 35648
imp 35649 89
imp 35650 89
imp 35634 35651
imp 35652 89
imp 35653 89
imp 232 35654
imp 35655 89
imp 35656 89
all 35657
imp 35658 89
imp 35659 89
all 35660
imp 35661 89
= 5 31660
imp 35663 89
imp 34652 35664
imp 35665 89
imp 35666 89
all 35667
imp 35668 89
imp 35662 35669
imp 752 32977
all 35671
all 35672
imp 35673 772
imp 35674 89
imp 35675 89
imp 232 35676
imp 35677 89
imp 35678 89
all 35679
imp 35680 89
imp 35681 89
all 35682
imp 35683 89
* 1 309
= 5 35685
imp 35686 89
imp 34957 35687
imp 35688 89
imp 35689 89
all 35690
imp 35691 89
imp 35684 35692
all 35693
spec 808 127 4717
spec 35694 5 35695
spec 35670 1 35696
mp 35439 35697 4717
+ 511 2281
= 169 35699
imp 35700 89
all 35701
imp 35702 89
imp 35703 2624
all 35704
all 35705
s 31212
+ 35707 1
+ 309 531
s 35709
* 35710 5
s 35711
= 35708 35712
imp 35713 89
all 35714
imp 35715 89
* 1 35712
+ 35717 31212
= 17 35718
imp 35719 89
all 35720
imp 35721 89
imp 35722 89
imp 35716 35723
imp 35724 89
imp 35725 89
imp 35706 35726
imp 35727 89
imp 35728 89
imp 232 35729
imp 35730 89
imp 35731 89
all 35732
imp 35733 89
imp 35734 89
all 35735
imp 35736 89
+ 1747 2952
= 169 35738
imp 35739 89
all 35740
imp 35741 89
imp 35742 32977
all 35743
all 35744
s 35440
* 35746 5
s 35747
= 330 35748
imp 35749 89
all 35750
imp 35751 89
* 1 35748
+ 35753 112
= 17 35754
imp 35755 89
all 35756
imp 35757 89
imp 35758 89
imp 35752 35759
imp 35760 89
imp 35761 89
imp 35745 35762
imp 35763 89
imp 35764 89
imp 232 35765
imp 35766 89
imp 35767 89
all 35768
imp 35769 89
imp 35770 89
all 35771
imp 35772 89
* 882 252
* 1562 395
= 35775 1
* 112 31608
* 127 691
= 35778 32472
subst 1406 5 31608 4717 28429
refl 35777
law 35781
subst 35779 31608 5 35780 35782
* 1 1219
= 1 35778
= 35778 1
* 798 252
* 452 1
* 5 32472
= 35788 35789
spec 86 1 4717
spec 85 112 35791
spec 35790 252 35792
= 35775 31660
= 32472 8568
spec 66 112 4717
spec 35795 1 35796
refl 35774
law 35798
subst 35794 882 798 35797 35799
= 1 35775
* 20843 1
* 252 59
= 35802 35803
all 35804
spec 86 112 4717
spec 35805 1 35806
spec 32008 252 35807
subst 35801 35774 35777 35808 35799
subst 35786 35774 35787 35800 35809
subst 35786 35787 35784 35793 35810
subst 35785 35777 35784 35811 35782
subst 35776 35787 35784 35793 35800
subst 35776 35784 35777 35812 35813
subst 35776 35777 148 35783 35814
imp 1069 32977
all 35816
all 35817
* 1815 511
s 35819
+ 35820 1
= 35821 33324
imp 35822 89
all 35823
imp 35824 89
+ 33329 35819
= 17 35826
imp 35827 89
all 35828
imp 35829 89
imp 35830 89
imp 35825 35831
imp 35832 89
imp 35833 89
imp 35818 35834
imp 35835 89
imp 35836 89
imp 232 35837
imp 35838 89
imp 35839 89
all 35840
imp 35841 89
imp 35842 89
all 35843
imp 35844 89
+ 127 168
= 34099 1
+ 17 127
+ 51 35848
+ 252 329
= 1 35850
= 35850 1
+ 127 34022
+ 252 27667
= 35854 1
+ 51 133
+ 51 34098
= 35857 304
= 1435 20918
spec 15 127 4717
spec 35859 17 35860
refl 35856
law 35862
subst 35858 133 35848 35861 35863
+ 252 304
+ 51 1435
= 35865 35866
+ 395 8
+ 5 1430
= 35868 35869
all 35870
spec 34 127 4717
spec 35871 51 35872
spec 35867 17 35873
subst 35855 35856 35849 35864 35874
= 35850 1435
= 329 1
spec 34027 51 34028
= 1 27670
= 27670 1
= 27679 193
refl 31640
law 35882
subst 35881 31639 17 35613 35883
addS 17 0
law 35885
subst 35880 31640 168 35884 35886
refl 31634
law 35888
subst 35879 31634 168 35887 35889
subst 35877 31634 34022 35878 35890
refl 35846
law 35892
subst 35876 168 34022 35891 35893
subst 35852 35853 35849 35875 35894
subst 35851 35846 35849 35895 35893
+ 35848 51
+ 112 252
+ 35898 51
= 35899 1
+ 51 127
+ 17 35901
+ 112 304
+ 51 113
= 35903 35904
+ 127 8
+ 5 128
= 35906 35907
all 35908
spec 34 17 4717
spec 35909 51 35910
spec 35905 127 35911
+ 17 27675
+ 252 51
+ 112 35914
= 35915 113
spec 35859 51 35860
refl 35913
law 35918
subst 35916 27675 35901 35917 35919
+ 35898 1
+ 112 1435
= 35921 35922
+ 33988 1
= 35924 35906
all 35925
spec 23 17 4717
spec 35926 127 35927
spec 35923 51 35928
subst 35900 35913 35902 35920 35929
subst 35900 35902 35849 35912 35930
s 35848
= 1 35899
+ 35848 0
s 35934
+ 35898 0
s 35936
= 35937 193
add0 35848
law 35939
refl 35935
law 35941
subst 35938 35934 35848 35940 35942
addS 35848 0
law 35944
subst 35900 35935 35932 35943 35945
refl 35897
law 35947
subst 35933 35897 35932 35946 35948
= 34099 193
refl 2729
law 35951
subst 35950 133 35848 35861 35952
subst 35847 35932 35897 35949 35953
subst 35847 35897 35849 35931 35954
subst 35847 35849 35846 35896 35955
+ 511 309
= 169 35957
imp 35958 89
all 35959
imp 35960 89
imp 35961 2624
all 35962
all 35963
+ 309 252
s 35965
* 35966 5
s 35967
= 35037 35968
imp 35969 89
all 35970
imp 35971 89
* 1 35968
+ 35973 25439
= 17 35974
imp 35975 89
all 35976
imp 35977 89
imp 35978 89
imp 35972 35979
imp 35980 89
imp 35981 89
imp 35964 35982
imp 35983 89
imp 35984 89
imp 232 35985
imp 35986 89
imp 35987 89
all 35988
imp 35989 89
imp 35990 89
all 35991
imp 35992 89
+ 1747 400
= 169 35994
imp 35995 89
all 35996
imp 35997 89
imp 35998 32977
all 35999
all 36000
s 2501
* 36002 5
s 36003
= 330 36004
imp 36005 89
all 36006
imp 36007 89
* 1 36004
+ 36009 112
= 17 36010
imp 36011 89
all 36012
imp 36013 89
imp 36014 89
imp 36008 36015
imp 36016 89
imp 36017 89
imp 36001 36018
imp 36019 89
imp 36020 89
imp 232 36021
imp 36022 89
imp 36023 89
all 36024
imp 36025 89
imp 36026 89
all 36027
imp 36028 89
s 35994
= 169 36030
imp 36031 89
all 36032
imp 36033 89
imp 36034 32977
all 36035
all 36036
s 36002
* 36038 5
s 36039
= 34756 36040
imp 36041 89
all 36042
imp 36043 89
* 1 36040
+ 36045 34754
= 17 36046
imp 36047 89
all 36048
imp 36049 89
imp 36050 89
imp 36044 36051
imp 36052 89
imp 36053 89
imp 36037 36054
imp 36055 89
imp 36056 89
imp 232 36057
imp 36058 89
imp 36059 89
all 36060
imp 36061 89
imp 36062 89
all 36063
imp 36064 89
imp 36029 36065
spec 34813 133 34814
spec 36066 882 36067
= 35174 36004
imp 36069 89
all 36070
imp 36071 89
+ 36009 4011
= 17 36073
imp 36074 89
all 36075
imp 36076 89
imp 36077 89
imp 36072 36078
imp 36079 89
imp 36080 89
imp 36001 36081
imp 36082 89
imp 36083 89
imp 232 36084
imp 36085 89
imp 36086 89
all 36087
imp 36088 89
imp 36089 89
all 36090
imp 36091 89
imp 34652 36092
spec 36093 1 4717
mp 33030 36094 4717
mp 35993 36068 36095
subst 35845 2729 35846 35956 36096
subst 35773 35774 148 35815 36097
intro 36098
mp 35622 4717 4717
intro 36100
intro 36101
mp 35624 4717 36102
intro 36103
dne 36104
mp 35622 36099 36105
intro 36106
mp 33030 4717 4717
intro 36108
intro 36109
mp 35624 4717 36110
intro 36111
dne 36112
mp 33030 36107 36113
intro 36114
mp 35625 36115 4717
mp 35737 4717 36116
intro 36117
gen 36118
mp 35627 35698 36119
intro 36120
dne 36121
intro 36122
gen 36123
intro 36124
gen 36125
mp 35480 35621 36126
intro 36127
gen 36128
gen 36129
gen 36130
mp 2547 35425 36131
intro 36132
imp 35631 416
all 36134
all 36135
= 563 35637
imp 36137 89
all 36138
imp 36139 89
+ 35642 127
= 17 36141
imp 36142 89
all 36143
imp 36144 89
imp 36145 89
imp 36140 36146
imp 36147 89
imp 36148 89
imp 36136 36149
imp 36150 89
imp 36151 89
imp 232 36152
imp 36153 89
imp 36154 89
all 36155
imp 36156 89
imp 36157 89
all 36158
imp 36159 89
imp 36136 35651
imp 36161 89
imp 36162 89
imp 232 36163
imp 36164 89
imp 36165 89
all 36166
imp 36167 89
imp 36168 89
all 36169
imp 36170 89
imp 36171 104
imp 36160 36172
all 36173
all 36174
imp 2484 36175
all 36176
= 563 219
imp 36178 89
all 36179
imp 36180 89
+ 224 127
= 17 36182
imp 36183 89
all 36184
imp 36185 89
imp 36186 89
imp 36181 36187
imp 36188 89
imp 36189 89
imp 328 36190
imp 36191 89
imp 36192 89
imp 232 36193
imp 36194 89
imp 36195 89
all 36196
imp 36197 89
imp 36198 89
all 36199
imp 36200 89
imp 354 104
imp 36201 36202
all 36203
all 36204
ind 2484
imp 35494 721
spec 723 17 4717
spec 36207 1 36208
mp 354 36209 4717
subst 2101 1 51 36210 8369
spec 36207 5 36208
mp 36201 36212 4717
subst 1569 51 1 36211 36213
intro 36214
intro 36215
gen 36216
gen 36217
mp 36205 36206 36218
imp 2554 2640
imp 36220 89
imp 36221 89
imp 232 36222
imp 36223 89
imp 36224 89
all 36225
imp 36226 89
imp 36227 89
all 36228
imp 36229 89
= 17 8568
imp 36231 89
imp 36230 36232
imp 36233 89
imp 36234 89
all 36235
imp 32516 527
all 36237
all 36238
= 330 32524
imp 36240 89
all 36241
imp 36242 89
+ 32529 112
= 17 36244
imp 36245 89
all 36246
imp 36247 89
imp 36248 89
imp 36243 36249
imp 36250 89
imp 36251 89
imp 36239 36252
imp 36253 89
imp 36254 89
imp 232 36255
imp 36256 89
imp 36257 89
all 36258
imp 36259 89
imp 36260 89
all 36261
imp 36262 89
imp 34863 20783
imp 36264 89
imp 36265 89
imp 232 36266
imp 36267 89
imp 36268 89
all 36269
imp 36270 89
imp 36271 89
all 36272
imp 36273 89
imp 36274 35623
imp 36275 89
imp 36276 89
all 36277
imp 36278 89
imp 36263 36279
imp 752 2624
all 36281
all 36282
imp 36283 772
imp 36284 89
imp 36285 89
imp 232 36286
imp 36287 89
imp 36288 89
all 36289
imp 36290 89
imp 36291 89
all 36292
imp 36293 89
imp 510 32977
all 36295
all 36296
imp 36297 547
imp 36298 89
imp 36299 89
imp 232 36300
imp 36301 89
imp 36302 89
all 36303
imp 36304 89
imp 36305 89
all 36306
imp 36307 89
imp 36308 35664
imp 36309 89
imp 36310 89
all 36311
imp 36312 89
imp 36294 36313
all 36314
spec 808 112 4717
spec 36315 17 36316
spec 36280 5 36317
mp 36160 36318 4717
= 17 31608
imp 36320 89
imp 36274 36321
imp 36322 89
imp 36323 89
all 36324
= 563 32524
imp 36326 89
all 36327
imp 36328 89
+ 32529 127
= 17 36330
imp 36331 89
all 36332
imp 36333 89
imp 36334 89
imp 36329 36335
imp 36336 89
imp 36337 89
imp 36239 36338
imp 36339 89
imp 36340 89
imp 232 36341
imp 36342 89
imp 36343 89
all 36344
imp 36345 89
imp 36346 89
all 36347
imp 36348 89
imp 32599 2624
all 36350
all 36351
imp 36352 32619
imp 36353 89
imp 36354 89
imp 232 36355
imp 36356 89
imp 36357 89
all 36358
imp 36359 89
imp 36360 89
all 36361
imp 36362 89
imp 34897 32567
imp 36364 89
imp 36365 89
imp 232 36366
imp 36367 89
imp 36368 89
all 36369
imp 36370 89
imp 36371 89
all 36372
imp 36373 89
imp 36374 35664
imp 36375 89
imp 36376 89
all 36377
imp 36378 89
imp 36363 36379
spec 35694 112 35695
spec 36380 5 36381
mp 36349 36382 4717
* 17 395
= 36384 1
mp 36320 4717 4717
intro 36386
intro 36387
mp 36322 4717 36388
intro 36389
dne 36390
subst 1387 17 31608 36391 25597
= 36384 31660
imp 34863 33520
imp 36394 89
imp 36395 89
imp 232 36396
imp 36397 89
imp 36398 89
all 36399
imp 36400 89
imp 36401 89
all 36402
imp 36403 89
= 2059 20694
imp 36405 89
all 36406
imp 36407 89
+ 20699 252
= 17 36409
imp 36410 89
all 36411
imp 36412 89
imp 36413 89
imp 36408 36414
imp 36415 89
imp 36416 89
imp 34897 36417
imp 36418 89
imp 36419 89
imp 232 36420
imp 36421 89
imp 36422 89
all 36423
imp 36424 89
imp 36425 89
all 36426
imp 36427 89
imp 36374 1569
imp 36428 36429
imp 35280 104
imp 34943 36431
all 36432
spec 36433 5 4717
spec 36430 1 36434
= 112 253
imp 36436 89
imp 36404 36437
mp 36404 4717 4717
intro 36439
intro 36440
mp 36438 4717 36441
intro 36442
dne 36443
mp 36404 36435 36444
mp 36274 4717 4717
intro 36446
intro 36447
mp 36322 4717 36448
intro 36449
dne 36450
mp 36274 36445 36451
refl 253
law 36453
subst 36393 5 1 36452 36454
subst 36385 31608 17 36392 36455
mp 36436 4717 4717
intro 36457
intro 36458
mp 36438 4717 36459
intro 36460
dne 36461
subst 4781 253 17 36456 36462
mp 27491 4717 36463
intro 36464
gen 36465
mp 36325 36383 36466
intro 36467
dne 36468
mp 37 4717 36469
intro 36470
gen 36471
mp 36236 36319 36472
intro 36473
dne 36474
intro 36475
intro 36476
gen 36477
gen 36478
intro 36479
gen 36480
mp 36177 36219 36481
gen 36482
mp 2486 36133 36483
intro 36484
all 2909
imp 36486 89
= 113 148
imp 36488 89
all 36489
imp 36490 89
= 128 146
imp 36492 89
all 36493
imp 36494 89
imp 33709 1117
imp 36495 36496
spec 32893 70 32894
spec 36497 5 36498
= 128 1562
imp 36500 89
all 36501
imp 36502 89
imp 308 36503
spec 903 17 4717
spec 36504 1 36505
spec 8423 1 8424
mp 97 36507 26818
subst 191 0 1 4717 8429
mp 191 4717 36509
intro 36510
mp 8421 36508 36511
mp 308 36506 36512
mp 36491 36499 36513
= 148 1
imp 36515 33709
spec 110 70 4717
spec 36516 5 36517
mp 2449 36518 4717
mp 36487 36514 36519
intro 36520
= 148 882
refl 70
law 36523
subst 36522 1 0 4717 36524
subst 36515 20879 0 20921 36525
= 1 148
subst 36527 70 5 4717 36524
subst 1569 70 0 36526 36528
mp 393 4717 36529
intro 36530
mp 192 36521 36531
mp 117 4717 36532
intro 36533
gen 36534
mp 2451 4717 36535
intro 36536
dne 36537
intro 36538
intro 36539
gen 36540
gen 36541
mp 2456 36485 36542
intro 36543
imp 1616 5449
= 25492 51
imp 36546 89
all 36547
imp 36548 89
imp 36549 89
imp 2797 36550
imp 36551 89
imp 1622 36552
imp 36553 89
imp 36545 36554
imp 36555 89
imp 1616 1485
= 1645 51
imp 36558 89
all 36559
imp 36560 89
imp 36561 89
imp 1644 36562
imp 36563 89
imp 1622 36564
imp 36565 89
imp 36557 36566
imp 36567 89
imp 2446 104
imp 36568 36569
all 36570
imp 505 1485
= 1583 51
imp 36573 89
all 36574
imp 36575 89
imp 36576 89
imp 1201 36577
imp 36578 89
imp 499 36579
imp 36580 89
imp 36572 36581
imp 36582 89
imp 505 721
= 1389 51
imp 36585 89
all 36586
imp 36587 89
imp 36588 89
imp 1000 36589
imp 36590 89
imp 499 36591
imp 36592 89
imp 36584 36593
imp 36594 89
imp 36595 104
imp 36583 36596
all 36597
all 36598
spec 1599 51 4717
spec 36599 216 36600
spec 36571 1 36601
spec 36570 51 36602
mp 2446 36603 4717
* 216 0
+ 36605 51
= 36606 51
imp 36607 89
imp 2797 36608
imp 36609 89
+ 36605 1
= 36611 51
imp 36612 89
imp 1859 36613
imp 36614 89
imp 36615 2446
= 25493 51
imp 36617 89
imp 1859 36618
imp 36619 89
imp 36620 2446
all 36621
= 1343 51
imp 36623 89
imp 1000 36624
imp 36625 89
imp 36626 36595
all 36627
all 36628
spec 1404 51 4717
spec 36629 216 36630
spec 36622 0 36631
spec 36616 51 36632
= 217 6
imp 36634 89
all 36635
imp 36636 89
imp 308 36637
spec 175 51 4717
spec 36638 51 36639
spec 92 51 4717
mp 24502 36640 36641
mp 2797 4717 36642
= 36606 1
+ 0 51
spec 3 51 4717
= 36606 27281
= 36605 1
* 26887 0
mul0 26887
law 36650
* 1 0
= 36605 36652
refl 36605
law 36654
subst 36653 216 26887 26936 36655
subst 36648 36649 0 36651 36656
refl 36606
law 36658
subst 36647 36605 0 36657 36659
subst 36644 36645 51 36646 36660
mp 36607 36643 36661
intro 36662
mp 36610 36633 36663
mp 36556 36604 36664
intro 36665
gen 36666
mp 2448 36544 36667
intro 36668
imp 21959 1526
imp 36670 89
imp 36671 89
imp 1445 1663
imp 36673 89
imp 36674 89
imp 36675 89
imp 1521 36676
imp 36672 36677
imp 721 36678
imp 22005 36679
imp 21989 36680
imp 1462 36681
imp 21972 36682
imp 1434 36683
imp 1429 36684
imp 21955 36685
imp 8851 1663
imp 36687 89
imp 36688 89
imp 21959 1522
imp 36690 89
imp 36691 89
imp 1449 1877
imp 36693 89
imp 36694 89
imp 36695 89
imp 36692 36696
imp 36689 36697
imp 721 36698
imp 22074 36699
imp 22058 36700
imp 21972 36701
imp 22041 36702
imp 1429 36703
imp 21955 36704
imp 22024 36705
all 36706
imp 9284 1518
imp 36708 89
imp 36709 89
imp 8851 1522
imp 36711 89
imp 36712 89
imp 21959 6069
imp 36714 89
imp 36715 89
imp 36716 89
imp 36713 36717
imp 36710 36718
imp 721 36719
imp 22157 36720
imp 22141 36721
imp 22124 36722
imp 22111 36723
imp 21955 36724
imp 22024 36725
imp 22094 36726
all 36727
all 36728
imp 9284 1522
imp 36730 89
imp 36731 89
imp 8851 1526
imp 36733 89
imp 36734 89
imp 36735 89
imp 36732 36736
imp 8858 36737
imp 721 36738
imp 22244 36739
imp 22228 36740
imp 22211 36741
imp 22194 36742
imp 22024 36743
imp 22094 36744
imp 22178 36745
all 36746
all 36747
all 36748
imp 9280 1518
imp 36750 89
imp 36751 89
imp 8855 1522
imp 36753 89
imp 36754 89
imp 36755 1530
imp 36752 36756
imp 721 36757
imp 1517 36758
imp 22313 36759
imp 22296 36760
imp 22283 36761
imp 1439 36762
imp 22178 36763
imp 22267 36764
all 36765
all 36766
all 36767
all 36768
imp 8859 1518
imp 36770 89
imp 36771 89
imp 36772 1531
imp 721 36773
imp 1517 36774
imp 22365 36775
imp 1482 36776
imp 22348 36777
imp 1439 36778
imp 1434 36779
imp 22335 36780
all 36781
all 36782
all 36783
all 36784
all 36785
spec 1546 395 4717
spec 36786 252 36787
spec 36769 127 36788
spec 36749 112 36789
spec 36729 17 36790
spec 36707 5 36791
spec 36686 1 36792
mp 1429 36793 22412
mp 1434 36794 22438
mp 1439 36795 22460
mp 1462 36796 23165
mp 1482 36797 23622
mp 1500 36798 24026
mp 1517 36799 24425
imp 7863 721
imp 24197 36801
imp 7464 36802
imp 24442 2114
imp 9443 36804
all 36805
spec 2118 2159 4717
spec 36806 309 36807
spec 36803 1 36808
mp 2158 36809 4717
mp 2278 36810 4717
mp 2391 36811 4717
mp 721 36800 36812
intro 36813
intro 36814
intro 36815
intro 36816
intro 36817
intro 36818
intro 36819
intro 36820
intro 36821
intro 36822
intro 36823
intro 36824
intro 36825
intro 36826
intro 36827
intro 36828
intro 36829
intro 36830
intro 36831
intro 36832
gen 36833
gen 36834
gen 36835
gen 36836
gen 36837
gen 36838
gen 36839
gen 36840
gen 36841
gen 36842
gen 36843
gen 36844
gen 36845
gen 36846
gen 36847
gen 36848
gen 36849
gen 36850
gen 36851
gen 36852
gen 36853
gen 36854
gen 36855
mp 2434 36669 36856
intro 36857
mp 1695 4717 4717
intro 36859
intro 36860
mp 1697 4717 36861
intro 36862
dne 36863
mp 1692 4717 4717
intro 36865
intro 36866
mp 1694 36864 36867
intro 36868
dne 36869
mp 1668 4717 4717
intro 36871
intro 36872
mp 1691 36870 36873
intro 36874
dne 36875
mp 1663 36876 4717
mp 1526 36877 4717
mp 505 36878 4717
mp 393 36879 4717
mp 1664 4717 36880
intro 36881
= 31852 511
subst 1387 17 0 4717 25597
* 309 0
= 36885 1
subst 4054 400 0 4717 8450
mul0 395
law 36888
subst 36886 0 400 36887 36889
subst 36883 0 17 36884 36890
mp 1662 4717 4717
intro 36892
intro 36893
mp 1694 36864 36894
intro 36895
dne 36896
mp 1442 36897 4717
subst 104 1660 400 36891 36898
mp 1664 4717 36899
intro 36900
mp 1526 36882 36901
intro 36902
dne 36903
mp 1664 4717 36904
intro 36905
* 400 1
= 36907 511
subst 1406 5 0 4717 28429
* 400 0
= 36910 1
mul0 309
law 36912
subst 36911 0 400 36887 36913
subst 36908 0 5 36909 36914
mp 1659 4717 4717
intro 36916
intro 36917
mp 1697 4717 36918
intro 36919
dne 36920
mp 1463 36921 4717
subst 104 1657 400 36915 36922
mp 1664 4717 36923
intro 36924
mp 1663 36906 36925
intro 36926
dne 36927
intro 36928
intro 36929
mp 1666 4717 36930
mp 1689 4717 4717
intro 36932
intro 36933
mp 1691 36870 36934
intro 36935
dne 36936
mp 1673 4717 4717
intro 36938
intro 36939
mp 1688 36937 36940
intro 36941
dne 36942
mp 1663 36943 4717
mp 1526 36944 4717
mp 505 36945 4717
mp 1485 36946 4717
mp 1669 4717 36947
intro 36948
= 1645 0
imp 36950 89
all 36951
imp 36952 89
imp 36953 89
imp 1644 36954
imp 36955 89
imp 1622 36956
imp 36957 89
imp 25615 36958
imp 36959 89
spec 5298 5 5299
imp 1616 1569
= 1628 5
imp 36963 89
all 36964
imp 36965 89
imp 36966 89
imp 1626 36967
imp 36968 89
imp 1622 36969
imp 36970 89
imp 36962 36971
imp 36972 89
subst 36973 112 0 4717 4717
mp 36960 36961 36974
subst 1406 5 0 36975 28429
subst 3400 5 51 4717 36976
mp 24498 24507 36977
intro 36978
dne 36979
mp 1669 4717 36980
intro 36981
mp 1526 36949 36982
intro 36983
dne 36984
mp 1669 4717 36985
intro 36986
= 36907 400
subst 1406 5 51 4717 28429
spec 53 309 4717
subst 36988 51 5 36989 36990
subst 104 1657 309 36991 36922
mp 1669 4717 36992
intro 36993
mp 1663 36987 36994
intro 36995
dne 36996
intro 36997
intro 36998
mp 1671 4717 36999
mp 1686 4717 4717
intro 37001
intro 37002
mp 1688 36937 37003
intro 37004
dne 37005
mp 1678 4717 4717
intro 37007
intro 37008
mp 1685 37006 37009
intro 37010
dne 37011
mp 1663 37012 4717
mp 1526 37013 4717
mp 1467 37014 4717
mp 393 37015 4717
mp 1674 4717 37016
intro 37017
= 31852 309
subst 1387 17 51 4717 25597
spec 53 395 4717
subst 37019 51 17 37020 37021
subst 104 1660 395 37022 36898
mp 1674 4717 37023
intro 37024
mp 1526 37018 37025
intro 37026
dne 37027
mp 1674 4717 37028
intro 37029
= 1628 0
imp 37031 89
all 37032
imp 37033 89
imp 37034 89
imp 1626 37035
imp 37036 89
imp 1622 37037
imp 37038 89
imp 26953 37039
imp 37040 89
spec 5298 17 5299
imp 1616 3227
= 2342 5
imp 37044 89
all 37045
imp 37046 89
imp 37047 89
imp 2341 37048
imp 37049 89
imp 1622 37050
imp 37051 89
imp 37043 37052
imp 37053 89
subst 37054 127 0 4717 4717
mp 37041 37042 37055
subst 1387 17 0 37056 25597
subst 3400 17 51 4717 37057
mp 24498 24507 37058
intro 37059
dne 37060
mp 1674 4717 37061
intro 37062
mp 1663 37030 37063
intro 37064
dne 37065
intro 37066
intro 37067
mp 1676 4717 37068
mp 1683 4717 4717
intro 37070
intro 37071
mp 1685 37006 37072
intro 37073
dne 37074
mp 1663 37075 4717
mp 1526 37076 4717
mp 1467 37077 4717
mp 1485 37078 4717
mp 1679 4717 37079
intro 37080
mp 1679 4717 36980
intro 37082
mp 1526 37081 37083
intro 37084
dne 37085
mp 1679 4717 37086
intro 37087
mp 1679 4717 37061
intro 37089
mp 1663 37088 37090
intro 37091
dne 37092
intro 37093
intro 37094
mp 1681 37069 37095
intro 37096
mp 1701 37000 37097
intro 37098
mp 1704 36931 37099
intro 37100
intro 37101
intro 37102
intro 37103
intro 37104
gen 37105
gen 37106
gen 37107
gen 37108
gen 37109
gen 37110
gen 37111
gen 37112
gen 37113
mp 1720 36858 37114
intro 37115
+ 70 0
= 37117 0
imp 37118 89
all 37119
imp 37120 89
imp 37121 89
imp 387 37122
imp 37123 89
imp 387 37124
imp 37125 89
imp 28839 37126
imp 37127 89
= 1583 0
imp 37129 89
all 37130
imp 37131 89
imp 37132 89
imp 1201 37133
imp 37134 89
imp 499 37135
imp 37136 89
imp 506 37137
imp 37138 89
= 1389 0
imp 37140 89
all 37141
imp 37142 89
imp 37143 89
imp 1000 37144
imp 37145 89
imp 499 37146
imp 37147 89
imp 2880 37148
imp 37149 89
imp 37150 104
imp 37139 37151
= 34334 0
imp 37153 89
all 37154
imp 37155 89
imp 37156 89
imp 33987 37157
imp 37158 89
imp 945 37159
imp 37160 89
imp 2896 37161
imp 37162 89
= 34214 0
imp 37164 89
all 37165
imp 37166 89
imp 37167 89
imp 1360 37168
imp 37169 89
imp 945 37170
imp 37171 89
imp 5324 37172
imp 37173 89
imp 37174 104
imp 37163 37175
all 37176
all 37152
all 37178
spec 1599 0 4717
spec 37179 5 37180
spec 37177 1 37181
spec 37152 0 37182
mp 1611 37183 4717
spec 37119 0 4717
mp 28890 37185 28907
intro 37186
mp 37121 28895 37187
intro 37188
intro 37189
mp 37125 28887 37190
intro 37191
mp 37128 37184 37192
intro 37193
gen 37194
gen 37195
mp 1614 37116 37196
intro 37197
= 330 127
imp 37199 89
all 37200
imp 37201 89
imp 37202 1585
imp 37203 89
imp 27491 89
imp 104 37205
+ 1562 112
= 37207 252
imp 37208 89
imp 3990 37209
imp 37210 89
+ 20729 127
= 37212 395
imp 37213 89
imp 4217 37214
imp 37215 89
imp 4781 89
imp 37 37217
imp 37218 89
imp 31204 37219
imp 37216 37220
+ 25439 252
= 37222 309
imp 37223 89
imp 4299 37224
imp 37225 89
imp 14983 89
imp 1568 37227
imp 37228 89
imp 32258 37229
imp 37226 37230
all 37231
+ 1815 17
= 37233 400
imp 37234 89
imp 32269 37235
imp 37236 89
imp 32278 34351
imp 37237 37238
all 37239
all 37240
spec 32301 5 32317
spec 37241 112 37242
spec 37232 1 37243
spec 37221 17 37244
mp 37211 37245 4717
mp 34343 37246 4717
mp 37206 37247 32326
intro 37248
dne 37249
intro 37250
mp 34343 37251 34368
mp 27491 4717 37252
intro 37253
gen 37254
mp 34337 4717 37255
intro 37256
dne 37257
intro 37258
mp 34338 37259 34382
intro 37260
mp 33987 37261 34390
intro 37262
mp 945 34402 8487
mp 34341 37263 37264
intro 37265
mp 37202 4717 4717
mp 1584 37267 4717
intro 37268
mp 37204 37266 37269
mp 37 4717 37270
intro 37271
gen 37272
mp 1586 4717 37273
intro 37274
dne 37275
intro 37276
mp 1587 4717 4717
intro 37278
intro 37279
mp 1589 4717 37280
intro 37281
dne 37282
mp 1587 37277 37283
intro 37284
mp 1201 4717 4717
intro 37286
intro 37287
mp 1589 4717 37288
intro 37289
dne 37290
mp 1201 37285 37291
intro 37292
mp 1591 4717 4717
intro 37294
intro 37295
mp 1593 4717 37296
intro 37297
dne 37298
mp 499 37299 8433
mp 1590 37293 37300
mp 104 4717 37301
intro 37302
subst 2101 1 112 34303 8369
mp 1582 4717 4717
intro 37305
intro 37306
mp 1593 4717 37307
intro 37308
dne 37309
mp 505 37310 4717
subst 1569 112 1 37304 37311
mp 104 4717 37312
intro 37313
mp 1518 37303 37314
intro 37315
dne 37316
intro 37317
intro 37318
gen 37319
gen 37320
gen 37321
gen 37322
mp 1600 37198 37323
intro 37324
= 252 193
imp 37326 89
all 37327
spec 923 127 4717
= 304 329
imp 37330 89
all 37331
imp 37332 89
= 304 420
imp 37334 89
all 37335
imp 37336 89
imp 2684 308
imp 37337 37338
spec 33629 168 33630
spec 37339 127 37340
imp 97 483
spec 175 0 4717
spec 37342 17 37343
mp 8420 37344 8426
mp 37333 37341 37345
intro 34366
intro 37347
mp 1556 4717 37348
intro 37349
dne 37350
mp 1551 37346 37351
mp 2593 37329 37352
= 127 17
imp 1568 89
imp 37354 37355
imp 37356 89
= 563 6
imp 37358 89
all 37359
imp 37360 89
* 193 127
+ 37362 112
= 37363 395
imp 37364 89
imp 37361 37365
imp 37366 89
* 193 17
+ 37368 5
= 37369 395
imp 37370 89
imp 173 37371
imp 37372 89
= 1435 112
imp 37374 89
all 37375
imp 37376 89
spec 24601 17 24602
= 330 168
imp 37379 89
all 37380
imp 37381 89
* 6 112
+ 37383 17
= 37384 309
+ 58 127
= 37386 309
imp 37387 562
imp 37385 37388
imp 37382 37389
= 563 329
imp 37391 89
all 37392
imp 37393 89
* 168 5
+ 37395 112
= 37396 400
* 168 1
+ 37398 252
= 37399 400
imp 37400 204
imp 37397 37401
imp 37394 37402
all 37403
= 2059 420
imp 37405 89
all 37406
imp 37407 89
+ 33323 127
= 37409 511
= 617 511
imp 37411 204
imp 37410 37412
imp 37408 37413
all 37414
all 37415
= 598 1747
= 601 1747
imp 37418 204
imp 37417 37419
imp 597 37420
all 37421
all 37422
all 37423
= 598 2203
= 601 2203
imp 37426 204
imp 37425 37427
imp 597 37428
all 37429
all 37430
all 37431
all 37432
spec 610 395 4717
spec 37433 1 37434
spec 37424 5 37435
spec 37416 112 37436
spec 37404 17 37437
spec 37390 127 37438
mp 173 37439 4717
mp 37370 37440 4717
mp 37364 37441 4717
mp 37377 37378 37442
= 2059 168
imp 37444 89
all 37445
imp 37446 89
* 6 252
+ 37448 127
= 37449 309
+ 58 17
= 37451 309
imp 37452 24599
imp 37450 37453
imp 37447 37454
= 2301 329
imp 37456 89
all 37457
imp 37458 89
+ 37395 252
= 37460 400
+ 37398 112
= 37462 400
imp 37463 204
imp 37461 37464
imp 37459 37465
all 37466
= 2282 420
imp 37468 89
all 37469
imp 37470 89
+ 33323 395
= 37472 511
imp 37473 37412
imp 37471 37474
all 37475
all 37476
spec 37424 112 37435
spec 37477 5 37478
spec 37467 127 37479
spec 37455 17 37480
mp 37361 37481 4717
mp 37364 37482 4717
mp 37370 37483 4717
mp 32838 37443 37484
mp 37354 4717 37485
+ 37362 5
= 37363 37487
= 27671 42
imp 37489 37354
= 20918 13
imp 37491 32259
all 37492
spec 46 112 4717
spec 37493 5 37494
spec 37490 37362 37495
= 37449 1
= 37384 37451
subst 1679 127 17 37485 24631
refl 37369
law 37500
subst 37498 17 127 37499 37501
= 1 37384
subst 37503 37369 395 4717 37501
subst 8188 37369 37487 37502 37504
subst 37497 395 37487 37505 4717
mp 37488 37496 37506
mp 1568 37486 37507
intro 37508
intro 37509
mp 37370 4717 4717
intro 37511
intro 37512
mp 37372 4717 37513
intro 37514
dne 37515
mp 37370 37510 37516
intro 37517
mp 173 4717 4717
intro 37519
intro 37520
mp 37372 4717 37521
intro 37522
dne 37523
mp 173 37518 37524
intro 37525
+ 798 17
= 37527 309
imp 37528 89
imp 3839 37529
imp 37530 89
subst 37531 252 193 4717 4717
mp 37373 37526 37532
intro 37533
mp 37364 4717 4717
intro 37535
intro 37536
mp 37366 4717 37537
intro 37538
dne 37539
mp 37364 37534 37540
intro 37541
mp 37361 4717 4717
intro 37543
intro 37544
mp 37366 4717 37545
intro 37546
dne 37547
mp 37361 37542 37548
intro 37549
+ 31608 127
= 37551 309
imp 37552 89
imp 5414 37553
imp 37554 89
subst 37555 252 193 4717 4717
mp 37367 37550 37556
mp 37357 4717 37557
intro 37558
gen 37559
mp 37328 37353 37560
intro 37561
dne 37562
intro 37563
intro 37564
gen 37565
gen 37566
gen 37567
gen 37568
gen 37569
gen 37570
mp 1580 37325 37571
intro 37572
mp 1449 4717 4717
mp 505 37574 4717
intro 37575
mp 1520 4717 37576
intro 37577
intro 37578
intro 37579
intro 37580
mp 721 37581 24527
intro 37582
mp 393 37583 24549
intro 37584
mp 505 37585 24571
intro 37586
mp 1442 37587 24593
intro 37588
mp 1466 37589 24618
mp 1532 4717 37590
intro 37591
intro 24511
intro 37593
intro 37594
mp 191 37595 24646
intro 37596
mp 1485 37597 24656
intro 37598
mp 1467 37599 24666
intro 37600
mp 1442 37601 24593
mp 1532 4717 37602
intro 37603
mp 1663 37592 37604
intro 37605
dne 37606
intro 37607
mp 1445 37608 24699
mp 1532 4717 37609
intro 37610
mp 191 37595 24726
intro 37612
mp 393 37613 24549
intro 37614
mp 1467 37615 24738
intro 37616
mp 1446 37617 24748
intro 37618
mp 1466 37619 24618
mp 1532 4717 37620
intro 37621
mp 721 37581 24761
intro 37623
mp 1485 37624 24656
intro 37625
mp 505 37626 24773
intro 37627
mp 1446 37628 24748
mp 1532 4717 37629
intro 37630
mp 1663 37622 37631
intro 37632
dne 37633
mp 1532 4717 37634
intro 37635
mp 1877 37611 37636
intro 37637
dne 37638
intro 37639
mp 1449 37640 24810
mp 1532 4717 37641
intro 37642
mp 1485 37613 24831
intro 37644
mp 505 37645 24571
intro 37646
mp 1446 37647 24843
intro 37648
mp 1466 37649 24618
mp 1532 4717 37650
intro 37651
mp 1445 4717 4717
mp 393 37653 4717
intro 37654
mp 1524 4717 37655
intro 37656
intro 37657
intro 37658
intro 37659
mp 721 37660 24761
intro 37661
mp 393 37662 24856
intro 37663
mp 1467 37664 24666
intro 37665
mp 1446 37666 24843
mp 1532 4717 37667
intro 37668
mp 1663 37652 37669
intro 37670
dne 37671
intro 37672
mp 1445 37673 24699
mp 1532 4717 37674
intro 37675
mp 1466 4717 4717
mp 1442 37677 4717
intro 37678
mp 1528 4717 37679
intro 37680
intro 37681
intro 37682
intro 37683
mp 721 37684 24527
intro 37685
mp 1485 37686 24831
intro 37687
mp 1467 37688 24738
intro 37689
mp 1442 37690 24882
intro 37691
mp 1466 37692 24618
mp 1532 4717 37693
intro 37694
mp 393 37597 24856
intro 37696
mp 505 37697 24773
intro 37698
mp 1442 37699 24882
mp 1532 4717 37700
intro 37701
mp 1663 37695 37702
intro 37703
dne 37704
mp 1532 4717 37705
intro 37706
mp 1877 37676 37707
intro 37708
dne 37709
mp 1532 4717 37710
intro 37711
mp 6069 37643 37712
intro 37713
dne 37714
intro 37715
intro 37716
intro 37717
intro 37718
intro 37719
intro 37720
intro 37721
intro 37722
gen 37723
gen 37724
gen 37725
gen 37726
gen 37727
gen 37728
gen 37729
mp 1547 37573 37730
intro 37731
imp 27481 89
all 37733
imp 37734 89
imp 308 37735
spec 1355 5 4717
spec 37736 1 37737
mp 308 37738 36512
imp 34194 89
imp 34225 89
all 37741
imp 37742 89
spec 37741 1 4717
imp 1365 34225
imp 1567 34250
all 37746
imp 25207 25657
all 37748
all 37749
spec 1404 112 4717
spec 37750 17 37751
spec 37747 5 37752
spec 37745 1 37753
mp 1347 37754 4717
mp 1400 37744 37755
intro 37756
mp 37743 4717 37757
intro 37758
gen 37759
mp 1349 4717 37760
intro 37761
dne 37762
mp 37740 4717 37763
intro 37764
gen 37765
mp 1352 37739 37766
intro 37767
dne 37768
mp 1422 4717 37769
intro 37770
= 5 5
imp 191 37772
+ 59 17
= 37774 17
imp 37775 89
all 37776
imp 37777 89
imp 37778 89
imp 186 37779
imp 37780 89
imp 308 37781
imp 37782 89
imp 37773 37783
imp 37784 89
spec 1420 5 4717
intro 28429
mp 37773 4717 37787
mp 308 34989 4717
mp 3400 37789 24508
intro 37790
dne 37791
intro 37792
mp 37782 37788 37793
intro 37794
mp 37785 37786 37795
intro 37796
mp 1422 4717 37797
intro 37798
mp 192 37771 37799
intro 37800
dne 37801
gen 37802
gen 37803
mp 1424 37732 37804
intro 37805
spec 24503 17 24504
imp 186 308
imp 1259 37808
spec 33629 193 33630
spec 37809 17 37810
spec 37342 1 37343
mp 97 37812 26818
mp 483 37811 37813
mp 1000 37814 34071
mp 499 37807 37815
mp 8415 37816 36884
intro 37817
dne 37818
intro 37819
mp 1388 4717 37820
mp 1000 4717 34071
spec 1391 5 4717
mp 1344 37823 34063
intro 37824
mp 1393 37822 37825
intro 37826
intro 37827
mp 1397 37821 37828
intro 37829
intro 37830
gen 37831
gen 37832
gen 37833
gen 37834
mp 1405 37806 37835
intro 37836
imp 2889 89
all 37838
imp 37839 89
imp 33765 89
all 37841
imp 37842 89
spec 37841 5 4717
imp 1365 3045
imp 1567 34238
all 37846
imp 25207 4828
all 37848
all 37849
spec 1376 112 4717
spec 37850 17 37851
spec 37847 5 37852
spec 37845 1 37853
mp 1347 37854 4717
mp 1372 37844 37855
intro 37856
mp 37843 4717 37857
intro 37858
gen 37859
mp 1349 4717 37860
intro 37861
dne 37862
mp 37840 4717 37863
intro 37864
gen 37865
mp 1352 37739 37866
intro 37867
dne 37868
mp 1384 4717 37869
intro 37870
+ 28888 1
= 37872 17
imp 37873 89
imp 292 37874
imp 37875 89
imp 37876 89
all 37877
imp 37878 89
imp 308 37879
imp 37880 89
imp 299 37881
imp 37882 89
spec 1382 0 4717
mp 299 4717 28886
mp 37880 37885 37793
intro 37886
mp 37883 37884 37887
intro 37888
mp 1384 4717 37889
intro 37890
mp 192 37871 37891
intro 37892
dne 37893
gen 37894
gen 37895
mp 1386 37837 37896
intro 37897
mp 506 4717 37820
spec 1366 1 4717
mp 1347 37900 4717
intro 37901
intro 37902
mp 1369 37899 37903
intro 37904
intro 37905
gen 37906
gen 37907
gen 37908
gen 37909
mp 1377 37898 37910
intro 37911
spec 923 1 4717
mp 308 37913 4717
imp 2885 89
all 37915
imp 37916 89
imp 25197 89
all 37918
imp 37919 89
subst 1406 5 193 4717 28429
+ 37398 5
= 37922 127
imp 37923 89
all 37924
imp 37925 89
imp 37926 89
imp 27427 37927
imp 37928 89
imp 37929 89
all 37930
spec 735 1 4717
spec 734 17 37932
= 7 420
imp 37934 89
all 37935
imp 37936 89
+ 33323 1
= 37938 252
imp 37939 89
imp 37937 37940
imp 37941 89
imp 37942 89
all 37943
imp 37944 89
imp 37945 89
all 37946
imp 37947 89
= 7 531
imp 37949 89
all 37950
imp 37951 89
+ 421 1
= 37953 395
imp 37954 89
imp 37952 37955
imp 37956 89
imp 37957 89
all 37958
imp 37959 89
imp 37960 89
all 37961
imp 37962 89
spec 37961 1 4717
imp 615 37924
imp 37965 89
spec 37943 5 4717
mp 615 4717 4717
mp 37923 37968 4717
intro 37969
mp 37966 37967 37970
intro 37971
mp 37945 37964 37972
intro 37973
mp 37963 4717 37974
intro 37975
gen 37976
mp 37925 4717 37977
intro 37978
dne 37979
intro 37980
mp 37926 4717 4717
intro 37982
intro 37983
mp 37928 4717 37984
intro 37985
dne 37986
mp 37926 37981 37987
intro 37988
mp 27427 4717 4717
intro 37990
intro 37991
mp 37928 4717 37992
intro 37993
dne 37994
mp 27427 37989 37995
intro 37996
mp 37929 37997 4717
mp 37948 4717 37998
intro 37999
gen 38000
mp 37931 37933 38001
intro 38002
dne 38003
subst 37920 193 5 37921 38004
mp 37917 4717 38005
intro 38006
gen 38007
mp 196 37914 38008
intro 38009
dne 38010
intro 38011
gen 38012
gen 38013
mp 1356 37912 38014
intro 38015
imp 783 89
all 38017
imp 38018 89
imp 1340 38019
all 38020
imp 720 89
all 38022
imp 38023 89
ind 1340
spec 38022 51 4717
mp 287 38026 29089
intro 38027
mp 38024 38025 38028
imp 36171 89
all 38030
imp 38031 89
spec 38030 26919 4717
s 32002
+ 38034 1
= 38035 35637
imp 38036 89
all 38037
imp 38038 89
+ 35642 32002
= 17 38040
imp 38041 89
all 38042
imp 38043 89
imp 38044 89
imp 38039 38045
imp 38046 89
imp 38047 89
imp 36136 38048
imp 38049 89
imp 38050 89
imp 232 38051
imp 38052 89
imp 38053 89
all 38054
imp 38055 89
imp 38056 89
all 38057
imp 38058 89
imp 797 38059
* 112 309
s 38061
+ 38062 1
= 38063 758
imp 38064 89
all 38065
imp 38066 89
+ 763 38061
= 17 38068
imp 38069 89
all 38070
imp 38071 89
imp 38072 89
imp 38067 38073
imp 38074 89
imp 38075 89
imp 35428 38076
imp 38077 89
imp 38078 89
imp 232 38079
imp 38080 89
imp 38081 89
all 38082
imp 38083 89
imp 38084 89
all 38085
imp 38086 89
imp 2500 38087
all 38088
spec 1248 17 4717
spec 38089 5 38090
spec 38060 1 38091
mp 831 38092 4717
mp 1245 38033 38093
intro 38094
mp 38032 4717 38095
intro 38096
gen 38097
mp 1339 4717 38098
intro 38099
dne 38100
intro 38101
gen 38102
mp 38021 38029 38103
gen 38104
mp 1342 38016 38105
intro 38106
imp 296 89
spec 198 1 4717
mp 192 38109 4717
imp 503 191
imp 2500 571
imp 38112 89
imp 38113 89
all 38114
imp 38115 89
imp 499 38116
imp 495 38117
imp 38118 89
imp 2880 38119
imp 38120 89
imp 38121 89
imp 38111 38122
imp 38123 89
imp 38124 89
all 38125
imp 38126 89
imp 1439 191
imp 399 2624
all 38129
all 38130
imp 38131 436
imp 38132 89
imp 38133 89
imp 232 38134
imp 38135 89
imp 38136 89
all 38137
imp 38138 89
imp 38139 89
all 38140
imp 38141 89
= 330 691
imp 38143 89
all 38144
imp 38145 89
imp 38146 89
imp 451 38147
imp 38148 89
imp 38149 89
imp 38142 38150
imp 38151 89
imp 38152 89
all 38153
imp 38154 89
imp 387 38155
imp 2606 38156
imp 38157 89
imp 394 38158
imp 38159 89
imp 38160 89
imp 38128 38161
imp 38162 89
imp 38163 89
all 38164
imp 38165 89
= 1265 691
imp 38167 89
all 38168
imp 38169 89
imp 38170 89
imp 1263 38171
imp 38172 89
imp 38173 89
imp 38142 38174
imp 38175 89
imp 38176 89
all 38177
imp 38178 89
imp 1259 38179
imp 2606 38180
imp 38181 89
imp 1255 38182
imp 38183 89
imp 38184 89
imp 38128 38185
imp 38186 89
imp 38187 89
all 38188
imp 38189 89
spec 1291 17 4717
imp 391 89
imp 1117 89
imp 38193 1360
spec 486 17 4717
spec 38194 51 38195
mp 38192 38196 4717
mp 383 38191 38197
spec 38190 1 38198
subst 38166 193 5 37921 38199
mp 38127 4717 38200
intro 38201
gen 38202
mp 196 38110 38203
intro 38204
dne 38205
mp 1335 4717 38206
intro 38207
spec 1333 0 4717
imp 391 297
imp 35494 863
imp 38211 89
imp 38212 89
all 38213
imp 38214 89
imp 308 38215
imp 383 38216
imp 38217 89
imp 299 38218
imp 38219 89
imp 38220 89
imp 38210 38221
imp 38222 89
spec 1328 5 4717
subst 38223 0 1 24508 38224
mp 376 38209 38225
intro 38226
mp 1335 4717 38227
intro 38228
mp 192 38208 38229
intro 38230
dne 38231
mp 1335 4717 38232
intro 38233
imp 391 38223
spec 1331 5 4717
spec 38235 1 38236
mp 296 38237 4717
mp 376 38209 38238
intro 38239
mp 1335 4717 38240
intro 38241
mp 38108 38234 38242
intro 38243
dne 38244
gen 38245
gen 38246
mp 1337 38107 38247
intro 38248
mp 298 4717 28886
spec 181 51 4717
imp 121 1253
imp 383 38252
imp 108 1253
imp 303 38254
all 38255
spec 125 216 4717
spec 38256 5 38257
spec 38253 51 38258
mp 303 38259 4717
mp 296 38260 4717
mp 2792 38251 38261
intro 38262
dne 38263
intro 38264
intro 38265
mp 370 37885 38266
intro 38267
mp 373 38250 38268
intro 38269
intro 38270
gen 38271
gen 38272
mp 1332 38249 38273
intro 38274
mp 1297 4717 28886
mp 1298 4717 28886
spec 181 0 4717
= 2 0
imp 38279 89
all 38280
imp 38281 89
imp 97 308
imp 1302 38283
spec 33629 0 33630
spec 38284 0 38285
mp 1302 38286 4717
spec 92 0 4717
mp 38282 38287 38288
mp 1302 38278 38289
intro 38290
dne 38291
intro 38292
intro 38293
mp 1322 38277 38294
intro 38295
mp 1325 38276 38296
intro 38297
gen 38298
mp 1329 38275 38299
intro 38300
s 6
= 38302 0
imp 38303 191
= 304 256
imp 38305 89
all 38306
imp 38307 89
= 8 1264
imp 38309 89
all 38310
imp 38311 89
s 1264
+ 38313 1
= 38314 452
imp 38315 89
all 38316
imp 38317 89
imp 38318 89
imp 38312 38319
imp 38320 89
imp 38321 89
imp 447 38322
imp 38323 89
imp 38324 89
all 38325
imp 38326 89
imp 38308 38327
imp 383 38328
imp 38329 89
imp 38304 38330
imp 38331 89
imp 38332 89
imp 392 38333
imp 38334 89
imp 38335 89
all 38336
imp 38337 89
imp 1289 38338
all 38339
imp 296 191
imp 28093 191
= 217 355
imp 38343 89
all 38344
imp 38345 89
imp 38346 89
imp 1296 38347
imp 38348 89
imp 38349 89
imp 831 38350
imp 38351 89
imp 38352 89
all 38353
imp 38354 89
imp 24502 38355
imp 303 38356
imp 38357 89
imp 38342 38358
imp 38359 89
imp 38360 89
imp 38341 38361
imp 38362 89
imp 38363 89
all 38364
imp 38365 89
ind 1289
imp 28093 297
= 217 1307
imp 38369 89
all 38370
imp 38371 89
imp 38372 89
imp 1296 38373
imp 38374 89
imp 38375 89
imp 720 38376
imp 38377 89
imp 38378 89
all 38379
imp 38380 89
imp 24502 38381
imp 1253 38382
imp 38383 89
imp 38368 38384
imp 38385 89
imp 38386 89
imp 1297 38387
imp 38388 89
spec 38364 0 4717
spec 378 1 4717
spec 377 51 38391
mp 1253 38392 4717
mp 38389 38390 38393
intro 38394
mp 38366 38367 38395
= 256 0
imp 38397 191
= 304 1264
imp 38399 89
all 38400
imp 38401 89
= 8 756
imp 38403 89
all 38404
imp 38405 89
s 756
+ 38407 1
= 38408 253
imp 38409 89
all 38410
imp 38411 89
imp 38412 89
imp 38406 38413
imp 38414 89
imp 38415 89
imp 2500 38416
imp 38417 89
imp 38418 89
all 38419
imp 38420 89
imp 38402 38421
imp 495 38422
imp 38423 89
imp 38398 38424
imp 38425 89
imp 38426 89
imp 38111 38427
imp 38428 89
imp 38429 89
all 38430
imp 38431 89
= 168 0
imp 38433 191
= 8 420
imp 38435 89
all 38436
imp 38437 89
+ 756 1
= 38439 253
imp 38440 89
all 38441
imp 38442 89
imp 38443 89
imp 38438 38444
imp 38445 89
imp 38446 89
imp 2500 38447
imp 38448 89
imp 38449 89
all 38450
imp 38451 89
imp 37333 38452
imp 495 38453
imp 38454 89
imp 38434 38455
imp 38456 89
imp 38457 89
imp 38111 38458
imp 38459 89
imp 38460 38452
imp 37333 38461
imp 495 38462
imp 38163 38155
imp 387 38464
imp 2606 38465
all 38466
spec 478 17 4717
spec 38467 6 38468
spec 38463 1 38469
mp 383 38470 4717
spec 483 5 4717
mp 1259 38471 38472
mp 1286 38473 4717
= 1264 0
imp 38475 191
= 304 756
imp 38477 89
all 38478
imp 38479 89
= 8 35635
imp 38481 89
all 38482
imp 38483 89
s 35635
+ 38485 1
= 38486 691
imp 38487 89
all 38488
imp 38489 89
imp 38490 89
imp 38484 38491
imp 38492 89
imp 38493 89
imp 38142 38494
imp 38495 89
imp 38496 89
all 38497
imp 38498 89
imp 38480 38499
imp 2606 38500
imp 38501 89
imp 38476 38502
imp 38503 89
imp 38504 89
imp 38128 38505
imp 38506 89
imp 38507 89
all 38508
imp 38509 89
imp 503 1254
imp 38397 1254
imp 35631 527
all 38513
all 38514
imp 38515 35651
imp 38516 89
imp 38517 89
imp 232 38518
imp 38519 89
imp 38520 89
all 38521
imp 38522 89
imp 38523 89
all 38524
imp 38525 89
imp 38526 38416
imp 38527 89
imp 38528 89
all 38529
imp 38530 89
imp 38402 38531
imp 495 38532
imp 38533 89
imp 38512 38534
imp 38535 89
imp 38536 89
imp 38511 38537
imp 38538 89
spec 38508 6 4717
imp 1439 38433
imp 191 38433
imp 34584 36252
imp 38543 89
imp 38544 89
imp 232 38545
imp 38546 89
imp 38547 89
all 38548
imp 38549 89
imp 38550 89
all 38551
imp 38552 89
= 169 691
imp 38554 89
all 38555
imp 38556 89
imp 38557 89
imp 204 38558
imp 38559 89
imp 38560 89
imp 38553 38561
imp 38562 89
imp 38563 89
all 38564
imp 38565 89
imp 308 38566
imp 2606 38567
imp 38568 89
imp 38542 38569
imp 38570 89
imp 38571 89
imp 38541 38572
imp 38573 89
= 30894 1264
imp 38575 89
all 38576
imp 38577 89
+ 32000 1
= 38579 5
imp 38580 89
all 38581
imp 38582 89
= 8 32000
imp 38584 89
all 38585
imp 38586 89
= 452 1
imp 38587 38588
imp 38583 38589
spec 214 798 4717
spec 38590 256 38591
= 38408 5
imp 38593 89
all 38594
imp 38595 89
imp 38596 89
imp 38597 38406
spec 490 256 4717
spec 38598 798 38599
mp 38319 38600 4717
mp 38578 38592 38601
mp 1269 38602 4717
imp 752 416
all 38604
all 38605
= 38035 758
imp 38607 89
all 38608
imp 38609 89
+ 763 32002
= 17 38611
imp 38612 89
all 38613
imp 38614 89
imp 38615 89
imp 38610 38616
imp 38617 89
imp 38618 89
imp 38606 38619
imp 38620 89
imp 38621 89
imp 232 38622
imp 38623 89
imp 38624 89
all 38625
imp 38626 89
imp 38627 89
all 38628
imp 38629 89
imp 38526 38574
imp 2606 38631
imp 1434 393
= 169 310
imp 38634 89
all 38635
imp 38636 89
imp 38637 89
imp 204 38638
imp 38639 89
imp 38640 89
imp 36308 38641
imp 38642 89
imp 38643 89
all 38644
imp 38645 89
imp 308 38646
imp 32960 38647
imp 38648 89
imp 855 38649
imp 38650 89
imp 38651 89
imp 38633 38652
imp 38653 89
imp 38142 38654
imp 32960 38655
all 38656
spec 880 112 4717
spec 38657 6 38658
spec 38632 798 38659
mp 495 38660 4717
= 38063 35637
imp 38662 89
all 38663
imp 38664 89
+ 35642 38061
= 17 38666
imp 38667 89
all 38668
imp 38669 89
imp 38670 89
imp 38665 38671
imp 38672 89
imp 38673 89
imp 38515 38674
imp 38675 89
imp 38676 89
imp 232 38677
imp 38678 89
imp 38679 89
all 38680
imp 38681 89
imp 38682 89
all 38683
imp 38684 89
imp 558 38685
= 34587 758
imp 38687 89
all 38688
imp 38689 89
+ 763 34585
= 17 38691
imp 38692 89
all 38693
imp 38694 89
imp 38695 89
imp 38690 38696
imp 38697 89
imp 38698 89
imp 36283 38699
imp 38700 89
imp 38701 89
imp 232 38702
imp 38703 89
imp 38704 89
all 38705
imp 38706 89
imp 38707 89
all 38708
imp 38709 89
imp 38142 38710
all 38711
spec 1248 112 4717
spec 38712 5 38713
spec 38686 1 38714
mp 447 38715 4717
mp 38630 38661 38716
subst 38574 798 256 38603 38717
mp 38539 38540 38718
intro 38719
mp 38510 4717 38720
intro 38721
imp 38397 393
imp 558 38416
imp 38724 89
imp 38725 89
all 38726
imp 38727 89
imp 38402 38728
imp 495 38729
imp 38730 89
imp 38723 38731
imp 38732 89
imp 38733 89
imp 504 38734
imp 38735 89
spec 38508 5 4717
imp 38475 505
imp 2651 38494
imp 38739 89
imp 38740 89
all 38741
imp 38742 89
imp 38480 38743
imp 2606 38744
imp 38745 89
imp 38738 38746
imp 38747 89
imp 38748 89
imp 2607 38749
imp 38750 89
imp 38412 38751
imp 38406 38752
imp 558 38753
imp 38480 38754
imp 2606 38755
= 304 35635
imp 38757 89
all 38758
imp 38759 89
= 756 0
imp 38761 393
= 8 32522
imp 38763 89
all 38764
imp 38765 89
s 32522
+ 38767 1
= 38768 310
imp 38769 89
all 38770
imp 38771 89
imp 38772 89
imp 38766 38773
imp 38774 89
imp 38775 89
imp 36308 38776
imp 38777 89
imp 38778 89
all 38779
imp 38780 89
imp 38760 38781
imp 32960 38782
imp 38783 89
imp 38762 38784
imp 38785 89
imp 38786 89
imp 38633 38787
imp 38788 89
imp 38490 38789
imp 38484 38790
imp 38142 38791
imp 38760 38792
imp 32960 38793
all 38794
= 330 310
imp 38796 89
all 38797
imp 38798 89
imp 1429 393
= 563 401
imp 38801 89
all 38802
imp 38803 89
imp 38804 89
imp 562 38805
imp 38806 89
imp 38807 89
imp 34957 38808
imp 38809 89
imp 38810 89
all 38811
imp 38812 89
imp 499 38813
imp 33039 38814
imp 38815 89
imp 506 38816
imp 38817 89
imp 38818 89
imp 38800 38819
imp 38820 89
imp 38799 38821
imp 451 38822
imp 33109 38823
imp 499 38824
imp 33039 38825
all 38826
all 38827
spec 592 112 4717
spec 38828 256 38829
spec 38795 5 38830
spec 38756 1 38831
mp 495 38832 4717
spec 483 168 4717
mp 38402 38833 38834
mp 447 38835 4717
= 330 1264
imp 38837 89
all 38838
imp 38839 89
= 25 420
imp 38841 89
all 38842
imp 38843 89
imp 2684 108
imp 38844 38845
spec 125 1 4717
spec 124 168 38847
spec 38846 256 38848
mp 1263 38849 4717
spec 102 168 4717
mp 38840 38850 38851
mp 38312 38836 38852
mp 38318 38853 4717
mp 38736 38737 38854
intro 38855
mp 38510 4717 38856
intro 38857
mp 38319 38722 38858
intro 38859
dne 38860
intro 38861
mp 1269 4717 4717
intro 38863
intro 38864
mp 1271 4717 38865
intro 38866
dne 38867
mp 1269 38862 38868
intro 38869
mp 1263 4717 4717
intro 38871
intro 38872
mp 1271 4717 38873
intro 38874
dne 38875
mp 1263 38870 38876
intro 38877
mp 1272 4717 4717
intro 38879
intro 38880
mp 1274 4717 38881
intro 38882
dne 38883
mp 1272 38878 38884
intro 38885
mp 447 4717 4717
intro 38887
intro 38888
mp 1274 4717 38889
intro 38890
dne 38891
mp 447 38886 38892
intro 38893
mp 1275 38894 4717
mp 38510 4717 38895
intro 38896
gen 38897
mp 1277 38474 38898
intro 38899
dne 38900
mp 38432 4717 38901
intro 38902
gen 38903
mp 1288 4717 38904
intro 38905
dne 38906
intro 38907
gen 38908
mp 38340 38396 38909
intro 38910
gen 38911
mp 1292 38301 38912
intro 38913
* 127 395
s 38915
+ 38916 1
= 38917 35637
imp 38918 89
all 38919
imp 38920 89
+ 35642 38915
= 17 38922
imp 38923 89
all 38924
imp 38925 89
imp 38926 89
imp 38921 38927
imp 38928 89
imp 38929 89
imp 36136 38930
imp 38931 89
imp 38932 89
imp 232 38933
imp 38934 89
imp 38935 89
all 38936
imp 38937 89
imp 38938 89
all 38939
imp 38940 89
* 252 309
s 38942
+ 38943 1
= 38944 32524
imp 38945 89
all 38946
imp 38947 89
+ 32529 38942
= 17 38949
imp 38950 89
all 38951
imp 38952 89
imp 38953 89
imp 38948 38954
imp 38955 89
imp 38956 89
imp 36239 38957
imp 38958 89
imp 38959 89
imp 232 38960
imp 38961 89
imp 38962 89
all 38963
imp 38964 89
imp 38965 89
all 38966
imp 38967 89
= 7 958
imp 38969 89
all 38970
imp 38971 89
* 1 958
+ 38973 5
= 395 38974
imp 38975 89
all 38976
imp 38977 89
imp 38978 89
imp 38972 38979
imp 38980 89
imp 38981 251
imp 32516 38982
all 38983
all 38984
imp 38985 89
imp 38956 38986
imp 38987 89
imp 38988 89
all 38989
imp 38990 89
imp 38991 89
all 38992
imp 1084 251
imp 32599 38994
all 38995
all 38996
imp 38997 89
imp 32618 38998
imp 38999 89
imp 39000 89
all 39001
imp 39002 89
imp 39003 89
all 39004
imp 39005 89
= 511 1154
imp 39007 89
all 39008
imp 39009 89
imp 39010 89
imp 1152 39011
imp 39012 89
imp 39013 251
imp 399 39014
all 39015
all 39016
imp 39017 89
imp 435 39018
imp 39019 89
imp 39020 89
all 39021
imp 39022 89
imp 39023 89
all 39024
imp 39025 89
all 39026
all 39027
spec 1177 5 4717
spec 39028 1 39029
spec 1175 329 39030
spec 39006 31978 39031
* 395 400
s 39033
+ 39034 1
= 39035 32605
imp 39036 89
all 39037
imp 39038 89
+ 32610 39033
= 17 39040
imp 39041 89
all 39042
imp 39043 89
imp 39044 89
imp 39039 39045
imp 39046 89
imp 39047 89
imp 36352 39048
imp 39049 89
imp 39050 89
imp 232 39051
imp 39052 89
imp 39053 89
all 39054
imp 39055 89
imp 39056 89
all 39057
imp 39058 89
imp 34660 32977
all 39060
all 39061
* 309 511
s 39063
+ 39064 1
= 39065 34666
imp 39066 89
all 39067
imp 39068 89
+ 34671 39063
= 17 39070
imp 39071 89
all 39072
imp 39073 89
imp 39074 89
imp 39069 39075
imp 39076 89
imp 39077 89
imp 39062 39078
imp 39079 89
imp 39080 89
imp 232 39081
imp 39082 89
imp 39083 89
all 39084
imp 39085 89
imp 39086 89
all 39087
imp 39088 89
= 112 225
imp 39090 89
all 39091
imp 39092 89
imp 39093 89
imp 223 39094
imp 39095 89
= 252 244
imp 39097 89
all 39098
imp 39099 89
imp 39100 89
imp 242 39101
imp 39102 89
= 252 2616
imp 39104 89
all 39105
imp 39106 89
imp 39107 89
imp 2615 39108
imp 39109 89
imp 39103 39110
imp 32599 39111
all 39112
all 39113
= 112 39040
imp 39115 89
all 39116
imp 39117 89
imp 39118 89
imp 39039 39119
imp 39120 89
imp 39121 89
imp 39114 39122
imp 39123 89
imp 39124 89
imp 39096 39125
imp 39126 89
imp 39127 89
all 39128
imp 39129 89
spec 39087 5 4717
spec 39128 1 4717
= 217 27659
imp 39133 89
all 39134
imp 39135 89
* 1 27659
+ 39137 51
= 127 39138
imp 39139 89
all 39140
imp 39141 89
imp 39142 89
imp 39136 39143
imp 39144 89
= 304 748
imp 39146 89
all 39147
imp 39148 89
= 304 2281
imp 39150 89
all 39151
imp 39152 89
= 7 27637
imp 39154 89
all 39155
imp 39156 89
* 1 27637
+ 39158 5
= 252 39159
imp 39160 89
all 39161
imp 39162 89
imp 39163 89
imp 39157 39164
imp 39165 89
= 7 27743
imp 39167 89
all 39168
imp 39169 89
* 1 27743
+ 39171 5
= 112 39172
imp 39173 89
all 39174
imp 39175 89
imp 39176 89
imp 39170 39177
imp 39178 89
imp 39166 39179
imp 39153 39180
spec 38984 0 4717
spec 39181 51 39182
spec 483 252 4717
mp 39149 39183 39184
mp 39145 39185 4717
mp 232 4717 39186
imp 4023 89
* 256 252
s 39189
= 514 39190
imp 39191 89
all 39192
imp 39193 89
* 1 39190
+ 39195 512
= 395 39196
imp 39197 89
all 39198
imp 39199 89
imp 39200 89
imp 39194 39201
imp 39202 89
+ 256 1
= 39204 2952
imp 39205 89
all 39206
imp 39207 89
= 1265 1745
imp 39209 89
all 39210
imp 39211 89
* 1264 395
s 39213
= 7 39214
imp 39215 89
all 39216
imp 39217 89
* 1 39214
+ 39219 5
= 309 39220
imp 39221 89
all 39222
imp 39223 89
imp 39224 89
imp 39218 39225
imp 39226 89
* 1264 127
s 39228
= 7 39229
imp 39230 89
all 39231
imp 39232 89
* 1 39229
+ 39234 5
= 252 39235
imp 39236 89
all 39237
imp 39238 89
imp 39239 89
imp 39233 39240
imp 39241 89
imp 39227 39242
imp 39212 39243
* 1 400
imp 1161 38981
imp 34660 39246
all 39247
spec 39248 6 4717
spec 39244 39245 39249
= 1265 6
imp 39251 89
all 39252
imp 39253 89
imp 3839 39254
spec 175 6 4717
spec 39255 309 39256
mp 2551 39257 4717
mp 39208 39250 39258
* 329 395
s 39260
= 7 39261
imp 39262 89
all 39263
imp 39264 89
* 1 39261
+ 39266 5
= 309 39267
imp 39268 89
all 39269
imp 39270 89
imp 39271 89
imp 39265 39272
imp 39273 89
= 2611 39214
imp 39275 89
all 39276
imp 39277 89
+ 39219 2609
= 309 39279
imp 39280 89
all 39281
imp 39282 89
imp 39283 89
imp 39278 39284
imp 39285 89
imp 39274 39286
imp 32288 39287
* 256 309
s 39289
= 32964 39290
imp 39291 89
all 39292
imp 39293 89
* 1 39290
+ 39295 32962
= 400 39296
imp 39297 89
all 39298
imp 39299 89
imp 39300 89
imp 39294 39301
imp 39302 89
imp 1161 39303
imp 4482 39304
all 39305
spec 39306 5 4717
spec 39288 1 39307
mp 2551 39308 4717
all 39248
imp 34711 1194
all 39311
all 39312
= 330 1745
imp 39314 89
all 39315
imp 39316 89
imp 683 39274
imp 39317 39318
imp 39313 39319
* 168 511
s 39321
= 7 39322
imp 39323 89
all 39324
imp 39325 89
* 1 39322
+ 39327 5
= 1747 39328
imp 39329 89
all 39330
imp 39331 89
imp 39332 89
imp 39326 39333
imp 39334 89
imp 39335 1161
imp 26083 39336
all 39337
all 39338
imp 38981 1161
imp 34660 39340
imp 39339 39341
all 39342
* 168 1747
s 39344
= 7 39345
imp 39346 89
all 39347
imp 39348 89
* 1 39345
+ 39350 5
= 2203 39351
imp 39352 89
all 39353
imp 39354 89
imp 39355 89
imp 39349 39356
imp 39357 89
imp 39358 1193
imp 1069 39359
all 39360
all 39361
imp 1084 1193
imp 1201 39363
imp 39362 39364
all 39365
all 39366
* 168 2203
s 39368
= 7 39369
imp 39370 89
all 39371
imp 39372 89
* 1 39369
+ 39374 5
= 1721 39375
imp 39376 89
all 39377
imp 39378 89
imp 39379 89
imp 39373 39380
imp 39381 89
= 1747 1077
imp 39383 89
all 39384
imp 39385 89
imp 39386 89
imp 1075 39387
imp 39388 89
imp 39382 39389
imp 1069 39390
all 39391
all 39392
= 400 1125
imp 39394 89
all 39395
imp 39396 89
imp 39397 89
imp 1123 39398
imp 39399 89
imp 39400 39335
imp 1201 39401
imp 39393 39402
all 39403
all 39404
all 39405
* 168 1721
s 39407
= 7 39408
imp 39409 89
all 39410
imp 39411 89
* 1 39408
+ 39413 5
= 2161 39414
imp 39415 89
all 39416
imp 39417 89
imp 39418 89
imp 39412 39419
imp 39420 89
imp 39421 1084
imp 1069 39422
all 39423
all 39424
imp 1208 39358
imp 1201 39426
imp 39425 39427
all 39428
all 39429
all 39430
all 39431
= 2159 1186
imp 39433 89
all 39434
imp 39435 89
imp 39436 89
imp 1184 39437
imp 39438 89
imp 39439 1084
imp 1069 39440
all 39441
all 39442
= 1721 1077
imp 39444 89
all 39445
imp 39446 89
imp 39447 89
imp 1075 39448
imp 39449 89
imp 1208 39450
imp 1201 39451
imp 39443 39452
all 39453
all 39454
all 39455
all 39456
all 39457
spec 1217 252 4717
spec 39458 127 39459
spec 39432 112 39460
spec 39406 17 39461
spec 39367 2281 39462
spec 39343 5 39463
spec 39320 1 39464
mp 39310 39465 4717
mp 32516 39466 4717
mp 251 39467 4717
mp 38981 39309 39468
mp 39203 39259 39469
intro 39470
= 25 400
imp 39472 89
all 39473
imp 39474 89
imp 1570 3839
imp 121 39476
spec 210 5 4717
spec 39477 309 39478
spec 6578 309 6579
mp 32516 39480 4717
mp 39475 39479 39481
mp 39188 39482 4717
mp 2551 39471 39483
mp 526 4717 39484
intro 39485
* 17 1747
s 39487
+ 39488 1
* 38302 127
s 39490
= 39489 39491
imp 39492 89
all 39493
imp 39494 89
* 1 39491
+ 39496 39487
= 252 39497
imp 39498 89
all 39499
imp 39500 89
imp 39501 89
imp 39495 39502
imp 39503 89
subst 1406 5 309 4717 28429
* 34715 127
s 39506
= 2611 39507
imp 39508 89
all 39509
imp 39510 89
* 1 39507
+ 39512 2609
= 252 39513
imp 39514 89
all 39515
imp 39516 89
imp 39517 89
imp 39511 39518
imp 39519 89
* 2952 112
s 39521
= 7 39522
imp 39523 89
all 39524
imp 39525 89
* 1 39522
+ 39527 5
= 127 39528
imp 39529 89
all 39530
imp 39531 89
imp 39532 89
imp 39526 39533
imp 39534 89
= 2282 39522
imp 39536 89
all 39537
imp 39538 89
+ 39527 309
= 127 39540
imp 39541 89
all 39542
imp 39543 89
imp 39544 89
imp 39539 39545
imp 39546 89
* 1745 127
s 39548
= 2953 39549
imp 39550 89
all 39551
imp 39552 89
* 1 39549
+ 39554 400
= 252 39555
imp 39556 89
all 39557
imp 39558 89
imp 39559 89
imp 39553 39560
imp 39561 89
= 7 39549
imp 39563 89
all 39564
imp 39565 89
+ 39554 5
= 252 39567
imp 39568 89
all 39569
imp 39570 89
imp 39571 89
imp 39566 39572
imp 39573 89
imp 39574 8188
imp 39562 39575
* 1748 252
s 39577
= 169 39578
imp 39579 89
all 39580
imp 39581 89
* 1 39578
+ 39583 17
= 395 39584
imp 39585 89
all 39586
imp 39587 89
imp 39588 89
imp 39582 39589
imp 39590 89
= 7 39578
imp 39592 89
all 39593
imp 39594 89
+ 39583 5
= 395 39596
imp 39597 89
all 39598
imp 39599 89
imp 39600 89
imp 39595 39601
imp 39602 89
imp 39603 104
imp 39591 39604
all 39605
= 169 39261
imp 39607 89
all 39608
imp 39609 89
+ 39266 17
= 309 39611
imp 39612 89
all 39613
imp 39614 89
imp 39615 89
imp 39610 39616
imp 39617 89
imp 39274 104
imp 39618 39619
all 39620
all 39621
= 400 664
imp 39623 89
all 39624
imp 39625 89
imp 39626 89
imp 662 39627
imp 39628 89
= 400 676
imp 39630 89
all 39631
imp 39632 89
imp 39633 89
imp 675 39634
imp 39635 89
imp 39636 104
imp 39629 39637
all 39638
all 39639
all 39640
spec 689 112 4717
spec 39641 17 39642
spec 39622 309 39643
spec 39606 395 39644
spec 39576 1 39645
* 2952 252
s 39647
= 2282 39648
imp 39649 89
all 39650
imp 39651 89
* 1 39648
+ 39653 309
= 395 39654
imp 39655 89
all 39656
imp 39657 89
imp 39658 89
imp 39652 39659
imp 39660 89
= 2953 2952
imp 39662 89
all 39663
imp 39664 89
* 1745 395
s 39666
= 7 39667
imp 39668 89
all 39669
imp 39670 89
* 1 39667
+ 39672 5
= 309 39673
imp 39674 89
all 39675
imp 39676 89
imp 39677 89
imp 39671 39678
imp 39679 89
imp 39680 39574
imp 26772 39681
spec 39248 309 4717
spec 39682 395 39683
spec 92 2281 4717
mp 39665 39684 39685
mp 39661 39686 4717
mp 39547 39646 39687
= 169 1002
imp 39689 89
all 39690
imp 39691 89
* 1 1002
+ 39693 17
= 252 39694
imp 39695 89
all 39696
imp 39697 89
imp 39698 89
imp 39692 39699
imp 39700 89
subst 39701 5 309 4717 4717
mp 39535 39688 39702
subst 39520 395 1 39703 4717
subst 39504 309 5 39505 39704
mp 526 4717 39705
intro 39706
mp 39188 39486 39707
intro 39708
dne 39709
intro 39710
intro 39711
gen 39712
gen 39713
mp 36239 4717 39714
mp 38956 39715 4717
intro 39716
mp 38959 39187 39717
intro 39718
mp 38962 39132 39719
intro 39720
mp 39130 39131 39721
intro 39722
intro 39723
mp 38985 4717 4717
intro 39725
intro 39726
mp 38987 4717 39727
intro 39728
dne 39729
mp 38985 39724 39730
intro 39731
mp 38956 4717 4717
intro 39733
intro 39734
mp 38987 4717 39735
intro 39736
dne 39737
mp 38956 39732 39738
intro 39739
mp 38988 39740 4717
mp 39089 4717 39741
intro 39742
gen 39743
mp 38990 4717 39744
intro 39745
dne 39746
mp 39059 4717 39747
intro 39748
gen 39749
mp 38993 39032 39750
intro 39751
dne 39752
intro 39753
mp 435 4717 4717
intro 39755
intro 39756
mp 821 4717 39757
intro 39758
dne 39759
mp 435 39754 39760
intro 39761
mp 820 4717 4717
intro 39763
intro 39764
mp 821 4717 39765
intro 39766
dne 39767
mp 820 39762 39768
intro 39769
mp 822 4717 4717
intro 39771
intro 39772
mp 824 4717 39773
intro 39774
dne 39775
mp 822 39770 39776
intro 39777
mp 232 4717 4717
intro 39779
intro 39780
mp 824 4717 39781
intro 39782
dne 39783
mp 232 39778 39784
intro 39785
mp 825 39786 4717
mp 38968 4717 39787
intro 39788
gen 39789
mp 827 4717 39790
intro 39791
dne 39792
mp 38941 4717 39793
intro 39794
gen 39795
mp 830 4717 39796
intro 39797
dne 39798
intro 39799
gen 39800
gen 39801
gen 39802
mp 1249 38914 39803
intro 39804
* 329 309
s 39806
= 7 39807
imp 39808 89
all 39809
imp 39810 89
* 1 39807
+ 39812 5
= 400 39813
imp 39814 89
all 39815
imp 39816 89
imp 39817 89
imp 39811 39818
imp 39819 89
imp 39820 89
all 39821
imp 1193 89
all 39823
imp 39824 89
= 1747 244
imp 39826 89
all 39827
imp 39828 89
imp 39829 89
imp 242 39830
imp 39831 89
imp 39832 89
all 39833
imp 39834 89
all 39835
spec 746 395 4717
spec 39836 252 39837
spec 39825 5 39838
= 169 39807
imp 39840 89
all 39841
imp 39842 89
+ 39812 17
= 400 39844
imp 39845 89
all 39846
imp 39847 89
imp 39848 89
imp 39843 39849
imp 39850 89
* 420 400
s 39852
= 7 39853
imp 39854 89
all 39855
imp 39856 89
* 1 39853
+ 39858 5
= 511 39859
imp 39860 89
all 39861
imp 39862 89
imp 39863 89
imp 39857 39864
imp 39865 89
= 169 961
imp 39867 89
all 39868
imp 39869 89
* 1 961
+ 39871 17
= 395 39872
imp 39873 89
all 39874
imp 39875 89
imp 39876 89
imp 39870 39877
imp 39878 89
= 7 961
imp 39880 89
all 39881
imp 39882 89
+ 39871 5
= 395 39884
imp 39885 89
all 39886
imp 39887 89
imp 39888 89
imp 39883 39889
imp 39890 89
* 420 395
s 39892
= 169 39893
imp 39894 89
all 39895
imp 39896 89
* 1 39893
+ 39898 17
= 309 39899
imp 39900 89
all 39901
imp 39902 89
imp 39903 89
imp 39897 39904
imp 39905 89
= 7 39893
imp 39907 89
all 39908
imp 39909 89
+ 39898 5
= 309 39911
imp 39912 89
all 39913
imp 39914 89
imp 39915 89
imp 39910 39916
imp 39917 89
imp 39918 104
imp 39906 39919
* 531 309
s 39921
= 169 39922
imp 39923 89
all 39924
imp 39925 89
* 1 39922
+ 39927 17
= 400 39928
imp 39929 89
all 39930
imp 39931 89
imp 39932 89
imp 39926 39933
imp 39934 89
= 7 39922
imp 39936 89
all 39937
imp 39938 89
+ 39927 5
= 400 39940
imp 39941 89
all 39942
imp 39943 89
imp 39944 89
imp 39939 39945
imp 39946 89
imp 39947 104
imp 39935 39948
all 39949
* 329 400
s 39951
= 169 39952
imp 39953 89
all 39954
imp 39955 89
* 1 39952
+ 39957 17
= 511 39958
imp 39959 89
all 39960
imp 39961 89
imp 39962 89
imp 39956 39963
imp 39964 89
= 7 39952
imp 39966 89
all 39967
imp 39968 89
+ 39957 5
= 511 39970
imp 39971 89
all 39972
imp 39973 89
imp 39974 89
imp 39969 39975
imp 39976 89
imp 39977 104
imp 39965 39978
all 39979
all 39980
= 1747 664
imp 39982 89
all 39983
imp 39984 89
imp 39985 89
imp 662 39986
imp 39987 89
= 1747 676
imp 39989 89
all 39990
imp 39991 89
imp 39992 89
imp 675 39993
imp 39994 89
imp 39995 104
imp 39988 39996
all 39997
all 39998
all 39999
spec 689 252 4717
spec 40000 127 40001
spec 39981 17 40002
spec 39950 1 40003
spec 39920 5 40004
imp 39866 39918
imp 3990 40006
imp 399 39336
all 40008
spec 40009 17 4717
spec 40007 1 40010
mp 37202 40011 4717
mp 39820 40012 4717
mp 39891 40005 40013
mp 39879 40014 4717
subst 39866 1 5 40015 4717
mp 39851 4717 40016
intro 40017
gen 40018
mp 39822 39839 40019
intro 40020
dne 40021
intro 40022
intro 40023
intro 40024
gen 40025
gen 40026
gen 40027
gen 40028
gen 40029
gen 40030
gen 40031
mp 1218 39805 40032
intro 40033
imp 562 908
imp 308 40035
all 40036
+ 252 17
+ 40038 1
= 40039 5
imp 40040 89
all 40041
imp 40042 89
imp 40043 89
imp 40037 40044
imp 40045 89
imp 40046 89
imp 308 40047
imp 40048 89
imp 40049 89
all 40050
+ 395 112
+ 40052 1
= 40053 5
imp 40054 89
all 40055
imp 40056 89
imp 40057 89
imp 911 40058
imp 40059 89
imp 40060 89
imp 308 40061
imp 40062 89
imp 40063 89
all 40064
imp 40065 89
spec 921 113 4717
spec 40066 5 40067
imp 1193 251
imp 510 40069
all 40070
all 40071
imp 40072 89
imp 2468 40073
imp 40074 89
imp 40075 89
all 40076
imp 40077 89
imp 40078 89
all 40079
imp 40080 89
imp 1161 1132
imp 399 40082
all 40083
all 40084
imp 40085 89
all 40086
imp 2655 908
imp 308 40088
all 40089
imp 1193 1132
imp 510 40091
all 40092
all 40093
imp 40094 89
all 40095
imp 40096 89
imp 5424 40097
imp 40090 40098
imp 308 40099
imp 39335 1132
imp 1069 40101
all 40102
all 40103
imp 40104 89
all 40105
imp 40106 89
imp 22421 40107
imp 911 40108
imp 308 40109
all 40110
= 2203 1077
imp 40112 89
all 40113
imp 40114 89
imp 40115 89
imp 1075 40116
imp 40117 89
imp 40118 1132
imp 1069 40119
all 40120
all 40121
imp 40122 89
all 40123
imp 40124 89
imp 22395 40125
imp 911 40126
imp 308 40127
all 40128
all 40129
spec 1145 127 4717
spec 40130 112 40131
spec 40111 17 40132
spec 40100 1 40133
mp 308 40134 4717
mp 40037 40135 4717
= 1435 40038
imp 40137 89
all 40138
imp 40139 89
= 1430 40052
imp 40141 89
all 40142
imp 40143 89
imp 40057 5424
imp 40144 40145
= 1425 17
imp 40147 89
all 40148
imp 40149 89
imp 108 22421
imp 40150 40151
all 40152
spec 125 127 4717
spec 40153 33988 40154
spec 40146 1 40155
= 33988 33988
spec 40138 5 4717
refl 33988
law 40159
mp 40157 40158 40160
intro 40161
mp 40140 40156 40162
mp 40043 40163 4717
mp 5384 40136 40164
imp 39335 251
imp 2551 40166
all 40167
all 40168
imp 40169 89
imp 2847 40170
imp 40171 89
imp 40172 89
all 40173
imp 40174 89
imp 40175 89
all 40176
imp 40177 89
* 531 112
s 40179
= 563 40180
imp 40181 89
all 40182
imp 40183 89
* 1 40180
+ 40185 127
= 5 40186
imp 40187 89
all 40188
imp 40189 89
imp 40190 89
imp 40184 40191
imp 40192 89
= 127 38974
imp 40194 89
all 40195
imp 40196 89
imp 40197 89
imp 38972 40198
imp 40199 89
= 112 38974
imp 40201 89
all 40202
imp 40203 89
imp 40204 89
imp 38972 40205
imp 40206 89
imp 40200 40207
imp 510 40208
all 40209
all 40210
imp 40211 89
imp 40193 40212
imp 40213 89
imp 40214 89
all 40215
imp 2655 993
imp 308 40217
all 40218
imp 24599 1055
imp 308 40220
all 40221
* 748 127
s 40223
= 169 40224
imp 40225 89
all 40226
imp 40227 89
* 1 40224
+ 40229 17
= 5 40230
imp 40231 89
all 40232
imp 40233 89
imp 40234 89
imp 40228 40235
imp 40236 89
= 252 1077
imp 40238 89
all 40239
imp 40240 89
imp 40241 89
imp 1075 40242
imp 40243 89
imp 40244 1091
imp 2551 40245
all 40246
all 40247
imp 40248 89
imp 40237 40249
imp 40250 89
imp 40251 89
all 40252
imp 40253 89
imp 451 40254
imp 40222 40255
imp 499 40256
imp 451 949
imp 308 40258
all 40259
= 5 39872
imp 40261 89
all 40262
imp 40263 89
imp 40264 89
imp 39870 40265
imp 40266 89
= 395 1154
imp 40268 89
all 40269
imp 40270 89
imp 40271 89
imp 1152 40272
imp 40273 89
= 112 1154
imp 40275 89
all 40276
imp 40277 89
imp 40278 89
imp 1152 40279
imp 40280 89
imp 40274 40281
imp 1069 40282
all 40283
all 40284
imp 40285 89
imp 40267 40286
imp 40287 89
imp 40288 89
all 40289
imp 40290 89
imp 562 40291
imp 40260 40292
imp 945 40293
all 40294
spec 1107 1 4717
spec 1106 5 40296
spec 40295 112 40297
spec 40257 17 40298
mp 387 40299 4717
mp 40219 40300 4717
= 40053 17
imp 40302 89
all 40303
imp 40304 89
= 113 40052
imp 40306 89
all 40307
imp 40308 89
+ 309 127
= 128 40310
imp 40311 89
all 40312
imp 40313 89
+ 40310 1
= 40315 5
imp 40316 89
all 40317
imp 40318 89
imp 40319 1117
imp 40314 40320
spec 32893 40038 32894
spec 40321 5 40322
+ 17 252
= 40324 40038
spec 40307 252 4717
spec 34027 252 34028
mp 40325 40326 40327
intro 40328
mp 40309 40323 40329
mp 40305 40330 4717
mp 117 40301 40331
imp 39358 251
imp 3455 40333
all 40334
all 40335
imp 40336 89
imp 3473 40337
imp 40338 89
imp 40339 89
all 40340
imp 40341 89
imp 40342 89
all 40343
imp 40344 89
spec 40343 1 4717
imp 1193 40207
imp 510 40347
all 40348
all 40349
imp 40350 89
imp 40193 40351
imp 40352 89
spec 40173 17 4717
mp 40193 4717 4717
= 252 39267
imp 40356 89
all 40357
imp 40358 89
imp 40359 89
imp 39265 40360
imp 40361 89
= 127 39267
imp 40363 89
all 40364
imp 40365 89
imp 40366 89
imp 39265 40367
imp 40368 89
imp 40362 40369
imp 32269 40370
= 252 1154
imp 40372 89
all 40373
imp 40374 89
imp 40375 89
imp 1152 40376
imp 40377 89
imp 40274 40378
imp 3455 40379
all 40380
spec 40381 5 4717
spec 40371 1 40382
mp 510 40383 4717
* 329 511
s 40385
= 7 40386
imp 40387 89
all 40388
imp 40389 89
* 1 40386
+ 40391 5
= 1747 40392
imp 40393 89
all 40394
imp 40395 89
imp 40396 89
imp 40390 40397
imp 40398 89
imp 40399 40362
imp 32269 40400
imp 39358 40274
imp 3455 40402
all 40403
spec 40404 5 4717
spec 40401 1 40405
mp 510 40406 4717
mp 1193 40407 4717
mp 40200 40384 40408
intro 40409
intro 40410
gen 40411
gen 40412
mp 40350 40355 40413
intro 40414
mp 40353 40354 40415
intro 40416
mp 40175 40346 40417
intro 40418
intro 40419
mp 40211 4717 4717
intro 40421
intro 40422
mp 40213 4717 40423
intro 40424
dne 40425
mp 40211 40420 40426
intro 40427
intro 40355
intro 40429
mp 40213 4717 40430
intro 40431
dne 40432
mp 40193 40428 40433
intro 40434
mp 40214 40435 4717
mp 40345 4717 40436
intro 40437
gen 40438
mp 40216 40332 40439
intro 40440
dne 40441
mp 40178 4717 40442
intro 40443
gen 40444
mp 40087 40165 40445
intro 40446
dne 40447
intro 40448
mp 40043 4717 4717
intro 40450
intro 40451
mp 40045 4717 40452
intro 40453
dne 40454
mp 40043 40449 40455
intro 40456
mp 40037 4717 4717
intro 40458
intro 40459
mp 40045 4717 40460
intro 40461
dne 40462
mp 40037 40457 40463
intro 40464
mp 40046 4717 4717
intro 40466
intro 40467
mp 40048 4717 40468
intro 40469
dne 40470
mp 40046 40465 40471
intro 40472
mp 308 4717 4717
intro 40474
intro 40475
mp 40048 4717 40476
intro 40477
dne 40478
mp 308 40473 40479
intro 40480
mp 40049 40481 4717
mp 40081 4717 40482
intro 40483
gen 40484
mp 40051 40068 40485
intro 40486
dne 40487
gen 40488
gen 40489
gen 40490
gen 40491
mp 1178 40034 40492
intro 40493
imp 1161 40207
imp 33987 40495
all 40496
all 40497
imp 40498 89
all 40499
imp 40500 89
imp 451 40501
all 40502
= 25 17
imp 40504 89
all 40505
imp 40506 89
spec 40502 5 4717
spec 92 5 4717
mp 40507 40508 40509
intro 40510
= 169 420
imp 40512 89
all 40513
imp 40514 89
imp 40515 40495
all 40516
all 40517
imp 40518 89
all 40519
imp 40520 89
imp 1000 40521
imp 40502 40522
all 40523
= 2 17
imp 40525 89
all 40526
imp 40527 89
imp 236 1133
all 40529
all 40530
imp 40531 89
all 40532
imp 40533 89
imp 40528 40534
ind 40502
= 0 244
imp 40537 89
all 40538
imp 40539 89
imp 40540 89
imp 242 40541
imp 40542 89
imp 38981 40543
imp 236 40544
all 40545
all 40546
spec 40532 0 4717
= 169 17
imp 40549 89
all 40550
imp 40551 89
spec 181 5 4717
= 330 0
imp 40554 89
all 40555
imp 40556 89
imp 97 3839
imp 40557 40558
= 563 17
imp 40560 89
all 40561
imp 40562 89
imp 108 2684
imp 40563 40564
all 40565
spec 125 6 4717
spec 40566 0 40567
spec 40559 5 40568
mp 236 40569 4717
spec 97 5 4717
mp 40528 40570 40571
mp 40552 40553 40572
intro 40573
dne 40574
intro 40575
intro 40576
gen 40577
gen 40578
mp 40547 40548 40579
intro 40580
intro 40581
mp 40535 40536 40582
mp 451 4717 4717
= 169 531
imp 40585 89
all 40586
imp 40587 89
imp 1193 1091
imp 40588 40589
all 40590
all 40591
imp 40592 89
all 40593
imp 40594 89
imp 39274 89
all 40596
imp 1161 89
all 40598
imp 40599 89
= 511 244
imp 40601 89
all 40602
imp 40603 89
imp 40604 89
imp 242 40605
imp 40606 89
imp 40607 89
all 40608
imp 40609 89
all 40610
spec 746 252 4717
spec 40611 127 40612
spec 40600 5 40613
imp 39335 40281
imp 752 40615
all 40616
all 40617
imp 40618 89
all 40619
imp 40620 89
* 420 252
s 40622
= 169 40623
imp 40624 89
all 40625
imp 40626 89
* 1 40623
+ 40628 17
= 5 40629
imp 40630 89
all 40631
imp 40632 89
imp 40633 89
imp 40627 40634
imp 40635 89
imp 40378 40281
imp 399 40637
all 40638
all 40639
imp 40640 89
imp 40636 40641
imp 40642 89
imp 40643 89
all 40644
= 59 395
imp 40646 89
all 40647
imp 40648 89
imp 2655 40649
imp 308 40650
all 40651
* 531 395
s 40653
= 169 40654
imp 40655 89
all 40656
imp 40657 89
* 1 40654
+ 40659 17
= 5 40660
imp 40661 89
all 40662
imp 40663 89
imp 40664 89
imp 40658 40665
imp 40666 89
= 395 1186
imp 40668 89
all 40669
imp 40670 89
imp 40671 89
imp 1184 40672
imp 40673 89
= 112 1186
imp 40675 89
all 40676
imp 40677 89
imp 40678 89
imp 1184 40679
imp 40680 89
imp 40674 40681
imp 510 40682
all 40683
all 40684
imp 40685 89
imp 40667 40686
imp 40687 89
imp 40688 89
all 40689
imp 40690 89
imp 2655 40691
imp 40652 40692
imp 2593 40693
= 59 309
imp 40695 89
all 40696
imp 40697 89
imp 451 40698
imp 308 40699
all 40700
= 5 39844
imp 40702 89
all 40703
imp 40704 89
imp 40705 89
imp 39843 40706
imp 40707 89
= 309 39328
imp 40709 89
all 40710
imp 40711 89
imp 40712 89
imp 39326 40713
imp 40714 89
= 112 39328
imp 40716 89
all 40717
imp 40718 89
imp 40719 89
imp 39326 40720
imp 40721 89
imp 40715 40722
imp 1069 40723
all 40724
all 40725
imp 40726 89
imp 40708 40727
imp 40728 89
imp 40729 89
all 40730
imp 40731 89
imp 24599 40732
imp 40701 40733
imp 2982 40734
all 40735
= 400 1077
imp 40737 89
all 40738
imp 40739 89
imp 40740 89
imp 1075 40741
imp 40742 89
imp 40743 1091
imp 1069 40744
all 40745
all 40746
imp 40747 89
imp 1065 40748
imp 40749 89
imp 40750 89
all 40751
imp 40752 89
imp 451 40753
imp 1058 40754
imp 499 40755
all 40756
all 40757
spec 1107 5 4717
spec 40758 112 40759
spec 40736 17 40760
spec 40694 1 40761
mp 945 40762 4717
imp 24679 40649
imp 308 40764
spec 40765 1 4717
mp 308 40766 4717
imp 5384 108
imp 33095 40768
spec 124 112 38847
spec 40769 252 40770
mp 562 40771 4717
mp 32884 40772 4717
mp 24599 40767 40773
intro 40774
intro 40775
gen 40776
mp 952 40763 40777
= 1425 127
imp 40779 89
all 40780
imp 40781 89
imp 22395 108
imp 39475 40783
spec 124 395 38847
spec 40784 112 40785
* 420 309
s 40787
= 7 40788
imp 40789 89
all 40790
imp 40791 89
* 1 40788
+ 40793 5
= 400 40794
imp 40795 89
all 40796
imp 40797 89
imp 40798 89
imp 40792 40799
imp 40800 89
imp 40801 24791
imp 1193 32689
all 40803
= 8 1747
imp 40805 89
all 40806
imp 40807 89
imp 39832 40808
all 40809
all 40810
spec 1112 395 4717
spec 40811 252 40812
spec 40804 17 40813
spec 40802 1 40814
mp 39274 40815 4717
mp 24679 40786 40816
mp 40782 40817 4717
mp 562 40778 40818
imp 39358 40681
imp 35631 40820
all 40821
all 40822
imp 40823 89
all 40824
imp 40825 89
spec 40824 1 4717
imp 3551 89
= 395 39970
imp 40829 89
all 40830
imp 40831 89
imp 40832 89
imp 39969 40833
imp 40834 89
= 127 39970
imp 40836 89
all 40837
imp 40838 89
imp 40839 89
imp 39969 40840
imp 40841 89
imp 40835 40842
imp 3984 40843
= 252 39328
imp 40845 89
all 40846
imp 40847 89
imp 40848 89
imp 39326 40849
imp 40850 89
imp 40715 40851
imp 2551 40852
all 40853
spec 40854 5 4717
spec 40844 1 40855
mp 399 40856 4717
* 329 1747
s 40858
= 7 40859
imp 40860 89
all 40861
imp 40862 89
* 1 40859
+ 40864 5
= 2203 40865
imp 40866 89
all 40867
imp 40868 89
imp 40869 89
imp 40863 40870
imp 40871 89
imp 40872 40835
imp 3984 40873
imp 39382 40715
imp 2551 40875
all 40876
spec 40877 5 4717
spec 40874 1 40878
mp 399 40879 4717
mp 39335 40880 4717
mp 40378 40857 40881
intro 40882
spec 39477 252 39478
spec 6578 252 6579
mp 752 40885 4717
mp 32904 40884 40886
mp 40828 40887 4717
mp 399 40883 40888
mp 40281 4717 40889
intro 40890
* 6 400
s 40892
= 169 40893
imp 40894 89
all 40895
imp 40896 89
* 1 40893
+ 40898 17
= 127 40899
imp 40900 89
all 40901
imp 40902 89
imp 40903 89
imp 40897 40904
imp 40905 89
subst 1406 5 252 4717 28429
* 748 511
s 40908
= 7 40909
imp 40910 89
all 40911
imp 40912 89
* 1 40909
+ 40914 5
= 1747 40915
imp 40916 89
all 40917
imp 40918 89
imp 40919 89
imp 40913 40920
imp 40921 89
* 2281 400
s 40923
= 7 40924
imp 40925 89
all 40926
imp 40927 89
* 1 40924
+ 40929 5
= 127 40930
imp 40931 89
all 40932
imp 40933 89
imp 40934 89
imp 40928 40935
imp 40936 89
= 563 40909
imp 40938 89
all 40939
imp 40940 89
+ 40914 127
= 1747 40942
imp 40943 89
all 40944
imp 40945 89
imp 40946 89
imp 40941 40947
imp 40948 89
* 2281 1747
s 40950
= 2059 40951
imp 40952 89
all 40953
imp 40954 89
* 1 40951
+ 40956 252
= 2203 40957
imp 40958 89
all 40959
imp 40960 89
imp 40961 89
imp 40955 40962
imp 40963 89
= 7 40951
imp 40965 89
all 40966
imp 40967 89
+ 40956 5
= 2203 40969
imp 40970 89
all 40971
imp 40972 89
imp 40973 89
imp 40968 40974
imp 40975 89
imp 40976 4781
imp 40964 40977
* 2952 2203
s 40979
= 169 40980
imp 40981 89
all 40982
imp 40983 89
* 1 40980
+ 40985 17
= 1721 40986
imp 40987 89
all 40988
imp 40989 89
imp 40990 89
imp 40984 40991
imp 40992 89
= 7 40980
imp 40994 89
all 40995
imp 40996 89
+ 40985 5
= 1721 40998
imp 40999 89
all 41000
imp 41001 89
imp 41002 89
imp 40997 41003
imp 41004 89
imp 41005 104
imp 40993 41006
all 41007
* 329 1721
s 41009
= 169 41010
imp 41011 89
all 41012
imp 41013 89
* 1 41010
+ 41015 17
= 2161 41016
imp 41017 89
all 41018
imp 41019 89
imp 41020 89
imp 41014 41021
imp 41022 89
= 7 41010
imp 41024 89
all 41025
imp 41026 89
+ 41015 5
= 2161 41028
imp 41029 89
all 41030
imp 41031 89
imp 41032 89
imp 41027 41033
imp 41034 89
imp 41035 104
imp 41023 41036
all 41037
all 41038
= 2159 664
imp 41040 89
all 41041
imp 41042 89
imp 41043 89
imp 662 41044
imp 41045 89
= 2159 676
imp 41047 89
all 41048
imp 41049 89
imp 41050 89
imp 675 41051
imp 41052 89
imp 41053 104
imp 41046 41054
all 41055
all 41056
all 41057
spec 689 511 4717
spec 41058 400 41059
spec 41039 252 41060
spec 41008 112 41061
spec 40978 1 41062
mp 40949 41063 4717
mp 40922 41064 4717
subst 40937 112 1 41065 4717
intro 41066
* 6 1747
s 41068
= 169 41069
imp 41070 89
all 41071
imp 41072 89
* 1 41069
+ 41074 17
= 2203 41075
imp 41076 89
all 41077
imp 41078 89
imp 41079 89
imp 41073 41080
imp 41081 89
subst 1674 252 5 40907 24626
subst 41082 5 252 41083 4717
mp 40922 41067 41084
subst 40906 252 5 40907 41085
mp 40281 4717 41086
intro 41087
mp 40828 40891 41088
intro 41089
dne 41090
intro 41091
intro 41092
gen 41093
gen 41094
mp 40618 40827 41095
intro 41096
intro 41097
mp 40640 4717 4717
intro 41099
intro 41100
mp 40642 4717 41101
intro 41102
dne 41103
mp 40640 41098 41104
intro 41105
mp 40636 4717 4717
intro 41107
intro 41108
mp 40642 4717 41109
intro 41110
dne 41111
mp 40636 41106 41112
intro 41113
mp 40643 41114 4717
mp 40826 4717 41115
intro 41116
gen 41117
mp 40645 40819 41118
intro 41119
dne 41120
mp 40621 4717 41121
intro 41122
gen 41123
mp 40597 40614 41124
intro 41125
dne 41126
mp 40595 4717 41127
intro 41128
gen 41129
mp 40500 40584 41130
intro 41131
dne 41132
intro 41133
= 25 168
imp 41135 89
all 41136
imp 41137 89
imp 186 108
imp 41138 41139
spec 124 193 38847
spec 41140 17 41141
spec 102 1 4717
mp 102 41142 41143
mp 1000 41144 4717
mp 451 41134 41145
intro 41146
intro 41147
gen 41148
mp 40524 40583 41149
mp 40503 40511 41150
intro 41151
intro 41152
intro 41153
gen 41154
gen 41155
gen 41156
gen 41157
mp 1146 40494 41158
intro 41159
mp 248 4717 4717
intro 41161
intro 41162
mp 250 4717 41163
intro 41164
dne 41165
+ 5 243
= 41167 127
spec 33093 243 4717
* 5 658
+ 17 41170
= 41171 1
subst 1679 127 244 4717 24631
spec 31631 243 31632
subst 41172 244 127 41173 41174
mp 41168 41169 41175
intro 41176
mp 33095 4717 41177
intro 41178
gen 41179
mp 247 41166 41180
intro 41181
dne 41182
intro 41183
gen 41184
gen 41185
gen 41186
gen 41187
mp 1113 41160 41188
intro 41189
s 37448
* 41191 1
* 40623 17
s 41193
= 41192 41194
imp 41195 89
all 41196
imp 41197 89
imp 1360 41198
all 41199
imp 41200 89
all 41201
imp 204 949
imp 308 41203
all 41204
* 6 395
s 41206
* 41207 1
* 39261 17
s 41209
= 41208 41210
imp 41211 89
all 41212
imp 41213 89
imp 1000 41214
all 41215
imp 41216 89
all 41217
imp 41218 89
imp 41205 41219
imp 945 41220
spec 1017 17 4717
spec 41221 5 41222
mp 499 41223 4717
mp 1058 41224 4717
= 330 40623
imp 41226 89
all 41227
imp 41228 89
+ 40628 112
= 5 41230
imp 41231 89
all 41232
imp 41233 89
imp 41234 89
imp 41229 41235
imp 41236 89
imp 1161 40281
imp 399 41238
all 41239
all 41240
imp 41241 89
imp 41237 41242
imp 41243 89
imp 41244 89
all 41245
imp 41246 89
* 658 5
s 41248
* 657 252
+ 41250 17
* 41249 41251
+ 252 41252
= 41253 664
imp 41254 89
all 41255
imp 41256 89
imp 41257 89
imp 662 41258
imp 41259 89
* 40654 112
s 41261
* 40653 309
+ 41263 127
* 41262 41264
+ 309 41265
= 41266 1077
imp 41267 89
all 41268
imp 41269 89
imp 41270 89
imp 1075 41271
imp 41272 89
imp 1084 41273
imp 1069 41274
all 41275
all 41276
imp 41277 89
imp 41260 41278
imp 41279 89
s 643
* 237 127
+ 41282 5
* 41281 41283
+ 127 41284
spec 41245 41285 4717
= 25 657
imp 41287 89
all 41288
imp 41289 89
imp 121 6577
spec 175 5 4717
spec 41291 237 41292
= 128 657
imp 41294 89
all 41295
imp 41296 89
= 25 127
imp 41298 89
all 41299
imp 41300 89
imp 5384 121
imp 32838 41302
spec 33464 112 33465
spec 41303 237 41304
mp 41301 41305 4717
+ 23167 1
= 41307 657
imp 41308 89
all 41309
imp 41310 89
= 128 23167
imp 41312 89
all 41313
imp 41314 89
= 1435 22462
imp 41316 89
all 41317
imp 41318 89
= 28099 5
imp 41320 89
all 41321
imp 41322 89
imp 41323 5384
imp 41319 41324
spec 5427 24030 5428
spec 41325 237 41326
= 112 24030
imp 4781 5384
spec 110 112 4717
spec 41329 24030 41330
refl 24030
law 41332
subst 24028 24030 112 27695 41333
mp 41328 41331 41334
mp 41315 41327 41335
= 28099 421
imp 41337 89
all 41338
imp 41339 89
imp 5384 41340
imp 37337 41341
= 304 531
imp 41343 89
all 41344
imp 41345 89
= 28183 532
imp 41347 89
all 41348
imp 41349 89
imp 108 41350
imp 41346 41351
all 41352
= 28183 148
imp 41354 89
all 41355
imp 41356 89
imp 108 41357
imp 499 41358
all 41359
all 41360
spec 157 51 4717
spec 41361 168 41362
spec 41353 112 41363
spec 41342 112 41364
spec 483 17 4717
mp 37333 41365 41366
mp 27735 41367 27768
mp 41311 41336 41368
mp 41297 41306 41369
mp 41290 41293 41370
mp 662 4717 41371
* 1 41283
+ 41373 127
* 41374 238
+ 41375 5
= 41285 41376
spec 41255 41374 4717
s 1032
* 41379 41251
+ 252 41380
* 1 41251
+ 41382 252
* 41383 658
+ 41384 17
= 41381 41385
* 40623 1
s 41387
* 40622 395
+ 41389 5
* 41388 41390
+ 395 41391
* 1 41390
+ 41393 395
* 41394 40623
+ 41395 5
= 41392 41396
all 41397
* 40654 1
s 41399
* 40653 17
+ 41401 5
* 41400 41402
+ 17 41403
* 1 41402
+ 41405 17
* 41406 40654
+ 41407 5
= 41404 41408
all 41409
all 41410
spec 1030 237 4717
spec 41411 127 41412
spec 41398 5 41413
spec 41386 1 41414
mp 41377 41378 41415
intro 41416
mp 41257 41372 41417
intro 41418
mp 41260 4717 41419
* 1071 1
= 41421 41265
imp 41422 89
all 41423
imp 41424 89
* 39807 1
= 41426 5
imp 41427 89
all 41428
imp 41429 89
+ 400 5
= 41431 39844
imp 41432 89
all 41433
imp 41434 89
imp 41435 89
imp 39843 41436
imp 41437 89
imp 41430 41438
imp 39851 41439
+ 41389 112
* 41194 41441
= 169 39853
imp 41443 89
all 41444
imp 41445 89
+ 39858 17
= 511 41447
imp 41448 89
all 41449
imp 41450 89
imp 41451 89
imp 41446 41452
imp 41453 89
* 39853 1
= 41455 5
imp 41456 89
all 41457
imp 41458 89
+ 511 5
= 41460 41447
imp 41461 89
all 41462
imp 41463 89
imp 41464 89
imp 41446 41465
imp 41466 89
imp 41459 41467
imp 41454 41468
all 41469
= 169 40386
imp 41471 89
all 41472
imp 41473 89
+ 40391 17
= 1747 41475
imp 41476 89
all 41477
imp 41478 89
imp 41479 89
imp 41474 41480
imp 41481 89
* 40386 1
= 41483 5
imp 41484 89
all 41485
imp 41486 89
+ 1747 5
= 41488 41475
imp 41489 89
all 41490
imp 41491 89
imp 41492 89
imp 41474 41493
imp 41494 89
imp 41487 41495
imp 41482 41496
all 41497
all 41498
= 2203 664
imp 41500 89
all 41501
imp 41502 89
imp 41503 89
imp 662 41504
imp 41505 89
+ 2203 5
= 41507 664
imp 41508 89
all 41509
imp 41510 89
imp 41511 89
imp 662 41512
imp 41513 89
imp 1036 41514
imp 41506 41515
all 41516
all 41517
all 41518
spec 1050 395 4717
spec 41519 252 41520
spec 41499 5 41521
spec 41470 1 41522
spec 41440 41442 41523
mp 1084 41524 4717
= 41421 41262
imp 41526 89
all 41527
imp 41528 89
* 748 309
s 41530
* 41531 127
s 41532
= 41426 41533
imp 41534 89
all 41535
imp 41536 89
* 41533 5
= 41426 41538
imp 41539 89
all 41540
imp 41541 89
imp 41537 41542
= 41455 17
imp 41544 89
all 41545
imp 41546 89
= 41455 69
imp 41548 89
all 41549
imp 41550 89
imp 41547 41551
all 41552
spec 893 41191 4717
spec 41553 41194 41554
spec 41543 41441 41555
* 6 309
s 41557
* 41558 1
= 41559 41533
imp 41560 89
all 41561
imp 41562 89
imp 20728 41563
spec 41564 5 4717
mp 1069 41565 4717
mp 41529 41556 41566
mp 41425 41525 41567
intro 41568
intro 41569
gen 41570
gen 41571
mp 41277 41420 41572
intro 41573
mp 41280 41286 41574
intro 41575
mp 41247 4717 41576
intro 41577
gen 41578
mp 41202 41225 41579
intro 41580
dne 41581
intro 41582
intro 41583
intro 41584
gen 41585
gen 41586
gen 41587
gen 41588
mp 1108 41190 41589
intro 41590
mp 662 4717 4717
intro 41592
intro 41593
mp 670 4717 41594
intro 41595
dne 41596
mp 662 4717 41597
mp 668 4717 4717
intro 41599
intro 41600
mp 670 4717 41601
intro 41602
dne 41603
+ 395 17
= 41605 41230
imp 41606 89
all 41607
imp 41608 89
= 41387 17
imp 41610 89
all 41611
+ 309 112
+ 40659 127
= 41613 41614
imp 41615 89
all 41616
imp 41617 89
* 8 40623
+ 41619 112
= 41605 41620
spec 41616 8 4717
* 18 40654
+ 41623 127
= 34026 41624
* 5 40623
+ 41626 112
subst 1669 395 41627 4717 8372
* 17 40654
+ 41629 127
+ 41630 1
= 41631 41624
* 40654 5
= 1 41633
refl 41387
law 41635
subst 41634 41387 17 4717 41636
subst 1387 17 41387 41637 25597
+ 41630 41633
= 41639 1
* 1 31945
* 5 31945
+ 253 112
+ 41642 41643
+ 5 41644
+ 31608 41645
+ 41641 41646
+ 1 41647
= 1 41624
= 41624 1
+ 41642 253
+ 5 41651
+ 31608 41652
+ 41641 41653
+ 1 41654
+ 41655 112
* 5 31952
* 17 31952
+ 41658 36384
+ 17 41659
+ 691 41660
+ 41657 41661
+ 5 41662
+ 41663 127
= 41664 1
+ 41654 112
+ 1 41666
+ 41662 127
+ 5 41668
= 41669 8
= 41668 1
+ 41653 112
+ 41641 41672
+ 41661 127
+ 41657 41674
+ 41657 1
= 41675 41676
= 41674 1
+ 41652 112
+ 31608 41679
+ 41660 127
+ 691 41681
= 41682 31615
= 41681 1
+ 41651 112
+ 5 41685
+ 41659 127
+ 17 41687
= 41688 25
+ 41659 1
+ 36384 1
+ 41658 41691
= 41690 41692
* 112 32078
+ 41694 5
+ 41695 1
+ 41694 8
= 41696 41697
all 41698
spec 23 41642 4717
spec 41699 253 41700
spec 41693 112 41701
refl 41686
law 41703
subst 41689 41685 41644 41702 41704
+ 41660 1
+ 17 41690
= 41706 41707
+ 112 8
= 159 41709
all 41710
spec 23 5 4717
spec 41711 41651 41712
spec 41708 112 41713
subst 41684 41686 41645 41705 41714
refl 41680
law 41716
subst 41683 41679 41645 41715 41717
+ 41661 1
+ 691 41706
= 41719 41720
spec 31686 41652 31687
spec 41721 112 41722
subst 41678 41680 41646 41718 41723
refl 41673
law 41725
subst 41677 41672 41646 41724 41726
+ 41662 1
+ 41657 41719
= 41728 41729
* 17 32078
+ 41731 5
+ 41732 1
+ 41731 8
= 41733 41734
all 41735
spec 23 41641 4717
spec 41736 41653 41737
spec 41730 112 41738
subst 41671 41673 41647 41727 41739
refl 41667
law 41741
subst 41670 41666 41647 41740 41742
+ 41663 1
+ 5 41728
= 41744 41745
spec 22 41654 27294
spec 41746 112 41747
subst 41665 41667 41648 41743 41748
= 41624 27671
= 41623 1
+ 31945 252
+ 51 41752
* 13 41753
+ 5 17
+ 31952 395
+ 51 41756
* 41755 41757
= 41758 1
+ 41641 31608
+ 1 41760
+ 41761 41652
+ 41657 691
+ 5 41763
+ 41764 41660
= 41765 1
+ 41760 41652
+ 1 41767
+ 41763 41660
+ 5 41769
= 41770 8
+ 41763 1
+ 41657 31615
= 41772 41773
spec 41736 31608 41737
spec 41774 41652 41775
refl 41768
law 41777
subst 41771 41767 41654 41776 41778
+ 41764 1
+ 5 41772
= 41780 41781
spec 22 41760 27294
spec 41782 41652 41783
subst 41766 41768 41655 41779 41784
* 1 41753
* 5 41753
+ 41786 41787
* 5 41757
* 17 41757
+ 41789 41790
= 41791 1
+ 41761 41787
+ 41764 41790
= 41794 41780
= 41790 1
* 5 51
* 5 41752
+ 41797 41798
* 17 41756
+ 32450 41800
= 41801 1
+ 5 41798
+ 17 41800
= 41804 25
+ 31952 1
* 17 41806
+ 41658 70
= 41807 41808
* 112 8
+ 148 882
= 41810 41811
all 41812
spec 74 5 4717
spec 41813 31945 41814
spec 41809 252 41815
refl 41803
law 41817
subst 41805 41798 41651 41816 41818
+ 1 41800
= 41801 41820
refl 41799
law 41822
subst 41821 41797 5 35579 41823
subst 41802 41803 41652 41819 41824
* 17 304
+ 32450 70
= 41826 41827
spec 41813 51 41814
spec 41828 41752 41829
subst 41796 41799 41652 41825 41830
refl 41793
law 41832
subst 41795 41787 41652 41831 41833
+ 1 41790
= 41791 41835
= 41789 1
* 1 41752
+ 52 41838
* 5 41756
+ 41797 41840
= 41841 1
+ 1 41838
+ 5 41840
= 41844 8
* 5 41806
+ 41657 59
= 41846 41847
spec 74 1 4717
spec 73 31945 41849
spec 41848 252 41850
refl 41843
law 41852
subst 41845 41838 41760 41851 41853
+ 1 41840
= 41841 41855
spec 53 1 4717
refl 41839
law 41858
subst 41856 52 1 41857 41859
subst 41842 41843 41761 41854 41860
* 5 304
+ 41797 59
= 41862 41863
spec 73 51 41849
spec 41864 41752 41865
subst 41837 41839 41761 41861 41866
refl 41788
law 41868
subst 41836 41786 41761 41867 41869
subst 41792 41793 41762 41834 41870
* 41755 1
+ 59 70
= 41872 41873
spec 80 1 4717
spec 79 5 41875
spec 41874 41753 41876
subst 41759 41788 41762 41871 41877
subst 41759 41762 41655 41785 41878
* 13 40623
* 41755 40654
= 41881 41872
= 40654 1
+ 41752 51
+ 41756 51
= 41885 1
+ 51 252
+ 31945 41887
+ 31952 304
+ 51 41806
= 41889 41890
+ 32078 8
+ 32078 1
+ 5 41893
= 41892 41894
all 41895
spec 34 31945 4717
spec 41896 51 41897
spec 41891 252 41898
+ 31945 35914
+ 395 51
+ 31952 41901
= 41902 41806
spec 31827 51 31828
refl 41900
law 41905
subst 41903 35914 41887 41904 41906
+ 41756 1
+ 31952 1430
= 41908 41909
+ 32078 5
+ 41911 1
= 41912 41892
all 41913
spec 23 31945 4717
spec 41914 252 41915
spec 41910 51 41916
subst 41886 41900 41888 41907 41917
subst 41886 41888 41753 41899 41918
s 41752
= 1 41885
+ 41752 0
s 41922
+ 41756 0
s 41924
= 41925 193
add0 41752
law 41927
refl 41923
law 41929
subst 41926 41922 41752 41928 41930
addS 41752 0
law 41932
subst 41886 41923 41920 41931 41933
refl 41884
law 41935
subst 41921 41884 41920 41934 41936
= 40654 193
= 40653 1
* 35901 252
* 41887 395
= 41941 1
+ 252 31945
spec 31827 31945 31828
+ 22462 31945
+ 22465 31952
+ 1 31952
= 41946 41947
refl 41945
law 41949
subst 41948 22462 252 28388 41950
* 41887 1
+ 55 31461
= 41952 41953
spec 26914 127 26915
spec 41954 252 41955
subst 41942 41945 41943 41951 41956
subst 41942 41943 41752 41944 41957
= 40653 31660
= 531 1
= 1 35914
= 35914 1
= 35505 193
refl 27681
law 41964
subst 41963 27680 127 28416 41965
addS 127 0
law 41967
subst 41962 27681 420 41966 41968
refl 27675
law 41970
subst 41961 27675 420 41969 41971
subst 41960 27675 35901 35917 41972
refl 40622
law 41974
subst 41959 420 35901 41973 41975
subst 41939 41940 41752 41958 41976
refl 40623
law 41978
subst 41938 40622 41752 41977 41979
subst 41883 41920 41884 41937 41980
subst 41883 41884 41753 41919 41981
refl 41880
law 41983
subst 41882 40623 41753 41982 41984
= 41623 40659
spec 31631 1 31632
refl 41619
law 41988
subst 41986 8 13 41987 41989
subst 41751 41880 41754 41985 41990
subst 41751 41754 41655 41879 41991
refl 41620
law 41993
subst 41750 41619 41655 41992 41994
subst 41650 41656 41648 41749 41995
subst 41649 41620 41648 41996 41994
+ 41645 41761
+ 36384 127
+ 41658 41999
+ 17 42000
+ 42001 41764
= 42002 1
+ 31608 41644
+ 41641 42004
+ 1 42005
+ 5 42006
+ 691 42000
+ 41657 42008
+ 5 42009
+ 17 42010
= 42011 1
+ 5 42005
+ 1 42013
+ 17 42009
+ 5 42015
= 42016 8
= 42015 1
+ 5 42004
+ 41641 42019
+ 17 42008
+ 41657 42021
= 42022 41676
+ 17 31615
= 42024 31681
+ 5 113
= 41709 42026
all 42027
spec 34 5 4717
spec 42028 31608 42029
spec 42025 41644 42030
refl 42020
law 42032
subst 42023 42019 41646 42031 42033
+ 17 41676
+ 41657 25
= 42035 42036
spec 42028 41641 42029
spec 42037 42004 42038
subst 42018 42020 41647 42034 42039
refl 42014
law 42041
subst 42017 42013 41647 42040 42042
spec 42028 1 42029
spec 32 42005 42044
subst 42012 42014 41648 42043 42045
+ 41644 41761
+ 5 42047
+ 42000 41764
+ 17 42049
= 42050 25
= 42049 1
+ 31608 41643
+ 41641 42053
+ 1 42054
+ 41642 42055
+ 691 41999
+ 41657 42057
+ 5 42058
+ 41658 42059
= 42060 1
+ 41642 42054
+ 1 42062
+ 41658 42058
+ 5 42064
= 42065 8
= 42064 1
+ 41642 42053
+ 41641 42068
+ 41658 42057
+ 41657 42070
= 42071 41676
+ 41658 31615
+ 41658 1
+ 691 42074
= 42073 42075
+ 41694 1
+ 5 42077
= 41697 42078
all 42079
spec 34 41642 4717
spec 42080 31608 42081
spec 42076 41643 42082
refl 42069
law 42084
subst 42072 42068 42004 42083 42085
+ 41658 41676
+ 41657 42074
= 42087 42088
spec 42080 41641 42081
spec 42089 42053 42090
subst 42067 42069 42005 42086 42091
refl 42063
law 42093
subst 42066 42062 42005 42092 42094
+ 41658 8
+ 5 42074
= 42096 42097
spec 42080 1 42081
spec 42098 42054 42099
subst 42061 42063 42006 42095 42100
+ 41643 41761
+ 41642 42102
+ 41999 41764
+ 41658 42104
= 42105 42074
= 42104 1
+ 31608 112
+ 41641 42108
+ 1 42109
+ 253 42110
+ 691 127
+ 41657 42112
+ 5 42113
+ 36384 42114
= 42115 1
+ 253 42109
+ 1 42117
+ 36384 42113
+ 5 42119
= 42120 8
= 42119 1
+ 253 42108
+ 41641 42123
+ 36384 42112
+ 41657 42125
= 42126 41676
+ 36384 31615
+ 691 41691
= 42128 42129
+ 38061 8
+ 38061 1
+ 5 42132
= 42131 42133
all 42134
spec 34 253 4717
spec 42135 31608 42136
spec 42130 112 42137
refl 42124
law 42139
subst 42127 42123 42053 42138 42140
+ 36384 41676
+ 41657 41691
= 42142 42143
spec 42135 41641 42136
spec 42144 42108 42145
subst 42122 42124 42054 42141 42146
refl 42118
law 42148
subst 42121 42117 42054 42147 42149
+ 36384 8
+ 5 41691
= 42151 42152
spec 42135 1 42136
spec 42153 42109 42154
subst 42116 42118 42055 42150 42155
+ 112 41761
+ 253 42157
+ 127 41764
+ 36384 42159
= 42160 41691
= 42159 1
+ 112 41760
+ 1 42163
+ 127 41763
+ 5 42165
= 42166 8
= 42165 1
+ 112 31608
+ 41641 42169
+ 127 691
+ 41657 42171
= 42172 41676
spec 27672 31608 27673
refl 42170
law 42175
subst 42173 42169 42108 42174 42176
+ 127 41676
+ 41657 128
= 42178 42179
+ 252 8
+ 5 1435
= 42181 42182
all 42183
spec 34 112 4717
spec 42184 41641 42185
spec 42180 31608 42186
subst 42168 42170 42109 42177 42187
refl 42164
law 42189
subst 42167 42163 42109 42188 42190
spec 42184 1 42185
spec 35908 41760 42192
subst 42162 42164 42110 42191 42193
refl 42158
law 42195
subst 42161 42157 42110 42194 42196
+ 41999 1
+ 36384 128
= 42198 42199
+ 38061 5
+ 42201 1
= 42202 42131
all 42203
spec 23 253 4717
spec 42204 112 42205
spec 42200 41761 42206
subst 42107 42158 42111 42197 42207
subst 42107 42111 42055 42156 42208
refl 42103
law 42210
subst 42106 42102 42055 42209 42211
+ 42000 1
+ 41658 42198
= 42213 42214
spec 41699 41643 41700
spec 42215 41761 42216
subst 42052 42103 42056 42212 42217
subst 42052 42056 42006 42101 42218
refl 42048
law 42220
subst 42051 42047 42006 42219 42221
+ 42001 1
+ 17 42213
= 42223 42224
spec 41711 41644 41712
spec 42225 41761 42226
subst 42003 42048 42007 42222 42227
subst 42003 42007 41648 42046 42228
+ 41645 41387
+ 42001 41633
= 42231 42223
= 41633 1
* 41753 1
* 41757 5
= 42235 1
* 41752 1
+ 55 42237
* 41756 5
+ 218 42239
= 42240 1
+ 1 42237
+ 5 42239
= 42243 8
= 42239 1
* 31945 1
+ 42246 31461
* 31952 5
+ 42248 8711
= 42249 1
+ 41641 31461
+ 41657 8711
= 42252 41676
refl 42251
law 42254
subst 42253 31461 31608 31663 42255
= 42249 31841
= 42248 1
* 127 31608
* 252 691
= 42260 1
* 8568 252
* 253 1
* 5 31461
= 42263 42264
spec 85 127 35791
spec 42265 252 42266
* 32472 252
* 20843 395
= 42269 31660
spec 32059 1 32060
refl 42268
law 42272
subst 42270 32472 8568 42271 42273
= 1 42269
spec 32123 1 32124
spec 35804 252 42276
subst 42275 42268 42259 42277 42273
subst 42261 42268 42262 42274 42278
subst 42261 42262 41641 42267 42279
* 127 31461
* 252 8711
= 42282 31461
refl 42281
law 42284
subst 42283 31461 31608 31663 42285
spec 32138 1 32139
subst 42258 42281 42259 42286 42287
subst 42258 42259 41641 42280 42288
refl 42247
law 42290
subst 42257 42246 41641 42289 42291
subst 42250 42251 41760 42256 42292
* 41756 1
+ 32136 31659
= 42294 42295
* 41911 1
* 32078 1
+ 42298 59
= 42297 42299
all 42300
spec 80 31945 4717
spec 42301 252 42302
spec 42296 1 42303
subst 42245 42247 41760 42293 42304
refl 42242
law 42306
subst 42244 42237 41760 42305 42307
+ 1 42239
= 42240 42309
refl 42238
law 42311
subst 42310 55 1 27305 42312
subst 42241 42242 41761 42308 42313
* 41757 1
+ 55 42294
= 42315 42316
spec 26914 41752 26915
spec 42317 1 42318
subst 42236 42238 41761 42314 42319
= 41633 64
subst 42321 40623 41753 41982 41636
subst 42233 42234 41761 42320 42322
refl 42230
law 42324
subst 42232 41387 41761 42323 42325
+ 1 41633
= 41639 42327
= 41630 1
= 41630 27671
= 41629 1
= 41629 70
refl 41626
law 42333
subst 42332 40623 41753 41982 42334
subst 42331 41787 41652 41831 42335
refl 41627
law 42337
subst 42330 41626 41652 42336 42338
subst 42329 41679 41645 41715 42339
+ 41627 41387
refl 42341
law 42342
subst 42328 41627 41645 42340 42343
subst 41640 42230 41998 42326 42344
subst 41640 41998 41648 42229 42345
subst 41640 41648 41620 41997 42346
subst 41632 41387 17 41638 42347
subst 41625 41627 395 41628 42348
mp 41621 41622 42349
intro 42350
mp 41618 4717 42351
intro 42352
gen 42353
mp 41612 4717 42354
intro 42355
dne 42356
mp 41609 4717 42357
intro 42358
gen 42359
mp 667 41604 42360
intro 42361
dne 42362
mp 1041 41598 42363
intro 42364
intro 42365
intro 42366
gen 42367
gen 42368
gen 42369
gen 42370
gen 42371
mp 1051 41591 42372
intro 42373
* 422 1553
+ 112 42375
= 42376 1
* 1 355
* 1 30837
* 112 112
* 17 42380
* 1 42381
+ 17 30837
+ 5 42383
+ 42382 42384
+ 42379 42385
+ 42378 42386
+ 64 42387
* 5 1553
+ 42389 112
* 42390 420
+ 42391 17
= 1 42392
= 42392 1
+ 42382 42383
+ 42379 42395
+ 42378 42396
+ 64 42397
+ 42398 5
* 5 31978
* 5 29058
* 127 127
* 112 42402
* 5 42403
+ 112 29058
+ 42404 42405
+ 42401 42406
+ 42400 42407
+ 1307 42408
+ 42409 17
= 42410 1
+ 42397 5
+ 64 42412
+ 42408 17
+ 1307 42414
= 42415 33921
= 42414 1
+ 42396 5
+ 42378 42418
+ 42407 17
+ 42400 42420
+ 42400 1
= 42421 42422
= 42420 1
+ 42395 5
+ 42379 42425
+ 42406 17
+ 42401 42427
+ 42401 1
= 42428 42429
= 42427 1
+ 42383 5
+ 42382 42432
+ 42405 17
+ 42404 42434
+ 42404 1
= 42435 42436
= 42434 1
+ 5 30837
+ 17 42439
+ 112 25
+ 17 113
= 42441 42442
spec 35909 5 35910
spec 42443 30837 42444
+ 30837 5
+ 17 42446
+ 29058 17
+ 112 42448
= 42449 113
+ 1 29058
= 30851 42451
spec 15 30837 4717
spec 42452 5 42453
refl 42447
law 42455
subst 42450 42446 42439 42454 42456
+ 42405 1
+ 112 30851
= 42458 42459
spec 35926 30837 35927
spec 42460 5 42461
subst 42438 42447 42440 42457 42462
subst 42438 42440 42384 42445 42463
refl 42433
law 42465
subst 42437 42432 42384 42464 42466
+ 42406 1
+ 42404 42458
= 42468 42469
* 252 252
* 127 42471
* 17 42472
+ 42473 5
+ 42474 1
+ 42473 8
= 42475 42476
all 42477
spec 23 42382 4717
spec 42478 42383 42479
spec 42470 5 42480
subst 42431 42433 42385 42467 42481
refl 42426
law 42483
subst 42430 42425 42385 42482 42484
+ 42407 1
+ 42401 42468
= 42486 42487
+ 31957 1
+ 31946 8
= 42489 42490
all 42491
spec 23 42379 4717
spec 42492 42395 42493
spec 42488 5 42494
subst 42424 42426 42386 42485 42495
refl 42419
law 42497
subst 42423 42418 42386 42496 42498
+ 42408 1
+ 42400 42486
= 42500 42501
* 17 1219
+ 42503 5
+ 42504 1
+ 42503 8
= 42505 42506
all 42507
spec 23 42378 4717
spec 42508 42396 42509
spec 42502 5 42510
subst 42417 42419 42387 42499 42511
refl 42413
law 42513
subst 42416 42412 42387 42512 42514
+ 42409 1
+ 1307 42500
= 42516 42517
+ 42446 1
+ 30837 8
= 42519 42520
all 42521
spec 23 64 4717
spec 42522 42397 42523
spec 42518 5 42524
subst 42411 42413 42388 42515 42525
= 42392 42
= 42391 1
+ 42379 17
+ 64 42529
* 42530 27667
+ 42401 112
+ 1307 42532
* 42533 35901
= 42534 1
+ 64 42378
+ 42536 42396
+ 1307 42400
+ 42538 1
+ 1307 42422
= 42539 42540
spec 42522 42378 42523
spec 42541 42396 42542
* 64 27667
* 42529 27667
+ 42544 42545
* 1307 35901
* 42532 35901
+ 42547 42548
= 42549 1
+ 42536 42545
+ 42538 42548
= 42552 42539
= 42548 1
+ 42379 42382
+ 42555 42383
+ 42401 42404
+ 42557 1
+ 42401 42436
= 42558 42559
spec 42492 42382 42493
spec 42560 42383 42561
* 42379 27667
* 17 27667
+ 42563 42564
* 42401 35901
* 112 35901
+ 42566 42567
= 42568 1
+ 42555 42564
+ 42557 42567
= 42571 42558
= 42567 1
+ 32450 30837
+ 32452 29058
= 42575 42451
refl 42574
law 42577
subst 42576 32450 17 32458 42578
spec 32470 112 32477
subst 42573 42574 42383 42579 42580
refl 42570
law 42582
subst 42572 42564 42383 42581 42583
+ 1 42567
= 42568 42585
= 42566 1
* 42379 51
* 42379 112
+ 42588 42589
* 42401 51
* 42401 127
+ 42591 42592
= 42593 1
+ 42379 42589
+ 42401 42592
= 42596 42429
= 42592 1
* 30837 112
* 1 42599
* 29058 127
* 5 42601
= 42602 59
* 29058 1
* 112 32472
= 42604 42605
spec 32009 112 32010
spec 42606 112 42607
refl 42600
law 42609
subst 42603 42599 42381 42608 42610
* 42401 1
* 5 42604
= 42612 42613
spec 85 30837 35791
spec 42614 112 42615
subst 42598 42600 42382 42611 42616
refl 42595
law 42618
subst 42597 42589 42382 42617 42619
+ 1 42592
= 42593 42621
spec 53 42379 4717
refl 42590
law 42624
subst 42622 42588 42379 42623 42625
subst 42594 42595 42555 42620 42626
* 42401 304
+ 42591 42612
= 42628 42629
* 31946 8
* 31946 5
* 31946 1
+ 42632 42633
= 42631 42634
all 42635
spec 74 42379 4717
spec 42636 51 42637
spec 42630 112 42638
subst 42587 42590 42555 42627 42639
refl 42565
law 42641
subst 42586 42563 42555 42640 42642
subst 42569 42570 42556 42584 42643
* 42532 1
+ 42612 882
= 42645 42646
* 31957 1
+ 42633 59
= 42648 42649
all 42650
spec 80 42379 4717
spec 42651 17 42652
spec 42647 27667 42653
subst 42554 42565 42556 42644 42654
subst 42554 42556 42396 42562 42655
refl 42551
law 42657
subst 42553 42545 42396 42656 42658
+ 1 42548
= 42549 42660
= 42547 1
* 64 51
* 64 112
+ 42663 42664
* 1307 51
* 1307 127
+ 42666 42667
= 42668 1
+ 64 42664
+ 1307 42667
= 42671 33921
* 1307 1
* 5 70
= 42673 42674
spec 85 5 35791
spec 42675 112 42676
refl 42670
law 42678
subst 42672 42664 42378 42677 42679
+ 1 42667
= 42668 42681
spec 53 64 4717
refl 42665
law 42684
subst 42682 42663 64 42683 42685
subst 42669 42670 42536 42680 42686
* 1307 304
+ 42666 42673
= 42688 42689
* 30837 8
* 30837 5
* 30837 1
+ 42692 42693
= 42691 42694
all 42695
spec 74 64 4717
spec 42696 51 42697
spec 42690 112 42698
subst 42662 42665 42536 42687 42699
refl 42546
law 42701
subst 42661 42544 42536 42700 42702
subst 42550 42551 42537 42659 42703
* 42533 1
+ 42673 42645
= 42705 42706
* 42446 1
+ 42693 59
= 42708 42709
all 42710
spec 80 64 4717
spec 42711 42529 42712
spec 42707 27667 42713
subst 42535 42546 42537 42704 42714
subst 42535 42537 42398 42543 42715
* 42530 329
* 42533 420
= 42718 42705
refl 42717
law 42720
subst 42719 329 27667 27702 42721
* 1 420
= 42391 42723
= 42390 1
+ 64 42379
+ 42726 17
+ 1307 42401
+ 42728 1
+ 1307 42429
= 42729 42730
spec 42522 42379 42523
spec 42731 17 42732
= 42390 34026
= 42389 1
* 1 42439
* 5 25
+ 1307 59
= 42737 42738
spec 73 5 41849
spec 42739 30837 42740
= 42389 59
= 1553 1
= 1553 42
spec 35795 17 35796
refl 1020
law 42746
subst 42744 934 30837 42745 42747
subst 42743 42446 42439 42454 42748
refl 1023
law 42750
subst 42742 1020 42439 42749 42751
subst 42735 42736 42726 42741 42752
refl 1024
law 42754
subst 42734 1023 42726 42753 42755
subst 42725 42727 42530 42733 42756
refl 1025
law 42758
subst 42724 1024 42530 42757 42759
subst 42528 42717 42531 42722 42760
subst 42528 42531 42398 42716 42761
refl 1026
law 42763
subst 42527 1025 42398 42762 42764
subst 42394 42399 42388 42526 42765
subst 42393 1026 42388 42766 42764
+ 42382 42439
+ 42379 42768
+ 42378 42769
+ 64 42770
+ 17 42771
+ 17 29058
+ 42404 42773
+ 42401 42774
+ 42400 42775
+ 1307 42776
+ 112 42777
= 42778 1
+ 17 42770
+ 64 42780
+ 112 42776
+ 1307 42782
= 42783 33921
= 42782 1
+ 17 42769
+ 42378 42786
+ 112 42775
+ 42400 42788
= 42789 42422
= 42788 1
+ 17 42768
+ 42379 42792
+ 112 42774
+ 42401 42794
= 42795 42429
= 42794 1
+ 42382 42440
+ 112 42773
+ 42404 42799
= 42800 42436
refl 42798
law 42802
subst 42801 42440 42384 42445 42803
+ 112 42436
+ 42404 113
= 42805 42806
spec 35909 42382 35910
spec 42807 42439 42808
subst 42797 42798 42385 42804 42809
refl 42793
law 42811
subst 42796 42792 42385 42810 42812
+ 112 42429
+ 42401 113
= 42814 42815
spec 35909 42379 35910
spec 42816 42768 42817
subst 42791 42793 42386 42813 42818
refl 42787
law 42820
subst 42790 42786 42386 42819 42821
+ 112 42422
+ 42400 113
= 42823 42824
spec 35909 42378 35910
spec 42825 42769 42826
subst 42785 42787 42387 42822 42827
refl 42781
law 42829
subst 42784 42780 42387 42828 42830
+ 112 33921
+ 1307 113
= 42832 42833
spec 35909 64 35910
spec 42834 42770 42835
subst 42779 42781 42388 42831 42836
= 42376 113
= 42375 1
+ 1 798
+ 51 42840
* 42841 42439
+ 5 452
+ 51 42843
* 42844 42773
= 42845 1
+ 42378 42555
+ 64 42847
+ 42439 42848
+ 42400 42557
+ 1307 42850
+ 42773 42851
= 42852 1
+ 42382 30837
+ 42379 42854
+ 42378 42855
+ 64 42856
+ 5 42857
+ 42404 29058
+ 42401 42859
+ 42400 42860
+ 1307 42861
+ 17 42862
= 42863 1
+ 5 42856
+ 64 42865
+ 17 42861
+ 1307 42867
= 42868 33921
= 42867 1
+ 5 42855
+ 42378 42871
+ 17 42860
+ 42400 42873
= 42874 42422
= 42873 1
+ 5 42854
+ 42379 42877
+ 17 42859
+ 42401 42879
= 42880 42429
+ 17 42436
+ 42404 25
= 42882 42883
spec 42028 42382 42029
spec 42884 30837 42885
refl 42878
law 42887
subst 42881 42877 42768 42886 42888
+ 17 42429
+ 42401 25
= 42890 42891
spec 42028 42379 42029
spec 42892 42854 42893
subst 42876 42878 42769 42889 42894
refl 42872
law 42896
subst 42875 42871 42769 42895 42897
+ 17 42422
+ 42400 25
= 42899 42900
spec 42028 42378 42029
spec 42901 42855 42902
subst 42870 42872 42770 42898 42903
refl 42866
law 42905
subst 42869 42865 42770 42904 42906
+ 17 33921
+ 1307 25
= 42908 42909
spec 42028 64 42029
spec 42910 42856 42911
subst 42864 42866 42771 42907 42912
+ 30837 42848
+ 5 42914
+ 29058 42851
+ 17 42916
= 42917 25
= 42916 1
+ 30837 42847
+ 64 42920
+ 29058 42850
+ 1307 42922
= 42923 33921
= 42922 1
+ 30837 42555
+ 42378 42926
+ 29058 42557
+ 42400 42928
= 42929 42422
= 42928 1
+ 30837 42382
+ 42379 42932
+ 29058 42404
+ 42401 42934
= 42935 42429
spec 42452 42382 42453
refl 42933
law 42938
subst 42936 42932 42854 42937 42939
+ 29058 42429
+ 42401 30851
= 42941 42942
+ 31945 8
+ 31945 1
+ 5 42945
= 42944 42946
all 42947
spec 34 30837 4717
spec 42948 42379 42949
spec 42943 42382 42950
subst 42931 42933 42855 42940 42951
refl 42927
law 42953
subst 42930 42926 42855 42952 42954
+ 29058 42422
+ 42400 30851
= 42956 42957
spec 42948 42378 42949
spec 42958 42555 42959
subst 42925 42927 42856 42955 42960
refl 42921
law 42962
subst 42924 42920 42856 42961 42963
+ 29058 33921
+ 1307 30851
= 42965 42966
spec 42948 64 42949
spec 42967 42847 42968
subst 42919 42921 42857 42964 42969
refl 42915
law 42971
subst 42918 42914 42857 42970 42972
+ 42773 1
+ 17 30851
= 42974 42975
spec 41711 30837 41712
spec 42976 42848 42977
subst 42853 42915 42858 42973 42978
subst 42853 42858 42771 42913 42979
* 51 42439
* 42840 42439
+ 42981 42982
* 51 42773
* 42843 42773
+ 42984 42985
= 42986 1
+ 42439 42982
+ 42773 42985
= 42989 42974
= 42985 1
+ 42378 42382
+ 42726 42992
+ 42400 42404
+ 42728 42994
= 42995 1
+ 42379 42992
+ 64 42997
+ 42401 42994
+ 1307 42999
= 43000 33921
+ 42401 42422
+ 42400 42429
= 43002 43003
+ 31946 1
+ 5 43005
= 42490 43006
all 43007
spec 34 42379 4717
spec 43008 42378 43009
spec 43004 42382 43010
refl 42998
law 43012
subst 43001 42997 42847 43011 43013
spec 42731 42992 42732
subst 42996 42998 42848 43014 43015
* 798 42439
+ 42736 43017
* 5 42773
* 452 42773
+ 43019 43020
= 43021 1
+ 42726 43017
+ 42728 43020
= 43024 42729
= 43020 1
* 798 5
* 798 30837
+ 43027 43028
* 452 17
* 452 29058
+ 43030 43031
= 43032 1
+ 42378 43028
+ 42400 43031
= 43035 42422
= 43031 1
* 112 30837
* 1 43038
* 127 29058
* 5 43040
= 43041 59
= 43040 1
* 934 112
* 1552 127
= 43045 8568
refl 43044
law 43047
subst 43046 934 30837 42745 43048
= 1 43045
* 1552 1
* 127 882
= 43051 43052
spec 35805 17 35806
spec 43053 112 43054
subst 43050 43044 43038 43055 43048
subst 43043 43044 42599 43049 43056
subst 43043 42599 42381 42608 43057
refl 43039
law 43059
subst 43042 43038 42381 43058 43060
spec 35790 30837 35792
subst 43037 43039 42382 43061 43062
refl 43034
law 43064
subst 43036 43028 42382 43063 43065
+ 1 43031
= 43032 43067
= 43030 1
* 1 148
* 5 146
= 43071 59
spec 35795 5 35796
refl 43070
law 43074
subst 43072 148 355 43073 43075
spec 35790 5 35792
subst 43069 43070 42378 43076 43077
refl 43029
law 43079
subst 43068 43027 42378 43078 43080
subst 43033 43034 42992 43066 43081
* 452 25
+ 43030 35788
= 43083 43084
* 32000 8
* 32000 5
* 32000 1
+ 43087 43088
= 43086 43089
all 43090
spec 74 798 4717
spec 43091 5 43092
spec 43085 30837 43093
subst 43026 43029 42992 43082 43094
refl 43023
law 43096
subst 43025 43017 42992 43095 43097
+ 1 43020
= 43021 43099
refl 43018
law 43101
subst 43100 42736 42726 42741 43102
subst 43022 43023 42993 43098 43103
* 42843 1
+ 59 35788
= 43105 43106
spec 79 798 41875
spec 43107 42439 43108
subst 42991 43018 42993 43104 43109
subst 42991 42993 42848 43016 43110
refl 42988
law 43112
subst 42990 42982 42848 43111 43113
+ 1 42985
= 42986 43115
= 42984 1
* 51 30837
+ 218 43118
* 51 29058
+ 1874 43120
= 43121 1
+ 5 43118
+ 17 43120
= 43124 25
spec 56 30837 4717
refl 43123
law 43127
subst 43125 43118 30837 43126 43128
+ 1 43120
= 43121 43130
refl 43119
law 43132
subst 43131 218 5 26897 43133
subst 43122 43123 42439 43129 43134
* 51 25
+ 1874 55
= 43136 43137
* 51 8
+ 218 55
= 43139 43140
all 43141
spec 74 51 4717
spec 43142 5 43143
spec 43138 30837 43144
subst 43117 43119 42439 43135 43145
refl 42983
law 43147
subst 43116 42981 42439 43146 43148
subst 42987 42988 42849 43114 43149
* 42844 1
+ 55 43105
= 43151 43152
spec 26914 42840 26915
spec 43153 42439 43154
subst 42846 42983 42849 43150 43155
subst 42846 42849 42771 42980 43156
* 42841 1020
* 42844 1553
= 43159 43151
refl 43158
law 43161
subst 43160 1020 42439 42749 43162
* 1 1553
= 42375 43164
= 422 1
+ 42840 51
+ 42843 51
= 43168 1
+ 51 798
+ 1 43170
spec 27277 798 27279
+ 798 51
+ 1 43173
+ 452 51
+ 5 43175
= 43176 8
+ 1 452
= 30894 43178
spec 15 798 4717
spec 43179 51 43180
refl 43174
law 43182
subst 43177 43173 43170 43181 43183
+ 42843 1
+ 5 30894
= 43185 43186
spec 22 798 27294
spec 43187 51 43188
subst 43169 43174 43171 43184 43189
subst 43169 43171 42841 43172 43190
s 42840
= 1 43168
+ 42840 0
s 43194
+ 42843 0
s 43196
= 43197 193
add0 42840
law 43199
refl 43195
law 43201
subst 43198 43194 42840 43200 43202
addS 42840 0
law 43204
subst 43169 43195 43192 43203 43205
refl 43167
law 43207
subst 43193 43167 43192 43206 43208
= 422 193
= 421 1
* 27667 1
* 35901 5
= 43213 1
+ 55 882
+ 218 1562
= 43216 1
+ 1 882
+ 5 1562
= 43219 8
refl 43218
law 43221
subst 43220 882 798 35797 43222
+ 1 1562
= 43216 43224
refl 43215
law 43226
subst 43225 55 1 27305 43227
subst 43217 43218 42840 43223 43228
* 35901 1
+ 55 32472
= 43230 43231
spec 26914 112 26915
spec 43232 1 43233
subst 43214 43215 42840 43229 43234
= 421 64
refl 616
law 43237
subst 43236 329 27667 27702 43238
subst 43211 43212 42840 43235 43239
refl 1019
law 43241
subst 43210 616 42840 43240 43242
subst 43166 43192 43167 43209 43243
subst 43166 43167 42841 43191 43244
refl 1021
law 43246
subst 43165 1019 42841 43245 43247
subst 42839 43158 42842 43163 43248
subst 42839 42842 42771 43157 43249
refl 1022
law 43251
subst 42838 1021 42771 43250 43252
subst 42377 42772 42388 42837 43253
subst 42377 42388 1026 42767 43254
gen 43255
gen 43256
gen 43257
gen 43258
mp 1031 42374 43259
intro 43260
imp 1000 41198
all 43262
imp 43263 89
all 43264
imp 43265 89
imp 204 43266
all 43267
spec 43267 1 4717
spec 92 1 4717
mp 92 43269 43270
intro 43271
imp 628 41198
all 43273
imp 43274 89
all 43275
imp 43276 89
imp 292 43277
imp 43267 43278
all 43279
imp 27441 1009
all 43281
imp 43282 89
all 43283
imp 43284 89
imp 97 43285
ind 43267
s 37383
* 43288 1
* 238 0
s 43290
= 43289 43291
imp 43292 89
all 43293
imp 43294 89
imp 27441 43295
all 43296
spec 43283 0 4717
mp 43297 43298 27460
intro 43299
intro 43300
mp 43286 43287 43301
spec 41140 5 41141
mp 102 43303 41143
mp 292 43304 4717
mp 204 4717 43305
* 40654 17
s 43307
= 41208 43308
imp 43309 89
all 43310
imp 43311 89
imp 37937 43312
all 43313
imp 43314 89
all 43315
imp 43316 89
* 961 5
= 43318 41388
imp 43319 89
all 43320
imp 43321 89
imp 43322 89
all 43323
* 1071 5
= 43325 41400
imp 43326 89
all 43327
imp 43328 89
imp 43329 89
all 43330
imp 43331 89
imp 1360 43332
imp 27735 43333
imp 40652 43334
imp 2593 43335
imp 24599 40698
imp 308 43337
all 43338
* 1148 5
s 41426
= 43340 43341
imp 43342 89
all 43343
imp 43344 89
imp 43345 89
all 43346
imp 43347 89
imp 292 43348
imp 33095 43349
imp 43339 43350
imp 2982 43351
all 43352
= 59 400
imp 43354 89
all 43355
imp 43356 89
imp 562 43357
imp 308 43358
all 43359
* 1180 5
* 39952 1
s 43362
= 43361 43363
imp 43364 89
all 43365
imp 43366 89
imp 43367 89
all 43368
imp 43369 89
imp 292 43370
imp 956 43371
imp 43360 43372
imp 1780 43373
all 43374
all 43375
spec 977 112 4717
spec 43376 17 43377
spec 43353 17 43378
spec 43336 5 43379
mp 945 43380 4717
mp 952 43381 4717
mp 33729 43382 33755
mp 1201 43383 4717
* 41531 17
s 43385
= 41559 43386
imp 43387 89
all 43388
imp 43389 89
imp 37952 43390
all 43391
imp 43392 89
all 43393
imp 43394 89
= 7 748
imp 43396 89
all 43397
imp 43398 89
* 40893 1
* 40924 17
s 43401
= 43400 43402
imp 43403 89
all 43404
imp 43405 89
imp 43399 43406
all 43407
imp 43408 89
all 43409
imp 43410 89
* 127 43386
+ 43412 17
* 41531 43413
s 43414
= 41559 43415
imp 43416 89
all 43417
imp 43418 89
imp 37952 43419
all 43420
* 17 41388
+ 43422 1
spec 43409 43423 4717
* 1180 1
= 43425 5
imp 43426 89
all 43427
imp 43428 89
s 41633
* 41262 43430
* 112 43430
+ 43432 5
* 40654 43433
s 43434
= 1 43415
* 41531 1
s 43437
* 127 43438
+ 43439 1
* 41531 43440
s 43441
* 41533 43438
= 43442 43443
* 40924 1
s 43445
* 5 43446
+ 43447 1
* 40924 43448
s 43449
* 40924 5
s 43451
* 43452 43446
= 43450 43453
all 43454
spec 988 40654 4717
spec 43455 112 43456
spec 43444 5 43457
refl 43435
law 43459
subst 43436 43435 43431 43458 43460
imp 9872 89
* 41533 43386
= 41559 43463
imp 43464 89
all 43465
imp 43466 89
* 40924 252
s 43468
= 43425 43469
imp 43470 89
all 43471
imp 43472 89
* 43469 5
= 43425 43474
imp 43475 89
all 43476
imp 43477 89
imp 43473 43478
= 41483 17
imp 43480 89
all 43481
imp 43482 89
= 41483 69
imp 43484 89
all 43485
imp 43486 89
imp 43483 43487
all 43488
* 193 395
s 43490
spec 893 43491 4717
spec 43489 41262 43492
spec 43479 43430 43493
= 43400 43469
imp 43495 89
all 43496
imp 43497 89
imp 20728 43498
spec 43499 1 4717
spec 210 1 4717
spec 209 127 43501
spec 895 127 6597
mp 37952 43503 4717
mp 2655 43502 43504
mp 43462 43505 4717
mp 1561 43500 43506
mp 41563 43494 43507
mp 43467 4717 43508
intro 43509
* 40924 112
s 43511
* 43469 43512
= 43400 43513
imp 43514 89
all 43515
imp 43516 89
subst 2101 1 127 4717 8369
* 748 400
s 43519
* 43520 1
= 43521 5
imp 43522 89
all 43523
imp 43524 89
* 43430 41262
= 1 43463
* 41533 1
* 1 41533
= 43528 43529
spec 66 41262 4717
spec 43530 43430 43531
refl 43431
law 43533
subst 43527 43431 43526 43532 43534
* 39922 1
= 43536 43386
imp 43537 89
all 43538
imp 43539 89
= 43521 43512
imp 43541 89
all 43542
imp 43543 89
* 43512 5
= 43521 43545
imp 43546 89
all 43547
imp 43548 89
imp 43544 43549
* 2281 511
s 43551
* 43552 1
= 43553 17
imp 43554 89
all 43555
imp 43556 89
= 43553 69
imp 43558 89
all 43559
imp 43560 89
imp 43557 43561
all 43562
spec 893 39893 4717
spec 43563 43430 43564
spec 43550 41262 43565
* 39893 17
= 43567 43430
spec 43538 17 4717
mp 43568 43569 4717
intro 43570
mp 43540 43566 43571
subst 43525 43526 43431 43535 43572
subst 43517 127 1 43518 43573
mp 43467 4717 43574
intro 43575
mp 43462 43510 43576
intro 43577
dne 43578
subst 43429 43431 43435 43461 43579
intro 43580
gen 43581
mp 43421 43424 43582
intro 43583
mp 43411 4717 43584
intro 43585
gen 43586
mp 43321 4717 43587
intro 43588
dne 43589
mp 43395 4717 43590
intro 43591
gen 43592
mp 43324 43384 43593
intro 43594
dne 43595
mp 43317 4717 43596
intro 43597
gen 43598
mp 43265 43306 43599
intro 43600
dne 43601
intro 43602
intro 43603
gen 43604
mp 43280 43302 43605
mp 43268 43272 43606
intro 43607
intro 43608
gen 43609
gen 43610
mp 1018 43261 43611
intro 43612
s 148
* 17 43614
+ 43615 5
* 112 43616
s 43617
= 43618 1
* 17 17
* 5 43620
* 1 43621
+ 26919 1307
+ 43622 43623
+ 51 43624
s 934
* 43626 43614
= 1 43627
= 43627 1
+ 51 1307
+ 51 26919
* 43630 43631
+ 51 30837
+ 51 355
* 43633 43634
= 43635 1
+ 43622 1307
+ 43631 43637
* 5 42381
+ 43639 30837
+ 43634 43640
= 43641 1
+ 26919 43637
+ 51 43643
+ 355 43640
+ 51 43645
= 43646 304
+ 43639 1
+ 355 43648
+ 43639 19272
= 43649 43650
+ 31978 8
+ 5 32052
= 43652 43653
all 43654
spec 34 26919 4717
spec 43655 43622 43656
spec 43651 1307 43657
refl 43644
law 43659
subst 43647 43643 43624 43658 43660
+ 43634 1
+ 51 19272
= 43662 43663
+ 26910 1
= 43665 27276
all 43666
spec 23 51 4717
spec 43667 26919 43668
spec 43664 43637 43669
subst 43642 43644 43625 43661 43670
* 51 43631
* 1307 43631
+ 43672 43673
* 51 43634
* 30837 43634
+ 43675 43676
= 43677 1
+ 43631 43673
+ 43634 43676
= 43680 43662
= 43676 1
+ 1307 43622
spec 33923 43622 33924
* 1307 26919
+ 42666 43685
* 30837 51
* 30837 355
+ 43687 43688
= 43689 1
+ 1307 43685
+ 30837 43688
= 43692 30838
= 43688 1
* 1 43620
* 5 43695
* 5 42380
* 17 43697
= 43698 1
* 64 43620
spec 42675 43620 42676
* 59 43620
* 69 42380
* 1 42380
= 43703 43704
= 70 26919
spec 66 5 4717
spec 43706 1 43707
refl 43702
law 43709
subst 43705 59 64 43708 43710
= 1 43703
* 148 1
* 112 59
= 43713 43714
all 43715
spec 86 5 4717
spec 43716 1 43717
spec 84 43620 43718
subst 43712 43702 43696 43719 43710
subst 43699 43702 43700 43711 43720
subst 43699 43700 43622 43701 43721
* 17 26919
* 5 43723
* 112 355
* 17 43725
= 43726 70
= 43725 1
* 26919 17
* 355 1
* 5 882
= 43730 43731
spec 85 17 35791
spec 43732 17 43733
* 70 17
* 148 112
= 43736 798
spec 33914 1 33915
refl 43735
law 43739
subst 43737 70 26919 43738 43740
= 1 43736
spec 32009 1 32010
spec 43715 17 43743
subst 43742 43735 43723 43744 43740
subst 43728 43735 43729 43741 43745
subst 43728 43729 43695 43734 43746
refl 43724
law 43748
subst 43727 43723 43695 43747 43749
* 17 882
= 42693 43751
spec 43716 17 43717
spec 43752 26919 43753
subst 43694 43724 43696 43750 43754
subst 43694 43696 43622 43722 43755
refl 43691
law 43757
subst 43693 43685 43622 43756 43758
+ 1 43688
= 43689 43760
spec 53 1307 4717
refl 43686
law 43763
subst 43761 42666 1307 43762 43764
subst 43690 43691 43683 43759 43765
* 30837 304
+ 43687 42693
= 43767 43768
* 29058 8
* 29058 5
+ 43771 42604
= 43770 43772
all 43773
spec 74 1307 4717
spec 43774 51 43775
spec 43769 26919 43776
subst 43682 43686 43683 43766 43777
subst 43682 43683 43637 43684 43778
refl 43679
law 43780
subst 43681 43673 43637 43779 43781
+ 1 43676
= 43677 43783
= 43675 1
* 51 51
* 51 26919
+ 43786 43787
* 51 355
+ 43786 43789
= 43790 1
+ 51 43787
+ 51 43789
= 43793 304
spec 56 26919 4717
refl 43792
law 43796
subst 43794 43787 26919 43795 43797
+ 1 43789
= 43790 43799
spec 56 51 4717
refl 43788
law 43802
subst 43800 43786 51 43801 43803
subst 43791 43792 43631 43798 43804
* 51 304
+ 43786 55
= 43806 43807
spec 43142 51 43143
spec 43808 26919 43809
subst 43785 43788 43631 43805 43810
refl 43674
law 43812
subst 43784 43672 43631 43811 43813
subst 43678 43679 43638 43782 43814
* 43633 1
+ 55 42693
= 43816 43817
spec 26914 1307 26915
spec 43818 43631 43819
subst 43636 43674 43638 43815 43820
subst 43636 43638 43625 43671 43821
* 43630 979
* 43633 43614
= 43824 43816
= 43614 1
+ 26919 51
+ 1 355
= 19272 43828
spec 15 26919 4717
spec 43829 51 43830
s 26919
+ 355 51
= 1 43833
= 43833 1
+ 26919 0
s 43836
+ 355 0
s 43838
= 43839 193
add0 26919
law 43841
refl 43837
law 43843
subst 43840 43836 26919 43842 43844
addS 26919 0
law 43846
subst 43835 43837 43832 43845 43847
refl 43827
law 43849
subst 43834 43827 43832 43848 43850
= 43614 193
refl 979
law 43853
subst 43852 70 26919 43738 43854
subst 43826 43832 43827 43851 43855
subst 43826 43827 43631 43831 43856
refl 43823
law 43858
subst 43825 979 43631 43857 43859
* 1 43614
= 43627 43861
= 43626 1
+ 1307 51
spec 33923 51 33924
s 1307
+ 30837 51
= 1 43867
= 43867 1
+ 1307 0
s 43870
+ 30837 0
s 43872
= 43873 193
add0 1307
law 43875
refl 43871
law 43877
subst 43874 43870 1307 43876 43878
addS 1307 0
law 43880
subst 43869 43871 43866 43879 43881
refl 43864
law 43883
subst 43868 43864 43866 43882 43884
= 43626 193
refl 984
law 43887
subst 43886 69 1307 33916 43888
subst 43863 43866 43864 43885 43889
subst 43863 43864 43630 43865 43890
refl 985
law 43892
subst 43862 984 43630 43891 43893
subst 43629 43823 43632 43860 43894
subst 43629 43632 43625 43822 43895
subst 43628 985 43625 43896 43893
+ 43624 51
+ 355 30837
+ 43639 43899
+ 43900 51
= 43901 1
+ 51 43623
+ 43622 43903
+ 43639 304
+ 51 43648
= 43905 43906
* 17 42403
+ 43908 8
+ 43908 1
+ 5 43910
= 43909 43911
all 43912
spec 34 43622 4717
spec 43913 51 43914
spec 43907 43623 43915
+ 43623 51
+ 43622 43917
+ 43899 51
+ 43639 43919
= 43920 43648
= 43919 1
+ 26919 43630
+ 355 304
= 43924 43663
spec 43655 51 43656
spec 43925 1307 43926
+ 26919 43864
+ 355 43867
= 43929 19272
refl 43928
law 43931
subst 43930 43864 43630 43865 43932
+ 43899 1
+ 355 30838
= 43934 43935
+ 31978 5
+ 43937 1
= 43938 43652
all 43939
spec 23 26919 4717
spec 43940 1307 43941
spec 43936 51 43942
subst 43922 43928 43923 43933 43943
subst 43922 43923 43903 43927 43944
refl 43918
law 43946
subst 43921 43917 43903 43945 43947
+ 43900 1
+ 43639 43934
= 43949 43950
+ 43908 5
+ 43952 1
= 43953 43909
all 43954
spec 23 43622 4717
spec 43955 43623 43956
spec 43951 51 43957
subst 43902 43918 43904 43948 43958
subst 43902 43904 43625 43916 43959
s 43624
= 1 43901
+ 43624 0
s 43963
+ 43900 0
s 43965
= 43966 193
add0 43624
law 43968
refl 43964
law 43970
subst 43967 43963 43624 43969 43971
addS 43624 0
law 43973
subst 43902 43964 43961 43972 43974
refl 43898
law 43976
subst 43962 43898 43961 43975 43977
= 43618 193
= 43617 1
* 1 1307
+ 43981 5
+ 1 43982
* 17 43983
* 5 30837
+ 43985 17
+ 5 43986
* 112 43987
= 43988 1
* 17 43982
+ 70 43990
* 112 43986
+ 148 43992
= 43993 1
+ 26919 43990
+ 355 43992
= 43996 19272
= 43992 1
* 17 43981
+ 43999 69
* 112 43985
+ 44001 934
= 44002 1
+ 43622 69
+ 43639 934
= 44005 43648
refl 44004
law 44007
subst 44006 69 1307 33916 44008
= 44002 34037
= 44001 1
* 17 1307
* 1 44012
* 5 43038
= 44014 59
= 43038 1
* 1307 17
spec 43752 17 43753
* 69 17
= 43044 798
refl 44019
law 44021
subst 44020 69 1307 33916 44022
= 1 43044
* 934 1
* 112 70
= 44025 44026
spec 32009 5 32010
spec 44027 17 44028
subst 44024 44019 44012 44029 44022
subst 44016 44019 44017 44023 44030
subst 44016 44017 43621 44018 44031
refl 44013
law 44033
subst 44015 44012 43621 44032 44034
* 26919 1307
spec 43732 1307 43733
* 70 1307
* 148 30837
= 44039 42379
refl 44038
law 44041
subst 44040 70 26919 43738 44042
= 1 44039
spec 43715 1307 43743
subst 44044 44038 43999 44045 44042
subst 44011 44038 44036 44043 44046
subst 44011 44036 44013 44037 44047
subst 44011 44013 43622 44035 44048
refl 44000
law 44050
subst 44010 43999 43622 44049 44051
subst 44003 44004 43637 44009 44052
+ 43985 1
* 112 44054
+ 44001 882
= 44055 44056
spec 32475 43981 32476
spec 44057 5 44058
subst 43998 44000 43637 44053 44059
refl 43995
law 44061
subst 43997 43990 43637 44060 44062
+ 1 43992
= 43993 44064
refl 43991
law 44066
subst 44065 70 26919 43738 44067
subst 43994 43995 43643 44063 44068
spec 32475 1 32476
spec 41812 43982 44070
subst 43989 43991 43643 44069 44071
subst 43989 43643 43624 43658 44072
= 43617 882
= 43616 1
+ 43982 1
+ 43986 5
= 44077 1
+ 43981 13
+ 43985 8
+ 5 44054
= 44080 44081
* 17 29058
+ 44083 8
+ 44083 1
+ 5 44085
= 44084 44086
all 44087
spec 34 43981 4717
spec 44088 1 44089
spec 44082 5 44090
+ 43981 8
+ 43985 18
= 44093 44054
refl 44092
law 44095
subst 44094 8 13 41987 44096
+ 43986 1
+ 43985 25
= 44098 44099
+ 44083 5
+ 44101 1
= 44102 44084
all 44103
spec 23 43981 4717
spec 44104 5 44105
spec 44100 1 44106
subst 44078 44092 44079 44097 44107
subst 44078 44079 43983 44091 44108
= 43616 13
= 43615 1
* 5 43631
* 17 43634
= 44113 1
+ 5 43981
spec 31631 43981 31632
* 5 26919
+ 41797 44117
* 17 355
+ 32450 44119
= 44120 1
+ 5 44117
+ 17 44119
= 44123 25
= 44119 1
* 64 17
spec 42675 17 42676
* 59 17
* 69 112
= 44129 798
refl 44128
law 44131
subst 44130 59 64 43708 44132
= 1 44129
spec 84 17 43718
subst 44134 44128 44117 44135 44132
subst 44125 44128 44126 44133 44136
subst 44125 44126 43981 44127 44137
refl 44122
law 44139
subst 44124 44117 43981 44138 44140
+ 1 44119
= 44120 44142
refl 44118
law 44144
subst 44143 41797 5 35579 44145
subst 44121 44122 44115 44141 44146
spec 41828 26919 41829
subst 44114 44118 44115 44147 44148
subst 44114 44115 43982 44116 44149
= 43615 70
refl 980
law 44152
subst 44151 979 43631 43857 44153
subst 44111 44112 43982 44150 44154
refl 981
law 44156
subst 44110 980 43982 44155 44157
subst 44075 44076 43983 44109 44158
refl 982
law 44160
subst 44074 981 43983 44159 44161
subst 43980 43984 43624 44073 44162
refl 983
law 44164
subst 43979 982 43624 44163 44165
subst 43619 43961 43898 43978 44166
subst 43619 43898 43625 43960 44167
subst 43619 43625 985 43897 44168
gen 44169
gen 44170
gen 44171
mp 989 43613 44172
intro 44173
* 39261 5
* 39893 1
s 44176
= 44175 44177
imp 44178 89
all 44179
imp 44180 89
imp 44181 89
all 44182
imp 44183 89
= 58 252
imp 44185 89
all 44186
spec 40651 193 4717
spec 483 1 4717
mp 483 44188 44189
imp 1117 186
imp 33987 44191
spec 27450 17 27451
spec 44192 112 44193
+ 193 5
= 44195 17
spec 998 5 4717
+ 6 17
= 44198 1
+ 51 13
+ 168 5
= 1 44201
= 44201 1
+ 34022 5
= 44204 1
+ 51 18
= 44206 304
refl 27276
law 44208
subst 44207 8 13 41987 44209
+ 34022 1
+ 51 25
= 44211 44212
spec 43667 5 43668
spec 44213 1 44214
subst 44205 27276 44200 44210 44215
= 44201 13
refl 7
law 44218
subst 44217 6 26910 31653 44219
subst 44203 43665 44200 44216 44220
subst 44202 7 44200 44221 44219
+ 304 5
spec 43667 1 43668
spec 43666 5 44224
= 44198 42
refl 44195
law 44227
subst 44226 193 304 31878 44228
subst 44199 44223 44200 44225 44229
subst 44199 44200 7 44222 44230
subst 44199 7 17 4717 44231
mp 44196 44197 44232
intro 44233
mp 1000 44194 44234
mp 33016 44235 4717
mp 1360 44190 44236
* 40788 5
s 43536
= 44238 44239
imp 44240 89
all 44241
imp 44242 89
imp 44243 89
all 44244
imp 44245 89
* 39261 1
* 39260 39260
* 39260 44248
s 44249
= 44247 44250
imp 44251 89
all 44252
= 304 39260
imp 44254 89
all 44255
imp 44256 89
spec 932 957 4717
= 304 421
imp 44259 89
all 44260
imp 44261 89
imp 308 44262
imp 37337 44263
spec 816 168 4717
spec 44264 252 44265
mp 37333 44266 41366
mp 2982 44267 4717
mp 44257 44258 44268
* 531 400
s 44270
* 44271 5
s 43521
= 44272 44273
imp 44274 89
all 44275
imp 44276 89
imp 44277 89
all 44278
imp 44279 89
* 420 17
* 420 40787
* 44281 44282
+ 44283 5
* 40788 44284
= 44285 44239
imp 44286 89
all 44287
imp 44288 89
* 329 39260
* 33323 44290
+ 44291 1
spec 44278 44292 4717
* 39261 44292
* 39893 44291
s 44295
= 44294 44296
spec 44287 44291 4717
= 44285 1
* 39261 44291
+ 44300 44247
* 40788 44283
+ 44302 44238
= 44303 1
+ 44300 44250
* 40787 40787
* 40787 44306
s 44307
+ 44302 44308
= 44309 1
* 1070 44291
s 44311
+ 44300 44312
* 39806 44283
s 44314
+ 44302 44315
= 44316 1
+ 39261 1070
* 44318 44291
s 44319
+ 40788 39806
* 44321 44283
s 44322
* 1 44283
s 44324
= 44323 44325
= 1 39922
= 39922 1
+ 329 168
* 44329 395
s 44330
+ 420 329
* 44332 309
s 44333
= 44334 1
+ 39260 1070
s 44336
= 1 44321
+ 40788 1
+ 40787 1
s 44340
= 44339 44341
spec 11 39260 4717
spec 44342 1070 44343
refl 44318
law 44345
subst 44338 44318 44337 44344 44346
= 44334 193
* 44332 1
+ 600 616
= 44349 44350
+ 531 5
* 44352 1
* 531 1
+ 44354 59
= 44353 44355
all 44356
spec 80 329 4717
spec 44357 168 44358
spec 44351 395 44359
refl 44331
law 44361
subst 44348 44330 44336 44360 44362
subst 44335 44337 44318 44347 44363
s 35685
= 39922 44365
+ 329 17
s 44367
= 1 44332
addS 329 17
law 44370
refl 44329
law 44372
subst 44369 44329 44368 44371 44373
= 531 193
+ 420 112
= 1 44376
refl 44367
law 44378
subst 44377 44367 127 4717 44379
refl 420
law 44381
subst 44375 127 44367 44380 44382
subst 41960 44368 44329 44374 44383
refl 39893
law 44385
subst 44366 420 44329 44384 44386
subst 44328 44331 44318 44364 44387
subst 44327 39893 44318 44388 44386
refl 44320
law 44390
subst 44326 44318 39893 44389 44391
+ 44300 44311
s 44393
+ 44302 44314
s 44395
= 44396 193
= 1 44322
* 44321 1
* 40788 1
* 39806 1
+ 44400 44401
= 44399 44402
+ 44271 5
* 44404 1
* 44271 1
+ 44406 59
= 44405 44407
all 44408
spec 80 39261 4717
spec 44409 1070 44410
spec 44403 44291 44411
refl 44319
law 44413
subst 44398 44319 44393 44412 44414
refl 44394
law 44416
subst 44397 44393 44319 44415 44417
addS 44300 44311
law 44419
subst 44317 44394 44320 44418 44420
subst 44317 44320 44296 44392 44421
+ 44302 193
= 44309 44423
= 1 44314
= 44314 1
* 168 33323
* 395 44290
* 44427 44428
* 309 44282
* 1 44430
= 44431 44307
* 329 44281
= 1 44433
= 44433 1
* 329 37395
* 329 17
* 420 44437
= 44438 600
refl 44436
law 44440
subst 44439 37395 395 4717 44441
+ 43985 355
+ 1307 44443
+ 5 44444
= 1 44438
= 44438 1
+ 5 1307
* 27667 44448
* 35901 42383
= 44450 1
+ 44448 44443
+ 42383 1
+ 17 30838
= 44453 44454
spec 41711 1307 41712
spec 44455 44443 44456
* 51 44448
* 112 44448
+ 44458 44459
* 51 42383
* 127 42383
+ 44461 44462
= 44463 1
+ 44448 44459
+ 42383 44462
= 44466 44453
= 44462 1
+ 355 43985
= 32052 31979
spec 15 355 4717
spec 44470 43985 44471
* 112 1307
+ 148 44473
* 127 30837
+ 146 44475
= 44476 1
+ 355 44473
+ 31978 44475
= 44479 32052
= 44475 1
* 5 934
* 17 1552
= 44483 70
refl 44482
law 44485
subst 44484 934 30837 42745 44486
* 355 17
* 31978 1
* 17 32472
= 44489 44490
spec 43716 112 43717
spec 44491 17 44492
* 148 17
* 146 112
= 44495 798
refl 44494
law 44497
subst 44496 148 355 43073 44498
= 1 44495
* 146 1
* 127 70
= 44501 44502
spec 35805 5 35806
spec 44503 17 44504
subst 44500 44494 44473 44505 44498
subst 44481 44494 44488 44499 44506
subst 44481 44488 44482 44493 44507
subst 44481 44482 43985 44487 44508
refl 44478
law 44510
subst 44480 44473 43985 44509 44511
+ 1 44475
= 44476 44513
refl 44474
law 44515
subst 44514 148 355 43073 44516
subst 44477 44478 44469 44512 44517
* 127 25
+ 146 32472
= 44519 44520
* 252 8
+ 20843 31461
= 44522 44523
all 44524
spec 74 112 4717
spec 44525 5 44526
spec 44521 1307 44527
subst 44468 44474 44469 44518 44528
subst 44468 44469 44443 44472 44529
refl 44465
law 44531
subst 44467 44459 44443 44530 44532
+ 1 44462
= 44463 44534
= 44461 1
* 51 1307
+ 218 44537
+ 1874 43118
= 44539 1
+ 5 44537
+ 17 43118
= 44542 25
spec 56 1307 4717
refl 44541
law 44545
subst 44543 44537 1307 44544 44546
+ 1 43118
= 44539 44548
refl 44538
law 44550
subst 44549 218 5 26897 44551
subst 44540 44541 44448 44547 44552
spec 43138 1307 43144
subst 44536 44538 44448 44553 44554
refl 44460
law 44556
subst 44535 44458 44448 44555 44557
subst 44464 44465 44452 44533 44558
spec 43232 44448 43233
subst 44451 44460 44452 44559 44560
subst 44451 44452 44445 44457 44561
* 27667 37395
* 35901 44437
= 44564 43230
= 44437 1
* 34022 5
* 27667 17
= 44568 1
+ 218 69
+ 1874 934
= 44571 1
+ 5 69
+ 17 934
= 44574 25
refl 44573
law 44576
subst 44575 69 1307 33916 44577
= 44571 34037
refl 44570
law 44580
subst 44579 218 5 26897 44581
subst 44572 44573 44448 44578 44582
= 43212 43215
spec 26914 17 26915
spec 44584 5 44585
subst 44569 44570 44448 44583 44586
= 44437 26919
refl 37395
law 44589
subst 44588 168 34022 35891 44590
subst 44566 44567 44448 44587 44591
refl 44563
law 44593
subst 44565 37395 44448 44592 44594
* 1 44437
= 44438 44596
subst 44597 329 27667 27702 44441
subst 44447 44563 44449 44595 44598
subst 44447 44449 44445 44562 44599
subst 44446 44436 44445 44600 44441
+ 5 355
* 34022 44602
+ 17 31978
* 27667 44604
= 44605 1
+ 1307 43985
+ 44602 44607
+ 30837 44083
+ 44604 44609
= 44610 1
+ 355 44607
+ 5 44612
+ 31978 44609
+ 17 44614
= 44615 25
= 44614 1
+ 1307 44469
+ 31978 44083
+ 30837 44619
= 44620 30838
refl 44618
law 44622
subst 44621 44469 44443 44472 44623
+ 31978 30838
+ 30837 32052
= 44625 44626
+ 1219 8
+ 5 32053
= 44628 44629
all 44630
spec 34 355 4717
spec 44631 1307 44632
spec 44627 43985 44633
subst 44617 44618 44444 44624 44634
refl 44613
law 44636
subst 44616 44612 44444 44635 44637
+ 44604 1
+ 17 32052
= 44639 44640
spec 41711 355 41712
spec 44641 44607 44642
subst 44611 44613 44445 44638 44643
* 51 44602
* 17 44602
+ 44645 44646
* 51 44604
* 112 44604
+ 44648 44649
= 44650 1
+ 44602 44646
+ 44604 44649
= 44653 44639
= 44649 1
+ 69 44119
* 112 31978
+ 934 44657
= 44658 1
+ 1307 44119
+ 30837 44657
= 44661 30838
= 44657 1
* 1307 112
spec 43752 112 43753
* 934 127
= 44666 8568
refl 44129
law 44668
subst 44667 69 1307 33916 44669
= 1 44666
spec 44027 112 44028
subst 44671 44129 44119 44672 44669
subst 44663 44129 44664 44670 44673
subst 44663 44664 43985 44665 44674
refl 44660
law 44676
subst 44662 44119 43985 44675 44677
+ 1 44657
= 44658 44679
refl 44656
law 44681
subst 44680 69 1307 33916 44682
subst 44659 44660 44607 44678 44683
* 112 25
+ 934 882
= 44685 44686
spec 32475 5 32476
spec 44687 355 44688
subst 44655 44656 44607 44684 44689
refl 44652
law 44691
subst 44654 44646 44607 44690 44692
+ 1 44649
= 44650 44694
= 44648 1
+ 218 43789
* 51 31978
+ 1874 44698
= 44699 1
+ 5 43789
+ 17 44698
= 44702 25
spec 56 355 4717
refl 44701
law 44705
subst 44703 43789 355 44704 44706
+ 1 44698
= 44699 44708
refl 44697
law 44710
subst 44709 218 5 26897 44711
subst 44700 44701 44602 44707 44712
spec 43138 355 43144
subst 44696 44697 44602 44713 44714
refl 44647
law 44716
subst 44695 44645 44602 44715 44717
subst 44651 44652 44608 44693 44718
spec 44584 44602 44585
subst 44606 44647 44608 44719 44720
subst 44606 44608 44445 44644 44721
* 34022 33323
* 27667 44281
= 44724 43212
= 44281 1
* 27667 5
* 35901 17
= 44728 1
+ 218 148
+ 1874 146
= 44731 1
+ 5 148
+ 17 146
= 44734 25
refl 44733
law 44736
subst 44735 148 355 43073 44737
+ 1 146
= 44731 44739
refl 44730
law 44741
subst 44740 218 5 26897 44742
subst 44732 44733 44602 44738 44743
spec 43232 5 43233
subst 44729 44730 44602 44744 44745
= 44281 26919
refl 33323
law 44748
subst 44747 329 27667 27702 44749
subst 44726 44727 44602 44746 44750
refl 44723
law 44752
subst 44725 33323 44602 44751 44753
* 1 44281
= 44433 44755
refl 44427
law 44757
subst 44756 168 34022 35891 44758
subst 44435 44723 44603 44754 44759
subst 44435 44603 44445 44722 44760
subst 44435 44445 44436 44601 44761
subst 44435 44436 39260 44442 44762
subst 44434 44427 39260 44763 44758
* 40787 1
= 44765 44307
= 1 44430
= 44430 1
* 395 329
* 44769 39260
* 309 420
* 44771 40787
* 1 40787
= 44772 44773
= 31852 35685
spec 66 395 4717
spec 44775 329 44776
refl 44770
law 44778
subst 44774 44769 39260 44777 44779
= 1 44772
* 44771 1
* 309 600
= 44782 44783
* 5757 1
* 400 59
= 44785 44786
all 44787
spec 86 395 4717
spec 44788 329 44789
spec 44784 39260 44790
subst 44781 44770 44428 44791 44779
subst 44768 44770 44248 44780 44792
refl 44428
law 44794
subst 44767 44428 44248 44793 44795
refl 44249
law 44797
subst 44766 44248 44428 44796 44798
subst 44432 39260 44427 44764 44799
* 44281 1
* 39806 44801
* 44433 31852
= 44802 44803
* 39852 59
* 421 36907
= 44805 44806
all 44807
* 531 17
* 44809 59
* 532 70
= 44810 44811
all 44812
all 44813
spec 940 168 4717
spec 44814 395 44815
spec 44808 33323 44816
spec 44804 44290 44817
subst 44426 44429 44249 44800 44818
refl 44311
law 44820
subst 44425 44311 44249 44819 44821
refl 44305
law 44823
subst 44424 44249 44311 44822 44824
subst 44310 44313 44296 44422 44825
+ 44302 1
= 44303 44827
refl 44301
law 44829
subst 44828 44247 44250 4717 44830
subst 44304 44305 44296 44826 44831
+ 44283 1
* 40788 44833
+ 44302 44400
= 44834 44835
* 44271 8
+ 44272 44406
= 44837 44838
all 44839
spec 74 39261 4717
spec 44840 44291 44841
spec 44836 1 44842
subst 44299 44301 44296 44832 44843
mp 44297 44298 44844
intro 44845
mp 44289 44293 44846
intro 44847
mp 44280 4717 44848
intro 44849
gen 44850
mp 44253 44269 44851
intro 44852
dne 44853
mp 44246 4717 44854
intro 44855
gen 44856
mp 44187 44237 44857
intro 44858
dne 44859
mp 44184 4717 44860
intro 44861
gen 44862
mp 291 4717 44863
intro 44864
dne 44865
intro 44866
intro 44867
intro 44868
intro 44869
gen 44870
gen 44871
gen 44872
gen 44873
mp 978 44174 44874
intro 44875
* 1552 69
= 44877 1
* 112 83
* 112 69
* 127 44880
= 44881 1
* 112 42674
* 146 148
= 1 44884
spec 44503 70 44504
refl 936
law 44887
subst 44885 936 44883 44886 44888
= 44881 32472
= 44880 1
* 17 148
= 1 44892
= 44892 1
= 44892 70
refl 42674
law 44896
subst 44895 70 26919 43738 44897
subst 44894 44117 43981 44138 44898
subst 44893 42674 43981 44899 44897
* 17 64
= 44473 1
* 1 69
= 44482 59
refl 44903
law 44905
subst 44904 69 1307 33916 44906
* 26919 5
spec 43732 5 43733
* 70 5
= 44494 26919
refl 44910
law 44912
subst 44911 70 26919 43738 44913
= 1 44494
spec 43715 5 43743
subst 44915 44910 44901 44916 44913
subst 44902 44910 44908 44914 44917
subst 44902 44908 44903 44909 44918
subst 44902 44903 43981 44907 44919
= 44880 882
refl 83
law 44922
subst 44921 59 64 43708 44923
subst 44891 44901 43981 44920 44924
subst 44891 43981 42674 44900 44925
refl 44879
law 44927
subst 44890 83 42674 44926 44928
subst 44882 44883 936 44889 44929
spec 43053 59 43054
subst 44878 44879 936 44930 44931
gen 44932
gen 44933
gen 44934
gen 44935
mp 941 44876 44936
intro 44937
* 17 43620
s 44939
= 37398 44940
imp 44941 89
all 44942
imp 44943 89
s 59
* 6 44945
= 44946 927
spec 44942 44945 4717
s 64
* 193 44949
* 1 1
* 1 44951
s 44952
= 44950 44953
* 6 5
s 44955
* 38302 44956
= 44957 1
+ 44951 44952
+ 44951 44959
+ 44951 44960
+ 1 44961
+ 1 44962
+ 1 44963
+ 51 44964
+ 51 44965
* 193 193
* 193 44967
s 44968
* 6 6
* 6 44970
s 44971
= 1 44972
= 44972 1
+ 44965 51
+ 925 926
+ 925 44976
+ 925 44977
+ 5 44978
+ 5 44979
+ 5 44980
+ 51 44981
+ 44982 51
= 44983 1
+ 44964 51
+ 51 44985
+ 44981 51
+ 51 44987
= 44988 304
= 44987 1
+ 51 44963
+ 1 44991
spec 27277 44963 27279
+ 44963 51
+ 1 44994
+ 44980 51
+ 5 44996
= 44997 8
= 44996 1
+ 51 44962
+ 1 45000
spec 27277 44962 27279
+ 44962 51
+ 1 45003
+ 44979 51
+ 5 45005
= 45006 8
= 45005 1
+ 51 44961
+ 1 45009
spec 27277 44961 27279
+ 44961 51
+ 1 45012
+ 44978 51
+ 5 45014
= 45015 8
= 45014 1
+ 51 44960
+ 44951 45018
+ 925 304
+ 925 1
+ 51 45021
= 45020 45022
+ 43620 8
+ 43620 1
+ 5 45025
= 45024 45026
all 45027
spec 34 44951 4717
spec 45028 51 45029
spec 45023 44960 45030
+ 44960 51
+ 44951 45032
+ 44977 51
+ 925 45034
= 45035 45021
= 45034 1
+ 51 44959
+ 44951 45038
spec 45023 44959 45030
+ 44959 51
+ 44951 45041
+ 44976 51
+ 925 45043
= 45044 45021
= 45043 1
+ 51 44952
+ 44951 45047
spec 45023 44952 45030
+ 44952 51
+ 44951 45050
+ 926 51
+ 925 45052
= 45053 45021
+ 926 1
+ 1 926
= 45055 45056
spec 15 44952 4717
spec 45057 51 45058
refl 45051
law 45060
subst 45054 45050 45047 45059 45061
+ 44976 1
+ 925 45055
= 45063 45064
+ 43620 5
+ 45066 1
= 45067 45024
all 45068
spec 23 44951 4717
spec 45069 44952 45070
spec 45065 51 45071
subst 45046 45051 45048 45062 45072
subst 45046 45048 45038 45049 45073
refl 45042
law 45075
subst 45045 45041 45038 45074 45076
+ 44977 1
+ 925 45063
= 45078 45079
spec 45069 44959 45070
spec 45080 51 45081
subst 45037 45042 45039 45077 45082
subst 45037 45039 45018 45040 45083
refl 45033
law 45085
subst 45036 45032 45018 45084 45086
+ 44978 1
+ 925 45078
= 45088 45089
spec 45069 44960 45070
spec 45090 51 45091
subst 45017 45033 45019 45087 45092
subst 45017 45019 45009 45031 45093
refl 45013
law 45095
subst 45016 45012 45009 45094 45096
+ 44979 1
+ 5 45088
= 45098 45099
spec 22 44961 27294
spec 45100 51 45101
subst 45008 45013 45010 45097 45102
subst 45008 45010 45000 45011 45103
refl 45004
law 45105
subst 45007 45003 45000 45104 45106
+ 44980 1
+ 5 45098
= 45108 45109
spec 22 44962 27294
spec 45110 51 45111
subst 44999 45004 45001 45107 45112
subst 44999 45001 44991 45002 45113
refl 44995
law 45115
subst 44998 44994 44991 45114 45116
+ 44981 1
+ 5 45108
= 45118 45119
spec 22 44963 27294
spec 45120 51 45121
subst 44990 44995 44992 45117 45122
subst 44990 44992 44965 44993 45123
refl 44986
law 45125
subst 44989 44985 44965 45124 45126
+ 44982 1
+ 51 45118
= 45128 45129
spec 43667 44964 43668
spec 45130 51 45131
subst 44984 44986 44966 45127 45132
s 44965
= 1 44983
+ 44965 0
s 45136
+ 44982 0
s 45138
= 45139 193
add0 44965
law 45141
refl 45137
law 45143
subst 45140 45136 44965 45142 45144
addS 44965 0
law 45146
subst 44984 45137 45134 45145 45147
refl 44975
law 45149
subst 45135 44975 45134 45148 45150
= 44972 193
= 44971 1
+ 1 44951
+ 1 45154
+ 51 45155
* 304 45156
+ 5 925
+ 5 45158
+ 51 45159
* 26910 45160
= 45161 1
+ 1 44960
+ 45156 45163
+ 5 44977
+ 45160 45165
= 45166 1
+ 45155 45163
+ 51 45168
+ 45159 45165
+ 51 45170
= 45171 304
= 45170 1
+ 45154 45163
+ 1 45174
+ 45158 45165
+ 5 45176
= 45177 8
= 45176 1
+ 44951 45163
+ 1 45180
+ 925 45165
+ 5 45182
= 45183 8
+ 925 8
+ 5 45021
= 45185 45186
spec 45028 1 45029
spec 45187 44960 45188
refl 45181
law 45190
subst 45184 45180 44962 45189 45191
+ 45158 1
= 45193 45186
spec 22 44951 27294
spec 45194 45163 45195
subst 45179 45181 44963 45192 45196
refl 45175
law 45198
subst 45178 45174 44963 45197 45199
+ 45159 1
+ 5 45193
= 45201 45202
spec 22 45154 27294
spec 45203 45163 45204
subst 45173 45175 44964 45200 45205
refl 45169
law 45207
subst 45172 45168 44964 45206 45208
+ 45160 1
+ 51 45201
= 45210 45211
spec 43667 45155 43668
spec 45212 45163 45213
subst 45167 45169 44965 45209 45214
* 51 45156
* 1 45156
+ 45216 45217
* 51 45160
* 5 45160
+ 45219 45220
= 45221 1
+ 45156 45217
+ 45160 45220
= 45224 45210
= 45220 1
* 1 45155
+ 52 45227
* 5 45159
+ 41797 45229
= 45230 1
+ 1 45227
+ 5 45229
= 45233 8
= 45229 1
* 1 45154
+ 44951 45236
* 5 45158
+ 925 45238
= 45239 45021
* 5 8
+ 925 59
= 45241 45242
spec 73 1 41849
spec 45243 44951 45244
refl 45237
law 45246
subst 45240 45236 44959 45245 45247
spec 45243 45154 45244
subst 45235 45237 44960 45248 45249
refl 45232
law 45251
subst 45234 45227 44960 45250 45252
+ 1 45229
= 45230 45254
refl 45228
law 45256
subst 45255 52 1 41857 45257
subst 45231 45232 45163 45253 45258
spec 41864 45155 41865
subst 45226 45228 45163 45259 45260
refl 45223
law 45262
subst 45225 45217 45163 45261 45263
+ 1 45220
= 45221 45265
= 45219 1
* 51 45155
+ 43786 45268
* 51 45159
+ 43786 45270
= 45271 1
+ 51 45268
+ 51 45270
= 45274 304
= 45270 1
* 51 45154
+ 55 45277
* 51 45158
+ 218 45279
= 45280 1
+ 1 45277
+ 5 45279
= 45283 8
= 45279 1
* 51 44951
+ 55 45286
* 51 925
+ 218 45288
= 45289 1
+ 1 45286
+ 5 45288
= 45292 8
spec 56 44951 4717
refl 45291
law 45295
subst 45293 45286 44951 45294 45296
+ 1 45288
= 45289 45298
refl 45287
law 45300
subst 45299 55 1 27305 45301
subst 45290 45291 45154 45297 45302
spec 43142 1 43143
spec 43141 44951 45304
subst 45285 45287 45154 45303 45305
refl 45282
law 45307
subst 45284 45277 45154 45306 45308
+ 1 45279
= 45280 45310
refl 45278
law 45312
subst 45311 55 1 27305 45313
subst 45281 45282 45155 45309 45314
spec 43141 45154 45304
subst 45276 45278 45155 45315 45316
refl 45273
law 45318
subst 45275 45268 45155 45317 45319
+ 1 45270
= 45271 45321
refl 45269
law 45323
subst 45322 43786 51 43801 45324
subst 45272 45273 45156 45320 45325
spec 43808 45155 43809
subst 45267 45269 45156 45326 45327
refl 45218
law 45329
subst 45266 45216 45156 45328 45330
subst 45222 45223 45164 45264 45331
spec 26914 1 26915
spec 26913 45156 45333
subst 45162 45218 45164 45332 45334
subst 45162 45164 44965 45215 45335
* 304 44967
* 26910 44970
= 45338 26911
= 44970 1
* 304 304
* 26910 26910
= 45342 1
+ 304 45154
spec 43666 45154 44224
* 1 304
+ 43806 45346
* 51 26910
* 5 26910
+ 45348 45349
= 45350 1
+ 304 45346
+ 26910 45349
= 45353 43665
= 45349 1
+ 52 44951
+ 41797 925
+ 1 925
= 45357 45358
refl 45356
law 45360
subst 45359 52 1 41857 45361
spec 41864 1 41865
subst 45355 45356 45154 45362 45363
refl 45352
law 45365
subst 45354 45346 45154 45364 45366
+ 1 45349
= 45350 45368
= 45348 1
+ 43786 218
= 45371 1
+ 51 55
+ 51 218
= 45374 304
refl 45373
law 45376
subst 45375 55 1 27305 45377
= 45371 27309
refl 43807
law 45380
subst 45379 43786 51 43801 45381
subst 45372 45373 304 45378 45382
spec 43808 1 43809
subst 45370 43807 304 45383 45384
refl 45347
law 45386
subst 45369 43806 304 45385 45387
subst 45351 45352 45344 45367 45388
spec 26913 304 45333
subst 45343 45347 45344 45389 45390
subst 45343 45344 45156 45345 45391
* 304 193
* 26910 6
= 45394 26911
refl 45393
law 45396
subst 45395 193 304 31878 45397
* 1 6
= 44970 45399
refl 44967
law 45401
subst 45400 193 304 31878 45402
subst 45340 45393 45341 45398 45403
subst 45340 45341 45156 45392 45404
refl 45337
law 45406
subst 45339 44967 45156 45405 45407
* 1 44970
= 44971 45409
refl 44968
law 45411
subst 45410 193 304 31878 45412
subst 45153 45337 45157 45408 45413
subst 45153 45157 44965 45336 45414
refl 44969
law 45416
subst 45152 44968 44965 45415 45417
subst 44974 45134 44975 45151 45418
subst 44974 44975 44966 45133 45419
subst 44973 44969 44966 45420 45417
+ 51 304
+ 51 45154
* 45422 45423
+ 51 26910
+ 51 45158
* 45425 45426
= 45427 1
+ 1 45163
+ 51 45429
+ 45423 45430
+ 5 45165
+ 51 45432
+ 45426 45433
= 45434 1
+ 45154 45430
+ 51 45436
+ 45158 45433
+ 51 45438
= 45439 304
= 45438 1
+ 44951 45430
+ 1 45442
+ 925 45433
+ 5 45444
= 45445 8
= 45444 1
+ 44951 45429
+ 51 45448
+ 925 45432
+ 51 45450
= 45451 304
= 45450 1
spec 45187 45163 45188
subst 45453 45181 44963 45192 45454
refl 45449
law 45456
subst 45452 45448 44963 45455 45457
spec 45023 45429 45030
subst 45447 45449 44991 45458 45459
refl 45443
law 45461
subst 45446 45442 44991 45460 45462
spec 45194 45430 45195
subst 45441 45443 44992 45463 45464
subst 45441 44992 44965 44993 45465
refl 45437
law 45467
subst 45440 45436 44965 45466 45468
+ 45426 1
+ 51 45193
= 45470 45471
spec 43667 45154 43668
spec 45472 45430 45473
subst 45435 45437 44966 45469 45474
* 51 45423
* 304 45423
+ 45476 45477
* 51 45426
* 26910 45426
+ 45479 45480
= 45481 1
+ 45423 45477
+ 45426 45480
= 45484 45470
= 45480 1
+ 1 44959
+ 45423 45487
+ 5 44976
+ 45426 45489
= 45490 1
+ 45154 45487
+ 51 45492
+ 45158 45489
+ 51 45494
= 45495 304
= 45494 1
+ 44951 45487
+ 1 45498
+ 925 45489
+ 5 45500
= 45501 8
spec 45187 44959 45188
refl 45499
law 45504
subst 45502 45498 45163 45503 45505
spec 45194 45487 45195
subst 45497 45499 45429 45506 45507
refl 45493
law 45509
subst 45496 45492 45429 45508 45510
spec 45472 45487 45473
subst 45491 45493 45430 45511 45512
* 1 45423
+ 45476 45514
* 5 45426
+ 45479 45516
= 45517 1
+ 45423 45514
+ 45426 45516
= 45520 45470
= 45516 1
+ 52 45236
+ 41797 45238
= 45524 1
+ 1 45236
+ 5 45238
= 45527 8
refl 45526
law 45529
subst 45528 45236 44959 45245 45530
+ 1 45238
= 45524 45532
refl 45523
law 45534
subst 45533 52 1 41857 45535
subst 45525 45526 45487 45531 45536
spec 41864 45154 41865
subst 45522 45523 45487 45537 45538
refl 45519
law 45540
subst 45521 45514 45487 45539 45541
+ 1 45516
= 45517 45543
= 45479 1
+ 43786 45277
+ 43786 45279
= 45547 1
+ 51 45277
+ 51 45279
= 45550 304
refl 45549
law 45552
subst 45551 45277 45154 45306 45553
= 45547 45310
refl 45546
law 45556
subst 45555 43786 51 43801 45557
subst 45548 45549 45423 45554 45558
spec 43808 45154 43809
subst 45545 45546 45423 45559 45560
refl 45515
law 45562
subst 45544 45476 45423 45561 45563
subst 45518 45519 45488 45542 45564
spec 26913 45423 45333
subst 45486 45515 45488 45565 45566
subst 45486 45488 45430 45513 45567
refl 45483
law 45569
subst 45485 45477 45430 45568 45570
+ 1 45480
= 45481 45572
refl 45478
law 45574
subst 45573 45476 45423 45561 45575
subst 45482 45483 45431 45571 45576
* 45425 1
+ 55 26911
= 45578 45579
spec 26914 304 26915
spec 45580 45423 45581
subst 45428 45478 45431 45577 45582
subst 45428 45431 44966 45475 45583
* 193 1
s 45585
* 45422 45586
* 45425 44956
= 45588 45578
= 44956 1
+ 45154 51
+ 45158 51
= 45592 1
+ 51 44951
+ 1 45594
spec 27277 44951 27279
+ 44951 51
+ 1 45597
+ 925 51
+ 5 45599
= 45600 8
= 45021 45358
spec 15 44951 4717
spec 45602 51 45603
refl 45598
law 45605
subst 45601 45597 45594 45604 45606
spec 45194 51 45195
subst 45593 45598 45595 45607 45608
subst 45593 45595 45423 45596 45609
s 45154
= 1 45592
+ 45154 0
s 45613
+ 45158 0
s 45615
= 45616 193
add0 45154
law 45618
refl 45614
law 45620
subst 45617 45613 45154 45619 45621
addS 45154 0
law 45623
subst 45593 45614 45611 45622 45624
refl 45591
law 45626
subst 45612 45591 45611 45625 45627
= 44956 193
= 44955 1
* 304 1
* 26910 5
= 45632 1
+ 55 44951
+ 218 925
= 45635 45358
refl 45634
law 45637
subst 45636 55 1 27305 45638
spec 26913 1 45333
subst 45633 45634 45154 45639 45640
= 44955 64
refl 45585
law 45643
subst 45642 193 304 31878 45644
subst 45630 45631 45154 45641 45645
refl 45586
law 45647
subst 45629 45585 45154 45646 45648
subst 45590 45611 45591 45628 45649
subst 45590 45591 45423 45610 45650
refl 45587
law 45652
subst 45589 45586 45423 45651 45653
* 1 44956
= 44957 45655
s 193
= 38302 1
+ 304 51
+ 26910 51
= 45660 1
+ 51 27281
+ 51 27283
= 45663 304
refl 45662
law 45665
subst 45664 27281 304 27287 45666
spec 43666 51 44224
subst 45661 45662 45422 45667 45668
s 304
= 1 45660
+ 304 0
s 45672
+ 26910 0
s 45674
= 45675 193
add0 304
law 45677
refl 45673
law 45679
subst 45676 45672 304 45678 45680
addS 304 0
law 45682
subst 45661 45673 45670 45681 45683
refl 45659
law 45685
subst 45671 45659 45670 45684 45686
= 38302 193
refl 45657
law 45689
subst 45688 193 304 31878 45690
subst 45658 45670 45659 45687 45691
subst 45658 45659 45422 45669 45692
* 45657 45586
refl 45694
law 45695
subst 45656 45657 45422 45693 45696
subst 44958 45587 45424 45654 45697
subst 44958 45424 44966 45584 45698
subst 44958 44966 44969 45421 45699
subst 44954 193 5 37921 45700
mp 44947 44948 45701
intro 45702
mp 44944 4717 45703
intro 45704
gen 45705
mp 196 37914 45706
intro 45707
dne 45708
intro 45709
gen 45710
mp 933 44938 45711
intro 45712
mp 192 38109 37791
intro 45714
gen 45715
mp 924 45713 45716
intro 45717
imp 1263 908
imp 308 45719
all 45720
imp 45721 912
imp 45722 89
imp 45723 89
imp 308 45724
imp 45725 89
imp 45726 89
all 45727
imp 45728 89
imp 920 45729
all 45730
imp 1306 908
imp 308 45732
all 45733
imp 45734 200
imp 45735 89
imp 45736 89
imp 308 45737
imp 45738 89
imp 45739 89
all 45740
imp 45741 89
ind 920
= 59 168
imp 45744 89
all 45745
imp 45746 89
imp 1306 45747
imp 308 45748
all 45749
imp 102 89
imp 45750 45751
imp 45752 89
imp 45753 89
imp 483 45754
imp 45755 89
spec 45740 193 4717
mp 483 4717 44189
spec 33628 0 34530
mp 308 45759 4717
mp 1306 45760 4717
mp 1302 38278 45761
intro 45762
dne 45763
intro 45764
intro 45765
gen 45766
mp 45750 4717 45767
mp 102 45768 41143
intro 45769
mp 45753 45758 45770
intro 45771
mp 45756 45757 45772
intro 45773
mp 45742 45743 45774
imp 38438 908
imp 308 45776
all 45777
imp 45778 38193
imp 45779 89
imp 45780 89
imp 308 45781
imp 45782 89
imp 45783 89
all 45784
imp 45785 89
* 5 168
= 304 45787
imp 45788 89
all 45789
imp 45790 89
* 17 329
= 59 45792
imp 45793 89
all 45794
imp 45795 89
imp 1263 45796
imp 308 45797
all 45798
= 113 45787
imp 45800 89
all 45801
imp 45802 89
imp 45803 89
imp 45799 45804
imp 45805 89
imp 45806 89
imp 45791 45807
imp 45808 89
spec 45784 45399 4717
spec 816 1 4717
spec 815 6 45811
mp 308 45812 4717
mp 1259 45813 38472
mp 45791 4717 45814
= 1 168
imp 45816 89
= 70 112
imp 45818 89
all 45819
imp 45820 89
= 70 148
imp 45822 89
all 45823
imp 45824 89
imp 45821 45825
spec 893 1 4717
spec 892 5 45827
spec 45826 168 45828
imp 562 993
imp 308 45830
spec 45831 1 4717
mp 308 45832 4717
spec 895 17 6597
spec 209 168 43501
mp 1263 45835 4717
mp 45817 45836 4717
mp 628 45834 45837
mp 451 45833 45838
mp 908 45829 45839
mp 45796 4717 45840
intro 45841
= 64 45787
spec 45794 5 4717
= 26919 45792
subst 2101 1 168 4717 8369
* 1 329
= 616 45847
spec 66 168 4717
spec 45848 5 45849
subst 45845 168 1 45846 45850
mp 45843 45844 45851
intro 45852
mp 45796 4717 45853
intro 45854
mp 45817 45842 45855
intro 45856
dne 45857
intro 45858
intro 45859
gen 45860
mp 45799 4717 45861
= 8 45787
imp 45863 89
all 45864
imp 45865 89
spec 32893 1 32894
spec 33463 45399 45867
mp 121 45868 4717
spec 903 1 4717
spec 902 6 45870
mp 1259 45871 38472
mp 45866 45869 45872
mp 45803 45862 45873
intro 45874
mp 45806 45815 45875
intro 45876
mp 45809 45810 45877
intro 45878
intro 45879
mp 121 4717 4717
intro 45881
intro 45882
mp 913 4717 45883
intro 45884
dne 45885
mp 121 45880 45886
intro 45887
mp 911 4717 4717
intro 45889
intro 45890
mp 913 4717 45891
intro 45892
dne 45893
mp 911 45888 45894
intro 45895
mp 914 4717 4717
intro 45897
intro 45898
mp 916 4717 45899
intro 45900
dne 45901
mp 914 45896 45902
intro 45903
mp 916 4717 40476
intro 45905
dne 45906
mp 308 45904 45907
intro 45908
mp 917 45909 4717
mp 45786 4717 45910
intro 45911
gen 45912
mp 919 4717 45913
intro 45914
dne 45915
intro 45916
gen 45917
mp 45731 45775 45918
gen 45919
mp 922 45718 45920
intro 45921
+ 32450 1
= 45923 69
imp 45924 89
all 45925
imp 45926 89
= 25 32450
imp 45928 89
all 45929
imp 45930 89
= 113 32452
imp 45932 89
all 45933
imp 45934 89
= 32817 5
imp 45936 89
all 45937
imp 45938 89
imp 45939 121
imp 45935 45940
spec 33464 41797 33465
spec 45941 59 45942
= 5 41797
imp 1569 121
spec 110 5 4717
spec 45945 41797 45946
= 1 32450
refl 41797
law 45949
subst 45948 41797 5 35579 45950
mp 45944 45947 45951
mp 45931 45943 45952
= 32817 148
imp 45954 89
all 45955
imp 45956 89
imp 308 45957
imp 33729 45958
all 33735
= 20730 148
imp 45961 89
all 45962
imp 45963 89
imp 108 45964
imp 37377 45965
all 45966
all 45967
spec 157 5 4717
spec 45968 5 45969
spec 45960 51 45970
spec 45959 1 45971
mp 40507 45972 40509
mp 308 45973 4717
mp 45927 45953 45974
intro 45975
gen 45976
gen 45977
mp 904 45922 45978
intro 45979
+ 31634 1
= 45981 27283
imp 45982 89
all 45983
imp 45984 89
= 35924 18
imp 45986 89
all 45987
imp 45988 89
imp 45989 33461
all 45990
spec 166 5 4717
spec 45991 1 45992
spec 164 51 45993
= 169 27283
imp 45995 89
all 45996
imp 45997 89
= 45981 168
imp 45999 89
all 46000
imp 46001 89
+ 27670 1
= 46003 329
imp 46004 89
all 46005
imp 46006 89
= 46003 5
imp 46008 89
all 46009
imp 46010 89
imp 3839 46011
imp 46007 46012
+ 27675 1
= 46014 17
imp 46015 89
all 46016
imp 46017 89
= 46014 5
imp 46019 89
all 46020
imp 46021 89
imp 108 46022
imp 46018 46023
all 46024
spec 125 27283 4717
spec 46025 6 46026
spec 46013 27281 46027
= 27283 6
imp 31636 46011
spec 110 27283 4717
spec 46030 6 46031
refl 6
law 46033
subst 45816 6 26910 31653 46034
subst 31636 26910 6 46035 31633
mp 46029 46032 46036
mp 46002 46028 46037
= 7 27283
imp 46039 89
all 46040
imp 46041 89
imp 186 3839
imp 37382 46043
spec 40566 193 40567
spec 46044 27281 46045
mp 173 46046 4717
= 193 27281
imp 31862 186
spec 110 193 4717
spec 46049 27281 46050
subst 31863 27281 304 27287 31876
subst 31862 304 27281 46052 31878
mp 46048 46051 46053
mp 46042 46047 46054
mp 45998 46038 46055
mp 45985 45994 46056
intro 46057
gen 46058
gen 46059
mp 897 45980 46060
intro 46061
= 32472 934
imp 46063 89
all 46064
imp 46065 89
* 112 64
= 46067 69
spec 46064 64 4717
* 127 1307
= 46070 1
* 882 5
* 1562 17
= 46073 26919
refl 46072
law 46075
subst 46074 882 17 4717 46076
= 1 46073
spec 32008 5 35807
subst 46078 46072 46067 46079 46076
subst 46071 46072 69 46077 46080
mp 46068 46069 46081
intro 46082
mp 46066 4717 46083
intro 46084
gen 46085
mp 885 4717 46086
intro 46087
dne 46088
intro 46089
gen 46090
gen 46091
gen 46092
mp 894 46062 46093
intro 46094
= 7 355
imp 46096 89
all 46097
imp 46098 89
imp 503 505
= 330 253
imp 46101 89
all 46102
imp 46103 89
imp 46104 89
imp 451 46105
imp 46106 89
imp 46107 89
imp 36230 46108
imp 46109 89
imp 46110 89
all 46111
imp 46112 89
imp 387 46113
imp 495 46114
imp 46115 89
imp 30836 46116
imp 46117 89
imp 46118 89
imp 46100 46119
imp 46120 89
imp 859 46121
imp 204 46122
imp 797 46123
imp 387 46124
imp 495 46125
imp 1439 393
= 563 691
imp 46128 89
all 46129
imp 46130 89
imp 46131 89
imp 562 46132
imp 46133 89
imp 46134 89
imp 33030 46135
imp 46136 89
imp 46137 89
all 46138
imp 46139 89
imp 499 46140
imp 2606 46141
imp 46142 89
imp 506 46143
imp 46144 89
imp 46145 89
imp 46127 46146
imp 46147 89
imp 46104 46148
imp 451 46149
imp 2500 46150
imp 499 46151
imp 2606 46152
all 46153
= 563 310
imp 46155 89
all 46156
imp 46157 89
imp 46158 89
imp 562 46159
imp 46160 89
imp 46161 89
imp 36308 46162
imp 46163 89
imp 46164 89
all 46165
imp 46166 89
imp 499 46167
imp 32960 46168
imp 46169 89
imp 506 46170
imp 46171 89
imp 46172 89
imp 38633 46173
imp 46174 89
imp 38146 46175
imp 451 46176
imp 38142 46177
imp 499 46178
imp 32960 46179
all 46180
all 46181
spec 592 17 4717
spec 46182 1 46183
spec 46154 5 46184
spec 46126 1 46185
mp 383 46186 4717
imp 797 308
imp 2500 308
all 46189
spec 835 17 4717
spec 33626 17 33631
mp 1622 46192 33633
mp 383 46193 4717
mp 499 46191 46194
spec 46190 5 46195
spec 46188 1 46196
mp 831 46197 4717
mp 308 46187 46198
mp 831 46199 4717
mp 92 46200 43270
+ 219 1
= 46202 355
imp 46203 89
all 46204
imp 46205 89
= 7 219
imp 46207 89
all 46208
imp 46209 89
= 169 27743
imp 46211 89
all 46212
imp 46213 89
= 27744 5
imp 46215 89
all 46216
imp 46217 89
imp 46218 186
imp 46214 46219
s 55
spec 27450 46221 27451
spec 46220 26919 46222
= 193 46221
spec 46049 46221 46050
= 1 219
= 219 1
= 219 193
refl 46221
law 46229
subst 46228 55 1 27305 46230
subst 46227 193 27281 31877 46231
subst 46227 27281 304 27287 46232
subst 46226 46221 304 46233 46230
subst 31862 304 46221 46234 31878
mp 46224 46225 46235
mp 46210 46223 46236
= 2751 355
imp 46238 89
all 46239
imp 46240 89
= 46202 148
imp 46242 89
all 46243
imp 46244 89
= 27744 146
imp 46246 89
all 46247
imp 46248 89
imp 33709 46218
imp 46249 46250
+ 27659 1
= 46252 17
imp 46253 89
all 46254
imp 46255 89
= 46252 5
imp 46257 89
all 46258
imp 46259 89
imp 108 46260
imp 46256 46261
all 46262
spec 125 46221 4717
spec 46263 70 46264
spec 46251 26919 46265
= 27744 1562
imp 46267 89
all 46268
imp 46269 89
imp 108 46270
imp 387 46271
imp 495 46272
= 27744 20843
imp 46274 89
all 46275
imp 46276 89
imp 108 46277
imp 387 46278
imp 2606 46279
all 46280
spec 27761 17 27762
spec 46281 1 46282
spec 46273 1 46283
mp 383 46284 4717
mp 308 46285 46198
mp 92 46286 43270
mp 46245 46266 46287
spec 36516 26919 36517
mp 43706 46289 43738
mp 46241 46288 46290
mp 46206 46237 46291
mp 46099 46201 46292
intro 46293
intro 46294
gen 46295
gen 46296
gen 46297
mp 881 46095 46298
intro 46299
+ 44281 1
= 46301 148
imp 46302 89
all 46303
imp 46304 89
= 842 44281
imp 46306 89
all 46307
imp 46308 89
= 2511 40179
imp 46310 89
all 46311
imp 46312 89
+ 40179 1
= 46314 5
imp 46315 89
all 46316
imp 46317 89
= 2511 5
imp 46319 89
all 46320
imp 46321 89
imp 46318 46322
imp 46313 46323
= 35708 17
imp 46325 89
all 46326
imp 46327 89
= 35708 5
imp 46329 89
all 46330
imp 46331 89
imp 108 46332
imp 46328 46333
all 46334
spec 125 43614 4717
spec 46335 33323 46336
spec 46324 70 46337
+ 146 51
+ 46339 1
= 46340 44281
imp 46341 89
all 46342
imp 46343 89
= 842 46339
imp 46345 89
all 46346
imp 46347 89
+ 2509 51
= 2511 46349
imp 46350 89
all 46351
imp 46352 89
+ 46349 1
= 46354 5
imp 46355 89
all 46356
imp 46357 89
imp 46358 46322
imp 46353 46359
+ 148 51
spec 46335 46361 46336
spec 46360 33323 46362
= 43614 46361
= 841 1
imp 46365 46322
spec 110 43614 4717
spec 46366 46361 46367
= 1 46339
= 46339 1
spec 44470 51 44471
= 46339 27281
refl 46361
law 46373
subst 46372 148 355 43073 46374
subst 46370 43833 43634 46371 46375
subst 46369 46361 43634 46376 46374
s 355
+ 31978 51
= 1 46379
= 46379 1
+ 31978 0
s 46382
= 46383 193
add0 355
law 46385
refl 43839
law 46387
subst 46384 43838 355 46386 46388
addS 355 0
law 46390
subst 46381 43839 46378 46389 46391
refl 43833
law 46393
subst 46380 43833 46378 46392 46394
= 841 193
refl 43614
law 46397
subst 46396 148 355 43073 46398
subst 46365 46378 43833 46395 46399
subst 46365 43833 43634 46371 46400
subst 46365 43634 46361 46377 46401
mp 46364 46368 46402
mp 46348 46363 46403
+ 146 17
+ 46405 1
= 46406 44281
imp 46407 89
all 46408
imp 46409 89
= 46340 46405
imp 46411 89
all 46412
imp 46413 89
+ 2509 112
= 46354 46415
imp 46416 89
all 46417
imp 46418 89
+ 46415 1
= 46420 5
imp 46421 89
all 46422
imp 46423 89
imp 46424 46358
imp 46419 46425
+ 31212 51
+ 46427 1
= 46428 17
imp 46429 89
all 46430
imp 46431 89
= 46428 5
imp 46433 89
all 46434
imp 46435 89
imp 108 46436
imp 46432 46437
all 46438
+ 148 5
spec 125 46361 4717
spec 46439 46440 46441
spec 46426 33323 46442
= 147 146
imp 46444 89
all 46445
imp 46446 89
= 32237 2509
imp 46448 89
all 46449
imp 46450 89
= 46354 31935
imp 46452 89
all 46453
imp 46454 89
imp 308 46455
imp 46451 46456
+ 31212 1
= 46458 31212
imp 46459 89
all 46460
imp 46461 89
+ 31212 17
+ 46463 1
+ 31212 5
= 46464 46465
imp 46466 89
all 46467
imp 46468 89
imp 108 46469
imp 46462 46470
all 46471
= 1801 112
imp 46473 89
all 46474
imp 46475 89
+ 1800 17
+ 46477 1
= 46478 135
imp 46479 89
all 46480
imp 46481 89
imp 108 46482
imp 46476 46483
all 46484
all 46485
spec 144 148 4717
spec 46486 148 46487
spec 46472 51 46488
spec 46457 5 46489
spec 92 148 4717
mp 46447 46490 46491
mp 387 46492 4717
mp 46414 46443 46493
= 46440 33323
= 46405 1
imp 46496 46424
spec 110 46440 4717
spec 46497 33323 46498
= 1 44281
subst 46500 33323 44602 44751 44749
+ 355 5
spec 44470 5 44471
= 46405 42
refl 46440
law 46505
subst 46504 148 355 43073 46506
subst 46496 46502 44602 46503 46507
subst 46496 44602 33323 46501 46508
mp 46495 46499 46509
mp 46410 46494 46510
mp 46344 46404 46511
mp 46309 46338 46512
= 46314 1562
imp 46514 89
all 46515
imp 46516 89
imp 121 46517
imp 25223 46518
* 748 17
+ 46520 1
= 46521 20843
imp 46522 89
all 46523
imp 46524 89
imp 108 46525
imp 25227 46526
all 46527
* 2281 17
+ 46529 1
= 46530 148
imp 46531 89
all 46532
imp 46533 89
imp 108 46534
imp 34167 46535
all 46536
all 46537
spec 157 329 4717
spec 46538 17 46539
spec 46528 5 46540
spec 46519 1 46541
mp 840 46542 4717
mp 108 46543 4717
mp 46305 46513 46544
intro 46545
intro 46546
intro 46547
gen 46548
gen 46549
gen 46550
gen 46551
mp 853 46300 46552
intro 46553
imp 783 308
all 46555
imp 833 46556
all 46557
imp 720 308
all 46559
ind 833
imp 354 721
spec 723 5 4717
spec 46562 1 46563
mp 720 46564 4717
subst 2101 1 51 46565 8369
subst 308 51 1 46566 36641
intro 46567
gen 46568
mp 46560 46561 46569
= 5 8568
imp 46571 89
imp 36230 46572
imp 46573 89
imp 46574 89
all 46575
imp 46576 89
imp 36171 46577
imp 35627 89
imp 35439 46579
all 46580
spec 808 17 4717
spec 46581 5 46582
spec 46578 1 46583
mp 783 46584 4717
mp 799 4717 4717
intro 46586
intro 46587
mp 801 4717 46588
intro 46589
dne 46590
subst 1406 5 798 46591 28429
spec 815 112 45811
imp 36230 308
spec 46594 1 4717
mp 797 4717 4717
intro 46596
intro 46597
mp 801 4717 46598
intro 46599
dne 46600
mp 797 46595 46601
mp 308 46593 46602
mp 945 46603 4717
subst 308 798 5 46592 46604
mp 387 4717 46605
intro 46606
gen 46607
mp 804 46585 46608
intro 46609
dne 46610
intro 46611
gen 46612
intro 46613
gen 46614
mp 46558 46570 46615
intro 46616
gen 46617
mp 836 46554 46618
intro 46619
+ 43786 1
= 46621 69
imp 46622 89
all 46623
imp 46624 89
= 304 43786
imp 46626 89
all 46627
imp 46628 89
= 46621 5
imp 46630 89
all 46631
imp 46632 89
imp 46633 308
imp 46629 46634
spec 33629 43786 33630
spec 46635 59 46636
= 51 43786
= 51 1
imp 46639 308
spec 110 51 4717
spec 46640 43786 46641
= 1 43786
refl 43786
law 46644
subst 46643 43786 51 43801 46645
mp 46638 46642 46646
mp 46629 46637 46647
= 46621 148
imp 46649 89
all 46650
imp 46651 89
imp 308 46652
imp 499 46653
= 28183 1562
imp 46655 89
all 46656
imp 46657 89
imp 108 46658
imp 945 46659
all 46660
spec 41361 5 41362
spec 46661 51 46662
spec 46654 1 46663
mp 387 46664 4717
mp 308 46665 4717
mp 46625 46648 46666
intro 46667
intro 46668
gen 46669
gen 46670
mp 817 46620 46671
intro 46672
imp 36236 89
= 112 31608
imp 46675 89
imp 36274 46676
imp 46677 89
imp 46678 89
all 46679
imp 46680 89
s 44809
= 7 46682
imp 46683 89
all 46684
imp 46685 89
* 1 46682
+ 46687 5
= 112 46688
imp 46689 89
all 46690
imp 46691 89
imp 46692 89
imp 46686 46693
imp 46694 89
imp 46695 89
all 46696
imp 39103 89
all 46698
imp 46699 89
all 46700
spec 746 5 4717
spec 46701 1 46702
spec 744 112 46703
= 127 31660
imp 46705 89
imp 36374 46706
imp 46707 89
imp 46708 89
all 46709
imp 46710 89
spec 46709 1 4717
= 127 225
imp 46713 89
all 46714
imp 46715 89
imp 46716 89
imp 223 46717
imp 46718 89
= 395 244
imp 46720 89
all 46721
imp 46722 89
imp 46723 89
imp 242 46724
imp 46725 89
= 395 519
imp 46727 89
all 46728
imp 46729 89
imp 46730 89
imp 518 46731
imp 46732 89
imp 46726 46733
imp 2551 46734
all 46735
all 46736
= 169 2556
imp 46738 89
all 46739
imp 46740 89
+ 2561 17
= 127 46742
imp 46743 89
all 46744
imp 46745 89
imp 46746 89
imp 46741 46747
imp 46748 89
imp 46749 89
imp 46737 46750
imp 46751 89
imp 46752 89
imp 46719 46753
imp 46754 89
imp 46755 89
all 46756
imp 46757 89
spec 36272 17 4717
= 217 27743
imp 46760 89
all 46761
imp 46762 89
+ 39171 51
= 112 46764
imp 46765 89
all 46766
imp 46767 89
imp 46768 89
imp 46763 46769
imp 46770 89
* 256 127
s 46772
= 403 46773
imp 46774 89
all 46775
imp 46776 89
* 1 46773
+ 46778 401
= 252 46779
imp 46780 89
all 46781
imp 46782 89
imp 46783 89
imp 46777 46784
imp 46785 89
imp 1208 46786
imp 510 46787
all 46788
all 46789
imp 46790 46696
imp 46791 89
imp 46792 89
imp 46771 46793
imp 46794 89
spec 46756 5 4717
mp 46771 4717 4717
= 330 2952
imp 46798 89
all 46799
imp 46800 89
* 1264 252
s 46802
= 514 46803
imp 46804 89
all 46805
imp 46806 89
* 1 46803
+ 46808 512
= 395 46809
imp 46810 89
all 46811
imp 46812 89
imp 46813 89
imp 46807 46814
imp 46815 89
imp 39891 46816
imp 46801 46817
* 256 395
s 46819
= 2611 46820
imp 46821 89
all 46822
imp 46823 89
* 1 46820
+ 46825 2609
= 309 46826
imp 46827 89
all 46828
imp 46829 89
imp 46830 89
imp 46824 46831
imp 46832 89
imp 1084 46833
imp 32599 46834
all 46835
spec 46836 5 4717
spec 46818 1 46837
= 1425 2281
imp 46839 89
all 46840
imp 46841 89
imp 22395 3839
imp 32269 46843
spec 40566 395 40567
spec 46844 748 46845
mp 510 46846 4717
spec 102 395 4717
mp 46842 46847 46848
mp 35631 46838 46849
mp 1208 46850 4717
intro 46851
intro 46852
gen 46853
gen 46854
mp 46790 4717 46855
mp 46695 46856 4717
intro 46857
mp 46792 46797 46858
intro 46859
mp 46795 46796 46860
intro 46861
mp 46758 46759 46862
intro 46863
mp 36274 4717 46864
* 35635 17
s 46866
= 693 46867
imp 46868 89
all 46869
imp 46870 89
* 1 46867
+ 46872 691
= 112 46873
imp 46874 89
all 46875
imp 46876 89
imp 46877 89
imp 46871 46878
imp 46879 89
= 563 46867
imp 46881 89
all 46882
imp 46883 89
+ 46872 127
= 112 46885
imp 46886 89
all 46887
imp 46888 89
imp 46889 89
imp 46884 46890
imp 46891 89
* 32522 112
s 46893
= 2059 46894
imp 46895 89
all 46896
imp 46897 89
* 1 46894
+ 46899 252
= 127 46900
imp 46901 89
all 46902
imp 46903 89
imp 46904 89
imp 46898 46905
imp 46906 89
= 7 46894
imp 46908 89
all 46909
imp 46910 89
+ 46899 5
= 127 46912
imp 46913 89
all 46914
imp 46915 89
imp 46916 89
imp 46911 46917
imp 46918 89
imp 46919 4781
imp 46907 46920
* 32603 127
s 46922
= 169 46923
imp 46924 89
all 46925
imp 46926 89
* 1 46923
+ 46928 17
= 252 46929
imp 46930 89
all 46931
imp 46932 89
imp 46933 89
imp 46927 46934
imp 46935 89
= 7 46923
imp 46937 89
all 46938
imp 46939 89
+ 46928 5
= 252 46941
imp 46942 89
all 46943
imp 46944 89
imp 46945 89
imp 46940 46946
imp 46947 89
imp 46948 104
imp 46936 46949
all 46950
imp 39891 104
imp 39879 46952
all 46953
all 46954
= 309 664
imp 46956 89
all 46957
imp 46958 89
imp 46959 89
imp 662 46960
imp 46961 89
= 309 676
imp 46963 89
all 46964
imp 46965 89
imp 46966 89
imp 675 46967
imp 46968 89
imp 46969 104
imp 46962 46970
all 46971
all 46972
all 46973
spec 689 17 4717
spec 46974 5 46975
spec 46955 420 46976
spec 46951 112 46977
spec 46921 31608 46978
mp 46892 46979 4717
= 2301 748
imp 46981 89
all 46982
imp 46983 89
* 748 112
s 46985
= 7 46986
imp 46987 89
all 46988
imp 46989 89
* 1 46986
+ 46991 5
= 127 46992
imp 46993 89
all 46994
imp 46995 89
imp 46996 89
imp 46990 46997
imp 46998 89
= 312 46894
imp 47000 89
all 47001
imp 47002 89
+ 46899 310
= 127 47004
imp 47005 89
all 47006
imp 47007 89
imp 47008 89
imp 47003 47009
imp 47010 89
imp 46999 47011
imp 46984 47012
imp 35631 46787
all 47014
spec 47015 127 4717
spec 47013 1 47016
spec 92 420 4717
mp 32595 47017 47018
mp 46695 47019 4717
mp 46880 46980 47020
mp 46675 46865 47021
intro 47022
mp 46678 46712 47023
intro 47024
mp 46711 4717 47025
intro 47026
gen 47027
mp 46697 46704 47028
intro 47029
dne 47030
intro 47031
mp 771 4717 4717
intro 47033
intro 47034
mp 773 4717 47035
intro 47036
dne 47037
mp 771 47032 47038
intro 47039
mp 755 4717 4717
intro 47041
intro 47042
mp 773 4717 47043
intro 47044
dne 47045
mp 755 47040 47046
intro 47047
mp 774 4717 4717
intro 47049
intro 47050
mp 776 4717 47051
intro 47052
dne 47053
mp 774 47048 47054
intro 47055
mp 776 4717 39781
intro 47057
dne 47058
mp 232 47056 47059
intro 47060
mp 777 47061 4717
mp 46681 4717 47062
intro 47063
gen 47064
mp 779 4717 47065
intro 47066
dne 47067
mp 46674 4717 47068
intro 47069
gen 47070
mp 782 4717 47071
intro 47072
dne 47073
intro 47074
gen 47075
gen 47076
gen 47077
mp 809 46673 47078
intro 47079
imp 651 89
all 47081
+ 1032 5
= 47083 17
imp 47084 89
all 47085
imp 47086 89
imp 47087 89
imp 675 47088
imp 47089 89
imp 47090 89
all 47091
imp 47092 89
* 193 5
spec 735 47094 4717
spec 47093 17 47095
imp 683 89
all 47097
imp 47098 89
spec 47097 1 4717
= 47083 252
imp 47101 89
all 47102
imp 47103 89
imp 47104 89
imp 675 47105
imp 47106 89
imp 47107 683
* 958 1
+ 47109 5
= 47110 395
imp 47111 89
all 47112
imp 47113 89
imp 47114 89
imp 38972 47115
imp 47116 89
imp 47117 38981
all 47118
= 644 309
imp 47120 89
all 47121
imp 47122 89
imp 47123 89
imp 242 47124
imp 47125 89
= 309 244
imp 47127 89
all 47128
imp 47129 89
imp 47130 89
imp 242 47131
imp 47132 89
imp 47126 47133
all 47134
all 47135
spec 740 112 4717
spec 47136 17 47137
spec 47119 5 47138
spec 47108 1 47139
mp 651 47140 4717
mp 251 47100 47141
intro 47142
mp 47099 4717 47143
intro 47144
gen 47145
mp 47082 47096 47146
intro 47147
dne 47148
gen 47149
gen 47150
gen 47151
mp 747 47080 47152
intro 47153
mp 242 4717 4717
intro 47155
intro 47156
mp 650 4717 47157
intro 47158
dne 47159
mp 242 4717 47160
mp 648 4717 4717
intro 47162
intro 47163
mp 650 4717 47164
intro 47165
dne 47166
spec 666 1 4717
+ 41248 17
= 47169 42
= 1032 663
spec 66 238 4717
spec 47171 1 47172
refl 644
law 47174
subst 47170 643 243 47173 47175
= 1 47169
subst 47177 644 127 4717 47175
subst 14983 644 244 47176 47178
mp 245 47168 47179
intro 47180
mp 668 4717 47181
intro 47182
gen 47183
mp 647 47167 47184
intro 47185
dne 47186
mp 248 47161 47187
intro 47188
intro 47189
gen 47190
gen 47191
gen 47192
gen 47193
mp 741 47154 47194
intro 47195
= 629 168
imp 47197 89
all 47198
imp 47199 89
imp 47200 89
imp 628 47201
imp 47202 89
imp 47203 89
all 47204
imp 47205 89
imp 734 47206
all 47207
= 37922 0
imp 47209 89
all 47210
imp 47211 89
imp 47212 89
imp 27427 47213
imp 47214 89
imp 47215 89
all 47216
imp 47217 89
ind 734
+ 58 0
= 47220 0
imp 47221 89
all 47222
imp 47223 89
imp 47224 89
imp 483 47225
imp 47226 89
spec 47216 0 4717
* 193 0
+ 47229 0
= 47230 0
spec 47222 0 4717
* 6 0
+ 47233 0
= 47234 1
mul0 193
law 47236
add0 47229
law 47238
subst 47235 47229 0 47237 47239
mp 47231 47232 47240
intro 47241
mp 47224 45758 47242
intro 47243
mp 47227 47228 47244
intro 47245
mp 47218 47219 47246
+ 600 5
= 47248 329
imp 47249 89
all 47250
imp 47251 89
imp 47252 89
imp 37937 47253
imp 47254 89
imp 47255 89
all 47256
imp 47257 89
mp 728 4717 4717
intro 47259
intro 47260
mp 730 4717 47261
intro 47262
dne 47263
+ 44354 5
= 47265 420
imp 47266 89
all 47267
imp 47268 89
imp 47269 89
imp 37952 47270
imp 47271 89
imp 47272 89
all 47273
imp 47274 89
= 6 329
imp 47276 89
= 39204 420
imp 47278 89
all 47279
imp 47280 89
+ 600 168
= 47282 329
imp 47283 89
all 47284
imp 47285 89
imp 47286 89
imp 47281 47287
imp 47288 89
spec 47273 6 4717
imp 31630 89
= 1265 5
imp 47292 89
all 47293
imp 47294 89
imp 47291 47295
imp 3839 47296
spec 210 6 4717
spec 47297 329 47298
mp 40515 47299 4717
mp 47277 47300 4717
mp 47281 4717 47301
+ 616 6
= 47303 168
spec 47284 1 4717
+ 421 168
= 47306 1
s 629
+ 421 17
s 47309
= 47310 193
refl 47308
law 47312
subst 47311 629 17 4717 47313
addS 616 5
law 47315
subst 47307 47308 168 47314 47316
mp 47304 47305 47317
intro 47318
mp 47286 47302 47319
intro 47320
mp 47289 47290 47321
intro 47322
mp 47275 4717 47323
intro 47324
+ 600 0
= 47326 329
imp 47327 89
all 47328
imp 47329 89
imp 47330 89
imp 37337 47331
imp 47332 89
spec 47273 0 4717
spec 483 112 4717
mp 37337 4717 47335
* 329 193
+ 47337 0
= 47338 168
spec 47328 193 4717
* 420 6
+ 47341 0
= 47342 1
+ 616 329
+ 421 420
= 47345 1
+ 64 1
+ 64 168
= 47347 47348
= 1 420
subst 45816 6 329 4717 46034
subst 47350 329 6 47351 33936
+ 58 6
refl 47353
law 47354
subst 47349 6 329 47352 47355
subst 47346 47303 168 47317 47356
mulS 329 1
law 47358
add0 47337
law 47360
subst 47343 47337 47344 47359 47361
subst 47343 47344 168 47357 47362
mp 47339 47340 47363
intro 47364
mp 47330 47336 47365
intro 47366
mp 47333 47334 47367
intro 47368
mp 47275 4717 47369
intro 47370
mp 47277 47325 47371
intro 47372
dne 47373
mp 47275 4717 47374
intro 47375
gen 47376
mp 727 47264 47377
intro 47378
dne 47379
intro 47380
mp 628 4717 4717
intro 47382
intro 47383
mp 730 4717 47384
intro 47385
dne 47386
mp 628 47381 47387
mp 47258 4717 47388
intro 47389
gen 47390
mp 733 4717 47391
intro 47392
dne 47393
intro 47394
gen 47395
mp 47208 47247 47396
gen 47397
mp 736 47196 47398
intro 47399
= 563 27743
imp 47401 89
all 47402
imp 47403 89
+ 39171 127
= 112 47405
imp 47406 89
all 47407
imp 47408 89
imp 47409 89
imp 47404 47410
imp 47411 89
imp 39179 3227
imp 47412 47413
= 169 27659
imp 47415 89
all 47416
imp 47417 89
+ 39137 17
= 127 47419
imp 47420 89
all 47421
imp 47422 89
imp 47423 89
imp 47418 47424
imp 47425 89
= 7 27659
imp 47427 89
all 47428
imp 47429 89
+ 39137 5
= 127 47431
imp 47432 89
all 47433
imp 47434 89
imp 47435 89
imp 47430 47436
imp 47437 89
imp 47438 104
imp 47426 47439
all 47440
= 395 664
imp 47442 89
all 47443
imp 47444 89
imp 47445 89
imp 662 47446
imp 47447 89
= 395 676
imp 47449 89
all 47450
imp 47451 89
imp 47452 89
imp 675 47453
imp 47454 89
imp 47455 104
imp 47448 47456
all 47457
all 47458
all 47459
spec 689 5 4717
spec 47460 1 47461
spec 687 0 47462
spec 47441 17 47463
spec 47414 51 47464
mp 342 47465 4717
mp 232 47466 4717
intro 47467
mp 342 4717 4717
intro 47469
intro 47470
mp 710 4717 47471
intro 47472
dne 47473
mp 342 47468 47474
intro 47475
mp 709 4717 4717
intro 47477
intro 47478
mp 710 4717 47479
intro 47480
dne 47481
mp 709 47476 47482
intro 47483
mp 711 4717 4717
intro 47485
intro 47486
mp 713 4717 47487
intro 47488
dne 47489
mp 711 47484 47490
intro 47491
mp 713 4717 39781
intro 47493
dne 47494
mp 232 47492 47495
intro 47496
mp 714 47497 4717
mp 1467 4717 47498
intro 47499
gen 47500
mp 716 4717 47501
intro 47502
dne 47503
mp 1485 4717 47504
intro 47505
gen 47506
mp 719 4717 47507
intro 47508
dne 47509
intro 47510
gen 47511
gen 47512
mp 724 47400 47513
intro 47514
+ 1032 17
= 47516 252
imp 47517 89
all 47518
imp 47519 89
imp 47520 89
imp 662 47521
imp 47522 89
+ 41387 112
= 47524 395
imp 47525 89
all 47526
imp 47527 89
imp 47528 89
imp 41229 47529
imp 47530 89
= 7 40623
imp 47532 89
all 47533
imp 47534 89
+ 41387 5
= 47536 395
imp 47537 89
all 47538
imp 47539 89
imp 47540 89
imp 47535 47541
imp 47542 89
imp 47543 1569
imp 47531 47544
+ 41399 17
= 47546 309
imp 47547 89
all 47548
imp 47549 89
imp 47550 89
imp 40658 47551
imp 47552 89
= 7 40654
imp 47554 89
all 47555
imp 47556 89
+ 41399 5
= 47558 309
imp 47559 89
all 47560
imp 47561 89
imp 47562 89
imp 47557 47563
imp 47564 89
imp 47565 104
imp 47553 47566
all 47567
= 617 400
imp 47569 89
all 47570
imp 47571 89
imp 47572 89
imp 615 47573
imp 47574 89
= 629 400
imp 47576 89
all 47577
imp 47578 89
imp 47579 89
imp 628 47580
imp 47581 89
imp 47582 104
imp 47575 47583
all 47584
all 47585
spec 641 127 4717
spec 47586 237 47587
spec 47568 5 47588
spec 47545 1 47589
+ 40628 5
= 395 47591
imp 47592 89
all 47593
imp 47594 89
imp 47595 89
imp 47535 47596
imp 47597 89
imp 47598 47543
+ 41421 5
= 47600 309
imp 47601 89
all 47602
imp 47603 89
imp 47604 89
imp 1075 47605
imp 47606 89
imp 1084 47607
all 47608
= 400 244
imp 47610 89
all 47611
imp 47612 89
imp 47613 89
imp 242 47614
imp 47615 89
= 644 400
imp 47617 89
all 47618
imp 47619 89
imp 47620 89
imp 242 47621
imp 47622 89
imp 47616 47623
all 47624
all 47625
spec 655 127 4717
spec 47626 112 47627
spec 47609 17 47628
spec 47599 5 47629
mp 671 47630 4717
mp 47523 47590 47631
spec 47599 1 47629
mp 683 47633 4717
mp 47107 47632 47634
intro 47635
intro 47636
gen 47637
gen 47638
gen 47639
gen 47640
gen 47641
mp 690 47515 47642
intro 47643
mp 250 4717 47157
intro 47645
dne 47646
mp 242 4717 47647
spec 47518 1 4717
= 47169 1
subst 47650 244 127 41173 47176
mp 645 47649 47651
intro 47652
mp 47520 4717 47653
intro 47654
gen 47655
mp 247 41166 47656
intro 47657
dne 47658
mp 648 47648 47659
intro 47660
intro 47661
gen 47662
gen 47663
gen 47664
gen 47665
mp 656 47644 47666
intro 47667
imp 602 89
all 47669
= 598 47309
= 27671 34026
imp 47672 27511
spec 37493 17 37494
spec 47673 421 47674
+ 44809 127
= 47676 1
+ 44354 112
+ 44809 112
= 47678 47679
spec 32399 1 32400
= 330 531
imp 47682 89
all 47683
imp 47684 89
= 563 748
imp 47686 89
all 47687
imp 47688 89
+ 532 112
= 47690 395
+ 44354 127
= 47692 395
imp 47693 204
imp 47691 47694
imp 47689 47695
= 2059 2281
imp 47697 89
all 47698
imp 47699 89
+ 2555 127
= 47701 309
* 748 1
+ 47703 252
= 47704 309
imp 47705 204
imp 47702 47706
imp 47700 47707
all 47708
= 2301 2952
imp 47710 89
all 47711
imp 47712 89
+ 3459 252
= 47714 400
* 2281 1
+ 47716 17
= 47717 400
imp 47718 204
imp 47715 47719
imp 47713 47720
all 47721
all 47722
= 563 1745
imp 47724 89
all 47725
imp 47726 89
+ 20693 112
= 47728 511
* 2952 1
+ 47730 17
= 47731 511
imp 47732 204
imp 47729 47733
imp 47727 47734
all 47735
all 47736
all 47737
all 37424
spec 610 252 4717
spec 47739 127 47740
spec 47738 17 47741
spec 47723 112 47742
spec 47709 1 47743
spec 47696 5 47744
mp 47685 47745 4717
mp 602 47746 4717
mp 599 47747 4717
mp 108 47681 47748
= 2059 748
imp 47750 89
all 47751
imp 47752 89
= 47676 395
= 47678 395
imp 47755 451
imp 47754 47756
imp 47753 47757
= 2301 2281
imp 47759 89
all 47760
imp 47761 89
+ 2555 252
= 47763 309
+ 47703 127
= 47765 309
imp 47766 204
imp 47764 47767
imp 47762 47768
all 47769
= 2282 2952
imp 47771 89
all 47772
imp 47773 89
+ 3459 395
= 47775 400
imp 47776 47719
imp 47774 47777
all 47778
all 47779
spec 47738 112 47741
spec 47780 17 47781
spec 47770 5 47782
spec 47758 1 47783
mp 597 47784 4717
mp 599 47785 4717
mp 602 47786 4717
mp 204 47749 47787
subst 1406 5 1 47788 28429
subst 2101 1 5 47789 8369
refl 47309
law 47791
subst 47680 5 1 47790 47792
= 1 47690
refl 601
law 47795
subst 47794 601 252 4717 47796
subst 24680 601 47309 47793 47797
subst 47677 252 47309 47798 4717
mp 47671 47675 47799
mp 27491 4717 47800
intro 47801
gen 47802
mp 47670 4717 47803
intro 47804
dne 47805
mp 37 4717 47806
intro 47807
gen 47808
mp 620 4717 47809
intro 47810
dne 47811
intro 47812
mp 633 4717 4717
intro 47814
intro 47815
mp 635 4717 47816
intro 47817
dne 47818
mp 633 47813 47819
intro 47820
mp 635 4717 47384
intro 47822
dne 47823
mp 628 47821 47824
intro 47825
mp 636 47826 4717
intro 47827
mp 621 4717 4717
intro 47829
intro 47830
mp 623 4717 47831
intro 47832
dne 47833
mp 621 47828 47834
intro 47835
intro 37968
intro 47837
mp 623 4717 47838
intro 47839
dne 47840
mp 615 47836 47841
intro 47842
mp 624 47843 4717
intro 47844
intro 47845
gen 47846
gen 47847
gen 47848
gen 47849
mp 642 47668 47850
intro 47851
s 47676
+ 47853 1
= 47854 47676
imp 47855 89
all 47856
imp 47857 89
spec 181 598 4717
+ 47690 1
= 47860 47676
imp 47861 89
all 47862
imp 47863 89
= 47854 47690
imp 47865 89
all 47866
imp 47867 89
+ 46985 252
s 47869
+ 47870 1
+ 46520 127
= 47871 47872
imp 47873 89
all 47874
imp 47875 89
+ 47872 1
= 47877 5
imp 47878 89
all 47879
imp 47880 89
= 47871 5
imp 47882 89
all 47883
imp 47884 89
imp 47881 47885
imp 47876 47886
* 2281 127
+ 47888 395
s 47889
+ 47890 1
= 47891 17
imp 47892 89
all 47893
imp 47894 89
= 47891 5
imp 47896 89
all 47897
imp 47898 89
imp 108 47899
imp 47895 47900
all 47901
s 598
spec 125 47903 4717
spec 47902 601 47904
spec 47887 598 47905
+ 44809 531
+ 47907 1
= 47908 47690
imp 47909 89
all 47910
imp 47911 89
= 47854 47907
imp 47913 89
all 47914
imp 47915 89
+ 46985 748
= 47871 47917
imp 47918 89
all 47919
imp 47920 89
+ 47917 1
= 47922 5
imp 47923 89
all 47924
imp 47925 89
imp 47926 47885
imp 47921 47927
spec 47902 47345 47904
spec 47928 601 47929
+ 44809 420
+ 47931 1
= 47932 47907
imp 47933 89
all 47934
imp 47935 89
= 47854 47931
imp 47937 89
all 47938
imp 47939 89
+ 46985 531
= 47871 47941
imp 47942 89
all 47943
imp 47944 89
+ 47941 1
= 47946 5
imp 47947 89
all 47948
imp 47949 89
imp 47950 47885
imp 47945 47951
+ 421 329
spec 47902 47953 47904
spec 47952 47345 47954
= 47903 47953
= 47853 1
imp 47957 47885
spec 110 47903 4717
spec 47958 47953 47959
= 1 47931
addS 421 112
law 47962
refl 47953
law 47964
subst 47961 47953 47903 47963 47965
mp 47956 47960 47966
mp 47940 47955 47967
+ 44809 1
= 47969 44809
imp 47970 89
all 47971
imp 47972 89
+ 46985 1
= 47974 46985
imp 47975 89
all 47976
imp 47977 89
+ 46985 5
= 47946 47979
imp 47980 89
all 47981
imp 47982 89
imp 5414 47983
imp 47978 47984
+ 47888 1
= 47986 47888
imp 47987 89
all 47988
imp 47989 89
+ 47888 17
+ 47991 1
+ 47888 5
= 47992 47993
imp 47994 89
all 47995
imp 47996 89
imp 108 47997
imp 47990 47998
all 47999
+ 39647 1
= 48001 112
imp 48002 89
all 48003
imp 48004 89
+ 39647 17
+ 48006 1
= 48007 135
imp 48008 89
all 48009
imp 48010 89
imp 108 48011
imp 48005 48012
all 48013
all 48014
spec 144 421 4717
spec 48015 421 48016
spec 48000 329 48017
spec 47985 420 48018
spec 92 421 4717
mp 47973 48019 48020
mp 597 48021 4717
mp 47936 47968 48022
mp 47916 47930 48023
+ 532 1
= 48025 47690
imp 48026 89
all 48027
imp 48028 89
= 47908 532
imp 48030 89
all 48031
imp 48032 89
= 47922 46520
imp 48034 89
all 48035
imp 48036 89
= 46521 5
imp 48038 89
all 48039
imp 48040 89
imp 48041 47926
imp 48037 48042
+ 47888 2281
+ 48044 1
= 48045 17
imp 48046 89
all 48047
imp 48048 89
= 48045 5
imp 48050 89
all 48051
imp 48052 89
imp 108 48053
imp 48049 48054
all 48055
spec 125 47345 4717
spec 48056 600 48057
spec 48043 601 48058
* 531 168
+ 48060 1
= 48061 532
imp 48062 89
all 48063
imp 48064 89
= 47908 48060
imp 48066 89
all 48067
imp 48068 89
* 748 329
= 47922 48070
imp 48071 89
all 48072
imp 48073 89
+ 48070 1
= 48075 5
imp 48076 89
all 48077
imp 48078 89
imp 48079 47926
imp 48074 48080
spec 48056 47341 48057
spec 48081 600 48082
= 47345 47341
= 47907 1
imp 48085 47926
spec 110 47345 4717
spec 48086 47341 48087
= 1 48060
mulS 420 5
law 48090
refl 47341
law 48092
subst 48089 47341 47345 48091 48093
mp 48084 48088 48094
mp 48069 48083 48095
= 48075 2555
imp 48097 89
all 48098
imp 48099 89
imp 3839 48100
imp 46984 48101
= 2282 2281
imp 48103 89
all 48104
imp 48105 89
= 46530 3459
imp 48107 89
all 48108
imp 48109 89
imp 108 48110
imp 48106 48111
all 48112
* 2952 17
+ 48114 1
= 48115 148
imp 48116 89
all 48117
imp 48118 89
imp 108 48119
imp 20749 48120
all 48121
all 48122
spec 157 420 4717
spec 48123 420 48124
spec 48113 6 48125
spec 48102 1 48126
mp 32595 48127 47018
mp 186 48128 4717
mp 48065 48096 48129
mp 48033 48059 48130
= 601 601
spec 48027 17 4717
mp 48132 48133 47796
intro 48134
mp 48029 48131 48135
mp 47912 48024 48136
mp 47868 47906 48137
= 601 598
= 47690 1
imp 48140 47881
spec 110 601 4717
spec 48141 598 48142
= 1 47676
refl 598
law 48145
subst 48144 598 252 4717 48146
subst 48140 252 598 48147 4717
mp 48139 48143 48148
mp 47864 48138 48149
mp 47858 47859 48150
intro 48151
mp 186 48152 33853
intro 48153
dne 48154
intro 48155
intro 48156
intro 48157
gen 48158
gen 48159
gen 48160
gen 48161
gen 48162
gen 48163
mp 611 47852 48164
intro 48165
imp 5384 1253
imp 2606 48167
spec 38256 112 38257
spec 48168 51 48169
mp 495 48170 4717
mp 503 48171 4717
mp 2792 38251 48172
intro 48173
dne 48174
intro 48175
mp 504 4717 48176
= 113 0
imp 48178 89
all 48179
imp 48180 89
imp 1117 308
imp 945 48182
spec 33629 17 33630
spec 48183 0 48184
mp 499 48185 4717
imp 3227 1117
spec 110 17 4717
spec 48187 0 48188
mp 505 48189 4717
mp 48181 48186 48190
mp 1302 38278 48191
intro 48192
dne 48193
intro 48194
mp 506 4717 48195
spec 574 1 4717
mp 456 40584 4717
intro 48198
mp 459 38887 48199
intro 48200
mp 462 48197 48201
intro 48202
intro 48203
intro 48204
mp 578 48196 48205
intro 48206
mp 581 48177 48207
intro 48208
intro 48209
intro 48210
intro 48211
intro 48212
intro 48213
gen 48214
gen 48215
gen 48216
gen 48217
mp 593 48166 48218
intro 48219
mp 186 4717 33853
intro 48221
dne 48222
intro 48223
gen 48224
gen 48225
mp 491 48220 48226
intro 48227
imp 2101 89
spec 209 5 43501
imp 912 451
spec 206 5 4717
spec 48231 1 48232
mp 200 48233 4717
mp 204 48230 48234
spec 45945 1 45946
subst 2101 1 5 4717 8369
mp 104 48236 48237
mp 108 4717 48238
intro 48239
mp 48229 48235 48240
intro 48241
gen 48242
gen 48243
mp 487 48228 48244
intro 48245
gen 37813
mp 484 48246 48247
intro 48248
mp 470 4717 4717
intro 48250
intro 48251
mp 472 4717 48252
intro 48253
dne 48254
mp 467 4717 4717
intro 48256
intro 48257
mp 469 48255 48258
intro 48259
dne 48260
mp 383 48261 4717
mp 387 48262 4717
intro 48263
intro 48264
intro 48265
gen 48266
gen 48267
gen 48268
mp 479 48249 48269
intro 48270
imp 709 276
imp 48272 89
imp 48273 89
imp 232 48274
imp 48275 89
imp 48276 89
all 48277
imp 48278 89
imp 48279 89
all 48280
imp 48281 89
= 7 1874
imp 48283 89
all 48284
imp 48285 89
imp 48286 89
imp 308 48287
imp 48288 89
imp 48289 89
imp 48282 48290
imp 48291 89
spec 366 51 4717
spec 287 5 4717
mp 48282 4717 48294
refl 218
law 48296
subst 1875 218 5 26897 48297
subst 186 5 218 48298 4717
mp 48286 40474 48299
intro 48300
mp 48289 48295 48301
intro 48302
mp 48292 48293 48303
intro 48304
intro 48305
intro 48306
mp 370 37885 48307
intro 48308
mp 373 38250 48309
intro 48310
intro 48311
gen 48312
gen 48313
mp 379 48271 48314
intro 48315
= 51 225
imp 48317 89
all 48318
imp 48319 89
imp 48320 89
imp 223 48321
imp 48322 89
= 51 244
imp 48324 89
all 48325
imp 48326 89
imp 48327 89
imp 242 48328
imp 48329 89
s 452
+ 48331 1
= 48332 258
imp 48333 89
all 48334
imp 48335 89
+ 263 452
= 51 48337
imp 48338 89
all 48339
imp 48340 89
imp 48341 89
imp 48336 48342
imp 48343 89
imp 48330 48344
imp 236 48345
all 48346
all 48347
imp 48323 89
imp 48348 48349
imp 48350 89
imp 48351 89
imp 48323 48352
imp 48353 89
imp 48354 89
all 48355
imp 48356 89
spec 285 51 4717
s 43786
= 217 48359
imp 48360 89
all 48361
imp 48362 89
* 1 48359
+ 48364 51
= 51 48365
imp 48366 89
all 48367
imp 48368 89
imp 48369 89
imp 48363 48370
imp 48371 89
* 168 51
s 48373
= 7 48374
imp 48375 89
all 48376
imp 48377 89
* 1 48374
+ 48379 5
= 51 48380
imp 48381 89
all 48382
imp 48383 89
imp 48384 89
imp 48378 48385
imp 48386 89
+ 46378 1
* 256 51
s 48389
= 48388 48390
imp 48391 89
all 48392
imp 48393 89
* 1 48390
+ 48395 355
= 51 48396
imp 48397 89
all 48398
imp 48399 89
imp 48400 89
imp 48394 48401
imp 48402 89
imp 48387 48403
imp 236 48404
all 48405
all 48406
imp 48372 89
imp 48407 48408
imp 48409 89
imp 48410 89
imp 48372 48411
imp 48412 89
spec 48355 51 4717
+ 216 0
= 48415 48359
spec 48361 0 4717
= 48415 1
= 1 48359
= 48359 1
= 48359 193
refl 48359
law 48422
subst 48421 43786 51 43801 48423
subst 48420 216 26887 26936 48424
subst 48419 48359 26887 48425 48423
+ 26887 0
add0 26887
law 48428
= 48415 26701
refl 48415
law 48431
subst 48430 216 26887 26936 48432
subst 48418 48427 26887 48429 48433
subst 48418 26887 48359 48426 48434
mp 48416 48417 48435
intro 48436
mp 48363 4717 48437
* 0 48359
+ 48439 51
= 51 48440
spec 48367 0 4717
= 1 48440
= 48440 1
= 48440 27281
= 48439 1
* 0 26887
spec 49 26887 4717
= 48439 48
refl 48439
law 48450
subst 48449 48359 26887 48425 48451
subst 48446 48447 0 48448 48452
refl 48440
law 48454
subst 48445 48439 0 48453 48455
subst 48444 36645 51 36646 48456
subst 48443 48440 51 48457 48455
mp 48441 48442 48458
intro 48459
mp 48369 48438 48460
intro 48461
mp 48372 4717 48462
mp 48407 4717 40579
mp 48372 48464 48462
intro 48465
mp 48410 48463 48466
intro 48467
mp 48413 48414 48468
intro 48469
mp 48357 48358 48470
intro 48471
gen 48472
mp 288 48316 48473
intro 48474
spec 40566 1 40567
spec 27449 5 48476
spec 39477 1 39478
mp 108 48478 4717
mp 187 48479 4717
mp 186 48477 48480
mp 204 48481 4717
mp 40552 40553 48482
intro 48483
dne 48484
intro 48485
intro 48486
gen 48487
gen 48488
mp 215 48475 48489
intro 48490
spec 838 1 4717
+ 420 5
= 48493 1
= 1 133
refl 135
law 48496
subst 48495 135 17 4717 48497
subst 1387 17 135 48498 25597
= 48493 128
+ 51 34026
+ 112 193
+ 127 6
= 1 48503
= 48503 1
+ 127 26910
= 48506 1
+ 51 33988
= 48508 304
spec 27672 1 27673
refl 35904
law 48511
subst 48509 113 34026 48510 48512
+ 127 304
+ 51 128
= 48514 48515
spec 42184 51 42185
spec 48516 1 48517
subst 48507 35904 48501 48513 48518
= 48503 128
refl 48502
law 48521
subst 48520 193 304 31878 48522
subst 48505 35903 48501 48519 48523
subst 48504 48502 48501 48524 48522
+ 27667 1
+ 35901 5
= 48527 1
+ 35901 1
= 48529 48515
spec 43667 112 43668
spec 48530 1 48531
subst 48528 35904 48501 48513 48532
= 48493 13
refl 330
law 48535
subst 48534 329 27667 27702 48536
subst 48494 48526 48501 48533 48537
subst 48494 48501 48502 48525 48538
subst 48500 193 5 37921 48539
subst 48494 135 17 48499 48540
mp 2677 48492 48541
intro 48542
mp 840 4717 48543
intro 48544
gen 48545
mp 196 38110 48546
intro 48547
dne 48548
mp 2680 4717 48549
intro 48550
= 112 113
subst 48552 0 1 24508 35616
subst 3227 25 5 4717 48553
mp 37 4717 48554
intro 48555
dne 48556
mp 2680 4717 48557
intro 48558
mp 192 48551 48559
intro 48560
dne 48561
mp 2680 4717 48562
intro 48563
gen 48564
mp 107 4717 48565
intro 48566
dne 48567
intro 48568
intro 48569
gen 48570
gen 48571
mp 211 48491 48572
intro 48573
= 8 168
imp 48575 89
all 48576
imp 48577 89
imp 488 48578
all 48579
imp 206 48580
all 48581
imp 97 89
imp 48583 1306
all 48584
ind 206
mp 97 4717 26818
intro 48587
dne 48588
intro 48589
gen 48590
mp 48585 48586 48591
= 25 329
imp 48593 89
all 48594
imp 48595 89
spec 175 1 4717
spec 174 17 48597
imp 38193 562
spec 48599 1 4717
imp 1117 37361
spec 175 17 4717
spec 48601 1 48602
mp 121 48603 4717
subst 2684 193 5 37921 48604
mp 2680 4717 48605
intro 48606
mp 912 48600 48607
mp 451 48598 48608
subst 38438 193 5 37921 48609
mp 48596 4717 48610
intro 48611
gen 48612
mp 196 38110 48613
intro 48614
dne 48615
mp 48578 4717 48616
intro 48617
spec 97 6 4717
subst 1263 0 1 24508 48619
mp 48578 4717 48620
intro 48621
mp 192 48618 48622
intro 48623
dne 48624
intro 48625
gen 48626
intro 48627
gen 48628
mp 48582 48592 48629
mp 207 48574 48630
intro 48631
= 193 0
imp 48633 89
= 6 193
imp 48635 89
all 48636
imp 48637 89
imp 48634 48638
imp 198 48639
all 48640
imp 297 89
= 0 193
imp 48643 89
all 48644
imp 48645 89
imp 48642 48646
ind 198
mp 297 4717 8429
intro 48649
dne 48650
intro 48651
mp 48647 48648 48652
= 193 193
spec 48636 1 4717
refl 193
law 48656
mp 48654 48655 48657
intro 48658
intro 48659
intro 48660
gen 48661
mp 48641 48653 48662
mp 199 48632 48663
intro 48664
mp 186 48477 4717
spec 110 1 4717
spec 109 5 48667
subst 1406 5 1 4717 28429
mp 2101 48668 48669
mp 204 48666 48670
mp 40552 40553 48671
intro 48672
intro 48673
gen 48674
gen 48675
mp 190 48665 48676
intro 48677
nz 1
law 48679
+ 5 193
= 48681 31637
+ 1 6
= 48683 26701
imp 48684 1254
= 31657 13
= 168 5
imp 48686 48687
all 48688
spec 46 193 4717
spec 48689 0 48690
spec 48685 5 48691
+ 17 6
= 48693 1
= 1 31639
refl 31637
law 48696
subst 48695 31637 5 31643 48697
subst 44203 5 31637 48698 4717
+ 17 26910
= 48700 1
+ 17 304
= 48702 44212
spec 42028 51 42029
spec 48703 1 48704
subst 48701 27276 44200 44210 48705
= 48693 25
refl 48681
law 48708
subst 48707 193 304 31878 48709
subst 48694 27275 44200 48706 48710
subst 48694 44200 7 44222 48711
subst 48694 7 31637 48699 48712
mp 48682 48692 48713
mp 48633 48680 48714
mp 89 4717 48715
intro 48716
gen 48717
mp 179 4717 48718
intro 48719
dne 48720
intro 48721
gen 48722
mp 182 48678 48723
intro 48724
spec 37380 1 4717
= 34129 193
= 1 135
refl 25
law 48729
subst 48728 25 5 4717 48730
subst 1406 5 25 48731 28429
= 34129 1
+ 51 42
s 25
= 1 34130
= 34130 1
+ 42 51
+ 5 112
+ 48739 51
= 48740 1
+ 1 34022
spec 27277 17 27279
+ 1 31634
+ 5 27670
= 48745 8
refl 48744
law 48747
subst 48746 31634 34022 35878 48748
+ 48739 1
= 48750 42026
spec 22 17 27294
spec 48751 51 48752
subst 48741 48744 48742 48749 48753
subst 48741 48742 48734 48743 48754
s 42
= 1 48740
+ 42 0
s 48758
+ 48739 0
s 48760
= 48761 193
add0 42
law 48763
refl 48759
law 48765
subst 48762 48758 42 48764 48766
addS 42 0
law 48768
subst 48741 48759 48756 48767 48769
refl 48738
law 48771
subst 48757 48738 48756 48770 48772
= 34130 193
spec 34027 1 34028
refl 48735
law 48776
subst 48774 25 42 48775 48777
subst 48737 48756 48738 48773 48778
subst 48737 48738 48734 48755 48779
subst 48736 48735 48734 48780 48777
+ 27667 5
= 48782 1
+ 51 135
= 48784 304
refl 44212
law 48786
subst 48785 25 42 48775 48787
= 48526 35904
spec 43667 17 43668
spec 48789 1 48790
subst 48783 44212 48734 48788 48791
= 34129 13
refl 169
law 48794
subst 48793 168 34022 35891 48795
subst 48733 44211 48734 48792 48796
subst 48733 48734 48735 48781 48797
subst 48727 25 5 48732 48798
mp 170 48726 48799
intro 48800
mp 37382 4717 48801
intro 48802
gen 48803
mp 107 4717 48804
intro 48805
dne 48806
intro 48807
gen 48808
gen 48809
mp 176 48725 48810
intro 48811
spec 130 1 4717
+ 113 5
= 48814 18
= 35924 113
= 33988 112
imp 48816 48817
= 40039 8
= 40038 5
imp 48819 48820
all 48821
spec 40 113 4717
spec 48822 17 48823
spec 48818 5 48824
+ 33988 17
= 48826 1
+ 1 48739
+ 133 5
= 1 48829
= 48829 1
+ 35848 5
= 48832 1
+ 5 34026
spec 32 112 42044
+ 17 33988
= 48836 25
refl 42026
law 48838
subst 48837 113 34026 48510 48839
+ 35848 1
+ 17 128
= 48841 48842
spec 41711 112 41712
spec 48843 1 48844
subst 48833 42026 48834 48840 48845
subst 48833 48834 48828 48835 48846
= 48829 13
spec 27672 5 27673
refl 159
law 48850
subst 48848 135 48739 48849 48851
subst 48831 48750 48828 48847 48852
subst 48830 159 48828 48853 48851
+ 34026 5
+ 5 127
+ 48856 17
= 48857 1
+ 1 135
+ 5 133
= 48860 8
refl 48859
law 48862
subst 48861 135 48739 48849 48863
+ 48856 1
= 48865 35907
spec 22 112 27294
spec 48866 5 48867
subst 48858 48859 48828 48864 48868
= 48826 42
refl 48814
law 48871
subst 48870 113 34026 48510 48872
subst 48827 48855 48828 48869 48873
subst 48827 48828 159 48854 48874
subst 48827 159 18 4717 48875
mp 48815 48825 48876
mp 114 48813 48877
intro 48878
mp 132 4717 48879
intro 48880
gen 48881
mp 162 4717 48882
intro 48883
dne 48884
intro 48885
gen 48886
gen 48887
gen 48888
mp 167 48812 48889
intro 48890
= 32237 146
imp 48892 89
all 48893
imp 48894 89
= 46458 2509
imp 48896 89
all 48897
imp 48898 89
+ 355 32472
+ 2509 48900
= 48901 146
spec 48897 48900 4717
+ 31978 64
+ 31212 48904
= 48905 798
= 1 41605
refl 1037
law 48908
subst 48907 1037 127 4717 48909
subst 1679 127 1037 48910 24631
* 41605 5
+ 31978 48912
+ 31212 48913
* 41605 1
= 48914 48915
= 1 33988
refl 113
law 48918
subst 48917 113 17 4717 48919
subst 1387 17 113 48920 25597
= 48914 1
+ 355 1219
+ 31608 48923
+ 64 48924
* 1037 113
* 41605 33988
= 1 48927
= 48927 1
+ 5 252
* 48930 34026
+ 17 395
* 48932 48856
= 48933 1
+ 64 355
+ 31608 1219
+ 48935 48936
+ 1307 31978
+ 691 38915
+ 48938 48939
= 48940 1
+ 355 48936
+ 64 48942
+ 31978 48939
+ 1307 48944
= 48945 33921
+ 31978 31615
+ 691 32052
= 48947 48948
spec 44631 31608 44632
spec 48949 1219 48950
refl 48943
law 48952
subst 48946 48942 48924 48951 48953
+ 48938 1
+ 1307 32052
= 48955 48956
spec 42522 355 42523
spec 48957 48936 48958
subst 48941 48943 48925 48954 48959
* 5 34026
* 252 34026
+ 48961 48962
* 17 48856
* 395 48856
+ 48964 48965
= 48966 1
+ 48935 48962
+ 48938 48965
= 48969 48955
= 48965 1
+ 31461 2509
+ 8711 31212
= 48973 1
+ 31608 2509
+ 691 31212
= 48976 31615
spec 31661 112 31662
refl 48975
law 48979
subst 48977 2509 1219 48978 48980
+ 1 31212
= 48973 48982
refl 48972
law 48984
subst 48983 31461 31608 31663 48985
subst 48974 48975 48936 48981 48986
spec 32046 112 32047
subst 48971 48972 48936 48987 48988
refl 48968
law 48990
subst 48970 48962 48936 48989 48991
+ 1 48965
= 48966 48993
= 48964 1
+ 59 355
+ 69 31978
= 48997 31979
refl 48996
law 48999
subst 48998 59 64 43708 49000
spec 41813 1 41814
spec 72 112 49002
subst 48995 48996 48935 49001 49003
refl 48963
law 49005
subst 48994 48961 48935 49004 49006
subst 48967 48968 48937 48992 49007
* 48932 1
+ 70 31659
= 49009 49010
* 135 1
+ 882 59
= 49012 49013
all 49014
spec 80 5 4717
spec 49015 252 49016
spec 49011 34026 49017
subst 48934 48963 48937 49008 49018
subst 48934 48937 48925 48960 49019
* 48930 113
* 48932 33988
= 49022 49009
refl 49021
law 49024
subst 49023 113 34026 48510 49025
* 1 33988
= 48927 49027
spec 31827 5 31828
refl 48926
law 49030
subst 49028 1037 48930 49029 49031
subst 48929 49021 48931 49026 49032
subst 48929 48931 48925 49020 49033
subst 48928 48926 48925 49034 49031
+ 31608 355
+ 64 49036
+ 1219 49037
+ 691 31978
+ 1307 49039
+ 38915 49040
= 49041 1
+ 1219 49036
+ 64 49043
+ 38915 49039
+ 1307 49045
= 49046 33921
= 49045 1
+ 1219 355
+ 31608 49049
+ 38915 31978
+ 691 49051
= 49052 31615
+ 38915 1
+ 1 38915
= 49054 49055
spec 15 1219 4717
spec 49056 355 49057
refl 49050
law 49059
subst 49053 49049 48923 49058 49060
+ 38915 31615
+ 691 49054
= 49062 49063
+ 38942 8
+ 38942 1
+ 5 49066
= 49065 49067
all 49068
spec 34 1219 4717
spec 49069 31608 49070
spec 49064 355 49071
subst 49048 49050 48924 49061 49072
refl 49044
law 49074
subst 49047 49043 48924 49073 49075
+ 38915 33921
+ 1307 49054
= 49077 49078
spec 49069 64 49070
spec 49079 49036 49080
subst 49042 49044 48925 49076 49081
* 1037 1
+ 355 49083
+ 1219 49084
+ 38915 48913
= 49086 49054
= 48913 1
+ 64 31608
+ 355 49089
+ 1307 691
+ 31978 49091
= 49092 1
+ 355 31608
+ 64 49094
+ 31978 691
+ 1307 49096
= 49097 33921
spec 44470 31608 44471
refl 49095
law 49100
subst 49098 49094 49036 49099 49101
+ 31978 33921
= 49103 48956
spec 44631 64 44632
spec 49104 31608 49105
subst 49093 49095 49037 49102 49106
= 48913 32052
= 48912 1
* 48930 1
* 48932 5
= 49111 1
+ 59 31461
+ 69 8711
= 49114 1
+ 64 31461
+ 1307 8711
= 49117 33921
refl 49116
law 49119
subst 49118 31461 31608 31663 49120
= 49114 31841
refl 49113
law 49123
subst 49122 59 64 43708 49124
subst 49115 49116 49089 49121 49125
spec 49011 1 49017
subst 49112 49113 49089 49126 49127
= 48912 64
refl 49083
law 49130
subst 49129 1037 48930 49029 49131
subst 49109 49110 49089 49128 49132
refl 49084
law 49134
subst 49108 49083 49089 49133 49135
subst 49088 49090 49037 49107 49136
refl 49085
law 49138
subst 49087 49084 49037 49137 49139
+ 1 48913
= 48914 49141
+ 2509 49084
refl 49143
law 49144
subst 49142 2509 1219 48978 49145
subst 48922 49085 49038 49140 49146
subst 48922 49038 48925 49082 49147
subst 48922 48925 48926 49035 49148
subst 48916 113 17 48921 49149
subst 48906 1037 127 48911 49150
mp 48902 48903 49151
intro 49152
mp 48899 4717 49153
intro 49154
gen 49155
mp 116 4717 49156
intro 49157
dne 49158
mp 48895 4717 49159
intro 49160
gen 49161
mp 131 4717 49162
intro 49163
dne 49164
intro 49165
intro 49166
gen 49167
gen 49168
gen 49169
gen 49170
mp 158 48891 49171
intro 49172
+ 34098 1
= 49174 133
imp 49175 89
all 49176
imp 49177 89
+ 2512 1
= 49179 34098
imp 49180 89
all 49181
imp 49182 89
+ 34098 8
= 49184 133
spec 49181 8 4717
+ 2512 18
= 49187 34026
+ 41605 1
= 49187 49189
= 49187 1
+ 5 35898
+ 1 49192
+ 1037 113
+ 41605 33988
= 1 49195
= 49195 1
+ 48930 34026
+ 48932 48856
= 49199 1
+ 1 35898
+ 5 49201
spec 32 35898 42044
+ 252 34026
+ 5 49204
+ 395 48856
+ 17 49206
= 49207 25
= 49206 1
+ 1 34098
+ 5 2512
= 49211 8
spec 31827 112 31828
refl 49210
law 49214
subst 49212 34098 35898 49213 49215
+ 309 8
+ 5 1425
= 49217 49218
all 49219
spec 34 252 4717
spec 49220 1 49221
spec 35870 112 49222
subst 49209 49210 49201 49216 49223
refl 49205
law 49225
subst 49208 49204 49201 49224 49226
+ 48932 1
+ 17 1430
= 49228 49229
spec 41711 252 41712
spec 49230 34026 49231
subst 49200 49205 49202 49227 49232
subst 49200 49202 49193 49203 49233
+ 48930 113
+ 48932 33988
= 49236 49228
refl 49235
law 49238
subst 49237 113 34026 48510 49239
+ 1 33988
= 49195 49241
refl 49194
law 49243
subst 49242 1037 48930 49029 49244
subst 49197 49235 49198 49240 49245
subst 49197 49198 49193 49234 49246
subst 49196 49194 49193 49247 49244
+ 35898 13
+ 127 395
+ 49250 41755
= 49251 1
+ 1 48930
+ 112 49253
+ 5 48932
+ 127 49255
= 49256 1
+ 112 48930
+ 1 49258
+ 127 48932
+ 5 49260
= 49261 8
+ 127 25
= 49263 48842
spec 42184 5 42185
spec 49264 252 49265
refl 49259
law 49267
subst 49262 49258 49192 49266 49268
spec 35908 48930 42192
subst 49257 49259 49193 49269 49270
+ 252 13
+ 112 49272
+ 395 41755
+ 127 49274
= 49275 128
= 49274 1
+ 1 1037
+ 5 41605
= 49279 8
refl 49278
law 49281
subst 49280 1037 48930 49029 49282
spec 35870 5 49222
subst 49277 49278 49253 49283 49284
refl 49273
law 49286
subst 49276 49272 49253 49285 49287
+ 49250 1
+ 127 1430
= 49289 49290
+ 1037 1
= 49292 42181
all 49293
spec 23 112 4717
spec 49294 252 49295
spec 49291 13 49296
subst 49252 49273 49254 49288 49297
subst 49252 49254 49193 49271 49298
+ 35898 8
+ 49250 18
= 49301 49289
refl 49300
law 49303
subst 49302 8 13 41987 49304
+ 1 18
= 49187 49306
refl 49184
law 49308
subst 49307 34098 35898 49213 49309
subst 49191 49300 49249 49305 49310
subst 49191 49249 49193 49299 49311
subst 49191 49193 49194 49248 49312
subst 49190 113 17 48921 49313
subst 49188 1037 127 48911 49314
mp 49185 49186 49315
intro 49316
mp 49183 4717 49317
intro 49318
gen 49319
mp 116 4717 49320
intro 49321
dne 49322
mp 49178 4717 49323
intro 49324
gen 49325
mp 131 4717 49326
intro 49327
dne 49328
intro 49329
intro 49330
gen 49331
gen 49332
gen 49333
gen 49334
mp 145 49173 49335
intro 49336
= 35906 17
spec 37375 8 4717
+ 252 18
= 49340 1
= 49340 13
= 1 40038
subst 49343 33988 112 4717 40160
subst 9872 112 33988 49344 25975
+ 1 48856
+ 40038 5
= 1 49347
= 49347 1
+ 40324 5
= 49350 1
+ 5 27671
spec 32 127 42044
+ 17 1037
= 49354 25
spec 35859 1 35860
refl 35907
law 49357
subst 49355 128 27671 49356 49358
+ 40324 1
+ 17 1435
= 49360 49361
spec 41711 127 41712
spec 49362 1 49363
subst 49351 35907 49352 49359 49364
subst 49351 49352 49346 49353 49365
= 49347 13
spec 35859 5 35860
refl 35924
law 49369
subst 49367 33988 48856 49368 49370
subst 49349 48865 49346 49366 49371
subst 49348 35924 49346 49372 49370
+ 127 13
+ 252 41755
= 49375 1
+ 5 40038
= 49377 8
refl 49241
law 49379
subst 49378 33988 48856 49368 49380
spec 35871 1 35872
spec 42183 5 49382
subst 49376 49241 49346 49381 49383
= 49340 1435
refl 35906
law 49386
subst 49385 8 13 41987 49387
subst 49341 49374 49346 49384 49388
subst 49341 49346 35924 49373 49389
subst 49342 33988 112 49345 49390
subst 49341 113 17 48921 49391
mp 49338 49339 49392
intro 49393
mp 37377 4717 49394
intro 49395
gen 49396
mp 116 4717 49397
intro 49398
dne 49399
mp 33461 4717 49400
intro 49401
gen 49402
mp 116 4717 49403
intro 49404
dne 49405
intro 49406
intro 49407
gen 49408
gen 49409
gen 49410
mp 126 49337 49411
intro 49412
= 31637 1
spec 106 0 4717
= 31639 1
subst 49416 5 1 4717 31643
mp 49414 49415 49417
intro 49418
intro 49419
gen 49420
gen 49421
mp 111 49413 49422
intro 49423
= 27281 193
spec 100 51 4717
= 1 6
subst 49427 193 304 31878 48657
subst 31864 304 193 49428 27287
mp 49425 49426 49429
intro 49430
gen 49431
mp 103 49424 49432
intro 49433
spec 95 1 4717
mp 3 49435 34304
intro 49436
gen 49437
mp 98 49434 49438
intro 49439
= 26701 1
spec 90 0 4717
mp 49441 49442 31868
intro 49443
gen 49444
mp 93 49440 49445
intro 49446
* 69 193
* 5 193
* 17 49449
= 49448 49450
imp 84 49451
all 49452
* 59 0
* 5 36652
= 49454 49455
ind 84
* 69 0
= 49458 1
= 20879 70
= 1 28888
mul0 1
law 49462
refl 36652
law 49464
subst 49461 36652 0 49463 49465
refl 28888
law 49467
subst 49460 0 36652 49466 49468
= 1 20879
subst 49470 28888 0 28903 49468
subst 3400 28888 49455 49469 49471
mul0 59
law 49473
subst 49459 0 49455 49472 49474
mp 49456 49457 49475
* 934 6
= 49477 1
+ 82 69
* 934 5
+ 49480 934
= 49481 1
+ 83 69
+ 44880 934
= 49484 1
+ 59 5
* 17 49486
+ 69 17
* 112 49488
= 49489 882
= 1 2741
mulS 5 1
law 49492
refl 49449
law 49494
subst 49491 49449 49486 49493 49495
refl 49487
law 49497
subst 49490 49486 49449 49496 49498
= 1 49489
* 112 1343
+ 44880 882
= 49501 49502
spec 32475 59 32476
spec 49503 5 49504
subst 49500 49487 49483 49505 49498
subst 49485 49487 49450 49499 49506
= 49481 34037
refl 49479
law 49509
subst 49508 82 83 4717 49510
subst 49482 49483 49450 49507 49511
mulS 69 1
law 49513
subst 49478 49479 49450 49512 49514
intro 49515
gen 49516
mp 49453 49476 49517
gen 49518
gen 49519
mp 87 49447 49520
intro 49521
* 33995 5
= 49523 1
* 1 18
* 5 33995
= 49526 1
+ 26919 64
+ 355 1307
= 49529 1
+ 70 64
+ 148 1307
= 49532 2751
spec 66 1 4717
spec 65 5 49534
refl 49531
law 49536
subst 49533 64 59 49535 49537
= 49529 33911
spec 65 17 49534
refl 49528
law 49541
subst 49539 26919 70 49540 49542
subst 49530 49531 77 49538 49543
* 5 113
+ 355 59
= 49545 49546
spec 73 17 41849
spec 49547 5 49548
subst 49527 49528 77 49544 49549
* 33995 1
* 1 33995
= 49551 49552
spec 66 18 4717
spec 49553 1 49554
subst 49524 49525 77 49550 49555
gen 49556
gen 49557
gen 49558
mp 81 49522 49559
intro 49560
* 17 48681
* 17 193
+ 69 49563
= 49562 49564
imp 72 49565
all 49566
* 5 26701
+ 59 28888
= 49568 49569
ind 72
* 17 31637
= 49572 1
= 69 1
+ 59 0
+ 69 0
= 49576 1343
refl 49575
law 49578
subst 49577 0 28888 49471 49579
= 1 49576
add0 59
law 49582
subst 49581 49575 59 49583 49579
subst 49574 49575 49569 49580 49584
= 49572 70
refl 49568
law 49587
subst 49586 26701 1 31868 49588
subst 49573 59 49569 49585 49589
mp 49570 49571 49590
* 112 48693
= 49592 1
* 17 9
s 18
* 112 49595
= 49596 1
+ 68 17
* 112 18
+ 49599 112
= 49600 1
+ 71 17
+ 934 148
+ 49603 112
= 49604 1
+ 70 17
+ 69 49606
+ 148 112
+ 934 49608
= 49609 1361
* 112 6
= 1 49611
mulS 17 1
law 49613
refl 49563
law 49615
subst 49612 49563 49606 49614 49616
refl 49607
law 49618
subst 49610 49606 49563 49617 49619
+ 49603 1
+ 934 2751
= 49621 49622
+ 32223 1
+ 1552 8
= 49624 49625
all 49626
spec 23 69 4717
spec 49627 70 49628
spec 49623 17 49629
subst 49605 49607 49564 49620 49630
= 49600 34026
refl 49598
law 49633
subst 49632 68 71 4717 49634
subst 49601 49602 49564 49631 49635
mulS 17 8
law 49637
subst 49597 49598 49564 49636 49638
= 49592 882
addS 5 1
law 49641
refl 49562
law 49643
subst 49640 48681 9 49642 49644
subst 49593 49594 49564 49639 49645
intro 49646
gen 49647
mp 49567 49591 49648
gen 49649
gen 49650
mp 75 49561 49651
intro 49652
= 49449 47094
imp 65 49654
all 49655
= 36652 48
ind 65
= 28888 1
= 1 34306
spec 49 1 4717
refl 48
law 49662
subst 49660 48 0 49661 49663
subst 49659 0 48 49664 49463
mp 49657 49658 49665
= 2741 1
= 49488 1
+ 64 5
* 6 17
= 1 49670
spec 62 1 4717
spec 61 5 49672
refl 47094
law 49674
subst 49671 47094 49669 49673 49675
= 49488 42
refl 49486
law 49678
subst 49677 59 64 4717 49679
subst 49668 49669 47094 49676 49680
subst 49667 49486 47094 49681 49493
intro 49682
gen 49683
mp 49656 49666 49684
gen 49685
mp 67 49653 49686
intro 49687
* 6 193
+ 49449 193
= 49689 49690
imp 61 49691
all 49692
+ 36652 0
= 47229 49694
ind 61
= 47233 1
= 1 28889
add0 36652
law 49699
refl 49694
law 49701
subst 49698 49694 36652 49700 49702
subst 3400 36652 49694 49703 49466
subst 49697 0 49694 49704 47237
mp 49695 49696 49705
* 168 6
= 49707 1
+ 37395 168
= 49709 1
+ 60 6
+ 69 5
+ 49712 168
= 49713 1
+ 60 5
s 49715
+ 49712 17
s 49717
= 49718 1
+ 49486 1
s 49720
+ 49488 5
s 49722
= 49723 1
+ 49486 193
+ 49488 6
= 49726 48683
refl 49725
law 49728
subst 49727 49486 49449 49496 49729
= 1 49726
addS 49486 1
law 49732
subst 49731 49725 49721 49733 49729
subst 49724 49725 49690 49730 49734
= 49718 193
+ 49712 1
+ 1343 5
= 49737 49738
+ 1020 1
+ 1361 5
= 49740 49741
all 49742
spec 29 59 4717
spec 49743 1 49744
spec 49739 5 49745
refl 49716
law 49747
subst 49736 49715 49720 49746 49748
subst 49719 49721 49690 49735 49749
addS 60 5
law 49751
subst 49714 49716 49690 49750 49752
= 49709 31657
subst 49754 58 60 4717 47355
subst 49710 49711 49690 49753 49755
mulS 6 1
law 49757
subst 49708 47353 49690 49756 49758
intro 49759
gen 49760
mp 49693 49706 49761
gen 49762
mp 63 49688 49763
intro 49764
* 51 193
= 49766 193
imp 56 49767
all 49768
* 51 0
= 49770 0
ind 56
mul0 51
law 49773
mp 49771 49772 49774
* 51 6
= 49776 1
+ 55 51
+ 218 51
= 49779 1
+ 55 0
s 49781
+ 218 0
s 49783
= 49784 1
subst 46228 55 1 4717 46230
= 49784 193
add0 55
law 49788
refl 49782
law 49790
subst 49787 49781 55 49789 49791
subst 49785 46221 193 49786 49792
addS 55 0
law 49794
subst 49780 49782 193 49793 49795
mulS 51 1
law 49797
subst 49777 49778 193 49796 49798
intro 49799
gen 49800
mp 49769 49775 49801
mp 57 49765 49802
intro 49803
= 41797 1
+ 36652 1
+ 28888 5
= 49807 1
= 49807 13
refl 49806
law 49810
subst 49809 36652 0 49463 49811
subst 49808 2 1 34304 49812
mulS 1 0
law 49814
subst 49805 49806 1 49813 49815
gen 49816
mp 54 49804 49817
intro 49818
* 0 193
= 49820 0
imp 49 49821
all 49822
* 0 0
= 49824 0
ind 49
mul0 0
law 49827
mp 49825 49826 49828
* 0 6
= 49830 1
+ 48 0
+ 34306 0
= 49833 1
add0 48
law 49835
subst 49834 48 0 4717 49836
mulS 0 1
law 49838
subst 49831 49832 0 49837 49839
intro 49840
gen 49841
mp 49823 49829 49842
mp 50 49819 49843
intro 49844
= 113 25
imp 49846 27491
= 128 8
imp 49848 5747
all 49849
spec 40 17 4717
spec 49850 5 49851
spec 49847 1 49852
= 135 1
= 48739 1
spec 14 5 27286
subst 49855 13 8 49856 4717
subst 49854 42 8 49857 48775
mp 36 49853 49858
intro 49859
gen 49860
gen 49861
gen 49862
mp 47 49845 49863
intro 49864
+ 17 193
= 49866 48681
imp 49867 37
imp 38 49868
all 49869
= 31637 26701
imp 49871 104
ind 38
subst 49416 26701 1 31868 4717
subst 1569 31637 1 49874 48698
intro 49875
mp 49872 49873 49876
= 48735 9
inj 25 8
law 49879
+ 112 6
= 49881 1
subst 49882 48681 9 49642 4717
= 1 49881
addS 17 1
law 49885
refl 49866
law 49887
subst 49884 49866 48735 49886 49888
subst 48737 49866 9 49883 49889
mp 49878 49880 49890
mp 36 4717 49891
intro 49892
intro 49893
gen 49894
mp 49870 49877 49895
gen 49896
gen 49897
mp 41 49865 49898
intro 49899
+ 112 18
= 49901 1
+ 33995 5
= 49903 1
+ 41755 1
+ 17 112
+ 49906 1
= 49907 42442
spec 41711 17 41712
spec 49908 1 49909
= 49903 13
spec 34027 5 34028
refl 19
law 49913
subst 49911 18 41755 49912 49914
subst 49904 49905 31 49910 49915
= 1 49903
+ 33995 1
= 49918 42441
spec 35926 5 35927
spec 49919 1 49920
subst 49917 19 20 49921 49914
subst 49902 19 31 49916 49922
gen 49923
gen 49924
gen 49925
mp 35 49900 49926
intro 49927
+ 17 13
+ 135 17
= 1 49930
spec 35926 1 35927
spec 41710 5 49932
refl 26
law 49934
subst 49931 26 49929 49933 49935
= 49901 113
refl 20
law 49938
subst 49937 8 13 41987 49939
subst 49902 49929 26 49936 49940
subst 49904 20 26 49941 49921
gen 49942
gen 49943
gen 49944
mp 30 49928 49945
intro 49946
+ 18 193
+ 17 48681
= 49948 49949
imp 21 49950
all 49951
+ 8 0
+ 5 26701
= 49953 49954
ind 21
+ 18 0
= 49957 1
= 18 25
= 1 31637
refl 26701
law 49961
subst 49960 26701 1 31868 49962
refl 8
law 49964
subst 49959 1 26701 49963 49965
add0 8
law 49967
subst 49958 8 49954 49966 49968
mp 49955 49956 49969
+ 33995 6
= 49971 1
s 19
s 49903
= 49974 1
s 20
s 49901
= 49977 1
+ 17 9
+ 112 49595
= 49980 113
= 1 48693
subst 49982 48681 9 49642 48709
refl 49979
law 49984
subst 49981 9 48681 49983 49985
= 1 49980
addS 17 8
law 49988
subst 49987 49979 49976 49989 49985
subst 49978 49979 49949 49986 49990
= 49974 193
refl 49973
law 49993
subst 49992 19 20 4717 49994
subst 49975 49976 49949 49991 49995
addS 18 1
law 49997
subst 49972 49973 49949 49996 49998
intro 49999
gen 50000
mp 49952 49970 50001
gen 50002
gen 50003
mp 24 49947 50004
intro 50005
= 48681 44195
imp 14 50007
all 50008
= 26701 2
ind 14
+ 0 5
= 1 50012
refl 2
law 50014
subst 50013 2 1 34304 50015
subst 49414 1 2 50016 31868
mp 50010 50011 50017
= 49595 1
s 13
= 1 44198
spec 11 1 4717
spec 10 5 50022
subst 50021 44195 50020 50023 44228
= 49595 193
refl 9
law 50026
subst 50025 8 13 4717 50027
subst 50019 50020 44195 50024 50028
subst 48694 9 44195 50029 49642
intro 50030
gen 50031
mp 50009 50018 50032
gen 50033
mp 16 50006 50034
intro 50035
+ 6 193
s 48681
= 50037 50038
imp 10 50039
all 50040
+ 193 0
= 50042 31865
ind 10
+ 6 0
= 50045 1
subst 48635 1 26701 49963 48657
add0 193
law 50048
subst 50046 193 31865 50047 50049
mp 50043 50044 50050
+ 168 6
= 50052 1
s 7
s 44201
= 50055 1
s 9
s 49595
= 50058 193
refl 50057
law 50060
subst 50059 9 48681 49983 50061
= 50055 193
refl 50054
law 50064
subst 50063 7 9 4717 50065
subst 50056 50057 50038 50062 50066
addS 6 1
law 50068
subst 50053 50054 50038 50067 50069
intro 50070
gen 50071
mp 50041 50051 50072
gen 50073
mp 12 50036 50074
intro 50075
+ 0 193
= 50077 193
imp 3 50078
all 50079
= 28898 0
ind 3
mp 50081 50082 28900
+ 0 6
= 50084 1
s 2
s 50012
= 50087 193
refl 50086
law 50089
subst 50088 2 1 4717 50090
addS 0 1
law 50092
subst 50085 50086 193 50091 50093
intro 50094
gen 50095
mp 50080 50083 50096
mp 4 50076 50097"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 3
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 3
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 9
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 10
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 5
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 2
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 1
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 5
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 2
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 2
theorem result21 : part21.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part21.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 3 result11
    (link Peanis.Theory.pa target part11.rest 3 result12
    (link Peanis.Theory.pa target part12.rest 9 result13
    (link Peanis.Theory.pa target part13.rest 10 result14
    (link Peanis.Theory.pa target part14.rest 5 result15
    (link Peanis.Theory.pa target part15.rest 4 result16
    (link Peanis.Theory.pa target part16.rest 2 result17
    (link Peanis.Theory.pa target part17.rest 1 result18
    (link Peanis.Theory.pa target part18.rest 5 result19
    (link Peanis.Theory.pa target part19.rest 2 result20
    (link Peanis.Theory.pa target part20.rest 2 result21 bodyOk))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n8) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n9 = 0) → (n10 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n10) + n16) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n11 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n11) + n16) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n12 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n12) + n16) = n3) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12) → False)) → False) → False)) → False)) → False)) → False) → ((((n10 = 0) → (n15 = ((Nat.succ 0) * n14))) → (((((n11 = 0) → (n15 = ((Nat.succ 0) * n13))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = 0))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = (Nat.succ 0)))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = (Nat.succ 0)))))) → ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n8) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n9 = 0) → (n10 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n10) + n16) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n11 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n11) + n16) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n12 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n12) + n16) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12) → False)) → False) → False)) → False)) → False)) → False) → ((((n10 = 0) → (n15 = ((Nat.succ 0) * n14))) → (((((n11 = 0) → (n15 = ((Nat.succ 0) * n13))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = 0))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = (Nat.succ 0)))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = (Nat.succ 0)))))) → ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n8) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n9 = 0) → (n10 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n10) + n16) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n11 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n11) + n16) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n12 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n12) + n16) = n5) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12) → False)) → False) → False)) → False)) → False)) → False) → ((((n10 = 0) → (n15 = ((Nat.succ 0) * n14))) → (((((n11 = 0) → (n15 = ((Nat.succ 0) * n13))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = 0))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = (Nat.succ 0)))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = (Nat.succ 0)))))) → ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n8) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n9 = 0) → (n10 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n10) + n16) = n3) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n11 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n11) + n16) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n12 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n12) + n16) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12) → False)) → False) → False)) → False)) → False)) → False) → ((((n10 = 0) → (n15 = ((Nat.succ 0) * n14))) → (((((n11 = 0) → (n15 = ((Nat.succ 0) * n13))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = 0))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = (Nat.succ 0)))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = (Nat.succ 0)))))) → ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n8) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n9 = 0) → (n10 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n10) + n16) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n11 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n11) + n16) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n12 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n12) + n16) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12) → False)) → False) → False)) → False)) → False)) → False) → ((((n10 = 0) → (n15 = ((Nat.succ 0) * n14))) → (((((n11 = 0) → (n15 = ((Nat.succ 0) * n13))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = 0))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = (Nat.succ 0)))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = (Nat.succ 0)))))) → ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (((∀ n8 : Nat, ((((Nat.succ n0) + n8) = n4) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n1) → False)) → False) → False) → ((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = n2) → False)) → False) → False) → False)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n8)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)))))))) → ((((n9 = 0) → (n10 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n10) + n16) = n0))))) → ((((n9 = 0) → (n11 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n11) + n16) = n1))))) → ((((n9 = 0) → (n12 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n12) + n16) = n3))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12))))) → (((n10 = 0) → (n15 = ((Nat.succ 0) * n14))) ∧ (((n11 = 0) → (n15 = ((Nat.succ 0) * n13))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = 0))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = (Nat.succ 0)))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = (Nat.succ 0)))))) ∧ (((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = 0))))))))))))))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n8)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)))))))) → ((((n9 = 0) → (n10 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n10) + n16) = n1))))) → ((((n9 = 0) → (n11 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n11) + n16) = n2))))) → ((((n9 = 0) → (n12 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n12) + n16) = n4))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12))))) → (((n10 = 0) → (n15 = ((Nat.succ 0) * n14))) ∧ (((n11 = 0) → (n15 = ((Nat.succ 0) * n13))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = 0))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = (Nat.succ 0)))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = (Nat.succ 0)))))) ∧ (((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = 0))))))))))))))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n8)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)))))))) → ((((n9 = 0) → (n10 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n10) + n16) = n2))))) → ((((n9 = 0) → (n11 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n11) + n16) = n0))))) → ((((n9 = 0) → (n12 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n12) + n16) = n5))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12))))) → (((n10 = 0) → (n15 = ((Nat.succ 0) * n14))) ∧ (((n11 = 0) → (n15 = ((Nat.succ 0) * n13))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = 0))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = (Nat.succ 0)))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = (Nat.succ 0)))))) ∧ (((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = 0))))))))))))))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n8)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)))))))) → ((((n9 = 0) → (n10 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n10) + n16) = n3))))) → ((((n9 = 0) → (n11 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n11) + n16) = n2))))) → ((((n9 = 0) → (n12 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n12) + n16) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12))))) → (((n10 = 0) → (n15 = ((Nat.succ 0) * n14))) ∧ (((n11 = 0) → (n15 = ((Nat.succ 0) * n13))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = 0))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = (Nat.succ 0)))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = (Nat.succ 0)))))) ∧ (((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = 0))))))))))))))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n8)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)))))))) → ((((n9 = 0) → (n10 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n10) + n16) = n0))))) → ((((n9 = 0) → (n11 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n11) + n16) = n2))))) → ((((n9 = 0) → (n12 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n12) + n16) = n7))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12))))) → (((n10 = 0) → (n15 = ((Nat.succ 0) * n14))) ∧ (((n11 = 0) → (n15 = ((Nat.succ 0) * n13))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = 0))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = (Nat.succ 0)))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = (Nat.succ 0)))))) ∧ (((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = 0))))))))))))))))))))))))) → ((∃ n8 : Nat, (((Nat.succ n0) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = n1)) → False) → (((∃ n8 : Nat, (((Nat.succ n3) + n8) = n2)) → False) → False)))))))))))))))) :=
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
