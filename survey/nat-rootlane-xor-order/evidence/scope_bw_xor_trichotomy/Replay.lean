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
v n15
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
v n14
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
= 153 25
imp 154 9
imp 119 155
imp 156 9
imp 157 9
all 158
imp 159 9
imp 114 160
imp 161 9
imp 151 162
imp 163 9
= 2 0
= 13 106
imp 165 166
= 109 2
imp 168 9
all 169
imp 170 9
s 32
+ 172 3
= 173 2
imp 174 9
all 175
imp 176 9
* 2 3
+ 178 32
= 179 104
imp 180 9
all 181
imp 182 9
imp 183 9
imp 177 184
imp 185 9
imp 171 186
imp 187 9
imp 167 188
imp 189 9
= 5 39
imp 165 191
= 24 2
imp 193 9
all 194
imp 195 9
+ 178 13
= 197 106
imp 198 9
all 199
imp 200 9
imp 201 9
imp 196 202
imp 203 9
imp 171 204
imp 205 9
imp 192 206
imp 207 9
= 3 32
imp 165 209
= 31 2
imp 211 9
all 212
imp 213 9
+ 178 5
= 215 39
imp 216 9
all 217
imp 218 9
imp 219 9
imp 214 220
imp 221 9
imp 171 222
imp 223 9
imp 210 224
imp 225 9
= 3 6
imp 107 227
* 1 13
= 3 229
imp 134 230
imp 107 9
imp 134 9
= 13 0
= 5 0
= 3 0
imp 235 236
imp 234 237
imp 233 238
imp 232 239
= 5 1
= 3 1
imp 241 242
imp 234 243
imp 233 244
imp 232 245
= 13 1
imp 235 242
imp 247 248
imp 233 249
imp 232 250
imp 241 236
imp 247 252
imp 233 253
imp 232 254
imp 255 9
imp 251 256
imp 257 9
imp 258 9
imp 246 259
imp 260 9
imp 261 9
imp 240 262
imp 263 9
imp 264 9
imp 231 265
imp 266 9
imp 267 9
imp 228 268
imp 269 9
imp 226 270
imp 208 271
imp 190 272
imp 164 273
imp 149 274
imp 133 275
imp 103 276
all 277
all 278
all 279
all 280
all 281
all 282
all 283
all 284
= 121 138
imp 286 9
imp 119 287
imp 288 9
imp 289 9
all 290
imp 291 9
imp 114 292
imp 293 9
imp 108 294
imp 295 9
v n13
= 137 297
imp 298 9
imp 119 299
imp 300 9
imp 301 9
all 302
imp 303 9
imp 114 304
imp 305 9
imp 135 306
imp 307 9
v n11
= 153 309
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
imp 320 273
imp 308 321
imp 296 322
imp 103 323
all 324
all 325
all 326
all 327
all 328
all 329
all 330
all 331
= 121 297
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
= 153 75
imp 355 9
imp 119 356
imp 357 9
imp 358 9
all 359
imp 360 9
imp 114 361
imp 362 9
imp 151 363
imp 364 9
imp 365 273
imp 354 366
imp 343 367
imp 103 368
all 369
all 370
all 371
all 372
all 373
all 374
all 375
all 376
= 121 25
imp 378 9
imp 119 379
imp 380 9
imp 381 9
all 382
imp 383 9
imp 114 384
imp 385 9
imp 108 386
imp 387 9
= 153 72
imp 389 9
imp 119 390
imp 391 9
imp 392 9
all 393
imp 394 9
imp 114 395
imp 396 9
imp 151 397
imp 398 9
imp 399 273
imp 308 400
imp 388 401
imp 103 402
all 403
all 404
all 405
all 406
all 407
all 408
all 409
all 410
imp 236 9
= 173 110
imp 413 9
all 414
imp 415 9
imp 416 9
= 24 104
imp 418 9
all 419
imp 420 9
imp 421 9
s 39
+ 423 3
= 424 106
imp 425 9
all 426
imp 427 9
imp 428 9
imp 429 9
imp 422 430
imp 417 431
imp 412 432
imp 411 433
imp 377 434
imp 332 435
imp 285 436
all 437
all 438
all 439
all 440
all 441
all 442
all 443"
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
imp 2832 89
all 3914
imp 3915 89
hyp
spec 1336 216 3917
spec 3916 1 3918
imp 2811 89
all 3920
imp 3921 89
spec 1341 216 3917
spec 3922 1 3923
= 1343 1747
imp 3925 89
imp 1000 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 387 3931
imp 3932 89
imp 394 3933
imp 3934 89
imp 3935 89
all 3936
= 1343 2203
imp 3938 89
imp 1000 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 387 3944
imp 3945 89
imp 394 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
spec 1385 400 3917
spec 3951 1 3952
imp 2113 89
all 3954
spec 1423 1 3917
spec 1422 216 3956
imp 1442 191
= 1563 2203
imp 3959 89
imp 1561 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 945 3965
imp 3966 89
imp 3958 3967
imp 3968 89
imp 3969 89
all 3970
= 1343 1721
imp 3972 89
imp 1000 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 387 3978
imp 3979 89
imp 394 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
spec 1385 511 3917
spec 3985 17 3986
imp 1441 191
* 395 5
+ 3989 1
= 3990 1721
imp 3991 89
imp 2986 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 2982 3997
imp 3998 89
imp 3988 3999
imp 4000 89
imp 4001 89
all 4002
= 1343 2161
imp 4004 89
imp 1000 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 387 4010
imp 4011 89
imp 394 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
spec 1385 1747 3917
spec 4017 127 4018
imp 2264 191
= 304 400
imp 4021 89
all 4022
imp 4023 89
= 7 511
imp 4025 89
all 4026
imp 4027 89
* 400 5
+ 4029 1
= 4030 2161
imp 4031 89
imp 4028 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4024 4037
imp 4038 89
imp 4020 4039
imp 4040 89
imp 4041 89
all 4042
= 1343 2159
imp 4044 89
imp 1000 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 387 4050
imp 4051 89
imp 394 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
spec 1385 2203 3917
spec 4057 395 4058
imp 2234 191
= 304 1747
imp 4061 89
all 4062
imp 4063 89
= 7 2203
imp 4065 89
all 4066
imp 4067 89
* 1747 5
+ 4069 1
= 4070 2159
imp 4071 89
imp 4068 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4064 4077
imp 4078 89
imp 4060 4079
imp 4080 89
imp 4081 89
all 4082
= 1343 2164
imp 4084 89
imp 1000 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 387 4090
imp 4091 89
imp 394 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
spec 1385 1721 3917
spec 4097 400 4098
imp 2204 191
= 304 1721
imp 4101 89
all 4102
imp 4103 89
= 7 2161
imp 4105 89
all 4106
imp 4107 89
* 1721 5
+ 4109 1
= 4110 2164
imp 4111 89
imp 4108 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4104 4117
imp 4118 89
imp 4100 4119
imp 4120 89
imp 4121 89
all 4122
= 1343 2169
imp 4124 89
imp 1000 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 387 4130
imp 4131 89
imp 394 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
spec 1385 2161 3917
spec 4137 1747 4138
imp 2162 191
= 304 2159
imp 4141 89
all 4142
imp 4143 89
= 7 2164
imp 4145 89
all 4146
imp 4147 89
* 2159 5
+ 4149 1
= 4150 2169
imp 4151 89
imp 4148 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4144 4157
imp 4158 89
imp 4140 4159
imp 4160 89
imp 4161 89
all 4162
= 1343 2127
imp 4164 89
imp 1000 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 387 4170
imp 4171 89
imp 394 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
spec 1385 2159 3917
spec 4177 1721 4178
= 400 51
imp 1440 89
imp 4180 4181
imp 4182 89
imp 4183 89
= 1747 51
imp 4185 1518
imp 4186 89
imp 4187 89
= 1721 51
imp 4189 1663
imp 4190 89
imp 4191 89
= 17 112
imp 1616 4193
= 1628 127
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 1626 4199
imp 4200 89
imp 1622 4201
imp 4202 89
imp 4194 4203
imp 4204 89
= 127 252
imp 1616 4206
= 2324 395
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
imp 2323 4212
imp 4213 89
imp 1622 4214
imp 4215 89
imp 4207 4216
imp 4217 89
= 395 309
imp 1616 4219
= 2287 400
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
imp 2286 4225
imp 4226 89
imp 1622 4227
imp 4228 89
imp 4220 4229
imp 4230 89
= 400 511
imp 1616 4232
= 1746 216
imp 4234 89
all 4235
imp 4236 89
+ 1627 511
= 4238 1747
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
imp 4237 4243
imp 4244 89
imp 1622 4245
imp 4246 89
imp 4233 4247
imp 4248 89
= 1747 2203
imp 1616 4250
s 2203
+ 4252 1
= 4253 216
imp 4254 89
all 4255
imp 4256 89
+ 1627 2203
= 4258 1721
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
imp 4257 4263
imp 4264 89
imp 1622 4265
imp 4266 89
imp 4251 4267
imp 4268 89
= 1721 2161
imp 1616 4270
s 2161
+ 4272 1
= 4273 216
imp 4274 89
all 4275
imp 4276 89
+ 1627 2161
= 4278 2159
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
imp 4277 4283
imp 4284 89
imp 1622 4285
imp 4286 89
imp 4271 4287
imp 4288 89
imp 2160 393
* 2164 17
+ 4291 1
= 4292 2127
imp 4293 89
imp 2173 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 2168 4299
imp 4300 89
imp 4290 4301
imp 4302 89
imp 2160 1442
* 2164 127
+ 4305 1
= 4306 2130
imp 4307 89
imp 2173 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 2168 4313
imp 4314 89
imp 4304 4315
imp 4316 89
imp 2160 1441
* 2164 395
+ 4319 1
= 4320 2238
imp 4321 89
imp 2173 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 2168 4327
imp 4328 89
imp 4318 4329
imp 4330 89
= 2267 2089
imp 4332 89
imp 2173 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 2168 4338
imp 4339 89
imp 2265 4340
imp 4341 89
= 2237 2060
imp 4343 89
imp 2173 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 2168 4349
imp 4350 89
imp 2235 4351
imp 4352 89
= 2207 2191
imp 4354 89
imp 2173 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 2168 4360
imp 4361 89
imp 2205 4362
imp 4363 89
v n32
= 1786 4365
imp 4366 89
imp 1784 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 1780 4372
imp 4373 89
imp 1776 4374
imp 4375 89
= 1816 1934
imp 4377 89
imp 1784 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 1780 4383
imp 4384 89
imp 1814 4385
imp 4386 89
imp 4387 1910
imp 1991 4388
imp 4376 4389
imp 1775 4390
all 4391
all 4392
all 4393
all 4394
all 4395
all 4396
all 4397
all 4398
= 1801 4365
imp 4400 89
imp 1784 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 1780 4406
imp 4407 89
imp 1799 4408
imp 4409 89
imp 4410 1958
imp 1933 4411
imp 1775 4412
all 4413
all 4414
all 4415
all 4416
all 4417
all 4418
all 4419
all 4420
imp 1813 2004
imp 1980 4422
imp 1775 4423
all 4424
all 4425
all 4426
all 4427
all 4428
all 4429
all 4430
all 4431
v n24
= 169 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 1741
all 4438
all 4439
s 2191
* 4441 5
s 4442
= 2059 4443
imp 4444 89
all 4445
imp 4446 89
* 1 4443
+ 4448 252
= 17 4449
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 4447 4454
imp 4455 89
imp 4456 89
imp 4440 4457
imp 4458 89
imp 4459 89
imp 232 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
= 1361 2060
imp 4469 89
imp 1360 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 499 4475
imp 4476 89
imp 506 4477
imp 4478 89
imp 4479 2114
imp 4468 4480
all 4481
all 4482
all 4483
= 169 2060
imp 4485 89
all 4486
imp 4487 89
imp 4488 1741
all 4489
all 4490
+ 2131 1
s 2238
* 4493 5
s 4494
= 4492 4495
imp 4496 89
all 4497
imp 4498 89
* 1 4495
+ 4500 2130
= 17 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 4499 4506
imp 4507 89
imp 4508 89
imp 4491 4509
imp 4510 89
imp 4511 89
imp 232 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
= 2164 0
imp 4521 2160
= 304 2169
imp 4523 89
all 4524
imp 4525 89
= 7 2127
imp 4527 89
all 4528
imp 4529 89
* 2169 2164
+ 4531 1
= 4532 4433
imp 4533 89
imp 4530 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4526 4539
imp 4540 89
imp 4522 4541
imp 4542 89
imp 4521 2187
* 2169 2161
+ 4545 1
= 4546 2051
imp 4547 89
imp 4530 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
imp 4526 4553
imp 4554 89
imp 4544 4555
imp 4556 89
imp 4521 2219
* 2169 2203
+ 4559 1
= 4560 2191
imp 4561 89
imp 4530 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4526 4567
imp 4568 89
imp 4558 4569
imp 4570 89
imp 4521 1615
* 2169 511
+ 4573 1
= 4574 2060
imp 4575 89
imp 4530 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4526 4581
imp 4582 89
imp 4572 4583
imp 4584 89
imp 4521 1440
* 2169 309
+ 4587 1
= 4588 2089
imp 4589 89
imp 4530 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4526 4595
imp 4596 89
imp 4586 4597
imp 4598 89
imp 4521 1463
* 2169 252
+ 4601 1
= 4602 2238
imp 4603 89
imp 4530 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4526 4609
imp 4610 89
imp 4600 4611
imp 4612 89
imp 4521 505
* 2169 112
+ 4615 1
= 4616 2130
imp 4617 89
imp 4530 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4526 4623
imp 4624 89
imp 4614 4625
imp 4626 89
= 2161 2159
imp 1616 4628
s 2159
+ 4630 1
= 4631 216
imp 4632 89
all 4633
imp 4634 89
+ 1627 2159
= 4636 2164
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
imp 4635 4641
imp 4642 89
imp 1622 4643
imp 4644 89
imp 4629 4645
imp 4646 89
= 2203 1721
imp 1616 4648
s 1721
+ 4650 1
= 4651 216
imp 4652 89
all 4653
imp 4654 89
+ 1627 1721
= 4656 2161
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
imp 4655 4661
imp 4662 89
imp 1622 4663
imp 4664 89
imp 4649 4665
imp 4666 89
= 511 1747
imp 1616 4668
+ 1748 1
= 4670 216
imp 4671 89
all 4672
imp 4673 89
+ 1627 1747
= 4675 2203
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4674 4680
imp 4681 89
imp 1622 4682
imp 4683 89
imp 4669 4684
imp 4685 89
= 309 400
imp 1616 4687
= 2953 216
imp 4689 89
all 4690
imp 4691 89
+ 1627 400
= 4693 511
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 4692 4698
imp 4699 89
imp 1622 4700
imp 4701 89
imp 4688 4702
imp 4703 89
= 252 395
imp 1616 4705
= 2306 309
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 2305 4711
imp 4712 89
imp 1622 4713
imp 4714 89
imp 4706 4715
imp 4716 89
imp 1616 1406
= 1860 112
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 1859 4723
imp 4724 89
imp 1622 4725
imp 4726 89
imp 4718 4727
imp 4728 89
= 2161 51
imp 4730 1877
imp 4731 89
imp 4732 89
= 2203 51
imp 4734 1526
imp 4735 89
imp 4736 89
= 511 51
imp 2264 89
imp 4738 4739
imp 4740 89
imp 4741 89
imp 4742 89
imp 4737 4743
imp 4733 4744
imp 4729 4745
imp 3191 4746
imp 4717 4747
imp 4704 4748
imp 4686 4749
imp 4667 4750
imp 4647 4751
imp 4627 4752
imp 4613 4753
imp 4599 4754
imp 4585 4755
imp 4571 4756
imp 4557 4757
imp 4543 4758
imp 4520 4759
imp 4484 4760
imp 4432 4761
imp 4421 4762
imp 1922 4763
imp 4399 4764
v n33
= 1786 4766
imp 4767 89
imp 1784 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 1780 4773
imp 4774 89
imp 1776 4775
imp 4776 89
= 1816 1802
imp 4778 89
imp 1784 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 1780 4784
imp 4785 89
imp 1814 4786
imp 4787 89
imp 4788 1910
imp 4410 4789
imp 4777 4790
imp 1775 4791
all 4792
all 4793
all 4794
all 4795
all 4796
all 4797
all 4798
all 4799
= 1801 4766
imp 4801 89
imp 1784 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 1780 4807
imp 4808 89
imp 1799 4809
imp 4810 89
imp 4811 1911
imp 1798 4812
imp 1775 4813
all 4814
all 4815
all 4816
all 4817
all 4818
all 4819
all 4820
all 4821
imp 1991 1958
imp 1933 4823
imp 1775 4824
all 4825
all 4826
all 4827
all 4828
all 4829
all 4830
all 4831
all 4832
= 169 2027
imp 4834 89
all 4835
imp 4836 89
imp 4837 1741
all 4838
all 4839
s 2051
* 4841 5
s 4842
= 2059 4843
imp 4844 89
all 4845
imp 4846 89
* 1 4843
+ 4848 252
= 17 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 4847 4854
imp 4855 89
imp 4856 89
imp 4840 4857
imp 4858 89
imp 4859 89
imp 232 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
= 1361 2191
imp 4869 89
imp 1360 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 499 4875
imp 4876 89
imp 506 4877
imp 4878 89
imp 4879 2114
imp 4868 4880
all 4881
all 4882
all 4883
= 169 2191
imp 4885 89
all 4886
imp 4887 89
imp 4888 1741
all 4889
all 4890
+ 4493 1
s 2089
* 4893 5
s 4894
= 4892 4895
imp 4896 89
all 4897
imp 4898 89
* 1 4895
+ 4900 2238
= 17 4901
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
imp 4899 4906
imp 4907 89
imp 4908 89
imp 4891 4909
imp 4910 89
imp 4911 89
imp 232 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
= 2169 0
imp 4921 4521
= 304 2127
imp 4923 89
all 4924
imp 4925 89
= 7 2130
imp 4927 89
all 4928
imp 4929 89
* 2127 2169
+ 4931 1
= 4932 2027
imp 4933 89
imp 4930 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4926 4939
imp 4940 89
imp 4922 4941
imp 4942 89
imp 4921 2162
* 2127 2159
+ 4945 1
= 4946 4433
imp 4947 89
imp 4930 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4926 4953
imp 4954 89
imp 4944 4955
imp 4956 89
imp 4921 2204
* 2127 1721
+ 4959 1
= 4960 2051
imp 4961 89
imp 4930 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4926 4967
imp 4968 89
imp 4958 4969
imp 4970 89
imp 4921 2234
* 2127 1747
+ 4973 1
= 4974 2191
imp 4975 89
imp 4930 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4926 4981
imp 4982 89
imp 4972 4983
imp 4984 89
imp 4921 2264
* 2127 400
+ 4987 1
= 4988 2060
imp 4989 89
imp 4930 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4926 4995
imp 4996 89
imp 4986 4997
imp 4998 89
imp 4921 1441
* 2127 395
+ 5001 1
= 5002 2089
imp 5003 89
imp 4930 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 4926 5009
imp 5010 89
imp 5000 5011
imp 5012 89
imp 4921 1442
* 2127 127
+ 5015 1
= 5016 2238
imp 5017 89
imp 4930 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 4926 5023
imp 5024 89
imp 5014 5025
imp 5026 89
= 2159 2164
imp 1616 5028
s 2164
+ 5030 1
= 5031 216
imp 5032 89
all 5033
imp 5034 89
+ 1627 2164
= 5036 2169
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
imp 5035 5041
imp 5042 89
imp 1622 5043
imp 5044 89
imp 5029 5045
imp 5046 89
imp 1616 3551
= 1645 395
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 1644 5053
imp 5054 89
imp 1622 5055
imp 5056 89
imp 5048 5057
imp 5058 89
= 2159 51
imp 5060 4181
imp 5061 89
imp 5062 89
imp 4189 1522
imp 5064 89
imp 5065 89
imp 1615 89
imp 4185 5067
imp 5068 89
imp 5069 89
imp 5070 89
imp 5066 5071
imp 5063 5072
imp 1871 5073
imp 5059 5074
imp 4231 5075
imp 4249 5076
imp 4269 5077
imp 4289 5078
imp 5047 5079
imp 5027 5080
imp 5013 5081
imp 4999 5082
imp 4985 5083
imp 4971 5084
imp 4957 5085
imp 4943 5086
imp 4920 5087
imp 4884 5088
imp 4833 5089
imp 4822 5090
imp 4399 5091
imp 4800 5092
all 5093
v n34
= 1786 5095
imp 5096 89
imp 1784 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 1780 5102
imp 5103 89
imp 1776 5104
imp 5105 89
= 1816 1787
imp 5107 89
imp 1784 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 1780 5113
imp 5114 89
imp 1814 5115
imp 5116 89
imp 5117 1910
imp 4811 5118
imp 5106 5119
imp 1775 5120
all 5121
all 5122
all 5123
all 5124
all 5125
all 5126
all 5127
all 5128
= 1801 5095
imp 5130 89
imp 1784 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 1780 5136
imp 5137 89
imp 1799 5138
imp 5139 89
imp 5140 4388
imp 4376 5141
imp 1775 5142
all 5143
all 5144
all 5145
all 5146
all 5147
all 5148
all 5149
all 5150
imp 4410 1911
imp 1798 5152
imp 1775 5153
all 5154
all 5155
all 5156
all 5157
all 5158
all 5159
all 5160
all 5161
= 169 1992
imp 5163 89
all 5164
imp 5165 89
imp 5166 1741
all 5167
all 5168
s 4433
* 5170 5
s 5171
= 2059 5172
imp 5173 89
all 5174
imp 5175 89
* 1 5172
+ 5177 252
= 17 5178
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
imp 5176 5183
imp 5184 89
imp 5185 89
imp 5169 5186
imp 5187 89
imp 5188 89
imp 232 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
= 1361 2051
imp 5198 89
imp 1360 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 499 5204
imp 5205 89
imp 506 5206
imp 5207 89
imp 5208 2114
imp 5197 5209
all 5210
all 5211
all 5212
+ 4893 1
= 5214 2063
imp 5215 89
all 5216
imp 5217 89
+ 2068 2089
= 17 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5218 5224
imp 5225 89
imp 5226 89
imp 2058 5227
imp 5228 89
imp 5229 89
imp 232 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
= 2127 0
imp 5239 4921
= 304 2130
imp 5241 89
all 5242
imp 5243 89
= 7 2238
imp 5245 89
all 5246
imp 5247 89
* 2130 2127
+ 5249 1
= 5250 1992
imp 5251 89
imp 5248 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5244 5257
imp 5258 89
imp 5240 5259
imp 5260 89
imp 5239 2160
* 2130 2164
+ 5263 1
= 5264 2027
imp 5265 89
imp 5248 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5244 5271
imp 5272 89
imp 5262 5273
imp 5274 89
imp 5239 2187
* 2130 2161
+ 5277 1
= 5278 4433
imp 5279 89
imp 5248 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5244 5285
imp 5286 89
imp 5276 5287
imp 5288 89
imp 5239 2219
* 2130 2203
+ 5291 1
= 5292 2051
imp 5293 89
imp 5248 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5244 5299
imp 5300 89
imp 5290 5301
imp 5302 89
imp 5239 1615
* 2130 511
+ 5305 1
= 5306 2191
imp 5307 89
imp 5248 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 5244 5313
imp 5314 89
imp 5304 5315
imp 5316 89
imp 5239 1440
* 2130 309
+ 5319 1
= 5320 2060
imp 5321 89
imp 5248 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5244 5327
imp 5328 89
imp 5318 5329
imp 5330 89
imp 5239 1463
* 2130 252
+ 5333 1
= 5334 2089
imp 5335 89
imp 5248 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5244 5341
imp 5342 89
imp 5332 5343
imp 5344 89
= 2164 2169
imp 1616 5346
s 2169
+ 5348 1
= 5349 216
imp 5350 89
all 5351
imp 5352 89
+ 1627 2169
= 5354 2127
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
imp 5353 5359
imp 5360 89
imp 1622 5361
imp 5362 89
imp 5347 5363
imp 5364 89
= 17 400
imp 1616 5366
= 1628 511
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 1626 5372
imp 5373 89
imp 1622 5374
imp 5375 89
imp 5367 5376
imp 5377 89
= 5 395
imp 1616 5379
= 1645 309
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 1644 5385
imp 5386 89
imp 1622 5387
imp 5388 89
imp 5380 5389
imp 5390 89
= 1 127
imp 1616 5392
= 1860 252
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 1859 5398
imp 5399 89
imp 1622 5400
imp 5401 89
imp 5393 5402
imp 5403 89
= 2164 51
imp 5405 1518
imp 5406 89
imp 5407 89
imp 4730 1522
imp 5409 89
imp 5410 89
imp 2234 89
imp 4734 5412
imp 5413 89
imp 5414 89
imp 5415 89
imp 5411 5416
imp 5408 5417
imp 5404 5418
imp 5391 5419
imp 5378 5420
imp 4686 5421
imp 4667 5422
imp 4647 5423
imp 5365 5424
imp 5345 5425
imp 5331 5426
imp 5317 5427
imp 5303 5428
imp 5289 5429
imp 5275 5430
imp 5261 5431
imp 5238 5432
imp 5213 5433
imp 5162 5434
imp 5151 5435
imp 4800 5436
imp 5129 5437
all 5438
all 5439
v n35
= 1786 5441
imp 5442 89
imp 1784 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 1780 5448
imp 5449 89
imp 1776 5450
imp 5451 89
= 1816 4365
imp 5453 89
imp 1784 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 1780 5459
imp 5460 89
imp 1814 5461
imp 5462 89
imp 5463 1910
imp 5140 5464
imp 5452 5465
imp 1775 5466
all 5467
all 5468
all 5469
all 5470
all 5471
all 5472
all 5473
all 5474
= 1801 5441
imp 5476 89
imp 1784 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 1780 5482
imp 5483 89
imp 1799 5484
imp 5485 89
imp 5486 4789
imp 4777 5487
imp 1775 5488
all 5489
all 5490
all 5491
all 5492
all 5493
all 5494
all 5495
all 5496
imp 4811 4388
imp 4376 5498
imp 1775 5499
all 5500
all 5501
all 5502
all 5503
all 5504
all 5505
all 5506
all 5507
= 169 1946
imp 5509 89
all 5510
imp 5511 89
imp 5512 1741
all 5513
all 5514
s 2027
* 5516 5
s 5517
= 2059 5518
imp 5519 89
all 5520
imp 5521 89
* 1 5518
+ 5523 252
= 17 5524
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
imp 5522 5529
imp 5530 89
imp 5531 89
imp 5515 5532
imp 5533 89
imp 5534 89
imp 232 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
= 1361 4433
imp 5544 89
imp 1360 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 499 5550
imp 5551 89
imp 506 5552
imp 5553 89
imp 5554 2114
imp 5543 5555
all 5556
all 5557
all 5558
+ 2061 1
= 5560 4443
imp 5561 89
all 5562
imp 5563 89
+ 4448 2060
= 17 5565
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
imp 5564 5570
imp 5571 89
imp 5572 89
imp 4440 5573
imp 5574 89
imp 5575 89
imp 232 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
= 2130 0
imp 5585 5239
= 304 2238
imp 5587 89
all 5588
imp 5589 89
= 7 2089
imp 5591 89
all 5592
imp 5593 89
* 2238 2130
+ 5595 1
= 5596 1946
imp 5597 89
imp 5594 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5590 5603
imp 5604 89
imp 5586 5605
imp 5606 89
imp 5585 4521
* 2238 2169
+ 5609 1
= 5610 1992
imp 5611 89
imp 5594 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5590 5617
imp 5618 89
imp 5608 5619
imp 5620 89
imp 5585 2162
* 2238 2159
+ 5623 1
= 5624 2027
imp 5625 89
imp 5594 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5590 5631
imp 5632 89
imp 5622 5633
imp 5634 89
imp 5585 2204
* 2238 1721
+ 5637 1
= 5638 4433
imp 5639 89
imp 5594 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5590 5645
imp 5646 89
imp 5636 5647
imp 5648 89
imp 5585 2234
* 2238 1747
+ 5651 1
= 5652 2051
imp 5653 89
imp 5594 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 5590 5659
imp 5660 89
imp 5650 5661
imp 5662 89
imp 5585 2264
* 2238 400
+ 5665 1
= 5666 2191
imp 5667 89
imp 5594 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 5590 5673
imp 5674 89
imp 5664 5675
imp 5676 89
imp 5585 1441
* 2238 395
+ 5679 1
= 5680 2060
imp 5681 89
imp 5594 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5590 5687
imp 5688 89
imp 5678 5689
imp 5690 89
= 2169 2127
imp 1616 5692
= 2129 216
imp 5694 89
all 5695
imp 5696 89
+ 1627 2127
= 5698 2130
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
imp 5697 5703
imp 5704 89
imp 1622 5705
imp 5706 89
imp 5693 5707
imp 5708 89
= 112 2203
imp 1616 5710
= 2342 1721
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
imp 2341 5716
imp 5717 89
imp 1622 5718
imp 5719 89
imp 5711 5720
imp 5721 89
= 5 309
imp 1616 5723
= 1645 400
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 1644 5729
imp 5730 89
imp 1622 5731
imp 5732 89
imp 5724 5733
imp 5734 89
imp 1616 1679
= 1860 395
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
imp 1859 5741
imp 5742 89
imp 1622 5743
imp 5744 89
imp 5736 5745
imp 5746 89
= 2169 51
imp 5748 1518
imp 5749 89
imp 5750 89
imp 5060 1522
imp 5752 89
imp 5753 89
imp 4189 1526
imp 5755 89
imp 5756 89
imp 5757 89
imp 5754 5758
imp 5751 5759
imp 5747 5760
imp 5735 5761
imp 2366 5762
imp 5722 5763
imp 4289 5764
imp 5047 5765
imp 5709 5766
imp 5691 5767
imp 5677 5768
imp 5663 5769
imp 5649 5770
imp 5635 5771
imp 5621 5772
imp 5607 5773
imp 5584 5774
imp 5559 5775
imp 5508 5776
imp 5497 5777
imp 5129 5778
imp 5475 5779
all 5780
all 5781
all 5782
v n36
= 1786 5784
imp 5785 89
imp 1784 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 1780 5791
imp 5792 89
imp 1776 5793
imp 5794 89
= 1816 4766
imp 5796 89
imp 1784 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 1780 5802
imp 5803 89
imp 1814 5804
imp 5805 89
imp 5806 1910
imp 5486 5807
imp 5795 5808
imp 1775 5809
all 5810
all 5811
all 5812
all 5813
all 5814
all 5815
all 5816
all 5817
= 1801 5784
imp 5819 89
imp 1784 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 1780 5825
imp 5826 89
imp 1799 5827
imp 5828 89
imp 5829 5118
imp 5106 5830
imp 1775 5831
all 5832
all 5833
all 5834
all 5835
all 5836
all 5837
all 5838
all 5839
imp 5140 4789
imp 4777 5841
imp 1775 5842
all 5843
all 5844
all 5845
all 5846
all 5847
all 5848
all 5849
all 5850
= 169 1817
imp 5852 89
all 5853
imp 5854 89
imp 5855 1741
all 5856
all 5857
s 1992
* 5859 5
s 5860
= 2059 5861
imp 5862 89
all 5863
imp 5864 89
* 1 5861
+ 5866 252
= 17 5867
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
imp 5865 5872
imp 5873 89
imp 5874 89
imp 5858 5875
imp 5876 89
imp 5877 89
imp 232 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
= 1361 2027
imp 5887 89
imp 1360 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 499 5893
imp 5894 89
imp 506 5895
imp 5896 89
imp 5897 2114
imp 5886 5898
all 5899
all 5900
all 5901
+ 4441 1
= 5903 4843
imp 5904 89
all 5905
imp 5906 89
+ 4848 2191
= 17 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 5907 5913
imp 5914 89
imp 5915 89
imp 4840 5916
imp 5917 89
imp 5918 89
imp 232 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
= 2238 0
imp 5928 5585
= 304 2089
imp 5930 89
all 5931
imp 5932 89
= 7 2060
imp 5934 89
all 5935
imp 5936 89
* 2089 2238
+ 5938 1
= 5939 1817
imp 5940 89
imp 5937 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5933 5946
imp 5947 89
imp 5929 5948
imp 5949 89
imp 5928 4921
* 2089 2127
+ 5952 1
= 5953 1946
imp 5954 89
imp 5937 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5933 5960
imp 5961 89
imp 5951 5962
imp 5963 89
imp 5928 2160
* 2089 2164
+ 5966 1
= 5967 1992
imp 5968 89
imp 5937 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5933 5974
imp 5975 89
imp 5965 5976
imp 5977 89
imp 5928 2187
* 2089 2161
+ 5980 1
= 5981 2027
imp 5982 89
imp 5937 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5933 5988
imp 5989 89
imp 5979 5990
imp 5991 89
imp 5928 2219
* 2089 2203
+ 5994 1
= 5995 4433
imp 5996 89
imp 5937 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 5933 6002
imp 6003 89
imp 5993 6004
imp 6005 89
imp 5928 1615
* 2089 511
+ 6008 1
= 6009 2051
imp 6010 89
imp 5937 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 5933 6016
imp 6017 89
imp 6007 6018
imp 6019 89
imp 5928 1440
* 2089 309
+ 6022 1
= 6023 2191
imp 6024 89
imp 5937 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 5933 6030
imp 6031 89
imp 6021 6032
imp 6033 89
= 2127 2130
imp 1616 6035
= 4492 216
imp 6037 89
all 6038
imp 6039 89
+ 1627 2130
= 6041 2238
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
imp 6040 6046
imp 6047 89
imp 1622 6048
imp 6049 89
imp 6036 6050
imp 6051 89
= 127 2159
imp 1616 6053
= 2324 2164
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
imp 2323 6059
imp 6060 89
imp 1622 6061
imp 6062 89
imp 6054 6063
imp 6064 89
= 112 1721
imp 1616 6066
= 2342 2161
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 2341 6072
imp 6073 89
imp 1622 6074
imp 6075 89
imp 6067 6076
imp 6077 89
= 17 1747
imp 1616 6079
= 1628 2203
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 1626 6085
imp 6086 89
imp 1622 6087
imp 6088 89
imp 6080 6089
imp 6090 89
imp 1616 1674
= 1860 309
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
imp 1859 6097
imp 6098 89
imp 1622 6099
imp 6100 89
imp 6092 6101
imp 6102 89
= 2127 51
imp 6104 1518
imp 6105 89
imp 6106 89
imp 5405 1522
imp 6108 89
imp 6109 89
imp 6110 1530
imp 6107 6111
imp 6103 6112
imp 2379 6113
imp 6091 6114
imp 6078 6115
imp 6065 6116
imp 5365 6117
imp 6052 6118
imp 6034 6119
imp 6020 6120
imp 6006 6121
imp 5992 6122
imp 5978 6123
imp 5964 6124
imp 5950 6125
imp 5927 6126
imp 5902 6127
imp 5851 6128
imp 5840 6129
imp 5475 6130
imp 5818 6131
all 6132
all 6133
all 6134
all 6135
v n37
= 1786 6137
imp 6138 89
imp 1784 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 1780 6144
imp 6145 89
imp 1776 6146
imp 6147 89
= 1816 5095
imp 6149 89
imp 1784 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 1780 6155
imp 6156 89
imp 1814 6157
imp 6158 89
imp 6159 1910
imp 5829 6160
imp 6148 6161
imp 1775 6162
all 6163
all 6164
all 6165
all 6166
all 6167
all 6168
all 6169
all 6170
= 1801 6137
imp 6172 89
imp 1784 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 1780 6178
imp 6179 89
imp 1799 6180
imp 6181 89
imp 6182 5464
imp 5452 6183
imp 1775 6184
all 6185
all 6186
all 6187
all 6188
all 6189
all 6190
all 6191
all 6192
imp 5486 5118
imp 5106 6194
imp 1775 6195
all 6196
all 6197
all 6198
all 6199
all 6200
all 6201
all 6202
all 6203
= 169 1934
imp 6205 89
all 6206
imp 6207 89
imp 6208 1741
all 6209
all 6210
s 1946
* 6212 5
s 6213
= 2059 6214
imp 6215 89
all 6216
imp 6217 89
* 1 6214
+ 6219 252
= 17 6220
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
imp 6218 6225
imp 6226 89
imp 6227 89
imp 6211 6228
imp 6229 89
imp 6230 89
imp 232 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
= 1361 1992
imp 6240 89
imp 1360 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 499 6246
imp 6247 89
imp 506 6248
imp 6249 89
imp 6250 2114
imp 6239 6251
all 6252
all 6253
all 6254
+ 4841 1
= 6256 5172
imp 6257 89
all 6258
imp 6259 89
+ 5177 2051
= 17 6261
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
imp 6260 6266
imp 6267 89
imp 6268 89
imp 5169 6269
imp 6270 89
imp 6271 89
imp 232 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
= 2089 0
imp 6281 5928
= 304 2060
imp 6283 89
all 6284
imp 6285 89
= 7 2191
imp 6287 89
all 6288
imp 6289 89
* 2060 2089
+ 6291 1
= 6292 1934
imp 6293 89
imp 6290 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6286 6299
imp 6300 89
imp 6282 6301
imp 6302 89
imp 6281 5239
* 2060 2130
+ 6305 1
= 6306 1817
imp 6307 89
imp 6290 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6286 6313
imp 6314 89
imp 6304 6315
imp 6316 89
imp 6281 4521
* 2060 2169
+ 6319 1
= 6320 1946
imp 6321 89
imp 6290 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6286 6327
imp 6328 89
imp 6318 6329
imp 6330 89
imp 6281 2162
* 2060 2159
+ 6333 1
= 6334 1992
imp 6335 89
imp 6290 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 6286 6341
imp 6342 89
imp 6332 6343
imp 6344 89
imp 6281 2204
* 2060 1721
+ 6347 1
= 6348 2027
imp 6349 89
imp 6290 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 6286 6355
imp 6356 89
imp 6346 6357
imp 6358 89
imp 6281 2234
* 2060 1747
+ 6361 1
= 6362 4433
imp 6363 89
imp 6290 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6286 6369
imp 6370 89
imp 6360 6371
imp 6372 89
imp 6281 2264
* 2060 400
+ 6375 1
= 6376 2051
imp 6377 89
imp 6290 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6286 6383
imp 6384 89
imp 6374 6385
imp 6386 89
= 2130 2238
imp 1616 6388
= 4892 216
imp 6390 89
all 6391
imp 6392 89
+ 1627 2238
= 6394 2089
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
imp 6393 6399
imp 6400 89
imp 1622 6401
imp 6402 89
imp 6389 6403
imp 6404 89
= 252 2127
imp 1616 6406
= 2306 2130
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 2305 6412
imp 6413 89
imp 1622 6414
imp 6415 89
imp 6407 6416
imp 6417 89
= 127 2164
imp 1616 6419
= 2324 2169
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
imp 2323 6425
imp 6426 89
imp 1622 6427
imp 6428 89
imp 6420 6429
imp 6430 89
= 112 2161
imp 1616 6432
= 2342 2159
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 2341 6438
imp 6439 89
imp 1622 6440
imp 6441 89
imp 6433 6442
imp 6443 89
= 17 2203
imp 1616 6445
= 1628 1721
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 1626 6451
imp 6452 89
imp 1622 6453
imp 6454 89
imp 6446 6455
imp 6456 89
= 5 511
imp 1616 6458
= 1645 1747
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
imp 1644 6464
imp 6465 89
imp 1622 6466
imp 6467 89
imp 6459 6468
imp 6469 89
= 2130 51
imp 6471 1518
imp 6472 89
imp 6473 89
imp 6474 1531
imp 2391 6475
imp 6470 6476
imp 6457 6477
imp 6444 6478
imp 6431 6479
imp 6418 6480
imp 6405 6481
imp 6387 6482
imp 6373 6483
imp 6359 6484
imp 6345 6485
imp 6331 6486
imp 6317 6487
imp 6303 6488
imp 6280 6489
imp 6255 6490
imp 6204 6491
imp 6193 6492
imp 5818 6493
imp 6171 6494
all 6495
all 6496
all 6497
all 6498
all 6499
v n38
= 1786 6501
imp 6502 89
imp 1784 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 1780 6508
imp 6509 89
imp 1776 6510
imp 6511 89
= 1816 5441
imp 6513 89
imp 1784 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 1780 6519
imp 6520 89
imp 1814 6521
imp 6522 89
imp 6523 1910
imp 6182 6524
imp 6512 6525
imp 1775 6526
all 6527
all 6528
all 6529
all 6530
all 6531
all 6532
all 6533
all 6534
= 1801 6501
imp 6536 89
imp 1784 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 1780 6542
imp 6543 89
imp 1799 6544
imp 6545 89
imp 6546 5807
imp 5795 6547
imp 1775 6548
all 6549
all 6550
all 6551
all 6552
all 6553
all 6554
all 6555
all 6556
imp 5829 5464
imp 5452 6558
imp 1775 6559
all 6560
all 6561
all 6562
all 6563
all 6564
all 6565
all 6566
all 6567
= 169 1802
imp 6569 89
all 6570
imp 6571 89
imp 6572 1741
all 6573
all 6574
s 1817
* 6576 5
s 6577
= 2059 6578
imp 6579 89
all 6580
imp 6581 89
* 1 6578
+ 6583 252
= 17 6584
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
imp 6582 6589
imp 6590 89
imp 6591 89
imp 6575 6592
imp 6593 89
imp 6594 89
imp 232 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
= 1361 1946
imp 6604 89
imp 1360 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 499 6610
imp 6611 89
imp 506 6612
imp 6613 89
imp 6614 2114
imp 6603 6615
all 6616
all 6617
all 6618
+ 5170 1
= 6620 5518
imp 6621 89
all 6622
imp 6623 89
+ 5523 4433
= 17 6625
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
imp 6624 6630
imp 6631 89
imp 6632 89
imp 5515 6633
imp 6634 89
imp 6635 89
imp 232 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
= 2060 0
imp 6645 6281
= 304 2191
imp 6647 89
all 6648
imp 6649 89
= 7 2051
imp 6651 89
all 6652
imp 6653 89
* 2191 2060
+ 6655 1
= 6656 1802
imp 6657 89
imp 6654 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6650 6663
imp 6664 89
imp 6646 6665
imp 6666 89
imp 6645 5585
* 2191 2238
+ 6669 1
= 6670 1934
imp 6671 89
imp 6654 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6650 6677
imp 6678 89
imp 6668 6679
imp 6680 89
imp 6645 4921
* 2191 2127
+ 6683 1
= 6684 1817
imp 6685 89
imp 6654 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6650 6691
imp 6692 89
imp 6682 6693
imp 6694 89
imp 6645 2160
* 2191 2164
+ 6697 1
= 6698 1946
imp 6699 89
imp 6654 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 6650 6705
imp 6706 89
imp 6696 6707
imp 6708 89
imp 6645 2187
* 2191 2161
+ 6711 1
= 6712 1992
imp 6713 89
imp 6654 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
imp 6650 6719
imp 6720 89
imp 6710 6721
imp 6722 89
imp 6645 2219
* 2191 2203
+ 6725 1
= 6726 2027
imp 6727 89
imp 6654 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6650 6733
imp 6734 89
imp 6724 6735
imp 6736 89
imp 6645 1615
* 2191 511
+ 6739 1
= 6740 4433
imp 6741 89
imp 6654 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6650 6747
imp 6748 89
imp 6738 6749
imp 6750 89
= 395 2089
imp 1616 6752
= 2287 2060
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 2286 6758
imp 6759 89
imp 1622 6760
imp 6761 89
imp 6753 6762
imp 6763 89
= 252 2130
imp 1616 6765
= 2306 2238
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
imp 2305 6771
imp 6772 89
imp 1622 6773
imp 6774 89
imp 6766 6775
imp 6776 89
= 127 2169
imp 1616 6778
= 2324 2127
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 2323 6784
imp 6785 89
imp 1622 6786
imp 6787 89
imp 6779 6788
imp 6789 89
= 112 2159
imp 1616 6791
= 2342 2164
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
imp 2341 6797
imp 6798 89
imp 1622 6799
imp 6800 89
imp 6792 6801
imp 6802 89
= 17 1721
imp 1616 6804
= 1628 2161
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
imp 1626 6810
imp 6811 89
imp 1622 6812
imp 6813 89
imp 6805 6814
imp 6815 89
= 5 1747
imp 1616 6817
= 1645 2203
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
imp 1644 6823
imp 6824 89
imp 1622 6825
imp 6826 89
imp 6818 6827
imp 6828 89
imp 1616 1664
= 1860 511
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
imp 1859 6835
imp 6836 89
imp 1622 6837
imp 6838 89
imp 6830 6839
imp 6840 89
imp 6841 1532
imp 6829 6842
imp 6816 6843
imp 6803 6844
imp 6790 6845
imp 6777 6846
imp 6764 6847
imp 6751 6848
imp 6737 6849
imp 6723 6850
imp 6709 6851
imp 6695 6852
imp 6681 6853
imp 6667 6854
imp 6644 6855
imp 6619 6856
imp 6568 6857
imp 6557 6858
imp 6171 6859
imp 6535 6860
all 6861
all 6862
all 6863
all 6864
all 6865
all 6866
v n39
= 1786 6868
imp 6869 89
imp 1784 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 1780 6875
imp 6876 89
imp 1776 6877
imp 6878 89
= 1816 5784
imp 6880 89
imp 1784 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 1780 6886
imp 6887 89
imp 1814 6888
imp 6889 89
imp 6890 1910
imp 6546 6891
imp 6879 6892
imp 1775 6893
all 6894
all 6895
all 6896
all 6897
all 6898
all 6899
all 6900
all 6901
= 1801 6868
imp 6903 89
imp 1784 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 1780 6909
imp 6910 89
imp 1799 6911
imp 6912 89
imp 6913 6160
imp 6148 6914
imp 1775 6915
all 6916
all 6917
all 6918
all 6919
all 6920
all 6921
all 6922
all 6923
imp 6182 5807
imp 5795 6925
imp 1775 6926
all 6927
all 6928
all 6929
all 6930
all 6931
all 6932
all 6933
all 6934
= 169 1787
imp 6936 89
all 6937
imp 6938 89
imp 6939 1741
all 6940
all 6941
s 1934
* 6943 5
s 6944
= 2059 6945
imp 6946 89
all 6947
imp 6948 89
* 1 6945
+ 6950 252
= 17 6951
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
imp 6949 6956
imp 6957 89
imp 6958 89
imp 6942 6959
imp 6960 89
imp 6961 89
imp 232 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
= 1361 1817
imp 6971 89
imp 1360 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
imp 499 6977
imp 6978 89
imp 506 6979
imp 6980 89
imp 6981 2114
imp 6970 6982
all 6983
all 6984
all 6985
+ 5516 1
= 6987 5861
imp 6988 89
all 6989
imp 6990 89
+ 5866 2027
= 17 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6991 6997
imp 6998 89
imp 6999 89
imp 5858 7000
imp 7001 89
imp 7002 89
imp 232 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
= 2191 0
imp 7012 6645
= 304 2051
imp 7014 89
all 7015
imp 7016 89
= 7 4433
imp 7018 89
all 7019
imp 7020 89
* 2051 2191
+ 7022 1
= 7023 1787
imp 7024 89
imp 7021 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 7017 7030
imp 7031 89
imp 7013 7032
imp 7033 89
imp 7012 5928
* 2051 2089
+ 7036 1
= 7037 1802
imp 7038 89
imp 7021 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7017 7044
imp 7045 89
imp 7035 7046
imp 7047 89
imp 7012 5239
* 2051 2130
+ 7050 1
= 7051 1934
imp 7052 89
imp 7021 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 7017 7058
imp 7059 89
imp 7049 7060
imp 7061 89
imp 7012 4521
* 2051 2169
+ 7064 1
= 7065 1817
imp 7066 89
imp 7021 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7017 7072
imp 7073 89
imp 7063 7074
imp 7075 89
imp 7012 2162
* 2051 2159
+ 7078 1
= 7079 1946
imp 7080 89
imp 7021 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7017 7086
imp 7087 89
imp 7077 7088
imp 7089 89
imp 7012 2204
* 2051 1721
+ 7092 1
= 7093 1992
imp 7094 89
imp 7021 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7017 7100
imp 7101 89
imp 7091 7102
imp 7103 89
imp 7012 2264
* 2051 400
+ 7106 1
= 7107 2027
imp 7108 89
imp 7021 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7017 7114
imp 7115 89
imp 7105 7116
imp 7117 89
= 395 2060
imp 1616 7119
= 2287 2191
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 2286 7125
imp 7126 89
imp 1622 7127
imp 7128 89
imp 7120 7129
imp 7130 89
= 252 2238
imp 1616 7132
= 2306 2089
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
imp 2305 7138
imp 7139 89
imp 1622 7140
imp 7141 89
imp 7133 7142
imp 7143 89
= 127 2127
imp 1616 7145
= 2324 2130
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
imp 2323 7151
imp 7152 89
imp 1622 7153
imp 7154 89
imp 7146 7155
imp 7156 89
= 112 2164
imp 1616 7158
= 2342 2169
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
imp 2341 7164
imp 7165 89
imp 1622 7166
imp 7167 89
imp 7159 7168
imp 7169 89
= 17 2161
imp 1616 7171
= 1628 2159
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
imp 1626 7177
imp 7178 89
imp 1622 7179
imp 7180 89
imp 7172 7181
imp 7182 89
= 5 2203
imp 1616 7184
= 1645 1721
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
imp 1644 7190
imp 7191 89
imp 1622 7192
imp 7193 89
imp 7185 7194
imp 7195 89
imp 7196 2392
imp 7183 7197
imp 7170 7198
imp 7157 7199
imp 7144 7200
imp 7131 7201
imp 7118 7202
imp 7104 7203
imp 7090 7204
imp 7076 7205
imp 7062 7206
imp 7048 7207
imp 7034 7208
imp 7011 7209
imp 6986 7210
imp 6935 7211
imp 6924 7212
imp 6535 7213
imp 6902 7214
all 7215
all 7216
all 7217
all 7218
all 7219
all 7220
all 7221
v n40
= 1786 7223
imp 7224 89
imp 1784 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 1780 7230
imp 7231 89
imp 1776 7232
imp 7233 89
= 1816 6137
imp 7235 89
imp 1784 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
imp 1780 7241
imp 7242 89
imp 1814 7243
imp 7244 89
imp 7245 1910
imp 6913 7246
imp 7234 7247
imp 1775 7248
all 7249
all 7250
all 7251
all 7252
all 7253
all 7254
all 7255
all 7256
= 1801 7223
imp 7258 89
imp 1784 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 1780 7264
imp 7265 89
imp 1799 7266
imp 7267 89
imp 7268 6524
imp 6512 7269
imp 1775 7270
all 7271
all 7272
all 7273
all 7274
all 7275
all 7276
all 7277
all 7278
imp 6546 6160
imp 6148 7280
imp 1775 7281
all 7282
all 7283
all 7284
all 7285
all 7286
all 7287
all 7288
all 7289
= 169 4365
imp 7291 89
all 7292
imp 7293 89
imp 7294 1741
all 7295
all 7296
s 1802
* 7298 5
s 7299
= 2059 7300
imp 7301 89
all 7302
imp 7303 89
* 1 7300
+ 7305 252
= 17 7306
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 7304 7311
imp 7312 89
imp 7313 89
imp 7297 7314
imp 7315 89
imp 7316 89
imp 232 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
= 1361 1934
imp 7326 89
imp 1360 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 499 7332
imp 7333 89
imp 506 7334
imp 7335 89
imp 7336 2114
imp 7325 7337
all 7338
all 7339
all 7340
+ 5859 1
= 7342 6214
imp 7343 89
all 7344
imp 7345 89
+ 6219 1992
= 17 7347
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
imp 7346 7352
imp 7353 89
imp 7354 89
imp 6211 7355
imp 7356 89
imp 7357 89
imp 232 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
= 2051 0
imp 7367 7012
= 304 4433
imp 7369 89
all 7370
imp 7371 89
= 7 2027
imp 7373 89
all 7374
imp 7375 89
* 4433 2051
+ 7377 1
= 7378 4365
imp 7379 89
imp 7376 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7372 7385
imp 7386 89
imp 7368 7387
imp 7388 89
imp 7367 6281
* 4433 2060
+ 7391 1
= 7392 1787
imp 7393 89
imp 7376 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 7372 7399
imp 7400 89
imp 7390 7401
imp 7402 89
imp 7367 5585
* 4433 2238
+ 7405 1
= 7406 1802
imp 7407 89
imp 7376 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
imp 7372 7413
imp 7414 89
imp 7404 7415
imp 7416 89
imp 7367 4921
* 4433 2127
+ 7419 1
= 7420 1934
imp 7421 89
imp 7376 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7372 7427
imp 7428 89
imp 7418 7429
imp 7430 89
imp 7367 2160
* 4433 2164
+ 7433 1
= 7434 1817
imp 7435 89
imp 7376 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
imp 7372 7441
imp 7442 89
imp 7432 7443
imp 7444 89
imp 7367 1615
* 4433 511
+ 7447 1
= 7448 1946
imp 7449 89
imp 7376 7450
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
imp 7372 7455
imp 7456 89
imp 7446 7457
imp 7458 89
imp 7367 2264
* 4433 400
+ 7461 1
= 7462 1992
imp 7463 89
imp 7376 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 7372 7469
imp 7470 89
imp 7460 7471
imp 7472 89
= 395 2191
imp 1616 7474
= 2287 2051
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
imp 2286 7480
imp 7481 89
imp 1622 7482
imp 7483 89
imp 7475 7484
imp 7485 89
= 252 2089
imp 1616 7487
= 2306 2060
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 2305 7493
imp 7494 89
imp 1622 7495
imp 7496 89
imp 7488 7497
imp 7498 89
= 127 2130
imp 1616 7500
= 2324 2238
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
imp 2323 7506
imp 7507 89
imp 1622 7508
imp 7509 89
imp 7501 7510
imp 7511 89
= 112 2169
imp 1616 7513
= 2342 2127
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
imp 2341 7519
imp 7520 89
imp 1622 7521
imp 7522 89
imp 7514 7523
imp 7524 89
= 17 2159
imp 1616 7526
= 1628 2164
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
imp 1626 7532
imp 7533 89
imp 1622 7534
imp 7535 89
imp 7527 7536
imp 7537 89
imp 7538 2393
imp 7525 7539
imp 7512 7540
imp 7499 7541
imp 7486 7542
imp 7473 7543
imp 7459 7544
imp 7445 7545
imp 7431 7546
imp 7417 7547
imp 7403 7548
imp 7389 7549
imp 7366 7550
imp 7341 7551
imp 7290 7552
imp 7279 7553
imp 6902 7554
imp 7257 7555
all 7556
all 7557
all 7558
all 7559
all 7560
all 7561
all 7562
all 7563
v n41
= 1786 7565
imp 7566 89
imp 1784 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
imp 1780 7572
imp 7573 89
imp 1776 7574
imp 7575 89
= 1816 6501
imp 7577 89
imp 1784 7578
imp 7579 89
imp 7580 89
all 7581
imp 7582 89
imp 1780 7583
imp 7584 89
imp 1814 7585
imp 7586 89
imp 7587 1910
imp 7268 7588
imp 7576 7589
imp 1775 7590
all 7591
all 7592
all 7593
all 7594
all 7595
all 7596
all 7597
all 7598
= 1801 7565
imp 7600 89
imp 1784 7601
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
imp 1780 7606
imp 7607 89
imp 1799 7608
imp 7609 89
imp 7610 6891
imp 6879 7611
imp 1775 7612
all 7613
all 7614
all 7615
all 7616
all 7617
all 7618
all 7619
all 7620
imp 6913 6524
imp 6512 7622
imp 1775 7623
all 7624
all 7625
all 7626
all 7627
all 7628
all 7629
all 7630
all 7631
= 169 4766
imp 7633 89
all 7634
imp 7635 89
imp 7636 1741
all 7637
all 7638
s 1787
* 7640 5
s 7641
= 2059 7642
imp 7643 89
all 7644
imp 7645 89
* 1 7642
+ 7647 252
= 17 7648
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
imp 7646 7653
imp 7654 89
imp 7655 89
imp 7639 7656
imp 7657 89
imp 7658 89
imp 232 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
= 1361 1802
imp 7668 89
imp 1360 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 499 7674
imp 7675 89
imp 506 7676
imp 7677 89
imp 7678 2114
imp 7667 7679
all 7680
all 7681
all 7682
+ 6212 1
= 7684 6578
imp 7685 89
all 7686
imp 7687 89
+ 6583 1946
= 17 7689
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
imp 7688 7694
imp 7695 89
imp 7696 89
imp 6575 7697
imp 7698 89
imp 7699 89
imp 232 7700
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
all 7706
imp 7707 89
= 4433 0
imp 7709 7367
= 304 2027
imp 7711 89
all 7712
imp 7713 89
= 7 1992
imp 7715 89
all 7716
imp 7717 89
* 2027 4433
+ 7719 1
= 7720 4766
imp 7721 89
imp 7718 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 7714 7727
imp 7728 89
imp 7710 7729
imp 7730 89
imp 7709 6645
* 2027 2191
+ 7733 1
= 7734 4365
imp 7735 89
imp 7718 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 7714 7741
imp 7742 89
imp 7732 7743
imp 7744 89
imp 7709 5928
* 2027 2089
+ 7747 1
= 7748 1787
imp 7749 89
imp 7718 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7714 7755
imp 7756 89
imp 7746 7757
imp 7758 89
imp 7709 5239
* 2027 2130
+ 7761 1
= 7762 1802
imp 7763 89
imp 7718 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 7714 7769
imp 7770 89
imp 7760 7771
imp 7772 89
imp 7709 2234
* 2027 1747
+ 7775 1
= 7776 1934
imp 7777 89
imp 7718 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 7714 7783
imp 7784 89
imp 7774 7785
imp 7786 89
imp 7709 1615
* 2027 511
+ 7789 1
= 7790 1817
imp 7791 89
imp 7718 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 7714 7797
imp 7798 89
imp 7788 7799
imp 7800 89
imp 7709 2264
* 2027 400
+ 7803 1
= 7804 1946
imp 7805 89
imp 7718 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 7714 7811
imp 7812 89
imp 7802 7813
imp 7814 89
= 395 2051
imp 1616 7816
= 2287 4433
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 2286 7822
imp 7823 89
imp 1622 7824
imp 7825 89
imp 7817 7826
imp 7827 89
= 252 2060
imp 1616 7829
= 2306 2191
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
imp 2305 7835
imp 7836 89
imp 1622 7837
imp 7838 89
imp 7830 7839
imp 7840 89
= 127 2238
imp 1616 7842
= 2324 2089
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
imp 2323 7848
imp 7849 89
imp 1622 7850
imp 7851 89
imp 7843 7852
imp 7853 89
= 112 2127
imp 1616 7855
= 2342 2130
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
imp 2341 7861
imp 7862 89
imp 1622 7863
imp 7864 89
imp 7856 7865
imp 7866 89
imp 7867 2394
imp 7854 7868
imp 7841 7869
imp 7828 7870
imp 7815 7871
imp 7801 7872
imp 7787 7873
imp 7773 7874
imp 7759 7875
imp 7745 7876
imp 7731 7877
imp 7708 7878
imp 7683 7879
imp 7632 7880
imp 7621 7881
imp 7257 7882
imp 7599 7883
all 7884
all 7885
all 7886
all 7887
all 7888
all 7889
all 7890
all 7891
all 7892
v n42
= 1786 7894
imp 7895 89
imp 1784 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 1780 7901
imp 7902 89
imp 1776 7903
imp 7904 89
= 1816 6868
imp 7906 89
imp 1784 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
imp 1780 7912
imp 7913 89
imp 1814 7914
imp 7915 89
imp 7916 1910
imp 7610 7917
imp 7905 7918
imp 1775 7919
all 7920
all 7921
all 7922
all 7923
all 7924
all 7925
all 7926
all 7927
= 1801 7894
imp 7929 89
imp 1784 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 1780 7935
imp 7936 89
imp 1799 7937
imp 7938 89
imp 7939 7246
imp 7234 7940
imp 1775 7941
all 7942
all 7943
all 7944
all 7945
all 7946
all 7947
all 7948
all 7949
imp 7268 6891
imp 6879 7951
imp 1775 7952
all 7953
all 7954
all 7955
all 7956
all 7957
all 7958
all 7959
all 7960
= 169 5095
imp 7962 89
all 7963
imp 7964 89
imp 7965 1741
all 7966
all 7967
s 4365
* 7969 5
s 7970
= 2059 7971
imp 7972 89
all 7973
imp 7974 89
* 1 7971
+ 7976 252
= 17 7977
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
imp 7975 7982
imp 7983 89
imp 7984 89
imp 7968 7985
imp 7986 89
imp 7987 89
imp 232 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
= 1361 1787
imp 7997 89
imp 1360 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 499 8003
imp 8004 89
imp 506 8005
imp 8006 89
imp 8007 2114
imp 7996 8008
all 8009
all 8010
all 8011
+ 6576 1
= 8013 6945
imp 8014 89
all 8015
imp 8016 89
+ 6950 1817
= 17 8018
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 8017 8023
imp 8024 89
imp 8025 89
imp 6942 8026
imp 8027 89
imp 8028 89
imp 232 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
= 2027 0
imp 8038 7709
= 304 1992
imp 8040 89
all 8041
imp 8042 89
= 7 1946
imp 8044 89
all 8045
imp 8046 89
* 1992 2027
+ 8048 1
= 8049 5095
imp 8050 89
imp 8047 8051
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
imp 8043 8056
imp 8057 89
imp 8039 8058
imp 8059 89
imp 8038 7012
* 1992 2051
+ 8062 1
= 8063 4766
imp 8064 89
imp 8047 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 8043 8070
imp 8071 89
imp 8061 8072
imp 8073 89
imp 8038 6281
* 1992 2060
+ 8076 1
= 8077 4365
imp 8078 89
imp 8047 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8043 8084
imp 8085 89
imp 8075 8086
imp 8087 89
imp 8038 2219
* 1992 2203
+ 8090 1
= 8091 1787
imp 8092 89
imp 8047 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 8043 8098
imp 8099 89
imp 8089 8100
imp 8101 89
imp 8038 2234
* 1992 1747
+ 8104 1
= 8105 1802
imp 8106 89
imp 8047 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
imp 8043 8112
imp 8113 89
imp 8103 8114
imp 8115 89
imp 8038 1615
* 1992 511
+ 8118 1
= 8119 1934
imp 8120 89
imp 8047 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
imp 8043 8126
imp 8127 89
imp 8117 8128
imp 8129 89
imp 8038 2264
* 1992 400
+ 8132 1
= 8133 1817
imp 8134 89
imp 8047 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
imp 8043 8140
imp 8141 89
imp 8131 8142
imp 8143 89
= 395 4433
imp 1616 8145
= 2287 2027
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 2286 8151
imp 8152 89
imp 1622 8153
imp 8154 89
imp 8146 8155
imp 8156 89
= 252 2191
imp 1616 8158
= 2306 2051
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
imp 2305 8164
imp 8165 89
imp 1622 8166
imp 8167 89
imp 8159 8168
imp 8169 89
= 127 2089
imp 1616 8171
= 2324 2060
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
imp 2323 8177
imp 8178 89
imp 1622 8179
imp 8180 89
imp 8172 8181
imp 8182 89
imp 8183 2395
imp 8170 8184
imp 8157 8185
imp 8144 8186
imp 8130 8187
imp 8116 8188
imp 8102 8189
imp 8088 8190
imp 8074 8191
imp 8060 8192
imp 8037 8193
imp 8012 8194
imp 7961 8195
imp 7950 8196
imp 7599 8197
imp 7928 8198
all 8199
all 8200
all 8201
all 8202
all 8203
all 8204
all 8205
all 8206
all 8207
all 8208
v n43
= 1786 8210
imp 8211 89
imp 1784 8212
imp 8213 89
imp 8214 89
all 8215
imp 8216 89
imp 1780 8217
imp 8218 89
imp 1776 8219
imp 8220 89
= 1816 7223
imp 8222 89
imp 1784 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 1780 8228
imp 8229 89
imp 1814 8230
imp 8231 89
imp 8232 1910
imp 7939 8233
imp 8221 8234
imp 1775 8235
all 8236
all 8237
all 8238
all 8239
all 8240
all 8241
all 8242
all 8243
= 1801 8210
imp 8245 89
imp 1784 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 1780 8251
imp 8252 89
imp 1799 8253
imp 8254 89
imp 8255 7588
imp 7576 8256
imp 1775 8257
all 8258
all 8259
all 8260
all 8261
all 8262
all 8263
all 8264
all 8265
imp 7610 7246
imp 7234 8267
imp 1775 8268
all 8269
all 8270
all 8271
all 8272
all 8273
all 8274
all 8275
all 8276
= 169 5441
imp 8278 89
all 8279
imp 8280 89
imp 8281 1741
all 8282
all 8283
s 4766
* 8285 5
s 8286
= 2059 8287
imp 8288 89
all 8289
imp 8290 89
* 1 8287
+ 8292 252
= 17 8293
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
imp 8291 8298
imp 8299 89
imp 8300 89
imp 8284 8301
imp 8302 89
imp 8303 89
imp 232 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
= 1361 4365
imp 8313 89
imp 1360 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 499 8319
imp 8320 89
imp 506 8321
imp 8322 89
imp 8323 2114
imp 8312 8324
all 8325
all 8326
all 8327
+ 6943 1
= 8329 7300
imp 8330 89
all 8331
imp 8332 89
+ 7305 1934
= 17 8334
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
imp 8333 8339
imp 8340 89
imp 8341 89
imp 7297 8342
imp 8343 89
imp 8344 89
imp 232 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
= 1992 0
imp 8354 8038
= 304 1946
imp 8356 89
all 8357
imp 8358 89
= 7 1817
imp 8360 89
all 8361
imp 8362 89
* 1946 1992
+ 8364 1
= 8365 5441
imp 8366 89
imp 8363 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 8359 8372
imp 8373 89
imp 8355 8374
imp 8375 89
imp 8354 7367
* 1946 4433
+ 8378 1
= 8379 5095
imp 8380 89
imp 8363 8381
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
imp 8359 8386
imp 8387 89
imp 8377 8388
imp 8389 89
imp 8354 2204
* 1946 1721
+ 8392 1
= 8393 4766
imp 8394 89
imp 8363 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8359 8400
imp 8401 89
imp 8391 8402
imp 8403 89
imp 8354 2219
* 1946 2203
+ 8406 1
= 8407 4365
imp 8408 89
imp 8363 8409
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
imp 8359 8414
imp 8415 89
imp 8405 8416
imp 8417 89
imp 8354 2234
* 1946 1747
+ 8420 1
= 8421 1787
imp 8422 89
imp 8363 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 8359 8428
imp 8429 89
imp 8419 8430
imp 8431 89
imp 8354 1615
* 1946 511
+ 8434 1
= 8435 1802
imp 8436 89
imp 8363 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 8359 8442
imp 8443 89
imp 8433 8444
imp 8445 89
imp 8354 2264
* 1946 400
+ 8448 1
= 8449 1934
imp 8450 89
imp 8363 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
imp 8359 8456
imp 8457 89
imp 8447 8458
imp 8459 89
= 395 2027
imp 1616 8461
= 2287 1992
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
imp 2286 8467
imp 8468 89
imp 1622 8469
imp 8470 89
imp 8462 8471
imp 8472 89
= 252 2051
imp 1616 8474
= 2306 4433
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
imp 2305 8480
imp 8481 89
imp 1622 8482
imp 8483 89
imp 8475 8484
imp 8485 89
imp 8486 2396
imp 8473 8487
imp 8460 8488
imp 8446 8489
imp 8432 8490
imp 8418 8491
imp 8404 8492
imp 8390 8493
imp 8376 8494
imp 8353 8495
imp 8328 8496
imp 8277 8497
imp 8266 8498
imp 7928 8499
imp 8244 8500
all 8501
all 8502
all 8503
all 8504
all 8505
all 8506
all 8507
all 8508
all 8509
all 8510
all 8511
v n44
= 1786 8513
imp 8514 89
imp 1784 8515
imp 8516 89
imp 8517 89
all 8518
imp 8519 89
imp 1780 8520
imp 8521 89
imp 1776 8522
imp 8523 89
= 1816 7565
imp 8525 89
imp 1784 8526
imp 8527 89
imp 8528 89
all 8529
imp 8530 89
imp 1780 8531
imp 8532 89
imp 1814 8533
imp 8534 89
imp 8535 1910
imp 8255 8536
imp 8524 8537
imp 1775 8538
all 8539
all 8540
all 8541
all 8542
all 8543
all 8544
all 8545
all 8546
= 1801 8513
imp 8548 89
imp 1784 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 1780 8554
imp 8555 89
imp 1799 8556
imp 8557 89
imp 8558 7917
imp 7905 8559
imp 1775 8560
all 8561
all 8562
all 8563
all 8564
all 8565
all 8566
all 8567
all 8568
imp 7939 7588
imp 7576 8570
imp 1775 8571
all 8572
all 8573
all 8574
all 8575
all 8576
all 8577
all 8578
all 8579
= 169 5784
imp 8581 89
all 8582
imp 8583 89
imp 8584 1741
all 8585
all 8586
s 5095
* 8588 5
s 8589
= 2059 8590
imp 8591 89
all 8592
imp 8593 89
* 1 8590
+ 8595 252
= 17 8596
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
imp 8594 8601
imp 8602 89
imp 8603 89
imp 8587 8604
imp 8605 89
imp 8606 89
imp 232 8607
imp 8608 89
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
all 8613
imp 8614 89
= 1361 4766
imp 8616 89
imp 1360 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 499 8622
imp 8623 89
imp 506 8624
imp 8625 89
imp 8626 2114
imp 8615 8627
all 8628
all 8629
all 8630
+ 7298 1
= 8632 7642
imp 8633 89
all 8634
imp 8635 89
+ 7647 1802
= 17 8637
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
imp 8636 8642
imp 8643 89
imp 8644 89
imp 7639 8645
imp 8646 89
imp 8647 89
imp 232 8648
imp 8649 89
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
= 1946 0
imp 8657 8354
= 304 1817
imp 8659 89
all 8660
imp 8661 89
= 7 1934
imp 8663 89
all 8664
imp 8665 89
* 1817 1946
+ 8667 1
= 8668 5784
imp 8669 89
imp 8666 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 8662 8675
imp 8676 89
imp 8658 8677
imp 8678 89
imp 8657 2187
* 1817 2161
+ 8681 1
= 8682 5441
imp 8683 89
imp 8666 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
imp 8662 8689
imp 8690 89
imp 8680 8691
imp 8692 89
imp 8657 2204
* 1817 1721
+ 8695 1
= 8696 5095
imp 8697 89
imp 8666 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 8662 8703
imp 8704 89
imp 8694 8705
imp 8706 89
imp 8657 2219
* 1817 2203
+ 8709 1
= 8710 4766
imp 8711 89
imp 8666 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 8662 8717
imp 8718 89
imp 8708 8719
imp 8720 89
imp 8657 2234
* 1817 1747
+ 8723 1
= 8724 4365
imp 8725 89
imp 8666 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 8662 8731
imp 8732 89
imp 8722 8733
imp 8734 89
imp 8657 1615
* 1817 511
+ 8737 1
= 8738 1787
imp 8739 89
imp 8666 8740
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
imp 8662 8745
imp 8746 89
imp 8736 8747
imp 8748 89
imp 8657 2264
* 1817 400
+ 8751 1
= 8752 1802
imp 8753 89
imp 8666 8754
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
imp 8662 8759
imp 8760 89
imp 8750 8761
imp 8762 89
= 395 1992
imp 1616 8764
= 2287 1946
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
imp 2286 8770
imp 8771 89
imp 1622 8772
imp 8773 89
imp 8765 8774
imp 8775 89
imp 8776 2397
imp 8763 8777
imp 8749 8778
imp 8735 8779
imp 8721 8780
imp 8707 8781
imp 8693 8782
imp 8679 8783
imp 8656 8784
imp 8631 8785
imp 8580 8786
imp 8569 8787
imp 8244 8788
imp 8547 8789
all 8790
all 8791
all 8792
all 8793
all 8794
all 8795
all 8796
all 8797
all 8798
all 8799
all 8800
all 8801
v n45
= 1786 8803
imp 8804 89
imp 1784 8805
imp 8806 89
imp 8807 89
all 8808
imp 8809 89
imp 1780 8810
imp 8811 89
imp 1776 8812
imp 8813 89
= 1816 7894
imp 8815 89
imp 1784 8816
imp 8817 89
imp 8818 89
all 8819
imp 8820 89
imp 1780 8821
imp 8822 89
imp 1814 8823
imp 8824 89
imp 8825 1910
imp 8558 8826
imp 8814 8827
imp 1775 8828
all 8829
all 8830
all 8831
all 8832
all 8833
all 8834
all 8835
all 8836
= 1801 8803
imp 8838 89
imp 1784 8839
imp 8840 89
imp 8841 89
all 8842
imp 8843 89
imp 1780 8844
imp 8845 89
imp 1799 8846
imp 8847 89
imp 8848 8233
imp 8221 8849
imp 1775 8850
all 8851
all 8852
all 8853
all 8854
all 8855
all 8856
all 8857
all 8858
imp 8255 7917
imp 7905 8860
imp 1775 8861
all 8862
all 8863
all 8864
all 8865
all 8866
all 8867
all 8868
all 8869
= 169 6137
imp 8871 89
all 8872
imp 8873 89
imp 8874 1741
all 8875
all 8876
s 5441
* 8878 5
s 8879
= 2059 8880
imp 8881 89
all 8882
imp 8883 89
* 1 8880
+ 8885 252
= 17 8886
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
imp 8884 8891
imp 8892 89
imp 8893 89
imp 8877 8894
imp 8895 89
imp 8896 89
imp 232 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
all 8903
imp 8904 89
= 1361 5095
imp 8906 89
imp 1360 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 499 8912
imp 8913 89
imp 506 8914
imp 8915 89
imp 8916 2114
imp 8905 8917
all 8918
all 8919
all 8920
+ 7640 1
= 8922 7971
imp 8923 89
all 8924
imp 8925 89
+ 7976 1787
= 17 8927
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
imp 8926 8932
imp 8933 89
imp 8934 89
imp 7968 8935
imp 8936 89
imp 8937 89
imp 232 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
all 8944
imp 8945 89
= 1817 0
imp 8947 2162
= 304 1934
imp 8949 89
all 8950
imp 8951 89
= 7 1802
imp 8953 89
all 8954
imp 8955 89
* 1934 2159
+ 8957 1
= 8958 6137
imp 8959 89
imp 8956 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 8952 8965
imp 8966 89
imp 8948 8967
imp 8968 89
imp 8947 2187
* 1934 2161
+ 8971 1
= 8972 5784
imp 8973 89
imp 8956 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8952 8979
imp 8980 89
imp 8970 8981
imp 8982 89
imp 8947 2204
* 1934 1721
+ 8985 1
= 8986 5441
imp 8987 89
imp 8956 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 8952 8993
imp 8994 89
imp 8984 8995
imp 8996 89
imp 8947 2219
* 1934 2203
+ 8999 1
= 9000 5095
imp 9001 89
imp 8956 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 8952 9007
imp 9008 89
imp 8998 9009
imp 9010 89
imp 8947 2234
* 1934 1747
+ 9013 1
= 9014 4766
imp 9015 89
imp 8956 9016
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
imp 8952 9021
imp 9022 89
imp 9012 9023
imp 9024 89
imp 8947 1615
* 1934 511
+ 9027 1
= 9028 4365
imp 9029 89
imp 8956 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 8952 9035
imp 9036 89
imp 9026 9037
imp 9038 89
imp 8947 2264
* 1934 400
+ 9041 1
= 9042 1787
imp 9043 89
imp 8956 9044
imp 9045 89
imp 9046 89
all 9047
imp 9048 89
imp 8952 9049
imp 9050 89
imp 9040 9051
imp 9052 89
imp 9053 2398
imp 9039 9054
imp 9025 9055
imp 9011 9056
imp 8997 9057
imp 8983 9058
imp 8969 9059
imp 8946 9060
imp 8921 9061
imp 8870 9062
imp 8859 9063
imp 8547 9064
imp 8837 9065
all 9066
all 9067
all 9068
all 9069
all 9070
all 9071
all 9072
all 9073
all 9074
all 9075
all 9076
all 9077
all 9078
v n46
= 1786 9080
imp 9081 89
imp 1784 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 1780 9087
imp 9088 89
imp 1776 9089
imp 9090 89
= 1816 8210
imp 9092 89
imp 1784 9093
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
imp 1780 9098
imp 9099 89
imp 1814 9100
imp 9101 89
imp 9102 1910
imp 8848 9103
imp 9091 9104
imp 1775 9105
all 9106
all 9107
all 9108
all 9109
all 9110
all 9111
all 9112
all 9113
= 1801 9080
imp 9115 89
imp 1784 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 1780 9121
imp 9122 89
imp 1799 9123
imp 9124 89
imp 9125 8536
imp 8524 9126
imp 1775 9127
all 9128
all 9129
all 9130
all 9131
all 9132
all 9133
all 9134
all 9135
imp 8558 8233
imp 8221 9137
imp 1775 9138
all 9139
all 9140
all 9141
all 9142
all 9143
all 9144
all 9145
all 9146
= 169 6501
imp 9148 89
all 9149
imp 9150 89
imp 9151 1741
all 9152
all 9153
s 5784
* 9155 5
s 9156
= 2059 9157
imp 9158 89
all 9159
imp 9160 89
* 1 9157
+ 9162 252
= 17 9163
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
imp 9161 9168
imp 9169 89
imp 9170 89
imp 9154 9171
imp 9172 89
imp 9173 89
imp 232 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
= 1361 5441
imp 9183 89
imp 1360 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
imp 499 9189
imp 9190 89
imp 506 9191
imp 9192 89
imp 9193 2114
imp 9182 9194
all 9195
all 9196
all 9197
= 2129 8287
imp 9199 89
all 9200
imp 9201 89
+ 8292 2127
= 17 9203
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
imp 9202 9208
imp 9209 89
imp 9210 89
imp 8284 9211
imp 9212 89
imp 9213 89
imp 232 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
all 9220
imp 9221 89
= 2175 6501
imp 9223 89
imp 2173 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 2168 9229
imp 9230 89
imp 2163 9231
imp 9232 89
= 2190 6137
imp 9234 89
imp 2173 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 2168 9240
imp 9241 89
imp 2188 9242
imp 9243 89
= 2207 5784
imp 9245 89
imp 2173 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 2168 9251
imp 9252 89
imp 2205 9253
imp 9254 89
= 2222 5441
imp 9256 89
imp 2173 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 2168 9262
imp 9263 89
imp 2220 9264
imp 9265 89
= 2237 5095
imp 9267 89
imp 2173 9268
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
imp 2168 9273
imp 9274 89
imp 2235 9275
imp 9276 89
= 2252 4766
imp 9278 89
imp 2173 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 2168 9284
imp 9285 89
imp 2250 9286
imp 9287 89
= 2267 4365
imp 9289 89
imp 2173 9290
imp 9291 89
imp 9292 89
all 9293
imp 9294 89
imp 2168 9295
imp 9296 89
imp 2265 9297
imp 9298 89
imp 9299 2398
imp 9288 9300
imp 9277 9301
imp 9266 9302
imp 9255 9303
imp 9244 9304
imp 9233 9305
imp 9222 9306
imp 9198 9307
imp 9147 9308
imp 9136 9309
imp 8837 9310
imp 9114 9311
all 9312
all 9313
all 9314
all 9315
all 9316
all 9317
all 9318
all 9319
all 9320
all 9321
all 9322
all 9323
all 9324
all 9325
v n47
= 1786 9327
imp 9328 89
imp 1784 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
imp 1780 9334
imp 9335 89
imp 1776 9336
imp 9337 89
= 1816 8513
imp 9339 89
imp 1784 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
imp 1780 9345
imp 9346 89
imp 1814 9347
imp 9348 89
imp 9349 1910
imp 9125 9350
imp 9338 9351
imp 1775 9352
all 9353
all 9354
all 9355
all 9356
all 9357
all 9358
all 9359
all 9360
= 1801 9327
imp 9362 89
imp 1784 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 1780 9368
imp 9369 89
imp 1799 9370
imp 9371 89
imp 9372 8826
imp 8814 9373
imp 1775 9374
all 9375
all 9376
all 9377
all 9378
all 9379
all 9380
all 9381
all 9382
imp 8848 8536
imp 8524 9384
imp 1775 9385
all 9386
all 9387
all 9388
all 9389
all 9390
all 9391
all 9392
all 9393
= 1361 5784
imp 9395 89
imp 1360 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 499 9401
imp 9402 89
imp 506 9403
imp 9404 89
imp 9405 2114
imp 2088 9406
all 9407
all 9408
all 9409
= 2175 6868
imp 9411 89
imp 2173 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 2168 9417
imp 9418 89
imp 2163 9419
imp 9420 89
= 2190 6501
imp 9422 89
imp 2173 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 2168 9428
imp 9429 89
imp 2188 9430
imp 9431 89
= 2207 6137
imp 9433 89
imp 2173 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 2168 9439
imp 9440 89
imp 2205 9441
imp 9442 89
= 2222 5784
imp 9444 89
imp 2173 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
imp 2168 9450
imp 9451 89
imp 2220 9452
imp 9453 89
= 2237 5441
imp 9455 89
imp 2173 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 2168 9461
imp 9462 89
imp 2235 9463
imp 9464 89
= 2252 5095
imp 9466 89
imp 2173 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
imp 2168 9472
imp 9473 89
imp 2250 9474
imp 9475 89
= 2267 4766
imp 9477 89
imp 2173 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 2168 9483
imp 9484 89
imp 2265 9485
imp 9486 89
imp 9487 2398
imp 9476 9488
imp 9465 9489
imp 9454 9490
imp 9443 9491
imp 9432 9492
imp 9421 9493
imp 2158 9494
imp 9410 9495
imp 9394 9496
imp 9383 9497
imp 9114 9498
imp 9361 9499
all 9500
all 9501
all 9502
all 9503
all 9504
all 9505
all 9506
all 9507
all 9508
all 9509
all 9510
all 9511
all 9512
all 9513
all 9514
v n48
= 1786 9516
imp 9517 89
imp 1784 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 1780 9523
imp 9524 89
imp 1776 9525
imp 9526 89
= 1816 8803
imp 9528 89
imp 1784 9529
imp 9530 89
imp 9531 89
all 9532
imp 9533 89
imp 1780 9534
imp 9535 89
imp 1814 9536
imp 9537 89
imp 9538 1910
imp 9372 9539
imp 9527 9540
imp 1775 9541
all 9542
all 9543
all 9544
all 9545
all 9546
all 9547
all 9548
all 9549
= 1801 9516
imp 9551 89
imp 1784 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
imp 1780 9557
imp 9558 89
imp 1799 9559
imp 9560 89
imp 9561 9103
imp 9091 9562
imp 1775 9563
all 9564
all 9565
all 9566
all 9567
all 9568
all 9569
all 9570
all 9571
imp 9125 2039
imp 8814 9573
imp 1775 9574
all 9575
all 9576
all 9577
all 9578
all 9579
all 9580
all 9581
all 9582
= 2175 7223
imp 9584 89
imp 2173 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 2168 9590
imp 9591 89
imp 2163 9592
imp 9593 89
= 2190 6868
imp 9595 89
imp 2173 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
imp 2168 9601
imp 9602 89
imp 2188 9603
imp 9604 89
= 2207 6501
imp 9606 89
imp 2173 9607
imp 9608 89
imp 9609 89
all 9610
imp 9611 89
imp 2168 9612
imp 9613 89
imp 2205 9614
imp 9615 89
= 2222 6137
imp 9617 89
imp 2173 9618
imp 9619 89
imp 9620 89
all 9621
imp 9622 89
imp 2168 9623
imp 9624 89
imp 2220 9625
imp 9626 89
= 2237 5784
imp 9628 89
imp 2173 9629
imp 9630 89
imp 9631 89
all 9632
imp 9633 89
imp 2168 9634
imp 9635 89
imp 2235 9636
imp 9637 89
= 2252 5441
imp 9639 89
imp 2173 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 2168 9645
imp 9646 89
imp 2250 9647
imp 9648 89
imp 9649 2399
imp 9638 9650
imp 9627 9651
imp 9616 9652
imp 9605 9653
imp 9594 9654
imp 2158 9655
imp 2119 9656
imp 9583 9657
imp 9572 9658
imp 9361 9659
imp 9550 9660
all 9661
all 9662
all 9663
all 9664
all 9665
all 9666
all 9667
all 9668
all 9669
all 9670
all 9671
all 9672
all 9673
all 9674
all 9675
all 9676
v n49
= 1786 9678
imp 9679 89
imp 1784 9680
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
imp 1780 9685
imp 9686 89
imp 1776 9687
imp 9688 89
= 1816 9080
imp 9690 89
imp 1784 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 1780 9696
imp 9697 89
imp 1814 9698
imp 9699 89
imp 9700 1910
imp 9561 9701
imp 9689 9702
imp 1775 9703
all 9704
all 9705
all 9706
all 9707
all 9708
all 9709
all 9710
all 9711
= 1801 9678
imp 9713 89
imp 1784 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
imp 1780 9719
imp 9720 89
imp 1799 9721
imp 9722 89
imp 9723 2004
imp 9338 9724
imp 1775 9725
all 9726
all 9727
all 9728
all 9729
all 9730
all 9731
all 9732
all 9733
imp 9372 2039
imp 9091 9735
imp 1775 9736
all 9737
all 9738
all 9739
all 9740
all 9741
all 9742
all 9743
all 9744
= 2175 7565
imp 9746 89
imp 2173 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
imp 2168 9752
imp 9753 89
imp 2163 9754
imp 9755 89
= 2190 7223
imp 9757 89
imp 2173 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 2168 9763
imp 9764 89
imp 2188 9765
imp 9766 89
= 2207 6868
imp 9768 89
imp 2173 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 2168 9774
imp 9775 89
imp 2205 9776
imp 9777 89
= 2222 6501
imp 9779 89
imp 2173 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
imp 2168 9785
imp 9786 89
imp 2220 9787
imp 9788 89
= 2237 6137
imp 9790 89
imp 2173 9791
imp 9792 89
imp 9793 89
all 9794
imp 9795 89
imp 2168 9796
imp 9797 89
imp 2235 9798
imp 9799 89
imp 9800 2400
imp 9789 9801
imp 9778 9802
imp 9767 9803
imp 9756 9804
imp 2158 9805
imp 2119 9806
imp 9745 9807
imp 9734 9808
imp 9550 9809
imp 9712 9810
all 9811
all 9812
all 9813
all 9814
all 9815
all 9816
all 9817
all 9818
all 9819
all 9820
all 9821
all 9822
all 9823
all 9824
all 9825
all 9826
all 9827
v n50
= 1786 9829
imp 9830 89
imp 1784 9831
imp 9832 89
imp 9833 89
all 9834
imp 9835 89
imp 1780 9836
imp 9837 89
imp 1776 9838
imp 9839 89
= 1816 9327
imp 9841 89
imp 1784 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 1780 9847
imp 9848 89
imp 1814 9849
imp 9850 89
imp 9851 1910
imp 9723 9852
imp 9840 9853
imp 1775 9854
all 9855
all 9856
all 9857
all 9858
all 9859
all 9860
all 9861
all 9862
imp 9561 1958
imp 9689 9864
imp 1775 9865
all 9866
all 9867
all 9868
all 9869
all 9870
all 9871
all 9872
all 9873
= 1801 9829
imp 9875 89
imp 1784 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
imp 1780 9881
imp 9882 89
imp 1799 9883
imp 9884 89
imp 9885 2004
imp 9527 9886
imp 1775 9887
all 9888
all 9889
all 9890
all 9891
all 9892
all 9893
all 9894
all 9895
imp 9561 2039
imp 9338 9897
imp 1775 9898
all 9899
all 9900
all 9901
all 9902
all 9903
all 9904
all 9905
all 9906
= 2175 7894
imp 9908 89
imp 2173 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
imp 2168 9914
imp 9915 89
imp 2163 9916
imp 9917 89
= 2190 7565
imp 9919 89
imp 2173 9920
imp 9921 89
imp 9922 89
all 9923
imp 9924 89
imp 2168 9925
imp 9926 89
imp 2188 9927
imp 9928 89
= 2207 7223
imp 9930 89
imp 2173 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
imp 2168 9936
imp 9937 89
imp 2205 9938
imp 9939 89
= 2222 6868
imp 9941 89
imp 2173 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 2168 9947
imp 9948 89
imp 2220 9949
imp 9950 89
imp 9951 2401
imp 9940 9952
imp 9929 9953
imp 9918 9954
imp 2158 9955
imp 2119 9956
imp 9907 9957
imp 9896 9958
imp 9874 9959
imp 9863 9960
all 9961
all 9962
all 9963
all 9964
all 9965
all 9966
all 9967
all 9968
all 9969
all 9970
all 9971
all 9972
all 9973
all 9974
all 9975
all 9976
all 9977
all 9978
v n51
= 1786 9980
imp 9981 89
imp 1784 9982
imp 9983 89
imp 9984 89
all 9985
imp 9986 89
imp 1780 9987
imp 9988 89
imp 1776 9989
imp 9990 89
imp 9885 1911
imp 9991 9992
imp 1775 9993
all 9994
all 9995
all 9996
all 9997
all 9998
all 9999
all 10000
all 10001
imp 9723 1958
imp 9840 10003
imp 1775 10004
all 10005
all 10006
all 10007
all 10008
all 10009
all 10010
all 10011
all 10012
= 1801 9980
imp 10014 89
imp 1784 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
imp 1780 10020
imp 10021 89
imp 1799 10022
imp 10023 89
imp 10024 2004
imp 9689 10025
imp 1775 10026
all 10027
all 10028
all 10029
all 10030
all 10031
all 10032
all 10033
all 10034
imp 9723 2039
imp 2026 10036
imp 1775 10037
all 10038
all 10039
all 10040
all 10041
all 10042
all 10043
all 10044
all 10045
= 2175 8210
imp 10047 89
imp 2173 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 2168 10053
imp 10054 89
imp 2163 10055
imp 10056 89
= 2190 7894
imp 10058 89
imp 2173 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 2168 10064
imp 10065 89
imp 2188 10066
imp 10067 89
= 2207 7565
imp 10069 89
imp 2173 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
imp 2168 10075
imp 10076 89
imp 2205 10077
imp 10078 89
imp 10079 2402
imp 10068 10080
imp 10057 10081
imp 2158 10082
imp 2119 10083
imp 10046 10084
imp 10035 10085
imp 10013 10086
imp 10002 10087
all 10088
all 10089
all 10090
all 10091
all 10092
all 10093
all 10094
all 10095
all 10096
all 10097
all 10098
all 10099
all 10100
all 10101
all 10102
all 10103
all 10104
all 10105
all 10106
v n52
= 1786 10108
imp 10109 89
imp 1784 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
imp 1780 10115
imp 10116 89
imp 1776 10117
imp 10118 89
imp 10024 1911
imp 10119 10120
imp 1775 10121
all 10122
all 10123
all 10124
all 10125
all 10126
all 10127
all 10128
all 10129
imp 9991 1959
imp 1775 10131
all 10132
all 10133
all 10134
all 10135
all 10136
all 10137
all 10138
all 10139
= 1801 10108
imp 10141 89
imp 1784 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
imp 1780 10147
imp 10148 89
imp 1799 10149
imp 10150 89
imp 10151 2004
imp 1980 10152
imp 1775 10153
all 10154
all 10155
all 10156
all 10157
all 10158
all 10159
all 10160
all 10161
= 2175 8513
imp 10163 89
imp 2173 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
imp 2168 10169
imp 10170 89
imp 2163 10171
imp 10172 89
= 2190 8210
imp 10174 89
imp 2173 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
imp 2168 10180
imp 10181 89
imp 2188 10182
imp 10183 89
imp 10184 2403
imp 10173 10185
imp 2158 10186
imp 2119 10187
imp 2050 10188
imp 10162 10189
imp 10140 10190
imp 10130 10191
all 10192
all 10193
all 10194
all 10195
all 10196
all 10197
all 10198
all 10199
all 10200
all 10201
all 10202
all 10203
all 10204
all 10205
all 10206
all 10207
all 10208
all 10209
all 10210
all 10211
v n53
= 1786 10213
imp 10214 89
imp 1784 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
imp 1780 10220
imp 10221 89
imp 1776 10222
imp 10223 89
imp 10224 1912
imp 1775 10225
all 10226
all 10227
all 10228
all 10229
all 10230
all 10231
all 10232
all 10233
= 1801 10213
imp 10235 89
imp 1784 10236
imp 10237 89
imp 10238 89
all 10239
imp 10240 89
imp 1780 10241
imp 10242 89
imp 1799 10243
imp 10244 89
imp 10245 2004
imp 1980 10246
imp 1775 10247
all 10248
all 10249
all 10250
all 10251
all 10252
all 10253
all 10254
all 10255
= 2175 8803
imp 10257 89
imp 2173 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
imp 2168 10263
imp 10264 89
imp 2163 10265
imp 10266 89
imp 10267 2404
imp 2158 10268
imp 2119 10269
imp 2050 10270
imp 10256 10271
imp 1969 10272
imp 10234 10273
all 10274
all 10275
all 10276
all 10277
all 10278
all 10279
all 10280
all 10281
all 10282
all 10283
all 10284
all 10285
all 10286
all 10287
all 10288
all 10289
all 10290
all 10291
all 10292
all 10293
all 10294
spec 2433 2191 3917
spec 10295 2060 10296
spec 10212 2089 10297
spec 10107 2238 10298
spec 9979 2130 10299
spec 9828 2127 10300
spec 9677 2169 10301
spec 9515 2164 10302
spec 9326 2159 10303
spec 9079 2161 10304
spec 8802 2203 10305
spec 8512 511 10306
spec 8209 309 10307
spec 7893 252 10308
spec 7564 112 10309
spec 7222 5 10310
spec 6867 1721 10311
spec 6500 1747 10312
spec 6136 400 10313
spec 5783 395 10314
spec 5440 127 10315
spec 5094 17 10316
spec 4765 1 10317
mp 1922 10318 3917
mp 1969 10319 3917
mp 2015 10320 3917
mp 2050 10321 3917
imp 2792 4521
= 330 4495
imp 10324 89
all 10325
imp 10326 89
+ 4500 112
= 17 10328
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
imp 10327 10333
imp 10334 89
imp 10335 89
imp 4491 10336
imp 10337 89
imp 10338 89
imp 232 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
= 8 2130
imp 10348 89
all 10349
imp 10350 89
= 4492 1726
imp 10352 89
all 10353
imp 10354 89
imp 10355 89
imp 10351 10356
imp 10357 89
imp 10358 89
imp 10347 10359
imp 10360 89
imp 10361 89
all 10362
imp 10363 89
imp 4926 10364
imp 2797 10365
imp 10366 89
imp 4922 10367
imp 10368 89
imp 10369 89
imp 10323 10370
imp 10371 89
imp 4921 89
imp 5239 89
imp 5239 191
= 8 2238
imp 10376 89
all 10377
imp 10378 89
= 4892 1726
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
imp 10379 10384
imp 10385 89
imp 10386 89
imp 2811 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
imp 5244 10392
imp 2797 10393
imp 10394 89
imp 10375 10395
imp 10396 89
imp 10397 89
imp 2793 10398
imp 10399 89
imp 2859 4480
all 10401
all 10402
all 10403
imp 10400 10404
imp 10374 10405
spec 2878 2169 3917
spec 10406 2164 10407
mp 10373 10408 3917
mp 10372 10409 3917
mp 2119 10322 10410
mp 2158 10411 3917
mp 2186 10412 3917
mp 4364 10413 3917
mp 4353 10414 3917
mp 4342 10415 3917
mp 4331 10416 3917
mp 4317 10417 3917
mp 4303 10418 3917
mp 4289 10419 3917
mp 4269 10420 3917
mp 4249 10421 3917
mp 4231 10422 3917
mp 4218 10423 3917
mp 4205 10424 3917
mp 2113 10425 3917
= 4892 2051
imp 10427 89
all 10428
imp 10429 89
= 2129 5
imp 10431 89
all 10432
imp 10433 89
= 2988 1992
imp 10435 89
imp 2986 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 2982 10441
imp 10442 89
imp 2978 10443
imp 10444 89
imp 7678 3228
imp 3288 10446
imp 3191 10447
imp 10445 10448
imp 3264 10449
all 10450
all 10451
all 10452
all 10453
all 10454
all 10455
imp 10434 10456
all 10457
imp 2088 6251
all 10459
all 10460
all 10461
imp 4879 3357
imp 2088 10463
all 10464
all 10465
all 10466
imp 5208 3357
imp 2859 10468
all 10469
all 10470
all 10471
imp 2859 6615
all 10473
all 10474
all 10475
= 2988 1946
imp 10477 89
imp 2986 10478
imp 10479 89
imp 10480 89
all 10481
imp 10482 89
imp 2982 10483
imp 10484 89
imp 2978 10485
imp 10486 89
imp 8007 3228
imp 3288 10488
imp 3191 10489
imp 10487 10490
imp 3264 10491
all 10492
all 10493
all 10494
all 10495
all 10496
all 10497
imp 186 10498
all 10499
= 5214 4433
imp 10501 89
all 10502
imp 10503 89
imp 10500 10504
imp 10476 10505
imp 10472 10506
imp 5554 3357
imp 2859 10508
all 10509
all 10510
all 10511
= 2988 1817
imp 10513 89
imp 2986 10514
imp 10515 89
imp 10516 89
all 10517
imp 10518 89
imp 2982 10519
imp 10520 89
imp 2978 10521
imp 10522 89
imp 10523 3435
imp 3264 10524
all 10525
all 10526
all 10527
all 10528
all 10529
all 10530
imp 186 10531
all 10532
= 5560 17
imp 10534 89
all 10535
imp 10536 89
imp 10533 10537
imp 2875 10538
imp 10512 10539
all 10540
spec 3450 2130 3917
spec 10541 2191 10542
spec 10507 2164 10543
= 252 1
imp 5208 3534
imp 4468 10546
all 10547
all 10548
all 10549
imp 10545 10550
imp 4717 10551
imp 4599 10552
imp 4520 10553
imp 5554 3534
imp 4868 10555
all 10556
all 10557
all 10558
imp 104 10559
imp 5735 10560
imp 4999 10561
imp 4920 10562
all 10563
imp 5239 505
* 2130 112
+ 10566 1
= 10567 2191
imp 10568 89
imp 5248 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
imp 5244 10574
imp 10575 89
imp 10565 10576
imp 10577 89
imp 5897 3534
imp 5197 10579
all 10580
all 10581
all 10582
imp 104 10583
imp 3509 10584
imp 10578 10585
imp 5238 10586
all 10587
all 10588
= 2301 4443
imp 10590 89
all 10591
imp 10592 89
+ 4448 395
= 17 10594
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
imp 10593 10599
imp 10600 89
imp 10601 89
imp 4440 10602
imp 10603 89
imp 10604 89
imp 232 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
= 3034 2051
imp 10614 89
imp 1561 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
imp 945 10620
imp 10621 89
imp 2608 10622
imp 10623 89
imp 6250 3534
imp 5543 10625
all 10626
all 10627
all 10628
imp 104 10629
imp 3509 10630
imp 10624 10631
imp 10613 10632
all 10633
all 10634
all 10635
= 3034 4433
imp 10637 89
imp 1561 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 945 10643
imp 10644 89
imp 2608 10645
imp 10646 89
imp 6614 3534
imp 3533 10648
all 10649
all 10650
all 10651
imp 104 10652
imp 3509 10653
imp 10647 10654
imp 3485 10655
all 10656
all 10657
all 10658
all 10659
spec 3548 2130 3917
spec 10660 2164 10661
spec 10636 2159 10662
spec 10589 252 10663
spec 10564 127 10664
spec 10554 0 10665
mp 2158 10666 3917
mp 4331 10667 3917
mp 4218 10668 3917
mp 1463 3917 3917
intro 10670
intro 10671
mp 4190 3917 10672
intro 10673
dne 10674
mp 1463 10669 10675
mp 10467 10544 10676
= 2161 1
imp 4468 10648
all 10679
all 10680
all 10681
imp 10678 10682
imp 4647 10683
imp 4543 10684
imp 4520 10685
= 5 2164
imp 1616 10687
= 1645 2169
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
imp 1644 10693
imp 10694 89
imp 1622 10695
imp 10696 89
imp 10688 10697
imp 10698 89
imp 6981 3534
imp 4868 10700
all 10701
all 10702
all 10703
imp 104 10704
imp 10699 10705
imp 4943 10706
imp 4920 10707
all 10708
= 10567 1992
imp 10710 89
imp 5248 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
imp 5244 10716
imp 10717 89
imp 10565 10718
imp 10719 89
imp 7336 3534
imp 5197 10721
all 10722
all 10723
all 10724
imp 104 10725
imp 3509 10726
imp 10720 10727
imp 5238 10728
all 10729
all 10730
= 3034 1946
imp 10732 89
imp 1561 10733
imp 10734 89
imp 10735 89
all 10736
imp 10737 89
imp 945 10738
imp 10739 89
imp 2608 10740
imp 10741 89
imp 7678 3534
imp 5543 10743
all 10744
all 10745
all 10746
imp 104 10747
imp 3509 10748
imp 10742 10749
imp 10613 10750
all 10751
all 10752
all 10753
= 3034 1817
imp 10755 89
imp 1561 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
imp 945 10761
imp 10762 89
imp 2608 10763
imp 10764 89
imp 8007 3534
imp 3533 10766
all 10767
all 10768
all 10769
imp 104 10770
imp 3509 10771
imp 10765 10772
imp 3485 10773
all 10774
all 10775
all 10776
all 10777
spec 3548 2191 3917
spec 10778 2164 10779
spec 10754 2159 10780
spec 10731 2161 10781
spec 10709 1721 10782
spec 10686 51 10783
mp 2158 10784 3917
mp 2186 10785 3917
mp 4289 10786 3917
mp 4189 3917 3917
intro 10788
intro 10789
mp 4190 3917 10790
intro 10791
dne 10792
mp 4189 10787 10793
mp 10462 10677 10794
imp 4479 3357
imp 2859 10796
all 10797
all 10798
all 10799
imp 2859 10463
all 10801
all 10802
all 10803
imp 10804 10498
imp 4833 10805
imp 4822 10806
imp 4399 10807
imp 4800 10808
imp 4410 3778
imp 1798 10810
imp 1775 10811
all 10812
all 10813
all 10814
all 10815
all 10816
all 10817
all 10818
all 10819
imp 8323 3228
imp 3288 10821
imp 3191 10822
imp 10523 10823
imp 3264 10824
all 10825
all 10826
all 10827
all 10828
all 10829
all 10830
imp 3362 10831
imp 10820 10832
imp 5151 10833
imp 4800 10834
imp 5129 10835
all 10836
imp 5486 3744
imp 4777 10838
imp 1775 10839
all 10840
all 10841
all 10842
all 10843
all 10844
all 10845
all 10846
all 10847
imp 4811 3778
imp 4376 10849
imp 1775 10850
all 10851
all 10852
all 10853
all 10854
all 10855
all 10856
all 10857
all 10858
= 2988 1934
imp 10860 89
imp 2986 10861
imp 10862 89
imp 10863 89
all 10864
imp 10865 89
imp 2982 10866
imp 10867 89
imp 2978 10868
imp 10869 89
imp 8626 3228
imp 3288 10871
imp 3191 10872
imp 10870 10873
imp 3264 10874
all 10875
all 10876
all 10877
all 10878
all 10879
all 10880
imp 3362 10881
imp 10859 10882
imp 10848 10883
imp 5129 10884
imp 5475 10885
all 10886
all 10887
imp 5140 3699
imp 5452 10889
imp 1775 10890
all 10891
all 10892
all 10893
all 10894
all 10895
all 10896
all 10897
all 10898
imp 5829 3744
imp 5106 10900
imp 1775 10901
all 10902
all 10903
all 10904
all 10905
all 10906
all 10907
all 10908
all 10909
imp 5140 3778
imp 4777 10911
imp 1775 10912
all 10913
all 10914
all 10915
all 10916
all 10917
all 10918
all 10919
all 10920
imp 8916 3228
imp 3288 10922
imp 3191 10923
imp 3421 10924
imp 3264 10925
all 10926
all 10927
all 10928
all 10929
all 10930
all 10931
imp 3362 10932
imp 10921 10933
imp 10910 10934
imp 10899 10935
imp 5818 10936
all 10937
all 10938
all 10939
imp 5829 3654
imp 6148 10941
imp 1775 10942
all 10943
all 10944
all 10945
all 10946
all 10947
all 10948
all 10949
all 10950
imp 5486 3699
imp 5795 10952
imp 1775 10953
all 10954
all 10955
all 10956
all 10957
all 10958
all 10959
all 10960
all 10961
imp 6182 3744
imp 5452 10963
imp 1775 10964
all 10965
all 10966
all 10967
all 10968
all 10969
all 10970
all 10971
all 10972
imp 5486 3778
imp 3766 10974
imp 1775 10975
all 10976
all 10977
all 10978
all 10979
all 10980
all 10981
all 10982
all 10983
imp 9193 3228
imp 3288 10985
imp 3191 10986
imp 3421 10987
imp 3264 10988
all 10989
all 10990
all 10991
all 10992
all 10993
all 10994
imp 3362 10995
imp 10984 10996
imp 10973 10997
imp 10962 10998
imp 10951 10999
all 11000
all 11001
all 11002
all 11003
imp 6182 3654
imp 6512 11005
imp 1775 11006
all 11007
all 11008
all 11009
all 11010
all 11011
all 11012
all 11013
all 11014
imp 6148 3700
imp 1775 11016
all 11017
all 11018
all 11019
all 11020
all 11021
all 11022
all 11023
all 11024
imp 6546 3744
imp 3721 11026
imp 1775 11027
all 11028
all 11029
all 11030
all 11031
all 11032
all 11033
all 11034
all 11035
imp 9405 3228
imp 3288 11037
imp 3191 11038
imp 3421 11039
imp 3264 11040
all 11041
all 11042
all 11043
all 11044
all 11045
all 11046
imp 3362 11047
imp 3789 11048
imp 11036 11049
imp 11025 11050
imp 11015 11051
all 11052
all 11053
all 11054
all 11055
all 11056
imp 6879 3655
imp 1775 11058
all 11059
all 11060
all 11061
all 11062
all 11063
all 11064
all 11065
all 11066
imp 6913 3744
imp 3721 11068
imp 1775 11069
all 11070
all 11071
all 11072
all 11073
all 11074
all 11075
all 11076
all 11077
= 1361 6137
imp 11079 89
imp 1360 11080
imp 11081 89
imp 11082 89
all 11083
imp 11084 89
imp 499 11085
imp 11086 89
imp 506 11087
imp 11088 89
imp 11089 3228
imp 3288 11090
imp 3191 11091
imp 3421 11092
imp 3264 11093
all 11094
all 11095
all 11096
all 11097
all 11098
all 11099
imp 3362 11100
imp 3789 11101
imp 11078 11102
imp 3710 11103
imp 11067 11104
all 11105
all 11106
all 11107
all 11108
all 11109
all 11110
spec 3823 2051 3917
spec 11111 2191 11112
spec 11057 2060 11113
spec 11004 2089 11114
spec 10940 2238 11115
spec 10888 2130 11116
spec 10837 2127 11117
spec 10809 1 11118
mp 4399 11119 3917
mp 1922 11120 3917
mp 4421 11121 3917
mp 4432 11122 3917
= 4892 5
imp 11124 89
all 11125
imp 11126 89
imp 2811 11127
all 11128
= 5214 5
imp 11130 89
all 11131
imp 11132 89
imp 2811 11133
all 11134
imp 11135 10804
spec 3843 2127 3917
spec 11136 1 11137
= 4492 17
imp 11139 89
all 11140
imp 11141 89
imp 2792 5239
= 330 2063
imp 11144 89
all 11145
imp 11146 89
+ 2068 112
= 17 11148
imp 11149 89
all 11150
imp 11151 89
imp 11152 89
imp 11147 11153
imp 11154 89
imp 11155 89
imp 2058 11156
imp 11157 89
imp 11158 89
imp 232 11159
imp 11160 89
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
= 8 2089
imp 11168 89
all 11169
imp 11170 89
= 5214 1726
imp 11172 89
all 11173
imp 11174 89
imp 11175 89
imp 11171 11176
imp 11177 89
imp 11178 89
imp 11167 11179
imp 11180 89
imp 11181 89
all 11182
imp 11183 89
imp 5590 11184
imp 2797 11185
imp 11186 89
imp 5586 11187
imp 11188 89
imp 11189 89
imp 11143 11190
imp 11191 89
imp 2792 5585
= 330 4443
imp 11194 89
all 11195
imp 11196 89
+ 4448 112
= 17 11198
imp 11199 89
all 11200
imp 11201 89
imp 11202 89
imp 11197 11203
imp 11204 89
imp 11205 89
imp 4440 11206
imp 11207 89
imp 11208 89
imp 232 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
= 8 2060
imp 11218 89
all 11219
imp 11220 89
= 5560 1726
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
imp 11221 11226
imp 11227 89
imp 11228 89
imp 11217 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 5933 11234
imp 2797 11235
imp 11236 89
imp 5929 11237
imp 11238 89
imp 11239 89
imp 11193 11240
imp 11241 89
= 4892 112
imp 11243 89
all 11244
imp 11245 89
imp 510 1741
all 11247
all 11248
imp 11249 547
imp 11250 89
imp 11251 89
imp 232 11252
imp 11253 89
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
all 11258
imp 11259 89
imp 11260 11133
imp 11246 11261
imp 11242 11262
imp 2797 11263
imp 2792 5928
= 330 4843
imp 11266 89
all 11267
imp 11268 89
+ 4848 112
= 17 11270
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
imp 11269 11275
imp 11276 89
imp 11277 89
imp 4840 11278
imp 11279 89
imp 11280 89
imp 232 11281
imp 11282 89
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
= 8 2191
imp 11290 89
all 11291
imp 11292 89
= 5903 1726
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
imp 11293 11298
imp 11299 89
imp 11300 89
imp 11289 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 6286 11306
imp 2797 11307
imp 11308 89
imp 6282 11309
imp 11310 89
imp 11311 89
imp 11265 11312
imp 11313 89
= 5214 17
imp 11315 89
all 11316
imp 11317 89
= 5560 5
imp 11319 89
all 11320
imp 11321 89
imp 2811 11322
imp 11318 11323
imp 11314 11324
imp 2797 11325
all 11326
imp 2792 505
imp 6645 505
imp 2835 2640
imp 11330 89
imp 11331 89
imp 232 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
all 11338
imp 11339 89
= 8 2051
imp 11341 89
all 11342
imp 11343 89
= 6256 1726
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
imp 11344 11349
imp 11350 89
imp 11351 89
imp 11340 11352
imp 11353 89
imp 11354 89
all 11355
imp 11356 89
imp 6650 11357
imp 2797 11358
imp 11359 89
imp 11329 11360
imp 11361 89
imp 11362 89
imp 11328 11363
imp 11364 89
= 5903 5
imp 11366 89
all 11367
imp 11368 89
imp 2811 11369
imp 2680 11370
imp 11365 11371
imp 2797 11372
all 11373
all 11374
= 2059 1726
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
imp 2655 11380
imp 11381 89
imp 11382 89
imp 11340 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
imp 945 11388
imp 2797 11389
imp 11390 89
imp 2608 11391
imp 11392 89
imp 11393 89
imp 11328 11394
imp 11395 89
imp 2811 2684
imp 2680 11397
imp 11396 11398
imp 2797 11399
all 11400
all 11401
all 11402
spec 2708 216 3917
spec 11403 2130 11404
spec 11375 2127 11405
spec 11327 5 11406
spec 11264 1 11407
spec 92 216 3917
mp 2797 11408 11409
mp 11192 11410 3917
mp 11142 11411 3917
mp 2811 11412 3917
intro 11413
gen 11414
mp 11129 11138 11415
mp 10800 11123 11416
intro 11417
gen 11418
mp 10458 10795 11419
mp 10430 3917 11420
intro 11421
mp 4192 10426 11422
= 4492 2191
imp 11424 89
all 11425
imp 11426 89
= 2988 2027
imp 11428 89
imp 2986 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
imp 2982 11434
imp 11435 89
imp 2978 11436
imp 11437 89
imp 7336 3228
imp 3288 11439
imp 3191 11440
imp 11438 11441
imp 3264 11442
all 11443
all 11444
all 11445
all 11446
all 11447
all 11448
imp 10434 11449
all 11450
imp 2088 5898
all 11452
all 11453
all 11454
imp 2088 10796
all 11456
all 11457
all 11458
imp 2859 6251
all 11460
all 11461
all 11462
imp 186 10456
all 11464
imp 11465 10430
imp 11463 11466
imp 10804 11467
imp 10487 3435
imp 3264 11469
all 11470
all 11471
all 11472
all 11473
all 11474
all 11475
imp 186 11476
all 11477
imp 11478 11318
imp 2875 11479
imp 10472 11480
all 11481
spec 3450 2127 3917
spec 11482 2060 11483
spec 11468 2164 11484
imp 4879 3534
imp 4468 11486
all 11487
all 11488
all 11489
imp 3227 11490
imp 3191 11491
imp 4613 11492
imp 4520 11493
imp 4868 10546
all 11495
all 11496
all 11497
imp 104 11498
imp 5059 11499
imp 5013 11500
imp 4920 11501
all 11502
= 10567 2060
imp 11504 89
imp 5248 11505
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
imp 5244 11510
imp 11511 89
imp 10565 11512
imp 11513 89
imp 5197 10555
all 11515
all 11516
all 11517
imp 104 11518
imp 3509 11519
imp 11514 11520
imp 5238 11521
all 11522
all 11523
= 3034 2191
imp 11525 89
imp 1561 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
imp 945 11531
imp 11532 89
imp 2608 11533
imp 11534 89
imp 5543 10579
all 11536
all 11537
all 11538
imp 104 11539
imp 3509 11540
imp 11535 11541
imp 10613 11542
all 11543
all 11544
all 11545
imp 3533 10625
all 11547
all 11548
all 11549
imp 104 11550
imp 3509 11551
imp 10624 11552
imp 3485 11553
all 11554
all 11555
all 11556
all 11557
spec 3548 2127 3917
spec 11558 2164 11559
spec 11546 2159 11560
spec 11524 112 11561
spec 11503 17 11562
spec 11494 0 11563
mp 2158 11564 3917
mp 4317 11565 3917
mp 4205 11566 3917
mp 505 3917 3917
intro 11568
intro 11569
mp 4186 3917 11570
intro 11571
dne 11572
mp 505 11567 11573
mp 11459 11485 11574
= 2203 1
imp 4468 10625
all 11577
all 11578
all 11579
imp 11576 11580
imp 4667 11581
imp 4557 11582
imp 4520 11583
= 5 2161
imp 1616 11585
= 1645 2159
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
imp 1644 11591
imp 11592 89
imp 1622 11593
imp 11594 89
imp 11586 11595
imp 11596 89
imp 4868 10648
all 11598
all 11599
all 11600
imp 104 11601
imp 11597 11602
imp 4957 11603
imp 4920 11604
all 11605
= 10567 2027
imp 11607 89
imp 5248 11608
imp 11609 89
imp 11610 89
all 11611
imp 11612 89
imp 5244 11613
imp 11614 89
imp 10565 11615
imp 11616 89
imp 5197 10700
all 11618
all 11619
all 11620
imp 104 11621
imp 3509 11622
imp 11617 11623
imp 5238 11624
all 11625
all 11626
= 3034 1992
imp 11628 89
imp 1561 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 945 11634
imp 11635 89
imp 2608 11636
imp 11637 89
imp 5543 10721
all 11639
all 11640
all 11641
imp 104 11642
imp 3509 11643
imp 11638 11644
imp 10613 11645
all 11646
all 11647
all 11648
imp 3533 10743
all 11650
all 11651
all 11652
imp 104 11653
imp 3509 11654
imp 10742 11655
imp 3485 11656
all 11657
all 11658
all 11659
all 11660
spec 3548 2060 3917
spec 11661 2164 11662
spec 11649 2159 11663
spec 11627 2203 11664
spec 11606 1747 11665
spec 11584 51 11666
mp 2158 11667 3917
mp 4364 11668 3917
mp 4269 11669 3917
mp 4185 3917 3917
intro 11671
intro 11672
mp 4186 3917 11673
intro 11674
dne 11675
mp 4185 11670 11676
mp 11455 11575 11677
imp 10804 10456
imp 4833 11679
imp 4822 11680
imp 4399 11681
imp 4800 11682
imp 3362 10498
imp 10820 11684
imp 5151 11685
imp 4800 11686
imp 5129 11687
all 11688
imp 2999 10823
imp 3264 11690
all 11691
all 11692
all 11693
all 11694
all 11695
all 11696
imp 3362 11697
imp 10859 11698
imp 10848 11699
imp 5129 11700
imp 5475 11701
all 11702
all 11703
imp 2999 10873
imp 3264 11705
all 11706
all 11707
all 11708
all 11709
all 11710
all 11711
imp 3362 11712
imp 10921 11713
imp 10910 11714
imp 10899 11715
imp 5818 11716
all 11717
all 11718
all 11719
imp 2999 10924
imp 3264 11721
all 11722
all 11723
all 11724
all 11725
all 11726
all 11727
imp 3362 11728
imp 10984 11729
imp 10973 11730
imp 10962 11731
imp 10951 11732
all 11733
all 11734
all 11735
all 11736
imp 2999 10987
imp 3264 11738
all 11739
all 11740
all 11741
all 11742
all 11743
all 11744
imp 3362 11745
imp 3789 11746
imp 11036 11747
imp 11025 11748
imp 11015 11749
all 11750
all 11751
all 11752
all 11753
all 11754
imp 11078 3868
imp 3710 11756
imp 11067 11757
all 11758
all 11759
all 11760
all 11761
all 11762
all 11763
spec 3878 2051 3917
spec 11764 2191 11765
spec 11755 2060 11766
spec 11737 2089 11767
spec 11720 2238 11768
spec 11704 2130 11769
spec 11689 2127 11770
spec 11683 1 11771
mp 4399 11772 3917
mp 1922 11773 3917
mp 4421 11774 3917
mp 4432 11775 3917
mp 10800 11776 11416
intro 11777
gen 11778
mp 11451 11678 11779
mp 11427 3917 11780
intro 11781
mp 4188 11423 11782
= 5214 2060
imp 11784 89
all 11785
imp 11786 89
imp 6981 3228
imp 3288 11788
imp 3191 11789
imp 10487 11790
imp 3264 11791
all 11792
all 11793
all 11794
all 11795
all 11796
all 11797
imp 10434 11798
all 11799
imp 2088 5555
all 11801
all 11802
all 11803
imp 2088 10468
all 11805
all 11806
all 11807
imp 2859 5898
all 11809
all 11810
all 11811
imp 10523 11441
imp 3264 11813
all 11814
all 11815
all 11816
all 11817
all 11818
all 11819
imp 186 11820
all 11821
= 5560 2191
imp 11823 89
all 11824
imp 11825 89
imp 11822 11826
imp 11812 11827
imp 10512 11828
imp 5897 3357
imp 2859 11830
all 11831
all 11832
all 11833
imp 10870 3435
imp 3264 11835
all 11836
all 11837
all 11838
all 11839
all 11840
all 11841
imp 186 11842
all 11843
= 5903 17
imp 11845 89
all 11846
imp 11847 89
imp 11844 11848
imp 2875 11849
imp 11834 11850
all 11851
spec 3450 2238 3917
spec 11852 2089 11853
spec 11829 2164 11854
= 309 1
imp 4468 10555
all 11857
all 11858
all 11859
imp 11856 11860
imp 4704 11861
imp 4585 11862
imp 4520 11863
imp 4868 10579
all 11865
all 11866
all 11867
imp 104 11868
imp 6470 11869
imp 4985 11870
imp 4920 11871
all 11872
= 10567 2051
imp 11874 89
imp 5248 11875
imp 11876 89
imp 11877 89
all 11878
imp 11879 89
imp 5244 11880
imp 11881 89
imp 10565 11882
imp 11883 89
imp 5197 10625
all 11885
all 11886
all 11887
imp 104 11888
imp 3509 11889
imp 11884 11890
imp 5238 11891
all 11892
all 11893
imp 5543 10648
all 11895
all 11896
all 11897
imp 104 11898
imp 3509 11899
imp 10647 11900
imp 10613 11901
all 11902
all 11903
all 11904
= 3034 2027
imp 11906 89
imp 1561 11907
imp 11908 89
imp 11909 89
all 11910
imp 11911 89
imp 945 11912
imp 11913 89
imp 2608 11914
imp 11915 89
imp 3533 10700
all 11917
all 11918
all 11919
imp 104 11920
imp 3509 11921
imp 11916 11922
imp 3485 11923
all 11924
all 11925
all 11926
all 11927
spec 3548 2238 3917
spec 11928 2164 11929
spec 11905 2159 11930
spec 11894 309 11931
spec 11873 395 11932
spec 11864 0 11933
mp 2158 11934 3917
mp 4342 11935 3917
mp 4231 11936 3917
mp 1440 3917 3917
intro 11938
intro 11939
mp 4182 3917 11940
intro 11941
dne 11942
mp 1440 11937 11943
mp 11808 11855 11944
= 511 1
imp 4468 10579
all 11947
all 11948
all 11949
imp 11946 11950
imp 4686 11951
imp 4571 11952
imp 4520 11953
imp 4868 10625
all 11955
all 11956
all 11957
imp 104 11958
imp 7196 11959
imp 4971 11960
imp 4920 11961
all 11962
= 10567 4433
imp 11964 89
imp 5248 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
imp 5244 11970
imp 11971 89
imp 10565 11972
imp 11973 89
imp 5197 10648
all 11975
all 11976
all 11977
imp 104 11978
imp 3509 11979
imp 11974 11980
imp 5238 11981
all 11982
all 11983
imp 5543 10700
all 11985
all 11986
all 11987
imp 104 11988
imp 3509 11989
imp 11916 11990
imp 10613 11991
all 11992
all 11993
all 11994
imp 3533 10721
all 11996
all 11997
all 11998
imp 104 11999
imp 3509 12000
imp 11638 12001
imp 3485 12002
all 12003
all 12004
all 12005
all 12006
spec 3548 2089 3917
spec 12007 2164 12008
spec 11995 2159 12009
spec 11984 511 12010
spec 11963 400 12011
spec 11954 51 12012
mp 2158 12013 3917
mp 4353 12014 3917
mp 4249 12015 3917
mp 4180 3917 3917
intro 12017
intro 12018
mp 4182 3917 12019
intro 12020
dne 12021
mp 4180 12016 12022
mp 11804 11945 12023
imp 10804 11820
imp 4833 12025
imp 4822 12026
imp 4399 12027
imp 4800 12028
imp 10870 10448
imp 3264 12030
all 12031
all 12032
all 12033
all 12034
all 12035
all 12036
imp 3362 12037
imp 10820 12038
imp 5151 12039
imp 4800 12040
imp 5129 12041
all 12042
= 2988 1802
imp 12044 89
imp 2986 12045
imp 12046 89
imp 12047 89
all 12048
imp 12049 89
imp 2982 12050
imp 12051 89
imp 2978 12052
imp 12053 89
imp 12054 10490
imp 3264 12055
all 12056
all 12057
all 12058
all 12059
all 12060
all 12061
imp 3362 12062
imp 10859 12063
imp 10848 12064
imp 5129 12065
imp 5475 12066
all 12067
all 12068
= 2988 1787
imp 12070 89
imp 2986 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 2982 12076
imp 12077 89
imp 2978 12078
imp 12079 89
imp 12080 10823
imp 3264 12081
all 12082
all 12083
all 12084
all 12085
all 12086
all 12087
imp 3362 12088
imp 10921 12089
imp 10910 12090
imp 10899 12091
imp 5818 12092
all 12093
all 12094
all 12095
imp 3890 10873
imp 3264 12097
all 12098
all 12099
all 12100
all 12101
all 12102
all 12103
imp 3362 12104
imp 10984 12105
imp 10973 12106
imp 10962 12107
imp 10951 12108
all 12109
all 12110
all 12111
all 12112
imp 11036 3902
imp 11025 12114
imp 11015 12115
all 12116
all 12117
all 12118
all 12119
all 12120
imp 11078 3902
imp 3710 12122
imp 11067 12123
all 12124
all 12125
all 12126
all 12127
all 12128
all 12129
spec 3912 2051 3917
spec 12130 2191 12131
spec 12121 2060 12132
spec 12113 2089 12133
spec 12096 2238 12134
spec 12069 2130 12135
spec 12043 2127 12136
spec 12029 1 12137
mp 4399 12138 3917
mp 1922 12139 3917
mp 4421 12140 3917
mp 4432 12141 3917
mp 10800 12142 11416
intro 12143
gen 12144
mp 11800 12024 12145
mp 11787 3917 12146
intro 12147
mp 4184 11783 12148
mp 89 3917 12149
intro 12150
gen 12151
mp 3955 3957 12152
intro 12153
dne 12154
mp 89 3917 12155
intro 12156
gen 12157
mp 4163 4179 12158
intro 12159
dne 12160
mp 89 3917 12161
intro 12162
gen 12163
mp 3955 3957 12164
intro 12165
dne 12166
mp 89 3917 12167
intro 12168
gen 12169
mp 4123 4139 12170
intro 12171
dne 12172
mp 89 3917 12173
intro 12174
gen 12175
mp 3955 3957 12176
intro 12177
dne 12178
mp 89 3917 12179
intro 12180
gen 12181
mp 4083 4099 12182
intro 12183
dne 12184
mp 89 3917 12185
intro 12186
gen 12187
mp 3955 3957 12188
intro 12189
dne 12190
mp 89 3917 12191
intro 12192
gen 12193
mp 4043 4059 12194
intro 12195
dne 12196
mp 89 3917 12197
intro 12198
gen 12199
mp 3955 3957 12200
intro 12201
dne 12202
mp 89 3917 12203
intro 12204
gen 12205
mp 4003 4019 12206
intro 12207
dne 12208
mp 89 3917 12209
intro 12210
gen 12211
mp 3955 3957 12212
intro 12213
dne 12214
mp 89 3917 12215
intro 12216
gen 12217
mp 3971 3987 12218
intro 12219
dne 12220
mp 89 3917 12221
intro 12222
gen 12223
mp 3955 3957 12224
intro 12225
dne 12226
mp 89 3917 12227
intro 12228
gen 12229
mp 3937 3953 12230
intro 12231
dne 12232
mp 89 3917 12233
intro 12234
gen 12235
mp 3921 3924 12236
intro 12237
dne 12238
mp 89 3917 12239
intro 12240
gen 12241
mp 3915 3919 12242
intro 12243
dne 12244
intro 12245
intro 12246
intro 12247
intro 12248
intro 12249
intro 12250
intro 12251
intro 12252
gen 12253
gen 12254
gen 12255
gen 12256
gen 12257
gen 12258
gen 12259
intro 12260
imp 1441 393
+ 1660 1
= 12263 1721
imp 12264 89
imp 2986 12265
imp 12266 89
imp 12267 89
all 12268
imp 12269 89
imp 2982 12270
imp 12271 89
imp 12262 12272
imp 12273 89
imp 1440 191
+ 1657 1
= 12276 2164
imp 12277 89
imp 1784 12278
imp 12279 89
imp 12280 89
all 12281
imp 12282 89
imp 1780 12283
imp 12284 89
imp 12275 12285
imp 12286 89
imp 12287 89
all 12288
spec 4137 252 4138
= 127 5
= 252 17
imp 1615 191
= 304 511
imp 12294 89
all 12295
imp 12296 89
= 7 1747
imp 12298 89
all 12299
imp 12300 89
* 511 5
+ 12302 1
= 12303 2169
imp 12304 89
imp 12301 12305
imp 12306 89
imp 12307 89
all 12308
imp 12309 89
imp 12297 12310
imp 12311 89
imp 12293 12312
imp 12313 89
imp 12314 89
all 12315
spec 4177 309 4178
= 395 112
= 309 127
imp 2219 191
= 304 2203
imp 12321 89
all 12322
imp 12323 89
= 7 1721
imp 12325 89
all 12326
imp 12327 89
* 2203 5
+ 12329 1
= 12330 2164
imp 12331 89
imp 12328 12332
imp 12333 89
imp 12334 89
all 12335
imp 12336 89
imp 12324 12337
imp 12338 89
imp 12320 12339
imp 12340 89
imp 12341 89
all 12342
spec 4137 511 4138
= 400 252
= 511 395
imp 2187 191
= 304 2161
imp 12348 89
all 12349
imp 12350 89
= 7 2159
imp 12352 89
all 12353
imp 12354 89
* 2161 5
+ 12356 1
= 12357 2169
imp 12358 89
imp 12355 12359
imp 12360 89
imp 12361 89
all 12362
imp 12363 89
imp 12351 12364
imp 12365 89
imp 12347 12366
imp 12367 89
imp 12368 89
all 12369
spec 4177 2203 4178
= 1747 309
= 2203 400
imp 2160 191
* 2164 5
+ 12375 1
= 12376 2127
imp 12377 89
imp 2173 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
imp 2168 12383
imp 12384 89
imp 12374 12385
imp 12386 89
imp 12387 89
all 12388
= 1343 2130
imp 12390 89
imp 1000 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
imp 387 12396
imp 12397 89
imp 394 12398
imp 12399 89
imp 12400 89
all 12401
imp 12402 89
spec 1385 2164 3917
spec 12403 2161 12404
= 1721 511
= 2161 1747
imp 12407 89
imp 3550 12408
= 127 400
imp 12409 89
imp 12411 89
imp 12410 12412
imp 4521 393
* 2169 17
+ 12415 1
= 12416 2130
imp 12417 89
imp 4530 12418
imp 12419 89
imp 12420 89
all 12421
imp 12422 89
imp 4526 12423
imp 12424 89
imp 12414 12425
imp 12426 89
imp 4521 1442
* 2169 127
+ 12429 1
= 12430 2238
imp 12431 89
imp 4530 12432
imp 12433 89
imp 12434 89
all 12435
imp 12436 89
imp 4526 12437
imp 12438 89
imp 12428 12439
imp 12440 89
imp 4521 1441
* 2169 395
+ 12443 1
= 12444 2089
imp 12445 89
imp 4530 12446
imp 12447 89
imp 12448 89
all 12449
imp 12450 89
imp 4526 12451
imp 12452 89
imp 12442 12453
imp 12454 89
= 4532 2060
imp 12456 89
imp 4530 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
imp 4526 12462
imp 12463 89
imp 4522 12464
imp 12465 89
imp 4521 2204
* 2169 1721
+ 12468 1
= 12469 2191
imp 12470 89
imp 4530 12471
imp 12472 89
imp 12473 89
all 12474
imp 12475 89
imp 4526 12476
imp 12477 89
imp 12467 12478
imp 12479 89
imp 4521 2264
* 2169 400
+ 12482 1
= 12483 2051
imp 12484 89
imp 4530 12485
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
imp 4526 12490
imp 12491 89
imp 12481 12492
imp 12493 89
imp 4521 2234
* 2169 1747
+ 12496 1
= 12497 4433
imp 12498 89
imp 4530 12499
imp 12500 89
imp 12501 89
all 12502
imp 12503 89
imp 4526 12504
imp 12505 89
imp 12495 12506
imp 12507 89
imp 4468 10796
all 12509
all 12510
all 12511
imp 4868 10463
all 12513
all 12514
all 12515
imp 4921 2219
* 2127 2203
+ 12518 1
= 12519 2027
imp 12520 89
imp 4930 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
imp 4926 12526
imp 12527 89
imp 12517 12528
imp 12529 89
imp 4921 1615
* 2127 511
+ 12532 1
= 12533 4433
imp 12534 89
imp 4930 12535
imp 12536 89
imp 12537 89
all 12538
imp 12539 89
imp 4926 12540
imp 12541 89
imp 12531 12542
imp 12543 89
imp 4921 2187
* 2127 2161
+ 12546 1
= 12547 2051
imp 12548 89
imp 4930 12549
imp 12550 89
imp 12551 89
all 12552
imp 12553 89
imp 4926 12554
imp 12555 89
imp 12545 12556
imp 12557 89
= 4932 2191
imp 12559 89
imp 4930 12560
imp 12561 89
imp 12562 89
all 12563
imp 12564 89
imp 4926 12565
imp 12566 89
imp 4922 12567
imp 12568 89
imp 4921 1440
* 2127 309
+ 12571 1
= 12572 2060
imp 12573 89
imp 4930 12574
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
imp 4926 12579
imp 12580 89
imp 12570 12581
imp 12582 89
imp 4921 1463
* 2127 252
+ 12585 1
= 12586 2089
imp 12587 89
imp 4930 12588
imp 12589 89
imp 12590 89
all 12591
imp 12592 89
imp 4926 12593
imp 12594 89
imp 12584 12595
imp 12596 89
imp 4921 505
* 2127 112
+ 12599 1
= 12600 2238
imp 12601 89
imp 4930 12602
imp 12603 89
imp 12604 89
all 12605
imp 12606 89
imp 4926 12607
imp 12608 89
imp 12598 12609
imp 12610 89
= 252 511
= 112 309
= 2159 2203
imp 12614 89
imp 12613 12615
imp 12616 89
imp 12617 89
imp 12612 12618
imp 12619 89
imp 4729 12620
imp 3191 12621
imp 4717 12622
imp 5047 12623
imp 4667 12624
imp 4704 12625
imp 4686 12626
imp 12611 12627
imp 12597 12628
imp 12583 12629
imp 12569 12630
imp 12558 12631
imp 12544 12632
imp 12530 12633
imp 4920 12634
imp 12516 12635
imp 4833 12636
imp 4822 12637
imp 4399 12638
imp 4800 12639
imp 5197 10468
all 12641
all 12642
all 12643
imp 5239 2204
* 2130 1721
+ 12646 1
= 12647 1992
imp 12648 89
imp 5248 12649
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
imp 5244 12654
imp 12655 89
imp 12645 12656
imp 12657 89
imp 5239 2234
* 2130 1747
+ 12660 1
= 12661 2027
imp 12662 89
imp 5248 12663
imp 12664 89
imp 12665 89
all 12666
imp 12667 89
imp 5244 12668
imp 12669 89
imp 12659 12670
imp 12671 89
imp 5239 2162
* 2130 2159
+ 12674 1
= 12675 4433
imp 12676 89
imp 5248 12677
imp 12678 89
imp 12679 89
all 12680
imp 12681 89
imp 5244 12682
imp 12683 89
imp 12673 12684
imp 12685 89
= 5250 2051
imp 12687 89
imp 5248 12688
imp 12689 89
imp 12690 89
all 12691
imp 12692 89
imp 5244 12693
imp 12694 89
imp 5240 12695
imp 12696 89
imp 5239 2264
* 2130 400
+ 12699 1
= 12700 2191
imp 12701 89
imp 5248 12702
imp 12703 89
imp 12704 89
all 12705
imp 12706 89
imp 5244 12707
imp 12708 89
imp 12698 12709
imp 12710 89
imp 5239 1441
* 2130 395
+ 12713 1
= 12714 2060
imp 12715 89
imp 5248 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 5244 12721
imp 12722 89
imp 12712 12723
imp 12724 89
imp 5239 1442
* 2130 127
+ 12727 1
= 12728 2089
imp 12729 89
imp 5248 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
imp 5244 12735
imp 12736 89
imp 12726 12737
imp 12738 89
= 395 1747
= 2164 1721
imp 12741 89
imp 2367 12742
imp 12743 89
imp 12744 89
imp 12740 12745
imp 12746 89
imp 1871 12747
imp 5059 12748
imp 4231 12749
imp 5365 12750
imp 4289 12751
imp 4249 12752
imp 4269 12753
imp 12739 12754
imp 12725 12755
imp 12711 12756
imp 12697 12757
imp 12686 12758
imp 12672 12759
imp 12658 12760
imp 5238 12761
imp 12644 12762
imp 5162 12763
imp 5151 12764
imp 4800 12765
imp 5129 12766
all 12767
imp 5543 10508
all 12769
all 12770
all 12771
imp 5585 2187
* 2238 2161
+ 12774 1
= 12775 1946
imp 12776 89
imp 5594 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
imp 5590 12782
imp 12783 89
imp 12773 12784
imp 12785 89
imp 5585 2219
* 2238 2203
+ 12788 1
= 12789 1992
imp 12790 89
imp 5594 12791
imp 12792 89
imp 12793 89
all 12794
imp 12795 89
imp 5590 12796
imp 12797 89
imp 12787 12798
imp 12799 89
imp 5585 2160
* 2238 2164
+ 12802 1
= 12803 2027
imp 12804 89
imp 5594 12805
imp 12806 89
imp 12807 89
all 12808
imp 12809 89
imp 5590 12810
imp 12811 89
imp 12801 12812
imp 12813 89
= 5596 4433
imp 12815 89
imp 5594 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
imp 5590 12821
imp 12822 89
imp 5586 12823
imp 12824 89
imp 5585 1615
* 2238 511
+ 12827 1
= 12828 2051
imp 12829 89
imp 5594 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
imp 5590 12835
imp 12836 89
imp 12826 12837
imp 12838 89
imp 5585 1440
* 2238 309
+ 12841 1
= 12842 2191
imp 12843 89
imp 5594 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
imp 5590 12849
imp 12850 89
imp 12840 12851
imp 12852 89
imp 5585 1463
* 2238 252
+ 12855 1
= 12856 2060
imp 12857 89
imp 5594 12858
imp 12859 89
imp 12860 89
all 12861
imp 12862 89
imp 5590 12863
imp 12864 89
imp 12854 12865
imp 12866 89
= 2169 2161
imp 12868 89
imp 6458 12869
imp 12870 89
imp 12871 89
imp 6445 12872
imp 12873 89
imp 5404 12874
imp 5391 12875
imp 5378 12876
imp 5709 12877
imp 4647 12878
imp 4686 12879
imp 4667 12880
imp 12867 12881
imp 12853 12882
imp 12839 12883
imp 12825 12884
imp 12814 12885
imp 12800 12886
imp 12786 12887
imp 5584 12888
imp 12772 12889
imp 5508 12890
imp 5497 12891
imp 5129 12892
imp 5475 12893
all 12894
all 12895
imp 5886 11830
all 12897
all 12898
all 12899
imp 5928 2162
* 2089 2159
+ 12902 1
= 12903 1817
imp 12904 89
imp 5937 12905
imp 12906 89
imp 12907 89
all 12908
imp 12909 89
imp 5933 12910
imp 12911 89
imp 12901 12912
imp 12913 89
imp 5928 2204
* 2089 1721
+ 12916 1
= 12917 1946
imp 12918 89
imp 5937 12919
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
imp 5933 12924
imp 12925 89
imp 12915 12926
imp 12927 89
imp 5928 4521
* 2089 2169
+ 12930 1
= 12931 1992
imp 12932 89
imp 5937 12933
imp 12934 89
imp 12935 89
all 12936
imp 12937 89
imp 5933 12938
imp 12939 89
imp 12929 12940
imp 12941 89
= 5939 2027
imp 12943 89
imp 5937 12944
imp 12945 89
imp 12946 89
all 12947
imp 12948 89
imp 5933 12949
imp 12950 89
imp 5929 12951
imp 12952 89
imp 5928 2234
* 2089 1747
+ 12955 1
= 12956 4433
imp 12957 89
imp 5937 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
imp 5933 12963
imp 12964 89
imp 12954 12965
imp 12966 89
imp 5928 2264
* 2089 400
+ 12969 1
= 12970 2051
imp 12971 89
imp 5937 12972
imp 12973 89
imp 12974 89
all 12975
imp 12976 89
imp 5933 12977
imp 12978 89
imp 12968 12979
imp 12980 89
imp 5928 1441
* 2089 395
+ 12983 1
= 12984 2191
imp 12985 89
imp 5937 12986
imp 12987 89
imp 12988 89
all 12989
imp 12990 89
imp 5933 12991
imp 12992 89
imp 12982 12993
imp 12994 89
= 112 2130
imp 1616 12996
= 2342 2238
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
imp 2341 13002
imp 13003 89
imp 1622 13004
imp 13005 89
imp 12997 13006
imp 13007 89
imp 6791 89
imp 6817 13009
imp 13010 89
imp 13011 89
imp 6804 13012
imp 13013 89
imp 5747 13014
imp 5735 13015
imp 2366 13016
imp 13008 13017
imp 5047 13018
imp 4269 13019
imp 4289 13020
imp 12995 13021
imp 12981 13022
imp 12967 13023
imp 12953 13024
imp 12942 13025
imp 12928 13026
imp 12914 13027
imp 5927 13028
imp 12900 13029
imp 5851 13030
imp 5840 13031
imp 5475 13032
imp 5818 13033
all 13034
all 13035
all 13036
imp 6250 3357
imp 6239 13038
all 13039
all 13040
all 13041
imp 6281 2160
* 2060 2164
+ 13044 1
= 13045 1934
imp 13046 89
imp 6290 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
imp 6286 13052
imp 13053 89
imp 13043 13054
imp 13055 89
imp 6281 2187
* 2060 2161
+ 13058 1
= 13059 1817
imp 13060 89
imp 6290 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
imp 6286 13066
imp 13067 89
imp 13057 13068
imp 13069 89
imp 6281 4921
* 2060 2127
+ 13072 1
= 13073 1946
imp 13074 89
imp 6290 13075
imp 13076 89
imp 13077 89
all 13078
imp 13079 89
imp 6286 13080
imp 13081 89
imp 13071 13082
imp 13083 89
= 6292 1992
imp 13085 89
imp 6290 13086
imp 13087 89
imp 13088 89
all 13089
imp 13090 89
imp 6286 13091
imp 13092 89
imp 6282 13093
imp 13094 89
imp 6281 2219
* 2060 2203
+ 13097 1
= 13098 2027
imp 13099 89
imp 6290 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
imp 6286 13105
imp 13106 89
imp 13096 13107
imp 13108 89
imp 6281 1615
* 2060 511
+ 13111 1
= 13112 4433
imp 13113 89
imp 6290 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
imp 6286 13119
imp 13120 89
imp 13110 13121
imp 13122 89
imp 6281 1440
* 2060 309
+ 13125 1
= 13126 2051
imp 13127 89
imp 6290 13128
imp 13129 89
imp 13130 89
all 13131
imp 13132 89
imp 6286 13133
imp 13134 89
imp 13124 13135
imp 13136 89
= 112 2238
imp 1616 13138
= 2342 2089
imp 13140 89
all 13141
imp 13142 89
imp 13143 89
imp 2341 13144
imp 13145 89
imp 1622 13146
imp 13147 89
imp 13139 13148
imp 13149 89
imp 7184 3552
imp 13151 89
imp 13152 89
imp 7171 13153
imp 13154 89
imp 6103 13155
imp 2379 13156
imp 6091 13157
imp 13150 13158
imp 6790 13159
imp 4667 13160
imp 4647 13161
imp 13137 13162
imp 13123 13163
imp 13109 13164
imp 13095 13165
imp 13084 13166
imp 13070 13167
imp 13056 13168
imp 6280 13169
imp 13042 13170
imp 6204 13171
imp 6193 13172
imp 5818 13173
imp 6171 13174
all 13175
all 13176
all 13177
all 13178
imp 6614 3357
imp 6603 13180
all 13181
all 13182
all 13183
imp 6645 4521
* 2191 2169
+ 13186 1
= 13187 1802
imp 13188 89
imp 6654 13189
imp 13190 89
imp 13191 89
all 13192
imp 13193 89
imp 6650 13194
imp 13195 89
imp 13185 13196
imp 13197 89
imp 6645 2162
* 2191 2159
+ 13200 1
= 13201 1934
imp 13202 89
imp 6654 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
imp 6650 13208
imp 13209 89
imp 13199 13210
imp 13211 89
imp 6645 5239
* 2191 2130
+ 13214 1
= 13215 1817
imp 13216 89
imp 6654 13217
imp 13218 89
imp 13219 89
all 13220
imp 13221 89
imp 6650 13222
imp 13223 89
imp 13213 13224
imp 13225 89
= 6656 1946
imp 13227 89
imp 6654 13228
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
imp 6650 13233
imp 13234 89
imp 6646 13235
imp 13236 89
imp 6645 2204
* 2191 1721
+ 13239 1
= 13240 1992
imp 13241 89
imp 6654 13242
imp 13243 89
imp 13244 89
all 13245
imp 13246 89
imp 6650 13247
imp 13248 89
imp 13238 13249
imp 13250 89
imp 6645 2234
* 2191 1747
+ 13253 1
= 13254 2027
imp 13255 89
imp 6654 13256
imp 13257 89
imp 13258 89
all 13259
imp 13260 89
imp 6650 13261
imp 13262 89
imp 13252 13263
imp 13264 89
imp 6645 2264
* 2191 400
+ 13267 1
= 13268 4433
imp 13269 89
imp 6654 13270
imp 13271 89
imp 13272 89
all 13273
imp 13274 89
imp 6650 13275
imp 13276 89
imp 13266 13277
imp 13278 89
= 252 2161
imp 1616 13280
= 2306 2159
imp 13282 89
all 13283
imp 13284 89
imp 13285 89
imp 2305 13286
imp 13287 89
imp 1622 13288
imp 13289 89
imp 13281 13290
imp 13291 89
= 112 2089
imp 1616 13293
= 2342 2060
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
imp 2341 13299
imp 13300 89
imp 1622 13301
imp 13302 89
imp 13294 13303
imp 13304 89
imp 7526 3555
imp 13306 89
imp 2391 13307
imp 6470 13308
imp 6457 13309
imp 13305 13310
imp 7157 13311
imp 13292 13312
imp 5047 13313
imp 13279 13314
imp 13265 13315
imp 13251 13316
imp 13237 13317
imp 13226 13318
imp 13212 13319
imp 13198 13320
imp 6644 13321
imp 13184 13322
imp 6568 13323
imp 6557 13324
imp 6171 13325
imp 6535 13326
all 13327
all 13328
all 13329
all 13330
all 13331
imp 6981 3357
imp 6970 13333
all 13334
all 13335
all 13336
imp 7012 4921
* 2051 2127
+ 13339 1
= 13340 1787
imp 13341 89
imp 7021 13342
imp 13343 89
imp 13344 89
all 13345
imp 13346 89
imp 7017 13347
imp 13348 89
imp 13338 13349
imp 13350 89
imp 7012 2160
* 2051 2164
+ 13353 1
= 13354 1802
imp 13355 89
imp 7021 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
imp 7017 13361
imp 13362 89
imp 13352 13363
imp 13364 89
imp 7012 5585
* 2051 2238
+ 13367 1
= 13368 1934
imp 13369 89
imp 7021 13370
imp 13371 89
imp 13372 89
all 13373
imp 13374 89
imp 7017 13375
imp 13376 89
imp 13366 13377
imp 13378 89
= 7023 1817
imp 13380 89
imp 7021 13381
imp 13382 89
imp 13383 89
all 13384
imp 13385 89
imp 7017 13386
imp 13387 89
imp 7013 13388
imp 13389 89
imp 7012 2187
* 2051 2161
+ 13392 1
= 13393 1946
imp 13394 89
imp 7021 13395
imp 13396 89
imp 13397 89
all 13398
imp 13399 89
imp 7017 13400
imp 13401 89
imp 13391 13402
imp 13403 89
imp 7012 2219
* 2051 2203
+ 13406 1
= 13407 1992
imp 13408 89
imp 7021 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
imp 7017 13414
imp 13415 89
imp 13405 13416
imp 13417 89
imp 7012 1615
* 2051 511
+ 13420 1
= 13421 2027
imp 13422 89
imp 7021 13423
imp 13424 89
imp 13425 89
all 13426
imp 13427 89
imp 7017 13428
imp 13429 89
imp 13419 13430
imp 13431 89
= 395 2169
imp 1616 13433
= 2287 2127
imp 13435 89
all 13436
imp 13437 89
imp 13438 89
imp 2286 13439
imp 13440 89
imp 1622 13441
imp 13442 89
imp 13434 13443
imp 13444 89
= 252 2159
imp 1616 13446
= 2306 2164
imp 13448 89
all 13449
imp 13450 89
imp 13451 89
imp 2305 13452
imp 13453 89
imp 1622 13454
imp 13455 89
imp 13447 13456
imp 13457 89
= 112 2060
imp 1616 13459
= 2342 2191
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
imp 2341 13465
imp 13466 89
imp 1622 13467
imp 13468 89
imp 13460 13469
imp 13470 89
imp 6841 3557
imp 6829 13472
imp 6816 13473
imp 13471 13474
imp 7512 13475
imp 13458 13476
imp 13445 13477
imp 13432 13478
imp 13418 13479
imp 13404 13480
imp 13390 13481
imp 13379 13482
imp 13365 13483
imp 13351 13484
imp 7011 13485
imp 13337 13486
imp 6935 13487
imp 6924 13488
imp 6535 13489
imp 6902 13490
all 13491
all 13492
all 13493
all 13494
all 13495
all 13496
imp 7336 3357
imp 7325 13498
all 13499
all 13500
all 13501
imp 7367 5239
* 4433 2130
+ 13504 1
= 13505 4365
imp 13506 89
imp 7376 13507
imp 13508 89
imp 13509 89
all 13510
imp 13511 89
imp 7372 13512
imp 13513 89
imp 13503 13514
imp 13515 89
imp 7367 4521
* 4433 2169
+ 13518 1
= 13519 1787
imp 13520 89
imp 7376 13521
imp 13522 89
imp 13523 89
all 13524
imp 13525 89
imp 7372 13526
imp 13527 89
imp 13517 13528
imp 13529 89
imp 7367 5928
* 4433 2089
+ 13532 1
= 13533 1802
imp 13534 89
imp 7376 13535
imp 13536 89
imp 13537 89
all 13538
imp 13539 89
imp 7372 13540
imp 13541 89
imp 13531 13542
imp 13543 89
= 7378 1934
imp 13545 89
imp 7376 13546
imp 13547 89
imp 13548 89
all 13549
imp 13550 89
imp 7372 13551
imp 13552 89
imp 7368 13553
imp 13554 89
imp 7367 2162
* 4433 2159
+ 13557 1
= 13558 1817
imp 13559 89
imp 7376 13560
imp 13561 89
imp 13562 89
all 13563
imp 13564 89
imp 7372 13565
imp 13566 89
imp 13556 13567
imp 13568 89
imp 7367 2204
* 4433 1721
+ 13571 1
= 13572 1946
imp 13573 89
imp 7376 13574
imp 13575 89
imp 13576 89
all 13577
imp 13578 89
imp 7372 13579
imp 13580 89
imp 13570 13581
imp 13582 89
= 395 2127
imp 1616 13584
= 2287 2130
imp 13586 89
all 13587
imp 13588 89
imp 13589 89
imp 2286 13590
imp 13591 89
imp 1622 13592
imp 13593 89
imp 13585 13594
imp 13595 89
= 252 2164
imp 1616 13597
= 2306 2169
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
imp 2305 13603
imp 13604 89
imp 1622 13605
imp 13606 89
imp 13598 13607
imp 13608 89
= 112 2191
imp 1616 13610
= 2342 2051
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
imp 2341 13616
imp 13617 89
imp 1622 13618
imp 13619 89
imp 13611 13620
imp 13621 89
imp 7196 3578
imp 7183 13623
imp 13622 13624
imp 7854 13625
imp 13609 13626
imp 13596 13627
imp 7473 13628
imp 13583 13629
imp 13569 13630
imp 13555 13631
imp 13544 13632
imp 13530 13633
imp 13516 13634
imp 7366 13635
imp 13502 13636
imp 7290 13637
imp 7279 13638
imp 6902 13639
imp 7257 13640
all 13641
all 13642
all 13643
all 13644
all 13645
all 13646
all 13647
imp 7678 3357
imp 7667 13649
all 13650
all 13651
all 13652
imp 7709 5585
* 2027 2238
+ 13655 1
= 13656 4766
imp 13657 89
imp 7718 13658
imp 13659 89
imp 13660 89
all 13661
imp 13662 89
imp 7714 13663
imp 13664 89
imp 13654 13665
imp 13666 89
imp 7709 4921
* 2027 2127
+ 13669 1
= 13670 4365
imp 13671 89
imp 7718 13672
imp 13673 89
imp 13674 89
all 13675
imp 13676 89
imp 7714 13677
imp 13678 89
imp 13668 13679
imp 13680 89
imp 7709 6281
* 2027 2060
+ 13683 1
= 13684 1787
imp 13685 89
imp 7718 13686
imp 13687 89
imp 13688 89
all 13689
imp 13690 89
imp 7714 13691
imp 13692 89
imp 13682 13693
imp 13694 89
= 7720 1802
imp 13696 89
imp 7718 13697
imp 13698 89
imp 13699 89
all 13700
imp 13701 89
imp 7714 13702
imp 13703 89
imp 7710 13704
imp 13705 89
imp 7709 2160
* 2027 2164
+ 13708 1
= 13709 1934
imp 13710 89
imp 7718 13711
imp 13712 89
imp 13713 89
all 13714
imp 13715 89
imp 7714 13716
imp 13717 89
imp 13707 13718
imp 13719 89
= 395 2130
imp 1616 13721
= 2287 2238
imp 13723 89
all 13724
imp 13725 89
imp 13726 89
imp 2286 13727
imp 13728 89
imp 1622 13729
imp 13730 89
imp 13722 13731
imp 13732 89
= 252 2169
imp 1616 13734
= 2306 2127
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
imp 2305 13740
imp 13741 89
imp 1622 13742
imp 13743 89
imp 13735 13744
imp 13745 89
= 112 2051
imp 1616 13747
= 2342 4433
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
imp 2341 13753
imp 13754 89
imp 1622 13755
imp 13756 89
imp 13748 13757
imp 13758 89
imp 7538 3579
imp 13759 13760
imp 8183 13761
imp 13746 13762
imp 13733 13763
imp 7815 13764
imp 7801 13765
imp 13720 13766
imp 13706 13767
imp 13695 13768
imp 13681 13769
imp 13667 13770
imp 7708 13771
imp 13653 13772
imp 7632 13773
imp 7621 13774
imp 7257 13775
imp 7599 13776
all 13777
all 13778
all 13779
all 13780
all 13781
all 13782
all 13783
all 13784
imp 8007 3357
imp 7996 13786
all 13787
all 13788
all 13789
imp 8038 5928
* 1992 2089
+ 13792 1
= 13793 5095
imp 13794 89
imp 8047 13795
imp 13796 89
imp 13797 89
all 13798
imp 13799 89
imp 8043 13800
imp 13801 89
imp 13791 13802
imp 13803 89
imp 8038 5239
* 1992 2130
+ 13806 1
= 13807 4766
imp 13808 89
imp 8047 13809
imp 13810 89
imp 13811 89
all 13812
imp 13813 89
imp 8043 13814
imp 13815 89
imp 13805 13816
imp 13817 89
imp 8038 6645
* 1992 2191
+ 13820 1
= 13821 4365
imp 13822 89
imp 8047 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
imp 8043 13828
imp 13829 89
imp 13819 13830
imp 13831 89
= 8049 1787
imp 13833 89
imp 8047 13834
imp 13835 89
imp 13836 89
all 13837
imp 13838 89
imp 8043 13839
imp 13840 89
imp 8039 13841
imp 13842 89
= 395 2238
imp 1616 13844
= 2287 2089
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
imp 2286 13850
imp 13851 89
imp 1622 13852
imp 13853 89
imp 13845 13854
imp 13855 89
= 127 2060
imp 1616 13857
= 2324 2191
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
imp 2323 13863
imp 13864 89
imp 1622 13865
imp 13866 89
imp 13858 13867
imp 13868 89
= 112 4433
imp 1616 13870
= 2342 2027
imp 13872 89
all 13873
imp 13874 89
imp 13875 89
imp 2341 13876
imp 13877 89
imp 1622 13878
imp 13879 89
imp 13871 13880
imp 13881 89
imp 13882 3580
imp 13869 13883
imp 6418 13884
imp 13856 13885
imp 8144 13886
imp 8130 13887
imp 8116 13888
imp 13843 13889
imp 13832 13890
imp 13818 13891
imp 13804 13892
imp 8037 13893
imp 13790 13894
imp 7961 13895
imp 7950 13896
imp 7599 13897
imp 7928 13898
all 13899
all 13900
all 13901
all 13902
all 13903
all 13904
all 13905
all 13906
all 13907
imp 8323 3357
imp 8312 13909
all 13910
all 13911
all 13912
imp 8354 6281
* 1946 2060
+ 13915 1
= 13916 5441
imp 13917 89
imp 8363 13918
imp 13919 89
imp 13920 89
all 13921
imp 13922 89
imp 8359 13923
imp 13924 89
imp 13914 13925
imp 13926 89
imp 8354 5585
* 1946 2238
+ 13929 1
= 13930 5095
imp 13931 89
imp 8363 13932
imp 13933 89
imp 13934 89
all 13935
imp 13936 89
imp 8359 13937
imp 13938 89
imp 13928 13939
imp 13940 89
imp 8354 7012
* 1946 2051
+ 13943 1
= 13944 4766
imp 13945 89
imp 8363 13946
imp 13947 89
imp 13948 89
all 13949
imp 13950 89
imp 8359 13951
imp 13952 89
imp 13942 13953
imp 13954 89
= 127 2191
imp 1616 13956
= 2324 2051
imp 13958 89
all 13959
imp 13960 89
imp 13961 89
imp 2323 13962
imp 13963 89
imp 1622 13964
imp 13965 89
imp 13957 13966
imp 13967 89
imp 13968 3581
imp 6777 13969
imp 6764 13970
imp 8460 13971
imp 8446 13972
imp 8432 13973
imp 8418 13974
imp 13955 13975
imp 13941 13976
imp 13927 13977
imp 8353 13978
imp 13913 13979
imp 8277 13980
imp 8266 13981
imp 7928 13982
imp 8244 13983
all 13984
all 13985
all 13986
all 13987
all 13988
all 13989
all 13990
all 13991
all 13992
all 13993
imp 8626 3357
imp 8615 13995
all 13996
all 13997
all 13998
imp 8657 6645
* 1817 2191
+ 14001 1
= 14002 5784
imp 14003 89
imp 8666 14004
imp 14005 89
imp 14006 89
all 14007
imp 14008 89
imp 8662 14009
imp 14010 89
imp 14000 14011
imp 14012 89
imp 8657 5928
* 1817 2089
+ 14015 1
= 14016 5441
imp 14017 89
imp 8666 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
imp 8662 14023
imp 14024 89
imp 14014 14025
imp 14026 89
imp 7144 3582
imp 7131 14028
imp 8763 14029
imp 8749 14030
imp 8735 14031
imp 8721 14032
imp 8707 14033
imp 14027 14034
imp 14013 14035
imp 8656 14036
imp 13999 14037
imp 8580 14038
imp 8569 14039
imp 8244 14040
imp 8547 14041
all 14042
all 14043
all 14044
all 14045
all 14046
all 14047
all 14048
all 14049
all 14050
all 14051
all 14052
imp 8916 3357
imp 8905 14054
all 14055
all 14056
all 14057
imp 8947 7012
* 1934 2051
+ 14060 1
= 14061 6137
imp 14062 89
imp 8956 14063
imp 14064 89
imp 14065 89
all 14066
imp 14067 89
imp 8952 14068
imp 14069 89
imp 14059 14070
imp 14071 89
imp 7486 3583
imp 9053 14073
imp 9039 14074
imp 9025 14075
imp 9011 14076
imp 8997 14077
imp 8983 14078
imp 14072 14079
imp 8946 14080
imp 14058 14081
imp 8870 14082
imp 8859 14083
imp 8547 14084
imp 8837 14085
all 14086
all 14087
all 14088
all 14089
all 14090
all 14091
all 14092
all 14093
all 14094
all 14095
all 14096
all 14097
imp 9193 3357
imp 9182 14099
all 14100
all 14101
all 14102
+ 7969 1
= 14104 8287
imp 14105 89
all 14106
imp 14107 89
+ 8292 4365
= 17 14109
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
imp 14108 14114
imp 14115 89
imp 14116 89
imp 8284 14117
imp 14118 89
imp 14119 89
imp 232 14120
imp 14121 89
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
= 1934 0
imp 14129 2162
= 304 1802
imp 14131 89
all 14132
imp 14133 89
= 7 1787
imp 14135 89
all 14136
imp 14137 89
* 1802 2159
+ 14139 1
= 14140 6501
imp 14141 89
imp 14138 14142
imp 14143 89
imp 14144 89
all 14145
imp 14146 89
imp 14134 14147
imp 14148 89
imp 14130 14149
imp 14150 89
imp 14129 2187
* 1802 2161
+ 14153 1
= 14154 6137
imp 14155 89
imp 14138 14156
imp 14157 89
imp 14158 89
all 14159
imp 14160 89
imp 14134 14161
imp 14162 89
imp 14152 14163
imp 14164 89
imp 14129 2204
* 1802 1721
+ 14167 1
= 14168 5784
imp 14169 89
imp 14138 14170
imp 14171 89
imp 14172 89
all 14173
imp 14174 89
imp 14134 14175
imp 14176 89
imp 14166 14177
imp 14178 89
imp 14129 2219
* 1802 2203
+ 14181 1
= 14182 5441
imp 14183 89
imp 14138 14184
imp 14185 89
imp 14186 89
all 14187
imp 14188 89
imp 14134 14189
imp 14190 89
imp 14180 14191
imp 14192 89
imp 14129 2234
* 1802 1747
+ 14195 1
= 14196 5095
imp 14197 89
imp 14138 14198
imp 14199 89
imp 14200 89
all 14201
imp 14202 89
imp 14134 14203
imp 14204 89
imp 14194 14205
imp 14206 89
imp 14129 1615
* 1802 511
+ 14209 1
= 14210 4766
imp 14211 89
imp 14138 14212
imp 14213 89
imp 14214 89
all 14215
imp 14216 89
imp 14134 14217
imp 14218 89
imp 14208 14219
imp 14220 89
imp 14129 2264
* 1802 400
+ 14223 1
= 14224 4365
imp 14225 89
imp 14138 14226
imp 14227 89
imp 14228 89
all 14229
imp 14230 89
imp 14134 14231
imp 14232 89
imp 14222 14233
imp 14234 89
imp 14235 3584
imp 14221 14236
imp 14207 14237
imp 14193 14238
imp 14179 14239
imp 14165 14240
imp 14151 14241
imp 14128 14242
imp 14103 14243
imp 9147 14244
imp 9136 14245
imp 8837 14246
imp 9114 14247
all 14248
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
= 169 6868
imp 14262 89
all 14263
imp 14264 89
imp 14265 1741
all 14266
all 14267
s 6137
* 14269 5
s 14270
= 2059 14271
imp 14272 89
all 14273
imp 14274 89
* 1 14271
+ 14276 252
= 17 14277
imp 14278 89
all 14279
imp 14280 89
imp 14281 89
imp 14275 14282
imp 14283 89
imp 14284 89
imp 14268 14285
imp 14286 89
imp 14287 89
imp 232 14288
imp 14289 89
imp 14290 89
all 14291
imp 14292 89
imp 14293 89
all 14294
imp 14295 89
imp 9405 3357
imp 14296 14297
all 14298
all 14299
all 14300
= 2129 8590
imp 14302 89
all 14303
imp 14304 89
+ 8595 2127
= 17 14306
imp 14307 89
all 14308
imp 14309 89
imp 14310 89
imp 14305 14311
imp 14312 89
imp 14313 89
imp 8587 14314
imp 14315 89
imp 14316 89
imp 232 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
imp 9487 3584
imp 9476 14326
imp 9465 14327
imp 9454 14328
imp 9443 14329
imp 9432 14330
imp 9421 14331
imp 14325 14332
imp 14301 14333
imp 9394 14334
imp 9383 14335
imp 9114 14336
imp 9361 14337
all 14338
all 14339
all 14340
all 14341
all 14342
all 14343
all 14344
all 14345
all 14346
all 14347
all 14348
all 14349
all 14350
all 14351
imp 9125 8826
imp 8814 14353
imp 1775 14354
all 14355
all 14356
all 14357
all 14358
all 14359
all 14360
all 14361
all 14362
imp 11089 3357
imp 2088 14364
all 14365
all 14366
all 14367
= 2267 5095
imp 14369 89
imp 2173 14370
imp 14371 89
imp 14372 89
all 14373
imp 14374 89
imp 2168 14375
imp 14376 89
imp 2265 14377
imp 14378 89
imp 14379 3584
imp 9649 14380
imp 9638 14381
imp 9627 14382
imp 9616 14383
imp 9605 14384
imp 9594 14385
imp 2158 14386
imp 14368 14387
imp 14363 14388
imp 9572 14389
imp 9361 14390
imp 9550 14391
all 14392
all 14393
all 14394
all 14395
all 14396
all 14397
all 14398
all 14399
all 14400
all 14401
all 14402
all 14403
all 14404
all 14405
all 14406
imp 9723 9350
imp 9338 14408
imp 1775 14409
all 14410
all 14411
all 14412
all 14413
all 14414
all 14415
all 14416
all 14417
= 2252 5784
imp 14419 89
imp 2173 14420
imp 14421 89
imp 14422 89
all 14423
imp 14424 89
imp 2168 14425
imp 14426 89
imp 2250 14427
imp 14428 89
imp 14429 3585
imp 9800 14430
imp 9789 14431
imp 9778 14432
imp 9767 14433
imp 9756 14434
imp 2158 14435
imp 3577 14436
imp 9745 14437
imp 14418 14438
imp 9550 14439
imp 9712 14440
all 14441
all 14442
all 14443
all 14444
all 14445
all 14446
all 14447
all 14448
all 14449
all 14450
all 14451
all 14452
all 14453
all 14454
all 14455
all 14456
= 2237 6501
imp 14458 89
imp 2173 14459
imp 14460 89
imp 14461 89
all 14462
imp 14463 89
imp 2168 14464
imp 14465 89
imp 2235 14466
imp 14467 89
imp 14468 3586
imp 9951 14469
imp 9940 14470
imp 9929 14471
imp 9918 14472
imp 2158 14473
imp 3577 14474
imp 9907 14475
imp 9896 14476
imp 9712 14477
imp 9863 14478
all 14479
all 14480
all 14481
all 14482
all 14483
all 14484
all 14485
all 14486
all 14487
all 14488
all 14489
all 14490
all 14491
all 14492
all 14493
all 14494
all 14495
= 1816 9516
imp 14497 89
imp 1784 14498
imp 14499 89
imp 14500 89
all 14501
imp 14502 89
imp 1780 14503
imp 14504 89
imp 1814 14505
imp 14506 89
imp 14507 1910
imp 9885 14508
imp 9991 14509
imp 1775 14510
all 14511
all 14512
all 14513
all 14514
all 14515
all 14516
all 14517
all 14518
imp 9527 10036
imp 1775 14520
all 14521
all 14522
all 14523
all 14524
all 14525
all 14526
all 14527
all 14528
= 2222 7223
imp 14530 89
imp 2173 14531
imp 14532 89
imp 14533 89
all 14534
imp 14535 89
imp 2168 14536
imp 14537 89
imp 2220 14538
imp 14539 89
imp 14540 3587
imp 10079 14541
imp 10068 14542
imp 10057 14543
imp 2158 14544
imp 3577 14545
imp 14529 14546
imp 10035 14547
imp 10013 14548
imp 14519 14549
all 14550
all 14551
all 14552
all 14553
all 14554
all 14555
all 14556
all 14557
all 14558
all 14559
all 14560
all 14561
all 14562
all 14563
all 14564
all 14565
all 14566
all 14567
imp 9885 1958
imp 9991 14569
imp 1775 14570
all 14571
all 14572
all 14573
all 14574
all 14575
all 14576
all 14577
all 14578
imp 9840 10152
imp 1775 14580
all 14581
all 14582
all 14583
all 14584
all 14585
all 14586
all 14587
all 14588
imp 9885 2039
imp 2026 14590
imp 1775 14591
all 14592
all 14593
all 14594
all 14595
all 14596
all 14597
all 14598
all 14599
= 2207 7894
imp 14601 89
imp 2173 14602
imp 14603 89
imp 14604 89
all 14605
imp 14606 89
imp 2168 14607
imp 14608 89
imp 2205 14609
imp 14610 89
imp 14611 3588
imp 10184 14612
imp 10173 14613
imp 2158 14614
imp 3577 14615
imp 14600 14616
imp 14589 14617
imp 14579 14618
imp 10130 14619
all 14620
all 14621
all 14622
all 14623
all 14624
all 14625
all 14626
all 14627
all 14628
all 14629
all 14630
all 14631
all 14632
all 14633
all 14634
all 14635
all 14636
all 14637
all 14638
imp 10151 1911
imp 10224 14640
imp 1775 14641
all 14642
all 14643
all 14644
all 14645
all 14646
all 14647
all 14648
all 14649
imp 10119 1959
imp 1775 14651
all 14652
all 14653
all 14654
all 14655
all 14656
all 14657
all 14658
all 14659
= 2190 8513
imp 14661 89
imp 2173 14662
imp 14663 89
imp 14664 89
all 14665
imp 14666 89
imp 2168 14667
imp 14668 89
imp 2188 14669
imp 14670 89
imp 14671 3589
imp 10267 14672
imp 2158 14673
imp 3577 14674
imp 2050 14675
imp 10256 14676
imp 14660 14677
imp 14650 14678
all 14679
all 14680
all 14681
all 14682
all 14683
all 14684
all 14685
all 14686
all 14687
all 14688
all 14689
all 14690
all 14691
all 14692
all 14693
all 14694
all 14695
all 14696
all 14697
all 14698
v n54
= 1786 14700
imp 14701 89
imp 1784 14702
imp 14703 89
imp 14704 89
all 14705
imp 14706 89
imp 1780 14707
imp 14708 89
imp 1776 14709
imp 14710 89
imp 14711 1912
imp 1775 14712
all 14713
all 14714
all 14715
all 14716
all 14717
all 14718
all 14719
all 14720
= 1801 14700
imp 14722 89
imp 1784 14723
imp 14724 89
imp 14725 89
all 14726
imp 14727 89
imp 1780 14728
imp 14729 89
imp 1799 14730
imp 14731 89
imp 14732 2004
imp 1980 14733
imp 1775 14734
all 14735
all 14736
all 14737
all 14738
all 14739
all 14740
all 14741
all 14742
= 2175 9080
imp 14744 89
imp 2173 14745
imp 14746 89
imp 14747 89
all 14748
imp 14749 89
imp 2168 14750
imp 14751 89
imp 2163 14752
imp 14753 89
imp 14754 3590
imp 2158 14755
imp 3577 14756
imp 2050 14757
imp 14743 14758
imp 1969 14759
imp 14721 14760
all 14761
all 14762
all 14763
all 14764
all 14765
all 14766
all 14767
all 14768
all 14769
all 14770
all 14771
all 14772
all 14773
all 14774
all 14775
all 14776
all 14777
all 14778
all 14779
all 14780
all 14781
spec 3619 2051 3917
spec 14782 2191 14783
spec 14699 2060 14784
spec 14639 2089 14785
spec 14568 2238 14786
spec 14496 2130 14787
spec 14457 2127 14788
spec 14407 2169 14789
spec 14352 2164 14790
spec 14261 511 14791
spec 14098 309 14792
spec 14053 2203 14793
spec 13994 2159 14794
spec 13908 252 14795
spec 13785 112 14796
spec 13648 5 14797
spec 13497 400 14798
spec 13332 395 14799
spec 13179 1747 14800
spec 13037 2161 14801
spec 12896 127 14802
spec 12768 17 14803
spec 12640 1 14804
mp 4399 14805 3917
mp 1922 14806 3917
mp 4421 14807 3917
mp 4432 14808 3917
mp 12512 14809 3917
mp 4520 14810 3917
mp 12508 14811 3917
mp 12494 14812 3917
mp 12480 14813 3917
mp 12466 14814 3917
mp 12455 14815 3917
mp 12441 14816 3917
mp 12427 14817 3917
mp 4249 14818 3917
mp 4231 14819 3917
mp 4269 14820 3917
mp 4647 14821 3917
mp 4218 14822 3917
mp 4205 14823 3917
mp 2113 14824 3917
mp 12411 3917 3917
intro 14826
intro 14827
mp 12413 14825 14828
intro 14829
dne 14830
mp 12407 3917 3917
intro 14832
intro 14833
mp 12409 14831 14834
intro 14835
dne 14836
mp 12407 3917 14837
intro 14838
gen 14839
mp 3955 3957 14840
intro 14841
dne 14842
mp 12406 3917 14843
intro 14844
gen 14845
mp 12389 12405 14846
intro 14847
dne 14848
mp 12373 3917 14849
intro 14850
gen 14851
mp 3955 3957 14852
intro 14853
dne 14854
mp 12372 3917 14855
intro 14856
gen 14857
mp 12370 12371 14858
intro 14859
dne 14860
mp 12346 3917 14861
intro 14862
gen 14863
mp 3955 3957 14864
intro 14865
dne 14866
mp 12345 3917 14867
intro 14868
gen 14869
mp 12343 12344 14870
intro 14871
dne 14872
mp 12319 3917 14873
intro 14874
gen 14875
mp 3955 3957 14876
intro 14877
dne 14878
mp 12318 3917 14879
intro 14880
gen 14881
mp 12316 12317 14882
intro 14883
dne 14884
mp 12292 3917 14885
intro 14886
gen 14887
mp 3955 3957 14888
intro 14889
dne 14890
mp 12291 3917 14891
intro 14892
gen 14893
mp 12289 12290 14894
intro 14895
dne 14896
intro 14897
imp 191 505
+ 355 1
= 14900 2161
imp 14901 89
imp 292 14902
imp 14903 89
imp 14904 89
all 14905
imp 14906 89
imp 308 14907
imp 14908 89
imp 14899 14909
imp 14910 89
= 2301 1750
imp 14912 89
all 14913
imp 14914 89
+ 1755 395
= 17 14916
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
imp 14915 14921
imp 14922 89
imp 14923 89
imp 1744 14924
imp 14925 89
imp 14926 89
imp 232 14927
imp 14928 89
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
all 14933
imp 14934 89
= 330 1750
imp 14936 89
all 14937
imp 14938 89
+ 1755 112
= 17 14940
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
imp 14939 14945
imp 14946 89
imp 14947 89
imp 1744 14948
imp 14949 89
imp 14950 89
imp 232 14951
imp 14952 89
imp 14953 89
all 14954
imp 14955 89
imp 14956 89
all 14957
imp 14958 89
imp 14959 3227
imp 14935 14960
= 169 2161
imp 14962 89
all 14963
imp 14964 89
imp 14965 1741
all 14966
all 14967
* 4252 5
s 14969
= 563 14970
imp 14971 89
all 14972
imp 14973 89
* 1 14970
+ 14975 127
= 17 14976
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
imp 14974 14981
imp 14982 89
imp 14983 89
imp 14968 14984
imp 14985 89
imp 14986 89
imp 232 14987
imp 14988 89
imp 14989 89
all 14990
imp 14991 89
imp 14992 89
all 14993
imp 14994 89
= 330 14970
imp 14996 89
all 14997
imp 14998 89
+ 14975 112
= 17 15000
imp 15001 89
all 15002
imp 15003 89
imp 15004 89
imp 14999 15005
imp 15006 89
imp 15007 89
imp 14968 15008
imp 15009 89
imp 15010 89
imp 232 15011
imp 15012 89
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
all 15017
imp 15018 89
imp 15019 104
imp 14995 15020
all 15021
imp 11249 2469
imp 15023 89
imp 15024 89
imp 232 15025
imp 15026 89
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
all 15031
imp 15032 89
imp 11260 104
imp 15033 15034
all 15035
all 15036
spec 2485 216 3917
spec 15037 395 15038
spec 15022 17 15039
spec 14961 252 15040
mp 3288 15041 3917
mp 3264 15042 3917
subst 14911 17 252 15043 3917
mp 12274 14898 15044
intro 15045
intro 15046
intro 15047
intro 15048
intro 15049
intro 15050
gen 15051
gen 15052
gen 15053
gen 15054
gen 15055
gen 15056
intro 15057
intro 15058
intro 15059
intro 15060
intro 15061
gen 15062
gen 15063
gen 15064
gen 15065
gen 15066
gen 15067
gen 15068
gen 15069
mp 3913 12261 15070
intro 15071
= 12263 2161
imp 15073 89
imp 2986 15074
imp 15075 89
imp 15076 89
all 15077
imp 15078 89
imp 2982 15079
imp 15080 89
imp 12262 15081
imp 15082 89
= 12303 2164
imp 15084 89
imp 12301 15085
imp 15086 89
imp 15087 89
all 15088
imp 15089 89
imp 12297 15090
imp 15091 89
imp 12293 15092
imp 15093 89
imp 15094 89
all 15095
spec 4137 309 4138
= 12330 2169
imp 15098 89
imp 12328 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
imp 12324 15104
imp 15105 89
imp 12320 15106
imp 15107 89
imp 15108 89
all 15109
spec 4177 511 4178
= 12357 2127
imp 15112 89
imp 12355 15113
imp 15114 89
imp 15115 89
all 15116
imp 15117 89
imp 12351 15118
imp 15119 89
imp 12347 15120
imp 15121 89
imp 15122 89
all 15123
spec 12403 2203 12404
= 127 395
imp 15126 89
imp 12407 15127
imp 15128 89
imp 15129 89
imp 5366 15130
= 4532 2238
imp 15132 89
imp 4530 15133
imp 15134 89
imp 15135 89
all 15136
imp 15137 89
imp 4526 15138
imp 15139 89
imp 4522 15140
imp 15141 89
= 12430 2089
imp 15143 89
imp 4530 15144
imp 15145 89
imp 15146 89
all 15147
imp 15148 89
imp 4526 15149
imp 15150 89
imp 12428 15151
imp 15152 89
= 12444 2060
imp 15154 89
imp 4530 15155
imp 15156 89
imp 15157 89
all 15158
imp 15159 89
imp 4526 15160
imp 15161 89
imp 12442 15162
imp 15163 89
= 12483 2191
imp 15165 89
imp 4530 15166
imp 15167 89
imp 15168 89
all 15169
imp 15170 89
imp 4526 15171
imp 15172 89
imp 12481 15173
imp 15174 89
= 12469 2051
imp 15176 89
imp 4530 15177
imp 15178 89
imp 15179 89
all 15180
imp 15181 89
imp 4526 15182
imp 15183 89
imp 12467 15184
imp 15185 89
= 12547 4433
imp 15187 89
imp 4930 15188
imp 15189 89
imp 15190 89
all 15191
imp 15192 89
imp 4926 15193
imp 15194 89
imp 12545 15195
imp 15196 89
= 12533 2051
imp 15198 89
imp 4930 15199
imp 15200 89
imp 15201 89
all 15202
imp 15203 89
imp 4926 15204
imp 15205 89
imp 12531 15206
imp 15207 89
= 12572 2191
imp 15209 89
imp 4930 15210
imp 15211 89
imp 15212 89
all 15213
imp 15214 89
imp 4926 15215
imp 15216 89
imp 12570 15217
imp 15218 89
= 12586 2060
imp 15220 89
imp 4930 15221
imp 15222 89
imp 15223 89
all 15224
imp 15225 89
imp 4926 15226
imp 15227 89
imp 12584 15228
imp 15229 89
= 4932 2089
imp 15231 89
imp 4930 15232
imp 15233 89
imp 15234 89
all 15235
imp 15236 89
imp 4926 15237
imp 15238 89
imp 4922 15239
imp 15240 89
= 112 511
= 252 309
imp 15243 89
imp 12614 15244
imp 15245 89
imp 15246 89
imp 15242 15247
imp 15248 89
imp 4729 15249
imp 5047 15250
imp 3191 15251
imp 4717 15252
imp 4704 15253
imp 4667 15254
imp 4686 15255
imp 12611 15256
imp 15241 15257
imp 15230 15258
imp 15219 15259
imp 15208 15260
imp 15197 15261
imp 12530 15262
imp 4920 15263
imp 12516 15264
imp 4833 15265
imp 4822 15266
imp 4399 15267
imp 4800 15268
= 12675 2027
imp 15270 89
imp 5248 15271
imp 15272 89
imp 15273 89
all 15274
imp 15275 89
imp 5244 15276
imp 15277 89
imp 12673 15278
imp 15279 89
= 12661 4433
imp 15281 89
imp 5248 15282
imp 15283 89
imp 15284 89
all 15285
imp 15286 89
imp 5244 15287
imp 15288 89
imp 12659 15289
imp 15290 89
= 12700 2051
imp 15292 89
imp 5248 15293
imp 15294 89
imp 15295 89
all 15296
imp 15297 89
imp 5244 15298
imp 15299 89
imp 12698 15300
imp 15301 89
= 12714 2191
imp 15303 89
imp 5248 15304
imp 15305 89
imp 15306 89
all 15307
imp 15308 89
imp 5244 15309
imp 15310 89
imp 12712 15311
imp 15312 89
= 5250 2060
imp 15314 89
imp 5248 15315
imp 15316 89
imp 15317 89
all 15318
imp 15319 89
imp 5244 15320
imp 15321 89
imp 5240 15322
imp 15323 89
= 5 2169
imp 1616 15325
= 1645 2127
imp 15327 89
all 15328
imp 15329 89
imp 15330 89
imp 1644 15331
imp 15332 89
imp 1622 15333
imp 15334 89
imp 15326 15335
imp 15336 89
= 127 1747
= 5 1721
= 395 400
imp 15340 89
imp 15339 15341
imp 15342 89
imp 15343 89
imp 15338 15344
imp 15345 89
imp 1871 15346
imp 15337 15347
imp 4218 15348
imp 4231 15349
imp 4249 15350
imp 4289 15351
imp 4269 15352
imp 12739 15353
imp 15324 15354
imp 15313 15355
imp 15302 15356
imp 15291 15357
imp 15280 15358
imp 12658 15359
imp 5238 15360
imp 12644 15361
imp 5162 15362
imp 5151 15363
imp 4800 15364
imp 5129 15365
all 15366
= 12803 1992
imp 15368 89
imp 5594 15369
imp 15370 89
imp 15371 89
all 15372
imp 15373 89
imp 5590 15374
imp 15375 89
imp 12801 15376
imp 15377 89
= 12789 2027
imp 15379 89
imp 5594 15380
imp 15381 89
imp 15382 89
all 15383
imp 15384 89
imp 5590 15385
imp 15386 89
imp 12787 15387
imp 15388 89
= 12828 4433
imp 15390 89
imp 5594 15391
imp 15392 89
imp 15393 89
all 15394
imp 15395 89
imp 5590 15396
imp 15397 89
imp 12826 15398
imp 15399 89
= 12842 2051
imp 15401 89
imp 5594 15402
imp 15403 89
imp 15404 89
all 15405
imp 15406 89
imp 5590 15407
imp 15408 89
imp 12840 15409
imp 15410 89
= 5596 2191
imp 15412 89
imp 5594 15413
imp 15414 89
imp 15415 89
all 15416
imp 15417 89
imp 5590 15418
imp 15419 89
imp 5586 15420
imp 15421 89
imp 1616 3550
= 1628 309
imp 15424 89
all 15425
imp 15426 89
imp 15427 89
imp 1626 15428
imp 15429 89
imp 1622 15430
imp 15431 89
imp 15423 15432
imp 15433 89
= 5 2127
imp 1616 15435
= 1645 2130
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
imp 1644 15441
imp 15442 89
imp 1622 15443
imp 15444 89
imp 15436 15445
imp 15446 89
= 309 511
imp 15448 89
imp 11585 15449
imp 15450 89
imp 15451 89
imp 6445 15452
imp 15453 89
imp 5404 15454
imp 15447 15455
imp 15434 15456
imp 4704 15457
imp 4686 15458
imp 4647 15459
imp 4667 15460
imp 12867 15461
imp 15422 15462
imp 15411 15463
imp 15400 15464
imp 15389 15465
imp 15378 15466
imp 12786 15467
imp 5584 15468
imp 12772 15469
imp 5508 15470
imp 5497 15471
imp 5129 15472
imp 5475 15473
all 15474
all 15475
= 12931 1946
imp 15477 89
imp 5937 15478
imp 15479 89
imp 15480 89
all 15481
imp 15482 89
imp 5933 15483
imp 15484 89
imp 12929 15485
imp 15486 89
= 12917 1992
imp 15488 89
imp 5937 15489
imp 15490 89
imp 15491 89
all 15492
imp 15493 89
imp 5933 15494
imp 15495 89
imp 12915 15496
imp 15497 89
= 12956 2027
imp 15499 89
imp 5937 15500
imp 15501 89
imp 15502 89
all 15503
imp 15504 89
imp 5933 15505
imp 15506 89
imp 12954 15507
imp 15508 89
= 12970 4433
imp 15510 89
imp 5937 15511
imp 15512 89
imp 15513 89
all 15514
imp 15515 89
imp 5933 15516
imp 15517 89
imp 12968 15518
imp 15519 89
= 5939 2051
imp 15521 89
imp 5937 15522
imp 15523 89
imp 15524 89
all 15525
imp 15526 89
imp 5933 15527
imp 15528 89
imp 5929 15529
imp 15530 89
imp 1616 15242
= 2342 1747
imp 15533 89
all 15534
imp 15535 89
imp 15536 89
imp 2341 15537
imp 15538 89
imp 1622 15539
imp 15540 89
imp 15532 15541
imp 15542 89
= 17 309
imp 1616 15544
= 1628 400
imp 15546 89
all 15547
imp 15548 89
imp 15549 89
imp 1626 15550
imp 15551 89
imp 1622 15552
imp 15553 89
imp 15545 15554
imp 15555 89
= 5 2130
imp 1616 15557
= 1645 2238
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
imp 1644 15563
imp 15564 89
imp 1622 15565
imp 15566 89
imp 15558 15567
imp 15568 89
= 5 2159
imp 2336 89
imp 15570 15571
imp 15572 89
imp 15573 89
imp 6804 15574
imp 15575 89
imp 5747 15576
imp 15569 15577
imp 15556 15578
imp 15543 15579
imp 4269 15580
imp 5047 15581
imp 4289 15582
imp 12995 15583
imp 15531 15584
imp 15520 15585
imp 15509 15586
imp 15498 15587
imp 15487 15588
imp 12914 15589
imp 5927 15590
imp 12900 15591
imp 5851 15592
imp 5840 15593
imp 5475 15594
imp 5818 15595
all 15596
all 15597
all 15598
= 13073 1817
imp 15600 89
imp 6290 15601
imp 15602 89
imp 15603 89
all 15604
imp 15605 89
imp 6286 15606
imp 15607 89
imp 13071 15608
imp 15609 89
= 13059 1946
imp 15611 89
imp 6290 15612
imp 15613 89
imp 15614 89
all 15615
imp 15616 89
imp 6286 15617
imp 15618 89
imp 13057 15619
imp 15620 89
= 13098 1992
imp 15622 89
imp 6290 15623
imp 15624 89
imp 15625 89
all 15626
imp 15627 89
imp 6286 15628
imp 15629 89
imp 13096 15630
imp 15631 89
= 13112 2027
imp 15633 89
imp 6290 15634
imp 15635 89
imp 15636 89
all 15637
imp 15638 89
imp 6286 15639
imp 15640 89
imp 13110 15641
imp 15642 89
= 6292 4433
imp 15644 89
imp 6290 15645
imp 15646 89
imp 15647 89
all 15648
imp 15649 89
imp 6286 15650
imp 15651 89
imp 6282 15652
imp 15653 89
= 127 1721
imp 1616 15655
= 2324 2161
imp 15657 89
all 15658
imp 15659 89
imp 15660 89
imp 2323 15661
imp 15662 89
imp 1622 15663
imp 15664 89
imp 15656 15665
imp 15666 89
= 5 2238
imp 1616 15668
= 1645 2089
imp 15670 89
all 15671
imp 15672 89
imp 15673 89
imp 1644 15674
imp 15675 89
imp 1622 15676
imp 15677 89
imp 15669 15678
imp 15679 89
imp 10687 3552
imp 15681 89
imp 15682 89
imp 7171 15683
imp 15684 89
imp 6103 15685
imp 15680 15686
imp 5378 15687
imp 2353 15688
imp 15667 15689
imp 5365 15690
imp 4647 15691
imp 13137 15692
imp 15654 15693
imp 15643 15694
imp 15632 15695
imp 15621 15696
imp 15610 15697
imp 13056 15698
imp 6280 15699
imp 13042 15700
imp 6204 15701
imp 6193 15702
imp 5818 15703
imp 6171 15704
all 15705
all 15706
all 15707
all 15708
= 13215 1934
imp 15710 89
imp 6654 15711
imp 15712 89
imp 15713 89
all 15714
imp 15715 89
imp 6650 15716
imp 15717 89
imp 13213 15718
imp 15719 89
= 13201 1817
imp 15721 89
imp 6654 15722
imp 15723 89
imp 15724 89
all 15725
imp 15726 89
imp 6650 15727
imp 15728 89
imp 13199 15729
imp 15730 89
= 13240 1946
imp 15732 89
imp 6654 15733
imp 15734 89
imp 15735 89
all 15736
imp 15737 89
imp 6650 15738
imp 15739 89
imp 13238 15740
imp 15741 89
= 13254 1992
imp 15743 89
imp 6654 15744
imp 15745 89
imp 15746 89
all 15747
imp 15748 89
imp 6650 15749
imp 15750 89
imp 13252 15751
imp 15752 89
= 6656 2027
imp 15754 89
imp 6654 15755
imp 15756 89
imp 15757 89
all 15758
imp 15759 89
imp 6650 15760
imp 15761 89
imp 6646 15762
imp 15763 89
= 127 2161
imp 1616 15765
= 2324 2159
imp 15767 89
all 15768
imp 15769 89
imp 15770 89
imp 2323 15771
imp 15772 89
imp 1622 15773
imp 15774 89
imp 15766 15775
imp 15776 89
= 5 2089
imp 1616 15778
= 1645 2060
imp 15780 89
all 15781
imp 15782 89
imp 15783 89
imp 1644 15784
imp 15785 89
imp 1622 15786
imp 15787 89
imp 15779 15788
imp 15789 89
imp 15790 13308
imp 2366 15791
imp 5722 15792
imp 15777 15793
imp 6418 15794
imp 5047 15795
imp 13279 15796
imp 15764 15797
imp 15753 15798
imp 15742 15799
imp 15731 15800
imp 15720 15801
imp 13198 15802
imp 6644 15803
imp 13184 15804
imp 6568 15805
imp 6557 15806
imp 6171 15807
imp 6535 15808
all 15809
all 15810
all 15811
all 15812
all 15813
= 13368 1802
imp 15815 89
imp 7021 15816
imp 15817 89
imp 15818 89
all 15819
imp 15820 89
imp 7017 15821
imp 15822 89
imp 13366 15823
imp 15824 89
= 13354 1934
imp 15826 89
imp 7021 15827
imp 15828 89
imp 15829 89
all 15830
imp 15831 89
imp 7017 15832
imp 15833 89
imp 13352 15834
imp 15835 89
= 13393 1817
imp 15837 89
imp 7021 15838
imp 15839 89
imp 15840 89
all 15841
imp 15842 89
imp 7017 15843
imp 15844 89
imp 13391 15845
imp 15846 89
= 13407 1946
imp 15848 89
imp 7021 15849
imp 15850 89
imp 15851 89
all 15852
imp 15853 89
imp 7017 15854
imp 15855 89
imp 13405 15856
imp 15857 89
= 7023 1992
imp 15859 89
imp 7021 15860
imp 15861 89
imp 15862 89
all 15863
imp 15864 89
imp 7017 15865
imp 15866 89
imp 7013 15867
imp 15868 89
= 5 2060
imp 1616 15870
= 1645 2191
imp 15872 89
all 15873
imp 15874 89
imp 15875 89
imp 1644 15876
imp 15877 89
imp 1622 15878
imp 15879 89
imp 15871 15880
imp 15881 89
imp 15882 13472
imp 6091 15883
imp 6078 15884
imp 6065 15885
imp 6777 15886
imp 13445 15887
imp 13432 15888
imp 15869 15889
imp 15858 15890
imp 15847 15891
imp 15836 15892
imp 15825 15893
imp 13351 15894
imp 7011 15895
imp 13337 15896
imp 6935 15897
imp 6924 15898
imp 6535 15899
imp 6902 15900
all 15901
all 15902
all 15903
all 15904
all 15905
all 15906
= 13533 1787
imp 15908 89
imp 7376 15909
imp 15910 89
imp 15911 89
all 15912
imp 15913 89
imp 7372 15914
imp 15915 89
imp 13531 15916
imp 15917 89
= 13519 1802
imp 15919 89
imp 7376 15920
imp 15921 89
imp 15922 89
all 15923
imp 15924 89
imp 7372 15925
imp 15926 89
imp 13517 15927
imp 15928 89
= 13558 1934
imp 15930 89
imp 7376 15931
imp 15932 89
imp 15933 89
all 15934
imp 15935 89
imp 7372 15936
imp 15937 89
imp 13556 15938
imp 15939 89
= 13572 1817
imp 15941 89
imp 7376 15942
imp 15943 89
imp 15944 89
all 15945
imp 15946 89
imp 7372 15947
imp 15948 89
imp 13570 15949
imp 15950 89
= 7378 1946
imp 15952 89
imp 7376 15953
imp 15954 89
imp 15955 89
all 15956
imp 15957 89
imp 7372 15958
imp 15959 89
imp 7368 15960
imp 15961 89
= 5 2191
imp 1616 15963
= 1645 2051
imp 15965 89
all 15966
imp 15967 89
imp 15968 89
imp 1644 15969
imp 15970 89
imp 1622 15971
imp 15972 89
imp 15964 15973
imp 15974 89
imp 15975 3578
imp 6457 15976
imp 6444 15977
imp 6431 15978
imp 7144 15979
imp 13596 15980
imp 7473 15981
imp 15962 15982
imp 15951 15983
imp 15940 15984
imp 15929 15985
imp 15918 15986
imp 13516 15987
imp 7366 15988
imp 13502 15989
imp 7290 15990
imp 7279 15991
imp 6902 15992
imp 7257 15993
all 15994
all 15995
all 15996
all 15997
all 15998
all 15999
all 16000
= 13684 4365
imp 16002 89
imp 7718 16003
imp 16004 89
imp 16005 89
all 16006
imp 16007 89
imp 7714 16008
imp 16009 89
imp 13682 16010
imp 16011 89
= 13670 1787
imp 16013 89
imp 7718 16014
imp 16015 89
imp 16016 89
all 16017
imp 16018 89
imp 7714 16019
imp 16020 89
imp 13668 16021
imp 16022 89
= 13709 1802
imp 16024 89
imp 7718 16025
imp 16026 89
imp 16027 89
all 16028
imp 16029 89
imp 7714 16030
imp 16031 89
imp 13707 16032
imp 16033 89
imp 7709 2187
* 2027 2161
+ 16036 1
= 16037 1934
imp 16038 89
imp 7718 16039
imp 16040 89
imp 16041 89
all 16042
imp 16043 89
imp 7714 16044
imp 16045 89
imp 16035 16046
imp 16047 89
imp 6816 3579
imp 6803 16049
imp 6790 16050
imp 7499 16051
imp 13733 16052
imp 7815 16053
imp 7801 16054
imp 16048 16055
imp 16034 16056
imp 16023 16057
imp 16012 16058
imp 13667 16059
imp 7708 16060
imp 13653 16061
imp 7632 16062
imp 7621 16063
imp 7257 16064
imp 7599 16065
all 16066
all 16067
all 16068
all 16069
all 16070
all 16071
all 16072
all 16073
= 13821 4766
imp 16075 89
imp 8047 16076
imp 16077 89
imp 16078 89
all 16079
imp 16080 89
imp 8043 16081
imp 16082 89
imp 13819 16083
imp 16084 89
= 13807 4365
imp 16086 89
imp 8047 16087
imp 16088 89
imp 16089 89
all 16090
imp 16091 89
imp 8043 16092
imp 16093 89
imp 13805 16094
imp 16095 89
imp 8038 4521
* 1992 2169
+ 16098 1
= 16099 1787
imp 16100 89
imp 8047 16101
imp 16102 89
imp 16103 89
all 16104
imp 16105 89
imp 8043 16106
imp 16107 89
imp 16097 16108
imp 16109 89
imp 7170 3580
imp 7157 16111
imp 7841 16112
imp 13856 16113
imp 8144 16114
imp 8130 16115
imp 8116 16116
imp 16110 16117
imp 16096 16118
imp 16085 16119
imp 13804 16120
imp 8037 16121
imp 13790 16122
imp 7961 16123
imp 7950 16124
imp 7599 16125
imp 7928 16126
all 16127
all 16128
all 16129
all 16130
all 16131
all 16132
all 16133
all 16134
all 16135
= 13944 5095
imp 16137 89
imp 8363 16138
imp 16139 89
imp 16140 89
all 16141
imp 16142 89
imp 8359 16143
imp 16144 89
imp 13942 16145
imp 16146 89
= 13930 4766
imp 16148 89
imp 8363 16149
imp 16150 89
imp 16151 89
all 16152
imp 16153 89
imp 8359 16154
imp 16155 89
imp 13928 16156
imp 16157 89
imp 7512 3581
imp 8170 16159
imp 6764 16160
imp 8460 16161
imp 8446 16162
imp 8432 16163
imp 8418 16164
imp 16158 16165
imp 16147 16166
imp 13927 16167
imp 8353 16168
imp 13913 16169
imp 8277 16170
imp 8266 16171
imp 7928 16172
imp 8244 16173
all 16174
all 16175
all 16176
all 16177
all 16178
all 16179
all 16180
all 16181
all 16182
all 16183
imp 8657 7367
* 1817 4433
+ 16186 1
= 16187 5441
imp 16188 89
imp 8666 16189
imp 16190 89
imp 16191 89
all 16192
imp 16193 89
imp 8662 16194
imp 16195 89
imp 16185 16196
imp 16197 89
imp 8486 3582
imp 7131 16199
imp 8763 16200
imp 8749 16201
imp 8735 16202
imp 8721 16203
imp 8707 16204
imp 16198 16205
imp 14013 16206
imp 8656 16207
imp 13999 16208
imp 8580 16209
imp 8569 16210
imp 8244 16211
imp 8547 16212
all 16213
all 16214
all 16215
all 16216
all 16217
all 16218
all 16219
all 16220
all 16221
all 16222
all 16223
spec 14098 2203 14792
spec 16224 309 16225
spec 16184 252 16226
spec 16136 112 16227
spec 16074 2159 16228
spec 16001 5 16229
spec 15907 400 16230
spec 15814 1747 16231
spec 15709 395 16232
spec 15599 127 16233
spec 15476 17 16234
spec 15367 2161 16235
spec 15269 1 16236
mp 4399 16237 3917
mp 1922 16238 3917
mp 4421 16239 3917
mp 4432 16240 3917
mp 12512 16241 3917
mp 4520 16242 3917
mp 12508 16243 3917
mp 15186 16244 3917
mp 15175 16245 3917
mp 15164 16246 3917
mp 15153 16247 3917
mp 15142 16248 3917
mp 12427 16249 3917
mp 4249 16250 3917
mp 4269 16251 3917
mp 4231 16252 3917
mp 4218 16253 3917
mp 4205 16254 3917
mp 4647 16255 3917
mp 2113 16256 3917
mp 15129 3917 3917
intro 16258
intro 16259
mp 15131 16257 16260
intro 16261
dne 16262
mp 15128 16263 14834
intro 16264
dne 16265
mp 12407 3917 16266
intro 16267
gen 16268
mp 3955 3957 16269
intro 16270
dne 16271
mp 12406 3917 16272
intro 16273
gen 16274
mp 12389 12405 16275
intro 16276
dne 16277
mp 12373 3917 16278
intro 16279
gen 16280
mp 3955 3957 16281
intro 16282
dne 16283
mp 12372 3917 16284
intro 16285
gen 16286
mp 15124 15125 16287
intro 16288
dne 16289
mp 12346 3917 16290
intro 16291
gen 16292
mp 3955 3957 16293
intro 16294
dne 16295
mp 12345 3917 16296
intro 16297
gen 16298
mp 15110 15111 16299
intro 16300
dne 16301
mp 12319 3917 16302
intro 16303
gen 16304
mp 3955 3957 16305
intro 16306
dne 16307
mp 12318 3917 16308
intro 16309
gen 16310
mp 15096 15097 16311
intro 16312
dne 16313
mp 12292 3917 16314
intro 16315
gen 16316
mp 3955 3957 16317
intro 16318
dne 16319
mp 12291 3917 16320
intro 16321
gen 16322
mp 12289 12290 16323
intro 16324
dne 16325
intro 16326
= 14900 2159
imp 16328 89
imp 292 16329
imp 16330 89
imp 16331 89
all 16332
imp 16333 89
imp 308 16334
imp 16335 89
imp 14899 16336
imp 16337 89
subst 16338 17 252 15043 3917
mp 15083 16327 16339
intro 16340
intro 16341
intro 16342
intro 16343
intro 16344
intro 16345
gen 16346
gen 16347
gen 16348
gen 16349
gen 16350
gen 16351
intro 16352
intro 16353
intro 16354
intro 16355
intro 16356
gen 16357
gen 16358
gen 16359
gen 16360
gen 16361
gen 16362
gen 16363
gen 16364
mp 3879 15072 16365
intro 16366
= 2301 127
imp 16368 89
all 16369
imp 16370 89
imp 4729 191
imp 3496 16372
imp 16371 16373
imp 3485 16374
= 169 1747
imp 16376 89
all 16377
imp 16378 89
imp 16379 1741
all 16380
all 16381
* 2952 5
s 16383
= 2282 16384
imp 16385 89
all 16386
imp 16387 89
* 1 16384
+ 16389 309
= 17 16390
imp 16391 89
all 16392
imp 16393 89
imp 16394 89
imp 16388 16395
imp 16396 89
imp 16397 89
imp 16382 16398
imp 16399 89
imp 16400 89
imp 232 16401
imp 16402 89
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
all 16407
imp 16408 89
= 2282 252
imp 16410 89
all 16411
imp 16412 89
imp 1463 393
= 7 395
imp 16415 89
all 16416
imp 16417 89
* 252 17
+ 16419 1
= 16420 309
imp 16421 89
imp 16418 16422
imp 16423 89
imp 16424 89
all 16425
imp 16426 89
imp 2593 16427
imp 16428 89
imp 16414 16429
imp 16430 89
imp 16431 3357
imp 16413 16432
imp 16409 16433
all 16434
= 2953 112
imp 16436 89
all 16437
imp 16438 89
imp 3299 3357
imp 16439 16440
imp 3288 16441
all 16442
all 16443
= 1746 112
imp 16445 89
all 16446
imp 16447 89
imp 3432 3357
imp 16448 16449
imp 2859 16450
all 16451
all 16452
all 16453
spec 3834 127 3917
spec 16454 112 16455
spec 16444 17 16456
spec 16435 5 16457
spec 16375 1 16458
mp 2859 16459 3917
= 330 3460
imp 16461 89
all 16462
imp 16463 89
+ 3465 112
= 17 16465
imp 16466 89
all 16467
imp 16468 89
imp 16469 89
imp 16464 16470
imp 16471 89
imp 16472 89
imp 3458 16473
imp 16474 89
imp 16475 89
imp 232 16476
imp 16477 89
imp 16478 89
all 16479
imp 16480 89
imp 16481 89
all 16482
imp 16483 89
= 2301 5
imp 16485 89
all 16486
imp 16487 89
imp 16484 16488
spec 16489 17 3917
mp 2859 16490 3917
mp 3828 16460 16491
mp 2870 16492 3917
mp 2113 16493 3917
intro 16494
intro 16495
intro 16496
gen 16497
gen 16498
gen 16499
intro 16500
gen 16501
gen 16502
mp 3844 16367 16503
intro 16504
imp 1616 191
= 1860 0
imp 16507 89
all 16508
imp 16509 89
imp 16510 89
imp 1859 16511
imp 16512 89
imp 1622 16513
imp 16514 89
imp 16506 16515
imp 16516 89
imp 16517 191
spec 1613 216 3917
spec 16518 1 16519
imp 1616 104
= 1645 5
imp 16522 89
all 16523
imp 16524 89
imp 16525 89
imp 1644 16526
imp 16527 89
imp 1622 16528
imp 16529 89
imp 16521 16530
imp 16531 89
imp 505 297
* 112 0
+ 16534 1
= 16535 252
imp 16536 89
imp 1360 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
imp 499 16542
imp 16543 89
imp 16533 16544
imp 16545 89
= 1563 395
imp 16547 89
imp 1561 16548
imp 16549 89
imp 16550 89
all 16551
imp 16552 89
imp 945 16553
imp 16554 89
imp 3958 16555
imp 16556 89
imp 16557 1569
imp 3496 16558
* 252 5
+ 16560 1
= 16561 309
imp 16562 89
imp 16418 16563
imp 16564 89
imp 16565 89
all 16566
imp 16567 89
imp 2593 16568
imp 16569 89
imp 1501 16570
imp 16571 89
imp 16572 104
imp 16431 16573
all 16574
= 2751 400
imp 16576 89
imp 1360 16577
imp 16578 89
imp 16579 89
all 16580
imp 16581 89
imp 499 16582
imp 16583 89
imp 2880 16584
imp 16585 89
imp 16586 104
imp 3299 16587
all 16588
all 16589
spec 2894 127 3917
spec 16590 17 16591
spec 16575 5 16592
spec 16559 0 16593
mp 2870 16594 3917
* 17 0
+ 16596 127
= 16597 127
imp 16598 89
imp 3828 16599
imp 16600 89
imp 1442 297
* 127 0
+ 16603 1
= 16604 395
imp 16605 89
imp 1561 16606
imp 16607 89
imp 16608 89
all 16609
imp 16610 89
imp 945 16611
imp 16612 89
imp 16602 16613
imp 16614 89
imp 16539 16615
imp 16550 16431
all 16617
= 1343 309
imp 16619 89
imp 1000 16620
imp 16621 89
imp 16622 3299
all 16623
all 16624
spec 1376 127 3917
spec 16625 17 16626
spec 16618 0 16627
spec 16616 127 16628
mp 3828 3917 3917
+ 16534 252
= 16631 1
+ 0 127
spec 3 127 3917
+ 1 252
= 16631 16635
mul0 17
law 16637
refl 16597
law 16639
subst 16636 16596 0 16638 16640
subst 16632 16633 127 16634 16641
mp 16598 16630 16642
intro 16643
mp 16601 16629 16644
mp 16546 16595 16645
subst 16532 5 0 16646 3917
mp 16517 16520 16647
intro 16648
intro 16649
intro 16650
intro 16651
gen 16652
gen 16653
gen 16654
gen 16655
gen 16656
mp 3835 16505 16657
intro 16658
= 12263 2159
imp 16660 89
imp 2986 16661
imp 16662 89
imp 16663 89
all 16664
imp 16665 89
imp 2982 16666
imp 16667 89
imp 12262 16668
imp 16669 89
= 12276 2159
imp 16671 89
imp 1784 16672
imp 16673 89
imp 16674 89
all 16675
imp 16676 89
imp 1780 16677
imp 16678 89
imp 12275 16679
imp 16680 89
imp 16681 89
all 16682
spec 4097 252 4098
imp 5366 15127
imp 16685 89
imp 16686 89
imp 12407 16687
= 4532 2089
imp 16689 89
imp 4530 16690
imp 16691 89
imp 16692 89
all 16693
imp 16694 89
imp 4526 16695
imp 16696 89
imp 4522 16697
imp 16698 89
= 12497 2051
imp 16700 89
imp 4530 16701
imp 16702 89
imp 16703 89
all 16704
imp 16705 89
imp 4526 16706
imp 16707 89
imp 12495 16708
imp 16709 89
= 12469 4433
imp 16711 89
imp 4530 16712
imp 16713 89
imp 16714 89
all 16715
imp 16716 89
imp 4526 16717
imp 16718 89
imp 12467 16719
imp 16720 89
= 12547 2027
imp 16722 89
imp 4930 16723
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
imp 4926 16728
imp 16729 89
imp 12545 16730
imp 16731 89
= 12519 4433
imp 16733 89
imp 4930 16734
imp 16735 89
imp 16736 89
all 16737
imp 16738 89
imp 4926 16739
imp 16740 89
imp 12517 16741
imp 16742 89
= 4932 2060
imp 16744 89
imp 4930 16745
imp 16746 89
imp 16747 89
all 16748
imp 16749 89
imp 4926 16750
imp 16751 89
imp 4922 16752
imp 16753 89
imp 15242 15244
imp 16755 89
imp 16756 89
imp 12614 16757
imp 16758 89
imp 4729 16759
imp 3191 16760
imp 5047 16761
imp 4717 16762
imp 4704 16763
imp 4686 16764
imp 4667 16765
imp 12611 16766
imp 12597 16767
imp 16754 16768
imp 15219 16769
imp 15208 16770
imp 16743 16771
imp 16732 16772
imp 4920 16773
imp 12516 16774
imp 4833 16775
imp 4822 16776
imp 4399 16777
imp 4800 16778
= 12675 1992
imp 16780 89
imp 5248 16781
imp 16782 89
imp 16783 89
all 16784
imp 16785 89
imp 5244 16786
imp 16787 89
imp 12673 16788
imp 16789 89
= 12647 2027
imp 16791 89
imp 5248 16792
imp 16793 89
imp 16794 89
all 16795
imp 16796 89
imp 5244 16797
imp 16798 89
imp 12645 16799
imp 16800 89
= 5250 2191
imp 16802 89
imp 5248 16803
imp 16804 89
imp 16805 89
all 16806
imp 16807 89
imp 5244 16808
imp 16809 89
imp 5240 16810
imp 16811 89
imp 6817 15341
imp 16813 89
imp 16814 89
imp 12741 16815
imp 16816 89
imp 1871 16817
imp 5059 16818
imp 5365 16819
imp 4231 16820
imp 4249 16821
imp 4269 16822
imp 4289 16823
imp 12739 16824
imp 12725 16825
imp 16812 16826
imp 15302 16827
imp 15291 16828
imp 16801 16829
imp 16790 16830
imp 5238 16831
imp 12644 16832
imp 5162 16833
imp 5151 16834
imp 4800 16835
imp 5129 16836
all 16837
= 12803 1946
imp 16839 89
imp 5594 16840
imp 16841 89
imp 16842 89
all 16843
imp 16844 89
imp 5590 16845
imp 16846 89
imp 12801 16847
imp 16848 89
= 12775 1992
imp 16850 89
imp 5594 16851
imp 16852 89
imp 16853 89
all 16854
imp 16855 89
imp 5590 16856
imp 16857 89
imp 12773 16858
imp 16859 89
= 5596 2051
imp 16861 89
imp 5594 16862
imp 16863 89
imp 16864 89
all 16865
imp 16866 89
imp 5590 16867
imp 16868 89
imp 5586 16869
imp 16870 89
= 17 2127
imp 1616 16872
= 1628 2130
imp 16874 89
all 16875
imp 16876 89
imp 16877 89
imp 1626 16878
imp 16879 89
imp 1622 16880
imp 16881 89
imp 16873 16882
imp 16883 89
imp 7184 15449
imp 16885 89
imp 16886 89
imp 7171 16887
imp 16888 89
imp 5404 16889
imp 5391 16890
imp 16884 16891
imp 4704 16892
imp 4686 16893
imp 4667 16894
imp 4647 16895
imp 12867 16896
imp 12853 16897
imp 16871 16898
imp 15400 16899
imp 15389 16900
imp 16860 16901
imp 16849 16902
imp 5584 16903
imp 12772 16904
imp 5508 16905
imp 5497 16906
imp 5129 16907
imp 5475 16908
all 16909
all 16910
= 12931 1817
imp 16912 89
imp 5937 16913
imp 16914 89
imp 16915 89
all 16916
imp 16917 89
imp 5933 16918
imp 16919 89
imp 12929 16920
imp 16921 89
= 12903 1946
imp 16923 89
imp 5937 16924
imp 16925 89
imp 16926 89
all 16927
imp 16928 89
imp 5933 16929
imp 16930 89
imp 12901 16931
imp 16932 89
= 5939 4433
imp 16934 89
imp 5937 16935
imp 16936 89
imp 16937 89
all 16938
imp 16939 89
imp 5933 16940
imp 16941 89
imp 5929 16942
imp 16943 89
= 17 2130
imp 1616 16945
= 1628 2238
imp 16947 89
all 16948
imp 16949 89
imp 16950 89
imp 1626 16951
imp 16952 89
imp 1622 16953
imp 16954 89
imp 16946 16955
imp 16956 89
imp 15339 15571
imp 16958 89
imp 16959 89
imp 7526 16960
imp 16961 89
imp 5747 16962
imp 5735 16963
imp 16957 16964
imp 15543 16965
imp 4269 16966
imp 4289 16967
imp 5047 16968
imp 12995 16969
imp 12981 16970
imp 16944 16971
imp 15509 16972
imp 15498 16973
imp 16933 16974
imp 16922 16975
imp 5927 16976
imp 12900 16977
imp 5851 16978
imp 5840 16979
imp 5475 16980
imp 5818 16981
all 16982
all 16983
all 16984
= 13073 1934
imp 16986 89
imp 6290 16987
imp 16988 89
imp 16989 89
all 16990
imp 16991 89
imp 6286 16992
imp 16993 89
imp 13071 16994
imp 16995 89
= 13045 1817
imp 16997 89
imp 6290 16998
imp 16999 89
imp 17000 89
all 17001
imp 17002 89
imp 6286 17003
imp 17004 89
imp 13043 17005
imp 17006 89
= 6292 2027
imp 17008 89
imp 6290 17009
imp 17010 89
imp 17011 89
all 17012
imp 17013 89
imp 6286 17014
imp 17015 89
imp 6282 17016
imp 17017 89
= 17 2238
imp 1616 17019
= 1628 2089
imp 17021 89
all 17022
imp 17023 89
imp 17024 89
imp 1626 17025
imp 17026 89
imp 1622 17027
imp 17028 89
imp 17020 17029
imp 17030 89
= 17 2164
imp 11585 3552
imp 17033 89
imp 17034 89
imp 17032 17035
imp 17036 89
imp 6103 17037
imp 2379 17038
imp 17031 17039
imp 2353 17040
imp 15667 17041
imp 4647 17042
imp 5365 17043
imp 13137 17044
imp 13123 17045
imp 17018 17046
imp 15632 17047
imp 15621 17048
imp 17007 17049
imp 16996 17050
imp 6280 17051
imp 13042 17052
imp 6204 17053
imp 6193 17054
imp 5818 17055
imp 6171 17056
all 17057
all 17058
all 17059
all 17060
= 13215 1802
imp 17062 89
imp 6654 17063
imp 17064 89
imp 17065 89
all 17066
imp 17067 89
imp 6650 17068
imp 17069 89
imp 13213 17070
imp 17071 89
= 13187 1934
imp 17073 89
imp 6654 17074
imp 17075 89
imp 17076 89
all 17077
imp 17078 89
imp 6650 17079
imp 17080 89
imp 13185 17081
imp 17082 89
= 6656 1992
imp 17084 89
imp 6654 17085
imp 17086 89
imp 17087 89
all 17088
imp 17089 89
imp 6650 17090
imp 17091 89
imp 6646 17092
imp 17093 89
= 17 2089
imp 1616 17095
= 1628 2060
imp 17097 89
all 17098
imp 17099 89
imp 17100 89
imp 1626 17101
imp 17102 89
imp 1622 17103
imp 17104 89
imp 17096 17105
imp 17106 89
= 17 2169
imp 17108 3555
imp 17109 89
imp 2391 17110
imp 6470 17111
imp 17107 17112
imp 5722 17113
imp 15777 17114
imp 13609 17115
imp 5709 17116
imp 13279 17117
imp 13265 17118
imp 17094 17119
imp 15742 17120
imp 15731 17121
imp 17083 17122
imp 17072 17123
imp 6644 17124
imp 13184 17125
imp 6568 17126
imp 6557 17127
imp 6171 17128
imp 6535 17129
all 17130
all 17131
all 17132
all 17133
all 17134
= 13368 1787
imp 17136 89
imp 7021 17137
imp 17138 89
imp 17139 89
all 17140
imp 17141 89
imp 7017 17142
imp 17143 89
imp 13366 17144
imp 17145 89
= 13340 1802
imp 17147 89
imp 7021 17148
imp 17149 89
imp 17150 89
all 17151
imp 17152 89
imp 7017 17153
imp 17154 89
imp 13338 17155
imp 17156 89
= 7023 1946
imp 17158 89
imp 7021 17159
imp 17160 89
imp 17161 89
all 17162
imp 17163 89
imp 7017 17164
imp 17165 89
imp 7013 17166
imp 17167 89
= 17 2060
imp 1616 17169
= 1628 2191
imp 17171 89
all 17172
imp 17173 89
imp 17174 89
imp 1626 17175
imp 17176 89
imp 1622 17177
imp 17178 89
imp 17170 17179
imp 17180 89
imp 17181 13473
imp 6078 17182
imp 6065 17183
imp 13746 17184
imp 13733 17185
imp 13432 17186
imp 13418 17187
imp 17168 17188
imp 15847 17189
imp 15836 17190
imp 17157 17191
imp 17146 17192
imp 7011 17193
imp 13337 17194
imp 6935 17195
imp 6924 17196
imp 6535 17197
imp 6902 17198
all 17199
all 17200
all 17201
all 17202
all 17203
all 17204
= 13533 4365
imp 17206 89
imp 7376 17207
imp 17208 89
imp 17209 89
all 17210
imp 17211 89
imp 7372 17212
imp 17213 89
imp 13531 17214
imp 17215 89
= 13505 1787
imp 17217 89
imp 7376 17218
imp 17219 89
imp 17220 89
all 17221
imp 17222 89
imp 7372 17223
imp 17224 89
imp 13503 17225
imp 17226 89
= 7378 1817
imp 17228 89
imp 7376 17229
imp 17230 89
imp 17231 89
all 17232
imp 17233 89
imp 7372 17234
imp 17235 89
imp 7368 17236
imp 17237 89
= 17 2191
imp 1616 17239
= 1628 2051
imp 17241 89
all 17242
imp 17243 89
imp 17244 89
imp 1626 17245
imp 17246 89
imp 1622 17247
imp 17248 89
imp 17240 17249
imp 17250 89
imp 17251 13623
imp 6444 17252
imp 6431 17253
imp 6418 17254
imp 13856 17255
imp 7473 17256
imp 13583 17257
imp 17238 17258
imp 15940 17259
imp 15929 17260
imp 17227 17261
imp 17216 17262
imp 7366 17263
imp 13502 17264
imp 7290 17265
imp 7279 17266
imp 6902 17267
imp 7257 17268
all 17269
all 17270
all 17271
all 17272
all 17273
all 17274
all 17275
= 13684 4766
imp 17277 89
imp 7718 17278
imp 17279 89
imp 17280 89
all 17281
imp 17282 89
imp 7714 17283
imp 17284 89
imp 13682 17285
imp 17286 89
= 13656 4365
imp 17288 89
imp 7718 17289
imp 17290 89
imp 17291 89
all 17292
imp 17293 89
imp 7714 17294
imp 17295 89
imp 13654 17296
imp 17297 89
= 7720 1934
imp 17299 89
imp 7718 17300
imp 17301 89
imp 17302 89
all 17303
imp 17304 89
imp 7714 17305
imp 17306 89
imp 7710 17307
imp 17308 89
= 17 2051
imp 1616 17310
= 1628 4433
imp 17312 89
all 17313
imp 17314 89
imp 17315 89
imp 1626 17316
imp 17317 89
imp 1622 17318
imp 17319 89
imp 17311 17320
imp 17321 89
imp 17322 3579
imp 6803 17323
imp 6790 17324
imp 6777 17325
imp 6764 17326
imp 7815 17327
imp 7801 17328
imp 17309 17329
imp 16034 17330
imp 16023 17331
imp 17298 17332
imp 17287 17333
imp 7708 17334
imp 13653 17335
imp 7632 17336
imp 7621 17337
imp 7257 17338
imp 7599 17339
all 17340
all 17341
all 17342
all 17343
all 17344
all 17345
all 17346
all 17347
= 13821 5095
imp 17349 89
imp 8047 17350
imp 17351 89
imp 17352 89
all 17353
imp 17354 89
imp 8043 17355
imp 17356 89
imp 13819 17357
imp 17358 89
= 13793 4766
imp 17360 89
imp 8047 17361
imp 17362 89
imp 17363 89
all 17364
imp 17365 89
imp 8043 17366
imp 17367 89
imp 13791 17368
imp 17369 89
imp 7144 16112
imp 7131 17371
imp 8144 17372
imp 8130 17373
imp 8116 17374
imp 16110 17375
imp 16096 17376
imp 17370 17377
imp 17359 17378
imp 8037 17379
imp 13790 17380
imp 7961 17381
imp 7950 17382
imp 7599 17383
imp 7928 17384
all 17385
all 17386
all 17387
all 17388
all 17389
all 17390
all 17391
all 17392
all 17393
= 13944 5441
imp 17395 89
imp 8363 17396
imp 17397 89
imp 17398 89
all 17399
imp 17400 89
imp 8359 17401
imp 17402 89
imp 13942 17403
imp 17404 89
= 13916 5095
imp 17406 89
imp 8363 17407
imp 17408 89
imp 17409 89
all 17410
imp 17411 89
imp 8359 17412
imp 17413 89
imp 13914 17414
imp 17415 89
imp 7499 16159
imp 7486 17417
imp 8460 17418
imp 8446 17419
imp 8432 17420
imp 8418 17421
imp 16158 17422
imp 17416 17423
imp 17405 17424
imp 8353 17425
imp 13913 17426
imp 8277 17427
imp 8266 17428
imp 7928 17429
imp 8244 17430
all 17431
all 17432
all 17433
all 17434
all 17435
all 17436
all 17437
all 17438
all 17439
all 17440
= 16187 5784
imp 17442 89
imp 8666 17443
imp 17444 89
imp 17445 89
all 17446
imp 17447 89
imp 8662 17448
imp 17449 89
imp 16185 17450
imp 17451 89
= 14002 5441
imp 17453 89
imp 8666 17454
imp 17455 89
imp 17456 89
all 17457
imp 17458 89
imp 8662 17459
imp 17460 89
imp 14000 17461
imp 17462 89
imp 7841 3582
imp 7828 17464
imp 8763 17465
imp 8749 17466
imp 8735 17467
imp 8721 17468
imp 8707 17469
imp 17463 17470
imp 17452 17471
imp 8656 17472
imp 13999 17473
imp 8580 17474
imp 8569 17475
imp 8244 17476
imp 8547 17477
all 17478
all 17479
all 17480
all 17481
all 17482
all 17483
all 17484
all 17485
all 17486
all 17487
all 17488
imp 8947 7709
* 1934 2027
+ 17491 1
= 17492 6137
imp 17493 89
imp 8956 17494
imp 17495 89
imp 17496 89
all 17497
imp 17498 89
imp 8952 17499
imp 17500 89
imp 17490 17501
imp 17502 89
imp 8157 3583
imp 9053 17504
imp 9039 17505
imp 9025 17506
imp 9011 17507
imp 8997 17508
imp 8983 17509
imp 17503 17510
imp 8946 17511
imp 14058 17512
imp 8870 17513
imp 8859 17514
imp 8547 17515
imp 8837 17516
all 17517
all 17518
all 17519
all 17520
all 17521
all 17522
all 17523
all 17524
all 17525
all 17526
all 17527
all 17528
spec 14261 2203 14791
spec 17529 511 17530
spec 17489 309 17531
spec 17441 252 17532
spec 17394 2159 17533
spec 17348 112 17534
spec 17276 5 17535
spec 17205 1747 17536
spec 17135 400 17537
spec 17061 395 17538
spec 16985 127 17539
spec 16911 2161 17540
spec 16838 17 17541
spec 16779 1 17542
mp 4399 17543 3917
mp 1922 17544 3917
mp 4421 17545 3917
mp 4432 17546 3917
mp 12512 17547 3917
mp 4520 17548 3917
mp 16721 17549 3917
mp 16710 17550 3917
mp 15175 17551 3917
mp 15164 17552 3917
mp 16699 17553 3917
mp 12441 17554 3917
mp 12427 17555 3917
mp 4269 17556 3917
mp 4249 17557 3917
mp 4231 17558 3917
mp 4218 17559 3917
mp 4647 17560 3917
mp 4205 17561 3917
mp 2113 17562 3917
mp 16688 17563 14834
intro 17564
dne 17565
mp 12407 3917 17566
intro 17567
gen 17568
mp 3955 3957 17569
intro 17570
dne 17571
mp 12406 3917 17572
intro 17573
gen 17574
mp 12389 12405 17575
intro 17576
dne 17577
mp 12373 3917 17578
intro 17579
gen 17580
mp 3955 3957 17581
intro 17582
dne 17583
mp 12372 3917 17584
intro 17585
gen 17586
mp 12370 12371 17587
intro 17588
dne 17589
mp 12346 3917 17590
intro 17591
gen 17592
mp 3955 3957 17593
intro 17594
dne 17595
mp 12345 3917 17596
intro 17597
gen 17598
mp 15110 15111 17599
intro 17600
dne 17601
mp 12319 3917 17602
intro 17603
gen 17604
mp 3955 3957 17605
intro 17606
dne 17607
mp 12318 3917 17608
intro 17609
gen 17610
mp 15096 15097 17611
intro 17612
dne 17613
mp 12292 3917 17614
intro 17615
gen 17616
mp 3955 3957 17617
intro 17618
dne 17619
mp 12291 3917 17620
intro 17621
gen 17622
mp 16683 16684 17623
intro 17624
dne 17625
intro 17626
= 14900 2164
imp 17628 89
imp 292 17629
imp 17630 89
imp 17631 89
all 17632
imp 17633 89
imp 308 17634
imp 17635 89
imp 14899 17636
imp 17637 89
subst 17638 17 252 15043 3917
mp 16670 17627 17639
intro 17640
intro 17641
intro 17642
intro 17643
intro 17644
intro 17645
gen 17646
gen 17647
gen 17648
gen 17649
gen 17650
gen 17651
intro 17652
intro 17653
intro 17654
intro 17655
intro 17656
gen 17657
gen 17658
gen 17659
gen 17660
gen 17661
gen 17662
gen 17663
gen 17664
mp 3824 16659 17665
intro 17666
+ 400 1
= 17668 51
imp 17669 89
all 17670
imp 17671 89
imp 2264 1799
imp 1449 1466
imp 2264 17674
= 309 51
imp 1440 1466
imp 17676 17677
imp 1449 1463
imp 17676 17679
imp 17680 89
imp 17678 17681
imp 17682 89
imp 17683 89
imp 17675 17684
imp 17685 89
imp 17686 89
imp 17673 17687
imp 17688 89
imp 2264 505
imp 1441 17690
imp 17676 1467
imp 1441 17692
imp 2264 1467
imp 1445 17694
imp 17676 505
imp 1445 17696
imp 17697 89
imp 17695 17698
imp 17699 89
imp 17700 89
imp 17693 17701
imp 17702 89
imp 17703 89
imp 17691 17704
imp 17705 89
imp 1463 3988
imp 1445 721
imp 1463 17708
imp 1441 721
imp 1466 17710
imp 1445 191
imp 1466 17712
imp 17713 89
imp 17711 17714
imp 17715 89
imp 17716 89
imp 17709 17717
imp 17718 89
imp 17719 89
imp 17707 17720
imp 17721 89
imp 4206 89
imp 3550 17723
imp 17724 89
imp 17725 89
imp 12613 17726
imp 17727 89
imp 191 17728
imp 17722 17729
imp 17706 17730
imp 1462 17731
imp 17689 17732
imp 1434 17733
imp 1429 17734
imp 17672 17735
+ 511 1
= 17737 51
imp 17738 89
all 17739
imp 17740 89
imp 2264 1441
imp 1615 17742
imp 17676 1445
imp 1615 17744
imp 2264 1445
imp 4180 17746
imp 17676 1441
imp 4180 17748
imp 17749 89
imp 17747 17750
imp 17751 89
imp 17752 89
imp 17745 17753
imp 17754 89
imp 17755 89
imp 17743 17756
imp 17757 89
imp 1615 393
imp 1440 17759
imp 4180 1485
imp 1440 17761
imp 1615 1485
imp 1449 17763
imp 4180 393
imp 1449 17765
imp 17766 89
imp 17764 17767
imp 17768 89
imp 17769 89
imp 17762 17770
imp 17771 89
imp 17772 89
imp 17760 17773
imp 17774 89
imp 1441 12275
imp 1449 721
imp 1441 17777
imp 1440 721
imp 1445 17779
imp 1449 191
imp 1445 17781
imp 17782 89
imp 17780 17783
imp 17784 89
imp 17785 89
imp 17778 17786
imp 17787 89
imp 17788 89
imp 17776 17789
imp 17790 89
imp 4705 89
imp 5723 17792
imp 17793 89
imp 17794 89
imp 12410 17795
imp 17796 89
imp 191 17797
imp 17791 17798
imp 17775 17799
imp 17689 17800
imp 17758 17801
imp 1429 17802
imp 17672 17803
imp 17741 17804
all 17805
+ 1747 1
= 17807 51
imp 17808 89
all 17809
imp 17810 89
imp 1615 1440
imp 2234 17812
imp 4180 1449
imp 2234 17814
imp 1615 1449
imp 4738 17816
imp 4180 1440
imp 4738 17818
imp 17819 89
imp 17817 17820
imp 17821 89
imp 17822 89
imp 17815 17823
imp 17824 89
imp 17825 89
imp 17813 17826
imp 17827 89
imp 1615 17690
imp 1615 17692
imp 4180 17694
imp 4180 17696
imp 17832 89
imp 17831 17833
imp 17834 89
imp 17835 89
imp 17830 17836
imp 17837 89
imp 17838 89
imp 17829 17839
imp 17840 89
imp 2234 393
imp 2264 17842
imp 4738 1485
imp 2264 17844
imp 2234 1485
imp 17676 17846
imp 4738 393
imp 17676 17848
imp 17849 89
imp 17847 17850
imp 17851 89
imp 17852 89
imp 17845 17853
imp 17854 89
imp 17855 89
imp 17843 17856
imp 17857 89
imp 1440 4020
imp 17676 721
imp 1440 17860
imp 2264 721
imp 1449 17862
imp 17676 191
imp 1449 17864
imp 17865 89
imp 17863 17866
imp 17867 89
imp 17868 89
imp 17861 17869
imp 17870 89
imp 17871 89
imp 17859 17872
imp 17873 89
imp 4219 89
imp 2367 17875
imp 17876 89
imp 17877 89
imp 2354 17878
imp 17879 89
imp 191 17880
imp 17874 17881
imp 17858 17882
imp 17841 17883
imp 17828 17884
imp 17672 17885
imp 17741 17886
imp 17811 17887
all 17888
all 17889
+ 2203 1
= 17891 51
imp 17892 89
all 17893
imp 17894 89
imp 2234 1442
imp 2219 17896
imp 4738 1446
imp 2219 17898
imp 2234 1446
imp 4185 17900
imp 4738 1442
imp 4185 17902
imp 17903 89
imp 17901 17904
imp 17905 89
imp 17906 89
imp 17899 17907
imp 17908 89
imp 17909 89
imp 17897 17910
imp 17911 89
imp 1615 505
imp 2234 17913
imp 4180 1467
imp 2234 17915
imp 1615 1467
imp 4738 17917
imp 4180 505
imp 4738 17919
imp 17920 89
imp 17918 17921
imp 17922 89
imp 17923 89
imp 17916 17924
imp 17925 89
imp 17926 89
imp 17914 17927
imp 17928 89
imp 2219 393
imp 1615 17930
imp 4185 1485
imp 1615 17932
imp 2219 1485
imp 4180 17934
imp 4185 393
imp 4180 17936
imp 17937 89
imp 17935 17938
imp 17939 89
imp 17940 89
imp 17933 17941
imp 17942 89
imp 17943 89
imp 17931 17944
imp 17945 89
imp 1442 12293
imp 4180 721
imp 1442 17948
imp 1615 721
imp 1446 17950
imp 4180 191
imp 1446 17952
imp 17953 89
imp 17951 17954
imp 17955 89
imp 17956 89
imp 17949 17957
imp 17958 89
imp 17959 89
imp 17947 17960
imp 17961 89
= 112 400
imp 17963 89
imp 6458 17964
imp 17965 89
imp 17966 89
imp 6079 17967
imp 17968 89
imp 191 17969
imp 17962 17970
imp 17946 17971
imp 17929 17972
imp 17912 17973
imp 17741 17974
imp 17811 17975
imp 17895 17976
all 17977
all 17978
all 17979
+ 1721 1
= 17981 51
imp 17982 89
all 17983
imp 17984 89
imp 2219 1442
imp 2204 17986
imp 4185 1446
imp 2204 17988
imp 2219 1446
imp 4734 17990
imp 4185 1442
imp 4734 17992
imp 17993 89
imp 17991 17994
imp 17995 89
imp 17996 89
imp 17989 17997
imp 17998 89
imp 17999 89
imp 17987 18000
imp 18001 89
imp 2219 1464
imp 2219 1468
imp 4185 1470
imp 4185 1472
imp 18006 89
imp 18005 18007
imp 18008 89
imp 18009 89
imp 18004 18010
imp 18011 89
imp 18012 89
imp 18003 18013
imp 18014 89
imp 2204 393
imp 1463 18016
imp 4734 1485
imp 1463 18018
imp 2204 1485
imp 1466 18020
imp 4734 393
imp 1466 18022
imp 18023 89
imp 18021 18024
imp 18025 89
imp 18026 89
imp 18019 18027
imp 18028 89
imp 18029 89
imp 18017 18030
imp 18031 89
imp 6817 3552
imp 18033 89
imp 18034 89
imp 6445 18035
imp 18036 89
imp 191 18037
imp 1517 18038
imp 18032 18039
imp 18015 18040
imp 18002 18041
imp 1439 18042
imp 17895 18043
imp 17985 18044
all 18045
all 18046
all 18047
all 18048
+ 2161 1
= 18050 51
imp 18051 89
all 18052
imp 18053 89
imp 2187 1443
imp 2187 1447
imp 4189 1450
imp 4189 1452
imp 18058 89
imp 18057 18059
imp 18060 89
imp 18061 89
imp 18056 18062
imp 18063 89
imp 18064 89
imp 18055 18065
imp 18066 89
imp 2187 393
imp 1463 18068
imp 4189 1485
imp 1463 18070
imp 2187 1485
imp 1466 18072
imp 4189 393
imp 1466 18074
imp 18075 89
imp 18073 18076
imp 18077 89
imp 18078 89
imp 18071 18079
imp 18080 89
imp 18081 89
imp 18069 18082
imp 18083 89
imp 6804 3555
imp 18085 89
imp 191 18086
imp 1517 18087
imp 18084 18088
imp 1482 18089
imp 18067 18090
imp 1439 18091
imp 1434 18092
imp 18054 18093
all 18094
all 18095
all 18096
all 18097
all 18098
spec 3571 395 3917
spec 18099 252 18100
spec 18049 127 18101
spec 17980 112 18102
spec 17890 17 18103
spec 17806 5 18104
spec 17736 1 18105
= 2953 6
imp 18107 89
all 18108
imp 18109 89
= 17668 5
imp 18111 89
all 18112
imp 18113 89
imp 18110 18114
spec 896 395 3917
spec 18115 51 18116
mp 2295 3917 3917
intro 18118
intro 18119
mp 2297 3917 18120
intro 18121
dne 18122
spec 483 51 3917
mp 1622 18123 18124
mp 2286 3917 3917
intro 18126
intro 18127
mp 2293 18125 18128
intro 18129
dne 18130
mp 2286 18117 18131
mp 1429 18106 18132
= 2282 6
imp 18134 89
all 18135
imp 18136 89
= 1425 5
imp 18138 89
all 18139
imp 18140 89
imp 18137 18141
spec 896 252 3917
spec 18142 51 18143
mp 2314 3917 3917
intro 18145
intro 18146
mp 2316 3917 18147
intro 18148
dne 18149
mp 1622 18150 18124
mp 2305 3917 3917
intro 18152
intro 18153
mp 2312 18151 18154
intro 18155
dne 18156
mp 2305 18144 18157
mp 1434 18133 18158
= 2301 6
imp 18160 89
all 18161
imp 18162 89
= 1430 5
imp 18164 89
all 18165
imp 18166 89
imp 18163 18167
spec 896 127 3917
spec 18168 51 18169
mp 2332 3917 3917
intro 18171
intro 18172
mp 2334 3917 18173
intro 18174
dne 18175
mp 1622 18176 18124
mp 2323 3917 3917
intro 18178
intro 18179
mp 2330 18177 18180
intro 18181
dne 18182
mp 2323 18170 18183
mp 1439 18159 18184
* 51 252
= 112 18186
imp 2162 18187
* 51 395
= 112 18189
imp 2187 18190
imp 2162 89
imp 2187 89
imp 18193 1444
imp 18192 18194
imp 18193 1448
imp 18192 18196
imp 18193 1451
imp 18192 18198
imp 18193 1453
imp 18192 18200
imp 18201 89
imp 18199 18202
imp 18203 89
imp 18204 89
imp 18197 18205
imp 18206 89
imp 18207 89
imp 18195 18208
imp 18209 89
imp 18210 89
imp 18191 18211
imp 18212 89
imp 18213 89
imp 18188 18214
imp 18215 89
= 309 2159
imp 1616 18217
= 4693 2164
imp 18219 89
all 18220
imp 18221 89
imp 18222 89
imp 4692 18223
imp 18224 89
imp 1622 18225
imp 18226 89
imp 18218 18227
imp 18228 89
= 1 18189
imp 2160 18230
* 51 309
= 1 18232
imp 2162 18233
imp 2160 89
imp 2264 12275
imp 18192 18236
imp 18235 18237
imp 2264 17777
imp 18192 18239
imp 18235 18240
imp 17676 17779
imp 18192 18242
imp 18235 18243
imp 17676 17781
imp 18192 18245
imp 18235 18246
imp 18247 89
imp 18244 18248
imp 18249 89
imp 18250 89
imp 18241 18251
imp 18252 89
imp 18253 89
imp 18238 18254
imp 18255 89
imp 18256 89
imp 18234 18257
imp 18258 89
imp 18259 89
imp 18231 18260
imp 18261 89
imp 18245 89
imp 18242 18263
imp 18264 89
imp 18265 89
imp 18239 18266
imp 18267 89
imp 18268 89
imp 18236 18269
imp 18270 89
imp 18262 18271
imp 2298 18272
imp 18229 18273
imp 297 18274
= 400 2164
imp 1616 18276
= 4238 2169
imp 18278 89
all 18279
imp 18280 89
imp 18281 89
imp 4237 18282
imp 18283 89
imp 1622 18284
imp 18285 89
imp 18277 18286
imp 18287 89
imp 1616 15570
= 1645 2164
imp 18290 89
all 18291
imp 18292 89
imp 18293 89
imp 1644 18294
imp 18295 89
imp 1622 18296
imp 18297 89
imp 18289 18298
imp 18299 89
imp 4521 1872
* 51 400
= 1 18302
imp 2160 18303
imp 4521 89
imp 1615 394
imp 18235 18306
imp 18305 18307
imp 1615 1881
imp 18235 18309
imp 18305 18310
imp 4180 1885
imp 18235 18312
imp 18305 18313
imp 4180 1889
imp 18235 18315
imp 18305 18316
imp 18317 89
imp 18314 18318
imp 18319 89
imp 18320 89
imp 18311 18321
imp 18322 89
imp 18323 89
imp 18308 18324
imp 18325 89
imp 18326 89
imp 18304 18327
imp 18328 89
imp 18329 89
imp 18301 18330
imp 18331 89
imp 18315 89
imp 18312 18333
imp 18334 89
imp 18335 89
imp 18309 18336
imp 18337 89
imp 18338 89
imp 18306 18339
imp 18340 89
imp 18332 18341
imp 18300 18342
imp 18288 18343
imp 297 18344
all 18345
imp 1616 17108
= 1628 2127
imp 18348 89
all 18349
imp 18350 89
imp 18351 89
imp 1626 18352
imp 18353 89
imp 1622 18354
imp 18355 89
imp 18347 18356
imp 18357 89
imp 4921 1872
imp 4521 1875
imp 18305 1878
imp 10373 18361
imp 18305 1882
imp 10373 18363
imp 18305 1886
imp 10373 18365
imp 18305 1890
imp 10373 18367
imp 18368 89
imp 18366 18369
imp 18370 89
imp 18371 89
imp 18364 18372
imp 18373 89
imp 18374 89
imp 18362 18375
imp 18376 89
imp 18377 89
imp 18360 18378
imp 18379 89
imp 18380 89
imp 18359 18381
imp 18382 89
imp 1890 89
imp 1886 18384
imp 18385 89
imp 18386 89
imp 1882 18387
imp 18388 89
imp 18389 89
imp 1878 18390
imp 18391 89
imp 18383 18392
imp 10699 18393
imp 18358 18394
imp 297 18395
all 18396
all 18397
imp 5239 1872
imp 1442 1875
imp 1526 1878
imp 10374 18401
imp 1526 1882
imp 10374 18403
imp 1526 1886
imp 10374 18405
imp 1526 1890
imp 10374 18407
imp 18408 89
imp 18406 18409
imp 18410 89
imp 18411 89
imp 18404 18412
imp 18413 89
imp 18414 89
imp 18402 18415
imp 18416 89
imp 18417 89
imp 18400 18418
imp 18419 89
imp 18420 89
imp 18399 18421
imp 18422 89
imp 18423 18392
imp 1656 18424
imp 16884 18425
imp 297 18426
all 18427
all 18428
all 18429
imp 1463 1872
imp 1663 18401
imp 1663 18403
imp 1663 18405
imp 1663 18407
imp 18435 89
imp 18434 18436
imp 18437 89
imp 18438 89
imp 18433 18439
imp 18440 89
imp 18441 89
imp 18432 18442
imp 18443 89
imp 18444 89
imp 18400 18445
imp 18446 89
imp 18447 89
imp 18431 18448
imp 18449 89
imp 18450 18392
imp 1656 18451
imp 1639 18452
imp 297 18453
all 18454
all 18455
all 18456
all 18457
imp 18434 1684
imp 18459 89
imp 18460 89
imp 18433 18461
imp 18462 89
imp 18463 89
imp 18432 18464
imp 18465 89
imp 18466 89
imp 18400 18467
imp 18468 89
imp 18469 89
imp 18431 18470
imp 18471 89
imp 1886 1699
imp 18473 89
imp 18474 89
imp 1882 18475
imp 18476 89
imp 18477 89
imp 1878 18478
imp 18479 89
imp 18472 18480
imp 1656 18481
imp 1639 18482
imp 297 18483
all 18484
all 18485
all 18486
all 18487
all 18488
imp 18433 1687
imp 18490 89
imp 18491 89
imp 18432 18492
imp 18493 89
imp 18494 89
imp 1662 18495
imp 18496 89
imp 18497 89
imp 18431 18498
imp 18499 89
imp 1882 1702
imp 18501 89
imp 18502 89
imp 1878 18503
imp 18504 89
imp 18500 18505
imp 1656 18506
imp 1639 18507
imp 297 18508
all 18509
all 18510
all 18511
all 18512
all 18513
all 18514
imp 18432 1690
imp 18516 89
imp 18517 89
imp 1662 18518
imp 18519 89
imp 18520 89
imp 1659 18521
imp 18522 89
imp 1878 1705
imp 18524 89
imp 18523 18525
imp 1656 18526
imp 1639 18527
imp 297 18528
all 18529
all 18530
all 18531
all 18532
all 18533
all 18534
all 18535
spec 1719 0 3917
spec 18536 51 18537
spec 18515 51 18538
spec 18489 0 18539
spec 18458 2161 18540
spec 18430 1721 18541
spec 18398 395 18542
spec 18346 252 18543
spec 18275 112 18544
refl 0
law 18546
mp 297 18545 18547
mp 2298 18548 3917
mp 2317 18549 3917
imp 4521 2162
* 2169 2159
+ 18552 1
= 18553 2051
imp 18554 89
imp 4530 18555
imp 18556 89
imp 18557 89
all 18558
imp 18559 89
imp 4526 18560
imp 18561 89
imp 18551 18562
imp 18563 89
= 12469 2060
imp 18565 89
imp 4530 18566
imp 18567 89
imp 18568 89
all 18569
imp 18570 89
imp 4526 18571
imp 18572 89
imp 12467 18573
imp 18574 89
= 1 2203
imp 1616 18576
= 1860 1721
imp 18578 89
all 18579
imp 18580 89
imp 18581 89
imp 1859 18582
imp 18583 89
imp 1622 18584
imp 18585 89
imp 18577 18586
imp 18587 89
imp 18588 18262
imp 2298 18589
imp 18229 18590
imp 18575 18591
imp 18564 18592
imp 4543 18593
imp 4520 18594
imp 4921 2160
* 2127 2164
+ 18597 1
= 18598 4433
imp 18599 89
imp 4930 18600
imp 18601 89
imp 18602 89
all 18603
imp 18604 89
imp 4926 18605
imp 18606 89
imp 18596 18607
imp 18608 89
= 12547 2191
imp 18610 89
imp 4930 18611
imp 18612 89
imp 18613 89
all 18614
imp 18615 89
imp 4926 18616
imp 18617 89
imp 12545 18618
imp 18619 89
= 1 1721
imp 1616 18621
= 1860 2161
imp 18623 89
all 18624
imp 18625 89
imp 18626 89
imp 1859 18627
imp 18628 89
imp 1622 18629
imp 18630 89
imp 18622 18631
imp 18632 89
imp 18633 18332
imp 18300 18634
imp 18288 18635
imp 18620 18636
imp 18609 18637
imp 4943 18638
imp 4920 18639
all 18640
imp 5239 4521
* 2130 2169
+ 18643 1
= 18644 2027
imp 18645 89
imp 5248 18646
imp 18647 89
imp 18648 89
all 18649
imp 18650 89
imp 5244 18651
imp 18652 89
imp 18642 18653
imp 18654 89
= 12675 2051
imp 18656 89
imp 5248 18657
imp 18658 89
imp 18659 89
all 18660
imp 18661 89
imp 5244 18662
imp 18663 89
imp 12673 18664
imp 18665 89
= 1 2161
imp 1616 18667
= 1860 2159
imp 18669 89
all 18670
imp 18671 89
imp 18672 89
imp 1859 18673
imp 18674 89
imp 1622 18675
imp 18676 89
imp 18668 18677
imp 18678 89
imp 18679 18383
imp 10699 18680
imp 18358 18681
imp 18666 18682
imp 18655 18683
imp 5261 18684
imp 5238 18685
all 18686
all 18687
imp 5585 4921
* 2238 2127
+ 18690 1
= 18691 1992
imp 18692 89
imp 5594 18693
imp 18694 89
imp 18695 89
all 18696
imp 18697 89
imp 5590 18698
imp 18699 89
imp 18689 18700
imp 18701 89
imp 5585 1442
* 2238 127
+ 18704 1
= 18705 4433
imp 18706 89
imp 5594 18707
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
imp 5590 18712
imp 18713 89
imp 18703 18714
imp 18715 89
imp 4921 1875
imp 10373 1878
imp 10374 18718
imp 10373 1882
imp 10374 18720
imp 10373 1886
imp 10374 18722
imp 10373 1890
imp 10374 18724
imp 18725 89
imp 18723 18726
imp 18727 89
imp 18728 89
imp 18721 18729
imp 18730 89
imp 18731 89
imp 18719 18732
imp 18733 89
imp 18734 89
imp 18717 18735
imp 18736 89
imp 18737 89
imp 18399 18738
imp 18739 89
imp 1871 18740
imp 15337 18741
imp 16884 18742
imp 18716 18743
imp 18702 18744
imp 5607 18745
imp 5584 18746
all 18747
all 18748
all 18749
imp 5928 1463
* 2089 252
+ 18752 1
= 18753 1946
imp 18754 89
imp 5937 18755
imp 18756 89
imp 18757 89
all 18758
imp 18759 89
imp 5933 18760
imp 18761 89
imp 18751 18762
imp 18763 89
imp 5928 1442
* 2089 127
+ 18766 1
= 18767 2027
imp 18768 89
imp 5937 18769
imp 18770 89
imp 18771 89
all 18772
imp 18773 89
imp 5933 18774
imp 18775 89
imp 18765 18776
imp 18777 89
imp 5585 1872
imp 5585 89
imp 18780 1879
imp 18780 1883
imp 18780 1887
imp 18780 1891
imp 18784 89
imp 18783 18785
imp 18786 89
imp 18787 89
imp 18782 18788
imp 18789 89
imp 18790 89
imp 18781 18791
imp 18792 89
imp 18793 89
imp 1876 18794
imp 18795 89
imp 18796 89
imp 18779 18797
imp 18798 89
imp 1871 18799
imp 1854 18800
imp 16957 18801
imp 18778 18802
imp 18764 18803
imp 5950 18804
imp 5927 18805
all 18806
all 18807
all 18808
all 18809
imp 6281 1441
* 2060 395
+ 18812 1
= 18813 1934
imp 18814 89
imp 6290 18815
imp 18816 89
imp 18817 89
all 18818
imp 18819 89
imp 6286 18820
imp 18821 89
imp 18811 18822
imp 18823 89
imp 6281 1463
* 2060 252
+ 18826 1
= 18827 1817
imp 18828 89
imp 6290 18829
imp 18830 89
imp 18831 89
all 18832
imp 18833 89
imp 6286 18834
imp 18835 89
imp 18825 18836
imp 18837 89
imp 6281 1442
* 2060 127
+ 18840 1
= 18841 1992
imp 18842 89
imp 6290 18843
imp 18844 89
imp 18845 89
all 18846
imp 18847 89
imp 6286 18848
imp 18849 89
imp 18839 18850
imp 18851 89
imp 18852 1910
imp 18838 18853
imp 18824 18854
imp 6280 18855
all 18856
all 18857
all 18858
all 18859
all 18860
= 1746 5518
imp 18862 89
all 18863
imp 18864 89
+ 5523 511
= 17 18866
imp 18867 89
all 18868
imp 18869 89
imp 18870 89
imp 18865 18871
imp 18872 89
imp 18873 89
imp 5515 18874
imp 18875 89
imp 18876 89
imp 232 18877
imp 18878 89
imp 18879 89
all 18880
imp 18881 89
imp 18882 89
all 18883
imp 18884 89
imp 18885 1960
all 18886
all 18887
all 18888
all 18889
all 18890
all 18891
spec 1921 2164 3917
spec 18892 2159 18893
spec 18861 2161 18894
spec 18810 1721 18895
spec 18750 1747 18896
spec 18688 395 18897
spec 18641 252 18898
spec 18595 112 18899
mp 2158 18900 3917
mp 2186 18901 3917
mp 2202 18902 3917
mp 2233 18903 3917
mp 2298 18904 3917
mp 2317 18905 3917
mp 2353 18906 3917
mp 18216 18550 18907
mp 1462 18185 18908
* 51 127
= 17 18910
imp 2187 18911
= 17 18186
imp 2204 18913
imp 2204 89
imp 18915 1465
imp 18193 18916
imp 18915 1469
imp 18193 18918
imp 18915 1471
imp 18193 18920
imp 18915 1473
imp 18193 18922
imp 18923 89
imp 18921 18924
imp 18925 89
imp 18926 89
imp 18919 18927
imp 18928 89
imp 18929 89
imp 18917 18930
imp 18931 89
imp 18932 89
imp 18914 18933
imp 18934 89
imp 18935 89
imp 18912 18936
imp 18937 89
= 1 18186
imp 2162 18939
imp 2187 18230
imp 1440 3988
imp 18193 18942
imp 18192 18943
imp 1440 17708
imp 18193 18945
imp 18192 18946
imp 1449 17710
imp 18193 18948
imp 18192 18949
imp 1449 17712
imp 18193 18951
imp 18192 18952
imp 18953 89
imp 18950 18954
imp 18955 89
imp 18956 89
imp 18947 18957
imp 18958 89
imp 18959 89
imp 18944 18960
imp 18961 89
imp 18962 89
imp 18941 18963
imp 18964 89
imp 18965 89
imp 18940 18966
imp 18967 89
imp 18951 89
imp 18948 18969
imp 18970 89
imp 18971 89
imp 18945 18972
imp 18973 89
imp 18974 89
imp 18942 18975
imp 18976 89
imp 18968 18977
imp 2317 18978
imp 2298 18979
imp 297 18980
imp 2160 1872
imp 2264 394
imp 18192 18983
imp 18235 18984
imp 2264 1881
imp 18192 18986
imp 18235 18987
imp 17676 1885
imp 18192 18989
imp 18235 18990
imp 17676 1889
imp 18192 18992
imp 18235 18993
imp 18994 89
imp 18991 18995
imp 18996 89
imp 18997 89
imp 18988 18998
imp 18999 89
imp 19000 89
imp 18985 19001
imp 19002 89
imp 19003 89
imp 18234 19004
imp 19005 89
imp 19006 89
imp 18982 19007
imp 19008 89
imp 18992 89
imp 18989 19010
imp 19011 89
imp 19012 89
imp 18986 19013
imp 19014 89
imp 19015 89
imp 18983 19016
imp 19017 89
imp 19009 19018
imp 11597 19019
imp 18229 19020
imp 297 19021
all 19022
imp 1616 17032
= 1628 2169
imp 19025 89
all 19026
imp 19027 89
imp 19028 89
imp 1626 19029
imp 19030 89
imp 1622 19031
imp 19032 89
imp 19024 19033
imp 19034 89
imp 2160 1875
imp 18235 1878
imp 18305 19037
imp 18235 1882
imp 18305 19039
imp 18235 1886
imp 18305 19041
imp 18235 1890
imp 18305 19043
imp 19044 89
imp 19042 19045
imp 19046 89
imp 19047 89
imp 19040 19048
imp 19049 89
imp 19050 89
imp 19038 19051
imp 19052 89
imp 19053 89
imp 19036 19054
imp 19055 89
imp 19056 89
imp 18301 19057
imp 19058 89
imp 19059 18392
imp 18300 19060
imp 19035 19061
imp 297 19062
all 19063
all 19064
imp 10373 18401
imp 10373 18403
imp 10373 18405
imp 10373 18407
imp 19069 89
imp 19068 19070
imp 19071 89
imp 19072 89
imp 19067 19073
imp 19074 89
imp 19075 89
imp 19066 19076
imp 19077 89
imp 19078 89
imp 18400 19079
imp 19080 89
imp 19081 89
imp 18359 19082
imp 19083 89
imp 19084 18392
imp 1656 19085
imp 18358 19086
imp 297 19087
all 19088
all 19089
all 19090
spec 18458 1721 18540
spec 19091 2203 19092
spec 19065 252 19093
spec 19023 127 19094
spec 18981 17 19095
mp 297 19096 18547
mp 2317 19097 3917
mp 2335 19098 3917
= 4546 2191
imp 19100 89
imp 4530 19101
imp 19102 89
imp 19103 89
all 19104
imp 19105 89
imp 4526 19106
imp 19107 89
imp 4544 19108
imp 19109 89
= 4560 2089
imp 19111 89
imp 4530 19112
imp 19113 89
imp 19114 89
all 19115
imp 19116 89
imp 4526 19117
imp 19118 89
imp 4558 19119
imp 19120 89
= 1 1747
imp 1616 19122
= 1860 2203
imp 19124 89
all 19125
imp 19126 89
imp 19127 89
imp 1859 19128
imp 19129 89
imp 1622 19130
imp 19131 89
imp 19123 19132
imp 19133 89
imp 19134 18968
imp 2317 19135
imp 2298 19136
imp 19121 19137
imp 19110 19138
imp 18564 19139
imp 4520 19140
= 4946 2051
imp 19142 89
imp 4930 19143
imp 19144 89
imp 19145 89
all 19146
imp 19147 89
imp 4926 19148
imp 19149 89
imp 4944 19150
imp 19151 89
= 4960 2060
imp 19153 89
imp 4930 19154
imp 19155 89
imp 19156 89
all 19157
imp 19158 89
imp 4926 19159
imp 19160 89
imp 4958 19161
imp 19162 89
imp 18588 19009
imp 11597 19164
imp 18229 19165
imp 19163 19166
imp 19152 19167
imp 18609 19168
imp 4920 19169
all 19170
= 5264 4433
imp 19172 89
imp 5248 19173
imp 19174 89
imp 19175 89
all 19176
imp 19177 89
imp 5244 19178
imp 19179 89
imp 5262 19180
imp 19181 89
= 5278 2191
imp 19183 89
imp 5248 19184
imp 19185 89
imp 19186 89
all 19187
imp 19188 89
imp 5244 19189
imp 19190 89
imp 5276 19191
imp 19192 89
imp 18633 19059
imp 18300 19194
imp 19035 19195
imp 19193 19196
imp 19182 19197
imp 18655 19198
imp 5238 19199
all 19200
all 19201
= 5610 2027
imp 19203 89
imp 5594 19204
imp 19205 89
imp 19206 89
all 19207
imp 19208 89
imp 5590 19209
imp 19210 89
imp 5608 19211
imp 19212 89
= 18705 2051
imp 19214 89
imp 5594 19215
imp 19216 89
imp 19217 89
all 19218
imp 19219 89
imp 5590 19220
imp 19221 89
imp 18703 19222
imp 19223 89
imp 1871 18383
imp 10699 19225
imp 18358 19226
imp 19224 19227
imp 19213 19228
imp 18702 19229
imp 5584 19230
all 19231
all 19232
all 19233
imp 5928 5239
* 2089 2130
+ 19236 1
= 19237 1946
imp 19238 89
imp 5937 19239
imp 19240 89
imp 19241 89
all 19242
imp 19243 89
imp 5933 19244
imp 19245 89
imp 19235 19246
imp 19247 89
= 18753 1992
imp 19249 89
imp 5937 19250
imp 19251 89
imp 19252 89
all 19253
imp 19254 89
imp 5933 19255
imp 19256 89
imp 18751 19257
imp 19258 89
= 18767 4433
imp 19260 89
imp 5937 19261
imp 19262 89
imp 19263 89
all 19264
imp 19265 89
imp 5933 19266
imp 19267 89
imp 18765 19268
imp 19269 89
imp 10374 1879
imp 10374 1883
imp 10374 1887
imp 10374 1891
imp 19274 89
imp 19273 19275
imp 19276 89
imp 19277 89
imp 19272 19278
imp 19279 89
imp 19280 89
imp 19271 19281
imp 19282 89
imp 19283 89
imp 1876 19284
imp 19285 89
imp 19286 89
imp 18399 19287
imp 19288 89
imp 1871 19289
imp 1854 19290
imp 16884 19291
imp 19270 19292
imp 19259 19293
imp 19248 19294
imp 5927 19295
all 19296
all 19297
all 19298
all 19299
= 18813 1817
imp 19301 89
imp 6290 19302
imp 19303 89
imp 19304 89
all 19305
imp 19306 89
imp 6286 19307
imp 19308 89
imp 18811 19309
imp 19310 89
= 18827 1946
imp 19312 89
imp 6290 19313
imp 19314 89
imp 19315 89
all 19316
imp 19317 89
imp 6286 19318
imp 19319 89
imp 18825 19320
imp 19321 89
= 18841 2027
imp 19323 89
imp 6290 19324
imp 19325 89
imp 19326 89
all 19327
imp 19328 89
imp 6286 19329
imp 19330 89
imp 18839 19331
imp 19332 89
imp 19333 1910
imp 19322 19334
imp 19311 19335
imp 6280 19336
all 19337
all 19338
all 19339
all 19340
all 19341
= 1801 1817
imp 19343 89
imp 1784 19344
imp 19345 89
imp 19346 89
all 19347
imp 19348 89
imp 1780 19349
imp 19350 89
imp 1799 19351
imp 19352 89
imp 19353 2004
imp 1980 19354
imp 18885 19355
all 19356
all 19357
all 19358
all 19359
all 19360
all 19361
spec 1968 2164 3917
spec 19362 2159 19363
spec 19342 1721 19364
spec 19300 2203 19365
spec 19234 511 19366
spec 19202 252 19367
spec 19171 127 19368
spec 19141 17 19369
mp 2158 19370 3917
mp 2202 19371 3917
mp 2218 19372 3917
mp 2249 19373 3917
mp 2317 19374 3917
mp 2335 19375 3917
mp 2366 19376 3917
mp 18938 19099 19377
mp 1482 18909 19378
= 5 18189
imp 2204 19380
= 5 18910
imp 2162 19382
imp 18192 1484
imp 18915 19384
imp 18192 1487
imp 18915 19386
imp 18192 1489
imp 18915 19388
imp 18192 1491
imp 18915 19390
imp 19391 89
imp 19389 19392
imp 19393 89
imp 19394 89
imp 19387 19395
imp 19396 89
imp 19397 89
imp 19385 19398
imp 19399 89
imp 19400 89
imp 19383 19401
imp 19402 89
imp 19403 89
imp 19381 19404
imp 19405 89
imp 2187 18233
imp 2160 18939
imp 1441 4020
imp 18235 19409
imp 18193 19410
imp 1441 17860
imp 18235 19412
imp 18193 19413
imp 1445 17862
imp 18235 19415
imp 18193 19416
imp 1445 17864
imp 18235 19418
imp 18193 19419
imp 19420 89
imp 19417 19421
imp 19422 89
imp 19423 89
imp 19414 19424
imp 19425 89
imp 19426 89
imp 19411 19427
imp 19428 89
imp 19429 89
imp 19408 19430
imp 19431 89
imp 19432 89
imp 19407 19433
imp 19434 89
imp 19418 89
imp 19415 19436
imp 19437 89
imp 19438 89
imp 19412 19439
imp 19440 89
imp 19441 89
imp 19409 19442
imp 19443 89
imp 19435 19444
imp 18229 19445
imp 2317 19446
imp 297 19447
imp 2162 1872
imp 4521 18230
imp 1440 394
imp 18305 19451
imp 18192 19452
imp 1440 1881
imp 18305 19454
imp 18192 19455
imp 1449 1885
imp 18305 19457
imp 18192 19458
imp 1449 1889
imp 18305 19460
imp 18192 19461
imp 19462 89
imp 19459 19463
imp 19464 89
imp 19465 89
imp 19456 19466
imp 19467 89
imp 19468 89
imp 19453 19469
imp 19470 89
imp 19471 89
imp 19450 19472
imp 19473 89
imp 19474 89
imp 19449 19475
imp 19476 89
imp 19460 89
imp 19457 19478
imp 19479 89
imp 19480 89
imp 19454 19481
imp 19482 89
imp 19483 89
imp 19451 19484
imp 19485 89
imp 19477 19486
imp 10699 19487
imp 2298 19488
imp 297 19489
all 19490
imp 18235 18718
imp 18235 18720
imp 18235 18722
imp 18235 18724
imp 19495 89
imp 19494 19496
imp 19497 89
imp 19498 89
imp 19493 19499
imp 19500 89
imp 19501 89
imp 19492 19502
imp 19503 89
imp 19504 89
imp 18717 19505
imp 19506 89
imp 19507 89
imp 18982 19508
imp 19509 89
imp 19510 18392
imp 15337 19511
imp 7538 19512
imp 297 19513
all 19514
all 19515
imp 18305 18401
imp 18305 18403
imp 18305 18405
imp 18305 18407
imp 19520 89
imp 19519 19521
imp 19522 89
imp 19523 89
imp 19518 19524
imp 19525 89
imp 19526 89
imp 19517 19527
imp 19528 89
imp 19529 89
imp 18400 19530
imp 19531 89
imp 19532 89
imp 18301 19533
imp 19534 89
imp 19535 18392
imp 1656 19536
imp 19035 19537
imp 297 19538
all 19539
all 19540
all 19541
spec 18458 2203 18540
spec 19542 2161 19543
spec 19516 127 19544
spec 19491 395 19545
spec 19448 5 19546
mp 297 19547 18547
mp 2335 19548 3917
mp 2298 19549 3917
= 12497 2238
imp 19551 89
imp 4530 19552
imp 19553 89
imp 19554 89
all 19555
imp 19556 89
imp 4526 19557
imp 19558 89
imp 12495 19559
imp 19560 89
= 1 511
imp 1616 19562
= 1860 1747
imp 19564 89
all 19565
imp 19566 89
imp 19567 89
imp 1859 19568
imp 19569 89
imp 1622 19570
imp 19571 89
imp 19563 19572
imp 19573 89
imp 19574 19435
imp 18229 19575
imp 2317 19576
imp 19561 19577
imp 4543 19578
imp 19110 19579
imp 4520 19580
= 12519 2089
imp 19582 89
imp 4930 19583
imp 19584 89
imp 19585 89
all 19586
imp 19587 89
imp 4926 19588
imp 19589 89
imp 12517 19590
imp 19591 89
imp 19134 19477
imp 10699 19593
imp 2298 19594
imp 19592 19595
imp 4943 19596
imp 19152 19597
imp 4920 19598
all 19599
= 12647 2060
imp 19601 89
imp 5248 19602
imp 19603 89
imp 19604 89
all 19605
imp 19606 89
imp 5244 19607
imp 19608 89
imp 12645 19609
imp 19610 89
imp 18588 19510
imp 15337 19612
imp 7538 19613
imp 19611 19614
imp 5261 19615
imp 19182 19616
imp 5238 19617
all 19618
all 19619
= 18705 2191
imp 19621 89
imp 5594 19622
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
imp 5590 19627
imp 19628 89
imp 18703 19629
imp 19630 89
imp 5239 1875
imp 10374 1878
imp 18305 19633
imp 10374 1882
imp 18305 19635
imp 10374 1886
imp 18305 19637
imp 10374 1890
imp 18305 19639
imp 19640 89
imp 19638 19641
imp 19642 89
imp 19643 89
imp 19636 19644
imp 19645 89
imp 19646 89
imp 19634 19647
imp 19648 89
imp 19649 89
imp 19632 19650
imp 19651 89
imp 19652 89
imp 18301 19653
imp 19654 89
imp 1871 19655
imp 15447 19656
imp 19035 19657
imp 19631 19658
imp 5607 19659
imp 19213 19660
imp 5584 19661
all 19662
all 19663
all 19664
= 5953 1992
imp 19666 89
imp 5937 19667
imp 19668 89
imp 19669 89
all 19670
imp 19671 89
imp 5933 19672
imp 19673 89
imp 5951 19674
imp 19675 89
= 18753 1817
imp 19677 89
imp 5937 19678
imp 19679 89
imp 19680 89
all 19681
imp 19682 89
imp 5933 19683
imp 19684 89
imp 18751 19685
imp 19686 89
= 18767 2051
imp 19688 89
imp 5937 19689
imp 19690 89
imp 19691 89
all 19692
imp 19693 89
imp 5933 19694
imp 19695 89
imp 18765 19696
imp 19697 89
imp 10373 1879
imp 10373 1883
imp 10373 1887
imp 10373 1891
imp 19702 89
imp 19701 19703
imp 19704 89
imp 19705 89
imp 19700 19706
imp 19707 89
imp 19708 89
imp 19699 19709
imp 19710 89
imp 19711 89
imp 1876 19712
imp 19713 89
imp 19714 89
imp 18359 19715
imp 19716 89
imp 1871 19717
imp 1854 19718
imp 18358 19719
imp 19698 19720
imp 19687 19721
imp 19676 19722
imp 5927 19723
all 19724
all 19725
all 19726
all 19727
= 18813 1946
imp 19729 89
imp 6290 19730
imp 19731 89
imp 19732 89
all 19733
imp 19734 89
imp 6286 19735
imp 19736 89
imp 18811 19737
imp 19738 89
= 18827 1934
imp 19740 89
imp 6290 19741
imp 19742 89
imp 19743 89
all 19744
imp 19745 89
imp 6286 19746
imp 19747 89
imp 18825 19748
imp 19749 89
= 18841 4433
imp 19751 89
imp 6290 19752
imp 19753 89
imp 19754 89
all 19755
imp 19756 89
imp 6286 19757
imp 19758 89
imp 18839 19759
imp 19760 89
imp 19761 1910
imp 19750 19762
imp 19739 19763
imp 6280 19764
all 19765
all 19766
all 19767
all 19768
all 19769
imp 1813 2039
imp 2026 19771
imp 18885 19772
all 19773
all 19774
all 19775
all 19776
all 19777
all 19778
spec 2014 2164 3917
spec 19779 2159 19780
spec 19770 2203 19781
spec 19728 2161 19782
spec 19665 400 19783
spec 19620 127 19784
spec 19600 395 19785
spec 19581 5 19786
mp 2158 19787 3917
mp 2218 19788 3917
mp 2186 19789 3917
mp 2263 19790 3917
mp 2335 19791 3917
mp 2298 19792 3917
mp 2379 19793 3917
mp 19406 19550 19794
mp 1500 19379 19795
= 1 18910
imp 2219 19797
* 51 112
= 1 19799
imp 2204 19800
imp 2219 89
imp 18915 1502
imp 19802 19803
imp 18915 1504
imp 19802 19805
imp 18915 1506
imp 19802 19807
imp 18915 1508
imp 19802 19809
imp 19810 89
imp 19808 19811
imp 19812 89
imp 19813 89
imp 19806 19814
imp 19815 89
imp 19816 89
imp 19804 19817
imp 19818 89
imp 19819 89
imp 19801 19820
imp 19821 89
imp 19822 89
imp 19798 19823
imp 19824 89
imp 2204 18939
imp 2187 19797
imp 18193 17707
imp 18915 19828
imp 18193 17709
imp 18915 19830
imp 18193 17711
imp 18915 19832
imp 18193 17713
imp 18915 19834
imp 19835 89
imp 19833 19836
imp 19837 89
imp 19838 89
imp 19831 19839
imp 19840 89
imp 19841 89
imp 19829 19842
imp 19843 89
imp 19844 89
imp 19827 19845
imp 19846 89
imp 19847 89
imp 19826 19848
imp 19849 89
imp 19850 17722
imp 2317 19851
imp 2335 19852
imp 297 19853
imp 2187 1872
imp 1441 394
imp 18192 19856
imp 18193 19857
imp 1441 1881
imp 18192 19859
imp 18193 19860
imp 1445 1885
imp 18192 19862
imp 18193 19863
imp 1445 1889
imp 18192 19865
imp 18193 19866
imp 19867 89
imp 19864 19868
imp 19869 89
imp 19870 89
imp 19861 19871
imp 19872 89
imp 19873 89
imp 19858 19874
imp 19875 89
imp 19876 89
imp 18940 19877
imp 19878 89
imp 19879 89
imp 19855 19880
imp 19881 89
imp 19865 89
imp 19862 19883
imp 19884 89
imp 19885 89
imp 19859 19886
imp 19887 89
imp 19888 89
imp 19856 19889
imp 19890 89
imp 19882 19891
imp 11597 19892
imp 2317 19893
imp 297 19894
all 19895
imp 18192 19037
imp 18192 19039
imp 18192 19041
imp 18192 19043
imp 19900 89
imp 19899 19901
imp 19902 89
imp 19903 89
imp 19898 19904
imp 19905 89
imp 19906 89
imp 19897 19907
imp 19908 89
imp 19909 89
imp 19036 19910
imp 19911 89
imp 19912 89
imp 19449 19913
imp 19914 89
imp 19915 18392
imp 18300 19916
imp 7183 19917
imp 297 19918
all 19919
all 19920
imp 18235 18401
imp 18235 18403
imp 18235 18405
imp 18235 18407
imp 19925 89
imp 19924 19926
imp 19927 89
imp 19928 89
imp 19923 19929
imp 19930 89
imp 19931 89
imp 19922 19932
imp 19933 89
imp 19934 89
imp 18400 19935
imp 19936 89
imp 19937 89
imp 18982 19938
imp 19939 89
imp 19940 18392
imp 1656 19941
imp 7538 19942
imp 297 19943
all 19944
all 19945
all 19946
spec 18458 1747 18540
spec 19947 2203 19948
spec 19921 112 19949
spec 19896 127 19950
spec 19854 1 19951
mp 297 19952 18547
mp 2353 19953 3917
mp 2335 19954 3917
= 4574 2130
imp 19956 89
imp 4530 19957
imp 19958 89
imp 19959 89
all 19960
imp 19961 89
imp 4526 19962
imp 19963 89
imp 4572 19964
imp 19965 89
imp 6841 19850
imp 2317 19967
imp 2335 19968
imp 19966 19969
imp 19110 19970
imp 18575 19971
imp 4520 19972
= 4974 2238
imp 19974 89
imp 4930 19975
imp 19976 89
imp 19977 89
all 19978
imp 19979 89
imp 4926 19980
imp 19981 89
imp 4972 19982
imp 19983 89
imp 19574 19882
imp 11597 19985
imp 2317 19986
imp 19984 19987
imp 19152 19988
imp 18620 19989
imp 4920 19990
all 19991
= 5292 2089
imp 19993 89
imp 5248 19994
imp 19995 89
imp 19996 89
all 19997
imp 19998 89
imp 5244 19999
imp 20000 89
imp 5290 20001
imp 20002 89
imp 19134 19915
imp 18300 20004
imp 7183 20005
imp 20003 20006
imp 19182 20007
imp 18666 20008
imp 5238 20009
all 20010
all 20011
= 12803 4433
imp 20013 89
imp 5594 20014
imp 20015 89
imp 20016 89
all 20017
imp 20018 89
imp 5590 20019
imp 20020 89
imp 12801 20021
imp 20022 89
= 18705 2060
imp 20024 89
imp 5594 20025
imp 20026 89
imp 20027 89
all 20028
imp 20029 89
imp 5590 20030
imp 20031 89
imp 18703 20032
imp 20033 89
imp 18235 18361
imp 18235 18363
imp 18235 18365
imp 18235 18367
imp 20038 89
imp 20037 20039
imp 20040 89
imp 20041 89
imp 20036 20042
imp 20043 89
imp 20044 89
imp 20035 20045
imp 20046 89
imp 20047 89
imp 18360 20048
imp 20049 89
imp 20050 89
imp 18982 20051
imp 20052 89
imp 1871 20053
imp 10699 20054
imp 7538 20055
imp 20034 20056
imp 19213 20057
imp 20023 20058
imp 5584 20059
all 20060
all 20061
all 20062
= 12931 2027
imp 20064 89
imp 5937 20065
imp 20066 89
imp 20067 89
all 20068
imp 20069 89
imp 5933 20070
imp 20071 89
imp 12929 20072
imp 20073 89
= 18767 2191
imp 20075 89
imp 5937 20076
imp 20077 89
imp 20078 89
all 20079
imp 20080 89
imp 5933 20081
imp 20082 89
imp 18765 20083
imp 20084 89
imp 18305 1879
imp 18305 1883
imp 18305 1887
imp 18305 1891
imp 20089 89
imp 20088 20090
imp 20091 89
imp 20092 89
imp 20087 20093
imp 20094 89
imp 20095 89
imp 20086 20096
imp 20097 89
imp 20098 89
imp 1876 20099
imp 20100 89
imp 20101 89
imp 18301 20102
imp 20103 89
imp 1871 20104
imp 1854 20105
imp 19035 20106
imp 20085 20107
imp 19259 20108
imp 20074 20109
imp 5927 20110
all 20111
all 20112
all 20113
all 20114
= 18813 1992
imp 20116 89
imp 6290 20117
imp 20118 89
imp 20119 89
all 20120
imp 20121 89
imp 6286 20122
imp 20123 89
imp 18811 20124
imp 20125 89
= 18841 2051
imp 20127 89
imp 6290 20128
imp 20129 89
imp 20130 89
all 20131
imp 20132 89
imp 6286 20133
imp 20134 89
imp 18839 20135
imp 20136 89
imp 20137 1910
imp 19322 20138
imp 20126 20139
imp 6280 20140
all 20141
all 20142
all 20143
all 20144
all 20145
= 1786 1946
imp 20147 89
imp 1784 20148
imp 20149 89
imp 20150 89
all 20151
imp 20152 89
imp 1780 20153
imp 20154 89
imp 1776 20155
imp 20156 89
= 1816 4433
imp 20158 89
imp 1784 20159
imp 20160 89
imp 20161 89
all 20162
imp 20163 89
imp 1780 20164
imp 20165 89
imp 1814 20166
imp 20167 89
imp 20168 1910
imp 19353 20169
imp 20157 20170
imp 18885 20171
all 20172
all 20173
all 20174
all 20175
all 20176
all 20177
spec 2049 2164 3917
spec 20178 2159 20179
spec 20146 1747 20180
spec 20115 2203 20181
spec 20063 309 20182
spec 20012 112 20183
spec 19992 127 20184
spec 19973 1 20185
mp 2158 20186 3917
mp 2233 20187 3917
mp 2218 20188 3917
mp 2278 20189 3917
mp 2353 20190 3917
mp 2335 20191 3917
mp 2391 20192 3917
mp 19825 19955 20193
mp 1517 19796 20194
imp 6841 191
imp 19966 20196
imp 4520 20197
imp 4921 393
* 2127 17
+ 20200 1
= 20201 2238
imp 20202 89
imp 4930 20203
imp 20204 89
imp 20205 89
all 20206
imp 20207 89
imp 4926 20208
imp 20209 89
imp 20199 20210
imp 20211 89
imp 20212 3357
imp 4920 20213
all 20214
spec 3576 2159 3917
spec 20215 309 20216
spec 20198 1 20217
mp 2158 20218 3917
mp 2278 20219 3917
mp 2391 20220 3917
mp 191 20195 20221
intro 20222
intro 20223
intro 20224
intro 20225
intro 20226
intro 20227
intro 20228
intro 20229
intro 20230
intro 20231
intro 20232
intro 20233
intro 20234
intro 20235
intro 20236
intro 20237
intro 20238
intro 20239
intro 20240
intro 20241
gen 20242
gen 20243
gen 20244
gen 20245
gen 20246
gen 20247
gen 20248
gen 20249
gen 20250
gen 20251
gen 20252
gen 20253
gen 20254
gen 20255
gen 20256
gen 20257
gen 20258
gen 20259
gen 20260
gen 20261
gen 20262
gen 20263
gen 20264
mp 3620 17667 20265
intro 20266
= 0 51
= 304 51
imp 20269 89
all 20270
imp 20271 89
imp 3400 89
imp 308 20273
spec 189 0 3917
spec 20274 51 20275
spec 483 0 3917
mp 20272 20276 20277
refl 1
law 20279
subst 2101 1 0 3917 20280
subst 3400 1 51 3917 20281
mp 20268 20278 20282
intro 20283
dne 20284
intro 20285
mp 1514 3917 3917
intro 20287
intro 20288
mp 1516 3917 20289
intro 20290
dne 20291
mp 1504 3917 3917
intro 20293
intro 20294
mp 1513 20292 20295
intro 20296
dne 20297
mp 1442 20298 3917
mp 1466 20299 3917
mp 721 20286 20300
intro 20301
mp 1497 3917 3917
intro 20303
intro 20304
mp 1499 3917 20305
intro 20306
dne 20307
mp 1494 3917 3917
intro 20309
intro 20310
mp 1496 20308 20311
intro 20312
dne 20313
mp 1491 3917 3917
intro 20315
intro 20316
mp 1493 20314 20317
intro 20318
dne 20319
mp 1466 20320 3917
mp 1449 20321 3917
mp 393 20302 20322
intro 20323
mp 1479 3917 3917
intro 20325
intro 20326
mp 1481 3917 20327
intro 20328
dne 20329
mp 1476 3917 3917
intro 20331
intro 20332
mp 1478 20330 20333
intro 20334
dne 20335
mp 1473 3917 3917
intro 20337
intro 20338
mp 1475 20336 20339
intro 20340
dne 20341
mp 1445 20342 3917
mp 1466 20343 3917
mp 505 20324 20344
intro 20345
mp 1459 3917 3917
intro 20347
intro 20348
mp 1461 3917 20349
intro 20350
dne 20351
mp 1456 3917 3917
intro 20353
intro 20354
mp 1458 20352 20355
intro 20356
dne 20357
mp 1453 3917 3917
intro 20359
intro 20360
mp 1455 20358 20361
intro 20362
dne 20363
mp 1449 20364 3917
mp 1445 20365 3917
mp 1442 20346 20366
intro 20367
= 8 395
imp 20369 89
all 20370
imp 20371 89
imp 20372 10545
imp 18167 20373
spec 214 127 3917
spec 20374 51 20375
mp 1439 20376 3917
= 0 127
imp 20378 89
= 2 252
imp 20380 89
all 20381
imp 20382 89
imp 20273 308
imp 97 20384
spec 210 0 3917
spec 20385 127 20386
spec 97 127 3917
mp 20383 20387 20388
subst 191 0 127 3917 18547
mp 1463 3917 20390
intro 20391
mp 20379 20389 20392
mp 2593 20377 20393
mp 1466 20368 20394
mp 3557 3917 20395
intro 20396
refl 395
law 20398
subst 1669 395 51 3917 20399
subst 3227 51 395 20400 3917
mp 3550 3917 20401
refl 252
law 20403
subst 1674 252 51 3917 20404
subst 1569 51 252 20405 3917
mp 3551 3917 20406
= 127 1
refl 127
law 20409
subst 1679 127 0 3917 20410
subst 20408 0 127 20411 3917
mp 3179 20407 20412
intro 20413
mp 3554 20402 20414
intro 20415
intro 20416
mp 1502 3917 3917
intro 20418
intro 20419
mp 1516 3917 20420
intro 20421
dne 20422
mp 1442 20423 3917
mp 1463 20424 3917
mp 191 20417 20425
intro 20426
mp 1487 3917 3917
intro 20428
intro 20429
mp 1496 20308 20430
intro 20431
dne 20432
mp 1463 20433 3917
mp 1449 20434 3917
mp 1485 20427 20435
intro 20436
mp 1471 3917 3917
intro 20438
intro 20439
mp 1475 20336 20440
intro 20441
dne 20442
mp 1445 20443 3917
mp 1463 20444 3917
mp 1467 20437 20445
intro 20446
mp 1442 20447 20366
mp 3557 3917 20448
intro 20449
mp 1663 20397 20450
intro 20451
dne 20452
intro 20453
= 8 309
imp 20455 89
all 20456
imp 20457 89
= 395 1
imp 20458 20459
imp 18141 20460
spec 214 252 3917
spec 20461 51 20462
mp 1434 20463 3917
= 0 252
imp 20465 89
= 2 395
imp 20467 89
all 20468
imp 20469 89
spec 20385 252 20386
spec 97 252 3917
mp 20470 20471 20472
subst 191 0 252 3917 18547
mp 1441 3917 20474
intro 20475
mp 20466 20473 20476
mp 2982 20464 20477
mp 1445 20454 20478
mp 3557 3917 20479
intro 20480
subst 1674 252 0 3917 20404
subst 1569 0 252 20482 3917
mp 3551 3917 20483
subst 1679 127 51 3917 20410
subst 20408 51 127 20485 3917
mp 3179 20484 20486
intro 20487
mp 3554 20402 20488
intro 20489
intro 20490
mp 1511 3917 3917
intro 20492
intro 20493
mp 1513 20292 20494
intro 20495
dne 20496
mp 1508 3917 3917
intro 20498
intro 20499
mp 1510 20497 20500
intro 20501
dne 20502
mp 1446 20503 3917
mp 1466 20504 3917
mp 191 20491 20505
intro 20506
mp 393 20507 20322
intro 20508
mp 1469 3917 3917
intro 20510
intro 20511
mp 1478 20330 20512
intro 20513
dne 20514
mp 1441 20515 3917
mp 1466 20516 3917
mp 1467 20509 20517
intro 20518
mp 1451 3917 3917
intro 20520
intro 20521
mp 1455 20358 20522
intro 20523
dne 20524
mp 1449 20525 3917
mp 1441 20526 3917
mp 1446 20519 20527
intro 20528
mp 1466 20529 20394
mp 3557 3917 20530
intro 20531
mp 1506 3917 3917
intro 20533
intro 20534
mp 1510 20497 20535
intro 20536
dne 20537
mp 1446 20538 3917
mp 1463 20539 3917
mp 721 20286 20540
intro 20541
mp 1485 20542 20435
intro 20543
mp 1465 3917 3917
intro 20545
intro 20546
mp 1481 3917 20547
intro 20548
dne 20549
mp 1441 20550 3917
mp 1463 20551 3917
mp 505 20544 20552
intro 20553
mp 1446 20554 20527
mp 3557 3917 20555
intro 20556
mp 1663 20532 20557
intro 20558
dne 20559
mp 3557 3917 20560
intro 20561
mp 1877 20481 20562
intro 20563
dne 20564
intro 20565
= 8 400
imp 20567 89
all 20568
imp 20569 89
imp 20570 11856
imp 18114 20571
spec 214 395 3917
spec 20572 51 20573
mp 1429 20574 3917
= 0 395
imp 20576 89
= 2 309
imp 20578 89
all 20579
imp 20580 89
spec 20385 395 20386
spec 97 395 3917
mp 20581 20582 20583
subst 191 0 395 3917 18547
mp 1440 3917 20585
intro 20586
mp 20577 20584 20587
mp 1780 20575 20588
mp 1449 20566 20589
mp 3557 3917 20590
intro 20591
subst 1669 395 0 3917 20399
subst 3227 0 395 20593 3917
mp 3550 3917 20594
mp 3179 20407 20486
intro 20596
mp 3554 20595 20597
intro 20598
intro 20599
mp 191 20600 20505
intro 20601
mp 1489 3917 3917
intro 20603
intro 20604
mp 1493 20314 20605
intro 20606
dne 20607
mp 1466 20608 3917
mp 1440 20609 3917
mp 1485 20602 20610
intro 20611
mp 505 20612 20344
intro 20613
mp 1448 3917 3917
intro 20615
intro 20616
mp 1458 20352 20617
intro 20618
dne 20619
mp 1440 20620 3917
mp 1445 20621 3917
mp 1446 20614 20622
intro 20623
mp 1466 20624 20394
mp 3557 3917 20625
intro 20626
mp 1484 3917 3917
intro 20628
intro 20629
mp 1499 3917 20630
intro 20631
dne 20632
mp 1463 20633 3917
mp 1440 20634 3917
mp 393 20542 20635
intro 20636
mp 1467 20637 20445
intro 20638
mp 1446 20639 20622
mp 3557 3917 20640
intro 20641
mp 1663 20627 20642
intro 20643
dne 20644
intro 20645
mp 1445 20646 20478
mp 3557 3917 20647
intro 20648
mp 1485 20302 20610
intro 20650
mp 1467 20651 20517
intro 20652
mp 1444 3917 3917
intro 20654
intro 20655
mp 1461 3917 20656
intro 20657
dne 20658
mp 1440 20659 3917
mp 1441 20660 3917
mp 1442 20653 20661
intro 20662
mp 1466 20663 20394
mp 3557 3917 20664
intro 20665
mp 3179 20484 20412
intro 20667
mp 3554 20595 20668
intro 20669
intro 20670
mp 191 20671 20425
intro 20672
mp 393 20673 20635
intro 20674
mp 505 20675 20552
intro 20676
mp 1442 20677 20661
mp 3557 3917 20678
intro 20679
mp 1663 20666 20680
intro 20681
dne 20682
mp 3557 3917 20683
intro 20684
mp 1877 20649 20685
intro 20686
dne 20687
mp 3557 3917 20688
intro 20689
mp 4181 20592 20690
intro 20691
dne 20692
intro 20693
intro 20694
intro 20695
intro 20696
intro 20697
intro 20698
intro 20699
intro 20700
gen 20701
gen 20702
gen 20703
gen 20704
gen 20705
gen 20706
gen 20707
mp 3572 20267 20708
intro 20709
imp 6103 104
imp 5391 20711
imp 2391 104
imp 5735 20713
all 20714
imp 505 2367
= 1583 511
imp 20717 89
all 20718
imp 20719 89
imp 20720 89
imp 1201 20721
imp 20722 89
imp 499 20723
imp 20724 89
imp 20716 20725
imp 20726 89
imp 505 1664
= 1389 511
imp 20729 89
all 20730
imp 20731 89
imp 20732 89
imp 1000 20733
imp 20734 89
imp 499 20735
imp 20736 89
imp 20728 20737
imp 20738 89
imp 20739 104
imp 20727 20740
all 20741
all 20742
spec 1599 252 3917
spec 20743 216 20744
spec 20715 1 20745
spec 20712 127 20746
= 1786 511
imp 20748 89
imp 1784 20749
imp 20750 89
imp 20751 89
all 20752
imp 20753 89
imp 1780 20754
imp 20755 89
imp 1776 20756
imp 20757 89
* 309 17
+ 20759 1
= 20760 511
imp 20761 89
imp 1784 20762
imp 20763 89
imp 20764 89
all 20765
imp 20766 89
imp 1780 20767
imp 20768 89
imp 1483 20769
imp 20770 89
* 400 112
+ 20772 1
= 20773 1747
imp 20774 89
imp 4028 20775
imp 20776 89
imp 20777 89
all 20778
imp 20779 89
imp 4024 20780
imp 20781 89
imp 17690 20782
imp 20783 89
= 4030 1747
imp 20785 89
imp 4028 20786
imp 20787 89
imp 20788 89
all 20789
imp 20790 89
imp 4024 20791
imp 20792 89
imp 4020 20793
imp 20794 89
imp 20795 1569
imp 20784 20796
* 511 17
+ 20798 1
= 20799 2203
imp 20800 89
imp 12301 20801
imp 20802 89
imp 20803 89
all 20804
imp 20805 89
imp 12297 20806
imp 20807 89
imp 17759 20808
imp 20809 89
= 12303 2203
imp 20811 89
imp 12301 20812
imp 20813 89
imp 20814 89
all 20815
imp 20816 89
imp 12297 20817
imp 20818 89
imp 12293 20819
imp 20820 89
imp 20821 104
imp 20810 20822
all 20823
= 2751 1721
imp 20825 89
imp 1360 20826
imp 20827 89
imp 20828 89
all 20829
imp 20830 89
imp 499 20831
imp 20832 89
imp 2880 20833
imp 20834 89
imp 20835 104
imp 3226 20836
all 20837
all 20838
spec 2894 400 3917
spec 20839 395 20840
spec 20824 5 20841
spec 20797 252 20842
= 14900 1747
imp 20844 89
imp 292 20845
imp 20846 89
imp 20847 89
all 20848
imp 20849 89
imp 308 20850
imp 20851 89
imp 14899 20852
imp 20853 89
= 2301 14970
imp 20855 89
all 20856
imp 20857 89
+ 14975 395
= 17 20859
imp 20860 89
all 20861
imp 20862 89
imp 20863 89
imp 20858 20864
imp 20865 89
imp 20866 89
imp 14968 20867
imp 20868 89
imp 20869 89
imp 232 20870
imp 20871 89
imp 20872 89
all 20873
imp 20874 89
imp 20875 89
all 20876
imp 20877 89
imp 15019 3227
imp 20878 20879
= 169 2159
imp 20881 89
all 20882
imp 20883 89
imp 20884 1741
all 20885
all 20886
* 4650 5
s 20888
= 563 20889
imp 20890 89
all 20891
imp 20892 89
* 1 20889
+ 20894 127
= 17 20895
imp 20896 89
all 20897
imp 20898 89
imp 20899 89
imp 20893 20900
imp 20901 89
imp 20902 89
imp 20887 20903
imp 20904 89
imp 20905 89
imp 232 20906
imp 20907 89
imp 20908 89
all 20909
imp 20910 89
imp 20911 89
all 20912
imp 20913 89
= 330 20889
imp 20915 89
all 20916
imp 20917 89
+ 20894 112
= 17 20919
imp 20920 89
all 20921
imp 20922 89
imp 20923 89
imp 20918 20924
imp 20925 89
imp 20926 89
imp 20887 20927
imp 20928 89
imp 20929 89
imp 232 20930
imp 20931 89
imp 20932 89
all 20933
imp 20934 89
imp 20935 89
all 20936
imp 20937 89
imp 20938 104
imp 20914 20939
all 20940
spec 15037 309 15038
spec 20941 17 20942
spec 20880 395 20943
mp 3533 20944 3917
mp 1775 20945 3917
subst 20854 17 395 20946 3917
mp 20771 20843 20947
mp 20758 20948 3917
subst 16532 5 252 20949 3917
mp 5747 20747 20950
mp 4218 20951 3917
subst 104 127 112 3917 20952
intro 20953
intro 20954
intro 20955
gen 20956
gen 20957
gen 20958
intro 20959
intro 20960
intro 20961
intro 20962
gen 20963
gen 20964
gen 20965
gen 20966
gen 20967
gen 20968
mp 3549 20710 20969
intro 20970
= 1343 252
imp 20972 89
imp 1000 20973
imp 20974 89
imp 20975 89
all 20976
imp 20977 89
imp 387 20978
imp 20979 89
imp 394 20980
imp 20981 89
imp 20982 89
all 20983
= 1343 395
imp 20985 89
imp 1000 20986
imp 20987 89
imp 20988 89
all 20989
imp 20990 89
imp 387 20991
imp 20992 89
imp 394 20993
imp 20994 89
imp 20995 89
all 20996
imp 20997 89
spec 1385 112 3917
spec 20998 1 20999
= 2059 127
imp 21001 89
all 21002
imp 21003 89
= 2301 252
imp 21005 89
all 21006
imp 21007 89
imp 16557 89
all 21009
imp 16622 89
all 21011
imp 21012 89
imp 387 21013
imp 21014 89
imp 394 21015
imp 21016 89
imp 21017 89
all 21018
imp 21019 89
spec 1385 127 3917
spec 21020 17 21021
= 2282 395
imp 21023 89
all 21024
imp 21025 89
= 2953 309
imp 21027 89
all 21028
imp 21029 89
* 252 216
= 21031 0
imp 21032 191
* 395 216
= 304 21034
imp 21035 89
all 21036
imp 21037 89
* 309 216
= 7 21039
imp 21040 89
all 21041
imp 21042 89
* 21034 5
+ 21044 1
= 21045 511
imp 21046 89
imp 21043 21047
imp 21048 89
imp 21049 89
all 21050
imp 21051 89
imp 21038 21052
imp 21053 89
imp 21033 21054
imp 21055 89
imp 21056 89
all 21057
imp 3937 89
* 127 216
spec 1385 309 3917
spec 21059 21060 21061
= 1746 400
imp 21063 89
all 21064
imp 21065 89
= 21034 0
imp 21067 191
= 304 21039
imp 21069 89
all 21070
imp 21071 89
* 400 216
= 7 21073
imp 21074 89
all 21075
imp 21076 89
* 21039 5
+ 21078 1
= 21079 511
imp 21080 89
imp 21077 21081
imp 21082 89
imp 21083 89
all 21084
imp 21085 89
imp 21072 21086
imp 21087 89
imp 21068 21088
imp 21089 89
imp 21090 89
all 21091
spec 21059 21031 21061
= 4670 511
imp 21094 89
all 21095
imp 21096 89
* 309 748
+ 21098 1
= 21099 511
imp 21100 89
all 21101
imp 21102 89
= 4670 21098
imp 21104 89
all 21105
imp 21106 89
* 400 2281
= 4253 21108
imp 21109 89
all 21110
imp 21111 89
+ 21108 1
= 21113 5
imp 21114 89
all 21115
imp 21116 89
= 4253 5
imp 21118 89
all 21119
imp 21120 89
imp 21117 21121
imp 21112 21122
= 4651 17
imp 21124 89
all 21125
imp 21126 89
= 4651 5
imp 21128 89
all 21129
imp 21130 89
imp 108 21131
imp 21127 21132
all 21133
* 395 531
spec 125 1745 3917
spec 21134 21135 21136
spec 21123 400 21137
= 1786 1747
imp 21139 89
imp 1784 21140
imp 21141 89
imp 21142 89
all 21143
imp 21144 89
imp 1780 21145
imp 21146 89
imp 1776 21147
imp 21148 89
= 4030 2203
imp 21150 89
imp 4028 21151
imp 21152 89
imp 21153 89
all 21154
imp 21155 89
imp 4024 21156
imp 21157 89
imp 4020 21158
imp 21159 89
* 400 6
= 4253 21161
imp 21162 89
all 21163
imp 21164 89
imp 21160 21165
imp 4024 21166
= 4651 2741
imp 21168 89
all 21169
imp 21170 89
imp 3982 21171
imp 387 21172
all 21173
spec 2749 511 3917
spec 21174 395 21175
spec 21167 252 21176
imp 15019 308
imp 2811 308
all 21179
spec 835 216 3917
mp 1622 21181 18124
spec 21180 309 21182
spec 21178 395 21183
mp 1775 21184 3917
mp 1780 21177 21185
mp 21149 21186 3917
mp 21107 21138 21187
= 1816 511
imp 21189 89
all 21190
imp 21191 89
= 21099 1815
imp 21193 89
all 21194
imp 21195 89
* 400 252
= 21113 21197
imp 21198 89
all 21199
imp 21200 89
+ 21197 1
= 21202 5
imp 21203 89
all 21204
imp 21205 89
imp 21206 21117
imp 21201 21207
* 511 2952
+ 21209 1
= 21210 17
imp 21211 89
all 21212
imp 21213 89
= 21210 5
imp 21215 89
all 21216
imp 21217 89
imp 108 21218
imp 21214 21219
all 21220
* 395 112
spec 125 21135 3917
spec 21221 21222 21223
spec 21208 400 21224
= 1425 309
imp 21226 89
all 21227
imp 21228 89
= 17668 400
imp 21230 89
all 21231
imp 21232 89
= 2282 5
imp 21234 89
all 21235
imp 21236 89
= 21113 4029
imp 21238 89
all 21239
imp 21240 89
imp 21237 21241
imp 21233 21242
= 17737 511
imp 21244 89
all 21245
imp 21246 89
= 20799 12302
imp 21248 89
all 21249
imp 21250 89
imp 108 21251
imp 21247 21252
all 21253
= 17807 112
imp 21255 89
all 21256
imp 21257 89
* 1747 17
+ 21259 1
= 21260 148
imp 21261 89
all 21262
imp 21263 89
imp 108 21264
imp 21258 21265
all 21266
all 21267
spec 157 395 3917
spec 21268 395 21269
spec 21254 531 21270
spec 21243 112 21271
spec 92 395 3917
mp 21229 21272 21273
+ 1627 51
+ 3329 1
+ 3329 51
= 21276 21277
imp 1784 21190
imp 21279 89
imp 21280 89
all 21281
imp 21282 89
imp 1780 21283
imp 21284 89
imp 1814 21285
imp 21286 89
= 4670 14970
imp 21288 89
all 21289
imp 21290 89
+ 14975 1747
= 17 21292
imp 21293 89
all 21294
imp 21295 89
imp 21296 89
imp 21291 21297
imp 21298 89
imp 21299 89
imp 14968 21300
imp 21301 89
imp 21302 89
imp 232 21303
imp 21304 89
imp 21305 89
all 21306
imp 21307 89
imp 21308 89
all 21309
imp 21310 89
imp 2264 1463
= 21202 1747
imp 21313 89
imp 4028 21314
imp 21315 89
imp 21316 89
all 21317
imp 21318 89
imp 4024 21319
imp 21320 89
imp 21312 21321
imp 21322 89
imp 5404 721
imp 21323 21324
imp 21311 21325
= 4253 20889
imp 21327 89
all 21328
imp 21329 89
+ 20894 2203
= 17 21331
imp 21332 89
all 21333
imp 21334 89
imp 21335 89
imp 21330 21336
imp 21337 89
imp 21338 89
imp 20887 21339
imp 21340 89
imp 21341 89
imp 232 21342
imp 21343 89
imp 21344 89
all 21345
imp 21346 89
imp 21347 89
all 21348
imp 21349 89
imp 20810 2114
imp 21350 21351
all 21352
= 169 2164
imp 21354 89
all 21355
imp 21356 89
imp 21357 1741
all 21358
all 21359
* 4272 5
s 21361
= 2059 21362
imp 21363 89
all 21364
imp 21365 89
* 1 21362
+ 21367 252
= 17 21368
imp 21369 89
all 21370
imp 21371 89
imp 21372 89
imp 21366 21373
imp 21374 89
imp 21375 89
imp 21360 21376
imp 21377 89
imp 21378 89
imp 232 21379
imp 21380 89
imp 21381 89
all 21382
imp 21383 89
imp 21384 89
all 21385
imp 21386 89
imp 3226 2114
imp 21387 21388
all 21389
all 21390
spec 21391 395 3917
spec 21353 112 21392
spec 21326 17 21393
mp 1775 21394 3917
mp 21287 21395 3917
mp 4205 21396 3917
refl 17
law 21398
subst 1387 17 51 21397 21399
refl 21275
law 21401
subst 21278 51 17 21400 21402
+ 3329 112
= 1 21404
= 21276 127
imp 21406 89
imp 1859 21407
imp 21408 89
imp 21409 89
all 21410
imp 21411 89
imp 1622 21412
imp 21413 89
imp 16506 21414
imp 21415 89
imp 1616 393
* 216 17
+ 21418 1
= 21419 252
imp 21420 89
imp 1859 21421
imp 21422 89
imp 21423 89
all 21424
imp 21425 89
imp 1622 21426
imp 21427 89
imp 21417 21428
imp 21429 89
imp 5404 21406
imp 21430 21431
= 21419 395
imp 21433 89
imp 1859 21434
imp 21435 89
imp 21436 89
all 21437
imp 21438 89
imp 1622 21439
imp 21440 89
imp 21417 21441
imp 21442 89
= 21276 252
imp 5747 21444
imp 21443 21445
all 21446
= 1361 309
imp 21448 89
imp 1360 21449
imp 21450 89
imp 21451 89
all 21452
imp 21453 89
imp 499 21454
imp 21455 89
imp 506 21456
imp 21457 89
imp 505 1674
= 1389 309
imp 21460 89
all 21461
imp 21462 89
imp 21463 89
imp 1000 21464
imp 21465 89
imp 499 21466
imp 21467 89
imp 21459 21468
imp 21469 89
imp 21470 20985
imp 21458 21471
all 21472
all 21473
spec 2721 112 3917
spec 21474 216 21475
spec 21447 1 21476
spec 21432 17 21477
imp 21444 89
imp 1859 21479
imp 21480 89
imp 21481 89
all 21482
imp 21483 89
imp 1622 21484
imp 21485 89
imp 16506 21486
imp 21487 89
imp 21488 89
all 21489
spec 20998 216 20999
= 21276 395
imp 21492 89
imp 1859 21493
imp 21494 89
imp 21495 89
all 21496
imp 21497 89
imp 1622 21498
imp 21499 89
imp 16506 21500
imp 21501 89
= 21039 0
imp 21503 393
= 304 21073
imp 21505 89
all 21506
imp 21507 89
* 511 216
= 7 21509
imp 21510 89
all 21511
imp 21512 89
* 21073 17
+ 21514 1
= 21515 1747
imp 21516 89
imp 21513 21517
imp 21518 89
imp 21519 89
all 21520
imp 21521 89
imp 21508 21522
imp 21523 89
imp 21504 21524
imp 21525 89
imp 21503 191
* 21073 5
+ 21528 1
= 21529 1747
imp 21530 89
imp 21513 21531
imp 21532 89
imp 21533 89
all 21534
imp 21535 89
imp 21508 21536
imp 21537 89
imp 21527 21538
imp 21539 89
= 21073 0
imp 21541 393
= 304 21509
imp 21543 89
all 21544
imp 21545 89
* 1747 216
= 7 21547
imp 21548 89
all 21549
imp 21550 89
* 21509 17
+ 21552 1
= 21553 2203
imp 21554 89
imp 21551 21555
imp 21556 89
imp 21557 89
all 21558
imp 21559 89
imp 21546 21560
imp 21561 89
imp 21542 21562
imp 21563 89
imp 21541 191
* 21509 5
+ 21566 1
= 21567 2203
imp 21568 89
imp 21551 21569
imp 21570 89
imp 21571 89
all 21572
imp 21573 89
imp 21546 21574
imp 21575 89
imp 21565 21576
imp 21577 89
imp 21578 104
imp 21564 21579
= 21509 0
imp 21581 393
= 304 21547
imp 21583 89
all 21584
imp 21585 89
* 2203 216
= 7 21587
imp 21588 89
all 21589
imp 21590 89
* 21547 17
+ 21592 1
= 21593 1721
imp 21594 89
imp 21591 21595
imp 21596 89
imp 21597 89
all 21598
imp 21599 89
imp 21586 21600
imp 21601 89
imp 21582 21602
imp 21603 89
imp 21581 191
* 21547 5
+ 21606 1
= 21607 1721
imp 21608 89
imp 21591 21609
imp 21610 89
imp 21611 89
all 21612
imp 21613 89
imp 21586 21614
imp 21615 89
imp 21605 21616
imp 21617 89
imp 21618 104
imp 21604 21619
all 21620
= 2751 2161
imp 21622 89
imp 1360 21623
imp 21624 89
imp 21625 89
all 21626
imp 21627 89
imp 499 21628
imp 21629 89
imp 2880 21630
imp 21631 89
imp 21632 104
imp 3855 21633
all 21634
all 21635
spec 2894 511 3917
spec 21636 21039 21637
spec 21621 1 21638
spec 21580 5 21639
imp 1615 1441
* 511 395
+ 21642 1
= 21643 2203
imp 21644 89
imp 12301 21645
imp 21646 89
imp 21647 89
all 21648
imp 21649 89
imp 12297 21650
imp 21651 89
imp 21641 21652
imp 21653 89
imp 21502 21578
imp 21654 21655
imp 1622 21656
imp 12297 21657
= 21260 1721
imp 21659 89
imp 4068 21660
imp 21661 89
imp 21662 89
all 21663
imp 21664 89
imp 4064 21665
imp 21666 89
imp 17842 21667
imp 21668 89
= 21276 17
imp 21670 89
imp 1859 21671
imp 21672 89
imp 21673 89
all 21674
imp 21675 89
imp 1622 21676
imp 21677 89
imp 16506 21678
imp 21679 89
imp 21680 21618
imp 21669 21681
imp 1622 21682
imp 4064 21683
all 21684
* 2203 17
+ 21686 1
= 21687 2161
imp 21688 89
imp 12328 21689
imp 21690 89
imp 21691 89
all 21692
imp 21693 89
imp 12324 21694
imp 21695 89
imp 17930 21696
imp 21697 89
= 21259 0
imp 21699 191
* 2203 112
= 304 21701
imp 21702 89
all 21703
imp 21704 89
* 1721 127
= 7 21706
imp 21707 89
all 21708
imp 21709 89
* 21701 5
+ 21711 1
= 21712 2161
imp 21713 89
imp 21710 21714
imp 21715 89
imp 21716 89
all 21717
imp 21718 89
imp 21705 21719
imp 21720 89
imp 21700 21721
imp 21722 89
imp 2918 21723
imp 21698 21724
imp 499 21725
imp 12324 21726
all 21727
all 21728
= 147 2159
imp 21730 89
imp 1561 21731
imp 21732 89
imp 21733 89
all 21734
imp 21735 89
imp 945 21736
imp 21737 89
imp 2896 21738
imp 21739 89
= 2931 2159
imp 21741 89
imp 2929 21742
imp 21743 89
imp 21744 89
all 21745
imp 21746 89
imp 2924 21747
imp 21748 89
imp 2920 21749
imp 21750 89
imp 2918 21751
imp 21740 21752
imp 499 21753
imp 945 21754
all 21755
all 21756
all 21757
spec 2950 511 3917
spec 21758 309 21759
spec 21729 216 21760
spec 21685 127 21761
spec 21658 1 21762
imp 20938 308
spec 21180 400 21182
spec 21764 309 21765
mp 21311 21766 3917
mp 4024 21763 21767
mp 1622 21768 18124
mp 21323 21769 3917
mp 21488 21770 3917
mp 21540 21640 21771
mp 21526 21772 3917
subst 21502 1 5 21773 3917
mp 21430 3917 21774
intro 21775
gen 21776
mp 21490 21491 21777
intro 21778
dne 21779
mp 21416 21478 21780
mp 4205 21781 3917
refl 1645
law 21783
subst 21405 1645 112 21782 21784
subst 20408 1645 21275 21403 21785
refl 112
law 21787
subst 5392 112 21275 21786 21788
+ 21418 51
= 7 21790
imp 21791 89
all 21792
imp 21793 89
= 21418 1627
imp 3421 3302
imp 3264 21796
all 21797
all 21798
all 21799
all 21800
all 21801
all 21802
all 21803
imp 21804 1569
spec 3404 5 3917
spec 21805 1 21806
+ 4493 2203
= 169 21808
imp 21809 89
all 21810
imp 21811 89
imp 21812 1741
all 21813
all 21814
+ 2128 511
s 21816
* 21817 5
s 21818
= 2953 21819
imp 21820 89
all 21821
imp 21822 89
* 1 21819
+ 21824 400
= 17 21825
imp 21826 89
all 21827
imp 21828 89
imp 21829 89
imp 21823 21830
imp 21831 89
imp 21832 89
imp 21815 21833
imp 21834 89
imp 21835 89
imp 232 21836
imp 21837 89
imp 21838 89
all 21839
imp 21840 89
imp 21841 89
all 21842
imp 21843 89
= 2988 2127
imp 21845 89
imp 2986 21846
imp 21847 89
imp 21848 89
all 21849
imp 21850 89
imp 2982 21851
imp 21852 89
imp 2978 21853
imp 21854 89
= 2059 21819
imp 21856 89
all 21857
imp 21858 89
+ 21824 252
= 17 21860
imp 21861 89
all 21862
imp 21863 89
imp 21864 89
imp 21859 21865
imp 21866 89
imp 21867 89
imp 21815 21868
imp 21869 89
imp 21870 89
imp 232 21871
imp 21872 89
imp 21873 89
all 21874
imp 21875 89
imp 21876 89
all 21877
imp 21878 89
= 1361 2169
imp 21880 89
imp 1360 21881
imp 21882 89
imp 21883 89
all 21884
imp 21885 89
imp 499 21886
imp 21887 89
imp 506 21888
imp 21889 89
imp 21890 3228
imp 21879 21891
imp 3191 21892
imp 21855 21893
imp 21844 21894
all 21895
all 21896
all 21897
all 21898
all 21899
all 21900
all 21901
imp 21067 393
* 21039 17
+ 21904 1
= 21905 1747
imp 21906 89
imp 21077 21907
imp 21908 89
imp 21909 89
all 21910
imp 21911 89
imp 21072 21912
imp 21913 89
imp 21903 21914
imp 21915 89
= 169 4650
imp 21917 89
all 21918
imp 21919 89
imp 21920 1741
all 21921
all 21922
s 21509
+ 21924 1
s 1748
* 21926 5
s 21927
= 21925 21928
imp 21929 89
all 21930
imp 21931 89
* 1 21928
+ 21933 21509
= 17 21934
imp 21935 89
all 21936
imp 21937 89
imp 21938 89
imp 21932 21939
imp 21940 89
imp 21941 89
imp 21923 21942
imp 21943 89
imp 21944 89
imp 232 21945
imp 21946 89
imp 21947 89
all 21948
imp 21949 89
imp 21950 89
all 21951
imp 21952 89
= 169 4272
imp 21954 89
all 21955
imp 21956 89
imp 21957 1741
all 21958
all 21959
s 21547
+ 21961 1
s 4252
* 21963 5
s 21964
= 21962 21965
imp 21966 89
all 21967
imp 21968 89
* 1 21965
+ 21970 21547
= 17 21971
imp 21972 89
all 21973
imp 21974 89
imp 21975 89
imp 21969 21976
imp 21977 89
imp 21978 89
imp 21960 21979
imp 21980 89
imp 21981 89
imp 232 21982
imp 21983 89
imp 21984 89
all 21985
imp 21986 89
imp 21987 89
all 21988
imp 21989 89
imp 21503 505
* 21073 112
+ 21992 1
= 21993 2203
imp 21994 89
imp 21513 21995
imp 21996 89
imp 21997 89
all 21998
imp 21999 89
imp 21508 22000
imp 22001 89
imp 21991 22002
imp 22003 89
+ 4893 2203
= 169 22005
imp 22006 89
all 22007
imp 22008 89
imp 22009 1741
all 22010
all 22011
+ 2131 511
s 22013
* 22014 5
s 22015
= 2953 22016
imp 22017 89
all 22018
imp 22019 89
* 1 22016
+ 22021 400
= 17 22022
imp 22023 89
all 22024
imp 22025 89
imp 22026 89
imp 22020 22027
imp 22028 89
imp 22029 89
imp 22012 22030
imp 22031 89
imp 22032 89
imp 232 22033
imp 22034 89
imp 22035 89
all 22036
imp 22037 89
imp 22038 89
all 22039
imp 22040 89
= 2988 2130
imp 22042 89
imp 2986 22043
imp 22044 89
imp 22045 89
all 22046
imp 22047 89
imp 2982 22048
imp 22049 89
imp 2978 22050
imp 22051 89
= 2059 22016
imp 22053 89
all 22054
imp 22055 89
+ 22021 252
= 17 22057
imp 22058 89
all 22059
imp 22060 89
imp 22061 89
imp 22056 22062
imp 22063 89
imp 22064 89
imp 22012 22065
imp 22066 89
imp 22067 89
imp 232 22068
imp 22069 89
imp 22070 89
all 22071
imp 22072 89
imp 22073 89
all 22074
imp 22075 89
= 1361 2127
imp 22077 89
imp 1360 22078
imp 22079 89
imp 22080 89
all 22081
imp 22082 89
imp 499 22083
imp 22084 89
imp 506 22085
imp 22086 89
imp 22087 3228
imp 22076 22088
imp 3191 22089
imp 22052 22090
imp 22041 22091
all 22092
all 22093
all 22094
all 22095
all 22096
all 22097
all 22098
imp 22099 21804
imp 21540 22100
imp 22004 22101
imp 21990 22102
= 169 4630
imp 22104 89
all 22105
imp 22106 89
imp 22107 1741
all 22108
all 22109
s 21587
+ 22111 1
s 4650
* 22113 5
s 22114
= 22112 22115
imp 22116 89
all 22117
imp 22118 89
* 1 22115
+ 22120 21587
= 17 22121
imp 22122 89
all 22123
imp 22124 89
imp 22125 89
imp 22119 22126
imp 22127 89
imp 22128 89
imp 22110 22129
imp 22130 89
imp 22131 89
imp 232 22132
imp 22133 89
imp 22134 89
all 22135
imp 22136 89
imp 22137 89
all 22138
imp 22139 89
= 21553 1721
imp 22141 89
imp 21551 22142
imp 22143 89
imp 22144 89
all 22145
imp 22146 89
imp 21546 22147
imp 22148 89
imp 21542 22149
imp 22150 89
+ 2061 2203
= 169 22152
imp 22153 89
all 22154
imp 22155 89
imp 22156 1741
all 22157
all 22158
+ 4493 511
s 22160
* 22161 5
s 22162
= 2953 22163
imp 22164 89
all 22165
imp 22166 89
* 1 22163
+ 22168 400
= 17 22169
imp 22170 89
all 22171
imp 22172 89
imp 22173 89
imp 22167 22174
imp 22175 89
imp 22176 89
imp 22159 22177
imp 22178 89
imp 22179 89
imp 232 22180
imp 22181 89
imp 22182 89
all 22183
imp 22184 89
imp 22185 89
all 22186
imp 22187 89
= 2988 2238
imp 22189 89
imp 2986 22190
imp 22191 89
imp 22192 89
all 22193
imp 22194 89
imp 2982 22195
imp 22196 89
imp 2978 22197
imp 22198 89
= 2059 22163
imp 22200 89
all 22201
imp 22202 89
+ 22168 252
= 17 22204
imp 22205 89
all 22206
imp 22207 89
imp 22208 89
imp 22203 22209
imp 22210 89
imp 22211 89
imp 22159 22212
imp 22213 89
imp 22214 89
imp 232 22215
imp 22216 89
imp 22217 89
all 22218
imp 22219 89
imp 22220 89
all 22221
imp 22222 89
= 1361 2130
imp 22224 89
imp 1360 22225
imp 22226 89
imp 22227 89
all 22228
imp 22229 89
imp 499 22230
imp 22231 89
imp 506 22232
imp 22233 89
imp 22234 3228
imp 22223 22235
imp 3191 22236
imp 22199 22237
imp 22188 22238
all 22239
all 22240
all 22241
all 22242
all 22243
all 22244
all 22245
imp 22246 3311
imp 21578 22247
imp 22151 22248
imp 22140 22249
all 22250
= 169 5030
imp 22252 89
all 22253
imp 22254 89
imp 22255 1741
all 22256
all 22257
s 4272
* 22259 5
s 22260
= 2059 22261
imp 22262 89
all 22263
imp 22264 89
* 1 22261
+ 22266 252
= 17 22267
imp 22268 89
all 22269
imp 22270 89
imp 22271 89
imp 22265 22272
imp 22273 89
imp 22274 89
imp 22258 22275
imp 22276 89
imp 22277 89
imp 232 22278
imp 22279 89
imp 22280 89
all 22281
imp 22282 89
imp 22283 89
all 22284
imp 22285 89
+ 4441 2203
= 169 22287
imp 22288 89
all 22289
imp 22290 89
imp 22291 1741
all 22292
all 22293
+ 4893 511
s 22295
* 22296 5
s 22297
= 2953 22298
imp 22299 89
all 22300
imp 22301 89
* 1 22298
+ 22303 400
= 17 22304
imp 22305 89
all 22306
imp 22307 89
imp 22308 89
imp 22302 22309
imp 22310 89
imp 22311 89
imp 22294 22312
imp 22313 89
imp 22314 89
imp 232 22315
imp 22316 89
imp 22317 89
all 22318
imp 22319 89
imp 22320 89
all 22321
imp 22322 89
= 2988 2089
imp 22324 89
imp 2986 22325
imp 22326 89
imp 22327 89
all 22328
imp 22329 89
imp 2982 22330
imp 22331 89
imp 2978 22332
imp 22333 89
= 2059 22298
imp 22335 89
all 22336
imp 22337 89
+ 22303 252
= 17 22339
imp 22340 89
all 22341
imp 22342 89
imp 22343 89
imp 22338 22344
imp 22345 89
imp 22346 89
imp 22294 22347
imp 22348 89
imp 22349 89
imp 232 22350
imp 22351 89
imp 22352 89
all 22353
imp 22354 89
imp 22355 89
all 22356
imp 22357 89
= 1361 2238
imp 22359 89
imp 1360 22360
imp 22361 89
imp 22362 89
all 22363
imp 22364 89
imp 499 22365
imp 22366 89
imp 506 22367
imp 22368 89
imp 22369 3228
imp 22358 22370
imp 3191 22371
imp 22334 22372
imp 22323 22373
all 22374
all 22375
all 22376
all 22377
all 22378
all 22379
all 22380
imp 22381 3311
imp 20835 22382
imp 3855 22383
imp 22286 22384
all 22385
all 22386
= 2988 2060
imp 22388 89
imp 2986 22389
imp 22390 89
imp 22391 89
all 22392
imp 22393 89
imp 2982 22394
imp 22395 89
imp 2978 22396
imp 22397 89
imp 2100 3228
imp 3215 22399
imp 3191 22400
imp 22398 22401
imp 3167 22402
all 22403
all 22404
all 22405
all 22406
all 22407
all 22408
all 22409
imp 22410 3311
imp 21632 22411
imp 3800 22412
imp 2859 22413
all 22414
all 22415
all 22416
= 1361 2164
imp 22418 89
imp 1360 22419
imp 22420 89
imp 22421 89
all 22422
imp 22423 89
imp 499 22424
imp 22425 89
imp 506 22426
imp 22427 89
= 2988 2191
imp 22429 89
imp 2986 22430
imp 22431 89
imp 22432 89
all 22433
imp 22434 89
imp 2982 22435
imp 22436 89
imp 2978 22437
imp 22438 89
imp 22439 3231
imp 3167 22440
all 22441
all 22442
all 22443
all 22444
all 22445
all 22446
all 22447
imp 22448 3311
imp 3130 22449
imp 22428 22450
imp 2859 22451
all 22452
all 22453
all 22454
all 22455
spec 3320 511 3917
spec 22456 400 22457
spec 22417 2281 22458
spec 22387 21034 22459
spec 22251 5 22460
spec 22103 1 22461
* 112 216
s 22463
+ 22464 1
= 22465 21965
imp 22466 89
all 22467
imp 22468 89
+ 21970 22463
= 17 22470
imp 22471 89
all 22472
imp 22473 89
imp 22474 89
imp 22469 22475
imp 22476 89
imp 22477 89
imp 21960 22478
imp 22479 89
imp 22480 89
imp 232 22481
imp 22482 89
imp 22483 89
all 22484
imp 22485 89
imp 22486 89
all 22487
imp 22488 89
imp 15019 22489
imp 752 1741
all 22491
all 22492
= 22465 758
imp 22494 89
all 22495
imp 22496 89
+ 763 22463
= 17 22498
imp 22499 89
all 22500
imp 22501 89
imp 22502 89
imp 22497 22503
imp 22504 89
imp 22505 89
imp 22493 22506
imp 22507 89
imp 22508 89
imp 232 22509
imp 22510 89
imp 22511 89
all 22512
imp 22513 89
imp 22514 89
all 22515
imp 22516 89
imp 2811 22517
all 22518
spec 1248 216 3917
spec 22519 309 22520
spec 22490 395 22521
mp 1775 22522 3917
mp 21953 22462 22523
mp 21916 22524 3917
mp 21090 22525 3917
+ 1745 5
= 1746 22527
imp 22528 89
all 22529
imp 22530 89
= 4670 5
imp 22532 89
all 22533
imp 22534 89
imp 3288 22088
imp 3191 22536
imp 22052 22537
imp 3264 22538
all 22539
all 22540
all 22541
all 22542
all 22543
all 22544
imp 22535 22545
spec 22546 2953 3917
+ 1745 0
+ 22548 1
= 22549 22527
imp 22550 89
all 22551
imp 22552 89
= 1746 22548
imp 22554 89
all 22555
imp 22556 89
+ 1748 0
= 4670 22558
imp 22559 89
all 22560
imp 22561 89
+ 22558 1
= 22563 5
imp 22564 89
all 22565
imp 22566 89
imp 22567 22535
imp 22562 22568
= 4253 17
imp 22570 89
all 22571
imp 22572 89
imp 108 21121
imp 22573 22574
all 22575
+ 2952 0
spec 125 2952 3917
spec 22576 22577 22578
spec 22569 2953 22579
= 2952 22577
= 1745 1
imp 22582 22535
spec 110 2952 3917
spec 22583 22577 22584
+ 51 400
= 1 22548
= 22548 1
+ 22586 0
add0 22586
law 22590
+ 1 0
= 22548 22592
+ 400 51
+ 1 511
= 17737 22595
spec 15 400 3917
spec 22596 51 22597
+ 511 51
= 1 22599
= 22599 1
+ 400 0
s 22602
+ 511 0
s 22604
= 22605 193
add0 400
law 22607
refl 22603
law 22609
subst 22606 22602 400 22608 22610
addS 400 0
law 22612
subst 22601 22603 2952 22611 22613
refl 22594
law 22615
subst 22600 22594 2952 22614 22616
subst 22582 22594 22586 22598 22617
refl 22577
law 22619
subst 22593 2952 22586 22618 22620
subst 22588 22589 22586 22591 22621
subst 22587 22577 22586 22622 22620
subst 22582 22586 22577 22623 22618
mp 22581 22585 22624
mp 22557 22580 22625
+ 22527 1
= 22627 22527
imp 22628 89
all 22629
imp 22630 89
+ 1748 17
= 22563 22632
imp 22633 89
all 22634
imp 22635 89
+ 22632 1
= 22637 5
imp 22638 89
all 22639
imp 22640 89
imp 22641 22567
imp 22636 22642
+ 4252 0
+ 22644 1
= 22645 17
imp 22646 89
all 22647
imp 22648 89
= 22645 5
imp 22650 89
all 22651
imp 22652 89
imp 108 22653
imp 22649 22654
all 22655
spec 125 22577 3917
spec 22656 2953 22657
spec 22643 2953 22658
= 1746 1745
imp 22660 89
all 22661
imp 22662 89
= 4670 1748
imp 22664 89
all 22665
imp 22666 89
+ 1748 5
= 22563 22668
imp 22669 89
all 22670
imp 22671 89
imp 97 22672
imp 22667 22673
= 4253 4252
imp 22675 89
all 22676
imp 22677 89
+ 4252 17
+ 22679 1
+ 4252 5
= 22680 22681
imp 22682 89
all 22683
imp 22684 89
imp 108 22685
imp 22678 22686
all 22687
= 4651 112
imp 22689 89
all 22690
imp 22691 89
+ 4650 17
+ 22693 1
= 22694 135
imp 22695 89
all 22696
imp 22697 89
imp 108 22698
imp 22692 22699
all 22700
all 22701
spec 144 2952 3917
spec 22702 2952 22703
spec 22688 0 22704
spec 22674 1 22705
spec 92 2952 3917
mp 22663 22706 22707
spec 97 1 3917
mp 97 22708 22709
mp 22553 22659 22710
= 2953 2953
= 22527 1
imp 22713 22641
spec 110 2953 3917
spec 22714 2953 22715
refl 2953
law 22717
mp 22712 22716 22718
mp 22631 22711 22719
mp 22553 22626 22720
mp 22531 22547 22721
gen 22722
mp 21902 22526 22723
mp 3311 21807 22724
refl 3329
law 22726
subst 21795 5 1 22725 22727
+ 3329 127
= 21419 21418
imp 2264 1440
* 400 309
+ 22732 1
= 22733 2203
imp 22734 89
imp 4028 22735
imp 22736 89
imp 22737 89
all 22738
imp 22739 89
imp 4024 22740
imp 22741 89
imp 22731 22742
imp 22743 89
imp 6103 191
imp 22744 22745
imp 21311 22746
= 20799 1721
imp 22748 89
imp 12301 22749
imp 22750 89
imp 22751 89
all 22752
imp 22753 89
imp 12297 22754
imp 22755 89
imp 17759 22756
imp 22757 89
imp 22758 3357
imp 21350 22759
all 22760
imp 3855 3357
imp 21387 22762
all 22763
all 22764
spec 22765 395 3917
spec 22761 252 22766
spec 22747 127 22767
mp 1775 22768 3917
mp 21149 22769 3917
mp 4218 22770 3917
subst 1679 127 0 22771 20410
+ 21418 0
= 22773 1
+ 5 5
= 1 21418
= 21418 1
+ 51 51
* 22778 5
* 22778 17
= 22780 1
+ 218 218
+ 1874 1874
= 22783 1
+ 5 218
+ 17 1874
= 22786 25
spec 56 5 3917
refl 22785
law 22789
subst 22787 218 5 22788 22790
+ 1 1874
= 22783 22792
refl 22782
law 22794
subst 22793 218 5 22788 22795
subst 22784 22785 22775 22791 22796
* 22778 1
+ 55 55
= 22798 22799
+ 51 5
* 22801 1
+ 55 59
= 22802 22803
all 22804
spec 80 51 3917
spec 22805 51 22806
spec 22800 5 22807
subst 22781 22782 22775 22797 22808
* 1 17
= 21418 22810
= 1 22778
= 22778 1
+ 51 0
s 22814
= 22815 193
add0 51
law 22817
refl 22815
law 22819
subst 22816 22814 51 22818 22820
addS 51 0
law 22822
subst 22813 22815 216 22821 22823
refl 22778
law 22825
subst 22812 22778 216 22824 22826
subst 22811 216 22778 22827 22727
subst 22777 22779 22775 22809 22828
subst 22776 3329 22775 22829 22727
+ 22775 0
add0 22775
law 22832
= 22773 22592
+ 3329 0
refl 22835
law 22836
subst 22834 3329 22775 22829 22837
subst 22774 22831 22775 22833 22838
subst 22774 22775 3329 22830 22839
subst 22730 0 127 22772 22840
+ 21418 252
= 1 22842
imp 1616 505
* 216 112
+ 22845 1
= 22846 309
imp 22847 89
imp 1859 22848
imp 22849 89
imp 22850 89
all 22851
imp 22852 89
imp 1622 22853
imp 22854 89
imp 22844 22855
imp 22856 89
imp 6103 21433
imp 22857 22858
= 21419 400
imp 22860 89
imp 1859 22861
imp 22862 89
imp 22863 89
all 22864
imp 22865 89
imp 1622 22866
imp 22867 89
imp 21417 22868
imp 22869 89
= 21276 309
imp 2391 22871
imp 22870 22872
all 22873
= 1343 400
imp 20739 22875
imp 3432 22876
all 22877
all 22878
spec 2721 252 3917
spec 22879 216 22880
spec 22874 5 22881
spec 22859 127 22882
imp 22871 89
imp 1859 22884
imp 22885 89
imp 22886 89
all 22887
imp 22888 89
imp 1622 22889
imp 22890 89
imp 16506 22891
imp 22892 89
imp 22893 89
all 22894
imp 22875 89
imp 1000 22896
imp 22897 89
imp 22898 89
all 22899
imp 22900 89
imp 387 22901
imp 22902 89
imp 394 22903
imp 22904 89
imp 22905 89
all 22906
imp 22907 89
spec 1385 252 3917
spec 22908 216 22909
= 21276 400
imp 22911 89
imp 1859 22912
imp 22913 89
imp 22914 89
all 22915
imp 22916 89
imp 1622 22917
imp 22918 89
imp 16506 22919
imp 22920 89
= 21529 2203
imp 22922 89
imp 21513 22923
imp 22924 89
imp 22925 89
all 22926
imp 22927 89
imp 21508 22928
imp 22929 89
imp 21527 22930
imp 22931 89
= 21567 1721
imp 22933 89
imp 21551 22934
imp 22935 89
imp 22936 89
all 22937
imp 22938 89
imp 21546 22939
imp 22940 89
imp 21565 22941
imp 22942 89
imp 22943 104
imp 22151 22944
= 21593 2161
imp 22946 89
imp 21591 22947
imp 22948 89
imp 22949 89
all 22950
imp 22951 89
imp 21586 22952
imp 22953 89
imp 21582 22954
imp 22955 89
= 21607 2161
imp 22957 89
imp 21591 22958
imp 22959 89
imp 22960 89
all 22961
imp 22962 89
imp 21586 22963
imp 22964 89
imp 21605 22965
imp 22966 89
imp 22967 104
imp 22956 22968
all 22969
= 2751 2159
imp 22971 89
imp 1360 22972
imp 22973 89
imp 22974 89
all 22975
imp 22976 89
imp 499 22977
imp 22978 89
imp 2880 22979
imp 22980 89
imp 22981 104
imp 3800 22982
all 22983
all 22984
spec 2894 1747 3917
spec 22985 21039 22986
spec 22970 1 22987
spec 22945 17 22988
imp 1615 2264
* 511 400
+ 22991 1
= 22992 1721
imp 22993 89
imp 12301 22994
imp 22995 89
imp 22996 89
all 22997
imp 22998 89
imp 12297 22999
imp 23000 89
imp 22990 23001
imp 23002 89
imp 22921 22943
imp 23003 23004
imp 1622 23005
imp 12297 23006
= 21260 2161
imp 23008 89
imp 4068 23009
imp 23010 89
imp 23011 89
all 23012
imp 23013 89
imp 4064 23014
imp 23015 89
imp 17842 23016
imp 23017 89
imp 21680 22967
imp 23018 23019
imp 1622 23020
imp 4064 23021
all 23022
= 21687 2159
imp 23024 89
imp 12328 23025
imp 23026 89
imp 23027 89
all 23028
imp 23029 89
imp 12324 23030
imp 23031 89
imp 17930 23032
imp 23033 89
= 21712 2159
imp 23035 89
imp 21710 23036
imp 23037 89
imp 23038 89
all 23039
imp 23040 89
imp 21705 23041
imp 23042 89
imp 21700 23043
imp 23044 89
imp 2918 23045
imp 23034 23046
imp 499 23047
imp 12324 23048
all 23049
all 23050
= 147 2164
imp 23052 89
imp 1561 23053
imp 23054 89
imp 23055 89
all 23056
imp 23057 89
imp 945 23058
imp 23059 89
imp 2896 23060
imp 23061 89
= 2931 2164
imp 23063 89
imp 2929 23064
imp 23065 89
imp 23066 89
all 23067
imp 23068 89
imp 2924 23069
imp 23070 89
imp 2920 23071
imp 23072 89
imp 2918 23073
imp 23062 23074
imp 499 23075
imp 945 23076
all 23077
all 23078
all 23079
spec 2950 1747 3917
spec 23080 309 23081
spec 23051 216 23082
spec 23023 395 23083
spec 23007 1 23084
mp 4024 23085 21767
mp 1622 23086 18124
mp 22744 23087 3917
mp 22893 23088 3917
mp 22932 22989 23089
mp 22004 23090 3917
subst 22921 1 17 23091 3917
mp 22857 3917 23092
intro 23093
gen 23094
mp 22895 22910 23095
intro 23096
dne 23097
mp 21443 22883 23098
mp 4218 23099 3917
refl 22729
law 23101
subst 22843 22729 252 23100 23102
subst 20459 22729 3329 22841 23103
subst 20459 3329 1627 22728 23104
subst 1674 252 1627 23105 20404
+ 3330 1
= 23107 21277
imp 23108 89
all 23109
imp 23110 89
= 23107 3330
imp 23112 89
all 23113
imp 23114 89
s 21418
+ 23116 1
= 23117 23116
imp 23118 89
all 23119
imp 23120 89
= 23117 5
imp 23122 89
all 23123
imp 23124 89
imp 23125 23125
imp 23121 23126
s 22845
+ 23128 1
= 23129 17
imp 23130 89
all 23131
imp 23132 89
= 23129 5
imp 23134 89
all 23135
imp 23136 89
imp 108 23137
imp 23133 23138
all 23139
s 1627
spec 125 23141 3917
spec 23140 23141 23142
spec 23127 21275 23143
= 23141 23141
= 3330 1
imp 23146 23125
spec 110 23141 3917
spec 23147 23141 23148
refl 23141
law 23150
mp 23145 23149 23151
mp 23115 23144 23152
spec 92 23141 3917
mp 23115 23144 23154
= 23141 21275
spec 23147 21275 23148
+ 1 1
+ 51 23158
= 1 21277
= 21277 1
+ 23158 51
+ 22775 51
= 23163 1
+ 1 304
+ 5 304
+ 51 8
= 23166 23167
spec 34 1 3917
spec 33 51 23169
spec 23168 1 23170
+ 1 51
+ 1 23172
+ 5 51
+ 5 23174
= 23175 8
spec 15 1 3917
spec 14 51 23177
refl 23173
law 23179
subst 23176 23172 304 23178 23180
+ 22775 1
+ 5 8
= 23182 23183
spec 23 1 3917
spec 22 1 23185
spec 23184 51 23186
subst 23164 23173 23165 23181 23187
subst 23164 23165 23159 23171 23188
= 21277 23172
= 3329 1
= 22779 1
= 22782 1
+ 1 55
= 22785 8
spec 56 1 3917
refl 23194
law 23197
subst 23195 55 1 23196 23198
+ 1 218
= 22782 23200
refl 22799
law 23202
subst 23201 55 1 23196 23203
subst 23193 23194 23158 23199 23204
spec 22800 1 22807
subst 23192 22799 23158 23205 23206
= 3329 64
refl 1627
law 23209
subst 23208 216 22778 22827 23210
subst 23191 22798 23158 23207 23211
subst 23190 1627 23158 23212 21402
subst 23161 23162 23159 23189 23213
subst 23160 21275 23159 23214 21402
s 23158
= 1 23163
+ 23158 0
s 23218
s 22831
= 23220 193
add0 23158
law 23222
refl 23219
law 23224
subst 23221 23218 23158 23223 23225
addS 23158 0
law 23227
subst 23164 23219 23216 23226 23228
refl 23162
law 23230
subst 23217 23162 23216 23229 23231
= 3330 193
subst 23233 1627 23158 23212 23151
subst 23146 23216 23162 23232 23234
subst 23146 23162 23159 23189 23235
subst 23146 23159 21275 23215 23236
mp 23156 23157 23237
mp 23111 23155 23238
mp 23111 23153 23239
subst 21794 1627 252 23106 23240
subst 21237 21275 112 21789 23241
mp 16371 21274 23242
mp 21196 21225 23243
all 20786
imp 23245 89
imp 20795 23246
all 3939
imp 23248 89
imp 3948 23249
all 23250
spec 2727 400 3917
spec 23251 395 23252
spec 23247 112 23253
mp 21287 23254 3917
mp 21192 23244 23255
mp 21103 21188 23256
mp 21097 3917 23257
intro 23258
gen 23259
mp 21092 21093 23260
intro 23261
dne 23262
mp 21066 3917 23263
intro 23264
gen 23265
mp 21058 21062 23266
intro 23267
dne 23268
mp 21030 3917 23269
intro 23270
gen 23271
mp 3955 3957 23272
intro 23273
dne 23274
mp 21026 3917 23275
intro 23276
gen 23277
mp 21010 21022 23278
intro 23279
dne 23280
mp 21008 3917 23281
intro 23282
gen 23283
mp 3955 3957 23284
intro 23285
dne 23286
mp 21004 3917 23287
intro 23288
gen 23289
mp 20984 21000 23290
intro 23291
dne 23292
mp 840 3917 23293
intro 23294
gen 23295
mp 3921 3924 23296
intro 23297
dne 23298
intro 23299
intro 23300
intro 23301
gen 23302
gen 23303
gen 23304
mp 3451 20971 23305
intro 23306
imp 292 3404
all 23308
all 23309
= 7 6
imp 23311 89
all 23312
imp 23313 89
= 7 168
imp 23315 89
all 23316
imp 23317 89
imp 23318 3404
spec 23309 193 3917
spec 23319 1 23320
spec 92 193 3917
mp 23314 23321 23322
gen 23323
intro 23324
all 23319
imp 23309 23326
all 23327
= 7 0
imp 23329 89
all 23330
imp 23331 89
imp 23332 3404
all 23333
ind 23309
spec 181 1 3917
imp 97 186
imp 236 23337
imp 108 3839
imp 2680 23339
all 23340
spec 125 193 3917
spec 23341 0 23342
spec 23338 1 23343
mp 23332 23344 3917
mp 97 23345 22709
mp 180 23336 23346
intro 23347
dne 23348
intro 23349
gen 23350
mp 23334 23335 23351
= 21276 112
imp 23353 89
imp 1859 23354
imp 23355 89
imp 23356 89
all 23357
imp 23358 89
imp 1622 23359
imp 23360 89
imp 16506 23361
imp 23362 89
imp 23363 89
all 23364
= 1343 127
imp 23366 89
imp 1000 23367
imp 23368 89
imp 23369 89
all 23370
imp 23371 89
imp 387 23372
imp 23373 89
imp 394 23374
imp 23375 89
imp 23376 89
all 23377
imp 23378 89
spec 1385 5 3917
spec 23379 216 23380
= 112 17
imp 5404 89
all 23383
imp 393 1679
= 1408 395
imp 23386 89
all 23387
imp 23388 89
imp 23389 89
imp 292 23390
imp 23391 89
imp 387 23392
imp 23393 89
imp 23385 23394
imp 23395 89
imp 23396 89
all 23397
imp 23398 89
spec 1423 112 3917
spec 23399 216 23400
= 127 112
= 252 127
+ 22845 5
* 216 127
+ 23405 17
= 23406 1
= 22846 252
imp 23408 89
imp 1859 23409
imp 23410 89
imp 23411 89
all 23412
imp 23413 89
imp 1622 23414
imp 23415 89
imp 22844 23416
imp 23417 89
imp 1616 1442
+ 23405 1
= 23420 395
imp 23421 89
imp 1859 23422
imp 23423 89
imp 23424 89
all 23425
imp 23426 89
imp 1622 23427
imp 23428 89
imp 23419 23429
imp 23430 89
imp 5747 23408
imp 23431 23432
= 21419 309
imp 23434 89
imp 1859 23435
imp 23436 89
imp 23437 89
all 23438
imp 23439 89
imp 1622 23440
imp 23441 89
imp 21417 23442
imp 23443 89
imp 6103 21492
imp 23444 23445
all 23446
imp 505 1669
= 1389 400
imp 23449 89
all 23450
imp 23451 89
imp 23452 89
imp 1000 23453
imp 23454 89
imp 499 23455
imp 23456 89
imp 23448 23457
imp 23458 89
imp 23459 16619
imp 3299 23460
all 23461
all 23462
spec 2721 127 3917
spec 23463 216 23464
spec 23447 17 23465
spec 23433 1 23466
mp 23418 23467 3917
mp 5404 23468 3917
= 1645 23404
= 1361 1747
imp 23471 89
imp 1360 23472
imp 23473 89
imp 23474 89
all 23475
imp 23476 89
imp 499 23477
imp 23478 89
imp 506 23479
imp 23480 89
imp 23481 3228
imp 3288 23482
imp 3191 23483
imp 3890 23484
imp 3264 23485
all 23486
all 23487
all 23488
all 23489
all 23490
all 23491
all 23492
= 2988 1721
imp 23494 89
imp 2986 23495
imp 23496 89
imp 23497 89
all 23498
imp 23499 89
imp 2982 23500
imp 23501 89
imp 2978 23502
imp 23503 89
imp 23504 3302
imp 3264 23505
all 23506
all 23507
all 23508
all 23509
all 23510
all 23511
all 23512
imp 23513 20408
= 563 395
imp 23515 89
all 23516
imp 23517 89
imp 2986 3404
spec 23519 112 3917
all 23422
imp 23521 89
= 563 23405
imp 23523 89
all 23524
imp 23525 89
* 216 252
= 2059 23527
imp 23528 89
all 23529
imp 23530 89
+ 23527 1
= 23532 5
imp 23533 89
all 23534
imp 23535 89
= 2059 5
imp 23537 89
all 23538
imp 23539 89
imp 23536 23540
imp 23531 23541
= 2301 17
imp 23543 89
all 23544
imp 23545 89
imp 108 16488
imp 23546 23547
all 23548
spec 125 329 3917
spec 23549 22845 23550
spec 23542 252 23551
s 18910
+ 23553 1
= 23554 23405
imp 23555 89
all 23556
imp 23557 89
= 563 23553
imp 23559 89
all 23560
imp 23561 89
s 18186
= 2059 23563
imp 23564 89
all 23565
imp 23566 89
+ 23563 1
= 23568 5
imp 23569 89
all 23570
imp 23571 89
imp 23572 23540
imp 23567 23573
s 19799
spec 23549 23575 23550
spec 23574 22845 23576
= 329 23575
= 420 1
imp 23579 23540
spec 110 329 3917
spec 23580 23575 23581
+ 51 112
= 1 23553
= 23553 1
+ 112 51
+ 1 127
= 128 23587
spec 15 112 3917
spec 23588 51 23589
+ 127 51
= 1 23591
= 23591 1
+ 112 0
s 23594
+ 127 0
s 23596
= 23597 193
add0 112
law 23599
refl 23595
law 23601
subst 23598 23594 112 23600 23602
addS 112 0
law 23604
subst 23593 23595 329 23603 23605
refl 23586
law 23607
subst 23592 23586 329 23606 23608
= 23553 193
spec 56 112 3917
refl 23575
law 23612
subst 23610 19799 112 23611 23613
subst 23585 329 23586 23609 23614
subst 23585 23586 23583 23590 23615
subst 23584 23575 23583 23616 23613
subst 23579 23586 23583 23590 23609
subst 23579 23583 23575 23617 23618
mp 23578 23582 23619
mp 23562 23577 23620
= 23420 23405
imp 23622 89
all 23623
imp 23624 89
= 23568 23527
imp 23626 89
all 23627
imp 23628 89
imp 23536 23572
imp 23629 23630
s 18189
+ 23632 1
= 23633 17
imp 23634 89
all 23635
imp 23636 89
= 23633 5
imp 23638 89
all 23639
imp 23640 89
imp 108 23641
imp 23637 23642
all 23643
spec 125 23575 3917
spec 23644 22845 23645
spec 23631 22845 23646
= 128 127
imp 23648 89
all 23649
imp 23650 89
= 1435 5
imp 23652 89
all 23653
imp 23654 89
= 23568 3329
imp 23656 89
all 23657
imp 23658 89
imp 23655 23659
imp 2593 23660
imp 2797 23661
s 1874
+ 23663 1
= 23664 3329
imp 23665 89
all 23666
imp 23667 89
imp 108 23668
imp 387 23669
imp 2797 23670
all 23671
= 23664 148
imp 23673 89
all 23674
imp 23675 89
imp 108 23676
imp 387 23677
imp 383 23678
all 23679
all 23680
spec 852 51 3917
spec 23681 216 23682
spec 23672 112 23683
spec 23662 112 23684
mp 2797 23685 11409
= 0 112
imp 23687 89
= 2 127
imp 23689 89
all 23690
imp 23691 89
spec 20385 112 20386
spec 97 112 3917
mp 23692 23693 23694
subst 191 0 112 3917 18547
mp 1442 3917 23696
intro 23697
mp 23688 23695 23698
mp 945 23686 23699
spec 92 112 3917
mp 23651 23700 23701
mp 23558 23647 23702
= 22845 22845
= 23405 1
imp 23705 23536
spec 110 22845 3917
spec 23706 22845 23707
refl 22845
law 23709
mp 23704 23708 23710
mp 23625 23703 23711
mp 23558 23621 23712
mp 23526 23552 23713
all 22884
imp 23715 89
imp 22893 23716
all 22896
imp 23718 89
imp 22905 23719
all 23720
spec 2727 252 3917
spec 23721 216 23722
spec 23717 112 23723
mp 23431 23724 3917
mp 23522 23714 23725
mp 23518 3917 23726
intro 23727
subst 5392 112 0 3917 21788
subst 2986 0 112 23729 20477
mp 23518 3917 23730
intro 23731
mp 1526 23728 23732
intro 23733
dne 23734
mp 23518 23520 23735
spec 23514 17 23736
+ 51 2203
= 169 23738
imp 23739 89
all 23740
imp 23741 89
imp 23742 1741
all 23743
all 23744
+ 51 511
s 23746
* 23747 5
s 23748
= 2953 23749
imp 23750 89
all 23751
imp 23752 89
* 1 23749
+ 23754 400
= 17 23755
imp 23756 89
all 23757
imp 23758 89
imp 23759 89
imp 23753 23760
imp 23761 89
imp 23762 89
imp 23745 23763
imp 23764 89
imp 23765 89
imp 232 23766
imp 23767 89
imp 23768 89
all 23769
imp 23770 89
imp 23771 89
all 23772
imp 23773 89
= 2059 23749
imp 23775 89
all 23776
imp 23777 89
+ 23754 252
= 17 23779
imp 23780 89
all 23781
imp 23782 89
imp 23783 89
imp 23778 23784
imp 23785 89
imp 23786 89
imp 23745 23787
imp 23788 89
imp 23789 89
imp 232 23790
imp 23791 89
imp 23792 89
all 23793
imp 23794 89
imp 23795 89
all 23796
imp 23797 89
imp 23798 3229
imp 3191 23799
imp 3178 23800
imp 23774 23801
all 23802
all 23803
all 23804
all 23805
all 23806
all 23807
all 23808
imp 3325 1741
all 23810
all 23811
s 216
+ 23813 1
= 23814 3330
imp 23815 89
all 23816
imp 23817 89
+ 3335 216
= 17 23819
imp 23820 89
all 23821
imp 23822 89
imp 23823 89
imp 23818 23824
imp 23825 89
imp 23826 89
imp 23812 23827
imp 23828 89
imp 23829 89
imp 232 23830
imp 23831 89
imp 23832 89
all 23833
imp 23834 89
imp 23835 89
all 23836
imp 23837 89
imp 1616 1463
= 23532 309
imp 23840 89
imp 1859 23841
imp 23842 89
imp 23843 89
all 23844
imp 23845 89
imp 1622 23846
imp 23847 89
imp 23839 23848
imp 23849 89
= 2988 2159
imp 23851 89
imp 2986 23852
imp 23853 89
imp 23854 89
all 23855
imp 23856 89
imp 2982 23857
imp 23858 89
imp 2978 23859
imp 23860 89
imp 23798 3856
imp 3191 23862
imp 23861 23863
imp 23774 23864
all 23865
all 23866
all 23867
all 23868
all 23869
all 23870
all 23871
imp 23872 23513
imp 21502 23873
imp 23850 23874
imp 23838 23875
= 2988 2164
imp 23877 89
imp 2986 23878
imp 23879 89
imp 23880 89
all 23881
imp 23882 89
imp 2982 23883
imp 23884 89
imp 2978 23885
imp 23886 89
imp 23798 3801
imp 3191 23888
imp 23887 23889
imp 23774 23890
all 23891
all 23892
all 23893
all 23894
all 23895
all 23896
all 23897
imp 23898 3311
imp 22893 23899
imp 22870 23900
imp 23838 23901
all 23902
= 2059 3330
imp 23904 89
all 23905
imp 23906 89
+ 3335 252
= 17 23908
imp 23909 89
all 23910
imp 23911 89
imp 23912 89
imp 23907 23913
imp 23914 89
imp 23915 89
imp 23812 23916
imp 23917 89
imp 23918 89
imp 232 23919
imp 23920 89
imp 23921 89
all 23922
imp 23923 89
imp 23924 89
all 23925
imp 23926 89
= 2988 2169
imp 23928 89
imp 2986 23929
imp 23930 89
imp 23931 89
all 23932
imp 23933 89
imp 2982 23934
imp 23935 89
imp 2978 23936
imp 23937 89
imp 22428 3228
imp 23798 23939
imp 3191 23940
imp 23938 23941
imp 23774 23942
all 23943
all 23944
all 23945
all 23946
all 23947
all 23948
all 23949
imp 23950 3311
imp 16586 23951
imp 3432 23952
imp 23927 23953
all 23954
all 23955
= 2751 511
imp 23957 89
imp 1360 23958
imp 23959 89
imp 23960 89
all 23961
imp 23962 89
imp 499 23963
imp 23964 89
imp 2880 23965
imp 23966 89
imp 3215 21891
imp 3191 23968
imp 21855 23969
imp 3167 23970
all 23971
all 23972
all 23973
all 23974
all 23975
all 23976
all 23977
imp 23978 3311
imp 23967 23979
imp 23481 23980
imp 2859 23981
all 23982
all 23983
all 23984
= 1361 2203
imp 23986 89
imp 1360 23987
imp 23988 89
imp 23989 89
all 23990
imp 23991 89
imp 499 23992
imp 23993 89
imp 506 23994
imp 23995 89
imp 22052 3231
imp 3167 23997
all 23998
all 23999
all 24000
all 24001
all 24002
all 24003
all 24004
imp 24005 3311
imp 3130 24006
imp 23996 24007
imp 2859 24008
all 24009
all 24010
all 24011
all 24012
spec 3320 252 3917
spec 24013 127 24014
spec 23985 51 24015
spec 23956 216 24016
spec 23903 112 24017
spec 23876 17 24018
spec 3355 216 3917
mp 23838 24019 24020
mp 23431 24021 3917
mp 23418 24022 3917
imp 23861 3858
imp 3264 24024
all 24025
all 24026
all 24027
all 24028
all 24029
all 24030
spec 24031 304 3917
gen 24032
mp 23809 24023 24033
mp 23493 23737 24034
subst 5392 112 17 24035 21788
= 22846 23404
= 51 0
imp 24038 1463
= 7 51
imp 24040 89
all 24041
imp 24042 89
+ 18186 1
= 24044 252
imp 24045 89
imp 24043 24046
imp 24047 89
imp 24048 89
all 24049
imp 24050 89
imp 20272 24051
imp 24052 89
imp 24039 24053
imp 24054 89
imp 236 1741
all 24056
all 24057
imp 24058 276
imp 24059 89
imp 24060 89
imp 232 24061
imp 24062 89
imp 24063 89
all 24064
imp 24065 89
imp 24066 89
all 24067
imp 24068 89
imp 24038 1441
+ 18189 1
= 24071 395
imp 24072 89
imp 24043 24073
imp 24074 89
imp 24075 89
all 24076
imp 24077 89
imp 20272 24078
imp 24079 89
imp 24070 24080
imp 24081 89
imp 24038 1440
+ 18232 1
= 24084 309
imp 24085 89
imp 24043 24086
imp 24087 89
imp 24088 89
all 24089
imp 24090 89
imp 20272 24091
imp 24092 89
imp 24083 24093
imp 24094 89
imp 5747 1569
imp 24082 24096
imp 24069 24097
imp 15434 24098
imp 24095 24099
imp 24069 24100
imp 24038 2264
+ 18302 1
= 24103 400
imp 24104 89
imp 24043 24105
imp 24106 89
imp 24107 89
all 24108
imp 24109 89
imp 20272 24110
imp 24111 89
imp 24102 24112
imp 24113 89
imp 1616 12613
= 2342 400
imp 24116 89
all 24117
imp 24118 89
imp 24119 89
imp 2341 24120
imp 24121 89
imp 1622 24122
imp 24123 89
imp 24115 24124
imp 24125 89
imp 24038 393
+ 1874 1
= 24128 309
imp 24129 89
imp 24043 24130
imp 24131 89
imp 24132 89
all 24133
imp 24134 89
imp 20272 24135
imp 24136 89
imp 24127 24137
imp 24138 89
imp 24139 3228
imp 24069 24140
imp 24126 24141
imp 24114 24142
imp 24069 24143
all 24144
imp 24038 1615
* 51 511
+ 24147 1
= 24148 511
imp 24149 89
imp 24043 24150
imp 24151 89
imp 24152 89
all 24153
imp 24154 89
imp 20272 24155
imp 24156 89
imp 24146 24157
imp 24158 89
imp 1616 12410
= 2324 511
imp 24161 89
all 24162
imp 24163 89
imp 24164 89
imp 2323 24165
imp 24166 89
imp 1622 24167
imp 24168 89
imp 24160 24169
imp 24170 89
= 2059 219
imp 24172 89
all 24173
imp 24174 89
+ 224 252
= 17 24176
imp 24177 89
all 24178
imp 24179 89
imp 24180 89
imp 24175 24181
imp 24182 89
imp 24183 89
imp 24058 24184
imp 24185 89
imp 24186 89
imp 232 24187
imp 24188 89
imp 24189 89
all 24190
imp 24191 89
imp 24192 89
all 24193
imp 24194 89
imp 2113 20408
imp 3299 24196
imp 24195 24197
imp 24171 24198
imp 24159 24199
imp 24069 24200
all 24201
all 24202
imp 24038 2234
* 51 1747
+ 24205 1
= 24206 1747
imp 24207 89
imp 24043 24208
imp 24209 89
imp 24210 89
all 24211
imp 24212 89
imp 20272 24213
imp 24214 89
imp 24204 24215
imp 24216 89
imp 24195 3433
imp 15543 24218
imp 24217 24219
imp 24069 24220
all 24221
all 24222
all 24223
= 24044 2203
imp 24225 89
imp 24043 24226
imp 24227 89
imp 24228 89
all 24229
imp 24230 89
imp 20272 24231
imp 24232 89
imp 24039 24233
imp 24234 89
imp 24195 23482
imp 3191 24236
imp 24235 24237
imp 24069 24238
all 24239
all 24240
all 24241
all 24242
= 2953 219
imp 24244 89
all 24245
imp 24246 89
+ 224 400
= 17 24248
imp 24249 89
all 24250
imp 24251 89
imp 24252 89
imp 24247 24253
imp 24254 89
imp 24255 89
imp 24058 24256
imp 24257 89
imp 24258 89
imp 232 24259
imp 24260 89
imp 24261 89
all 24262
imp 24263 89
imp 24264 89
all 24265
imp 24266 89
imp 23996 3228
imp 24195 24268
imp 3191 24269
imp 23504 24270
imp 24267 24271
all 24272
all 24273
all 24274
all 24275
all 24276
imp 3178 3892
imp 3264 24278
all 24279
all 24280
all 24281
all 24282
all 24283
all 24284
spec 24285 0 3917
spec 24277 51 24286
spec 24243 252 24287
spec 24224 5 24288
spec 24203 51 24289
spec 24145 127 24290
spec 24101 1 24291
spec 287 216 3917
mp 24069 24292 24293
+ 18186 0
= 24295 252
imp 24296 89
imp 20272 24297
imp 24298 89
imp 24075 24095
+ 218 1
= 24301 309
imp 24302 89
imp 24043 24303
imp 24304 89
= 24128 400
imp 24306 89
imp 24043 24307
imp 24308 89
imp 24309 89
all 24310
imp 24311 89
imp 20272 24312
imp 24313 89
imp 24127 24314
imp 24315 89
imp 24305 24316
all 24317
imp 22898 3432
all 24319
all 24320
spec 1376 252 3917
spec 24321 51 24322
spec 24318 252 24323
spec 24300 0 24324
mp 20272 3917 20277
+ 18189 0
= 24327 1
+ 252 0
add0 252
law 24330
= 24327 22592
spec 56 252 3917
refl 24295
law 24334
subst 24332 18186 252 24333 24335
subst 24328 24329 252 24331 24336
mp 24296 24326 24337
intro 24338
mp 24299 24325 24339
mp 24082 24294 24340
mp 5059 24341 3917
mp 24069 24342 24293
+ 18910 0
= 24344 127
imp 24345 89
imp 20272 24346
imp 24347 89
imp 24048 24082
= 24301 395
imp 24350 89
imp 24043 24351
imp 24352 89
imp 24353 24139
all 24354
spec 16625 51 16626
spec 24355 127 24356
spec 24349 0 24357
= 24295 1
add0 127
law 24360
= 24295 22592
spec 56 127 3917
refl 24344
law 24364
subst 24362 18910 127 24363 24365
subst 24359 23596 127 24361 24366
mp 24345 24326 24367
intro 24368
mp 24348 24358 24369
mp 24055 24343 24370
mp 5404 24371 3917
refl 5
law 24373
subst 1406 5 1 24372 24374
refl 21419
law 24376
subst 24037 1 5 24375 24377
subst 23470 17 112 24036 24378
subst 23407 21419 127 23469 24379
= 1 23406
imp 6103 23421
imp 23850 24382
spec 22874 112 22881
spec 24383 5 24384
mp 23431 24385 3917
mp 5059 24386 3917
refl 23404
law 24388
subst 24381 23404 252 24387 24389
subst 20459 23404 127 24380 24390
mp 23403 3917 24391
intro 24392
gen 24393
mp 23384 23401 24394
intro 24395
dne 24396
mp 23402 3917 24397
intro 24398
gen 24399
mp 23384 23401 24400
intro 24401
dne 24402
mp 23382 3917 24403
intro 24404
gen 24405
mp 23365 23381 24406
intro 24407
dne 24408
mp 37 3917 24409
intro 24410
gen 24411
mp 23365 23381 24412
intro 24413
dne 24414
mp 104 3917 24415
intro 24416
spec 3401 1 3917
= 2988 400
imp 24419 89
imp 2986 24420
imp 24421 89
imp 24422 89
all 24423
imp 24424 89
imp 2982 24425
imp 24426 89
imp 2978 24427
imp 24428 89
imp 24429 3435
imp 3264 24430
all 24431
all 24432
all 24433
all 24434
all 24435
all 24436
all 24437
subst 24438 5 0 3917 3917
mp 3399 24418 24439
subst 1569 0 1 24440 3917
mp 104 3917 24441
intro 24442
mp 1522 24417 24443
intro 24444
dne 24445
intro 24446
gen 24447
intro 24448
imp 1360 3404
spec 24450 1 3917
imp 121 186
imp 1201 24452
spec 23341 5 23342
spec 24453 17 24454
mp 292 24455 3917
= 330 6
imp 24457 89
all 24458
imp 24459 89
imp 24460 121
spec 896 5 3917
spec 24461 17 24462
mp 615 24463 3917
mp 956 24456 24464
mp 1000 24451 24465
intro 24466
gen 24467
mp 23309 24449 24468
intro 24469
gen 24470
intro 24471
gen 24472
mp 23328 23352 24473
mp 23310 23325 24474
mp 3405 23307 24475
intro 24476
spec 3364 1 3917
imp 16484 89
all 24479
spec 3922 112 3923
imp 3376 89
all 24482
imp 24483 89
spec 1385 0 3917
spec 24484 1 24485
= 1361 0
imp 24487 89
imp 1360 24488
imp 24489 89
imp 24490 89
all 24491
imp 24492 89
imp 499 24493
imp 24494 89
imp 506 24495
imp 24496 89
= 1563 0
imp 24498 89
imp 1561 24499
imp 24500 89
imp 24501 89
all 24502
imp 24503 89
imp 945 24504
imp 24505 89
imp 3958 24506
imp 24507 89
imp 24508 191
spec 3378 17 3917
spec 24509 5 24510
mp 24497 24511 3917
subst 16532 5 0 24512 3917
mp 16517 16520 24513
= 3034 0
imp 24515 89
imp 1561 24516
imp 24517 89
imp 24518 89
all 24519
imp 24520 89
imp 945 24521
imp 24522 89
imp 2608 24523
imp 24524 89
imp 5747 104
imp 20758 24526
imp 1775 24527
imp 3509 24528
imp 24525 24529
imp 14935 24530
= 2282 14970
imp 24532 89
all 24533
imp 24534 89
+ 14975 309
= 17 24536
imp 24537 89
all 24538
imp 24539 89
imp 24540 89
imp 24535 24541
imp 24542 89
imp 24543 89
imp 14968 24544
imp 24545 89
imp 24546 89
imp 232 24547
imp 24548 89
imp 24549 89
all 24550
imp 24551 89
imp 24552 89
all 24553
imp 24554 89
imp 1463 1442
+ 2925 1
= 24557 0
imp 24558 89
imp 16418 24559
imp 24560 89
imp 24561 89
all 24562
imp 24563 89
imp 2593 24564
imp 24565 89
imp 24556 24566
imp 24567 89
imp 2264 393
* 400 17
+ 24570 1
= 24571 1747
imp 24572 89
imp 4028 24573
imp 24574 89
imp 24575 89
all 24576
imp 24577 89
imp 4024 24578
imp 24579 89
imp 24569 24580
imp 24581 89
imp 2113 1569
imp 24582 24583
imp 21311 24584
imp 4205 24585
imp 24568 24586
imp 24555 24587
all 24588
= 2953 20889
imp 24590 89
all 24591
imp 24592 89
+ 20894 400
= 17 24594
imp 24595 89
all 24596
imp 24597 89
imp 24598 89
imp 24593 24599
imp 24600 89
imp 24601 89
imp 20887 24602
imp 24603 89
imp 24604 89
imp 232 24605
imp 24606 89
imp 24607 89
all 24608
imp 24609 89
imp 24610 89
all 24611
imp 24612 89
= 2059 20889
imp 24614 89
all 24615
imp 24616 89
+ 20894 252
= 17 24618
imp 24619 89
all 24620
imp 24621 89
imp 24622 89
imp 24617 24623
imp 24624 89
imp 24625 89
imp 20887 24626
imp 24627 89
imp 24628 89
imp 232 24629
imp 24630 89
imp 24631 89
all 24632
imp 24633 89
imp 24634 89
all 24635
imp 24636 89
imp 24637 24268
imp 3191 24638
imp 3390 24639
imp 24613 24640
all 24641
all 24642
= 1746 21362
imp 24644 89
all 24645
imp 24646 89
+ 21367 511
= 17 24648
imp 24649 89
all 24650
imp 24651 89
imp 24652 89
imp 24647 24653
imp 24654 89
imp 24655 89
imp 21360 24656
imp 24657 89
imp 24658 89
imp 232 24659
imp 24660 89
imp 24661 89
all 24662
imp 24663 89
imp 24664 89
all 24665
imp 24666 89
= 1786 0
imp 24668 89
imp 1784 24669
imp 24670 89
imp 24671 89
all 24672
imp 24673 89
imp 1780 24674
imp 24675 89
imp 1776 24676
imp 24677 89
= 112 252
imp 1616 24679
= 2342 395
imp 24681 89
all 24682
imp 24683 89
imp 24684 89
imp 2341 24685
imp 24686 89
imp 1622 24687
imp 24688 89
imp 24680 24689
imp 24690 89
imp 21387 3229
imp 24691 24692
imp 24678 24693
imp 24667 24694
all 24695
all 24696
all 24697
= 169 2169
imp 24699 89
all 24700
imp 24701 89
imp 24702 1741
all 24703
all 24704
* 4630 5
s 24706
= 4670 24707
imp 24708 89
all 24709
imp 24710 89
* 1 24707
+ 24712 1747
= 17 24713
imp 24714 89
all 24715
imp 24716 89
imp 24717 89
imp 24711 24718
imp 24719 89
imp 24720 89
imp 24705 24721
imp 24722 89
imp 24723 89
imp 232 24724
imp 24725 89
imp 24726 89
all 24727
imp 24728 89
imp 24729 89
all 24730
imp 24731 89
= 21202 0
imp 24733 89
imp 4028 24734
imp 24735 89
imp 24736 89
all 24737
imp 24738 89
imp 4024 24739
imp 24740 89
imp 21312 24741
imp 24742 89
= 2059 24707
imp 24744 89
all 24745
imp 24746 89
+ 24712 252
= 17 24748
imp 24749 89
all 24750
imp 24751 89
imp 24752 89
imp 24747 24753
imp 24754 89
imp 24755 89
imp 24705 24756
imp 24757 89
imp 24758 89
imp 232 24759
imp 24760 89
imp 24761 89
all 24762
imp 24763 89
imp 24764 89
all 24765
imp 24766 89
imp 24767 3856
imp 3191 24768
imp 24743 24769
imp 24732 24770
all 24771
all 24772
all 24773
all 24774
= 169 2127
imp 24776 89
all 24777
imp 24778 89
imp 24779 1741
all 24780
all 24781
* 5030 5
s 24783
= 2953 24784
imp 24785 89
all 24786
imp 24787 89
* 1 24784
+ 24789 400
= 17 24790
imp 24791 89
all 24792
imp 24793 89
imp 24794 89
imp 24788 24795
imp 24796 89
imp 24797 89
imp 24782 24798
imp 24799 89
imp 24800 89
imp 232 24801
imp 24802 89
imp 24803 89
all 24804
imp 24805 89
imp 24806 89
all 24807
imp 24808 89
= 2059 24784
imp 24810 89
all 24811
imp 24812 89
+ 24789 252
= 17 24814
imp 24815 89
all 24816
imp 24817 89
imp 24818 89
imp 24813 24819
imp 24820 89
imp 24821 89
imp 24782 24822
imp 24823 89
imp 24824 89
imp 232 24825
imp 24826 89
imp 24827 89
all 24828
imp 24829 89
imp 24830 89
all 24831
imp 24832 89
imp 24833 3801
imp 3191 24834
imp 3390 24835
imp 24809 24836
all 24837
all 24838
all 24839
all 24840
all 24841
imp 3288 23939
imp 3191 24843
imp 3390 24844
imp 3264 24845
all 24846
all 24847
all 24848
all 24849
all 24850
all 24851
spec 24852 395 3917
spec 24842 17 24853
spec 24775 5 24854
spec 24698 1 24855
spec 24643 252 24856
spec 24589 127 24857
spec 24531 112 24858
mp 3288 24859 3917
mp 24497 24860 3917
mp 2113 24861 3917
mp 3264 24862 3917
mp 24429 24863 3917
mp 3191 24864 3917
subst 2101 1 112 24865 20280
subst 20408 1 0 24514 24866
mp 1442 3917 24867
intro 24868
gen 24869
mp 3955 3957 24870
intro 24871
dne 24872
mp 505 3917 24873
intro 24874
gen 24875
mp 24483 24486 24876
intro 24877
dne 24878
mp 393 3917 24879
intro 24880
gen 24881
mp 24480 24481 24882
intro 24883
dne 24884
intro 24885
intro 24886
intro 24887
gen 24888
gen 24889
gen 24890
gen 24891
mp 3363 24478 24892
subst 2101 1 0 24893 20280
intro 24894
gen 24895
mp 3402 24477 24896
intro 24897
imp 393 297
+ 16596 1
= 24900 0
imp 24901 89
imp 1000 24902
imp 24903 89
imp 24904 89
all 24905
imp 24906 89
imp 387 24907
imp 24908 89
imp 24899 24909
imp 24910 89
= 2751 0
imp 24912 89
imp 1360 24913
imp 24914 89
imp 24915 89
all 24916
imp 24917 89
imp 499 24918
imp 24919 89
imp 2880 24920
imp 24921 89
imp 24922 104
imp 24497 24923
= 147 0
imp 24925 89
imp 1561 24926
imp 24927 89
imp 24928 89
all 24929
imp 24930 89
imp 945 24931
imp 24932 89
imp 2896 24933
imp 24934 89
imp 24508 104
imp 24935 24936
all 24937
all 24924
all 24939
spec 2894 0 3917
spec 24940 5 24941
spec 24938 1 24942
spec 24924 0 24943
mp 3376 24944 3917
intro 18547
mp 24899 3917 24946
* 5 0
+ 24948 0
= 24949 0
imp 24950 89
imp 387 24951
imp 24952 89
spec 24905 0 3917
mp 387 3917 3917
+ 16596 0
= 24956 1
+ 0 0
add0 0
law 24959
= 24956 22592
mul0 5
law 24962
refl 24949
law 24964
subst 24961 24948 0 24963 24965
subst 24957 24958 0 24960 24966
mp 24950 24955 24967
intro 24968
mp 24953 24954 24969
intro 24970
intro 24971
mp 24908 24947 24972
intro 24973
mp 24911 24945 24974
intro 24975
gen 24976
gen 24977
mp 3379 24898 24978
intro 24979
imp 20984 89
spec 1385 17 3917
spec 24981 1 24982
imp 4729 721
imp 3496 24984
imp 3485 24985
imp 16431 2114
imp 16409 24987
all 24988
imp 3299 2114
imp 3288 24990
all 24991
all 24992
imp 2792 1442
= 2301 1726
imp 24995 89
all 24996
imp 24997 89
imp 24998 89
imp 20372 24999
imp 25000 89
imp 25001 89
imp 16484 25002
imp 25003 89
imp 25004 89
all 25005
imp 25006 89
imp 2593 25007
imp 2797 25008
imp 25009 89
imp 24556 25010
imp 25011 89
imp 25012 89
imp 24994 25013
imp 25014 89
= 2282 1726
imp 25016 89
all 25017
imp 25018 89
imp 25019 89
imp 20458 25020
imp 25021 89
imp 25022 89
imp 2811 25023
imp 25024 89
imp 25025 89
all 25026
imp 25027 89
imp 2982 25028
imp 2797 25029
imp 25030 89
imp 3988 25031
imp 25032 89
imp 25033 89
imp 2793 25034
imp 25035 89
imp 3432 2114
imp 2859 25037
all 25038
all 25039
all 25040
imp 25036 25041
imp 1877 25042
spec 2878 127 3917
spec 25043 112 25044
mp 1663 25045 3917
mp 25015 25046 3917
spec 24993 17 25047
spec 24989 5 25048
spec 24986 1 25049
mp 2859 25050 3917
mp 2870 25051 3917
mp 2113 25052 3917
imp 3485 16373
imp 16409 16432
all 25055
imp 3288 16440
all 25057
all 25058
imp 2859 16449
all 25060
all 25061
all 25062
spec 25063 112 3917
spec 25059 17 25064
spec 25056 5 25065
spec 25054 1 25066
mp 2859 25067 3917
mp 2870 25068 3917
mp 2113 25069 3917
subst 2101 1 0 25070 20280
subst 3400 1 51 25053 25071
mp 20268 20278 25072
mp 89 3917 25073
intro 25074
gen 25075
mp 3955 3957 25076
intro 25077
dne 25078
mp 89 3917 25079
intro 25080
gen 25081
mp 23378 24983 25082
intro 25083
dne 25084
mp 89 3917 25085
intro 25086
gen 25087
mp 3921 3924 25088
intro 25089
dne 25090
mp 89 3917 25091
intro 25092
gen 25093
mp 3915 3919 25094
intro 25095
dne 25096
intro 25097
dne 25098
intro 25099
gen 25100
mp 3365 24980 25101
intro 25102
imp 3325 706
all 25104
all 25105
imp 25106 3344
imp 25107 89
imp 25108 89
imp 232 25109
imp 25110 89
imp 25111 89
all 25112
imp 25113 89
imp 25114 89
all 25115
imp 25116 89
* 112 127
s 25118
+ 25119 1
= 25120 3330
imp 25121 89
all 25122
imp 25123 89
+ 3335 25118
= 17 25125
imp 25126 89
all 25127
imp 25128 89
imp 25129 89
imp 25124 25130
imp 25131 89
imp 25132 89
imp 25106 25133
imp 25134 89
imp 25135 89
imp 232 25136
imp 25137 89
imp 25138 89
all 25139
imp 25140 89
imp 25141 89
all 25142
imp 25143 89
imp 720 25144
spec 1248 1 3917
spec 1247 0 25146
spec 25145 51 25147
spec 287 1 3917
mp 287 25148 25149
subst 25117 55 1 23196 25150
gen 25151
mp 3356 25103 25152
intro 25153
+ 2169 1721
= 169 25155
imp 25156 89
all 25157
imp 25158 89
imp 25159 1741
all 25160
all 25161
+ 2159 1747
s 25163
* 25164 5
s 25165
= 330 25166
imp 25167 89
all 25168
imp 25169 89
* 1 25166
+ 25171 112
= 17 25172
imp 25173 89
all 25174
imp 25175 89
imp 25176 89
imp 25170 25177
imp 25178 89
imp 25179 89
imp 25162 25180
imp 25181 89
imp 25182 89
imp 232 25183
imp 25184 89
imp 25185 89
all 25186
imp 25187 89
imp 25188 89
all 25189
imp 25190 89
imp 25191 89
all 25192
+ 1747 395
spec 3922 25194 3923
spec 4137 1 4138
+ 2238 2164
= 169 25197
imp 25198 89
all 25199
imp 25200 89
imp 25201 1741
all 25202
all 25203
+ 2127 2161
s 25205
* 25206 5
s 25207
= 330 25208
imp 25209 89
all 25210
imp 25211 89
* 1 25208
+ 25213 112
= 17 25214
imp 25215 89
all 25216
imp 25217 89
imp 25218 89
imp 25212 25219
imp 25220 89
imp 25221 89
imp 25204 25222
imp 25223 89
imp 25224 89
imp 232 25225
imp 25226 89
imp 25227 89
all 25228
imp 25229 89
imp 25230 89
all 25231
imp 25232 89
imp 25233 89
all 25234
spec 3922 3139 3923
spec 12403 1 12404
= 1747 1
= 395 5
imp 1616 25239
= 2287 17
imp 25241 89
all 25242
imp 25243 89
imp 25244 89
imp 2286 25245
imp 25246 89
imp 1622 25247
imp 25248 89
imp 25240 25249
imp 25250 89
= 309 17
imp 1616 25252
= 4693 112
imp 25254 89
all 25255
imp 25256 89
imp 25257 89
imp 4692 25258
imp 25259 89
imp 1622 25260
imp 25261 89
imp 25253 25262
imp 25263 89
imp 4729 11856
imp 25264 25265
imp 1871 104
imp 1656 25267
all 25268
imp 505 1842
= 1583 252
imp 25271 89
all 25272
imp 25273 89
imp 25274 89
imp 1201 25275
imp 25276 89
imp 499 25277
imp 25278 89
imp 25270 25279
imp 25280 89
imp 505 5392
= 1389 252
imp 25283 89
all 25284
imp 25285 89
imp 25286 89
imp 1000 25287
imp 25288 89
imp 499 25289
imp 25290 89
imp 25282 25291
imp 25292 89
imp 25293 104
imp 25281 25294
all 25295
all 25296
spec 1599 5 3917
spec 25297 216 25298
spec 25269 395 25299
spec 25266 1 25300
imp 1616 11856
= 4693 5
imp 25303 89
all 25304
imp 25305 89
imp 25306 89
imp 4692 25307
imp 25308 89
imp 1622 25309
imp 25310 89
imp 25302 25311
imp 25312 89
+ 2060 2127
= 169 25314
imp 25315 89
all 25316
imp 25317 89
imp 25318 1741
all 25319
all 25320
s 25197
* 25322 5
s 25323
= 2059 25324
imp 25325 89
all 25326
imp 25327 89
* 1 25324
+ 25329 252
= 17 25330
imp 25331 89
all 25332
imp 25333 89
imp 25334 89
imp 25328 25335
imp 25336 89
imp 25337 89
imp 25321 25338
imp 25339 89
imp 25340 89
imp 232 25341
imp 25342 89
imp 25343 89
all 25344
imp 25345 89
imp 25346 89
all 25347
imp 25348 89
= 22992 2159
imp 25350 89
imp 12301 25351
imp 25352 89
imp 25353 89
all 25354
imp 25355 89
imp 12297 25356
imp 25357 89
imp 22990 25358
imp 25359 89
= 4253 24784
imp 25361 89
all 25362
imp 25363 89
+ 24789 2203
= 17 25365
imp 25366 89
all 25367
imp 25368 89
imp 25369 89
imp 25364 25370
imp 25371 89
imp 25372 89
imp 24782 25373
imp 25374 89
imp 25375 89
imp 232 25376
imp 25377 89
imp 25378 89
all 25379
imp 25380 89
imp 25381 89
all 25382
imp 25383 89
= 18553 2130
imp 25385 89
imp 4530 25386
imp 25387 89
imp 25388 89
all 25389
imp 25390 89
imp 4526 25391
imp 25392 89
imp 18551 25393
imp 25394 89
= 18598 2238
imp 25396 89
imp 4930 25397
imp 25398 89
imp 25399 89
all 25400
imp 25401 89
imp 4926 25402
imp 25403 89
imp 18596 25404
imp 25405 89
= 169 2130
imp 25407 89
all 25408
imp 25409 89
imp 25410 1741
all 25411
all 25412
* 5348 5
s 25414
= 4651 25415
imp 25416 89
all 25417
imp 25418 89
* 1 25415
+ 25420 1721
= 17 25421
imp 25422 89
all 25423
imp 25424 89
imp 25425 89
imp 25419 25426
imp 25427 89
imp 25428 89
imp 25413 25429
imp 25430 89
imp 25431 89
imp 232 25432
imp 25433 89
imp 25434 89
all 25435
imp 25436 89
imp 25437 89
all 25438
imp 25439 89
imp 2234 1615
* 1747 511
+ 25442 1
= 25443 2164
imp 25444 89
imp 4068 25445
imp 25446 89
imp 25447 89
all 25448
imp 25449 89
imp 4064 25450
imp 25451 89
imp 25441 25452
imp 25453 89
+ 2191 2130
= 169 25455
imp 25456 89
all 25457
imp 25458 89
imp 25459 1741
all 25460
all 25461
+ 2089 2169
s 25463
* 25464 5
s 25465
= 2301 25466
imp 25467 89
all 25468
imp 25469 89
* 1 25466
+ 25471 395
= 17 25472
imp 25473 89
all 25474
imp 25475 89
imp 25476 89
imp 25470 25477
imp 25478 89
imp 25479 89
imp 25462 25480
imp 25481 89
imp 25482 89
imp 232 25483
imp 25484 89
imp 25485 89
all 25486
imp 25487 89
imp 25488 89
all 25489
imp 25490 89
= 1563 2238
imp 25492 89
imp 1561 25493
imp 25494 89
imp 25495 89
all 25496
imp 25497 89
imp 945 25498
imp 25499 89
imp 3958 25500
imp 25501 89
= 400 1
imp 25502 25503
imp 25491 25504
imp 25454 25505
imp 25440 25506
imp 25406 25507
imp 4920 25508
= 18644 2089
imp 25510 89
imp 5248 25511
imp 25512 89
imp 25513 89
all 25514
imp 25515 89
imp 5244 25516
imp 25517 89
imp 18642 25518
imp 25519 89
= 169 2238
imp 25521 89
all 25522
imp 25523 89
imp 25524 1741
all 25525
all 25526
* 2128 5
s 25528
= 4273 25529
imp 25530 89
all 25531
imp 25532 89
* 1 25529
+ 25534 2161
= 17 25535
imp 25536 89
all 25537
imp 25538 89
imp 25539 89
imp 25533 25540
imp 25541 89
imp 25542 89
imp 25527 25543
imp 25544 89
imp 25545 89
imp 232 25546
imp 25547 89
imp 25548 89
all 25549
imp 25550 89
imp 25551 89
all 25552
imp 25553 89
imp 2219 2234
* 2203 1747
+ 25556 1
= 25557 2169
imp 25558 89
imp 12328 25559
imp 25560 89
imp 25561 89
all 25562
imp 25563 89
imp 12324 25564
imp 25565 89
imp 25555 25566
imp 25567 89
+ 2051 2238
= 169 25569
imp 25570 89
all 25571
imp 25572 89
imp 25573 1741
all 25574
all 25575
s 25314
* 25577 5
s 25578
= 563 25579
imp 25580 89
all 25581
imp 25582 89
* 1 25579
+ 25584 127
= 17 25585
imp 25586 89
all 25587
imp 25588 89
imp 25589 89
imp 25583 25590
imp 25591 89
imp 25592 89
imp 25576 25593
imp 25594 89
imp 25595 89
imp 232 25596
imp 25597 89
imp 25598 89
all 25599
imp 25600 89
imp 25601 89
all 25602
imp 25603 89
= 1343 2089
imp 25605 89
imp 1000 25606
imp 25607 89
imp 25608 89
all 25609
imp 25610 89
imp 387 25611
imp 25612 89
imp 394 25613
imp 25614 89
imp 25615 11946
imp 25604 25616
imp 25568 25617
imp 25554 25618
imp 25520 25619
imp 5238 25620
all 25621
= 18691 2060
imp 25623 89
imp 5594 25624
imp 25625 89
imp 25626 89
all 25627
imp 25628 89
imp 5590 25629
imp 25630 89
imp 18689 25631
imp 25632 89
= 4631 2133
imp 25634 89
all 25635
imp 25636 89
+ 2138 2159
= 17 25638
imp 25639 89
all 25640
imp 25641 89
imp 25642 89
imp 25637 25643
imp 25644 89
imp 25645 89
imp 2126 25646
imp 25647 89
imp 25648 89
imp 232 25649
imp 25650 89
imp 25651 89
all 25652
imp 25653 89
imp 25654 89
all 25655
imp 25656 89
imp 2204 505
* 1721 112
+ 25659 1
= 25660 2127
imp 25661 89
imp 4108 25662
imp 25663 89
imp 25664 89
all 25665
imp 25666 89
imp 4104 25667
imp 25668 89
imp 25658 25669
imp 25670 89
+ 4433 2089
= 169 25672
imp 25673 89
all 25674
imp 25675 89
imp 25676 1741
all 25677
all 25678
s 25455
* 25680 5
s 25681
= 563 25682
imp 25683 89
all 25684
imp 25685 89
* 1 25682
+ 25687 127
= 17 25688
imp 25689 89
all 25690
imp 25691 89
imp 25692 89
imp 25686 25693
imp 25694 89
imp 25695 89
imp 25679 25696
imp 25697 89
imp 25698 89
imp 232 25699
imp 25700 89
imp 25701 89
all 25702
imp 25703 89
imp 25704 89
all 25705
imp 25706 89
= 1343 2060
imp 25708 89
imp 1000 25709
imp 25710 89
imp 25711 89
all 25712
imp 25713 89
imp 387 25714
imp 25715 89
imp 394 25716
imp 25717 89
imp 25718 1569
imp 25707 25719
imp 25671 25720
imp 25657 25721
imp 25633 25722
imp 5584 25723
all 25724
all 25725
= 19237 2191
imp 25727 89
imp 5937 25728
imp 25729 89
imp 25730 89
all 25731
imp 25732 89
imp 5933 25733
imp 25734 89
imp 19235 25735
imp 25736 89
= 2301 4495
imp 25738 89
all 25739
imp 25740 89
+ 4500 395
= 17 25742
imp 25743 89
all 25744
imp 25745 89
imp 25746 89
imp 25741 25747
imp 25748 89
imp 25749 89
imp 4491 25750
imp 25751 89
imp 25752 89
imp 232 25753
imp 25754 89
imp 25755 89
all 25756
imp 25757 89
imp 25758 89
all 25759
imp 25760 89
= 3034 2130
imp 25762 89
imp 1561 25763
imp 25764 89
imp 25765 89
all 25766
imp 25767 89
imp 945 25768
imp 25769 89
imp 2608 25770
imp 25771 89
+ 2027 2060
= 169 25773
imp 25774 89
all 25775
imp 25776 89
imp 25777 1741
all 25778
all 25779
s 25569
* 25781 5
s 25782
= 563 25783
imp 25784 89
all 25785
imp 25786 89
* 1 25783
+ 25788 127
= 17 25789
imp 25790 89
all 25791
imp 25792 89
imp 25793 89
imp 25787 25794
imp 25795 89
imp 25796 89
imp 25780 25797
imp 25798 89
imp 25799 89
imp 232 25800
imp 25801 89
imp 25802 89
all 25803
imp 25804 89
imp 25805 89
all 25806
imp 25807 89
= 1343 2191
imp 25809 89
imp 1000 25810
imp 25811 89
imp 25812 89
all 25813
imp 25814 89
imp 387 25815
imp 25816 89
imp 394 25817
imp 25818 89
imp 25819 1569
imp 25808 25820
imp 25772 25821
imp 25761 25822
imp 25737 25823
imp 5927 25824
all 25825
all 25826
all 25827
= 18827 2051
imp 25829 89
imp 6290 25830
imp 25831 89
imp 25832 89
all 25833
imp 25834 89
imp 6286 25835
imp 25836 89
imp 18825 25837
imp 25838 89
= 2301 4895
imp 25840 89
all 25841
imp 25842 89
+ 4900 395
= 17 25844
imp 25845 89
all 25846
imp 25847 89
imp 25848 89
imp 25843 25849
imp 25850 89
imp 25851 89
imp 4891 25852
imp 25853 89
imp 25854 89
imp 232 25855
imp 25856 89
imp 25857 89
all 25858
imp 25859 89
imp 25860 89
all 25861
imp 25862 89
+ 1992 2191
= 169 25864
imp 25865 89
all 25866
imp 25867 89
imp 25868 1741
all 25869
all 25870
s 25672
* 25872 5
s 25873
= 563 25874
imp 25875 89
all 25876
imp 25877 89
* 1 25874
+ 25879 127
= 17 25880
imp 25881 89
all 25882
imp 25883 89
imp 25884 89
imp 25878 25885
imp 25886 89
imp 25887 89
imp 25871 25888
imp 25889 89
imp 25890 89
imp 232 25891
imp 25892 89
imp 25893 89
all 25894
imp 25895 89
imp 25896 89
all 25897
imp 25898 89
= 1343 2051
imp 25900 89
imp 1000 25901
imp 25902 89
imp 25903 89
all 25904
imp 25905 89
imp 387 25906
imp 25907 89
imp 394 25908
imp 25909 89
imp 25910 1569
imp 25899 25911
imp 3045 25912
imp 25863 25913
imp 25839 25914
imp 6280 25915
all 25916
all 25917
all 25918
all 25919
= 2953 5518
imp 25921 89
all 25922
imp 25923 89
+ 5523 400
= 17 25925
imp 25926 89
all 25927
imp 25928 89
imp 25929 89
imp 25924 25930
imp 25931 89
imp 25932 89
imp 5515 25933
imp 25934 89
imp 25935 89
imp 232 25936
imp 25937 89
imp 25938 89
all 25939
imp 25940 89
imp 25941 89
all 25942
imp 25943 89
= 2988 4433
imp 25945 89
imp 2986 25946
imp 25947 89
imp 25948 89
all 25949
imp 25950 89
imp 2982 25951
imp 25952 89
imp 2978 25953
imp 25954 89
= 2301 2063
imp 25956 89
all 25957
imp 25958 89
+ 2068 395
= 17 25960
imp 25961 89
all 25962
imp 25963 89
imp 25964 89
imp 25959 25965
imp 25966 89
imp 25967 89
imp 2058 25968
imp 25969 89
imp 25970 89
imp 232 25971
imp 25972 89
imp 25973 89
all 25974
imp 25975 89
imp 25976 89
all 25977
imp 25978 89
+ 1946 2051
= 169 25980
imp 25981 89
all 25982
imp 25983 89
imp 25984 1741
all 25985
all 25986
s 25773
* 25988 5
s 25989
= 563 25990
imp 25991 89
all 25992
imp 25993 89
* 1 25990
+ 25995 127
= 17 25996
imp 25997 89
all 25998
imp 25999 89
imp 26000 89
imp 25994 26001
imp 26002 89
imp 26003 89
imp 25987 26004
imp 26005 89
imp 26006 89
imp 232 26007
imp 26008 89
imp 26009 89
all 26010
imp 26011 89
imp 26012 89
all 26013
imp 26014 89
= 1343 4433
imp 26016 89
imp 1000 26017
imp 26018 89
imp 26019 89
all 26020
imp 26021 89
imp 387 26022
imp 26023 89
imp 394 26024
imp 26025 89
imp 26026 1569
imp 26015 26027
imp 3045 26028
imp 25979 26029
imp 25955 26030
imp 25944 26031
all 26032
all 26033
all 26034
all 26035
all 26036
= 2953 5861
imp 26038 89
all 26039
imp 26040 89
+ 5866 400
= 17 26042
imp 26043 89
all 26044
imp 26045 89
imp 26046 89
imp 26041 26047
imp 26048 89
imp 26049 89
imp 5858 26050
imp 26051 89
imp 26052 89
imp 232 26053
imp 26054 89
imp 26055 89
all 26056
imp 26057 89
imp 26058 89
all 26059
imp 26060 89
+ 1817 2203
= 169 26062
imp 26063 89
all 26064
imp 26065 89
imp 26066 1741
all 26067
all 26068
+ 1992 511
s 26070
* 26071 5
s 26072
= 563 26073
imp 26074 89
all 26075
imp 26076 89
* 1 26073
+ 26078 127
= 17 26079
imp 26080 89
all 26081
imp 26082 89
imp 26083 89
imp 26077 26084
imp 26085 89
imp 26086 89
imp 26069 26087
imp 26088 89
imp 26089 89
imp 232 26090
imp 26091 89
imp 26092 89
all 26093
imp 26094 89
imp 26095 89
all 26096
imp 26097 89
= 1343 2027
imp 26099 89
imp 1000 26100
imp 26101 89
imp 26102 89
all 26103
imp 26104 89
imp 387 26105
imp 26106 89
imp 394 26107
imp 26108 89
imp 26109 1569
imp 26098 26110
imp 3045 26111
imp 3033 26112
imp 11438 26113
imp 26061 26114
all 26115
all 26116
all 26117
all 26118
all 26119
all 26120
= 1343 1992
imp 26122 89
imp 1000 26123
imp 26124 89
imp 26125 89
all 26126
imp 26127 89
imp 387 26128
imp 26129 89
imp 394 26130
imp 26131 89
imp 26132 1569
imp 3082 26133
imp 3045 26134
imp 3033 26135
imp 10445 26136
imp 2977 26137
all 26138
all 26139
all 26140
all 26141
all 26142
all 26143
all 26144
spec 3107 2127 3917
spec 26145 2169 26146
spec 26121 1721 26147
spec 26037 2164 26148
spec 25920 2161 26149
spec 25828 400 26150
spec 25726 309 26151
spec 25622 17 26152
spec 25509 5 26153
mp 4520 26154 3917
mp 25395 26155 3917
mp 25384 26156 3917
mp 25360 26157 3917
mp 25349 26158 3917
mp 22234 26159 3917
subst 25313 309 5 26160 3917
mp 25251 25301 26161
mp 2113 26162 3917
subst 1669 395 1 26163 20399
= 2953 25324
imp 26165 89
all 26166
imp 26167 89
+ 25329 400
= 17 26169
imp 26170 89
all 26171
imp 26172 89
imp 26173 89
imp 26168 26174
imp 26175 89
imp 26176 89
imp 25321 26177
imp 26178 89
imp 26179 89
imp 232 26180
imp 26181 89
imp 26182 89
all 26183
imp 26184 89
imp 26185 89
all 26186
imp 26187 89
= 1746 25466
imp 26189 89
all 26190
imp 26191 89
+ 25471 511
= 17 26193
imp 26194 89
all 26195
imp 26196 89
imp 26197 89
imp 26192 26198
imp 26199 89
imp 26200 89
imp 25462 26201
imp 26202 89
imp 26203 89
imp 232 26204
imp 26205 89
imp 26206 89
all 26207
imp 26208 89
imp 26209 89
all 26210
imp 26211 89
= 1786 2089
imp 26213 89
imp 1784 26214
imp 26215 89
imp 26216 89
all 26217
imp 26218 89
imp 1780 26219
imp 26220 89
imp 1776 26221
imp 26222 89
= 3034 2238
imp 26224 89
imp 1561 26225
imp 26226 89
imp 26227 89
all 26228
imp 26229 89
imp 945 26230
imp 26231 89
imp 2608 26232
imp 26233 89
imp 4729 20408
imp 26234 26235
imp 25491 26236
imp 4218 26237
imp 26223 26238
imp 26212 26239
= 4670 25579
imp 26241 89
all 26242
imp 26243 89
+ 25584 1747
= 17 26245
imp 26246 89
all 26247
imp 26248 89
imp 26249 89
imp 26244 26250
imp 26251 89
imp 26252 89
imp 25576 26253
imp 26254 89
imp 26255 89
imp 232 26256
imp 26257 89
imp 26258 89
all 26259
imp 26260 89
imp 26261 89
all 26262
imp 26263 89
= 22733 2060
imp 26265 89
imp 4028 26266
imp 26267 89
imp 26268 89
all 26269
imp 26270 89
imp 4024 26271
imp 26272 89
imp 22731 26273
imp 26274 89
= 2282 25579
imp 26276 89
all 26277
imp 26278 89
+ 25584 309
= 17 26280
imp 26281 89
all 26282
imp 26283 89
imp 26284 89
imp 26279 26285
imp 26286 89
imp 26287 89
imp 25576 26288
imp 26289 89
imp 26290 89
imp 232 26291
imp 26292 89
imp 26293 89
all 26294
imp 26295 89
imp 26296 89
all 26297
imp 26298 89
= 16420 2089
imp 26300 89
imp 16418 26301
imp 26302 89
imp 26303 89
all 26304
imp 26305 89
imp 2593 26306
imp 26307 89
imp 16414 26308
imp 26309 89
imp 2113 10545
imp 26310 26311
imp 26299 26312
imp 4717 26313
imp 26275 26314
imp 26264 26315
all 26316
= 4253 25682
imp 26318 89
all 26319
imp 26320 89
+ 25687 2203
= 17 26322
imp 26323 89
all 26324
imp 26325 89
imp 26326 89
imp 26321 26327
imp 26328 89
imp 26329 89
imp 25679 26330
imp 26331 89
imp 26332 89
imp 232 26333
imp 26334 89
imp 26335 89
all 26336
imp 26337 89
imp 26338 89
all 26339
imp 26340 89
= 22992 2191
imp 26342 89
imp 12301 26343
imp 26344 89
imp 26345 89
all 26346
imp 26347 89
imp 12297 26348
imp 26349 89
imp 22990 26350
imp 26351 89
= 2059 25682
imp 26353 89
all 26354
imp 26355 89
+ 25687 252
= 17 26357
imp 26358 89
all 26359
imp 26360 89
imp 26361 89
imp 26356 26362
imp 26363 89
imp 26364 89
imp 25679 26365
imp 26366 89
imp 26367 89
imp 232 26368
imp 26369 89
imp 26370 89
all 26371
imp 26372 89
imp 26373 89
all 26374
imp 26375 89
imp 2113 20459
imp 4479 26377
imp 26376 26378
imp 4231 26379
imp 26352 26380
imp 26341 26381
all 26382
all 26383
= 4651 25783
imp 26385 89
all 26386
imp 26387 89
+ 25788 1721
= 17 26389
imp 26390 89
all 26391
imp 26392 89
imp 26393 89
imp 26388 26394
imp 26395 89
imp 26396 89
imp 25780 26397
imp 26398 89
imp 26399 89
imp 232 26400
imp 26401 89
imp 26402 89
all 26403
imp 26404 89
imp 26405 89
all 26406
imp 26407 89
= 25443 2051
imp 26409 89
imp 4068 26410
imp 26411 89
imp 26412 89
all 26413
imp 26414 89
imp 4064 26415
imp 26416 89
imp 25441 26417
imp 26418 89
imp 1616 17963
= 2342 511
imp 26421 89
all 26422
imp 26423 89
imp 26424 89
imp 2341 26425
imp 26426 89
imp 1622 26427
imp 26428 89
imp 26420 26429
imp 26430 89
= 2059 25783
imp 26432 89
all 26433
imp 26434 89
+ 25788 252
= 17 26436
imp 26437 89
all 26438
imp 26439 89
imp 26440 89
imp 26435 26441
imp 26442 89
imp 26443 89
imp 25780 26444
imp 26445 89
imp 26446 89
imp 232 26447
imp 26448 89
imp 26449 89
all 26450
imp 26451 89
imp 26452 89
all 26453
imp 26454 89
imp 4879 3228
imp 26455 26456
imp 26431 26457
imp 26419 26458
imp 26408 26459
all 26460
all 26461
all 26462
= 4273 25874
imp 26464 89
all 26465
imp 26466 89
+ 25879 2161
= 17 26468
imp 26469 89
all 26470
imp 26471 89
imp 26472 89
imp 26467 26473
imp 26474 89
imp 26475 89
imp 25871 26476
imp 26477 89
imp 26478 89
imp 232 26479
imp 26480 89
imp 26481 89
all 26482
imp 26483 89
imp 26484 89
all 26485
imp 26486 89
imp 2219 1463
* 2203 252
+ 26489 1
= 26490 4433
imp 26491 89
imp 12328 26492
imp 26493 89
imp 26494 89
all 26495
imp 26496 89
imp 12324 26497
imp 26498 89
imp 26488 26499
imp 26500 89
= 2059 25874
imp 26502 89
all 26503
imp 26504 89
+ 25879 252
= 17 26506
imp 26507 89
all 26508
imp 26509 89
imp 26510 89
imp 26505 26511
imp 26512 89
imp 26513 89
imp 25871 26514
imp 26515 89
imp 26516 89
imp 232 26517
imp 26518 89
imp 26519 89
all 26520
imp 26521 89
imp 26522 89
all 26523
imp 26524 89
imp 5208 3228
imp 26525 26526
imp 3191 26527
imp 26501 26528
imp 26487 26529
all 26530
all 26531
all 26532
all 26533
= 2953 25990
imp 26535 89
all 26536
imp 26537 89
+ 25995 400
= 17 26539
imp 26540 89
all 26541
imp 26542 89
imp 26543 89
imp 26538 26544
imp 26545 89
imp 26546 89
imp 25987 26547
imp 26548 89
imp 26549 89
imp 232 26550
imp 26551 89
imp 26552 89
all 26553
imp 26554 89
imp 26555 89
all 26556
imp 26557 89
= 2059 25990
imp 26559 89
all 26560
imp 26561 89
+ 25995 252
= 17 26563
imp 26564 89
all 26565
imp 26566 89
imp 26567 89
imp 26562 26568
imp 26569 89
imp 26570 89
imp 25987 26571
imp 26572 89
imp 26573 89
imp 232 26574
imp 26575 89
imp 26576 89
all 26577
imp 26578 89
imp 26579 89
all 26580
imp 26581 89
imp 5554 3228
imp 26582 26583
imp 3191 26584
imp 11438 26585
imp 26558 26586
all 26587
all 26588
all 26589
all 26590
all 26591
= 2953 26073
imp 26593 89
all 26594
imp 26595 89
+ 26078 400
= 17 26597
imp 26598 89
all 26599
imp 26600 89
imp 26601 89
imp 26596 26602
imp 26603 89
imp 26604 89
imp 26069 26605
imp 26606 89
imp 26607 89
imp 232 26608
imp 26609 89
imp 26610 89
all 26611
imp 26612 89
imp 26613 89
all 26614
imp 26615 89
= 2059 26073
imp 26617 89
all 26618
imp 26619 89
+ 26078 252
= 17 26621
imp 26622 89
all 26623
imp 26624 89
imp 26625 89
imp 26620 26626
imp 26627 89
imp 26628 89
imp 26069 26629
imp 26630 89
imp 26631 89
imp 232 26632
imp 26633 89
imp 26634 89
all 26635
imp 26636 89
imp 26637 89
all 26638
imp 26639 89
imp 5897 3228
imp 26640 26641
imp 3191 26642
imp 10445 26643
imp 26616 26644
all 26645
all 26646
all 26647
all 26648
all 26649
all 26650
spec 26651 1721 3917
spec 26592 252 26652
spec 26534 127 26653
spec 26463 112 26654
spec 26384 17 26655
spec 26317 5 26656
spec 26240 1 26657
mp 26188 26658 3917
mp 22199 26659 3917
mp 3191 26660 3917
mp 25349 26661 3917
mp 22234 26662 3917
mp 2113 26663 3917
subst 20408 1 395 26164 26664
= 511 127
imp 1616 26666
= 4675 252
imp 26668 89
all 26669
imp 26670 89
imp 26671 89
imp 4674 26672
imp 26673 89
imp 1622 26674
imp 26675 89
imp 26667 26676
imp 26677 89
= 1747 252
imp 1616 26679
= 4258 395
imp 26681 89
all 26682
imp 26683 89
imp 26684 89
imp 4257 26685
imp 26686 89
imp 1622 26687
imp 26688 89
imp 26680 26689
imp 26690 89
imp 5747 25238
imp 26691 26692
all 20712
imp 505 5723
= 1583 400
imp 26696 89
all 26697
imp 26698 89
imp 26699 89
imp 1201 26700
imp 26701 89
imp 499 26702
imp 26703 89
imp 26695 26704
imp 26705 89
imp 23459 104
imp 26706 26707
all 26708
all 26709
spec 1599 127 3917
spec 26710 216 26711
spec 26694 511 26712
spec 26693 112 26713
imp 1616 25238
= 4258 5
imp 26716 89
all 26717
imp 26718 89
imp 26719 89
imp 4257 26720
imp 26721 89
imp 1622 26722
imp 26723 89
imp 26715 26724
imp 26725 89
imp 2204 2219
* 1721 2203
+ 26728 1
= 26729 2164
imp 26730 89
imp 4108 26731
imp 26732 89
imp 26733 89
all 26734
imp 26735 89
imp 4104 26736
imp 26737 89
imp 26727 26738
imp 26739 89
= 4631 24784
imp 26741 89
all 26742
imp 26743 89
+ 24789 2159
= 17 26745
imp 26746 89
all 26747
imp 26748 89
imp 26749 89
imp 26744 26750
imp 26751 89
imp 26752 89
imp 24782 26753
imp 26754 89
imp 26755 89
imp 232 26756
imp 26757 89
imp 26758 89
all 26759
imp 26760 89
imp 26761 89
all 26762
imp 26763 89
= 5031 25415
imp 26765 89
all 26766
imp 26767 89
+ 25420 2164
= 17 26769
imp 26770 89
all 26771
imp 26772 89
imp 26773 89
imp 26768 26774
imp 26775 89
imp 26776 89
imp 25413 26777
imp 26778 89
imp 26779 89
imp 232 26780
imp 26781 89
imp 26782 89
all 26783
imp 26784 89
imp 26785 89
all 26786
imp 26787 89
imp 2187 2204
* 2161 1721
+ 26790 1
= 26791 2169
imp 26792 89
imp 12355 26793
imp 26794 89
imp 26795 89
all 26796
imp 26797 89
imp 12351 26798
imp 26799 89
imp 26789 26800
imp 26801 89
= 12276 2089
imp 26803 89
imp 1784 26804
imp 26805 89
imp 26806 89
all 26807
imp 26808 89
imp 1780 26809
imp 26810 89
imp 12275 26811
imp 26812 89
imp 26813 11576
imp 26212 26814
imp 26802 26815
imp 26788 26816
imp 15241 26817
imp 4920 26818
= 5349 25529
imp 26820 89
all 26821
imp 26822 89
+ 25534 2169
= 17 26824
imp 26825 89
all 26826
imp 26827 89
imp 26828 89
imp 26823 26829
imp 26830 89
imp 26831 89
imp 25527 26832
imp 26833 89
imp 26834 89
imp 232 26835
imp 26836 89
imp 26837 89
all 26838
imp 26839 89
imp 26840 89
all 26841
imp 26842 89
imp 2162 2187
* 2159 2161
+ 26845 1
= 26846 2127
imp 26847 89
imp 4148 26848
imp 26849 89
imp 26850 89
all 26851
imp 26852 89
imp 4144 26853
imp 26854 89
imp 26844 26855
imp 26856 89
= 1721 1
imp 25718 26858
imp 25604 26859
imp 26857 26860
imp 26843 26861
imp 15324 26862
imp 5238 26863
all 26864
imp 2160 505
* 2164 112
+ 26867 1
= 26868 2130
imp 26869 89
imp 2173 26870
imp 26871 89
imp 26872 89
all 26873
imp 26874 89
imp 2168 26875
imp 26876 89
imp 26866 26877
imp 26878 89
imp 25707 25820
imp 26879 26880
imp 2158 26881
imp 15422 26882
imp 5584 26883
all 26884
all 26885
imp 25808 25911
imp 26234 26887
imp 25761 26888
imp 15531 26889
imp 5927 26890
all 26891
all 26892
all 26893
= 18827 4433
imp 26895 89
imp 6290 26896
imp 26897 89
imp 26898 89
all 26899
imp 26900 89
imp 6286 26901
imp 26902 89
imp 18825 26903
imp 26904 89
imp 25899 26027
imp 3045 26906
imp 25863 26907
imp 26905 26908
imp 6280 26909
all 26910
all 26911
all 26912
all 26913
imp 26015 26110
imp 3045 26915
imp 25979 26916
imp 11438 26917
imp 25944 26918
all 26919
all 26920
all 26921
all 26922
all 26923
imp 26098 26133
imp 3045 26925
imp 3033 26926
imp 10445 26927
imp 26061 26928
all 26929
all 26930
all 26931
all 26932
all 26933
all 26934
= 1343 1946
imp 26936 89
imp 1000 26937
imp 26938 89
imp 26939 89
all 26940
imp 26941 89
imp 387 26942
imp 26943 89
imp 394 26944
imp 26945 89
imp 26946 1569
imp 3082 26947
imp 3045 26948
imp 3033 26949
imp 10487 26950
imp 2977 26951
all 26952
all 26953
all 26954
all 26955
all 26956
all 26957
all 26958
spec 3107 2130 3917
spec 26959 2169 26960
spec 26935 1721 26961
spec 26924 2164 26962
spec 26914 2159 26963
spec 26894 2203 26964
spec 26886 1747 26965
spec 26865 252 26966
spec 26819 127 26967
mp 4520 26968 3917
mp 15142 26969 3917
mp 26764 26970 3917
mp 26740 26971 3917
mp 26188 26972 3917
mp 22199 26973 3917
subst 26726 1747 127 26974 3917
mp 26678 26714 26975
mp 3191 26976 3917
subst 25238 112 395 26665 26977
mp 12346 3917 26978
intro 26979
gen 26980
mp 3955 3957 26981
intro 26982
dne 26983
mp 12345 3917 26984
intro 26985
gen 26986
mp 4176 25237 26987
intro 26988
dne 26989
mp 12319 3917 26990
intro 26991
gen 26992
mp 25235 25236 26993
intro 26994
dne 26995
mp 12318 3917 26996
intro 26997
gen 26998
mp 3955 3957 26999
intro 27000
dne 27001
mp 12292 3917 27002
intro 27003
gen 27004
mp 4096 25196 27005
intro 27006
dne 27007
mp 12291 3917 27008
intro 27009
gen 27010
mp 25193 25195 27011
intro 27012
dne 27013
intro 27014
intro 27015
intro 27016
intro 27017
intro 27018
intro 27019
gen 27020
gen 27021
gen 27022
gen 27023
gen 27024
gen 27025
gen 27026
intro 27027
intro 27028
intro 27029
intro 27030
gen 27031
gen 27032
gen 27033
gen 27034
gen 27035
gen 27036
mp 3321 25154 27037
intro 27038
imp 393 505
* 17 112
+ 27041 1
= 27042 511
imp 27043 89
imp 1000 27044
imp 27045 89
imp 27046 89
all 27047
imp 27048 89
imp 387 27049
imp 27050 89
imp 27040 27051
imp 27052 89
imp 505 1442
+ 25118 1
= 27055 1747
imp 27056 89
imp 1360 27057
imp 27058 89
imp 27059 89
all 27060
imp 27061 89
imp 499 27062
imp 27063 89
imp 27054 27064
imp 27065 89
= 2751 1747
imp 27067 89
imp 1360 27068
imp 27069 89
imp 27070 89
all 27071
imp 27072 89
imp 499 27073
imp 27074 89
imp 2880 27075
imp 27076 89
imp 27077 3227
imp 27066 27078
= 147 2203
imp 27080 89
imp 1561 27081
imp 27082 89
imp 27083 89
all 27084
imp 27085 89
imp 945 27086
imp 27087 89
imp 2896 27088
imp 27089 89
imp 3969 104
imp 27090 27091
all 27092
spec 20839 5 20840
spec 27093 17 27094
spec 27079 1 27095
imp 191 1442
+ 452 1
= 27098 1747
imp 27099 89
imp 292 27100
imp 27101 89
imp 27102 89
all 27103
imp 27104 89
imp 308 27105
imp 27106 89
imp 27097 27107
imp 27108 89
* 400 395
s 27110
+ 27111 1
= 27112 3057
imp 27113 89
all 27114
imp 27115 89
+ 3062 27110
= 17 27117
imp 27118 89
all 27119
imp 27120 89
imp 27121 89
imp 27116 27122
imp 27123 89
imp 27124 89
imp 3053 27125
imp 27126 89
imp 27127 89
imp 232 27128
imp 27129 89
imp 27130 89
all 27131
imp 27132 89
imp 27133 89
all 27134
imp 27135 89
+ 2161 1721
= 169 27137
imp 27138 89
all 27139
imp 27140 89
imp 27141 1741
all 27142
all 27143
+ 2203 1747
s 27145
* 27146 5
s 27147
= 2059 27148
imp 27149 89
all 27150
imp 27151 89
* 1 27148
+ 27153 252
= 17 27154
imp 27155 89
all 27156
imp 27157 89
imp 27158 89
imp 27152 27159
imp 27160 89
imp 27161 89
imp 27144 27162
imp 27163 89
imp 27164 89
imp 232 27165
imp 27166 89
imp 27167 89
all 27168
imp 27169 89
imp 27170 89
all 27171
imp 27172 89
= 330 27148
imp 27174 89
all 27175
imp 27176 89
+ 27153 112
= 17 27178
imp 27179 89
all 27180
imp 27181 89
imp 27182 89
imp 27177 27183
imp 27184 89
imp 27185 89
imp 27144 27186
imp 27187 89
imp 27188 89
imp 232 27189
imp 27190 89
imp 27191 89
all 27192
imp 27193 89
imp 27194 89
all 27195
imp 27196 89
imp 27197 1569
imp 27173 27198
+ 2159 2161
= 169 27200
imp 27201 89
all 27202
imp 27203 89
imp 27204 1741
all 27205
all 27206
s 3046
* 27208 5
s 27209
= 563 27210
imp 27211 89
all 27212
imp 27213 89
* 1 27210
+ 27215 127
= 17 27216
imp 27217 89
all 27218
imp 27219 89
imp 27220 89
imp 27214 27221
imp 27222 89
imp 27223 89
imp 27207 27224
imp 27225 89
imp 27226 89
imp 232 27227
imp 27228 89
imp 27229 89
all 27230
imp 27231 89
imp 27232 89
all 27233
imp 27234 89
= 330 27210
imp 27236 89
all 27237
imp 27238 89
+ 27215 112
= 17 27240
imp 27241 89
all 27242
imp 27243 89
imp 27244 89
imp 27239 27245
imp 27246 89
imp 27247 89
imp 27207 27248
imp 27249 89
imp 27250 89
imp 232 27251
imp 27252 89
imp 27253 89
all 27254
imp 27255 89
imp 27256 89
all 27257
imp 27258 89
imp 27259 104
imp 27235 27260
all 27261
+ 309 395
spec 15037 27263 15038
spec 27262 5 27264
spec 27199 2509 27265
mp 3082 27266 3917
* 511 112
s 27268
+ 27269 1
= 27270 27148
imp 27271 89
all 27272
imp 27273 89
+ 27153 27268
= 17 27275
imp 27276 89
all 27277
imp 27278 89
imp 27279 89
imp 27274 27280
imp 27281 89
imp 27282 89
imp 27144 27283
imp 27284 89
imp 27285 89
imp 232 27286
imp 27287 89
imp 27288 89
all 27289
imp 27290 89
imp 27291 89
all 27292
imp 27293 89
imp 14959 27294
+ 2159 395
= 169 27296
imp 27297 89
all 27298
imp 27299 89
imp 27300 1741
all 27301
all 27302
* 1747 112
s 27304
+ 27305 1
+ 1721 127
s 27307
* 27308 5
s 27309
= 27306 27310
imp 27311 89
all 27312
imp 27313 89
* 1 27310
+ 27315 27304
= 17 27316
imp 27317 89
all 27318
imp 27319 89
imp 27320 89
imp 27314 27321
imp 27322 89
imp 27323 89
imp 27303 27324
imp 27325 89
imp 27326 89
imp 232 27327
imp 27328 89
imp 27329 89
all 27330
imp 27331 89
imp 27332 89
all 27333
imp 27334 89
imp 2811 27335
all 27336
+ 2164 395
= 169 27338
imp 27339 89
all 27340
imp 27341 89
imp 27342 1741
all 27343
all 27344
+ 2161 127
s 27346
* 27347 5
s 27348
= 2511 27349
imp 27350 89
all 27351
imp 27352 89
* 1 27349
+ 27354 2509
= 17 27355
imp 27356 89
all 27357
imp 27358 89
imp 27359 89
imp 27353 27360
imp 27361 89
imp 27362 89
imp 27345 27363
imp 27364 89
imp 27365 89
imp 232 27366
imp 27367 89
imp 27368 89
all 27369
imp 27370 89
imp 27371 89
all 27372
imp 27373 89
imp 2811 27374
all 27375
all 27376
imp 15019 27377
imp 2505 1741
all 27379
all 27380
imp 27381 2529
imp 27382 89
imp 27383 89
imp 232 27384
imp 27385 89
imp 27386 89
all 27387
imp 27388 89
imp 27389 89
all 27390
imp 27391 89
imp 2811 27392
all 27393
all 27394
imp 2811 27395
all 27396
spec 2546 216 3917
spec 27397 309 27398
spec 27378 252 27399
mp 2977 27400 3917
spec 27337 395 27401
spec 27295 112 27402
mp 3033 27403 3917
mp 27136 27267 27404
subst 1406 5 2509 27405 24374
= 16561 395
imp 27407 89
imp 16418 27408
imp 27409 89
imp 27410 89
all 27411
imp 27412 89
imp 2593 27413
imp 27414 89
imp 1501 27415
imp 27416 89
* 395 127
= 27418 0
imp 27419 191
= 304 1800
imp 27421 89
all 27422
imp 27423 89
= 7 27110
imp 27425 89
all 27426
imp 27427 89
* 1800 5
+ 27429 1
= 27430 1747
imp 27431 89
imp 27428 27432
imp 27433 89
imp 27434 89
all 27435
imp 27436 89
imp 27424 27437
imp 27438 89
imp 27420 27439
imp 27440 89
imp 27417 27441
imp 21149 27442
imp 2593 27443
imp 1780 27444
= 24571 2203
imp 27446 89
imp 4028 27447
imp 27448 89
imp 27449 89
all 27450
imp 27451 89
imp 4024 27452
imp 27453 89
imp 24569 27454
imp 27455 89
= 3990 17
imp 27457 89
imp 2986 27458
imp 27459 89
imp 27460 89
all 27461
imp 27462 89
imp 2982 27463
imp 27464 89
imp 3988 27465
imp 27466 89
= 1800 0
imp 27468 191
= 304 27110
imp 27470 89
all 27471
imp 27472 89
* 511 309
= 7 27474
imp 27475 89
all 27476
imp 27477 89
* 27110 5
+ 27479 1
= 27480 2203
imp 27481 89
imp 27478 27482
imp 27483 89
imp 27484 89
all 27485
imp 27486 89
imp 27473 27487
imp 27488 89
imp 27469 27489
imp 27490 89
imp 27467 27491
imp 27456 27492
imp 2982 27493
imp 4024 27494
all 27495
= 24570 0
imp 27497 191
= 304 27268
imp 27499 89
all 27500
imp 27501 89
* 1747 127
= 7 27503
imp 27504 89
all 27505
imp 27506 89
* 27268 5
+ 27508 1
= 27509 1721
imp 27510 89
imp 27507 27511
imp 27512 89
imp 27513 89
all 27514
imp 27515 89
imp 27502 27516
imp 27517 89
imp 27498 27518
imp 27519 89
imp 2918 27520
imp 22758 27521
imp 499 27522
imp 12297 27523
all 27524
all 27525
= 147 2161
imp 27527 89
imp 1561 27528
imp 27529 89
imp 27530 89
all 27531
imp 27532 89
imp 945 27533
imp 27534 89
imp 2896 27535
imp 27536 89
= 2931 2161
imp 27538 89
imp 2929 27539
imp 27540 89
imp 27541 89
all 27542
imp 27543 89
imp 2924 27544
imp 27545 89
imp 2920 27546
imp 27547 89
imp 2918 27548
imp 27537 27549
imp 499 27550
imp 945 27551
all 27552
all 27553
all 27554
spec 2950 400 3917
spec 27555 252 27556
spec 27526 112 27557
spec 27496 127 27558
spec 27445 17 27559
spec 21178 252 21183
mp 2977 27561 3917
mp 2982 27560 27562
imp 14959 308
spec 21180 395 21182
spec 27564 112 27565
mp 3033 27566 3917
mp 945 27563 27567
mp 2999 27568 3917
mp 3045 27569 3917
subst 27109 2509 5 27406 27570
mp 27053 27096 27571
mp 3093 27572 3917
intro 27573
intro 27574
intro 27575
intro 27576
intro 27577
intro 27578
gen 27579
gen 27580
gen 27581
gen 27582
gen 27583
gen 27584
gen 27585
gen 27586
gen 27587
mp 3108 27039 27588
intro 27589
mp 2904 3917 3917
intro 27591
intro 27592
mp 2906 3917 27593
intro 27594
dne 27595
mp 945 27596 3917
= 1552 0
imp 27598 393
= 304 2925
imp 27600 89
all 27601
imp 27602 89
= 7 2987
imp 27604 89
all 27605
imp 27606 89
* 2925 17
+ 27608 1
= 27609 395
imp 27610 89
imp 27607 27611
imp 27612 89
imp 27613 89
all 27614
imp 27615 89
imp 27603 27616
imp 27617 89
imp 27599 27618
imp 27619 89
= 147 112
imp 27621 89
imp 1561 27622
imp 27623 89
imp 27624 89
all 27625
imp 27626 89
imp 945 27627
imp 27628 89
imp 2896 27629
mp 27628 3917 3917
intro 27631
intro 27632
mp 27630 3917 27633
intro 27634
dne 27635
mp 945 27636 3917
= 2925 0
imp 27638 505
= 304 2987
imp 27640 89
all 27641
imp 27642 89
= 7 1785
imp 27644 89
all 27645
imp 27646 89
* 2987 112
+ 27648 1
= 27649 309
imp 27650 89
imp 27647 27651
imp 27652 89
imp 27653 89
all 27654
imp 27655 89
imp 27643 27656
imp 27657 89
imp 27639 27658
imp 27659 89
+ 3989 17
s 27661
+ 27662 1
= 27663 2987
imp 27664 89
all 27665
imp 27666 89
* 252 1
+ 27668 5
+ 27608 27669
= 27670 395
imp 27671 89
imp 27667 27672
imp 27673 89
= 2987 0
imp 27675 1442
= 304 1785
imp 27677 89
all 27678
imp 27679 89
= 7 22732
imp 27681 89
all 27682
imp 27683 89
* 1785 127
+ 27685 1
= 27686 400
imp 27687 89
imp 27684 27688
imp 27689 89
imp 27690 89
all 27691
imp 27692 89
imp 27680 27693
imp 27694 89
imp 27676 27695
imp 27696 89
imp 27653 27697
* 1785 5
+ 27699 1
= 27700 400
imp 27701 89
imp 27684 27702
imp 27703 89
= 1785 0
imp 27705 393
= 304 22732
imp 27707 89
all 27708
imp 27709 89
= 7 22991
imp 27711 89
all 27712
imp 27713 89
* 22732 17
+ 27715 1
= 27716 511
imp 27717 89
imp 27714 27718
imp 27719 89
imp 27720 89
all 27721
imp 27722 89
imp 27710 27723
imp 27724 89
imp 27706 27725
imp 27726 89
imp 27704 27727
all 27728
imp 3086 23481
all 27730
all 27731
spec 1376 395 3917
spec 27732 2925 27733
spec 27729 17 27734
spec 27698 27669 27735
* 395 6
+ 27737 1
= 27738 2987
imp 27739 89
all 27740
imp 27741 89
= 27663 27737
imp 27743 89
all 27744
imp 27745 89
+ 20759 112
s 27747
+ 27748 1
* 309 168
= 27749 27750
imp 27751 89
all 27752
imp 27753 89
+ 27750 1
= 27755 5
imp 27756 89
all 27757
imp 27758 89
= 27749 5
imp 27760 89
all 27761
imp 27762 89
imp 27759 27763
imp 27754 27764
+ 20772 127
s 27766
+ 27767 1
= 27768 17
imp 27769 89
all 27770
imp 27771 89
= 27768 5
imp 27773 89
all 27774
imp 27775 89
imp 108 27776
imp 27772 27777
all 27778
* 252 193
s 27669
spec 125 27781 3917
spec 27779 27780 27782
spec 27765 2925 27783
+ 3989 168
+ 27785 1
= 27786 27737
imp 27787 89
all 27788
imp 27789 89
= 27663 27785
imp 27791 89
all 27792
imp 27793 89
+ 20759 329
= 27749 27795
imp 27796 89
all 27797
imp 27798 89
+ 27795 1
= 27800 5
imp 27801 89
all 27802
imp 27803 89
imp 27804 27763
imp 27799 27805
+ 27668 6
spec 27779 27807 27782
spec 27806 27780 27808
= 27781 27807
= 27662 1
imp 27811 27763
spec 110 27781 3917
spec 27812 27807 27813
* 1 252
+ 27815 5
+ 51 27816
= 1 27785
= 27785 1
+ 27815 22801
+ 691 304
+ 691 1
+ 51 27822
= 27821 27823
* 17 309
+ 27825 8
+ 27825 1
+ 5 27827
= 27826 27828
all 27829
spec 34 27815 3917
spec 27830 51 27831
spec 27824 5 27832
+ 27815 6
+ 691 168
= 27835 27822
= 168 1
= 25 42
spec 15 5 3917
spec 27838 51 27839
+ 17 51
= 1 27841
= 27841 1
+ 5 0
s 27844
+ 17 0
s 27846
= 27847 193
add0 5
law 27849
refl 27845
law 27851
subst 27848 27844 5 27850 27852
addS 5 0
law 27854
subst 27843 27845 6 27853 27855
refl 23174
law 27857
subst 27842 23174 6 27856 27858
subst 27837 23174 22801 27840 27859
refl 27834
law 27861
subst 27836 6 22801 27860 27862
+ 1 168
= 27785 27864
* 395 1
* 1 395
= 27866 27867
spec 66 252 3917
spec 27868 1 27869
refl 27807
law 27871
subst 27865 27668 27815 27870 27872
subst 27819 27834 27820 27863 27873
subst 27819 27820 27817 27833 27874
subst 27818 27807 27817 27875 27872
+ 27816 51
+ 691 17
+ 27878 51
= 27879 1
+ 27815 23174
+ 691 27841
= 27882 27822
refl 27881
law 27884
subst 27883 23174 22801 27840 27885
+ 27878 1
+ 691 25
= 27887 27888
+ 27825 5
+ 27890 1
= 27891 27826
all 27892
spec 23 27815 3917
spec 27893 5 27894
spec 27889 51 27895
subst 27880 27881 27820 27886 27896
subst 27880 27820 27817 27833 27897
s 27816
= 1 27879
+ 27816 0
s 27901
+ 27878 0
s 27903
= 27904 193
add0 27816
law 27906
refl 27902
law 27908
subst 27905 27901 27816 27907 27909
addS 27816 0
law 27911
subst 27880 27902 27899 27910 27912
refl 27877
law 27914
subst 27900 27877 27899 27913 27915
= 27662 193
= 27661 42
refl 27669
law 27919
subst 27918 27668 27815 27870 27920
refl 27781
law 27922
subst 27917 27669 27816 27921 27923
subst 27811 27899 27877 27916 27924
subst 27811 27877 27817 27898 27925
subst 27811 27817 27807 27876 27926
mp 27810 27814 27927
mp 27794 27809 27928
+ 3989 395
+ 27930 1
= 27931 27737
imp 27932 89
all 27933
imp 27934 89
= 27786 27930
imp 27936 89
all 27937
imp 27938 89
+ 20759 309
= 27800 27940
imp 27941 89
all 27942
imp 27943 89
+ 27940 1
= 27945 5
imp 27946 89
all 27947
imp 27948 89
imp 27949 27804
imp 27944 27950
+ 20772 420
+ 27952 1
= 27953 17
imp 27954 89
all 27955
imp 27956 89
= 27953 5
imp 27958 89
all 27959
imp 27960 89
imp 108 27961
imp 27957 27962
all 27963
+ 27668 252
spec 125 27807 3917
spec 27964 27965 27966
spec 27951 27780 27967
= 3990 3989
imp 27969 89
all 27970
imp 27971 89
= 20760 20759
imp 27973 89
all 27974
imp 27975 89
+ 20759 5
= 27800 27977
imp 27978 89
all 27979
imp 27980 89
imp 3839 27981
imp 27976 27982
= 20773 20772
imp 27984 89
all 27985
imp 27986 89
+ 20772 17
+ 27988 1
+ 20772 5
= 27989 27990
imp 27991 89
all 27992
imp 27993 89
imp 108 27994
imp 27987 27995
all 27996
* 511 127
+ 27998 1
= 27999 112
imp 28000 89
all 28001
imp 28002 89
+ 27998 17
+ 28004 1
= 28005 135
imp 28006 89
all 28007
imp 28008 89
imp 108 28009
imp 28003 28010
all 28011
all 28012
spec 144 27668 3917
spec 28013 27668 28014
spec 27997 6 28015
spec 27983 252 28016
spec 92 27668 3917
mp 27972 28017 28018
mp 399 28019 3917
mp 27939 27968 28020
= 27965 27780
= 27930 1
imp 28023 27949
spec 110 27965 3917
spec 28024 27780 28025
+ 27815 252
= 1 27737
= 27737 1
* 252 304
* 395 22801
= 28031 1
+ 252 27815
+ 1 395
= 1430 28034
spec 15 252 3917
spec 28035 27815 28036
* 252 51
+ 28038 27668
* 395 51
+ 28040 3989
= 28041 1
+ 252 27668
+ 395 3989
= 28044 1430
refl 28043
law 28046
subst 28045 27668 27815 27870 28047
+ 1 3989
= 28041 28049
spec 53 252 3917
refl 28039
law 28052
subst 28050 28038 252 28051 28053
subst 28042 28043 28033 28048 28054
* 395 304
+ 28040 27866
= 28056 28057
* 309 8
* 309 1
+ 1657 28060
= 28059 28061
all 28062
spec 74 252 3917
spec 28063 51 28064
spec 28058 1 28065
subst 28032 28039 28033 28055 28066
subst 28032 28033 28027 28037 28067
= 27737 27866
= 6 1
= 1 23174
= 23174 1
s 22592
= 27845 193
add0 1
law 28075
refl 28073
law 28077
subst 28074 22592 1 28076 28078
addS 1 0
law 28080
subst 28072 28073 193 28079 28081
refl 23172
law 28083
subst 28071 23172 193 28082 28084
subst 28070 23172 304 23178 28085
refl 27780
law 28087
subst 28069 193 304 28086 28088
subst 28029 28030 28027 28068 28089
subst 28028 27780 28027 28090 28088
= 27930 28034
refl 27965
law 28093
subst 28092 27668 27815 27870 28094
subst 28023 28027 27780 28091 28095
mp 28022 28026 28096
mp 27935 28021 28097
mp 27790 27929 28098
mp 27746 27784 28099
= 1430 395
imp 28101 89
all 28102
imp 28103 89
= 27755 1657
imp 28105 89
all 28106
imp 28107 89
imp 186 28108
imp 21229 28109
= 24571 4029
imp 28111 89
all 28112
imp 28113 89
imp 108 28114
imp 21233 28115
all 28116
= 17737 112
imp 28118 89
all 28119
imp 28120 89
= 20799 148
imp 28122 89
all 28123
imp 28124 89
imp 108 28125
imp 28121 28126
all 28127
all 28128
spec 157 252 3917
spec 28129 252 28130
spec 28117 193 28131
spec 28110 127 28132
spec 92 252 3917
mp 28104 28133 28134
mp 1561 28135 3917
mp 27742 28100 28136
mp 27667 3917 28137
+ 27648 27661
= 28139 1
* 252 147
+ 28141 5
+ 2509 5
* 395 28143
+ 28144 17
= 28145 1
+ 27866 17
= 28145 28147
refl 28142
law 28149
subst 28148 147 112 3917 28150
subst 28146 28143 395 3917 28151
* 127 252
* 17 28153
+ 5 28154
+ 27815 28155
= 1 28145
+ 27815 28154
+ 28158 5
* 252 395
* 112 28160
+ 691 28161
+ 28162 17
= 28163 1
+ 28154 5
+ 27815 28165
+ 28161 17
+ 691 28167
= 28168 27822
+ 28161 1
+ 1 28161
= 28170 28171
spec 15 28154 3917
spec 28172 5 28173
refl 28166
law 28175
subst 28169 28165 28155 28174 28176
+ 28162 1
+ 691 28170
= 28178 28179
spec 27893 28154 27894
spec 28180 5 28181
subst 28164 28166 28156 28177 28182
= 28145 42
= 28144 1
* 17 127
+ 1 28186
* 252 28187
+ 5 1219
* 395 28189
= 28190 1
* 252 28186
+ 27668 28192
* 395 1219
+ 3989 28194
= 28195 1
+ 27815 28192
+ 691 28194
= 28198 27822
= 28194 1
* 17 2925
* 112 2987
= 28202 882
spec 27868 127 27869
refl 28201
law 28205
subst 28203 2925 28153 28204 28206
* 17 252
* 28208 127
* 112 395
* 28210 1
* 112 27866
= 28211 28212
* 1562 1
* 127 59
= 28214 28215
all 28216
spec 86 17 3917
spec 28217 252 28218
spec 28213 127 28219
* 16419 127
* 21222 252
= 28222 27815
spec 27868 17 27869
refl 28221
law 28225
subst 28223 16419 28208 28224 28226
= 1 28222
* 21222 1
* 395 882
= 28229 28230
* 1657 1
* 309 59
= 28232 28233
all 28234
spec 86 252 3917
spec 28235 17 28236
spec 28231 127 28237
subst 28228 28221 28192 28238 28226
subst 28200 28221 28209 28227 28239
subst 28200 28209 28201 28220 28240
subst 28200 28201 28154 28207 28241
refl 28197
law 28243
subst 28199 28192 28154 28242 28244
+ 1 28194
= 28195 28246
refl 28193
law 28248
subst 28247 27668 27815 27870 28249
subst 28196 28197 28158 28245 28250
* 395 8
+ 3989 27866
= 28252 28253
spec 28063 1 28064
spec 28254 28186 28255
subst 28191 28193 28158 28251 28256
= 28144 27866
= 28143 1
+ 28186 1
+ 1219 1
+ 1 1219
= 28261 28262
spec 15 28186 3917
spec 28263 1 28264
= 28143 13
= 27668 27815
spec 66 127 3917
spec 28267 17 28268
refl 147
law 28270
subst 28266 146 28186 28269 28271
subst 28259 28260 28187 28265 28272
refl 28141
law 28274
subst 28258 147 28187 28273 28275
subst 28185 28188 28158 28257 28276
subst 28184 28141 28158 28277 28150
subst 28146 28159 28156 28183 28278
subst 28157 28142 28156 28279 28150
+ 28154 27816
+ 28161 27878
= 28282 1
+ 28161 27822
= 28284 28179
* 395 309
* 127 28286
+ 28287 8
+ 28287 1
+ 5 28289
= 28288 28290
all 28291
spec 34 28154 3917
spec 28292 27815 28293
spec 28285 5 28294
subst 28283 28166 28156 28177 28295
+ 28154 27669
+ 28161 27661
= 28298 28170
refl 28297
law 28300
subst 28299 27669 27816 27921 28301
+ 1 27661
= 28139 28303
= 27648 1
* 28153 17
* 28160 112
= 28307 1
* 127 28208
* 252 28210
= 28310 1
* 28186 252
* 1219 1
* 112 27668
= 28313 28314
spec 28217 127 28218
spec 28315 252 28316
* 146 252
* 2509 395
= 28319 27867
refl 28318
law 28321
subst 28320 146 28186 28269 28322
= 1 28319
* 2509 1
* 252 882
= 28325 28326
* 3989 1
* 395 59
= 28328 28329
all 28330
spec 86 127 3917
spec 28331 17 28332
spec 28327 252 28333
subst 28324 28318 28309 28334 28322
subst 28311 28318 28312 28323 28335
subst 28311 28312 28154 28317 28336
* 127 16419
* 252 21222
= 28339 27668
refl 28338
law 28341
subst 28340 16419 28208 28224 28342
* 28160 1
* 252 27866
= 28344 28345
spec 28331 252 28332
spec 28346 17 28347
subst 28308 28338 28309 28343 28348
subst 28308 28309 28154 28337 28349
= 27648 798
refl 27608
law 28352
subst 28351 2925 28153 28204 28353
subst 28305 28306 28154 28350 28354
refl 27670
law 28356
subst 28304 27608 28154 28355 28357
subst 28140 28297 28281 28302 28358
subst 28140 28281 28156 28296 28359
subst 28140 28156 28142 28280 28360
subst 28140 28142 395 28152 28361
mp 27671 28138 28362
intro 28363
mp 27674 27736 28364
intro 28365
mp 27621 3917 3917
intro 28367
intro 28368
mp 27623 3917 28369
intro 28370
dne 28371
mp 27621 28366 28372
intro 28373
mp 1561 3917 3917
intro 28375
intro 28376
mp 27623 3917 28377
intro 28378
dne 28379
mp 1561 28374 28380
intro 28381
mp 27624 28382 3917
mp 27660 3917 28383
intro 28384
gen 28385
mp 27626 27637 28386
intro 28387
dne 28388
intro 28389
mp 2897 3917 3917
intro 28391
intro 28392
mp 2899 3917 28393
intro 28394
dne 28395
mp 2897 28390 28396
intro 28397
mp 2899 3917 28377
intro 28399
dne 28400
mp 1561 28398 28401
intro 28402
mp 2900 28403 3917
mp 27620 3917 28404
intro 28405
gen 28406
mp 2902 27597 28407
intro 28408
dne 28409
intro 28410
intro 28411
intro 28412
intro 28413
gen 28414
gen 28415
gen 28416
gen 28417
gen 28418
mp 2951 27590 28419
intro 28420
mp 1369 3917 3917
intro 28422
intro 28423
mp 1371 3917 28424
intro 28425
dne 28426
= 0 17
imp 28428 89
= 2 112
imp 28430 89
all 28431
imp 28432 89
spec 20385 17 20386
spec 97 17 3917
mp 28433 28434 28435
subst 191 0 17 3917 18547
mp 505 3917 28437
intro 28438
mp 28429 28436 28439
mp 499 28427 28440
mp 945 27596 23699
imp 23382 187
+ 1552 5
= 28444 252
imp 28445 89
imp 1069 28446
imp 28447 89
= 330 395
imp 28449 89
all 28450
imp 28451 89
+ 2925 17
= 28453 395
imp 28454 89
imp 28452 28455
imp 28456 89
+ 2509 1
= 28458 395
imp 28459 89
imp 16418 28460
imp 28461 89
imp 23402 1570
imp 28463 89
imp 28462 28464
imp 28457 28465
= 563 309
imp 28467 89
all 28468
imp 28469 89
+ 2987 112
= 28471 309
imp 28472 89
imp 28470 28473
imp 28474 89
= 3990 309
imp 28476 89
imp 2986 28477
imp 28478 89
= 252 5
imp 3227 89
imp 28480 28481
imp 28482 89
imp 28479 28483
imp 28475 28484
all 28485
= 330 400
imp 28487 89
all 28488
imp 28489 89
+ 1785 17
= 28491 400
imp 28492 89
imp 28490 28493
imp 28494 89
= 12276 400
imp 28496 89
imp 1784 28497
imp 28498 89
imp 25239 1570
imp 28500 89
imp 28499 28501
imp 28495 28502
all 28503
all 28504
= 330 511
imp 28506 89
all 28507
imp 28508 89
= 27988 511
imp 28510 89
imp 28509 28511
imp 28512 89
= 4030 511
imp 28514 89
imp 4028 28515
imp 28516 89
imp 28517 1572
imp 28513 28518
all 28519
all 28520
all 28521
= 1553 1747
imp 28523 89
imp 1551 28524
imp 28525 89
= 1563 1747
imp 28527 89
imp 1561 28528
imp 28529 89
imp 28530 1572
imp 28526 28531
all 28532
all 28533
all 28534
all 28535
spec 1579 252 3917
spec 28536 127 28537
spec 28522 112 28538
spec 28505 5 28539
spec 28486 17 28540
spec 28466 1 28541
mp 28448 28542 3917
mp 2900 28543 3917
mp 23382 3917 3917
intro 28545
intro 28546
mp 28443 28544 28547
intro 28548
dne 28549
intro 28550
mp 2897 28551 28396
intro 28552
mp 1561 28553 28401
intro 28554
mp 2900 28555 3917
mp 23382 3917 28556
intro 28557
gen 28558
mp 2902 28442 28559
intro 28560
dne 28561
intro 28562
mp 1362 3917 3917
intro 28564
intro 28565
mp 1364 3917 28566
intro 28567
dne 28568
mp 1362 28563 28569
intro 28570
mp 1360 3917 3917
intro 28572
intro 28573
mp 1364 3917 28574
intro 28575
dne 28576
mp 1360 28571 28577
intro 28578
mp 1365 28579 3917
mp 37 3917 28580
intro 28581
gen 28582
mp 1367 28441 28583
intro 28584
dne 28585
mp 104 3917 28586
intro 28587
mp 2880 3917 3917
intro 28589
intro 28590
mp 2888 3917 28591
intro 28592
dne 28593
mp 505 28594 3917
subst 2101 1 0 28595 20280
mp 506 3917 3917
intro 28597
intro 28598
mp 1371 3917 28599
intro 28600
dne 28601
mp 505 28602 3917
subst 1569 0 1 28596 28603
mp 104 3917 28604
intro 28605
mp 1518 28588 28606
intro 28607
dne 28608
intro 28609
intro 28610
gen 28611
gen 28612
gen 28613
gen 28614
mp 2895 28421 28615
intro 28616
spec 2447 1 3917
imp 451 1569
imp 121 28619
spec 214 5 3917
spec 28620 51 28621
imp 303 89
imp 1253 89
imp 28624 1296
spec 490 51 3917
spec 28625 5 28626
= 2059 252
imp 28628 89
all 28629
imp 28630 89
spec 181 127 3917
+ 22463 1
= 28633 252
imp 28634 89
all 28635
imp 28636 89
= 2059 22463
imp 28638 89
all 28639
imp 28640 89
= 2301 21060
imp 28642 89
all 28643
imp 28644 89
+ 21060 1
= 28646 5
imp 28647 89
all 28648
imp 28649 89
imp 28650 16488
imp 28645 28651
= 2282 17
imp 28653 89
all 28654
imp 28655 89
imp 108 21237
imp 28656 28657
all 28658
* 17 216
spec 125 420 3917
spec 28659 28660 28661
spec 28652 127 28662
= 22845 1
+ 17 17
= 1 22463
= 22463 1
* 17 22778
* 112 22778
= 28669 1
* 17 51
+ 28671 28671
* 112 51
+ 28673 28673
= 28674 1
+ 17 28671
+ 112 28673
= 28677 113
spec 53 17 3917
refl 28676
law 28680
subst 28678 28671 17 28679 28681
+ 1 28673
= 28674 28683
refl 28672
law 28685
subst 28684 28671 17 28679 28686
subst 28675 28676 28665 28682 28687
* 112 304
+ 28673 882
= 28689 28690
* 127 8
* 127 1
+ 1562 28693
= 28692 28694
all 28695
spec 74 17 3917
spec 28696 51 28697
spec 28691 51 28698
subst 28670 28672 28665 28688 28699
= 22463 882
refl 28660
law 28702
subst 28701 216 22778 22827 28703
subst 28667 28668 28665 28700 28704
subst 28666 28660 28665 28705 28703
* 22778 112
= 28707 1
+ 19799 19799
= 28709 1
+ 112 19799
= 28711 113
spec 56 17 3917
refl 22786
law 28714
subst 28712 1874 17 28713 28715
+ 1 19799
= 28709 28717
refl 22783
law 28719
subst 28718 1874 17 28713 28720
subst 28710 22786 28665 28716 28721
spec 22800 17 22807
subst 28708 22783 28665 28722 28723
= 22845 798
refl 21418
law 28726
subst 28725 216 22778 22827 28727
subst 28664 22780 28665 28724 28728
subst 28664 28665 28660 28706 28729
= 1 22845
subst 28731 21418 28665 28729 28727
subst 28667 28665 21418 28732 28705
= 169 2952
imp 28734 89
all 28735
imp 28736 89
imp 28737 1741
all 28738
all 28739
s 21031
+ 28741 1
s 748
* 28743 5
s 28744
= 28742 28745
imp 28746 89
all 28747
imp 28748 89
* 1 28745
+ 28750 21031
= 17 28751
imp 28752 89
all 28753
imp 28754 89
imp 28755 89
imp 28749 28756
imp 28757 89
imp 28758 89
imp 28740 28759
imp 28760 89
imp 28761 89
imp 232 28762
imp 28763 89
imp 28764 89
all 28765
imp 28766 89
imp 28767 89
all 28768
imp 28769 89
= 563 420
imp 28771 89
all 28772
imp 28773 89
imp 2792 1463
= 330 16384
imp 28776 89
all 28777
imp 28778 89
+ 16389 112
= 17 28780
imp 28781 89
all 28782
imp 28783 89
imp 28784 89
imp 28779 28785
imp 28786 89
imp 28787 89
imp 16382 28788
imp 28789 89
imp 28790 89
imp 232 28791
imp 28792 89
imp 28793 89
all 28794
imp 28795 89
imp 28796 89
all 28797
imp 28798 89
imp 28799 25023
imp 28800 89
imp 28801 89
all 28802
imp 28803 89
imp 2982 28804
imp 2797 28805
imp 28806 89
imp 2978 28807
imp 28808 89
imp 28809 89
imp 28775 28810
imp 28811 89
= 2059 531
imp 28813 89
all 28814
imp 28815 89
= 169 1745
imp 28817 89
all 28818
imp 28819 89
imp 28820 1741
all 28821
all 28822
s 2281
* 28824 5
s 28825
= 330 28826
imp 28827 89
all 28828
imp 28829 89
* 1 28826
+ 28831 112
= 17 28832
imp 28833 89
all 28834
imp 28835 89
imp 28836 89
imp 28830 28837
imp 28838 89
imp 28839 89
imp 28823 28840
imp 28841 89
imp 28842 89
imp 232 28843
imp 28844 89
imp 28845 89
all 28846
imp 28847 89
imp 28848 89
all 28849
imp 28850 89
imp 28851 16488
imp 28816 28852
imp 28812 28853
imp 2797 28854
imp 2792 1441
= 330 3008
imp 28857 89
all 28858
imp 28859 89
+ 3013 112
= 17 28861
imp 28862 89
all 28863
imp 28864 89
imp 28865 89
imp 28860 28866
imp 28867 89
imp 28868 89
imp 3006 28869
imp 28870 89
imp 28871 89
imp 232 28872
imp 28873 89
imp 28874 89
all 28875
imp 28876 89
imp 28877 89
all 28878
imp 28879 89
= 2953 1726
imp 28881 89
all 28882
imp 28883 89
imp 28884 89
imp 20570 28885
imp 28886 89
imp 28887 89
imp 28880 28888
imp 28889 89
imp 28890 89
all 28891
imp 28892 89
imp 1780 28893
imp 2797 28894
imp 28895 89
imp 1776 28896
imp 28897 89
imp 28898 89
imp 28856 28899
imp 28900 89
imp 2811 21237
imp 23546 28902
imp 28901 28903
imp 2797 28904
all 28905
= 8 511
imp 28907 89
all 28908
imp 28909 89
= 1746 1726
imp 28911 89
all 28912
imp 28913 89
imp 28914 89
imp 28910 28915
imp 28916 89
imp 28917 89
imp 11340 28918
imp 28919 89
imp 28920 89
all 28921
imp 28922 89
imp 4024 28923
imp 2797 28924
imp 28925 89
imp 17690 28926
imp 28927 89
imp 28928 89
imp 11328 28929
imp 28930 89
= 2953 5
imp 28932 89
all 28933
imp 28934 89
imp 2811 28935
imp 2680 28936
imp 28931 28937
imp 2797 28938
all 28939
all 28940
spec 11403 127 11404
spec 28941 112 28942
spec 28906 329 28943
spec 28855 28660 28944
mp 2797 28945 11409
mp 25015 28946 3917
spec 92 329 3917
mp 28774 28947 28948
= 22465 28826
imp 28950 89
all 28951
imp 28952 89
+ 28831 22463
= 17 28954
imp 28955 89
all 28956
imp 28957 89
imp 28958 89
imp 28953 28959
imp 28960 89
imp 28961 89
imp 28823 28962
imp 28963 89
imp 28964 89
imp 232 28965
imp 28966 89
imp 28967 89
all 28968
imp 28969 89
imp 28970 89
all 28971
imp 28972 89
imp 16484 28973
spec 22519 112 22520
spec 28974 17 28975
mp 2859 28976 3917
mp 28770 28949 28977
subst 16488 28660 21418 28733 28978
subst 16488 21418 28660 28730 28979
mp 28641 28663 28980
imp 303 28637
imp 28637 303
imp 28983 89
imp 28982 28984
all 16548
imp 28986 89
imp 451 28987
imp 28987 451
imp 28989 89
imp 28988 28990
imp 28991 89
imp 3496 28992
imp 945 28993
all 16563
imp 28995 89
imp 204 28996
imp 28996 204
imp 28998 89
imp 28997 28999
imp 29000 89
imp 16431 29001
imp 2593 29002
all 29003
all 16577
imp 29005 89
imp 204 29006
imp 29006 204
imp 29008 89
imp 29007 29009
imp 29010 89
imp 3299 29011
imp 499 29012
all 29013
all 29014
spec 2765 127 3917
spec 29015 17 29016
spec 29004 5 29017
spec 28994 216 29018
imp 16484 308
spec 21180 112 21182
spec 29020 17 29021
mp 2859 29022 3917
mp 499 29019 29023
mp 2870 29024 3917
mp 28982 3917 3917
intro 29026
intro 29027
mp 28985 29025 29028
intro 29029
dne 29030
mp 303 29031 3917
mp 28637 28981 29032
mp 28631 28632 29033
intro 29034
mp 28623 28627 29035
mp 296 28622 29036
+ 28673 1
= 29038 252
imp 29039 89
all 29040
imp 29041 89
imp 387 29042
imp 29042 387
imp 29044 89
imp 29043 29045
spec 28994 51 29018
mp 499 29047 29023
mp 2870 29048 3917
mp 29044 3917 3917
intro 29050
intro 29051
mp 29046 29049 29052
intro 29053
dne 29054
= 113 252
imp 29056 89
all 29057
imp 29058 89
= 29038 112
imp 29060 89
all 29061
imp 29062 89
* 127 51
+ 29064 1
= 29065 127
imp 29066 89
all 29067
imp 29068 89
= 29065 5
imp 29070 89
all 29071
imp 29072 89
imp 1117 29073
imp 29069 29074
+ 28038 1
= 29076 17
imp 29077 89
all 29078
imp 29079 89
= 29076 5
imp 29081 89
all 29082
imp 29083 89
imp 108 29084
imp 29080 29085
all 29086
spec 125 28671 3917
spec 29087 17 29088
spec 29075 127 29089
= 28671 17
= 28673 1
imp 29092 29073
spec 110 28671 3917
spec 29093 17 29094
mp 29091 29095 28679
mp 29063 29090 29096
= 1435 252
imp 29098 89
all 29099
imp 29100 89
= 128 395
imp 29102 89
all 29103
imp 29104 89
imp 18167 1117
imp 29105 29106
= 1435 17
imp 29108 89
all 29109
imp 29110 89
imp 108 23655
imp 29111 29112
all 29113
spec 125 17 3917
spec 29114 127 29115
spec 29107 127 29116
imp 16484 20372
imp 29101 29118
imp 28812 29119
imp 2982 29120
= 25 395
imp 29122 89
all 29123
imp 29124 89
imp 2811 20458
imp 29125 29126
imp 28901 29127
imp 1780 29128
all 29129
imp 2811 20570
imp 956 29131
imp 28931 29132
imp 4024 29133
all 29134
all 29135
imp 2811 562
imp 956 29137
imp 11396 29138
imp 945 29139
all 29140
all 29141
all 29142
spec 2787 216 3917
spec 29143 127 29144
spec 29136 112 29145
spec 29130 112 29146
spec 29121 17 29147
mp 2593 29148 20393
mp 25015 29149 3917
mp 23651 29150 23701
mp 2859 29151 3917
mp 29059 29117 29152
= 127 127
imp 10545 18167
spec 110 127 3917
spec 29155 127 29156
mp 29154 29157 20410
mp 29101 29153 29158
mp 29059 29097 29159
mp 29042 29055 29160
mp 387 29037 29161
subst 16532 5 51 29162 3917
mp 2446 28618 29163
intro 29164
intro 29165
intro 29166
gen 29167
gen 29168
gen 29169
intro 29170
intro 29171
gen 29172
gen 29173
mp 2879 28617 29174
intro 29175
imp 1439 89
= 217 395
imp 29178 89
all 29179
imp 29180 89
imp 1434 1442
* 5 2203
s 29183
+ 29184 1
= 29185 258
imp 29186 89
all 29187
imp 29188 89
+ 263 29183
= 127 29190
imp 29191 89
all 29192
imp 29193 89
imp 29194 89
imp 29189 29195
imp 29196 89
imp 251 29197
imp 3455 29198
all 29199
all 29200
imp 29201 16473
imp 29202 89
imp 29203 89
imp 232 29204
imp 29205 89
imp 29206 89
all 29207
imp 29208 89
imp 29209 89
all 29210
imp 29211 89
= 2301 310
imp 29213 89
all 29214
imp 29215 89
imp 29216 89
imp 20372 29217
imp 29218 89
imp 29219 89
imp 29212 29220
imp 29221 89
imp 29222 89
all 29223
imp 29224 89
imp 2593 29225
imp 29181 29226
imp 29227 89
imp 24556 29228
imp 29229 89
imp 29230 89
imp 29182 29231
imp 29232 89
= 113 127
imp 29234 89
all 29235
imp 29236 89
imp 510 2624
all 29238
all 29239
imp 29240 547
imp 29241 89
imp 29242 89
imp 232 29243
imp 29244 89
imp 29245 89
all 29246
imp 29247 89
imp 29248 89
all 29249
imp 29250 89
imp 29251 2655
imp 29237 29252
imp 29233 29253
imp 2593 29254
imp 29181 29255
= 217 309
imp 29257 89
all 29258
imp 29259 89
imp 1429 1463
* 5 1721
s 29262
+ 29263 1
= 29264 258
imp 29265 89
all 29266
imp 29267 89
+ 263 29262
= 127 29269
imp 29270 89
all 29271
imp 29272 89
imp 29273 89
imp 29268 29274
imp 29275 89
imp 251 29276
imp 16379 29277
all 29278
all 29279
imp 29280 28788
imp 29281 89
imp 29282 89
imp 232 29283
imp 29284 89
imp 29285 89
all 29286
imp 29287 89
imp 29288 89
all 29289
imp 29290 89
= 2282 401
imp 29292 89
all 29293
imp 29294 89
imp 29295 89
imp 20458 29296
imp 29297 89
imp 29298 89
imp 29291 29299
imp 29300 89
imp 29301 89
all 29302
imp 29303 89
imp 2982 29304
imp 29260 29305
imp 29306 89
imp 2978 29307
imp 29308 89
imp 29309 89
imp 29261 29310
imp 29311 89
= 25 252
imp 29313 89
all 29314
imp 29315 89
imp 399 29198
all 29317
all 29318
imp 29319 436
imp 29320 89
imp 29321 89
imp 232 29322
imp 29323 89
imp 29324 89
all 29325
imp 29326 89
imp 29327 89
all 29328
imp 29329 89
imp 29330 20372
imp 29316 29331
imp 29312 29332
imp 2982 29333
imp 29260 29334
all 29335
= 217 400
imp 29337 89
all 29338
imp 29339 89
imp 17672 505
imp 1440 505
* 5 2161
s 29343
+ 29344 1
= 29345 258
imp 29346 89
all 29347
imp 29348 89
+ 263 29343
= 127 29350
imp 29351 89
all 29352
imp 29353 89
imp 29354 89
imp 29349 29355
imp 29356 89
imp 251 29357
imp 2551 29358
all 29359
all 29360
imp 29361 2640
imp 29362 89
imp 29363 89
imp 232 29364
imp 29365 89
imp 29366 89
all 29367
imp 29368 89
imp 29369 89
all 29370
imp 29371 89
= 2953 512
imp 29373 89
all 29374
imp 29375 89
imp 29376 89
imp 20570 29377
imp 29378 89
imp 29379 89
imp 29372 29380
imp 29381 89
imp 29382 89
all 29383
imp 29384 89
imp 1780 29385
imp 29340 29386
imp 29387 89
imp 29342 29388
imp 29389 89
imp 29390 89
imp 29341 29391
imp 29392 89
imp 399 29277
all 29394
all 29395
imp 29396 436
imp 29397 89
imp 29398 89
imp 232 29399
imp 29400 89
imp 29401 89
all 29402
imp 29403 89
imp 29404 89
all 29405
imp 29406 89
imp 29407 20458
imp 956 29408
imp 29393 29409
imp 1780 29410
imp 29340 29411
all 29412
all 29413
= 217 511
imp 29415 89
all 29416
imp 29417 89
imp 17741 505
* 5 2159
s 29420
+ 29421 1
= 29422 258
imp 29423 89
all 29424
imp 29425 89
+ 263 29420
= 127 29427
imp 29428 89
all 29429
imp 29430 89
imp 29431 89
imp 29426 29432
imp 29433 89
imp 251 29434
imp 2551 29435
all 29436
all 29437
imp 29438 2640
imp 29439 89
imp 29440 89
imp 232 29441
imp 29442 89
imp 29443 89
all 29444
imp 29445 89
imp 29446 89
all 29447
imp 29448 89
= 2059 2609
imp 29450 89
all 29451
imp 29452 89
imp 29453 89
imp 2655 29454
imp 29455 89
imp 29456 89
imp 29449 29457
imp 29458 89
imp 29459 89
all 29460
imp 29461 89
imp 945 29462
imp 29418 29463
imp 29464 89
imp 2608 29465
imp 29466 89
imp 29467 89
imp 29419 29468
imp 29469 89
imp 399 29358
all 29471
all 29472
imp 29473 436
imp 29474 89
imp 29475 89
imp 232 29476
imp 29477 89
imp 29478 89
all 29479
imp 29480 89
imp 29481 89
all 29482
imp 29483 89
imp 29484 562
imp 956 29485
imp 29470 29486
imp 945 29487
imp 29418 29488
all 29489
all 29490
all 29491
spec 2775 127 3917
spec 29492 112 29493
spec 29414 17 29494
spec 29336 5 29495
spec 29256 1 29496
imp 18167 89
imp 29498 16418
spec 486 127 3917
spec 29499 51 29500
mp 29177 29501 3917
mp 2606 29497 29502
mp 945 29503 3917
mp 2676 29504 3917
mp 956 29505 3917
mp 2500 29506 3917
mp 562 3917 29507
intro 29508
imp 236 527
all 29510
all 29511
imp 29512 343
imp 29513 89
imp 29514 89
imp 232 29515
imp 29516 89
imp 29517 89
all 29518
imp 29519 89
imp 29520 89
all 29521
imp 29522 89
imp 236 2624
all 29524
all 29525
imp 29526 343
imp 29527 89
imp 29528 89
imp 232 29529
imp 29530 89
imp 29531 89
all 29532
imp 29533 89
imp 29534 89
all 29535
imp 29536 89
imp 29537 721
spec 723 127 3917
spec 29538 1 29539
imp 1069 2624
all 29541
all 29542
* 329 5
s 29544
= 563 29545
imp 29546 89
all 29547
imp 29548 89
* 1 29545
+ 29550 127
= 17 29551
imp 29552 89
all 29553
imp 29554 89
imp 29555 89
imp 29549 29556
imp 29557 89
imp 29558 89
imp 29543 29559
imp 29560 89
imp 29561 89
imp 232 29562
imp 29563 89
imp 29564 89
all 29565
imp 29566 89
imp 29567 89
all 29568
imp 29569 89
= 25 0
imp 29571 89
all 29572
imp 29573 89
spec 2777 5 3917
imp 1434 191
imp 29330 29220
imp 29577 89
imp 29578 89
all 29579
imp 29580 89
imp 2593 29581
imp 29181 29582
imp 29583 89
imp 1501 29584
imp 29585 89
imp 29586 89
imp 29576 29587
imp 29588 89
imp 29589 191
imp 1434 29590
imp 1429 191
= 330 401
imp 29593 89
all 29594
imp 29595 89
imp 29596 89
imp 451 29597
imp 29598 89
imp 29599 89
imp 29407 29600
imp 29601 89
imp 29602 89
all 29603
imp 29604 89
imp 387 29605
imp 29260 29606
imp 29607 89
imp 394 29608
imp 29609 89
imp 29610 89
imp 29592 29611
imp 29612 89
imp 29613 191
imp 1429 29614
all 29615
spec 2782 127 3917
spec 29616 112 29617
spec 29591 17 29618
mp 1439 29619 3917
mp 2676 29620 3917
subst 121 17 0 29621 3917
mp 29574 29575 29622
subst 29570 5 0 29623 3917
mp 29523 29540 29624
subst 2101 1 51 29625 20280
subst 2655 51 1 29626 3917
mp 562 3917 29627
intro 29628
mp 29177 29509 29629
intro 29630
dne 29631
intro 29632
intro 29633
intro 29634
intro 29635
gen 29636
gen 29637
gen 29638
gen 29639
gen 29640
mp 2788 29176 29641
intro 29642
mp 392 3917 3917
intro 29644
intro 29645
mp 472 3917 29646
intro 29647
dne 29648
mp 391 29649 3917
intro 29650
intro 29651
gen 29652
gen 29653
gen 29654
mp 2783 29643 29655
intro 29656
spec 214 1 3917
spec 213 0 29658
mp 1306 29659 3917
mp 97 29660 22709
intro 29661
gen 29662
mp 2778 29657 29663
intro 29664
imp 29589 29581
imp 2593 29666
imp 29181 29667
imp 29613 29605
imp 387 29669
imp 29260 29670
all 29671
spec 478 127 3917
spec 29672 112 29673
spec 29668 17 29674
mp 2606 29675 3917
mp 945 29676 3917
mp 2676 29677 3917
= 128 17
imp 29679 89
all 29680
imp 29681 89
imp 108 1117
imp 29682 29683
all 29684
spec 125 5 3917
spec 29685 1 29686
spec 123 127 29687
imp 29240 2469
imp 29689 89
imp 29690 89
imp 232 29691
imp 29692 89
imp 29693 89
all 29694
imp 29695 89
imp 29696 89
all 29697
imp 29698 89
= 128 252
imp 29700 89
all 29701
imp 29702 89
imp 2551 29198
all 29704
all 29705
imp 29706 2848
imp 29707 89
imp 29708 89
imp 232 29709
imp 29710 89
imp 29711 89
all 29712
imp 29713 89
imp 29714 89
all 29715
imp 29716 89
imp 29212 121
imp 29717 29718
imp 29703 29719
imp 1780 29720
= 1435 395
imp 29722 89
all 29723
imp 29724 89
imp 3455 29277
all 29726
all 29727
= 563 3460
imp 29729 89
all 29730
imp 29731 89
+ 3465 127
= 17 29733
imp 29734 89
all 29735
imp 29736 89
imp 29737 89
imp 29732 29738
imp 29739 89
imp 29740 89
imp 29728 29741
imp 29742 89
imp 29743 89
imp 232 29744
imp 29745 89
imp 29746 89
all 29747
imp 29748 89
imp 29749 89
all 29750
imp 29751 89
imp 29291 108
imp 29752 29753
imp 29725 29754
imp 4024 29755
all 29756
= 1430 112
imp 29758 89
all 29759
imp 29760 89
imp 16379 29358
all 29762
all 29763
= 563 16384
imp 29765 89
all 29766
imp 29767 89
+ 16389 127
= 17 29769
imp 29770 89
all 29771
imp 29772 89
imp 29773 89
imp 29768 29774
imp 29775 89
imp 29776 89
imp 29764 29777
imp 29778 89
imp 29779 89
imp 232 29780
imp 29781 89
imp 29782 89
all 29783
imp 29784 89
imp 29785 89
all 29786
imp 29787 89
imp 510 29358
all 29789
all 29790
imp 29791 547
imp 29792 89
imp 29793 89
imp 232 29794
imp 29795 89
imp 29796 89
all 29797
imp 29798 89
imp 29799 89
all 29800
imp 29801 89
imp 29802 108
imp 29788 29803
imp 29761 29804
imp 12297 29805
all 29806
all 29807
imp 29438 2570
imp 29809 89
imp 29810 89
imp 232 29811
imp 29812 89
imp 29813 89
all 29814
imp 29815 89
imp 29816 89
all 29817
imp 29818 89
imp 510 29435
all 29820
all 29821
imp 29822 547
imp 29823 89
imp 29824 89
imp 232 29825
imp 29826 89
imp 29827 89
all 29828
imp 29829 89
imp 29830 89
all 29831
imp 29832 89
imp 29833 108
imp 29819 29834
imp 132 29835
imp 4064 29836
all 29837
all 29838
all 29839
spec 2601 252 3917
spec 29840 17 29841
spec 29808 112 29842
spec 29757 5 29843
spec 29721 1 29844
imp 1253 308
imp 1622 29846
imp 108 308
imp 387 29848
all 29849
spec 125 51 3917
spec 29850 216 29851
spec 29847 252 29852
spec 102 51 3917
mp 1622 29853 29854
mp 29181 29855 3917
mp 2982 29845 29856
mp 29237 29857 3917
mp 29699 29858 3917
mp 2651 29859 3917
mp 108 29688 29860
mp 2655 29861 3917
intro 29862
mp 2659 3917 3917
intro 29864
intro 29865
mp 2661 3917 29866
intro 29867
dne 29868
mp 2659 29863 29869
intro 29870
mp 2655 3917 3917
intro 29872
intro 29873
mp 2661 3917 29874
intro 29875
dne 29876
mp 2655 29871 29877
intro 29878
mp 2662 3917 3917
intro 29880
intro 29881
mp 2664 3917 29882
intro 29883
dne 29884
mp 2662 29879 29885
intro 29886
mp 2651 3917 3917
intro 29888
intro 29889
mp 2664 3917 29890
intro 29891
dne 29892
mp 2651 29887 29893
intro 29894
mp 2665 29895 3917
mp 29316 3917 29896
intro 29897
gen 29898
mp 2667 29678 29899
intro 29900
dne 29901
intro 29902
intro 29903
intro 29904
intro 29905
intro 29906
gen 29907
gen 29908
gen 29909
gen 29910
gen 29911
mp 2776 29665 29912
intro 29913
all 1363
imp 29915 89
= 2751 934
imp 29917 89
all 29918
imp 29919 89
= 147 1552
imp 29921 89
all 29922
imp 29923 89
= 3034 5
imp 29925 89
all 29926
imp 29927 89
= 147 5
imp 29929 89
all 29930
imp 29931 89
imp 29928 29932
imp 29924 29933
= 28458 17
imp 29935 89
all 29936
imp 29937 89
= 28458 5
imp 29939 89
all 29940
imp 29941 89
imp 108 29942
imp 29938 29943
all 29944
spec 125 70 3917
spec 29945 69 29946
spec 29934 112 29947
= 113 112
imp 29949 89
all 29950
imp 29951 89
= 147 1562
imp 29953 89
all 29954
imp 29955 89
imp 108 29956
imp 23651 29957
= 16420 16560
imp 29959 89
all 29960
imp 29961 89
imp 108 29962
imp 29101 29963
all 29964
= 12263 148
imp 29966 89
all 29967
imp 29968 89
imp 108 29969
imp 29761 29970
all 29971
all 29972
spec 157 17 3917
spec 29973 17 29974
spec 29965 1 29975
spec 29958 5 29976
spec 92 17 3917
mp 29952 29977 29978
mp 204 29979 3917
mp 29920 29948 29980
imp 1567 89
all 29982
imp 29983 89
imp 945 29984
imp 29985 89
imp 3958 29986
imp 29987 89
all 1565
imp 29989 89
imp 29988 29990
all 20986
imp 29992 89
imp 20995 29993
all 29994
spec 2727 112 3917
spec 29995 17 29996
spec 29991 5 29997
mp 1372 29998 3917
mp 29916 29981 29999
intro 30000
mp 2756 3917 30001
= 563 127
imp 30003 89
all 30004
imp 30005 89
spec 181 112 3917
= 563 148
imp 30008 89
all 30009
imp 30010 89
= 2059 146
imp 30012 89
all 30013
imp 30014 89
imp 29932 23540
imp 30015 30016
spec 23549 70 23550
spec 30017 112 30018
* 112 168
+ 30020 1
= 30021 148
imp 30022 89
all 30023
imp 30024 89
= 563 30020
imp 30026 89
all 30027
imp 30028 89
* 127 329
= 2059 30030
imp 30031 89
all 30032
imp 30033 89
+ 30030 1
= 30035 5
imp 30036 89
all 30037
imp 30038 89
imp 30039 23540
imp 30034 30040
spec 23549 2741 23550
spec 30041 70 30042
* 127 6
= 2059 30044
imp 30045 89
all 30046
imp 30047 89
imp 29988 30048
imp 945 30049
= 2301 2741
imp 30051 89
all 30052
imp 30053 89
imp 20995 30054
imp 387 30055
all 30056
spec 2749 112 3917
spec 30057 17 30058
spec 30050 5 30059
mp 499 30060 3917
mp 1372 30061 3917
mp 30029 30043 30062
= 30035 1562
imp 30064 89
all 30065
imp 30066 89
imp 3839 30067
imp 23651 30068
spec 29965 6 29975
spec 30069 1 30070
mp 29952 30071 29978
imp 204 89
spec 486 1 3917
spec 485 5 30074
mp 30073 30075 3917
mp 186 30072 30076
mp 30025 30063 30077
mp 30011 30019 30078
mp 2755 30079 3917
mp 30006 30007 30080
intro 30081
dne 30082
intro 30083
mp 2757 30002 30084
intro 30085
intro 30086
intro 30087
gen 30088
gen 30089
gen 30090
gen 30091
mp 2766 29914 30092
intro 30093
mp 1378 3917 3917
intro 30095
intro 30096
mp 1380 3917 30097
intro 30098
dne 30099
mp 387 30100 3917
+ 5 934
s 30102
+ 30103 1
= 30104 30020
imp 30105 89
all 30106
imp 30107 89
= 563 30103
imp 30109 89
all 30110
imp 30111 89
+ 17 1552
s 30113
= 2059 30114
imp 30115 89
all 30116
imp 30117 89
+ 30114 1
= 30119 5
imp 30120 89
all 30121
imp 30122 89
imp 30123 23540
imp 30118 30124
+ 1 69
s 30126
spec 23549 30127 23550
spec 30125 2741 30128
= 329 30127
spec 23580 30127 23581
= 420 193
= 1020 1
+ 1 1307
= 1 30102
= 30102 8
= 882 798
spec 66 17 3917
spec 30137 5 30138
refl 30126
law 30140
subst 30136 69 1307 30139 30141
subst 30135 30126 30134 30142 30141
+ 1307 1
+ 1 27041
= 27042 30145
spec 15 1307 3917
spec 30146 1 30147
= 1020 13
refl 1343
law 30150
subst 30149 69 1307 30139 30151
subst 30133 30144 30134 30148 30152
subst 30133 30134 30126 30143 30153
= 1 1020
subst 30155 1343 112 3917 30151
subst 20408 1343 30126 30154 30156
refl 329
law 30158
subst 30132 112 30126 30157 30159
mp 30130 30131 30160
mp 30112 30129 30161
+ 112 934
+ 30163 1
= 30164 30020
imp 30165 89
all 30166
imp 30167 89
= 30104 30163
imp 30169 89
all 30170
imp 30171 89
+ 127 1552
= 30119 30173
imp 30174 89
all 30175
imp 30176 89
+ 30173 1
= 30178 5
imp 30179 89
all 30180
imp 30181 89
imp 30182 30123
imp 30177 30183
+ 112 2925
s 30185
+ 30186 1
= 30187 17
imp 30188 89
all 30189
imp 30190 89
= 30187 5
imp 30192 89
all 30193
imp 30194 89
imp 108 30195
imp 30191 30196
all 30197
+ 17 69
spec 125 30127 3917
spec 30198 30199 30200
spec 30184 2741 30201
= 1361 934
imp 30203 89
all 30204
imp 30205 89
= 169 127
imp 30207 89
all 30208
imp 30209 89
+ 127 5
= 30119 30211
imp 30212 89
all 30213
imp 30214 89
imp 29928 30215
imp 30210 30216
+ 112 17
s 30218
+ 30219 1
= 30220 1037
imp 30221 89
all 30222
imp 30223 89
imp 108 30224
imp 1551 30225
all 30226
spec 2739 1 3917
spec 2738 17 30228
spec 30227 69 30229
spec 30217 69 30230
mp 1000 30231 3917
spec 92 69 3917
mp 30206 30232 30233
mp 30172 30202 30234
= 30199 2741
= 30163 1
imp 30237 30182
spec 110 30199 3917
spec 30238 2741 30239
+ 1307 17
= 1 30020
= 30020 1
* 17 22801
+ 51 17
* 112 30245
= 30246 1
+ 17 1307
+ 1 112
= 113 30249
spec 15 17 3917
spec 30250 1307 30251
+ 28671 69
+ 28673 934
= 30254 1
= 30163 113
refl 30199
law 30257
subst 30256 69 1307 30139 30258
+ 1 934
= 30254 30260
refl 30253
law 30262
subst 30261 28671 17 28679 30263
subst 30255 30199 30248 30259 30264
spec 28691 5 28698
subst 30247 30253 30248 30265 30266
subst 30247 30248 30241 30252 30267
= 30020 882
refl 2741
law 30270
subst 30269 6 22801 27860 30271
subst 30243 30244 30241 30268 30272
subst 30242 2741 30241 30273 30271
subst 30237 30248 30241 30252 30259
subst 30237 30241 2741 30274 30275
mp 30236 30240 30276
mp 30168 30235 30277
mp 30108 30162 30278
intro 30279
mp 1344 3917 3917
intro 30281
intro 30282
mp 1346 3917 30283
intro 30284
dne 30285
mp 1344 30280 30286
intro 30287
mp 1000 3917 3917
intro 30289
intro 30290
mp 1346 3917 30291
intro 30292
dne 30293
mp 1000 30288 30294
intro 30295
mp 1347 30296 3917
mp 30029 3917 30297
intro 30298
gen 30299
mp 1349 30101 30300
intro 30301
dne 30302
intro 30303
intro 30304
gen 30305
gen 30306
gen 30307
mp 2750 30094 30308
intro 30309
+ 420 17
+ 30311 1
= 30312 135
imp 30313 89
all 30314
imp 30315 89
= 2730 30311
imp 30317 89
all 30318
imp 30319 89
+ 252 112
s 30321
+ 30322 1
+ 531 112
= 30323 30324
imp 30325 89
all 30326
imp 30327 89
+ 30324 1
= 30329 5
imp 30330 89
all 30331
imp 30332 89
= 30323 5
imp 30334 89
all 30335
imp 30336 89
imp 30333 30337
imp 30328 30338
+ 2513 1
= 30340 17
imp 30341 89
all 30342
imp 30343 89
= 30340 5
imp 30345 89
all 30346
imp 30347 89
imp 108 30348
imp 30344 30349
all 30350
+ 329 5
s 135
spec 125 30353 3917
spec 30351 30352 30354
spec 30339 25 30355
= 30353 30352
= 2729 1
imp 30358 30337
spec 110 30353 3917
spec 30359 30352 30360
= 1 30311
s 128
= 563 30363
spec 11 112 3917
spec 30364 5 30365
refl 30352
law 30367
subst 30362 30352 30353 30366 30368
mp 30357 30361 30369
mp 30320 30356 30370
= 30329 30211
imp 30372 89
all 30373
imp 30374 89
imp 121 30375
imp 21004 30376
+ 748 17
+ 30378 1
= 30379 1037
imp 30380 89
all 30381
imp 30382 89
imp 108 30383
imp 21008 30384
all 30385
= 2282 112
imp 30387 89
all 30388
imp 30389 89
+ 2281 17
+ 30391 1
= 30392 135
imp 30393 89
all 30394
imp 30395 89
imp 108 30396
imp 30390 30397
all 30398
all 30399
spec 144 329 3917
spec 30400 17 30401
spec 30386 5 30402
spec 30377 1 30403
mp 840 30404 3917
mp 108 30405 3917
mp 30316 30371 30406
intro 30407
intro 30408
gen 30409
gen 30410
gen 30411
gen 30412
mp 2740 30310 30413
intro 30414
imp 1400 89
all 30416
imp 393 5392
= 1408 252
imp 30419 89
all 30420
imp 30421 89
imp 30422 89
imp 292 30423
imp 30424 89
imp 387 30425
imp 30426 89
imp 30418 30427
imp 30428 89
imp 30429 89
all 30430
imp 30431 89
spec 1423 17 3917
spec 30432 5 30433
spec 1363 1 3917
imp 1442 5392
+ 28693 5
= 30437 252
imp 30438 89
all 30439
imp 30440 89
imp 30441 89
imp 1360 30442
imp 30443 89
imp 945 30444
imp 30445 89
imp 30436 30446
imp 30447 89
imp 30448 1362
imp 3045 30449
= 16420 395
imp 30451 89
imp 16418 30452
imp 30453 89
imp 30454 89
all 30455
imp 30456 89
imp 2593 30457
imp 30458 89
imp 16414 30459
imp 30460 89
imp 1463 1679
= 27669 395
imp 30463 89
all 30464
imp 30465 89
imp 30466 89
imp 1561 30467
imp 30468 89
imp 2593 30469
imp 30470 89
imp 30462 30471
imp 30472 89
imp 30473 1564
imp 30461 30474
all 30475
spec 21474 17 21475
spec 30476 5 30477
spec 30450 1 30478
mp 1372 30479 3917
mp 1400 30480 3917
mp 1344 30435 30481
intro 30482
mp 29916 3917 30483
intro 30484
gen 30485
mp 30417 30434 30486
intro 30487
dne 30488
intro 30489
gen 30490
gen 30491
gen 30492
mp 2728 30415 30493
intro 30494
imp 30448 1365
imp 3045 30496
imp 945 30497
imp 30473 1567
imp 30461 30499
imp 2593 30500
all 30501
imp 21470 20988
imp 21458 30503
imp 499 30504
all 30505
all 30506
spec 2715 112 3917
spec 30507 17 30508
spec 30502 5 30509
spec 30498 1 30510
mp 499 30511 28440
mp 1372 30512 3917
mp 1400 30513 3917
mp 1346 30514 30283
intro 30515
dne 30516
mp 1344 3917 30517
intro 30518
mp 1388 3917 3917
intro 30520
intro 30521
mp 1399 3917 30522
intro 30523
dne 30524
mp 505 30525 3917
spec 3 1 3917
= 934 1
* 0 5
spec 49 5 3917
= 934 22810
refl 69
law 30532
subst 30531 17 0 3917 30533
subst 30528 30529 0 30530 30534
subst 30149 69 0 30535 30151
subst 30133 2 1 30527 30536
subst 30133 1 112 30526 30537
mp 1344 3917 30538
intro 30539
mp 1518 30519 30540
intro 30541
dne 30542
intro 30543
intro 30544
gen 30545
gen 30546
gen 30547
gen 30548
mp 2722 30495 30549
intro 30550
mp 499 28427 3917
= 1020 127
imp 30553 89
imp 30210 30554
imp 30555 89
+ 28693 17
= 30557 252
imp 30558 89
all 30559
imp 30560 89
imp 30561 89
imp 30210 30562
imp 30563 89
imp 1551 30559
imp 30565 89
= 24557 395
imp 30567 89
imp 16418 30568
imp 30569 89
imp 3497 89
imp 3227 30571
imp 12291 1570
imp 30573 89
imp 27410 30574
imp 28457 30575
spec 28486 1 28540
spec 30576 17 30577
mp 28448 30578 3917
mp 30566 30579 3917
mp 3497 3917 3917
intro 30581
intro 30582
mp 30572 30580 30583
intro 30584
dne 30585
subst 30570 5 17 30586 3917
intro 30587
mp 1551 3917 3917
mp 30558 30589 3917
intro 30590
mp 30566 30588 30591
mp 1557 3917 30592
intro 30593
gen 30594
mp 30560 3917 30595
intro 30596
dne 30597
intro 30598
mp 30561 3917 3917
intro 30600
intro 30601
mp 30563 3917 30602
intro 30603
dne 30604
mp 30561 30599 30605
intro 30606
mp 30210 3917 3917
intro 30608
intro 30609
mp 30563 3917 30610
intro 30611
dne 30612
mp 30210 30607 30613
intro 30614
imp 1442 1842
imp 945 30564
imp 30617 89
imp 30616 30618
mp 30617 3917 3917
intro 30620
intro 30621
mp 30619 3917 30622
intro 30623
dne 30624
mp 945 30625 3917
mp 30564 30615 30626
intro 30627
mp 1362 30628 28569
intro 30629
mp 1360 30630 28577
intro 30631
mp 1365 30632 3917
mp 30556 3917 30633
intro 30634
gen 30635
mp 1367 30552 30636
intro 30637
dne 30638
intro 30639
intro 30640
intro 30641
gen 30642
gen 30643
gen 30644
gen 30645
mp 2716 30551 30646
intro 30647
imp 562 89
spec 485 112 30074
= 330 112
imp 30651 89
all 30652
imp 30653 89
spec 181 17 3917
imp 121 2684
imp 840 30656
= 2059 17
imp 30658 89
all 30659
imp 30660 89
imp 108 23540
imp 30661 30662
all 30663
spec 125 168 3917
spec 30664 5 30665
spec 30657 17 30666
mp 2680 30667 3917
imp 2655 29237
imp 29251 30669
imp 29233 30670
imp 29181 30671
imp 20372 29316
imp 29330 30673
imp 29312 30674
imp 29260 30675
all 30676
imp 20458 956
imp 29407 30678
imp 29393 30679
imp 29340 30680
all 30681
all 30682
imp 29484 2695
imp 29470 30684
imp 29418 30685
all 30686
all 30687
all 30688
spec 2702 127 3917
spec 30689 112 30690
spec 30683 17 30691
spec 30677 5 30692
spec 30672 1 30693
mp 2606 30694 3917
mp 2676 30695 3917
mp 2500 30696 3917
mp 562 30697 3917
mp 956 30668 30698
mp 30654 30655 30699
intro 30700
mp 30649 30650 30701
intro 30702
intro 30703
intro 30704
intro 30705
gen 30706
gen 30707
gen 30708
gen 30709
gen 30710
mp 2709 30648 30711
intro 30712
imp 2680 89
imp 2684 89
imp 30715 562
spec 490 17 3917
spec 30716 5 30717
spec 23549 1 23550
spec 30663 112 30719
imp 29251 23540
imp 840 30721
imp 29233 30722
imp 2593 30723
imp 29181 30724
imp 29330 16488
imp 30661 30726
imp 29312 30727
imp 2982 30728
imp 29260 30729
all 30730
imp 29407 21237
imp 2680 30732
imp 29393 30733
imp 1780 30734
imp 29340 30735
all 30736
all 30737
imp 29484 2684
imp 2680 30739
imp 29470 30740
imp 945 30741
imp 29418 30742
all 30743
all 30744
all 30745
spec 2693 127 3917
spec 30746 112 30747
spec 30738 17 30748
spec 30731 5 30749
spec 30725 1 30750
mp 2606 30751 3917
spec 29850 1 29851
spec 29849 112 30753
imp 29251 308
imp 29330 308
all 30756
spec 835 127 3917
spec 29847 127 29852
mp 1622 30759 29854
mp 2606 30760 3917
mp 2593 30758 30761
spec 30757 5 30762
spec 30755 1 30763
mp 2500 30764 3917
mp 308 30754 30765
mp 562 30766 3917
mp 945 30752 30767
mp 2676 30768 3917
mp 2680 30769 3917
mp 2500 30770 3917
mp 2684 30720 30771
mp 562 30772 3917
mp 30006 30007 30773
intro 30774
mp 30714 30718 30775
intro 30776
intro 30777
intro 30778
intro 30779
gen 30780
gen 30781
gen 30782
gen 30783
gen 30784
mp 2703 30713 30785
intro 30786
= 27822 17
imp 30788 89
all 30789
imp 30790 89
= 2301 27825
imp 30792 89
all 30793
imp 30794 89
= 27827 5
imp 30796 89
all 30797
imp 30798 89
imp 30799 16488
imp 30795 30800
spec 28659 27815 28661
spec 30801 5 30802
mp 2659 30803 3917
imp 28737 2624
all 30805
all 30806
* 112 400
s 30808
+ 30809 1
= 30810 28745
imp 30811 89
all 30812
imp 30813 89
+ 28750 30808
= 17 30815
imp 30816 89
all 30817
imp 30818 89
imp 30819 89
imp 30814 30820
imp 30821 89
imp 30822 89
imp 30807 30823
imp 30824 89
imp 30825 89
imp 232 30826
imp 30827 89
imp 30828 89
all 30829
imp 30830 89
imp 30831 89
all 30832
imp 30833 89
imp 28820 29198
all 30835
all 30836
* 127 511
s 30838
+ 30839 1
= 30840 28826
imp 30841 89
all 30842
imp 30843 89
+ 28831 30838
= 17 30845
imp 30846 89
all 30847
imp 30848 89
imp 30849 89
imp 30844 30850
imp 30851 89
imp 30852 89
imp 30837 30853
imp 30854 89
imp 30855 89
imp 232 30856
imp 30857 89
imp 30858 89
all 30859
imp 30860 89
imp 30861 89
all 30862
imp 30863 89
imp 29706 2640
imp 30865 89
imp 30866 89
imp 232 30867
imp 30868 89
imp 30869 89
all 30870
imp 30871 89
imp 30872 89
all 30873
imp 30874 89
imp 30875 30799
imp 30864 30876
imp 21004 30877
imp 1780 30878
= 169 1748
imp 30880 89
all 30881
imp 30882 89
imp 30883 29277
all 30884
all 30885
s 2952
* 30887 5
s 30888
= 563 30889
imp 30890 89
all 30891
imp 30892 89
* 1 30889
+ 30894 127
= 17 30895
imp 30896 89
all 30897
imp 30898 89
imp 30899 89
imp 30893 30900
imp 30901 89
imp 30902 89
imp 30886 30903
imp 30904 89
imp 30905 89
imp 232 30906
imp 30907 89
imp 30908 89
all 30909
imp 30910 89
imp 30911 89
all 30912
imp 30913 89
imp 29728 16473
imp 30915 89
imp 30916 89
imp 232 30917
imp 30918 89
imp 30919 89
all 30920
imp 30921 89
imp 30922 89
all 30923
imp 30924 89
imp 30925 108
imp 30914 30926
imp 21008 30927
imp 4024 30928
all 30929
= 169 4252
imp 30931 89
all 30932
imp 30933 89
imp 30934 29358
all 30935
all 30936
s 1745
* 30938 5
s 30939
= 563 30940
imp 30941 89
all 30942
imp 30943 89
* 1 30940
+ 30945 127
= 17 30946
imp 30947 89
all 30948
imp 30949 89
imp 30950 89
imp 30944 30951
imp 30952 89
imp 30953 89
imp 30937 30954
imp 30955 89
imp 30956 89
imp 232 30957
imp 30958 89
imp 30959 89
all 30960
imp 30961 89
imp 30962 89
all 30963
imp 30964 89
imp 30965 29803
imp 30390 30966
imp 12297 30967
all 30968
all 30969
spec 29840 329 29841
spec 30970 17 30971
spec 30930 27815 30972
spec 30879 5 30973
mp 2982 30974 29856
mp 840 30975 3917
* 112 511
s 30977
+ 30978 1
= 30979 28826
imp 30980 89
all 30981
imp 30982 89
+ 28831 30977
= 17 30984
imp 30985 89
all 30986
imp 30987 89
imp 30988 89
imp 30983 30989
imp 30990 89
imp 30991 89
imp 30837 30992
imp 30993 89
imp 30994 89
imp 232 30995
imp 30996 89
imp 30997 89
all 30998
imp 30999 89
imp 31000 89
all 31001
imp 31002 89
imp 29212 31003
imp 752 29277
all 31005
all 31006
* 112 1747
s 31008
+ 31009 1
= 31010 758
imp 31011 89
all 31012
imp 31013 89
+ 763 31008
= 17 31015
imp 31016 89
all 31017
imp 31018 89
imp 31019 89
imp 31014 31020
imp 31021 89
imp 31022 89
imp 31007 31023
imp 31024 89
imp 31025 89
imp 232 31026
imp 31027 89
imp 31028 89
all 31029
imp 31030 89
imp 31031 89
all 31032
imp 31033 89
imp 29407 31034
all 31035
spec 1248 252 3917
spec 31036 112 31037
spec 31004 1 31038
mp 2651 31039 3917
mp 30834 30976 31040
mp 29699 31041 3917
mp 30791 30804 31042
intro 31043
mp 2659 31044 29869
intro 31045
mp 2655 31046 29877
intro 31047
mp 2662 31048 29885
intro 31049
mp 2651 31050 29893
intro 31051
mp 2665 31052 3917
mp 30661 3917 31053
intro 31054
gen 31055
mp 2667 29678 31056
intro 31057
dne 31058
intro 31059
intro 31060
intro 31061
intro 31062
intro 31063
gen 31064
gen 31065
gen 31066
gen 31067
gen 31068
mp 2694 30787 31069
intro 31070
= 882 5
imp 31072 89
all 31073
imp 31074 89
imp 192 121
imp 31075 31076
spec 2455 5 3917
spec 31077 1 31078
= 1435 127
imp 31080 89
all 31081
imp 31082 89
imp 3455 2624
all 31084
all 31085
= 2059 3460
imp 31087 89
all 31088
imp 31089 89
+ 3465 252
= 17 31091
imp 31092 89
all 31093
imp 31094 89
imp 31095 89
imp 31090 31096
imp 31097 89
imp 31098 89
imp 31086 31099
imp 31100 89
imp 31101 89
imp 232 31102
imp 31103 89
imp 31104 89
all 31105
imp 31106 89
imp 31107 89
all 31108
imp 31109 89
imp 2651 31075
imp 31110 31111
imp 31083 31112
= 1430 252
imp 31114 89
all 31115
imp 31116 89
imp 16379 29198
all 31118
all 31119
imp 31120 29777
imp 31121 89
imp 31122 89
imp 232 31123
imp 31124 89
imp 31125 89
all 31126
imp 31127 89
imp 31128 89
all 31129
imp 31130 89
imp 29212 2452
imp 31131 31132
imp 31117 31133
all 31134
= 1425 112
imp 31136 89
all 31137
imp 31138 89
imp 3003 29277
all 31140
all 31141
= 563 3008
imp 31143 89
all 31144
imp 31145 89
+ 3013 127
= 17 31147
imp 31148 89
all 31149
imp 31150 89
imp 31151 89
imp 31146 31152
imp 31153 89
imp 31154 89
imp 31142 31155
imp 31156 89
imp 31157 89
imp 232 31158
imp 31159 89
imp 31160 89
all 31161
imp 31162 89
imp 31163 89
all 31164
imp 31165 89
imp 510 29277
all 31167
all 31168
imp 31169 547
imp 31170 89
imp 31171 89
imp 232 31172
imp 31173 89
imp 31174 89
all 31175
imp 31176 89
imp 31177 89
all 31178
imp 31179 89
imp 31180 2452
imp 31166 31181
imp 31139 31182
all 31183
all 31184
imp 29361 2570
imp 31186 89
imp 31187 89
imp 232 31188
imp 31189 89
imp 31190 89
all 31191
imp 31192 89
imp 31193 89
all 31194
imp 31195 89
imp 29802 2452
imp 31196 31197
imp 132 31198
all 31199
all 31200
all 31201
spec 2588 127 3917
spec 31202 112 31203
spec 31185 17 31204
spec 31135 5 31205
spec 31113 1 31206
mp 132 31207 3917
mp 2581 31208 3917
mp 558 31209 3917
mp 2452 31079 31210
spec 20274 1 20275
imp 2651 308
mp 2593 30758 3917
spec 30757 17 31214
spec 31213 1 31215
mp 558 31216 3917
mp 308 31212 31217
mp 3400 31218 20281
intro 31219
mp 192 31211 31220
intro 31221
intro 31222
intro 31223
intro 31224
gen 31225
gen 31226
gen 31227
gen 31228
gen 31229
mp 2602 31071 31230
intro 31231
imp 29330 89
all 31233
imp 29407 89
all 31235
imp 31236 89
spec 1341 252 3917
spec 31237 1 31238
= 28693 112
imp 31240 89
all 31241
imp 31242 89
= 27668 5
imp 31244 89
all 31245
imp 31246 89
imp 29201 31099
imp 31248 89
imp 31249 89
imp 232 31250
imp 31251 89
imp 31252 89
all 31253
imp 31254 89
imp 31255 89
all 31256
imp 31257 89
s 21222
+ 31259 1
= 31260 3460
imp 31261 89
all 31262
imp 31263 89
+ 3465 21222
= 17 31265
imp 31266 89
all 31267
imp 31268 89
imp 31269 89
imp 31264 31270
imp 31271 89
imp 31272 89
imp 29201 31273
imp 31274 89
imp 31275 89
imp 232 31276
imp 31277 89
imp 31278 89
all 31279
imp 31280 89
imp 31281 89
all 31282
imp 31283 89
s 1815
+ 31285 1
= 31286 16384
imp 31287 89
all 31288
imp 31289 89
+ 16389 1815
= 17 31291
imp 31292 89
all 31293
imp 31294 89
imp 31295 89
imp 31290 31296
imp 31297 89
imp 31298 89
imp 29280 31299
imp 31300 89
imp 31301 89
imp 232 31302
imp 31303 89
imp 31304 89
all 31305
imp 31306 89
imp 31307 89
all 31308
imp 31309 89
= 1562 1
imp 29291 31311
imp 31310 31312
imp 3003 29358
all 31314
all 31315
imp 31316 31155
imp 31317 89
imp 31318 89
imp 232 31319
imp 31320 89
imp 31321 89
all 31322
imp 31323 89
imp 31324 89
all 31325
imp 31326 89
imp 31316 28869
imp 31328 89
imp 31329 89
imp 232 31330
imp 31331 89
imp 31332 89
all 31333
imp 31334 89
imp 31335 89
all 31336
imp 31337 89
imp 31338 104
imp 31327 31339
all 31340
imp 29822 2469
imp 31342 89
imp 31343 89
imp 232 31344
imp 31345 89
imp 31346 89
all 31347
imp 31348 89
imp 31349 89
all 31350
imp 31351 89
imp 29833 104
imp 31352 31353
all 31354
all 31355
spec 2485 395 3917
spec 31356 127 31357
spec 31341 882 31358
spec 31313 17 31359
imp 1069 29277
all 31361
all 31362
= 31286 29545
imp 31364 89
all 31365
imp 31366 89
+ 29550 1815
= 17 31368
imp 31369 89
all 31370
imp 31371 89
imp 31372 89
imp 31367 31373
imp 31374 89
imp 31375 89
imp 31363 31376
imp 31377 89
imp 31378 89
imp 232 31379
imp 31380 89
imp 31381 89
all 31382
imp 31383 89
imp 31384 89
all 31385
imp 31386 89
+ 2203 309
= 169 31388
imp 31389 89
all 31390
imp 31391 89
imp 31392 29277
all 31393
all 31394
* 309 112
s 31396
+ 31397 1
+ 511 252
s 31399
* 31400 5
s 31401
= 31398 31402
imp 31403 89
all 31404
imp 31405 89
* 1 31402
+ 31407 31396
= 17 31408
imp 31409 89
all 31410
imp 31411 89
imp 31412 89
imp 31406 31413
imp 31414 89
imp 31415 89
imp 31395 31416
imp 31417 89
imp 31418 89
imp 232 31419
imp 31420 89
imp 31421 89
all 31422
imp 31423 89
imp 31424 89
all 31425
imp 31426 89
imp 31180 31427
+ 1721 395
= 169 31429
imp 31430 89
all 31431
imp 31432 89
imp 31433 29358
all 31434
all 31435
s 20772
+ 31437 1
+ 1747 127
s 31439
* 31440 5
s 31441
= 31438 31442
imp 31443 89
all 31444
imp 31445 89
* 1 31442
+ 31447 20772
= 17 31448
imp 31449 89
all 31450
imp 31451 89
imp 31452 89
imp 31446 31453
imp 31454 89
imp 31455 89
imp 31436 31456
imp 31457 89
imp 31458 89
imp 232 31459
imp 31460 89
imp 31461 89
all 31462
imp 31463 89
imp 31464 89
all 31465
imp 31466 89
imp 29484 31467
all 31468
= 2301 16384
imp 31470 89
all 31471
imp 31472 89
+ 16389 395
= 17 31474
imp 31475 89
all 31476
imp 31477 89
imp 31478 89
imp 31473 31479
imp 31480 89
imp 31481 89
imp 31120 31482
imp 31483 89
imp 31484 89
imp 232 31485
imp 31486 89
imp 31487 89
all 31488
imp 31489 89
imp 31490 89
all 31491
imp 31492 89
imp 31142 28869
imp 31494 89
imp 31495 89
imp 232 31496
imp 31497 89
imp 31498 89
all 31499
imp 31500 89
imp 31501 89
all 31502
imp 31503 89
imp 399 29435
all 31505
all 31506
imp 31507 436
imp 31508 89
imp 31509 89
imp 232 31510
imp 31511 89
imp 31512 89
all 31513
imp 31514 89
imp 31515 89
all 31516
imp 31517 89
+ 2161 395
= 169 31519
imp 31520 89
all 31521
imp 31522 89
imp 31523 29435
all 31524
all 31525
+ 2203 127
s 31527
* 31528 5
s 31529
= 2511 31530
imp 31531 89
all 31532
imp 31533 89
* 1 31530
+ 31535 2509
= 17 31536
imp 31537 89
all 31538
imp 31539 89
imp 31540 89
imp 31534 31541
imp 31542 89
imp 31543 89
imp 31526 31544
imp 31545 89
imp 31546 89
imp 232 31547
imp 31548 89
imp 31549 89
all 31550
imp 31551 89
imp 31552 89
all 31553
imp 31554 89
imp 31518 31555
all 31556
all 31557
imp 31504 31558
* 5 2164
s 31560
+ 31561 1
= 31562 258
imp 31563 89
all 31564
imp 31565 89
+ 263 31560
= 127 31567
imp 31568 89
all 31569
imp 31570 89
imp 31571 89
imp 31566 31572
imp 31573 89
imp 251 31574
imp 399 31575
all 31576
all 31577
imp 31578 436
imp 31579 89
imp 31580 89
imp 232 31581
imp 31582 89
imp 31583 89
all 31584
imp 31585 89
imp 31586 89
all 31587
imp 31588 89
imp 2505 31575
all 31590
all 31591
imp 31592 2529
imp 31593 89
imp 31594 89
imp 232 31595
imp 31596 89
imp 31597 89
all 31598
imp 31599 89
imp 31600 89
all 31601
imp 31602 89
imp 31589 31603
all 31604
all 31605
imp 29484 31606
all 31607
spec 2546 395 3917
spec 31608 252 31609
spec 31559 112 31610
mp 31493 31611 3917
spec 31469 5 31612
spec 31428 1 31613
mp 29330 31614 3917
subst 31387 1037 127 3917 31615
mp 31284 31360 31616
mp 31258 31617 3917
= 882 882
= 28693 1562
imp 31620 89
spec 31621 1 3917
refl 882
law 31623
mp 31619 31622 31624
intro 31625
subst 31247 882 17 31618 31626
mp 31243 3917 31627
intro 31628
gen 31629
mp 31234 31239 31630
intro 31631
dne 31632
mp 886 3917 31633
intro 31634
gen 31635
mp 131 3917 31636
intro 31637
dne 31638
intro 31639
intro 31640
intro 31641
gen 31642
gen 31643
gen 31644
gen 31645
gen 31646
mp 2589 31232 31647
intro 31648
imp 752 527
all 31650
all 31651
imp 31652 772
imp 31653 89
imp 31654 89
imp 232 31655
imp 31656 89
imp 31657 89
all 31658
imp 31659 89
imp 31660 89
all 31661
imp 31662 89
+ 400 748
= 169 31664
imp 31665 89
all 31666
imp 31667 89
imp 31668 527
all 31669
all 31670
+ 395 420
s 31672
* 31673 5
s 31674
= 2511 31675
imp 31676 89
all 31677
imp 31678 89
* 1 31675
+ 31680 2509
= 17 31681
imp 31682 89
all 31683
imp 31684 89
imp 31685 89
imp 31679 31686
imp 31687 89
imp 31688 89
imp 31671 31689
imp 31690 89
imp 31691 89
imp 232 31692
imp 31693 89
imp 31694 89
all 31695
imp 31696 89
imp 31697 89
all 31698
imp 31699 89
imp 31663 31700
all 31701
imp 2542 31702
all 31703
imp 236 416
all 31705
all 31706
imp 31707 343
imp 31708 89
imp 31709 89
imp 232 31710
imp 31711 89
imp 31712 89
all 31713
imp 31714 89
imp 31715 89
all 31716
imp 31717 89
+ 309 0
= 169 31719
imp 31720 89
all 31721
imp 31722 89
imp 31723 416
all 31724
all 31725
s 1552
+ 31727 1
s 24329
* 31729 5
s 31730
= 31728 31731
imp 31732 89
all 31733
imp 31734 89
* 1 31731
+ 31736 1552
= 17 31737
imp 31738 89
all 31739
imp 31740 89
imp 31741 89
imp 31735 31742
imp 31743 89
imp 31744 89
imp 31726 31745
imp 31746 89
imp 31747 89
imp 232 31748
imp 31749 89
imp 31750 89
all 31751
imp 31752 89
imp 31753 89
all 31754
imp 31755 89
imp 31718 31756
all 31757
ind 2542
= 169 22602
imp 31760 89
all 31761
imp 31762 89
imp 31763 527
all 31764
all 31765
+ 395 0
s 31767
* 31768 5
s 31769
= 330 31770
imp 31771 89
all 31772
imp 31773 89
* 1 31770
+ 31775 112
= 17 31776
imp 31777 89
all 31778
imp 31779 89
imp 31780 89
imp 31774 31781
imp 31782 89
imp 31783 89
imp 31766 31784
imp 31785 89
imp 31786 89
imp 232 31787
imp 31788 89
imp 31789 89
all 31790
imp 31791 89
imp 31792 89
all 31793
imp 31794 89
= 1 69
= 70 17
imp 29523 721
spec 723 112 3917
spec 31798 1 31799
mp 31718 31800 3917
subst 2101 1 51 31801 20280
spec 53 5 3917
subst 31797 51 1 31802 31803
refl 59
law 31805
subst 31796 59 5 31804 31806
imp 1069 527
all 31808
all 31809
= 2059 29545
imp 31811 89
all 31812
imp 31813 89
+ 29550 252
= 17 31815
imp 31816 89
all 31817
imp 31818 89
imp 31819 89
imp 31814 31820
imp 31821 89
imp 31822 89
imp 31810 31823
imp 31824 89
imp 31825 89
imp 232 31826
imp 31827 89
imp 31828 89
all 31829
imp 31830 89
imp 31831 89
all 31832
imp 31833 89
= 1 23594
add0 17
law 31836
refl 27846
law 31838
subst 31835 27846 17 31837 31839
subst 31834 17 27846 31840 3917
subst 31795 5 59 31807 31841
intro 31842
gen 31843
mp 31758 31759 31844
= 5 27815
imp 31846 89
imp 29251 31847
imp 31848 89
imp 31849 89
all 31850
= 169 2281
imp 31852 89
all 31853
imp 31854 89
imp 31855 2624
all 31856
all 31857
s 531
* 31859 5
s 31860
= 330 31861
imp 31862 89
all 31863
imp 31864 89
* 1 31861
+ 31866 112
= 17 31867
imp 31868 89
all 31869
imp 31870 89
imp 31871 89
imp 31865 31872
imp 31873 89
imp 31874 89
imp 31858 31875
imp 31876 89
imp 31877 89
imp 232 31878
imp 31879 89
imp 31880 89
all 31881
imp 31882 89
imp 31883 89
all 31884
imp 31885 89
= 5 27867
imp 31887 89
imp 30875 31888
imp 31889 89
imp 31890 89
all 31891
imp 31892 89
imp 31886 31893
imp 752 29198
all 31895
all 31896
imp 31897 772
imp 31898 89
imp 31899 89
imp 232 31900
imp 31901 89
imp 31902 89
all 31903
imp 31904 89
imp 31905 89
all 31906
imp 31907 89
* 1 309
= 5 31909
imp 31910 89
imp 31180 31911
imp 31912 89
imp 31913 89
all 31914
imp 31915 89
imp 31908 31916
all 31917
spec 808 127 3917
spec 31918 5 31919
spec 31894 1 31920
mp 31663 31921 3917
+ 511 2281
= 169 31923
imp 31924 89
all 31925
imp 31926 89
imp 31927 2624
all 31928
all 31929
s 27418
+ 31931 1
+ 309 531
s 31933
* 31934 5
s 31935
= 31932 31936
imp 31937 89
all 31938
imp 31939 89
* 1 31936
+ 31941 27418
= 17 31942
imp 31943 89
all 31944
imp 31945 89
imp 31946 89
imp 31940 31947
imp 31948 89
imp 31949 89
imp 31930 31950
imp 31951 89
imp 31952 89
imp 232 31953
imp 31954 89
imp 31955 89
all 31956
imp 31957 89
imp 31958 89
all 31959
imp 31960 89
+ 1747 2952
= 169 31962
imp 31963 89
all 31964
imp 31965 89
imp 31966 29198
all 31967
all 31968
s 31664
* 31970 5
s 31971
= 330 31972
imp 31973 89
all 31974
imp 31975 89
* 1 31972
+ 31977 112
= 17 31978
imp 31979 89
all 31980
imp 31981 89
imp 31982 89
imp 31976 31983
imp 31984 89
imp 31985 89
imp 31969 31986
imp 31987 89
imp 31988 89
imp 232 31989
imp 31990 89
imp 31991 89
all 31992
imp 31993 89
imp 31994 89
all 31995
imp 31996 89
* 882 252
* 1562 395
= 31999 1
* 112 27815
* 127 691
= 32002 28693
subst 1406 5 27815 3917 24374
refl 32001
law 32005
subst 32003 27815 5 32004 32006
* 1 1219
= 1 32002
= 32002 1
* 798 252
* 452 1
* 5 28693
= 32012 32013
spec 86 1 3917
spec 85 112 32015
spec 32014 252 32016
= 31999 27867
* 1 127
= 28693 32019
spec 66 112 3917
spec 32020 1 32021
refl 31998
law 32023
subst 32018 882 798 32022 32024
= 1 31999
* 16560 1
* 252 59
= 32027 32028
all 32029
spec 86 112 3917
spec 32030 1 32031
spec 28216 252 32032
subst 32026 31998 32001 32033 32024
subst 32010 31998 32011 32025 32034
subst 32010 32011 32008 32017 32035
subst 32009 32001 32008 32036 32006
subst 32000 32011 32008 32017 32025
subst 32000 32008 32001 32037 32038
subst 32000 32001 148 32007 32039
imp 1069 29198
all 32041
all 32042
* 1815 511
s 32044
+ 32045 1
= 32046 29545
imp 32047 89
all 32048
imp 32049 89
+ 29550 32044
= 17 32051
imp 32052 89
all 32053
imp 32054 89
imp 32055 89
imp 32050 32056
imp 32057 89
imp 32058 89
imp 32043 32059
imp 32060 89
imp 32061 89
imp 232 32062
imp 32063 89
imp 32064 89
all 32065
imp 32066 89
imp 32067 89
all 32068
imp 32069 89
+ 127 168
= 30322 1
+ 17 127
+ 51 32073
+ 252 329
= 1 32075
= 32075 1
+ 127 30245
+ 252 23583
= 32079 1
+ 51 133
+ 51 30321
= 32082 304
= 1435 16635
spec 15 127 3917
spec 32084 17 32085
refl 32081
law 32087
subst 32083 133 32073 32086 32088
+ 252 304
+ 51 1435
= 32090 32091
+ 395 8
+ 5 1430
= 32093 32094
all 32095
spec 34 127 3917
spec 32096 51 32097
spec 32092 17 32098
subst 32080 32081 32074 32089 32099
= 32075 1435
= 329 1
spec 30250 51 30251
= 1 23586
= 23586 1
= 23595 193
refl 27847
law 32107
subst 32106 27846 17 31837 32108
addS 17 0
law 32110
subst 32105 27847 168 32109 32111
refl 27841
law 32113
subst 32104 27841 168 32112 32114
subst 32102 27841 30245 32103 32115
refl 32071
law 32117
subst 32101 168 30245 32116 32118
subst 32077 32078 32074 32100 32119
subst 32076 32071 32074 32120 32118
+ 32073 51
+ 112 252
+ 32123 51
= 32124 1
+ 51 127
+ 17 32126
+ 112 304
+ 51 113
= 32128 32129
+ 127 8
+ 5 128
= 32131 32132
all 32133
spec 34 17 3917
spec 32134 51 32135
spec 32130 127 32136
+ 17 23591
+ 252 51
+ 112 32139
= 32140 113
spec 32084 51 32085
refl 32138
law 32143
subst 32141 23591 32126 32142 32144
+ 32123 1
+ 112 1435
= 32146 32147
+ 30211 1
= 32149 32131
all 32150
spec 23 17 3917
spec 32151 127 32152
spec 32148 51 32153
subst 32125 32138 32127 32145 32154
subst 32125 32127 32074 32137 32155
s 32073
= 1 32124
+ 32073 0
s 32159
+ 32123 0
s 32161
= 32162 193
add0 32073
law 32164
refl 32160
law 32166
subst 32163 32159 32073 32165 32167
addS 32073 0
law 32169
subst 32125 32160 32157 32168 32170
refl 32122
law 32172
subst 32158 32122 32157 32171 32173
= 30322 193
refl 2729
law 32176
subst 32175 133 32073 32086 32177
subst 32072 32157 32122 32174 32178
subst 32072 32122 32074 32156 32179
subst 32072 32074 32071 32121 32180
+ 511 309
= 169 32182
imp 32183 89
all 32184
imp 32185 89
imp 32186 2624
all 32187
all 32188
+ 309 252
s 32190
* 32191 5
s 32192
= 31260 32193
imp 32194 89
all 32195
imp 32196 89
* 1 32193
+ 32198 21222
= 17 32199
imp 32200 89
all 32201
imp 32202 89
imp 32203 89
imp 32197 32204
imp 32205 89
imp 32206 89
imp 32189 32207
imp 32208 89
imp 32209 89
imp 232 32210
imp 32211 89
imp 32212 89
all 32213
imp 32214 89
imp 32215 89
all 32216
imp 32217 89
+ 1747 400
= 169 32219
imp 32220 89
all 32221
imp 32222 89
imp 32223 29198
all 32224
all 32225
s 2501
* 32227 5
s 32228
= 330 32229
imp 32230 89
all 32231
imp 32232 89
* 1 32229
+ 32234 112
= 17 32235
imp 32236 89
all 32237
imp 32238 89
imp 32239 89
imp 32233 32240
imp 32241 89
imp 32242 89
imp 32226 32243
imp 32244 89
imp 32245 89
imp 232 32246
imp 32247 89
imp 32248 89
all 32249
imp 32250 89
imp 32251 89
all 32252
imp 32253 89
s 32219
= 169 32255
imp 32256 89
all 32257
imp 32258 89
imp 32259 29198
all 32260
all 32261
s 32227
* 32263 5
s 32264
= 30979 32265
imp 32266 89
all 32267
imp 32268 89
* 1 32265
+ 32270 30977
= 17 32271
imp 32272 89
all 32273
imp 32274 89
imp 32275 89
imp 32269 32276
imp 32277 89
imp 32278 89
imp 32262 32279
imp 32280 89
imp 32281 89
imp 232 32282
imp 32283 89
imp 32284 89
all 32285
imp 32286 89
imp 32287 89
all 32288
imp 32289 89
imp 32254 32290
spec 31036 133 31037
spec 32291 882 32292
= 31398 32229
imp 32294 89
all 32295
imp 32296 89
+ 32234 31396
= 17 32298
imp 32299 89
all 32300
imp 32301 89
imp 32302 89
imp 32297 32303
imp 32304 89
imp 32305 89
imp 32226 32306
imp 32307 89
imp 32308 89
imp 232 32309
imp 32310 89
imp 32311 89
all 32312
imp 32313 89
imp 32314 89
all 32315
imp 32316 89
imp 30875 32317
spec 32318 1 3917
mp 29251 32319 3917
mp 32218 32293 32320
subst 32070 2729 32071 32181 32321
subst 31997 31998 148 32040 32322
intro 32323
mp 31846 3917 3917
intro 32325
intro 32326
mp 31848 3917 32327
intro 32328
dne 32329
mp 31846 32324 32330
intro 32331
mp 29251 3917 3917
intro 32333
intro 32334
mp 31848 3917 32335
intro 32336
dne 32337
mp 29251 32332 32338
intro 32339
mp 31849 32340 3917
mp 31961 3917 32341
intro 32342
gen 32343
mp 31851 31922 32344
intro 32345
dne 32346
intro 32347
gen 32348
intro 32349
gen 32350
mp 31704 31845 32351
intro 32352
gen 32353
gen 32354
gen 32355
mp 2547 31649 32356
intro 32357
imp 31855 416
all 32359
all 32360
= 563 31861
imp 32362 89
all 32363
imp 32364 89
+ 31866 127
= 17 32366
imp 32367 89
all 32368
imp 32369 89
imp 32370 89
imp 32365 32371
imp 32372 89
imp 32373 89
imp 32361 32374
imp 32375 89
imp 32376 89
imp 232 32377
imp 32378 89
imp 32379 89
all 32380
imp 32381 89
imp 32382 89
all 32383
imp 32384 89
imp 32361 31875
imp 32386 89
imp 32387 89
imp 232 32388
imp 32389 89
imp 32390 89
all 32391
imp 32392 89
imp 32393 89
all 32394
imp 32395 89
imp 32396 104
imp 32385 32397
all 32398
all 32399
imp 2484 32400
all 32401
= 563 219
imp 32403 89
all 32404
imp 32405 89
+ 224 127
= 17 32407
imp 32408 89
all 32409
imp 32410 89
imp 32411 89
imp 32406 32412
imp 32413 89
imp 32414 89
imp 328 32415
imp 32416 89
imp 32417 89
imp 232 32418
imp 32419 89
imp 32420 89
all 32421
imp 32422 89
imp 32423 89
all 32424
imp 32425 89
imp 354 104
imp 32426 32427
all 32428
all 32429
ind 2484
imp 31718 721
spec 723 17 3917
spec 32432 1 32433
mp 354 32434 3917
subst 2101 1 51 32435 20280
spec 32432 5 32433
mp 32426 32437 3917
subst 1569 51 1 32436 32438
intro 32439
intro 32440
gen 32441
gen 32442
mp 32430 32431 32443
imp 2554 2640
imp 32445 89
imp 32446 89
imp 232 32447
imp 32448 89
imp 32449 89
all 32450
imp 32451 89
imp 32452 89
all 32453
imp 32454 89
= 17 32019
imp 32456 89
imp 32455 32457
imp 32458 89
imp 32459 89
all 32460
imp 28737 527
all 32462
all 32463
= 330 28745
imp 32465 89
all 32466
imp 32467 89
+ 28750 112
= 17 32469
imp 32470 89
all 32471
imp 32472 89
imp 32473 89
imp 32468 32474
imp 32475 89
imp 32476 89
imp 32464 32477
imp 32478 89
imp 32479 89
imp 232 32480
imp 32481 89
imp 32482 89
all 32483
imp 32484 89
imp 32485 89
all 32486
imp 32487 89
imp 31086 16473
imp 32489 89
imp 32490 89
imp 232 32491
imp 32492 89
imp 32493 89
all 32494
imp 32495 89
imp 32496 89
all 32497
imp 32498 89
imp 32499 31847
imp 32500 89
imp 32501 89
all 32502
imp 32503 89
imp 32488 32504
imp 752 2624
all 32506
all 32507
imp 32508 772
imp 32509 89
imp 32510 89
imp 232 32511
imp 32512 89
imp 32513 89
all 32514
imp 32515 89
imp 32516 89
all 32517
imp 32518 89
imp 510 29198
all 32520
all 32521
imp 32522 547
imp 32523 89
imp 32524 89
imp 232 32525
imp 32526 89
imp 32527 89
all 32528
imp 32529 89
imp 32530 89
all 32531
imp 32532 89
imp 32533 31888
imp 32534 89
imp 32535 89
all 32536
imp 32537 89
imp 32519 32538
all 32539
spec 808 112 3917
spec 32540 17 32541
spec 32505 5 32542
mp 32385 32543 3917
= 17 27815
imp 32545 89
imp 32499 32546
imp 32547 89
imp 32548 89
all 32549
= 563 28745
imp 32551 89
all 32552
imp 32553 89
+ 28750 127
= 17 32555
imp 32556 89
all 32557
imp 32558 89
imp 32559 89
imp 32554 32560
imp 32561 89
imp 32562 89
imp 32464 32563
imp 32564 89
imp 32565 89
imp 232 32566
imp 32567 89
imp 32568 89
all 32569
imp 32570 89
imp 32571 89
all 32572
imp 32573 89
imp 28820 2624
all 32575
all 32576
imp 32577 28840
imp 32578 89
imp 32579 89
imp 232 32580
imp 32581 89
imp 32582 89
all 32583
imp 32584 89
imp 32585 89
all 32586
imp 32587 89
imp 31120 28788
imp 32589 89
imp 32590 89
imp 232 32591
imp 32592 89
imp 32593 89
all 32594
imp 32595 89
imp 32596 89
all 32597
imp 32598 89
imp 32599 31888
imp 32600 89
imp 32601 89
all 32602
imp 32603 89
imp 32588 32604
spec 31918 112 31919
spec 32605 5 32606
mp 32574 32607 3917
* 17 395
= 32609 1
mp 32545 3917 3917
intro 32611
intro 32612
mp 32547 3917 32613
intro 32614
dne 32615
subst 1387 17 27815 32616 21399
= 32609 27867
imp 31086 29741
imp 32619 89
imp 32620 89
imp 232 32621
imp 32622 89
imp 32623 89
all 32624
imp 32625 89
imp 32626 89
all 32627
imp 32628 89
= 2059 16384
imp 32630 89
all 32631
imp 32632 89
+ 16389 252
= 17 32634
imp 32635 89
all 32636
imp 32637 89
imp 32638 89
imp 32633 32639
imp 32640 89
imp 32641 89
imp 31120 32642
imp 32643 89
imp 32644 89
imp 232 32645
imp 32646 89
imp 32647 89
all 32648
imp 32649 89
imp 32650 89
all 32651
imp 32652 89
imp 32599 1569
imp 32653 32654
imp 31504 104
imp 31166 32656
all 32657
spec 32658 5 3917
spec 32655 1 32659
= 112 253
imp 32661 89
imp 32629 32662
mp 32629 3917 3917
intro 32664
intro 32665
mp 32663 3917 32666
intro 32667
dne 32668
mp 32629 32660 32669
mp 32499 3917 3917
intro 32671
intro 32672
mp 32547 3917 32673
intro 32674
dne 32675
mp 32499 32670 32676
refl 253
law 32678
subst 32618 5 1 32677 32679
subst 32610 27815 17 32617 32680
mp 32661 3917 3917
intro 32682
intro 32683
mp 32663 3917 32684
intro 32685
dne 32686
subst 20408 253 17 32681 32687
mp 23382 3917 32688
intro 32689
gen 32690
mp 32550 32608 32691
intro 32692
dne 32693
mp 37 3917 32694
intro 32695
gen 32696
mp 32461 32544 32697
intro 32698
dne 32699
intro 32700
intro 32701
gen 32702
gen 32703
intro 32704
gen 32705
mp 32402 32444 32706
gen 32707
mp 2486 32358 32708
intro 32709
all 2909
imp 32711 89
= 113 148
imp 32713 89
all 32714
imp 32715 89
= 128 146
imp 32717 89
all 32718
imp 32719 89
imp 29932 1117
imp 32720 32721
spec 29114 70 29115
spec 32722 5 32723
= 128 1562
imp 32725 89
all 32726
imp 32727 89
imp 308 32728
spec 903 17 3917
spec 32729 1 32730
spec 20385 1 20386
mp 97 32732 22709
subst 191 0 1 3917 18547
mp 191 3917 32734
intro 32735
mp 20273 32733 32736
mp 308 32731 32737
mp 32716 32724 32738
= 148 1
imp 32740 29932
spec 110 70 3917
spec 32741 5 32742
mp 2449 32743 3917
mp 32712 32739 32744
intro 32745
= 148 882
refl 70
law 32748
subst 32747 1 0 3917 32749
subst 32740 16596 0 16638 32750
= 1 148
subst 32752 70 5 3917 32749
subst 1569 70 0 32751 32753
mp 393 3917 32754
intro 32755
mp 192 32746 32756
mp 117 3917 32757
intro 32758
gen 32759
mp 2451 3917 32760
intro 32761
dne 32762
intro 32763
intro 32764
gen 32765
gen 32766
mp 2456 32710 32767
intro 32768
= 51 51
imp 1616 32770
= 21275 51
imp 32772 89
all 32773
imp 32774 89
imp 32775 89
imp 2797 32776
imp 32777 89
imp 1622 32778
imp 32779 89
imp 32771 32780
imp 32781 89
imp 1616 1485
= 1645 51
imp 32784 89
all 32785
imp 32786 89
imp 32787 89
imp 1644 32788
imp 32789 89
imp 1622 32790
imp 32791 89
imp 32783 32792
imp 32793 89
imp 2446 104
imp 32794 32795
all 32796
imp 505 1485
= 1583 51
imp 32799 89
all 32800
imp 32801 89
imp 32802 89
imp 1201 32803
imp 32804 89
imp 499 32805
imp 32806 89
imp 32798 32807
imp 32808 89
imp 505 721
= 1389 51
imp 32811 89
all 32812
imp 32813 89
imp 32814 89
imp 1000 32815
imp 32816 89
imp 499 32817
imp 32818 89
imp 32810 32819
imp 32820 89
imp 32821 104
imp 32809 32822
all 32823
all 32824
spec 1599 51 3917
spec 32825 216 32826
spec 32797 1 32827
spec 32796 51 32828
mp 2446 32829 3917
* 216 0
+ 32831 51
= 32832 51
imp 32833 89
imp 2797 32834
imp 32835 89
+ 32831 1
= 32837 51
imp 32838 89
imp 1859 32839
imp 32840 89
imp 32841 2446
= 21276 51
imp 32843 89
imp 1859 32844
imp 32845 89
imp 32846 2446
all 32847
= 1343 51
imp 32849 89
imp 1000 32850
imp 32851 89
imp 32852 32821
all 32853
all 32854
spec 1404 51 3917
spec 32855 216 32856
spec 32848 0 32857
spec 32842 51 32858
= 217 6
imp 32860 89
all 32861
imp 32862 89
imp 308 32863
spec 175 51 3917
spec 32864 51 32865
spec 92 51 3917
mp 20272 32866 32867
mp 2797 3917 32868
= 32832 1
+ 0 51
spec 3 51 3917
= 32832 23172
= 32831 1
* 22778 0
mul0 22778
law 32876
* 1 0
= 32831 32878
refl 32831
law 32880
subst 32879 216 22778 22827 32881
subst 32874 32875 0 32877 32882
refl 32832
law 32884
subst 32873 32831 0 32883 32885
subst 32870 32871 51 32872 32886
mp 32833 32869 32887
intro 32888
mp 32836 32859 32889
mp 32782 32830 32890
intro 32891
gen 32892
mp 2448 32769 32893
intro 32894
imp 17676 1526
imp 32896 89
imp 32897 89
imp 1445 1663
imp 32899 89
imp 32900 89
imp 32901 89
imp 1521 32902
imp 32898 32903
imp 721 32904
imp 17722 32905
imp 17706 32906
imp 1462 32907
imp 17689 32908
imp 1434 32909
imp 1429 32910
imp 17672 32911
imp 4180 1663
imp 32913 89
imp 32914 89
imp 17676 1522
imp 32916 89
imp 32917 89
imp 1449 1877
imp 32919 89
imp 32920 89
imp 32921 89
imp 32918 32922
imp 32915 32923
imp 721 32924
imp 17791 32925
imp 17775 32926
imp 17689 32927
imp 17758 32928
imp 1429 32929
imp 17672 32930
imp 17741 32931
all 32932
imp 4738 1518
imp 32934 89
imp 32935 89
imp 4180 1522
imp 32937 89
imp 32938 89
imp 17676 4181
imp 32940 89
imp 32941 89
imp 32942 89
imp 32939 32943
imp 32936 32944
imp 721 32945
imp 17874 32946
imp 17858 32947
imp 17841 32948
imp 17828 32949
imp 17672 32950
imp 17741 32951
imp 17811 32952
all 32953
all 32954
imp 4738 1522
imp 32956 89
imp 32957 89
imp 4180 1526
imp 32959 89
imp 32960 89
imp 32961 89
imp 32958 32962
imp 4188 32963
imp 721 32964
imp 17962 32965
imp 17946 32966
imp 17929 32967
imp 17912 32968
imp 17741 32969
imp 17811 32970
imp 17895 32971
all 32972
all 32973
all 32974
imp 4734 1518
imp 32976 89
imp 32977 89
imp 4185 1522
imp 32979 89
imp 32980 89
imp 32981 1530
imp 32978 32982
imp 721 32983
imp 1517 32984
imp 18032 32985
imp 18015 32986
imp 18002 32987
imp 1439 32988
imp 17895 32989
imp 17985 32990
all 32991
all 32992
all 32993
all 32994
imp 4189 1518
imp 32996 89
imp 32997 89
imp 32998 1531
imp 721 32999
imp 1517 33000
imp 18084 33001
imp 1482 33002
imp 18067 33003
imp 1439 33004
imp 1434 33005
imp 18054 33006
all 33007
all 33008
all 33009
all 33010
all 33011
spec 1546 395 3917
spec 33012 252 33013
spec 32995 127 33014
spec 32975 112 33015
spec 32955 17 33016
spec 32933 5 33017
spec 32912 1 33018
mp 1429 33019 18132
mp 1434 33020 18158
mp 1439 33021 18184
mp 1462 33022 18908
mp 1482 33023 19378
mp 1500 33024 19795
mp 1517 33025 20194
imp 6841 721
imp 19966 33027
imp 4520 33028
imp 20212 2114
imp 4920 33030
all 33031
spec 2118 2159 3917
spec 33032 309 33033
spec 33029 1 33034
mp 2158 33035 3917
mp 2278 33036 3917
mp 2391 33037 3917
mp 721 33026 33038
intro 33039
intro 33040
intro 33041
intro 33042
intro 33043
intro 33044
intro 33045
intro 33046
intro 33047
intro 33048
intro 33049
intro 33050
intro 33051
intro 33052
intro 33053
intro 33054
intro 33055
intro 33056
intro 33057
intro 33058
gen 33059
gen 33060
gen 33061
gen 33062
gen 33063
gen 33064
gen 33065
gen 33066
gen 33067
gen 33068
gen 33069
gen 33070
gen 33071
gen 33072
gen 33073
gen 33074
gen 33075
gen 33076
gen 33077
gen 33078
gen 33079
gen 33080
gen 33081
mp 2434 32895 33082
intro 33083
mp 1695 3917 3917
intro 33085
intro 33086
mp 1697 3917 33087
intro 33088
dne 33089
mp 1692 3917 3917
intro 33091
intro 33092
mp 1694 33090 33093
intro 33094
dne 33095
mp 1668 3917 3917
intro 33097
intro 33098
mp 1691 33096 33099
intro 33100
dne 33101
mp 1663 33102 3917
mp 1526 33103 3917
mp 505 33104 3917
mp 393 33105 3917
mp 1664 3917 33106
intro 33107
= 28060 511
subst 1387 17 0 3917 21399
* 309 0
= 33111 1
refl 400
law 33113
subst 19562 400 0 3917 33114
mul0 395
law 33116
subst 33112 0 400 33115 33117
subst 33109 0 17 33110 33118
mp 1662 3917 3917
intro 33120
intro 33121
mp 1694 33090 33122
intro 33123
dne 33124
mp 1442 33125 3917
subst 104 1660 400 33119 33126
mp 1664 3917 33127
intro 33128
mp 1526 33108 33129
intro 33130
dne 33131
mp 1664 3917 33132
intro 33133
* 400 1
= 33135 511
subst 1406 5 0 3917 24374
* 400 0
= 33138 1
mul0 309
law 33140
subst 33139 0 400 33115 33141
subst 33136 0 5 33137 33142
mp 1659 3917 3917
intro 33144
intro 33145
mp 1697 3917 33146
intro 33147
dne 33148
mp 1463 33149 3917
subst 104 1657 400 33143 33150
mp 1664 3917 33151
intro 33152
mp 1663 33134 33153
intro 33154
dne 33155
intro 33156
intro 33157
mp 1666 3917 33158
mp 1689 3917 3917
intro 33160
intro 33161
mp 1691 33096 33162
intro 33163
dne 33164
mp 1673 3917 3917
intro 33166
intro 33167
mp 1688 33165 33168
intro 33169
dne 33170
mp 1663 33171 3917
mp 1526 33172 3917
mp 505 33173 3917
mp 1485 33174 3917
mp 1669 3917 33175
intro 33176
= 1645 0
imp 33178 89
all 33179
imp 33180 89
imp 33181 89
imp 1644 33182
imp 33183 89
imp 1622 33184
imp 33185 89
imp 21417 33186
imp 33187 89
spec 16518 5 16519
imp 1616 1569
= 1628 5
imp 33191 89
all 33192
imp 33193 89
imp 33194 89
imp 1626 33195
imp 33196 89
imp 1622 33197
imp 33198 89
imp 33190 33199
imp 33200 89
subst 33201 112 0 3917 3917
mp 33188 33189 33202
subst 1406 5 0 33203 24374
subst 3400 5 51 3917 33204
mp 20268 20278 33205
intro 33206
dne 33207
mp 1669 3917 33208
intro 33209
mp 1526 33177 33210
intro 33211
dne 33212
mp 1669 3917 33213
intro 33214
= 33135 400
subst 1406 5 51 3917 24374
spec 53 309 3917
subst 33216 51 5 33217 33218
subst 104 1657 309 33219 33150
mp 1669 3917 33220
intro 33221
mp 1663 33215 33222
intro 33223
dne 33224
intro 33225
intro 33226
mp 1671 3917 33227
mp 1686 3917 3917
intro 33229
intro 33230
mp 1688 33165 33231
intro 33232
dne 33233
mp 1678 3917 3917
intro 33235
intro 33236
mp 1685 33234 33237
intro 33238
dne 33239
mp 1663 33240 3917
mp 1526 33241 3917
mp 1467 33242 3917
mp 393 33243 3917
mp 1674 3917 33244
intro 33245
= 28060 309
subst 1387 17 51 3917 21399
spec 53 395 3917
subst 33247 51 17 33248 33249
subst 104 1660 395 33250 33126
mp 1674 3917 33251
intro 33252
mp 1526 33246 33253
intro 33254
dne 33255
mp 1674 3917 33256
intro 33257
= 1628 0
imp 33259 89
all 33260
imp 33261 89
imp 33262 89
imp 1626 33263
imp 33264 89
imp 1622 33265
imp 33266 89
imp 22844 33267
imp 33268 89
spec 16518 17 16519
imp 1616 3227
= 2342 5
imp 33272 89
all 33273
imp 33274 89
imp 33275 89
imp 2341 33276
imp 33277 89
imp 1622 33278
imp 33279 89
imp 33271 33280
imp 33281 89
subst 33282 127 0 3917 3917
mp 33269 33270 33283
subst 1387 17 0 33284 21399
subst 3400 17 51 3917 33285
mp 20268 20278 33286
intro 33287
dne 33288
mp 1674 3917 33289
intro 33290
mp 1663 33258 33291
intro 33292
dne 33293
intro 33294
intro 33295
mp 1676 3917 33296
mp 1683 3917 3917
intro 33298
intro 33299
mp 1685 33234 33300
intro 33301
dne 33302
mp 1663 33303 3917
mp 1526 33304 3917
mp 1467 33305 3917
mp 1485 33306 3917
mp 1679 3917 33307
intro 33308
mp 1679 3917 33208
intro 33310
mp 1526 33309 33311
intro 33312
dne 33313
mp 1679 3917 33314
intro 33315
mp 1679 3917 33289
intro 33317
mp 1663 33316 33318
intro 33319
dne 33320
intro 33321
intro 33322
mp 1681 33297 33323
intro 33324
mp 1701 33228 33325
intro 33326
mp 1704 33159 33327
intro 33328
intro 33329
intro 33330
intro 33331
intro 33332
gen 33333
gen 33334
gen 33335
gen 33336
gen 33337
gen 33338
gen 33339
gen 33340
gen 33341
mp 1720 33084 33342
intro 33343
+ 70 0
= 33345 0
imp 33346 89
all 33347
imp 33348 89
imp 33349 89
imp 387 33350
imp 33351 89
imp 387 33352
imp 33353 89
imp 24899 33354
imp 33355 89
= 1583 0
imp 33357 89
all 33358
imp 33359 89
imp 33360 89
imp 1201 33361
imp 33362 89
imp 499 33363
imp 33364 89
imp 506 33365
imp 33366 89
= 1389 0
imp 33368 89
all 33369
imp 33370 89
imp 33371 89
imp 1000 33372
imp 33373 89
imp 499 33374
imp 33375 89
imp 2880 33376
imp 33377 89
imp 33378 104
imp 33367 33379
= 30557 0
imp 33381 89
all 33382
imp 33383 89
imp 33384 89
imp 30210 33385
imp 33386 89
imp 945 33387
imp 33388 89
imp 2896 33389
imp 33390 89
= 30437 0
imp 33392 89
all 33393
imp 33394 89
imp 33395 89
imp 1360 33396
imp 33397 89
imp 945 33398
imp 33399 89
imp 3958 33400
imp 33401 89
imp 33402 104
imp 33391 33403
all 33404
all 33380
all 33406
spec 1599 0 3917
spec 33407 5 33408
spec 33405 1 33409
spec 33380 0 33410
mp 1611 33411 3917
spec 33347 0 3917
mp 24950 33413 24967
intro 33414
mp 33349 24955 33415
intro 33416
intro 33417
mp 33353 24947 33418
intro 33419
mp 33356 33412 33420
intro 33421
gen 33422
gen 33423
mp 1614 33344 33424
intro 33425
= 330 127
imp 33427 89
all 33428
imp 33429 89
imp 33430 1585
imp 33431 89
imp 23382 89
imp 104 33433
= 563 252
imp 33435 89
all 33436
imp 33437 89
+ 1562 112
= 33439 252
imp 33440 89
imp 33438 33441
imp 33442 89
= 2059 395
imp 33444 89
all 33445
imp 33446 89
+ 16419 127
= 33448 395
imp 33449 89
imp 33447 33450
imp 33451 89
imp 20408 89
imp 37 33453
imp 33454 89
imp 27410 33455
imp 33452 33456
= 2301 309
imp 33458 89
all 33459
imp 33460 89
+ 21222 252
= 33462 309
imp 33463 89
imp 33461 33464
imp 33465 89
imp 10545 89
imp 1568 33467
imp 33468 89
imp 28479 33469
imp 33466 33470
all 33471
+ 1815 17
= 33473 400
imp 33474 89
imp 28490 33475
imp 33476 89
imp 28499 30574
imp 33477 33478
all 33479
all 33480
spec 28522 5 28538
spec 33481 112 33482
spec 33472 1 33483
spec 33457 17 33484
mp 33443 33485 3917
mp 30566 33486 3917
mp 33434 33487 28547
intro 33488
dne 33489
intro 33490
mp 30566 33491 30591
mp 23382 3917 33492
intro 33493
gen 33494
mp 30560 3917 33495
intro 33496
dne 33497
intro 33498
mp 30561 33499 30605
intro 33500
mp 30210 33501 30613
intro 33502
mp 945 30625 23699
mp 30564 33503 33504
intro 33505
mp 33430 3917 3917
mp 1584 33507 3917
intro 33508
mp 33432 33506 33509
mp 37 3917 33510
intro 33511
gen 33512
mp 1586 3917 33513
intro 33514
dne 33515
intro 33516
mp 1587 3917 3917
intro 33518
intro 33519
mp 1589 3917 33520
intro 33521
dne 33522
mp 1587 33517 33523
intro 33524
mp 1201 3917 3917
intro 33526
intro 33527
mp 1589 3917 33528
intro 33529
dne 33530
mp 1201 33525 33531
intro 33532
mp 1591 3917 3917
intro 33534
intro 33535
mp 1593 3917 33536
intro 33537
dne 33538
mp 499 33539 28440
mp 1590 33533 33540
mp 104 3917 33541
intro 33542
subst 2101 1 112 30526 20280
mp 1582 3917 3917
intro 33545
intro 33546
mp 1593 3917 33547
intro 33548
dne 33549
mp 505 33550 3917
subst 1569 112 1 33544 33551
mp 104 3917 33552
intro 33553
mp 1518 33543 33554
intro 33555
dne 33556
intro 33557
intro 33558
gen 33559
gen 33560
gen 33561
gen 33562
mp 1600 33426 33563
intro 33564
= 252 193
imp 33566 89
all 33567
spec 923 127 3917
= 304 329
imp 33570 89
all 33571
imp 33572 89
= 304 420
imp 33574 89
all 33575
imp 33576 89
imp 2684 308
imp 33577 33578
spec 29850 168 29851
spec 33579 127 33580
imp 97 483
spec 175 0 3917
spec 33582 17 33583
mp 28433 33584 28435
mp 33573 33581 33585
intro 30589
intro 33587
mp 1556 3917 33588
intro 33589
dne 33590
mp 1551 33586 33591
mp 2593 33569 33592
= 127 17
imp 1568 89
imp 33594 33595
imp 33596 89
= 563 6
imp 33598 89
all 33599
imp 33600 89
* 193 127
+ 33602 112
= 33603 395
imp 33604 89
imp 33601 33605
imp 33606 89
* 193 17
+ 33608 5
= 33609 395
imp 33610 89
imp 173 33611
imp 33612 89
= 1435 112
imp 33614 89
all 33615
imp 33616 89
spec 20374 17 20375
= 330 168
imp 33619 89
all 33620
imp 33621 89
* 6 112
+ 33623 17
= 33624 309
+ 58 127
= 33626 309
imp 33627 562
imp 33625 33628
imp 33622 33629
= 563 329
imp 33631 89
all 33632
imp 33633 89
* 168 5
+ 33635 112
= 33636 400
* 168 1
+ 33638 252
= 33639 400
imp 33640 204
imp 33637 33641
imp 33634 33642
all 33643
= 2059 420
imp 33645 89
all 33646
imp 33647 89
+ 29544 127
= 33649 511
= 617 511
imp 33651 204
imp 33650 33652
imp 33648 33653
all 33654
all 33655
= 598 1747
= 601 1747
imp 33658 204
imp 33657 33659
imp 597 33660
all 33661
all 33662
all 33663
= 598 2203
= 601 2203
imp 33666 204
imp 33665 33667
imp 597 33668
all 33669
all 33670
all 33671
all 33672
spec 610 395 3917
spec 33673 1 33674
spec 33664 5 33675
spec 33656 112 33676
spec 33644 17 33677
spec 33630 127 33678
mp 173 33679 3917
mp 33610 33680 3917
mp 33604 33681 3917
mp 33617 33618 33682
= 2059 168
imp 33684 89
all 33685
imp 33686 89
* 6 252
+ 33688 127
= 33689 309
+ 58 17
= 33691 309
imp 33692 20372
imp 33690 33693
imp 33687 33694
= 2301 329
imp 33696 89
all 33697
imp 33698 89
+ 33635 252
= 33700 400
+ 33638 112
= 33702 400
imp 33703 204
imp 33701 33704
imp 33699 33705
all 33706
= 2282 420
imp 33708 89
all 33709
imp 33710 89
+ 29544 395
= 33712 511
imp 33713 33652
imp 33711 33714
all 33715
all 33716
spec 33664 112 33675
spec 33717 5 33718
spec 33707 127 33719
spec 33695 17 33720
mp 33601 33721 3917
mp 33604 33722 3917
mp 33610 33723 3917
mp 29059 33683 33724
mp 33594 3917 33725
+ 33602 5
= 33603 33727
= 23587 42
imp 33729 33594
= 16635 13
imp 33731 28480
all 33732
spec 46 112 3917
spec 33733 5 33734
spec 33730 33602 33735
= 33689 1
= 33624 33691
subst 1679 127 17 33725 20410
refl 33609
law 33740
subst 33738 17 127 33739 33741
= 1 33624
subst 33743 33609 395 3917 33741
subst 11856 33609 33727 33742 33744
subst 33737 395 33727 33745 3917
mp 33728 33736 33746
mp 1568 33726 33747
intro 33748
intro 33749
mp 33610 3917 3917
intro 33751
intro 33752
mp 33612 3917 33753
intro 33754
dne 33755
mp 33610 33750 33756
intro 33757
mp 173 3917 3917
intro 33759
intro 33760
mp 33612 3917 33761
intro 33762
dne 33763
mp 173 33758 33764
intro 33765
+ 798 17
= 33767 309
imp 33768 89
imp 3839 33769
imp 33770 89
subst 33771 252 193 3917 3917
mp 33613 33766 33772
intro 33773
mp 33604 3917 3917
intro 33775
intro 33776
mp 33606 3917 33777
intro 33778
dne 33779
mp 33604 33774 33780
intro 33781
mp 33601 3917 3917
intro 33783
intro 33784
mp 33606 3917 33785
intro 33786
dne 33787
mp 33601 33782 33788
intro 33789
+ 27815 127
= 33791 309
imp 33792 89
imp 23540 33793
imp 33794 89
subst 33795 252 193 3917 3917
mp 33607 33790 33796
mp 33597 3917 33797
intro 33798
gen 33799
mp 33568 33593 33800
intro 33801
dne 33802
intro 33803
intro 33804
gen 33805
gen 33806
gen 33807
gen 33808
gen 33809
gen 33810
mp 1580 33565 33811
intro 33812
mp 1449 3917 3917
mp 505 33814 3917
intro 33815
mp 1520 3917 33816
intro 33817
intro 33818
intro 33819
intro 33820
mp 721 33821 20300
intro 33822
mp 393 33823 20322
intro 33824
mp 505 33825 20344
intro 33826
mp 1442 33827 20366
intro 33828
mp 1466 33829 20394
mp 1532 3917 33830
intro 33831
intro 20284
intro 33833
intro 33834
mp 191 33835 20425
intro 33836
mp 1485 33837 20435
intro 33838
mp 1467 33839 20445
intro 33840
mp 1442 33841 20366
mp 1532 3917 33842
intro 33843
mp 1663 33832 33844
intro 33845
dne 33846
intro 33847
mp 1445 33848 20478
mp 1532 3917 33849
intro 33850
mp 191 33835 20505
intro 33852
mp 393 33853 20322
intro 33854
mp 1467 33855 20517
intro 33856
mp 1446 33857 20527
intro 33858
mp 1466 33859 20394
mp 1532 3917 33860
intro 33861
mp 721 33821 20540
intro 33863
mp 1485 33864 20435
intro 33865
mp 505 33866 20552
intro 33867
mp 1446 33868 20527
mp 1532 3917 33869
intro 33870
mp 1663 33862 33871
intro 33872
dne 33873
mp 1532 3917 33874
intro 33875
mp 1877 33851 33876
intro 33877
dne 33878
intro 33879
mp 1449 33880 20589
mp 1532 3917 33881
intro 33882
mp 1485 33853 20610
intro 33884
mp 505 33885 20344
intro 33886
mp 1446 33887 20622
intro 33888
mp 1466 33889 20394
mp 1532 3917 33890
intro 33891
mp 1445 3917 3917
mp 393 33893 3917
intro 33894
mp 1524 3917 33895
intro 33896
intro 33897
intro 33898
intro 33899
mp 721 33900 20540
intro 33901
mp 393 33902 20635
intro 33903
mp 1467 33904 20445
intro 33905
mp 1446 33906 20622
mp 1532 3917 33907
intro 33908
mp 1663 33892 33909
intro 33910
dne 33911
intro 33912
mp 1445 33913 20478
mp 1532 3917 33914
intro 33915
mp 1466 3917 3917
mp 1442 33917 3917
intro 33918
mp 1528 3917 33919
intro 33920
intro 33921
intro 33922
intro 33923
mp 721 33924 20300
intro 33925
mp 1485 33926 20610
intro 33927
mp 1467 33928 20517
intro 33929
mp 1442 33930 20661
intro 33931
mp 1466 33932 20394
mp 1532 3917 33933
intro 33934
mp 393 33837 20635
intro 33936
mp 505 33937 20552
intro 33938
mp 1442 33939 20661
mp 1532 3917 33940
intro 33941
mp 1663 33935 33942
intro 33943
dne 33944
mp 1532 3917 33945
intro 33946
mp 1877 33916 33947
intro 33948
dne 33949
mp 1532 3917 33950
intro 33951
mp 4181 33883 33952
intro 33953
dne 33954
intro 33955
intro 33956
intro 33957
intro 33958
intro 33959
intro 33960
intro 33961
intro 33962
gen 33963
gen 33964
gen 33965
gen 33966
gen 33967
gen 33968
gen 33969
mp 1547 33813 33970
intro 33971
imp 23372 89
all 33973
imp 33974 89
imp 308 33975
spec 1355 5 3917
spec 33976 1 33977
mp 308 33978 32737
imp 30417 89
imp 30448 89
all 33981
imp 33982 89
spec 33981 1 3917
imp 1365 30448
imp 1567 30473
all 33986
imp 20988 21470
all 33988
all 33989
spec 1404 112 3917
spec 33990 17 33991
spec 33987 5 33992
spec 33985 1 33993
mp 1347 33994 3917
mp 1400 33984 33995
intro 33996
mp 33983 3917 33997
intro 33998
gen 33999
mp 1349 3917 34000
intro 34001
dne 34002
mp 33980 3917 34003
intro 34004
gen 34005
mp 1352 33979 34006
intro 34007
dne 34008
mp 1422 3917 34009
intro 34010
= 5 5
imp 191 34012
+ 59 17
= 34014 17
imp 34015 89
all 34016
imp 34017 89
imp 34018 89
imp 186 34019
imp 34020 89
imp 308 34021
imp 34022 89
imp 34013 34023
imp 34024 89
spec 1420 5 3917
intro 24374
mp 34013 3917 34027
mp 308 31212 3917
mp 3400 34029 20281
intro 34030
dne 34031
intro 34032
mp 34022 34028 34033
intro 34034
mp 34025 34026 34035
intro 34036
mp 1422 3917 34037
intro 34038
mp 192 34011 34039
intro 34040
dne 34041
gen 34042
gen 34043
mp 1424 33972 34044
intro 34045
spec 20274 17 20275
imp 186 308
imp 1259 34048
spec 29850 193 29851
spec 34049 17 34050
spec 33582 1 33583
mp 97 34052 22709
mp 483 34051 34053
mp 1000 34054 30294
mp 499 34047 34055
mp 28428 34056 33110
intro 34057
dne 34058
intro 34059
mp 1388 3917 34060
mp 1000 3917 30294
spec 1391 5 3917
mp 1344 34063 30286
intro 34064
mp 1393 34062 34065
intro 34066
intro 34067
mp 1397 34061 34068
intro 34069
intro 34070
gen 34071
gen 34072
gen 34073
gen 34074
mp 1405 34046 34075
intro 34076
imp 2889 89
all 34078
imp 34079 89
imp 29988 89
all 34081
imp 34082 89
spec 34081 5 3917
imp 1365 3045
imp 1567 30461
all 34086
imp 20988 21458
all 34088
all 34089
spec 1376 112 3917
spec 34090 17 34091
spec 34087 5 34092
spec 34085 1 34093
mp 1347 34094 3917
mp 1372 34084 34095
intro 34096
mp 34083 3917 34097
intro 34098
gen 34099
mp 1349 3917 34100
intro 34101
dne 34102
mp 34080 3917 34103
intro 34104
gen 34105
mp 1352 33979 34106
intro 34107
dne 34108
mp 1384 3917 34109
intro 34110
+ 24948 1
= 34112 17
imp 34113 89
imp 292 34114
imp 34115 89
imp 34116 89
all 34117
imp 34118 89
imp 308 34119
imp 34120 89
imp 299 34121
imp 34122 89
spec 1382 0 3917
mp 299 3917 24946
mp 34120 34125 34033
intro 34126
mp 34123 34124 34127
intro 34128
mp 1384 3917 34129
intro 34130
mp 192 34111 34131
intro 34132
dne 34133
gen 34134
gen 34135
mp 1386 34077 34136
intro 34137
mp 506 3917 34060
spec 1366 1 3917
mp 1347 34140 3917
intro 34141
intro 34142
mp 1369 34139 34143
intro 34144
intro 34145
gen 34146
gen 34147
gen 34148
gen 34149
mp 1377 34138 34150
intro 34151
spec 923 1 3917
mp 308 34153 3917
imp 2885 89
all 34155
imp 34156 89
imp 20978 89
all 34158
imp 34159 89
subst 1406 5 193 3917 24374
+ 33638 5
= 34162 127
imp 34163 89
all 34164
imp 34165 89
imp 34166 89
imp 23318 34167
imp 34168 89
imp 34169 89
all 34170
spec 735 1 3917
spec 734 17 34172
= 7 420
imp 34174 89
all 34175
imp 34176 89
+ 29544 1
= 34178 252
imp 34179 89
imp 34177 34180
imp 34181 89
imp 34182 89
all 34183
imp 34184 89
imp 34185 89
all 34186
imp 34187 89
= 7 531
imp 34189 89
all 34190
imp 34191 89
+ 421 1
= 34193 395
imp 34194 89
imp 34192 34195
imp 34196 89
imp 34197 89
all 34198
imp 34199 89
imp 34200 89
all 34201
imp 34202 89
spec 34201 1 3917
imp 615 34164
imp 34205 89
spec 34183 5 3917
mp 615 3917 3917
mp 34163 34208 3917
intro 34209
mp 34206 34207 34210
intro 34211
mp 34185 34204 34212
intro 34213
mp 34203 3917 34214
intro 34215
gen 34216
mp 34165 3917 34217
intro 34218
dne 34219
intro 34220
mp 34166 3917 3917
intro 34222
intro 34223
mp 34168 3917 34224
intro 34225
dne 34226
mp 34166 34221 34227
intro 34228
mp 23318 3917 3917
intro 34230
intro 34231
mp 34168 3917 34232
intro 34233
dne 34234
mp 23318 34229 34235
intro 34236
mp 34169 34237 3917
mp 34188 3917 34238
intro 34239
gen 34240
mp 34171 34173 34241
intro 34242
dne 34243
subst 34160 193 5 34161 34244
mp 34157 3917 34245
intro 34246
gen 34247
mp 196 34154 34248
intro 34249
dne 34250
intro 34251
gen 34252
gen 34253
mp 1356 34152 34254
intro 34255
imp 783 89
all 34257
imp 34258 89
imp 1340 34259
all 34260
imp 720 89
all 34262
imp 34263 89
ind 1340
spec 34262 51 3917
mp 287 34266 25149
intro 34267
mp 34264 34265 34268
imp 32396 89
all 34270
imp 34271 89
spec 34270 22810 3917
s 28210
+ 34274 1
= 34275 31861
imp 34276 89
all 34277
imp 34278 89
+ 31866 28210
= 17 34280
imp 34281 89
all 34282
imp 34283 89
imp 34284 89
imp 34279 34285
imp 34286 89
imp 34287 89
imp 32361 34288
imp 34289 89
imp 34290 89
imp 232 34291
imp 34292 89
imp 34293 89
all 34294
imp 34295 89
imp 34296 89
all 34297
imp 34298 89
imp 797 34299
* 112 309
s 34301
+ 34302 1
= 34303 758
imp 34304 89
all 34305
imp 34306 89
+ 763 34301
= 17 34308
imp 34309 89
all 34310
imp 34311 89
imp 34312 89
imp 34307 34313
imp 34314 89
imp 34315 89
imp 31652 34316
imp 34317 89
imp 34318 89
imp 232 34319
imp 34320 89
imp 34321 89
all 34322
imp 34323 89
imp 34324 89
all 34325
imp 34326 89
imp 2500 34327
all 34328
spec 1248 17 3917
spec 34329 5 34330
spec 34300 1 34331
mp 831 34332 3917
mp 1245 34273 34333
intro 34334
mp 34272 3917 34335
intro 34336
gen 34337
mp 1339 3917 34338
intro 34339
dne 34340
intro 34341
gen 34342
mp 34261 34269 34343
gen 34344
mp 1342 34256 34345
intro 34346
imp 296 89
spec 198 1 3917
mp 192 34349 3917
imp 503 191
imp 2500 571
imp 34352 89
imp 34353 89
all 34354
imp 34355 89
imp 499 34356
imp 495 34357
imp 34358 89
imp 2880 34359
imp 34360 89
imp 34361 89
imp 34351 34362
imp 34363 89
imp 34364 89
all 34365
imp 34366 89
imp 1439 191
imp 399 2624
all 34369
all 34370
imp 34371 436
imp 34372 89
imp 34373 89
imp 232 34374
imp 34375 89
imp 34376 89
all 34377
imp 34378 89
imp 34379 89
all 34380
imp 34381 89
= 330 691
imp 34383 89
all 34384
imp 34385 89
imp 34386 89
imp 451 34387
imp 34388 89
imp 34389 89
imp 34382 34390
imp 34391 89
imp 34392 89
all 34393
imp 34394 89
imp 387 34395
imp 2606 34396
imp 34397 89
imp 394 34398
imp 34399 89
imp 34400 89
imp 34368 34401
imp 34402 89
imp 34403 89
all 34404
imp 34405 89
= 1265 691
imp 34407 89
all 34408
imp 34409 89
imp 34410 89
imp 1263 34411
imp 34412 89
imp 34413 89
imp 34382 34414
imp 34415 89
imp 34416 89
all 34417
imp 34418 89
imp 1259 34419
imp 2606 34420
imp 34421 89
imp 1255 34422
imp 34423 89
imp 34424 89
imp 34368 34425
imp 34426 89
imp 34427 89
all 34428
imp 34429 89
spec 1291 17 3917
imp 391 89
imp 1117 89
imp 34433 1360
spec 486 17 3917
spec 34434 51 34435
mp 34432 34436 3917
mp 383 34431 34437
spec 34430 1 34438
subst 34406 193 5 34161 34439
mp 34367 3917 34440
intro 34441
gen 34442
mp 196 34350 34443
intro 34444
dne 34445
mp 1335 3917 34446
intro 34447
spec 1333 0 3917
imp 391 297
imp 31718 863
imp 34451 89
imp 34452 89
all 34453
imp 34454 89
imp 308 34455
imp 383 34456
imp 34457 89
imp 299 34458
imp 34459 89
imp 34460 89
imp 34450 34461
imp 34462 89
spec 1328 5 3917
subst 34463 0 1 20281 34464
mp 376 34449 34465
intro 34466
mp 1335 3917 34467
intro 34468
mp 192 34448 34469
intro 34470
dne 34471
mp 1335 3917 34472
intro 34473
imp 391 34463
spec 1331 5 3917
spec 34475 1 34476
mp 296 34477 3917
mp 376 34449 34478
intro 34479
mp 1335 3917 34480
intro 34481
mp 34348 34474 34482
intro 34483
dne 34484
gen 34485
gen 34486
mp 1337 34347 34487
intro 34488
mp 298 3917 24946
spec 181 51 3917
imp 121 1253
imp 383 34492
imp 108 1253
imp 303 34494
all 34495
spec 125 216 3917
spec 34496 5 34497
spec 34493 51 34498
mp 303 34499 3917
mp 296 34500 3917
mp 2792 34491 34501
intro 34502
dne 34503
intro 34504
intro 34505
mp 370 34125 34506
intro 34507
mp 373 34490 34508
intro 34509
intro 34510
gen 34511
gen 34512
mp 1332 34489 34513
intro 34514
mp 1297 3917 24946
mp 1298 3917 24946
spec 181 0 3917
= 2 0
imp 34519 89
all 34520
imp 34521 89
imp 97 308
imp 1302 34523
spec 29850 0 29851
spec 34524 0 34525
mp 1302 34526 3917
spec 92 0 3917
mp 34522 34527 34528
mp 1302 34518 34529
intro 34530
dne 34531
intro 34532
intro 34533
mp 1322 34517 34534
intro 34535
mp 1325 34516 34536
intro 34537
gen 34538
mp 1329 34515 34539
intro 34540
s 6
= 34542 0
imp 34543 191
= 304 256
imp 34545 89
all 34546
imp 34547 89
= 8 1264
imp 34549 89
all 34550
imp 34551 89
s 1264
+ 34553 1
= 34554 452
imp 34555 89
all 34556
imp 34557 89
imp 34558 89
imp 34552 34559
imp 34560 89
imp 34561 89
imp 447 34562
imp 34563 89
imp 34564 89
all 34565
imp 34566 89
imp 34548 34567
imp 383 34568
imp 34569 89
imp 34544 34570
imp 34571 89
imp 34572 89
imp 392 34573
imp 34574 89
imp 34575 89
all 34576
imp 34577 89
imp 1289 34578
all 34579
imp 296 191
imp 24038 191
= 217 355
imp 34583 89
all 34584
imp 34585 89
imp 34586 89
imp 1296 34587
imp 34588 89
imp 34589 89
imp 831 34590
imp 34591 89
imp 34592 89
all 34593
imp 34594 89
imp 20272 34595
imp 303 34596
imp 34597 89
imp 34582 34598
imp 34599 89
imp 34600 89
imp 34581 34601
imp 34602 89
imp 34603 89
all 34604
imp 34605 89
ind 1289
imp 24038 297
= 217 1307
imp 34609 89
all 34610
imp 34611 89
imp 34612 89
imp 1296 34613
imp 34614 89
imp 34615 89
imp 720 34616
imp 34617 89
imp 34618 89
all 34619
imp 34620 89
imp 20272 34621
imp 1253 34622
imp 34623 89
imp 34608 34624
imp 34625 89
imp 34626 89
imp 1297 34627
imp 34628 89
spec 34604 0 3917
spec 378 1 3917
spec 377 51 34631
mp 1253 34632 3917
mp 34629 34630 34633
intro 34634
mp 34606 34607 34635
= 256 0
imp 34637 191
= 304 1264
imp 34639 89
all 34640
imp 34641 89
= 8 756
imp 34643 89
all 34644
imp 34645 89
s 756
+ 34647 1
= 34648 253
imp 34649 89
all 34650
imp 34651 89
imp 34652 89
imp 34646 34653
imp 34654 89
imp 34655 89
imp 2500 34656
imp 34657 89
imp 34658 89
all 34659
imp 34660 89
imp 34642 34661
imp 495 34662
imp 34663 89
imp 34638 34664
imp 34665 89
imp 34666 89
imp 34351 34667
imp 34668 89
imp 34669 89
all 34670
imp 34671 89
= 168 0
imp 34673 191
= 8 420
imp 34675 89
all 34676
imp 34677 89
+ 756 1
= 34679 253
imp 34680 89
all 34681
imp 34682 89
imp 34683 89
imp 34678 34684
imp 34685 89
imp 34686 89
imp 2500 34687
imp 34688 89
imp 34689 89
all 34690
imp 34691 89
imp 33573 34692
imp 495 34693
imp 34694 89
imp 34674 34695
imp 34696 89
imp 34697 89
imp 34351 34698
imp 34699 89
imp 34700 34692
imp 33573 34701
imp 495 34702
imp 34403 34395
imp 387 34704
imp 2606 34705
all 34706
spec 478 17 3917
spec 34707 6 34708
spec 34703 1 34709
mp 383 34710 3917
spec 483 5 3917
mp 1259 34711 34712
mp 1286 34713 3917
= 1264 0
imp 34715 191
= 304 756
imp 34717 89
all 34718
imp 34719 89
= 8 31859
imp 34721 89
all 34722
imp 34723 89
s 31859
+ 34725 1
= 34726 691
imp 34727 89
all 34728
imp 34729 89
imp 34730 89
imp 34724 34731
imp 34732 89
imp 34733 89
imp 34382 34734
imp 34735 89
imp 34736 89
all 34737
imp 34738 89
imp 34720 34739
imp 2606 34740
imp 34741 89
imp 34716 34742
imp 34743 89
imp 34744 89
imp 34368 34745
imp 34746 89
imp 34747 89
all 34748
imp 34749 89
imp 503 1254
imp 34637 1254
imp 31855 527
all 34753
all 34754
imp 34755 31875
imp 34756 89
imp 34757 89
imp 232 34758
imp 34759 89
imp 34760 89
all 34761
imp 34762 89
imp 34763 89
all 34764
imp 34765 89
imp 34766 34656
imp 34767 89
imp 34768 89
all 34769
imp 34770 89
imp 34642 34771
imp 495 34772
imp 34773 89
imp 34752 34774
imp 34775 89
imp 34776 89
imp 34751 34777
imp 34778 89
spec 34748 6 3917
imp 1439 34673
imp 191 34673
imp 30807 32477
imp 34783 89
imp 34784 89
imp 232 34785
imp 34786 89
imp 34787 89
all 34788
imp 34789 89
imp 34790 89
all 34791
imp 34792 89
= 169 691
imp 34794 89
all 34795
imp 34796 89
imp 34797 89
imp 204 34798
imp 34799 89
imp 34800 89
imp 34793 34801
imp 34802 89
imp 34803 89
all 34804
imp 34805 89
imp 308 34806
imp 2606 34807
imp 34808 89
imp 34782 34809
imp 34810 89
imp 34811 89
imp 34781 34812
imp 34813 89
= 27098 1264
imp 34815 89
all 34816
imp 34817 89
+ 28208 1
= 34819 5
imp 34820 89
all 34821
imp 34822 89
= 8 28208
imp 34824 89
all 34825
imp 34826 89
= 452 1
imp 34827 34828
imp 34823 34829
spec 214 798 3917
spec 34830 256 34831
= 34648 5
imp 34833 89
all 34834
imp 34835 89
imp 34836 89
imp 34837 34646
spec 490 256 3917
spec 34838 798 34839
mp 34559 34840 3917
mp 34818 34832 34841
mp 1269 34842 3917
imp 752 416
all 34844
all 34845
= 34275 758
imp 34847 89
all 34848
imp 34849 89
+ 763 28210
= 17 34851
imp 34852 89
all 34853
imp 34854 89
imp 34855 89
imp 34850 34856
imp 34857 89
imp 34858 89
imp 34846 34859
imp 34860 89
imp 34861 89
imp 232 34862
imp 34863 89
imp 34864 89
all 34865
imp 34866 89
imp 34867 89
all 34868
imp 34869 89
imp 34766 34814
imp 2606 34871
imp 1434 393
= 169 310
imp 34874 89
all 34875
imp 34876 89
imp 34877 89
imp 204 34878
imp 34879 89
imp 34880 89
imp 32533 34881
imp 34882 89
imp 34883 89
all 34884
imp 34885 89
imp 308 34886
imp 29181 34887
imp 34888 89
imp 855 34889
imp 34890 89
imp 34891 89
imp 34873 34892
imp 34893 89
imp 34382 34894
imp 29181 34895
all 34896
spec 880 112 3917
spec 34897 6 34898
spec 34872 798 34899
mp 495 34900 3917
= 34303 31861
imp 34902 89
all 34903
imp 34904 89
+ 31866 34301
= 17 34906
imp 34907 89
all 34908
imp 34909 89
imp 34910 89
imp 34905 34911
imp 34912 89
imp 34913 89
imp 34755 34914
imp 34915 89
imp 34916 89
imp 232 34917
imp 34918 89
imp 34919 89
all 34920
imp 34921 89
imp 34922 89
all 34923
imp 34924 89
imp 558 34925
= 30810 758
imp 34927 89
all 34928
imp 34929 89
+ 763 30808
= 17 34931
imp 34932 89
all 34933
imp 34934 89
imp 34935 89
imp 34930 34936
imp 34937 89
imp 34938 89
imp 32508 34939
imp 34940 89
imp 34941 89
imp 232 34942
imp 34943 89
imp 34944 89
all 34945
imp 34946 89
imp 34947 89
all 34948
imp 34949 89
imp 34382 34950
all 34951
spec 1248 112 3917
spec 34952 5 34953
spec 34926 1 34954
mp 447 34955 3917
mp 34870 34901 34956
subst 34814 798 256 34843 34957
mp 34779 34780 34958
intro 34959
mp 34750 3917 34960
intro 34961
imp 34637 393
imp 558 34656
imp 34964 89
imp 34965 89
all 34966
imp 34967 89
imp 34642 34968
imp 495 34969
imp 34970 89
imp 34963 34971
imp 34972 89
imp 34973 89
imp 504 34974
imp 34975 89
spec 34748 5 3917
imp 34715 505
imp 2651 34734
imp 34979 89
imp 34980 89
all 34981
imp 34982 89
imp 34720 34983
imp 2606 34984
imp 34985 89
imp 34978 34986
imp 34987 89
imp 34988 89
imp 2607 34989
imp 34990 89
imp 34652 34991
imp 34646 34992
imp 558 34993
imp 34720 34994
imp 2606 34995
= 304 31859
imp 34997 89
all 34998
imp 34999 89
= 756 0
imp 35001 393
= 8 28743
imp 35003 89
all 35004
imp 35005 89
s 28743
+ 35007 1
= 35008 310
imp 35009 89
all 35010
imp 35011 89
imp 35012 89
imp 35006 35013
imp 35014 89
imp 35015 89
imp 32533 35016
imp 35017 89
imp 35018 89
all 35019
imp 35020 89
imp 35000 35021
imp 29181 35022
imp 35023 89
imp 35002 35024
imp 35025 89
imp 35026 89
imp 34873 35027
imp 35028 89
imp 34730 35029
imp 34724 35030
imp 34382 35031
imp 35000 35032
imp 29181 35033
all 35034
= 330 310
imp 35036 89
all 35037
imp 35038 89
imp 1429 393
= 563 401
imp 35041 89
all 35042
imp 35043 89
imp 35044 89
imp 562 35045
imp 35046 89
imp 35047 89
imp 31180 35048
imp 35049 89
imp 35050 89
all 35051
imp 35052 89
imp 499 35053
imp 29260 35054
imp 35055 89
imp 506 35056
imp 35057 89
imp 35058 89
imp 35040 35059
imp 35060 89
imp 35039 35061
imp 451 35062
imp 29330 35063
imp 499 35064
imp 29260 35065
all 35066
all 35067
spec 592 112 3917
spec 35068 256 35069
spec 35035 5 35070
spec 34996 1 35071
mp 495 35072 3917
spec 483 168 3917
mp 34642 35073 35074
mp 447 35075 3917
= 330 1264
imp 35077 89
all 35078
imp 35079 89
= 25 420
imp 35081 89
all 35082
imp 35083 89
imp 2684 108
imp 35084 35085
spec 125 1 3917
spec 124 168 35087
spec 35086 256 35088
mp 1263 35089 3917
spec 102 168 3917
mp 35080 35090 35091
mp 34552 35076 35092
mp 34558 35093 3917
mp 34976 34977 35094
intro 35095
mp 34750 3917 35096
intro 35097
mp 34559 34962 35098
intro 35099
dne 35100
intro 35101
mp 1269 3917 3917
intro 35103
intro 35104
mp 1271 3917 35105
intro 35106
dne 35107
mp 1269 35102 35108
intro 35109
mp 1263 3917 3917
intro 35111
intro 35112
mp 1271 3917 35113
intro 35114
dne 35115
mp 1263 35110 35116
intro 35117
mp 1272 3917 3917
intro 35119
intro 35120
mp 1274 3917 35121
intro 35122
dne 35123
mp 1272 35118 35124
intro 35125
mp 447 3917 3917
intro 35127
intro 35128
mp 1274 3917 35129
intro 35130
dne 35131
mp 447 35126 35132
intro 35133
mp 1275 35134 3917
mp 34750 3917 35135
intro 35136
gen 35137
mp 1277 34714 35138
intro 35139
dne 35140
mp 34672 3917 35141
intro 35142
gen 35143
mp 1288 3917 35144
intro 35145
dne 35146
intro 35147
gen 35148
mp 34580 34636 35149
intro 35150
gen 35151
mp 1292 34541 35152
intro 35153
* 127 395
s 35155
+ 35156 1
= 35157 31861
imp 35158 89
all 35159
imp 35160 89
+ 31866 35155
= 17 35162
imp 35163 89
all 35164
imp 35165 89
imp 35166 89
imp 35161 35167
imp 35168 89
imp 35169 89
imp 32361 35170
imp 35171 89
imp 35172 89
imp 232 35173
imp 35174 89
imp 35175 89
all 35176
imp 35177 89
imp 35178 89
all 35179
imp 35180 89
* 252 309
s 35182
+ 35183 1
= 35184 28745
imp 35185 89
all 35186
imp 35187 89
+ 28750 35182
= 17 35189
imp 35190 89
all 35191
imp 35192 89
imp 35193 89
imp 35188 35194
imp 35195 89
imp 35196 89
imp 32464 35197
imp 35198 89
imp 35199 89
imp 232 35200
imp 35201 89
imp 35202 89
all 35203
imp 35204 89
imp 35205 89
all 35206
imp 35207 89
= 7 958
imp 35209 89
all 35210
imp 35211 89
* 1 958
+ 35213 5
= 395 35214
imp 35215 89
all 35216
imp 35217 89
imp 35218 89
imp 35212 35219
imp 35220 89
imp 35221 251
imp 28737 35222
all 35223
all 35224
imp 35225 89
imp 35196 35226
imp 35227 89
imp 35228 89
all 35229
imp 35230 89
imp 35231 89
all 35232
imp 1084 251
imp 28820 35234
all 35235
all 35236
imp 35237 89
imp 28839 35238
imp 35239 89
imp 35240 89
all 35241
imp 35242 89
imp 35243 89
all 35244
imp 35245 89
= 511 1154
imp 35247 89
all 35248
imp 35249 89
imp 35250 89
imp 1152 35251
imp 35252 89
imp 35253 251
imp 399 35254
all 35255
all 35256
imp 35257 89
imp 435 35258
imp 35259 89
imp 35260 89
all 35261
imp 35262 89
imp 35263 89
all 35264
imp 35265 89
all 35266
all 35267
spec 1177 5 3917
spec 35268 1 35269
spec 1175 329 35270
spec 35246 28186 35271
* 395 400
s 35273
+ 35274 1
= 35275 28826
imp 35276 89
all 35277
imp 35278 89
+ 28831 35273
= 17 35280
imp 35281 89
all 35282
imp 35283 89
imp 35284 89
imp 35279 35285
imp 35286 89
imp 35287 89
imp 32577 35288
imp 35289 89
imp 35290 89
imp 232 35291
imp 35292 89
imp 35293 89
all 35294
imp 35295 89
imp 35296 89
all 35297
imp 35298 89
imp 30883 29198
all 35300
all 35301
* 309 511
s 35303
+ 35304 1
= 35305 30889
imp 35306 89
all 35307
imp 35308 89
+ 30894 35303
= 17 35310
imp 35311 89
all 35312
imp 35313 89
imp 35314 89
imp 35309 35315
imp 35316 89
imp 35317 89
imp 35302 35318
imp 35319 89
imp 35320 89
imp 232 35321
imp 35322 89
imp 35323 89
all 35324
imp 35325 89
imp 35326 89
all 35327
imp 35328 89
= 112 225
imp 35330 89
all 35331
imp 35332 89
imp 35333 89
imp 223 35334
imp 35335 89
= 252 244
imp 35337 89
all 35338
imp 35339 89
imp 35340 89
imp 242 35341
imp 35342 89
= 252 2616
imp 35344 89
all 35345
imp 35346 89
imp 35347 89
imp 2615 35348
imp 35349 89
imp 35343 35350
imp 28820 35351
all 35352
all 35353
= 112 35280
imp 35355 89
all 35356
imp 35357 89
imp 35358 89
imp 35279 35359
imp 35360 89
imp 35361 89
imp 35354 35362
imp 35363 89
imp 35364 89
imp 35336 35365
imp 35366 89
imp 35367 89
all 35368
imp 35369 89
spec 35327 5 3917
spec 35368 1 3917
= 217 23575
imp 35373 89
all 35374
imp 35375 89
* 1 23575
+ 35377 51
= 127 35378
imp 35379 89
all 35380
imp 35381 89
imp 35382 89
imp 35376 35383
imp 35384 89
= 304 748
imp 35386 89
all 35387
imp 35388 89
= 304 2281
imp 35390 89
all 35391
imp 35392 89
= 7 23553
imp 35394 89
all 35395
imp 35396 89
* 1 23553
+ 35398 5
= 252 35399
imp 35400 89
all 35401
imp 35402 89
imp 35403 89
imp 35397 35404
imp 35405 89
= 7 23663
imp 35407 89
all 35408
imp 35409 89
* 1 23663
+ 35411 5
= 112 35412
imp 35413 89
all 35414
imp 35415 89
imp 35416 89
imp 35410 35417
imp 35418 89
imp 35406 35419
imp 35393 35420
spec 35224 0 3917
spec 35421 51 35422
spec 483 252 3917
mp 35389 35423 35424
mp 35385 35425 3917
mp 232 3917 35426
imp 5723 89
* 256 252
s 35429
= 514 35430
imp 35431 89
all 35432
imp 35433 89
* 1 35430
+ 35435 512
= 395 35436
imp 35437 89
all 35438
imp 35439 89
imp 35440 89
imp 35434 35441
imp 35442 89
+ 256 1
= 35444 2952
imp 35445 89
all 35446
imp 35447 89
= 1265 1745
imp 35449 89
all 35450
imp 35451 89
* 1264 395
s 35453
= 7 35454
imp 35455 89
all 35456
imp 35457 89
* 1 35454
+ 35459 5
= 309 35460
imp 35461 89
all 35462
imp 35463 89
imp 35464 89
imp 35458 35465
imp 35466 89
* 1264 127
s 35468
= 7 35469
imp 35470 89
all 35471
imp 35472 89
* 1 35469
+ 35474 5
= 252 35475
imp 35476 89
all 35477
imp 35478 89
imp 35479 89
imp 35473 35480
imp 35481 89
imp 35467 35482
imp 35452 35483
* 1 400
imp 1161 35221
imp 30883 35486
all 35487
spec 35488 6 3917
spec 35484 35485 35489
= 1265 6
imp 35491 89
all 35492
imp 35493 89
imp 3839 35494
spec 175 6 3917
spec 35495 309 35496
mp 2551 35497 3917
mp 35448 35490 35498
* 329 395
s 35500
= 7 35501
imp 35502 89
all 35503
imp 35504 89
* 1 35501
+ 35506 5
= 309 35507
imp 35508 89
all 35509
imp 35510 89
imp 35511 89
imp 35505 35512
imp 35513 89
= 2611 35454
imp 35515 89
all 35516
imp 35517 89
+ 35459 2609
= 309 35519
imp 35520 89
all 35521
imp 35522 89
imp 35523 89
imp 35518 35524
imp 35525 89
imp 35514 35526
imp 28509 35527
* 256 309
s 35529
= 29185 35530
imp 35531 89
all 35532
imp 35533 89
* 1 35530
+ 35535 29183
= 400 35536
imp 35537 89
all 35538
imp 35539 89
imp 35540 89
imp 35534 35541
imp 35542 89
imp 1161 35543
imp 16379 35544
all 35545
spec 35546 5 3917
spec 35528 1 35547
mp 2551 35548 3917
all 35488
imp 30934 1194
all 35551
all 35552
= 330 1745
imp 35554 89
all 35555
imp 35556 89
imp 683 35514
imp 35557 35558
imp 35553 35559
* 168 511
s 35561
= 7 35562
imp 35563 89
all 35564
imp 35565 89
* 1 35562
+ 35567 5
= 1747 35568
imp 35569 89
all 35570
imp 35571 89
imp 35572 89
imp 35566 35573
imp 35574 89
imp 35575 1161
imp 21920 35576
all 35577
all 35578
imp 35221 1161
imp 30883 35580
imp 35579 35581
all 35582
* 168 1747
s 35584
= 7 35585
imp 35586 89
all 35587
imp 35588 89
* 1 35585
+ 35590 5
= 2203 35591
imp 35592 89
all 35593
imp 35594 89
imp 35595 89
imp 35589 35596
imp 35597 89
imp 35598 1193
imp 1069 35599
all 35600
all 35601
imp 1084 1193
imp 1201 35603
imp 35602 35604
all 35605
all 35606
* 168 2203
s 35608
= 7 35609
imp 35610 89
all 35611
imp 35612 89
* 1 35609
+ 35614 5
= 1721 35615
imp 35616 89
all 35617
imp 35618 89
imp 35619 89
imp 35613 35620
imp 35621 89
= 1747 1077
imp 35623 89
all 35624
imp 35625 89
imp 35626 89
imp 1075 35627
imp 35628 89
imp 35622 35629
imp 1069 35630
all 35631
all 35632
= 400 1125
imp 35634 89
all 35635
imp 35636 89
imp 35637 89
imp 1123 35638
imp 35639 89
imp 35640 35575
imp 1201 35641
imp 35633 35642
all 35643
all 35644
all 35645
* 168 1721
s 35647
= 7 35648
imp 35649 89
all 35650
imp 35651 89
* 1 35648
+ 35653 5
= 2161 35654
imp 35655 89
all 35656
imp 35657 89
imp 35658 89
imp 35652 35659
imp 35660 89
imp 35661 1084
imp 1069 35662
all 35663
all 35664
imp 1208 35598
imp 1201 35666
imp 35665 35667
all 35668
all 35669
all 35670
all 35671
= 2159 1186
imp 35673 89
all 35674
imp 35675 89
imp 35676 89
imp 1184 35677
imp 35678 89
imp 35679 1084
imp 1069 35680
all 35681
all 35682
= 1721 1077
imp 35684 89
all 35685
imp 35686 89
imp 35687 89
imp 1075 35688
imp 35689 89
imp 1208 35690
imp 1201 35691
imp 35683 35692
all 35693
all 35694
all 35695
all 35696
all 35697
spec 1217 252 3917
spec 35698 127 35699
spec 35672 112 35700
spec 35646 17 35701
spec 35607 2281 35702
spec 35583 5 35703
spec 35560 1 35704
mp 35550 35705 3917
mp 28737 35706 3917
mp 251 35707 3917
mp 35221 35549 35708
mp 35443 35499 35709
intro 35710
= 25 400
imp 35712 89
all 35713
imp 35714 89
imp 1570 3839
imp 121 35716
spec 210 5 3917
spec 35717 309 35718
spec 24461 309 24462
mp 28737 35720 3917
mp 35715 35719 35721
mp 35428 35722 3917
mp 2551 35711 35723
mp 526 3917 35724
intro 35725
* 17 1747
s 35727
+ 35728 1
* 34542 127
s 35730
= 35729 35731
imp 35732 89
all 35733
imp 35734 89
* 1 35731
+ 35736 35727
= 252 35737
imp 35738 89
all 35739
imp 35740 89
imp 35741 89
imp 35735 35742
imp 35743 89
subst 1406 5 309 3917 24374
* 30938 127
s 35746
= 2611 35747
imp 35748 89
all 35749
imp 35750 89
* 1 35747
+ 35752 2609
= 252 35753
imp 35754 89
all 35755
imp 35756 89
imp 35757 89
imp 35751 35758
imp 35759 89
* 2952 112
s 35761
= 7 35762
imp 35763 89
all 35764
imp 35765 89
* 1 35762
+ 35767 5
= 127 35768
imp 35769 89
all 35770
imp 35771 89
imp 35772 89
imp 35766 35773
imp 35774 89
= 2282 35762
imp 35776 89
all 35777
imp 35778 89
+ 35767 309
= 127 35780
imp 35781 89
all 35782
imp 35783 89
imp 35784 89
imp 35779 35785
imp 35786 89
* 1745 127
s 35788
= 2953 35789
imp 35790 89
all 35791
imp 35792 89
* 1 35789
+ 35794 400
= 252 35795
imp 35796 89
all 35797
imp 35798 89
imp 35799 89
imp 35793 35800
imp 35801 89
= 7 35789
imp 35803 89
all 35804
imp 35805 89
+ 35794 5
= 252 35807
imp 35808 89
all 35809
imp 35810 89
imp 35811 89
imp 35806 35812
imp 35813 89
imp 35814 11856
imp 35802 35815
* 1748 252
s 35817
= 169 35818
imp 35819 89
all 35820
imp 35821 89
* 1 35818
+ 35823 17
= 395 35824
imp 35825 89
all 35826
imp 35827 89
imp 35828 89
imp 35822 35829
imp 35830 89
= 7 35818
imp 35832 89
all 35833
imp 35834 89
+ 35823 5
= 395 35836
imp 35837 89
all 35838
imp 35839 89
imp 35840 89
imp 35835 35841
imp 35842 89
imp 35843 104
imp 35831 35844
all 35845
= 169 35501
imp 35847 89
all 35848
imp 35849 89
+ 35506 17
= 309 35851
imp 35852 89
all 35853
imp 35854 89
imp 35855 89
imp 35850 35856
imp 35857 89
imp 35514 104
imp 35858 35859
all 35860
all 35861
= 400 664
imp 35863 89
all 35864
imp 35865 89
imp 35866 89
imp 662 35867
imp 35868 89
= 400 676
imp 35870 89
all 35871
imp 35872 89
imp 35873 89
imp 675 35874
imp 35875 89
imp 35876 104
imp 35869 35877
all 35878
all 35879
all 35880
spec 689 112 3917
spec 35881 17 35882
spec 35862 309 35883
spec 35846 395 35884
spec 35816 1 35885
* 2952 252
s 35887
= 2282 35888
imp 35889 89
all 35890
imp 35891 89
* 1 35888
+ 35893 309
= 395 35894
imp 35895 89
all 35896
imp 35897 89
imp 35898 89
imp 35892 35899
imp 35900 89
= 2953 2952
imp 35902 89
all 35903
imp 35904 89
* 1745 395
s 35906
= 7 35907
imp 35908 89
all 35909
imp 35910 89
* 1 35907
+ 35912 5
= 309 35913
imp 35914 89
all 35915
imp 35916 89
imp 35917 89
imp 35911 35918
imp 35919 89
imp 35920 35814
imp 22663 35921
spec 35488 309 3917
spec 35922 395 35923
spec 92 2281 3917
mp 35905 35924 35925
mp 35901 35926 3917
mp 35787 35886 35927
= 169 1002
imp 35929 89
all 35930
imp 35931 89
* 1 1002
+ 35933 17
= 252 35934
imp 35935 89
all 35936
imp 35937 89
imp 35938 89
imp 35932 35939
imp 35940 89
subst 35941 5 309 3917 3917
mp 35775 35928 35942
subst 35760 395 1 35943 3917
subst 35744 309 5 35745 35944
mp 526 3917 35945
intro 35946
mp 35428 35726 35947
intro 35948
dne 35949
intro 35950
intro 35951
gen 35952
gen 35953
mp 32464 3917 35954
mp 35196 35955 3917
intro 35956
mp 35199 35427 35957
intro 35958
mp 35202 35372 35959
intro 35960
mp 35370 35371 35961
intro 35962
intro 35963
mp 35225 3917 3917
intro 35965
intro 35966
mp 35227 3917 35967
intro 35968
dne 35969
mp 35225 35964 35970
intro 35971
mp 35196 3917 3917
intro 35973
intro 35974
mp 35227 3917 35975
intro 35976
dne 35977
mp 35196 35972 35978
intro 35979
mp 35228 35980 3917
mp 35329 3917 35981
intro 35982
gen 35983
mp 35230 3917 35984
intro 35985
dne 35986
mp 35299 3917 35987
intro 35988
gen 35989
mp 35233 35272 35990
intro 35991
dne 35992
intro 35993
mp 435 3917 3917
intro 35995
intro 35996
mp 821 3917 35997
intro 35998
dne 35999
mp 435 35994 36000
intro 36001
mp 820 3917 3917
intro 36003
intro 36004
mp 821 3917 36005
intro 36006
dne 36007
mp 820 36002 36008
intro 36009
mp 822 3917 3917
intro 36011
intro 36012
mp 824 3917 36013
intro 36014
dne 36015
mp 822 36010 36016
intro 36017
mp 232 3917 3917
intro 36019
intro 36020
mp 824 3917 36021
intro 36022
dne 36023
mp 232 36018 36024
intro 36025
mp 825 36026 3917
mp 35208 3917 36027
intro 36028
gen 36029
mp 827 3917 36030
intro 36031
dne 36032
mp 35181 3917 36033
intro 36034
gen 36035
mp 830 3917 36036
intro 36037
dne 36038
intro 36039
gen 36040
gen 36041
gen 36042
mp 1249 35154 36043
intro 36044
* 329 309
s 36046
= 7 36047
imp 36048 89
all 36049
imp 36050 89
* 1 36047
+ 36052 5
= 400 36053
imp 36054 89
all 36055
imp 36056 89
imp 36057 89
imp 36051 36058
imp 36059 89
imp 36060 89
all 36061
imp 1193 89
all 36063
imp 36064 89
= 1747 244
imp 36066 89
all 36067
imp 36068 89
imp 36069 89
imp 242 36070
imp 36071 89
imp 36072 89
all 36073
imp 36074 89
all 36075
spec 746 395 3917
spec 36076 252 36077
spec 36065 5 36078
= 169 36047
imp 36080 89
all 36081
imp 36082 89
+ 36052 17
= 400 36084
imp 36085 89
all 36086
imp 36087 89
imp 36088 89
imp 36083 36089
imp 36090 89
* 420 400
s 36092
= 7 36093
imp 36094 89
all 36095
imp 36096 89
* 1 36093
+ 36098 5
= 511 36099
imp 36100 89
all 36101
imp 36102 89
imp 36103 89
imp 36097 36104
imp 36105 89
= 169 961
imp 36107 89
all 36108
imp 36109 89
* 1 961
+ 36111 17
= 395 36112
imp 36113 89
all 36114
imp 36115 89
imp 36116 89
imp 36110 36117
imp 36118 89
= 7 961
imp 36120 89
all 36121
imp 36122 89
+ 36111 5
= 395 36124
imp 36125 89
all 36126
imp 36127 89
imp 36128 89
imp 36123 36129
imp 36130 89
* 420 395
s 36132
= 169 36133
imp 36134 89
all 36135
imp 36136 89
* 1 36133
+ 36138 17
= 309 36139
imp 36140 89
all 36141
imp 36142 89
imp 36143 89
imp 36137 36144
imp 36145 89
= 7 36133
imp 36147 89
all 36148
imp 36149 89
+ 36138 5
= 309 36151
imp 36152 89
all 36153
imp 36154 89
imp 36155 89
imp 36150 36156
imp 36157 89
imp 36158 104
imp 36146 36159
* 531 309
s 36161
= 169 36162
imp 36163 89
all 36164
imp 36165 89
* 1 36162
+ 36167 17
= 400 36168
imp 36169 89
all 36170
imp 36171 89
imp 36172 89
imp 36166 36173
imp 36174 89
= 7 36162
imp 36176 89
all 36177
imp 36178 89
+ 36167 5
= 400 36180
imp 36181 89
all 36182
imp 36183 89
imp 36184 89
imp 36179 36185
imp 36186 89
imp 36187 104
imp 36175 36188
all 36189
* 329 400
s 36191
= 169 36192
imp 36193 89
all 36194
imp 36195 89
* 1 36192
+ 36197 17
= 511 36198
imp 36199 89
all 36200
imp 36201 89
imp 36202 89
imp 36196 36203
imp 36204 89
= 7 36192
imp 36206 89
all 36207
imp 36208 89
+ 36197 5
= 511 36210
imp 36211 89
all 36212
imp 36213 89
imp 36214 89
imp 36209 36215
imp 36216 89
imp 36217 104
imp 36205 36218
all 36219
all 36220
= 1747 664
imp 36222 89
all 36223
imp 36224 89
imp 36225 89
imp 662 36226
imp 36227 89
= 1747 676
imp 36229 89
all 36230
imp 36231 89
imp 36232 89
imp 675 36233
imp 36234 89
imp 36235 104
imp 36228 36236
all 36237
all 36238
all 36239
spec 689 252 3917
spec 36240 127 36241
spec 36221 17 36242
spec 36190 1 36243
spec 36160 5 36244
imp 36106 36158
imp 33438 36246
imp 399 35576
all 36248
spec 36249 17 3917
spec 36247 1 36250
mp 33430 36251 3917
mp 36060 36252 3917
mp 36131 36245 36253
mp 36119 36254 3917
subst 36106 1 5 36255 3917
mp 36091 3917 36256
intro 36257
gen 36258
mp 36062 36079 36259
intro 36260
dne 36261
intro 36262
intro 36263
intro 36264
gen 36265
gen 36266
gen 36267
gen 36268
gen 36269
gen 36270
gen 36271
mp 1218 36045 36272
intro 36273
imp 562 908
imp 308 36275
all 36276
+ 252 17
+ 36278 1
= 36279 5
imp 36280 89
all 36281
imp 36282 89
imp 36283 89
imp 36277 36284
imp 36285 89
imp 36286 89
imp 308 36287
imp 36288 89
imp 36289 89
all 36290
+ 395 112
+ 36292 1
= 36293 5
imp 36294 89
all 36295
imp 36296 89
imp 36297 89
imp 911 36298
imp 36299 89
imp 36300 89
imp 308 36301
imp 36302 89
imp 36303 89
all 36304
imp 36305 89
spec 921 113 3917
spec 36306 5 36307
imp 1193 251
imp 510 36309
all 36310
all 36311
imp 36312 89
imp 2468 36313
imp 36314 89
imp 36315 89
all 36316
imp 36317 89
imp 36318 89
all 36319
imp 36320 89
imp 1161 1132
imp 399 36322
all 36323
all 36324
imp 36325 89
all 36326
imp 2655 908
imp 308 36328
all 36329
imp 1193 1132
imp 510 36331
all 36332
all 36333
imp 36334 89
all 36335
imp 36336 89
imp 18167 36337
imp 36330 36338
imp 308 36339
imp 35575 1132
imp 1069 36341
all 36342
all 36343
imp 36344 89
all 36345
imp 36346 89
imp 18141 36347
imp 911 36348
imp 308 36349
all 36350
= 2203 1077
imp 36352 89
all 36353
imp 36354 89
imp 36355 89
imp 1075 36356
imp 36357 89
imp 36358 1132
imp 1069 36359
all 36360
all 36361
imp 36362 89
all 36363
imp 36364 89
imp 18114 36365
imp 911 36366
imp 308 36367
all 36368
all 36369
spec 1145 127 3917
spec 36370 112 36371
spec 36351 17 36372
spec 36340 1 36373
mp 308 36374 3917
mp 36277 36375 3917
= 1435 36278
imp 36377 89
all 36378
imp 36379 89
= 1430 36292
imp 36381 89
all 36382
imp 36383 89
imp 36297 18167
imp 36384 36385
= 1425 17
imp 36387 89
all 36388
imp 36389 89
imp 108 18141
imp 36390 36391
all 36392
spec 125 127 3917
spec 36393 30211 36394
spec 36386 1 36395
= 30211 30211
spec 36378 5 3917
refl 30211
law 36399
mp 36397 36398 36400
intro 36401
mp 36380 36396 36402
mp 36283 36403 3917
mp 23655 36376 36404
imp 35575 251
imp 2551 36406
all 36407
all 36408
imp 36409 89
imp 2847 36410
imp 36411 89
imp 36412 89
all 36413
imp 36414 89
imp 36415 89
all 36416
imp 36417 89
* 531 112
s 36419
= 563 36420
imp 36421 89
all 36422
imp 36423 89
* 1 36420
+ 36425 127
= 5 36426
imp 36427 89
all 36428
imp 36429 89
imp 36430 89
imp 36424 36431
imp 36432 89
= 127 35214
imp 36434 89
all 36435
imp 36436 89
imp 36437 89
imp 35212 36438
imp 36439 89
= 112 35214
imp 36441 89
all 36442
imp 36443 89
imp 36444 89
imp 35212 36445
imp 36446 89
imp 36440 36447
imp 510 36448
all 36449
all 36450
imp 36451 89
imp 36433 36452
imp 36453 89
imp 36454 89
all 36455
imp 2655 993
imp 308 36457
all 36458
imp 20372 1055
imp 308 36460
all 36461
* 748 127
s 36463
= 169 36464
imp 36465 89
all 36466
imp 36467 89
* 1 36464
+ 36469 17
= 5 36470
imp 36471 89
all 36472
imp 36473 89
imp 36474 89
imp 36468 36475
imp 36476 89
= 252 1077
imp 36478 89
all 36479
imp 36480 89
imp 36481 89
imp 1075 36482
imp 36483 89
imp 36484 1091
imp 2551 36485
all 36486
all 36487
imp 36488 89
imp 36477 36489
imp 36490 89
imp 36491 89
all 36492
imp 36493 89
imp 451 36494
imp 36462 36495
imp 499 36496
imp 451 949
imp 308 36498
all 36499
= 5 36112
imp 36501 89
all 36502
imp 36503 89
imp 36504 89
imp 36110 36505
imp 36506 89
= 395 1154
imp 36508 89
all 36509
imp 36510 89
imp 36511 89
imp 1152 36512
imp 36513 89
= 112 1154
imp 36515 89
all 36516
imp 36517 89
imp 36518 89
imp 1152 36519
imp 36520 89
imp 36514 36521
imp 1069 36522
all 36523
all 36524
imp 36525 89
imp 36507 36526
imp 36527 89
imp 36528 89
all 36529
imp 36530 89
imp 562 36531
imp 36500 36532
imp 945 36533
all 36534
spec 1107 1 3917
spec 1106 5 36536
spec 36535 112 36537
spec 36497 17 36538
mp 387 36539 3917
mp 36459 36540 3917
= 36293 17
imp 36542 89
all 36543
imp 36544 89
= 113 36292
imp 36546 89
all 36547
imp 36548 89
+ 309 127
= 128 36550
imp 36551 89
all 36552
imp 36553 89
+ 36550 1
= 36555 5
imp 36556 89
all 36557
imp 36558 89
imp 36559 1117
imp 36554 36560
spec 29114 36278 29115
spec 36561 5 36562
+ 17 252
= 36564 36278
spec 36547 252 3917
spec 30250 252 30251
mp 36565 36566 36567
intro 36568
mp 36549 36563 36569
mp 36545 36570 3917
mp 117 36541 36571
imp 35598 251
imp 3455 36573
all 36574
all 36575
imp 36576 89
imp 3473 36577
imp 36578 89
imp 36579 89
all 36580
imp 36581 89
imp 36582 89
all 36583
imp 36584 89
spec 36583 1 3917
imp 1193 36447
imp 510 36587
all 36588
all 36589
imp 36590 89
imp 36433 36591
imp 36592 89
spec 36413 17 3917
mp 36433 3917 3917
= 252 35507
imp 36596 89
all 36597
imp 36598 89
imp 36599 89
imp 35505 36600
imp 36601 89
= 127 35507
imp 36603 89
all 36604
imp 36605 89
imp 36606 89
imp 35505 36607
imp 36608 89
imp 36602 36609
imp 28490 36610
= 252 1154
imp 36612 89
all 36613
imp 36614 89
imp 36615 89
imp 1152 36616
imp 36617 89
imp 36514 36618
imp 3455 36619
all 36620
spec 36621 5 3917
spec 36611 1 36622
mp 510 36623 3917
* 329 511
s 36625
= 7 36626
imp 36627 89
all 36628
imp 36629 89
* 1 36626
+ 36631 5
= 1747 36632
imp 36633 89
all 36634
imp 36635 89
imp 36636 89
imp 36630 36637
imp 36638 89
imp 36639 36602
imp 28490 36640
imp 35598 36514
imp 3455 36642
all 36643
spec 36644 5 3917
spec 36641 1 36645
mp 510 36646 3917
mp 1193 36647 3917
mp 36440 36624 36648
intro 36649
intro 36650
gen 36651
gen 36652
mp 36590 36595 36653
intro 36654
mp 36593 36594 36655
intro 36656
mp 36415 36586 36657
intro 36658
intro 36659
mp 36451 3917 3917
intro 36661
intro 36662
mp 36453 3917 36663
intro 36664
dne 36665
mp 36451 36660 36666
intro 36667
intro 36595
intro 36669
mp 36453 3917 36670
intro 36671
dne 36672
mp 36433 36668 36673
intro 36674
mp 36454 36675 3917
mp 36585 3917 36676
intro 36677
gen 36678
mp 36456 36572 36679
intro 36680
dne 36681
mp 36418 3917 36682
intro 36683
gen 36684
mp 36327 36405 36685
intro 36686
dne 36687
intro 36688
mp 36283 3917 3917
intro 36690
intro 36691
mp 36285 3917 36692
intro 36693
dne 36694
mp 36283 36689 36695
intro 36696
mp 36277 3917 3917
intro 36698
intro 36699
mp 36285 3917 36700
intro 36701
dne 36702
mp 36277 36697 36703
intro 36704
mp 36286 3917 3917
intro 36706
intro 36707
mp 36288 3917 36708
intro 36709
dne 36710
mp 36286 36705 36711
intro 36712
mp 308 3917 3917
intro 36714
intro 36715
mp 36288 3917 36716
intro 36717
dne 36718
mp 308 36713 36719
intro 36720
mp 36289 36721 3917
mp 36321 3917 36722
intro 36723
gen 36724
mp 36291 36308 36725
intro 36726
dne 36727
gen 36728
gen 36729
gen 36730
gen 36731
mp 1178 36274 36732
intro 36733
imp 1161 36447
imp 30210 36735
all 36736
all 36737
imp 36738 89
all 36739
imp 36740 89
imp 451 36741
all 36742
= 25 17
imp 36744 89
all 36745
imp 36746 89
spec 36742 5 3917
spec 92 5 3917
mp 36747 36748 36749
intro 36750
= 169 420
imp 36752 89
all 36753
imp 36754 89
imp 36755 36735
all 36756
all 36757
imp 36758 89
all 36759
imp 36760 89
imp 1000 36761
imp 36742 36762
all 36763
= 2 17
imp 36765 89
all 36766
imp 36767 89
imp 236 1133
all 36769
all 36770
imp 36771 89
all 36772
imp 36773 89
imp 36768 36774
ind 36742
= 0 244
imp 36777 89
all 36778
imp 36779 89
imp 36780 89
imp 242 36781
imp 36782 89
imp 35221 36783
imp 236 36784
all 36785
all 36786
spec 36772 0 3917
= 169 17
imp 36789 89
all 36790
imp 36791 89
spec 181 5 3917
= 330 0
imp 36794 89
all 36795
imp 36796 89
imp 97 3839
imp 36797 36798
= 563 17
imp 36800 89
all 36801
imp 36802 89
imp 108 2684
imp 36803 36804
all 36805
spec 125 6 3917
spec 36806 0 36807
spec 36799 5 36808
mp 236 36809 3917
spec 97 5 3917
mp 36768 36810 36811
mp 36792 36793 36812
intro 36813
dne 36814
intro 36815
intro 36816
gen 36817
gen 36818
mp 36787 36788 36819
intro 36820
intro 36821
mp 36775 36776 36822
mp 451 3917 3917
= 169 531
imp 36825 89
all 36826
imp 36827 89
imp 1193 1091
imp 36828 36829
all 36830
all 36831
imp 36832 89
all 36833
imp 36834 89
imp 35514 89
all 36836
imp 1161 89
all 36838
imp 36839 89
= 511 244
imp 36841 89
all 36842
imp 36843 89
imp 36844 89
imp 242 36845
imp 36846 89
imp 36847 89
all 36848
imp 36849 89
all 36850
spec 746 252 3917
spec 36851 127 36852
spec 36840 5 36853
imp 35575 36521
imp 752 36855
all 36856
all 36857
imp 36858 89
all 36859
imp 36860 89
* 420 252
s 36862
= 169 36863
imp 36864 89
all 36865
imp 36866 89
* 1 36863
+ 36868 17
= 5 36869
imp 36870 89
all 36871
imp 36872 89
imp 36873 89
imp 36867 36874
imp 36875 89
imp 36618 36521
imp 399 36877
all 36878
all 36879
imp 36880 89
imp 36876 36881
imp 36882 89
imp 36883 89
all 36884
= 59 395
imp 36886 89
all 36887
imp 36888 89
imp 2655 36889
imp 308 36890
all 36891
* 531 395
s 36893
= 169 36894
imp 36895 89
all 36896
imp 36897 89
* 1 36894
+ 36899 17
= 5 36900
imp 36901 89
all 36902
imp 36903 89
imp 36904 89
imp 36898 36905
imp 36906 89
= 395 1186
imp 36908 89
all 36909
imp 36910 89
imp 36911 89
imp 1184 36912
imp 36913 89
= 112 1186
imp 36915 89
all 36916
imp 36917 89
imp 36918 89
imp 1184 36919
imp 36920 89
imp 36914 36921
imp 510 36922
all 36923
all 36924
imp 36925 89
imp 36907 36926
imp 36927 89
imp 36928 89
all 36929
imp 36930 89
imp 2655 36931
imp 36892 36932
imp 2593 36933
= 59 309
imp 36935 89
all 36936
imp 36937 89
imp 451 36938
imp 308 36939
all 36940
= 5 36084
imp 36942 89
all 36943
imp 36944 89
imp 36945 89
imp 36083 36946
imp 36947 89
= 309 35568
imp 36949 89
all 36950
imp 36951 89
imp 36952 89
imp 35566 36953
imp 36954 89
= 112 35568
imp 36956 89
all 36957
imp 36958 89
imp 36959 89
imp 35566 36960
imp 36961 89
imp 36955 36962
imp 1069 36963
all 36964
all 36965
imp 36966 89
imp 36948 36967
imp 36968 89
imp 36969 89
all 36970
imp 36971 89
imp 20372 36972
imp 36941 36973
imp 2982 36974
all 36975
= 400 1077
imp 36977 89
all 36978
imp 36979 89
imp 36980 89
imp 1075 36981
imp 36982 89
imp 36983 1091
imp 1069 36984
all 36985
all 36986
imp 36987 89
imp 1065 36988
imp 36989 89
imp 36990 89
all 36991
imp 36992 89
imp 451 36993
imp 1058 36994
imp 499 36995
all 36996
all 36997
spec 1107 5 3917
spec 36998 112 36999
spec 36976 17 37000
spec 36934 1 37001
mp 945 37002 3917
imp 20458 36889
imp 308 37004
spec 37005 1 3917
mp 308 37006 3917
imp 23655 108
imp 29316 37008
spec 124 112 35087
spec 37009 252 37010
mp 562 37011 3917
mp 29105 37012 3917
mp 20372 37007 37013
intro 37014
intro 37015
gen 37016
mp 952 37003 37017
= 1425 127
imp 37019 89
all 37020
imp 37021 89
imp 18114 108
imp 35715 37023
spec 124 395 35087
spec 37024 112 37025
* 420 309
s 37027
= 7 37028
imp 37029 89
all 37030
imp 37031 89
* 1 37028
+ 37033 5
= 400 37034
imp 37035 89
all 37036
imp 37037 89
imp 37038 89
imp 37032 37039
imp 37040 89
imp 37041 20570
imp 1193 28910
all 37043
= 8 1747
imp 37045 89
all 37046
imp 37047 89
imp 36072 37048
all 37049
all 37050
spec 1112 395 3917
spec 37051 252 37052
spec 37044 17 37053
spec 37042 1 37054
mp 35514 37055 3917
mp 20458 37026 37056
mp 37022 37057 3917
mp 562 37018 37058
imp 35598 36921
imp 31855 37060
all 37061
all 37062
imp 37063 89
all 37064
imp 37065 89
spec 37064 1 3917
imp 3551 89
= 330 309
imp 37069 89
all 37070
imp 37071 89
= 395 36210
imp 37073 89
all 37074
imp 37075 89
imp 37076 89
imp 36209 37077
imp 37078 89
= 127 36210
imp 37080 89
all 37081
imp 37082 89
imp 37083 89
imp 36209 37084
imp 37085 89
imp 37079 37086
imp 37072 37087
= 252 35568
imp 37089 89
all 37090
imp 37091 89
imp 37092 89
imp 35566 37093
imp 37094 89
imp 36955 37095
imp 2551 37096
all 37097
spec 37098 5 3917
spec 37088 1 37099
mp 399 37100 3917
* 329 1747
s 37102
= 7 37103
imp 37104 89
all 37105
imp 37106 89
* 1 37103
+ 37108 5
= 2203 37109
imp 37110 89
all 37111
imp 37112 89
imp 37113 89
imp 37107 37114
imp 37115 89
imp 37116 37079
imp 37072 37117
imp 35622 36955
imp 2551 37119
all 37120
spec 37121 5 3917
spec 37118 1 37122
mp 399 37123 3917
mp 35575 37124 3917
mp 36618 37101 37125
intro 37126
spec 35717 252 35718
spec 24461 252 24462
mp 752 37129 3917
mp 29125 37128 37130
mp 37068 37131 3917
mp 399 37127 37132
mp 36521 3917 37133
intro 37134
* 6 400
s 37136
= 169 37137
imp 37138 89
all 37139
imp 37140 89
* 1 37137
+ 37142 17
= 127 37143
imp 37144 89
all 37145
imp 37146 89
imp 37147 89
imp 37141 37148
imp 37149 89
subst 1406 5 252 3917 24374
* 748 511
s 37152
= 7 37153
imp 37154 89
all 37155
imp 37156 89
* 1 37153
+ 37158 5
= 1747 37159
imp 37160 89
all 37161
imp 37162 89
imp 37163 89
imp 37157 37164
imp 37165 89
* 2281 400
s 37167
= 7 37168
imp 37169 89
all 37170
imp 37171 89
* 1 37168
+ 37173 5
= 127 37174
imp 37175 89
all 37176
imp 37177 89
imp 37178 89
imp 37172 37179
imp 37180 89
= 563 37153
imp 37182 89
all 37183
imp 37184 89
+ 37158 127
= 1747 37186
imp 37187 89
all 37188
imp 37189 89
imp 37190 89
imp 37185 37191
imp 37192 89
* 2281 1747
s 37194
= 2059 37195
imp 37196 89
all 37197
imp 37198 89
* 1 37195
+ 37200 252
= 2203 37201
imp 37202 89
all 37203
imp 37204 89
imp 37205 89
imp 37199 37206
imp 37207 89
= 7 37195
imp 37209 89
all 37210
imp 37211 89
+ 37200 5
= 2203 37213
imp 37214 89
all 37215
imp 37216 89
imp 37217 89
imp 37212 37218
imp 37219 89
imp 37220 20408
imp 37208 37221
* 2952 2203
s 37223
= 169 37224
imp 37225 89
all 37226
imp 37227 89
* 1 37224
+ 37229 17
= 1721 37230
imp 37231 89
all 37232
imp 37233 89
imp 37234 89
imp 37228 37235
imp 37236 89
= 7 37224
imp 37238 89
all 37239
imp 37240 89
+ 37229 5
= 1721 37242
imp 37243 89
all 37244
imp 37245 89
imp 37246 89
imp 37241 37247
imp 37248 89
imp 37249 104
imp 37237 37250
all 37251
* 329 1721
s 37253
= 169 37254
imp 37255 89
all 37256
imp 37257 89
* 1 37254
+ 37259 17
= 2161 37260
imp 37261 89
all 37262
imp 37263 89
imp 37264 89
imp 37258 37265
imp 37266 89
= 7 37254
imp 37268 89
all 37269
imp 37270 89
+ 37259 5
= 2161 37272
imp 37273 89
all 37274
imp 37275 89
imp 37276 89
imp 37271 37277
imp 37278 89
imp 37279 104
imp 37267 37280
all 37281
all 37282
= 2159 664
imp 37284 89
all 37285
imp 37286 89
imp 37287 89
imp 662 37288
imp 37289 89
= 2159 676
imp 37291 89
all 37292
imp 37293 89
imp 37294 89
imp 675 37295
imp 37296 89
imp 37297 104
imp 37290 37298
all 37299
all 37300
all 37301
spec 689 511 3917
spec 37302 400 37303
spec 37283 252 37304
spec 37252 112 37305
spec 37222 1 37306
mp 37193 37307 3917
mp 37166 37308 3917
subst 37181 112 1 37309 3917
intro 37310
* 6 1747
s 37312
= 169 37313
imp 37314 89
all 37315
imp 37316 89
* 1 37313
+ 37318 17
= 2203 37319
imp 37320 89
all 37321
imp 37322 89
imp 37323 89
imp 37317 37324
imp 37325 89
subst 1674 252 5 37151 20404
subst 37326 5 252 37327 3917
mp 37166 37311 37328
subst 37150 252 5 37151 37329
mp 36521 3917 37330
intro 37331
mp 37068 37135 37332
intro 37333
dne 37334
intro 37335
intro 37336
gen 37337
gen 37338
mp 36858 37067 37339
intro 37340
intro 37341
mp 36880 3917 3917
intro 37343
intro 37344
mp 36882 3917 37345
intro 37346
dne 37347
mp 36880 37342 37348
intro 37349
mp 36876 3917 3917
intro 37351
intro 37352
mp 36882 3917 37353
intro 37354
dne 37355
mp 36876 37350 37356
intro 37357
mp 36883 37358 3917
mp 37066 3917 37359
intro 37360
gen 37361
mp 36885 37059 37362
intro 37363
dne 37364
mp 36861 3917 37365
intro 37366
gen 37367
mp 36837 36854 37368
intro 37369
dne 37370
mp 36835 3917 37371
intro 37372
gen 37373
mp 36740 36824 37374
intro 37375
dne 37376
intro 37377
= 25 168
imp 37379 89
all 37380
imp 37381 89
imp 186 108
imp 37382 37383
spec 124 193 35087
spec 37384 17 37385
spec 102 1 3917
mp 102 37386 37387
mp 1000 37388 3917
mp 451 37378 37389
intro 37390
intro 37391
gen 37392
mp 36764 36823 37393
mp 36743 36751 37394
intro 37395
intro 37396
intro 37397
gen 37398
gen 37399
gen 37400
gen 37401
mp 1146 36734 37402
intro 37403
mp 248 3917 3917
intro 37405
intro 37406
mp 250 3917 37407
intro 37408
dne 37409
+ 5 243
= 37411 127
spec 29314 243 3917
* 5 658
+ 17 37414
= 37415 1
subst 1679 127 244 3917 20410
spec 27838 243 27839
subst 37416 244 127 37417 37418
mp 37412 37413 37419
intro 37420
mp 29316 3917 37421
intro 37422
gen 37423
mp 247 37410 37424
intro 37425
dne 37426
intro 37427
gen 37428
gen 37429
gen 37430
gen 37431
mp 1113 37404 37432
intro 37433
s 33688
* 37435 1
* 36863 17
s 37437
= 37436 37438
imp 37439 89
all 37440
imp 37441 89
imp 1360 37442
all 37443
imp 37444 89
all 37445
imp 204 949
imp 308 37447
all 37448
* 6 395
s 37450
* 37451 1
* 35501 17
s 37453
= 37452 37454
imp 37455 89
all 37456
imp 37457 89
imp 1000 37458
all 37459
imp 37460 89
all 37461
imp 37462 89
imp 37449 37463
imp 945 37464
spec 1017 17 3917
spec 37465 5 37466
mp 499 37467 3917
mp 1058 37468 3917
= 330 36863
imp 37470 89
all 37471
imp 37472 89
+ 36868 112
= 5 37474
imp 37475 89
all 37476
imp 37477 89
imp 37478 89
imp 37473 37479
imp 37480 89
imp 1161 36521
imp 399 37482
all 37483
all 37484
imp 37485 89
imp 37481 37486
imp 37487 89
imp 37488 89
all 37489
imp 37490 89
* 658 5
s 37492
* 657 252
+ 37494 17
* 37493 37495
+ 252 37496
= 37497 664
imp 37498 89
all 37499
imp 37500 89
imp 37501 89
imp 662 37502
imp 37503 89
* 36894 112
s 37505
* 36893 309
+ 37507 127
* 37506 37508
+ 309 37509
= 37510 1077
imp 37511 89
all 37512
imp 37513 89
imp 37514 89
imp 1075 37515
imp 37516 89
imp 1084 37517
imp 1069 37518
all 37519
all 37520
imp 37521 89
imp 37504 37522
imp 37523 89
s 643
* 237 127
+ 37526 5
* 37525 37527
+ 127 37528
spec 37489 37529 3917
= 25 657
imp 37531 89
all 37532
imp 37533 89
imp 121 24460
spec 175 5 3917
spec 37535 237 37536
= 128 657
imp 37538 89
all 37539
imp 37540 89
= 25 127
imp 37542 89
all 37543
imp 37544 89
imp 23655 121
imp 29059 37546
spec 29685 112 29686
spec 37547 237 37548
mp 37545 37549 3917
+ 18910 1
= 37551 657
imp 37552 89
all 37553
imp 37554 89
= 128 18910
imp 37556 89
all 37557
imp 37558 89
= 1435 18186
imp 37560 89
all 37561
imp 37562 89
= 24044 5
imp 37564 89
all 37565
imp 37566 89
imp 37567 23655
imp 37563 37568
= 1430 17
imp 37570 89
all 37571
imp 37572 89
imp 108 18167
imp 37573 37574
all 37575
spec 125 112 3917
spec 37576 19799 37577
spec 37569 237 37578
= 112 19799
imp 20408 23655
spec 110 112 3917
spec 37581 19799 37582
refl 19799
law 37584
subst 19797 19799 112 23611 37585
mp 37580 37583 37586
mp 37559 37579 37587
= 24044 421
imp 37589 89
all 37590
imp 37591 89
imp 23655 37592
imp 33577 37593
= 304 531
imp 37595 89
all 37596
imp 37597 89
= 24128 532
imp 37599 89
all 37600
imp 37601 89
imp 108 37602
imp 37598 37603
all 37604
= 24128 148
imp 37606 89
all 37607
imp 37608 89
imp 108 37609
imp 499 37610
all 37611
all 37612
spec 157 51 3917
spec 37613 168 37614
spec 37605 112 37615
spec 37594 112 37616
spec 483 17 3917
mp 33573 37617 37618
mp 23651 37619 23701
mp 37555 37588 37620
mp 37541 37550 37621
mp 37534 37537 37622
mp 662 3917 37623
* 1 37527
+ 37625 127
* 37626 238
+ 37627 5
= 37529 37628
spec 37499 37626 3917
s 1032
* 37631 37495
+ 252 37632
* 1 37495
+ 37634 252
* 37635 658
+ 37636 17
= 37633 37637
* 36863 1
s 37639
* 36862 395
+ 37641 5
* 37640 37642
+ 395 37643
* 1 37642
+ 37645 395
* 37646 36863
+ 37647 5
= 37644 37648
all 37649
* 36894 1
s 37651
* 36893 17
+ 37653 5
* 37652 37654
+ 17 37655
* 1 37654
+ 37657 17
* 37658 36894
+ 37659 5
= 37656 37660
all 37661
all 37662
spec 1030 237 3917
spec 37663 127 37664
spec 37650 5 37665
spec 37638 1 37666
mp 37629 37630 37667
intro 37668
mp 37501 37624 37669
intro 37670
mp 37504 3917 37671
* 1071 1
= 37673 37509
imp 37674 89
all 37675
imp 37676 89
* 36047 1
= 37678 5
imp 37679 89
all 37680
imp 37681 89
+ 400 5
= 37683 36084
imp 37684 89
all 37685
imp 37686 89
imp 37687 89
imp 36083 37688
imp 37689 89
imp 37682 37690
imp 36091 37691
+ 37641 112
* 37438 37693
= 169 36093
imp 37695 89
all 37696
imp 37697 89
+ 36098 17
= 511 37699
imp 37700 89
all 37701
imp 37702 89
imp 37703 89
imp 37698 37704
imp 37705 89
* 36093 1
= 37707 5
imp 37708 89
all 37709
imp 37710 89
+ 511 5
= 37712 37699
imp 37713 89
all 37714
imp 37715 89
imp 37716 89
imp 37698 37717
imp 37718 89
imp 37711 37719
imp 37706 37720
all 37721
= 169 36626
imp 37723 89
all 37724
imp 37725 89
+ 36631 17
= 1747 37727
imp 37728 89
all 37729
imp 37730 89
imp 37731 89
imp 37726 37732
imp 37733 89
* 36626 1
= 37735 5
imp 37736 89
all 37737
imp 37738 89
+ 1747 5
= 37740 37727
imp 37741 89
all 37742
imp 37743 89
imp 37744 89
imp 37726 37745
imp 37746 89
imp 37739 37747
imp 37734 37748
all 37749
all 37750
= 2203 664
imp 37752 89
all 37753
imp 37754 89
imp 37755 89
imp 662 37756
imp 37757 89
+ 2203 5
= 37759 664
imp 37760 89
all 37761
imp 37762 89
imp 37763 89
imp 662 37764
imp 37765 89
imp 1036 37766
imp 37758 37767
all 37768
all 37769
all 37770
spec 1050 395 3917
spec 37771 252 37772
spec 37751 5 37773
spec 37722 1 37774
spec 37692 37694 37775
mp 1084 37776 3917
= 37673 37506
imp 37778 89
all 37779
imp 37780 89
* 748 309
s 37782
* 37783 127
s 37784
= 37678 37785
imp 37786 89
all 37787
imp 37788 89
* 37785 5
= 37678 37790
imp 37791 89
all 37792
imp 37793 89
imp 37789 37794
= 37707 17
imp 37796 89
all 37797
imp 37798 89
= 37707 69
imp 37800 89
all 37801
imp 37802 89
imp 37799 37803
all 37804
spec 893 37435 3917
spec 37805 37438 37806
spec 37795 37693 37807
* 6 309
s 37809
* 37810 1
= 37811 37785
imp 37812 89
all 37813
imp 37814 89
imp 16418 37815
spec 37816 5 3917
mp 1069 37817 3917
mp 37781 37808 37818
mp 37677 37777 37819
intro 37820
intro 37821
gen 37822
gen 37823
mp 37521 37672 37824
intro 37825
mp 37524 37530 37826
intro 37827
mp 37491 3917 37828
intro 37829
gen 37830
mp 37446 37469 37831
intro 37832
dne 37833
intro 37834
intro 37835
intro 37836
gen 37837
gen 37838
gen 37839
gen 37840
mp 1108 37434 37841
intro 37842
mp 662 3917 3917
intro 37844
intro 37845
mp 670 3917 37846
intro 37847
dne 37848
mp 662 3917 37849
mp 668 3917 3917
intro 37851
intro 37852
mp 670 3917 37853
intro 37854
dne 37855
+ 395 17
= 37857 37474
imp 37858 89
all 37859
imp 37860 89
= 37639 17
imp 37862 89
all 37863
+ 309 112
+ 36899 127
= 37865 37866
imp 37867 89
all 37868
imp 37869 89
* 8 36863
+ 37871 112
= 37857 37872
spec 37868 8 3917
* 18 36894
+ 37875 127
= 30249 37876
* 5 36863
+ 37878 112
subst 1669 395 37879 3917 20399
* 17 36894
+ 37881 127
+ 37882 1
= 37883 37876
* 36894 5
= 1 37885
refl 37639
law 37887
subst 37886 37639 17 3917 37888
subst 1387 17 37639 37889 21399
+ 37882 37885
= 37891 1
* 1 28153
* 5 28153
+ 253 112
+ 37894 37895
+ 5 37896
+ 27815 37897
+ 37893 37898
+ 1 37899
= 1 37876
= 37876 1
+ 37894 253
+ 5 37903
+ 27815 37904
+ 37893 37905
+ 1 37906
+ 37907 112
* 5 28160
* 17 28160
+ 37910 32609
+ 17 37911
+ 691 37912
+ 37909 37913
+ 5 37914
+ 37915 127
= 37916 1
+ 37906 112
+ 1 37918
+ 37914 127
+ 5 37920
= 37921 8
= 37920 1
+ 37905 112
+ 37893 37924
+ 37913 127
+ 37909 37926
+ 37909 1
= 37927 37928
= 37926 1
+ 37904 112
+ 27815 37931
+ 37912 127
+ 691 37933
= 37934 27822
= 37933 1
+ 37903 112
+ 5 37937
+ 37911 127
+ 17 37939
= 37940 25
+ 37911 1
+ 32609 1
+ 37910 37943
= 37942 37944
* 112 28286
+ 37946 5
+ 37947 1
+ 37946 8
= 37948 37949
all 37950
spec 23 37894 3917
spec 37951 253 37952
spec 37945 112 37953
refl 37938
law 37955
subst 37941 37937 37896 37954 37956
+ 37912 1
+ 17 37942
= 37958 37959
+ 112 8
= 159 37961
all 37962
spec 23 5 3917
spec 37963 37903 37964
spec 37960 112 37965
subst 37936 37938 37897 37957 37966
refl 37932
law 37968
subst 37935 37931 37897 37967 37969
+ 37913 1
+ 691 37958
= 37971 37972
spec 27893 37904 27894
spec 37973 112 37974
subst 37930 37932 37898 37970 37975
refl 37925
law 37977
subst 37929 37924 37898 37976 37978
+ 37914 1
+ 37909 37971
= 37980 37981
* 17 28286
+ 37983 5
+ 37984 1
+ 37983 8
= 37985 37986
all 37987
spec 23 37893 3917
spec 37988 37905 37989
spec 37982 112 37990
subst 37923 37925 37899 37979 37991
refl 37919
law 37993
subst 37922 37918 37899 37992 37994
+ 37915 1
+ 5 37980
= 37996 37997
spec 22 37906 23185
spec 37998 112 37999
subst 37917 37919 37900 37995 38000
= 37876 23587
= 37875 1
+ 28153 252
+ 51 38004
* 13 38005
+ 5 17
+ 28160 395
+ 51 38008
* 38007 38009
= 38010 1
+ 37893 27815
+ 1 38012
+ 38013 37904
+ 37909 691
+ 5 38015
+ 38016 37912
= 38017 1
+ 38012 37904
+ 1 38019
+ 38015 37912
+ 5 38021
= 38022 8
+ 38015 1
+ 37909 27822
= 38024 38025
spec 37988 27815 37989
spec 38026 37904 38027
refl 38020
law 38029
subst 38023 38019 37906 38028 38030
+ 38016 1
+ 5 38024
= 38032 38033
spec 22 38012 23185
spec 38034 37904 38035
subst 38018 38020 37907 38031 38036
* 1 38005
* 5 38005
+ 38038 38039
* 5 38009
* 17 38009
+ 38041 38042
= 38043 1
+ 38013 38039
+ 38016 38042
= 38046 38032
= 38042 1
* 5 51
* 5 38004
+ 38049 38050
* 17 38008
+ 28671 38052
= 38053 1
+ 5 38050
+ 17 38052
= 38056 25
+ 28160 1
* 17 38058
+ 37910 70
= 38059 38060
* 112 8
+ 148 882
= 38062 38063
all 38064
spec 74 5 3917
spec 38065 28153 38066
spec 38061 252 38067
refl 38055
law 38069
subst 38057 38050 37903 38068 38070
+ 1 38052
= 38053 38072
refl 38051
law 38074
subst 38073 38049 5 31803 38075
subst 38054 38055 37904 38071 38076
* 17 304
+ 28671 70
= 38078 38079
spec 38065 51 38066
spec 38080 38004 38081
subst 38048 38051 37904 38077 38082
refl 38045
law 38084
subst 38047 38039 37904 38083 38085
+ 1 38042
= 38043 38087
= 38041 1
* 1 38004
+ 52 38090
* 5 38008
+ 38049 38092
= 38093 1
+ 1 38090
+ 5 38092
= 38096 8
* 5 38058
+ 37909 59
= 38098 38099
spec 74 1 3917
spec 73 28153 38101
spec 38100 252 38102
refl 38095
law 38104
subst 38097 38090 38012 38103 38105
+ 1 38092
= 38093 38107
spec 53 1 3917
refl 38091
law 38110
subst 38108 52 1 38109 38111
subst 38094 38095 38013 38106 38112
* 5 304
+ 38049 59
= 38114 38115
spec 73 51 38101
spec 38116 38004 38117
subst 38089 38091 38013 38113 38118
refl 38040
law 38120
subst 38088 38038 38013 38119 38121
subst 38044 38045 38014 38086 38122
* 38007 1
+ 59 70
= 38124 38125
spec 80 1 3917
spec 79 5 38127
spec 38126 38005 38128
subst 38011 38040 38014 38123 38129
subst 38011 38014 37907 38037 38130
* 13 36863
* 38007 36894
= 38133 38124
= 36894 1
+ 38004 51
+ 38008 51
= 38137 1
+ 51 252
+ 28153 38139
+ 28160 304
+ 51 38058
= 38141 38142
+ 28286 8
+ 28286 1
+ 5 38145
= 38144 38146
all 38147
spec 34 28153 3917
spec 38148 51 38149
spec 38143 252 38150
+ 28153 32139
+ 395 51
+ 28160 38153
= 38154 38058
spec 28035 51 28036
refl 38152
law 38157
subst 38155 32139 38139 38156 38158
+ 38008 1
+ 28160 1430
= 38160 38161
+ 28286 5
+ 38163 1
= 38164 38144
all 38165
spec 23 28153 3917
spec 38166 252 38167
spec 38162 51 38168
subst 38138 38152 38140 38159 38169
subst 38138 38140 38005 38151 38170
s 38004
= 1 38137
+ 38004 0
s 38174
+ 38008 0
s 38176
= 38177 193
add0 38004
law 38179
refl 38175
law 38181
subst 38178 38174 38004 38180 38182
addS 38004 0
law 38184
subst 38138 38175 38172 38183 38185
refl 38136
law 38187
subst 38173 38136 38172 38186 38188
= 36894 193
= 36893 1
* 32126 252
* 38139 395
= 38193 1
+ 252 28153
spec 28035 28153 28036
+ 18186 28153
+ 18189 28160
+ 1 28160
= 38198 38199
refl 38197
law 38201
subst 38200 18186 252 24333 38202
* 38139 1
+ 55 27668
= 38204 38205
spec 22805 127 22806
spec 38206 252 38207
subst 38194 38197 38195 38203 38208
subst 38194 38195 38004 38196 38209
= 36893 27867
= 531 1
= 1 32139
= 32139 1
= 31729 193
refl 23597
law 38216
subst 38215 23596 127 24361 38217
addS 127 0
law 38219
subst 38214 23597 420 38218 38220
refl 23591
law 38222
subst 38213 23591 420 38221 38223
subst 38212 23591 32126 32142 38224
refl 36862
law 38226
subst 38211 420 32126 38225 38227
subst 38191 38192 38004 38210 38228
refl 36863
law 38230
subst 38190 36862 38004 38229 38231
subst 38135 38172 38136 38189 38232
subst 38135 38136 38005 38171 38233
refl 38132
law 38235
subst 38134 36863 38005 38234 38236
= 37875 36899
spec 27838 1 27839
refl 37871
law 38240
subst 38238 8 13 38239 38241
subst 38003 38132 38006 38237 38242
subst 38003 38006 37907 38131 38243
refl 37872
law 38245
subst 38002 37871 37907 38244 38246
subst 37902 37908 37900 38001 38247
subst 37901 37872 37900 38248 38246
+ 37897 38013
+ 32609 127
+ 37910 38251
+ 17 38252
+ 38253 38016
= 38254 1
+ 27815 37896
+ 37893 38256
+ 1 38257
+ 5 38258
+ 691 38252
+ 37909 38260
+ 5 38261
+ 17 38262
= 38263 1
+ 5 38257
+ 1 38265
+ 17 38261
+ 5 38267
= 38268 8
= 38267 1
+ 5 38256
+ 37893 38271
+ 17 38260
+ 37909 38273
= 38274 37928
+ 17 27822
= 38276 27888
+ 5 113
= 37961 38278
all 38279
spec 34 5 3917
spec 38280 27815 38281
spec 38277 37896 38282
refl 38272
law 38284
subst 38275 38271 37898 38283 38285
+ 17 37928
+ 37909 25
= 38287 38288
spec 38280 37893 38281
spec 38289 38256 38290
subst 38270 38272 37899 38286 38291
refl 38266
law 38293
subst 38269 38265 37899 38292 38294
spec 38280 1 38281
spec 32 38257 38296
subst 38264 38266 37900 38295 38297
+ 37896 38013
+ 5 38299
+ 38252 38016
+ 17 38301
= 38302 25
= 38301 1
+ 27815 37895
+ 37893 38305
+ 1 38306
+ 37894 38307
+ 691 38251
+ 37909 38309
+ 5 38310
+ 37910 38311
= 38312 1
+ 37894 38306
+ 1 38314
+ 37910 38310
+ 5 38316
= 38317 8
= 38316 1
+ 37894 38305
+ 37893 38320
+ 37910 38309
+ 37909 38322
= 38323 37928
+ 37910 27822
+ 37910 1
+ 691 38326
= 38325 38327
+ 37946 1
+ 5 38329
= 37949 38330
all 38331
spec 34 37894 3917
spec 38332 27815 38333
spec 38328 37895 38334
refl 38321
law 38336
subst 38324 38320 38256 38335 38337
+ 37910 37928
+ 37909 38326
= 38339 38340
spec 38332 37893 38333
spec 38341 38305 38342
subst 38319 38321 38257 38338 38343
refl 38315
law 38345
subst 38318 38314 38257 38344 38346
+ 37910 8
+ 5 38326
= 38348 38349
spec 38332 1 38333
spec 38350 38306 38351
subst 38313 38315 38258 38347 38352
+ 37895 38013
+ 37894 38354
+ 38251 38016
+ 37910 38356
= 38357 38326
= 38356 1
+ 27815 112
+ 37893 38360
+ 1 38361
+ 253 38362
+ 691 127
+ 37909 38364
+ 5 38365
+ 32609 38366
= 38367 1
+ 253 38361
+ 1 38369
+ 32609 38365
+ 5 38371
= 38372 8
= 38371 1
+ 253 38360
+ 37893 38375
+ 32609 38364
+ 37909 38377
= 38378 37928
+ 32609 27822
+ 691 37943
= 38380 38381
+ 34301 8
+ 34301 1
+ 5 38384
= 38383 38385
all 38386
spec 34 253 3917
spec 38387 27815 38388
spec 38382 112 38389
refl 38376
law 38391
subst 38379 38375 38305 38390 38392
+ 32609 37928
+ 37909 37943
= 38394 38395
spec 38387 37893 38388
spec 38396 38360 38397
subst 38374 38376 38306 38393 38398
refl 38370
law 38400
subst 38373 38369 38306 38399 38401
+ 32609 8
+ 5 37943
= 38403 38404
spec 38387 1 38388
spec 38405 38361 38406
subst 38368 38370 38307 38402 38407
+ 112 38013
+ 253 38409
+ 127 38016
+ 32609 38411
= 38412 37943
= 38411 1
+ 112 38012
+ 1 38415
+ 127 38015
+ 5 38417
= 38418 8
= 38417 1
+ 112 27815
+ 37893 38421
+ 127 691
+ 37909 38423
= 38424 37928
spec 23588 27815 23589
refl 38422
law 38427
subst 38425 38421 38360 38426 38428
+ 127 37928
+ 37909 128
= 38430 38431
+ 252 8
+ 5 1435
= 38433 38434
all 38435
spec 34 112 3917
spec 38436 37893 38437
spec 38432 27815 38438
subst 38420 38422 38361 38429 38439
refl 38416
law 38441
subst 38419 38415 38361 38440 38442
spec 38436 1 38437
spec 32133 38012 38444
subst 38414 38416 38362 38443 38445
refl 38410
law 38447
subst 38413 38409 38362 38446 38448
+ 38251 1
+ 32609 128
= 38450 38451
+ 34301 5
+ 38453 1
= 38454 38383
all 38455
spec 23 253 3917
spec 38456 112 38457
spec 38452 38013 38458
subst 38359 38410 38363 38449 38459
subst 38359 38363 38307 38408 38460
refl 38355
law 38462
subst 38358 38354 38307 38461 38463
+ 38252 1
+ 37910 38450
= 38465 38466
spec 37951 37895 37952
spec 38467 38013 38468
subst 38304 38355 38308 38464 38469
subst 38304 38308 38258 38353 38470
refl 38300
law 38472
subst 38303 38299 38258 38471 38473
+ 38253 1
+ 17 38465
= 38475 38476
spec 37963 37896 37964
spec 38477 38013 38478
subst 38255 38300 38259 38474 38479
subst 38255 38259 37900 38298 38480
+ 37897 37639
+ 38253 37885
= 38483 38475
= 37885 1
* 38005 1
* 38009 5
= 38487 1
* 38004 1
+ 55 38489
* 38008 5
+ 218 38491
= 38492 1
+ 1 38489
+ 5 38491
= 38495 8
= 38491 1
* 28153 1
+ 38498 27668
* 28160 5
+ 38500 3989
= 38501 1
+ 37893 27668
+ 37909 3989
= 38504 37928
refl 38503
law 38506
subst 38505 27668 27815 27870 38507
= 38501 28049
= 38500 1
* 127 27815
* 252 691
= 38512 1
* 32019 252
* 253 1
* 5 27668
= 38515 38516
spec 85 127 32015
spec 38517 252 38518
* 28693 252
* 16560 395
= 38521 27867
spec 28267 1 28268
refl 38520
law 38524
subst 38522 28693 32019 38523 38525
= 1 38521
spec 28331 1 28332
spec 32029 252 38528
subst 38527 38520 38511 38529 38525
subst 38513 38520 38514 38526 38530
subst 38513 38514 37893 38519 38531
* 127 27668
* 252 3989
= 38534 27668
refl 38533
law 38536
subst 38535 27668 27815 27870 38537
spec 28346 1 28347
subst 38510 38533 38511 38538 38539
subst 38510 38511 37893 38532 38540
refl 38499
law 38542
subst 38509 38498 37893 38541 38543
subst 38502 38503 38012 38508 38544
* 38008 1
+ 28344 27866
= 38546 38547
* 38163 1
* 28286 1
+ 38550 59
= 38549 38551
all 38552
spec 80 28153 3917
spec 38553 252 38554
spec 38548 1 38555
subst 38497 38499 38012 38545 38556
refl 38494
law 38558
subst 38496 38489 38012 38557 38559
+ 1 38491
= 38492 38561
refl 38490
law 38563
subst 38562 55 1 23196 38564
subst 38493 38494 38013 38560 38565
* 38009 1
+ 55 38546
= 38567 38568
spec 22805 38004 22806
spec 38569 1 38570
subst 38488 38490 38013 38566 38571
= 37885 64
subst 38573 36863 38005 38234 37888
subst 38485 38486 38013 38572 38574
refl 38482
law 38576
subst 38484 37639 38013 38575 38577
+ 1 37885
= 37891 38579
= 37882 1
= 37882 23587
= 37881 1
= 37881 70
refl 37878
law 38585
subst 38584 36863 38005 38234 38586
subst 38583 38039 37904 38083 38587
refl 37879
law 38589
subst 38582 37878 37904 38588 38590
subst 38581 37931 37897 37967 38591
+ 37879 37639
refl 38593
law 38594
subst 38580 37879 37897 38592 38595
subst 37892 38482 38250 38578 38596
subst 37892 38250 37900 38481 38597
subst 37892 37900 37872 38249 38598
subst 37884 37639 17 37890 38599
subst 37877 37879 395 37880 38600
mp 37873 37874 38601
intro 38602
mp 37870 3917 38603
intro 38604
gen 38605
mp 37864 3917 38606
intro 38607
dne 38608
mp 37861 3917 38609
intro 38610
gen 38611
mp 667 37856 38612
intro 38613
dne 38614
mp 1041 37850 38615
intro 38616
intro 38617
intro 38618
gen 38619
gen 38620
gen 38621
gen 38622
gen 38623
mp 1051 37843 38624
intro 38625
* 422 1553
+ 112 38627
= 38628 1
* 1 355
* 1 27041
* 112 112
* 17 38632
* 1 38633
+ 17 27041
+ 5 38635
+ 38634 38636
+ 38631 38637
+ 38630 38638
+ 64 38639
* 5 1553
+ 38641 112
* 38642 420
+ 38643 17
= 1 38644
= 38644 1
+ 38634 38635
+ 38631 38647
+ 38630 38648
+ 64 38649
+ 38650 5
* 5 28186
* 5 25118
* 127 127
* 112 38654
* 5 38655
+ 112 25118
+ 38656 38657
+ 38653 38658
+ 38652 38659
+ 1307 38660
+ 38661 17
= 38662 1
+ 38649 5
+ 64 38664
+ 38660 17
+ 1307 38666
= 38667 30144
= 38666 1
+ 38648 5
+ 38630 38670
+ 38659 17
+ 38652 38672
+ 38652 1
= 38673 38674
= 38672 1
+ 38647 5
+ 38631 38677
+ 38658 17
+ 38653 38679
+ 38653 1
= 38680 38681
= 38679 1
+ 38635 5
+ 38634 38684
+ 38657 17
+ 38656 38686
+ 38656 1
= 38687 38688
= 38686 1
+ 5 27041
+ 17 38691
+ 112 25
+ 17 113
= 38693 38694
spec 32134 5 32135
spec 38695 27041 38696
+ 27041 5
+ 17 38698
+ 25118 17
+ 112 38700
= 38701 113
+ 1 25118
= 27055 38703
spec 15 27041 3917
spec 38704 5 38705
refl 38699
law 38707
subst 38702 38698 38691 38706 38708
+ 38657 1
+ 112 27055
= 38710 38711
spec 32151 27041 32152
spec 38712 5 38713
subst 38690 38699 38692 38709 38714
subst 38690 38692 38636 38697 38715
refl 38685
law 38717
subst 38689 38684 38636 38716 38718
+ 38658 1
+ 38656 38710
= 38720 38721
* 252 252
* 127 38723
* 17 38724
+ 38725 5
+ 38726 1
+ 38725 8
= 38727 38728
all 38729
spec 23 38634 3917
spec 38730 38635 38731
spec 38722 5 38732
subst 38683 38685 38637 38719 38733
refl 38678
law 38735
subst 38682 38677 38637 38734 38736
+ 38659 1
+ 38653 38720
= 38738 38739
+ 28165 1
+ 28154 8
= 38741 38742
all 38743
spec 23 38631 3917
spec 38744 38647 38745
spec 38740 5 38746
subst 38676 38678 38638 38737 38747
refl 38671
law 38749
subst 38675 38670 38638 38748 38750
+ 38660 1
+ 38652 38738
= 38752 38753
* 17 1219
+ 38755 5
+ 38756 1
+ 38755 8
= 38757 38758
all 38759
spec 23 38630 3917
spec 38760 38648 38761
spec 38754 5 38762
subst 38669 38671 38639 38751 38763
refl 38665
law 38765
subst 38668 38664 38639 38764 38766
+ 38661 1
+ 1307 38752
= 38768 38769
+ 38698 1
+ 27041 8
= 38771 38772
all 38773
spec 23 64 3917
spec 38774 38649 38775
spec 38770 5 38776
subst 38663 38665 38640 38767 38777
= 38644 42
= 38643 1
+ 38631 17
+ 64 38781
* 38782 23583
+ 38653 112
+ 1307 38784
* 38785 32126
= 38786 1
+ 64 38630
+ 38788 38648
+ 1307 38652
+ 38790 1
+ 1307 38674
= 38791 38792
spec 38774 38630 38775
spec 38793 38648 38794
* 64 23583
* 38781 23583
+ 38796 38797
* 1307 32126
* 38784 32126
+ 38799 38800
= 38801 1
+ 38788 38797
+ 38790 38800
= 38804 38791
= 38800 1
+ 38631 38634
+ 38807 38635
+ 38653 38656
+ 38809 1
+ 38653 38688
= 38810 38811
spec 38744 38634 38745
spec 38812 38635 38813
* 38631 23583
* 17 23583
+ 38815 38816
* 38653 32126
* 112 32126
+ 38818 38819
= 38820 1
+ 38807 38816
+ 38809 38819
= 38823 38810
= 38819 1
+ 28671 27041
+ 28673 25118
= 38827 38703
refl 38826
law 38829
subst 38828 28671 17 28679 38830
spec 28691 112 28698
subst 38825 38826 38635 38831 38832
refl 38822
law 38834
subst 38824 38816 38635 38833 38835
+ 1 38819
= 38820 38837
= 38818 1
* 38631 51
* 38631 112
+ 38840 38841
* 38653 51
* 38653 127
+ 38843 38844
= 38845 1
+ 38631 38841
+ 38653 38844
= 38848 38681
= 38844 1
* 27041 112
* 1 38851
* 25118 127
* 5 38853
= 38854 59
* 25118 1
* 112 28693
= 38856 38857
spec 28217 112 28218
spec 38858 112 38859
refl 38852
law 38861
subst 38855 38851 38633 38860 38862
* 38653 1
* 5 38856
= 38864 38865
spec 85 27041 32015
spec 38866 112 38867
subst 38850 38852 38634 38863 38868
refl 38847
law 38870
subst 38849 38841 38634 38869 38871
+ 1 38844
= 38845 38873
spec 53 38631 3917
refl 38842
law 38876
subst 38874 38840 38631 38875 38877
subst 38846 38847 38807 38872 38878
* 38653 304
+ 38843 38864
= 38880 38881
* 28154 8
* 28154 5
* 28154 1
+ 38884 38885
= 38883 38886
all 38887
spec 74 38631 3917
spec 38888 51 38889
spec 38882 112 38890
subst 38839 38842 38807 38879 38891
refl 38817
law 38893
subst 38838 38815 38807 38892 38894
subst 38821 38822 38808 38836 38895
* 38784 1
+ 38864 882
= 38897 38898
* 28165 1
+ 38885 59
= 38900 38901
all 38902
spec 80 38631 3917
spec 38903 17 38904
spec 38899 23583 38905
subst 38806 38817 38808 38896 38906
subst 38806 38808 38648 38814 38907
refl 38803
law 38909
subst 38805 38797 38648 38908 38910
+ 1 38800
= 38801 38912
= 38799 1
* 64 51
* 64 112
+ 38915 38916
* 1307 51
* 1307 127
+ 38918 38919
= 38920 1
+ 64 38916
+ 1307 38919
= 38923 30144
* 1307 1
* 5 70
= 38925 38926
spec 85 5 32015
spec 38927 112 38928
refl 38922
law 38930
subst 38924 38916 38630 38929 38931
+ 1 38919
= 38920 38933
spec 53 64 3917
refl 38917
law 38936
subst 38934 38915 64 38935 38937
subst 38921 38922 38788 38932 38938
* 1307 304
+ 38918 38925
= 38940 38941
* 27041 8
* 27041 5
* 27041 1
+ 38944 38945
= 38943 38946
all 38947
spec 74 64 3917
spec 38948 51 38949
spec 38942 112 38950
subst 38914 38917 38788 38939 38951
refl 38798
law 38953
subst 38913 38796 38788 38952 38954
subst 38802 38803 38789 38911 38955
* 38785 1
+ 38925 38897
= 38957 38958
* 38698 1
+ 38945 59
= 38960 38961
all 38962
spec 80 64 3917
spec 38963 38781 38964
spec 38959 23583 38965
subst 38787 38798 38789 38956 38966
subst 38787 38789 38650 38795 38967
* 38782 329
* 38785 420
= 38970 38957
refl 38969
law 38972
subst 38971 329 23583 23618 38973
* 1 420
= 38643 38975
= 38642 1
+ 64 38631
+ 38978 17
+ 1307 38653
+ 38980 1
+ 1307 38681
= 38981 38982
spec 38774 38631 38775
spec 38983 17 38984
= 38642 30249
= 38641 1
* 1 38691
* 5 25
+ 1307 59
= 38989 38990
spec 73 5 38101
spec 38991 27041 38992
= 38641 59
= 1553 1
= 1553 42
spec 32020 17 32021
refl 1020
law 38998
subst 38996 934 27041 38997 38999
subst 38995 38698 38691 38706 39000
refl 1023
law 39002
subst 38994 1020 38691 39001 39003
subst 38987 38988 38978 38993 39004
refl 1024
law 39006
subst 38986 1023 38978 39005 39007
subst 38977 38979 38782 38985 39008
refl 1025
law 39010
subst 38976 1024 38782 39009 39011
subst 38780 38969 38783 38974 39012
subst 38780 38783 38650 38968 39013
refl 1026
law 39015
subst 38779 1025 38650 39014 39016
subst 38646 38651 38640 38778 39017
subst 38645 1026 38640 39018 39016
+ 38634 38691
+ 38631 39020
+ 38630 39021
+ 64 39022
+ 17 39023
+ 17 25118
+ 38656 39025
+ 38653 39026
+ 38652 39027
+ 1307 39028
+ 112 39029
= 39030 1
+ 17 39022
+ 64 39032
+ 112 39028
+ 1307 39034
= 39035 30144
= 39034 1
+ 17 39021
+ 38630 39038
+ 112 39027
+ 38652 39040
= 39041 38674
= 39040 1
+ 17 39020
+ 38631 39044
+ 112 39026
+ 38653 39046
= 39047 38681
= 39046 1
+ 38634 38692
+ 112 39025
+ 38656 39051
= 39052 38688
refl 39050
law 39054
subst 39053 38692 38636 38697 39055
+ 112 38688
+ 38656 113
= 39057 39058
spec 32134 38634 32135
spec 39059 38691 39060
subst 39049 39050 38637 39056 39061
refl 39045
law 39063
subst 39048 39044 38637 39062 39064
+ 112 38681
+ 38653 113
= 39066 39067
spec 32134 38631 32135
spec 39068 39020 39069
subst 39043 39045 38638 39065 39070
refl 39039
law 39072
subst 39042 39038 38638 39071 39073
+ 112 38674
+ 38652 113
= 39075 39076
spec 32134 38630 32135
spec 39077 39021 39078
subst 39037 39039 38639 39074 39079
refl 39033
law 39081
subst 39036 39032 38639 39080 39082
+ 112 30144
+ 1307 113
= 39084 39085
spec 32134 64 32135
spec 39086 39022 39087
subst 39031 39033 38640 39083 39088
= 38628 113
= 38627 1
+ 1 798
+ 51 39092
* 39093 38691
+ 5 452
+ 51 39095
* 39096 39025
= 39097 1
+ 38630 38807
+ 64 39099
+ 38691 39100
+ 38652 38809
+ 1307 39102
+ 39025 39103
= 39104 1
+ 38634 27041
+ 38631 39106
+ 38630 39107
+ 64 39108
+ 5 39109
+ 38656 25118
+ 38653 39111
+ 38652 39112
+ 1307 39113
+ 17 39114
= 39115 1
+ 5 39108
+ 64 39117
+ 17 39113
+ 1307 39119
= 39120 30144
= 39119 1
+ 5 39107
+ 38630 39123
+ 17 39112
+ 38652 39125
= 39126 38674
= 39125 1
+ 5 39106
+ 38631 39129
+ 17 39111
+ 38653 39131
= 39132 38681
+ 17 38688
+ 38656 25
= 39134 39135
spec 38280 38634 38281
spec 39136 27041 39137
refl 39130
law 39139
subst 39133 39129 39020 39138 39140
+ 17 38681
+ 38653 25
= 39142 39143
spec 38280 38631 38281
spec 39144 39106 39145
subst 39128 39130 39021 39141 39146
refl 39124
law 39148
subst 39127 39123 39021 39147 39149
+ 17 38674
+ 38652 25
= 39151 39152
spec 38280 38630 38281
spec 39153 39107 39154
subst 39122 39124 39022 39150 39155
refl 39118
law 39157
subst 39121 39117 39022 39156 39158
+ 17 30144
+ 1307 25
= 39160 39161
spec 38280 64 38281
spec 39162 39108 39163
subst 39116 39118 39023 39159 39164
+ 27041 39100
+ 5 39166
+ 25118 39103
+ 17 39168
= 39169 25
= 39168 1
+ 27041 39099
+ 64 39172
+ 25118 39102
+ 1307 39174
= 39175 30144
= 39174 1
+ 27041 38807
+ 38630 39178
+ 25118 38809
+ 38652 39180
= 39181 38674
= 39180 1
+ 27041 38634
+ 38631 39184
+ 25118 38656
+ 38653 39186
= 39187 38681
spec 38704 38634 38705
refl 39185
law 39190
subst 39188 39184 39106 39189 39191
+ 25118 38681
+ 38653 27055
= 39193 39194
+ 28153 8
+ 28153 1
+ 5 39197
= 39196 39198
all 39199
spec 34 27041 3917
spec 39200 38631 39201
spec 39195 38634 39202
subst 39183 39185 39107 39192 39203
refl 39179
law 39205
subst 39182 39178 39107 39204 39206
+ 25118 38674
+ 38652 27055
= 39208 39209
spec 39200 38630 39201
spec 39210 38807 39211
subst 39177 39179 39108 39207 39212
refl 39173
law 39214
subst 39176 39172 39108 39213 39215
+ 25118 30144
+ 1307 27055
= 39217 39218
spec 39200 64 39201
spec 39219 39099 39220
subst 39171 39173 39109 39216 39221
refl 39167
law 39223
subst 39170 39166 39109 39222 39224
+ 39025 1
+ 17 27055
= 39226 39227
spec 37963 27041 37964
spec 39228 39100 39229
subst 39105 39167 39110 39225 39230
subst 39105 39110 39023 39165 39231
* 51 38691
* 39092 38691
+ 39233 39234
* 51 39025
* 39095 39025
+ 39236 39237
= 39238 1
+ 38691 39234
+ 39025 39237
= 39241 39226
= 39237 1
+ 38630 38634
+ 38978 39244
+ 38652 38656
+ 38980 39246
= 39247 1
+ 38631 39244
+ 64 39249
+ 38653 39246
+ 1307 39251
= 39252 30144
+ 38653 38674
+ 38652 38681
= 39254 39255
+ 28154 1
+ 5 39257
= 38742 39258
all 39259
spec 34 38631 3917
spec 39260 38630 39261
spec 39256 38634 39262
refl 39250
law 39264
subst 39253 39249 39099 39263 39265
spec 38983 39244 38984
subst 39248 39250 39100 39266 39267
* 798 38691
+ 38988 39269
* 5 39025
* 452 39025
+ 39271 39272
= 39273 1
+ 38978 39269
+ 38980 39272
= 39276 38981
= 39272 1
* 798 5
* 798 27041
+ 39279 39280
* 452 17
* 452 25118
+ 39282 39283
= 39284 1
+ 38630 39280
+ 38652 39283
= 39287 38674
= 39283 1
* 112 27041
* 1 39290
* 127 25118
* 5 39292
= 39293 59
= 39292 1
* 934 112
* 1552 127
= 39297 32019
refl 39296
law 39299
subst 39298 934 27041 38997 39300
= 1 39297
* 1552 1
* 127 882
= 39303 39304
spec 32030 17 32031
spec 39305 112 39306
subst 39302 39296 39290 39307 39300
subst 39295 39296 38851 39301 39308
subst 39295 38851 38633 38860 39309
refl 39291
law 39311
subst 39294 39290 38633 39310 39312
spec 32014 27041 32016
subst 39289 39291 38634 39313 39314
refl 39286
law 39316
subst 39288 39280 38634 39315 39317
+ 1 39283
= 39284 39319
= 39282 1
* 1 148
* 5 146
= 39323 59
spec 32020 5 32021
refl 39322
law 39326
subst 39324 148 355 39325 39327
spec 32014 5 32016
subst 39321 39322 38630 39328 39329
refl 39281
law 39331
subst 39320 39279 38630 39330 39332
subst 39285 39286 39244 39318 39333
* 452 25
+ 39282 32012
= 39335 39336
* 28208 8
* 28208 5
* 28208 1
+ 39339 39340
= 39338 39341
all 39342
spec 74 798 3917
spec 39343 5 39344
spec 39337 27041 39345
subst 39278 39281 39244 39334 39346
refl 39275
law 39348
subst 39277 39269 39244 39347 39349
+ 1 39272
= 39273 39351
refl 39270
law 39353
subst 39352 38988 38978 38993 39354
subst 39274 39275 39245 39350 39355
* 39095 1
+ 59 32012
= 39357 39358
spec 79 798 38127
spec 39359 38691 39360
subst 39243 39270 39245 39356 39361
subst 39243 39245 39100 39268 39362
refl 39240
law 39364
subst 39242 39234 39100 39363 39365
+ 1 39237
= 39238 39367
= 39236 1
* 51 27041
+ 218 39370
* 51 25118
+ 1874 39372
= 39373 1
+ 5 39370
+ 17 39372
= 39376 25
spec 56 27041 3917
refl 39375
law 39379
subst 39377 39370 27041 39378 39380
+ 1 39372
= 39373 39382
refl 39371
law 39384
subst 39383 218 5 22788 39385
subst 39374 39375 38691 39381 39386
* 51 25
+ 1874 55
= 39388 39389
* 51 8
+ 218 55
= 39391 39392
all 39393
spec 74 51 3917
spec 39394 5 39395
spec 39390 27041 39396
subst 39369 39371 38691 39387 39397
refl 39235
law 39399
subst 39368 39233 38691 39398 39400
subst 39239 39240 39101 39366 39401
* 39096 1
+ 55 39357
= 39403 39404
spec 22805 39092 22806
spec 39405 38691 39406
subst 39098 39235 39101 39402 39407
subst 39098 39101 39023 39232 39408
* 39093 1020
* 39096 1553
= 39411 39403
refl 39410
law 39413
subst 39412 1020 38691 39001 39414
* 1 1553
= 38627 39416
= 422 1
+ 39092 51
+ 39095 51
= 39420 1
+ 51 798
+ 1 39422
spec 23168 798 23170
+ 798 51
+ 1 39425
+ 452 51
+ 5 39427
= 39428 8
+ 1 452
= 27098 39430
spec 15 798 3917
spec 39431 51 39432
refl 39426
law 39434
subst 39429 39425 39422 39433 39435
+ 39095 1
+ 5 27098
= 39437 39438
spec 22 798 23185
spec 39439 51 39440
subst 39421 39426 39423 39436 39441
subst 39421 39423 39093 39424 39442
s 39092
= 1 39420
+ 39092 0
s 39446
+ 39095 0
s 39448
= 39449 193
add0 39092
law 39451
refl 39447
law 39453
subst 39450 39446 39092 39452 39454
addS 39092 0
law 39456
subst 39421 39447 39444 39455 39457
refl 39419
law 39459
subst 39445 39419 39444 39458 39460
= 422 193
= 421 1
* 23583 1
* 32126 5
= 39465 1
+ 55 882
+ 218 1562
= 39468 1
+ 1 882
+ 5 1562
= 39471 8
refl 39470
law 39473
subst 39472 882 798 32022 39474
+ 1 1562
= 39468 39476
refl 39467
law 39478
subst 39477 55 1 23196 39479
subst 39469 39470 39092 39475 39480
* 32126 1
+ 55 28693
= 39482 39483
spec 22805 112 22806
spec 39484 1 39485
subst 39466 39467 39092 39481 39486
= 421 64
refl 616
law 39489
subst 39488 329 23583 23618 39490
subst 39463 39464 39092 39487 39491
refl 1019
law 39493
subst 39462 616 39092 39492 39494
subst 39418 39444 39419 39461 39495
subst 39418 39419 39093 39443 39496
refl 1021
law 39498
subst 39417 1019 39093 39497 39499
subst 39091 39410 39094 39415 39500
subst 39091 39094 39023 39409 39501
refl 1022
law 39503
subst 39090 1021 39023 39502 39504
subst 38629 39024 38640 39089 39505
subst 38629 38640 1026 39019 39506
gen 39507
gen 39508
gen 39509
gen 39510
mp 1031 38626 39511
intro 39512
imp 1000 37442
all 39514
imp 39515 89
all 39516
imp 39517 89
imp 204 39518
all 39519
spec 39519 1 3917
spec 92 1 3917
mp 92 39521 39522
intro 39523
imp 628 37442
all 39525
imp 39526 89
all 39527
imp 39528 89
imp 292 39529
imp 39519 39530
all 39531
imp 23332 1009
all 39533
imp 39534 89
all 39535
imp 39536 89
imp 97 39537
ind 39519
s 33623
* 39540 1
* 238 0
s 39542
= 39541 39543
imp 39544 89
all 39545
imp 39546 89
imp 23332 39547
all 39548
spec 39535 0 3917
mp 39549 39550 23351
intro 39551
intro 39552
mp 39538 39539 39553
spec 37384 5 37385
mp 102 39555 37387
mp 292 39556 3917
mp 204 3917 39557
* 36894 17
s 39559
= 37452 39560
imp 39561 89
all 39562
imp 39563 89
imp 34177 39564
all 39565
imp 39566 89
all 39567
imp 39568 89
* 961 5
= 39570 37640
imp 39571 89
all 39572
imp 39573 89
imp 39574 89
all 39575
* 1071 5
= 39577 37652
imp 39578 89
all 39579
imp 39580 89
imp 39581 89
all 39582
imp 39583 89
imp 1360 39584
imp 23651 39585
imp 36892 39586
imp 2593 39587
imp 20372 36938
imp 308 39589
all 39590
* 1148 5
s 37678
= 39592 39593
imp 39594 89
all 39595
imp 39596 89
imp 39597 89
all 39598
imp 39599 89
imp 292 39600
imp 29316 39601
imp 39591 39602
imp 2982 39603
all 39604
= 59 400
imp 39606 89
all 39607
imp 39608 89
imp 562 39609
imp 308 39610
all 39611
* 1180 5
* 36192 1
s 39614
= 39613 39615
imp 39616 89
all 39617
imp 39618 89
imp 39619 89
all 39620
imp 39621 89
imp 292 39622
imp 956 39623
imp 39612 39624
imp 1780 39625
all 39626
all 39627
spec 977 112 3917
spec 39628 17 39629
spec 39605 17 39630
spec 39588 5 39631
mp 945 39632 3917
mp 952 39633 3917
mp 29952 39634 29978
mp 1201 39635 3917
* 37783 17
s 39637
= 37811 39638
imp 39639 89
all 39640
imp 39641 89
imp 34192 39642
all 39643
imp 39644 89
all 39645
imp 39646 89
= 7 748
imp 39648 89
all 39649
imp 39650 89
* 37137 1
* 37168 17
s 39653
= 39652 39654
imp 39655 89
all 39656
imp 39657 89
imp 39651 39658
all 39659
imp 39660 89
all 39661
imp 39662 89
* 127 39638
+ 39664 17
* 37783 39665
s 39666
= 37811 39667
imp 39668 89
all 39669
imp 39670 89
imp 34192 39671
all 39672
* 17 37640
+ 39674 1
spec 39661 39675 3917
* 1180 1
= 39677 5
imp 39678 89
all 39679
imp 39680 89
s 37885
* 37506 39682
* 112 39682
+ 39684 5
* 36894 39685
s 39686
= 1 39667
* 37783 1
s 39689
* 127 39690
+ 39691 1
* 37783 39692
s 39693
* 37785 39690
= 39694 39695
* 37168 1
s 39697
* 5 39698
+ 39699 1
* 37168 39700
s 39701
* 37168 5
s 39703
* 39704 39698
= 39702 39705
all 39706
spec 988 36894 3917
spec 39707 112 39708
spec 39696 5 39709
refl 39687
law 39711
subst 39688 39687 39683 39710 39712
imp 5392 89
* 37785 39638
= 37811 39715
imp 39716 89
all 39717
imp 39718 89
* 37168 252
s 39720
= 39677 39721
imp 39722 89
all 39723
imp 39724 89
* 39721 5
= 39677 39726
imp 39727 89
all 39728
imp 39729 89
imp 39725 39730
= 37735 17
imp 39732 89
all 39733
imp 39734 89
= 37735 69
imp 39736 89
all 39737
imp 39738 89
imp 39735 39739
all 39740
* 193 395
s 39742
spec 893 39743 3917
spec 39741 37506 39744
spec 39731 39682 39745
= 39652 39721
imp 39747 89
all 39748
imp 39749 89
imp 16418 39750
spec 39751 1 3917
spec 210 1 3917
spec 209 127 39753
spec 896 1 3917
spec 895 127 39755
mp 34192 39756 3917
mp 2655 39754 39757
mp 39714 39758 3917
mp 1561 39752 39759
mp 37815 39746 39760
mp 39719 3917 39761
intro 39762
* 37168 112
s 39764
* 39721 39765
= 39652 39766
imp 39767 89
all 39768
imp 39769 89
subst 2101 1 127 3917 20280
* 748 400
s 39772
* 39773 1
= 39774 5
imp 39775 89
all 39776
imp 39777 89
* 39682 37506
= 1 39715
* 37785 1
* 1 37785
= 39781 39782
spec 66 37506 3917
spec 39783 39682 39784
refl 39683
law 39786
subst 39780 39683 39779 39785 39787
* 36162 1
= 39789 39638
imp 39790 89
all 39791
imp 39792 89
= 39774 39765
imp 39794 89
all 39795
imp 39796 89
* 39765 5
= 39774 39798
imp 39799 89
all 39800
imp 39801 89
imp 39797 39802
* 2281 511
s 39804
* 39805 1
= 39806 17
imp 39807 89
all 39808
imp 39809 89
= 39806 69
imp 39811 89
all 39812
imp 39813 89
imp 39810 39814
all 39815
spec 893 36133 3917
spec 39816 39682 39817
spec 39803 37506 39818
* 36133 17
= 39820 39682
spec 39791 17 3917
mp 39821 39822 3917
intro 39823
mp 39793 39819 39824
subst 39778 39779 39683 39788 39825
subst 39770 127 1 39771 39826
mp 39719 3917 39827
intro 39828
mp 39714 39763 39829
intro 39830
dne 39831
subst 39681 39683 39687 39713 39832
intro 39833
gen 39834
mp 39673 39676 39835
intro 39836
mp 39663 3917 39837
intro 39838
gen 39839
mp 39573 3917 39840
intro 39841
dne 39842
mp 39647 3917 39843
intro 39844
gen 39845
mp 39576 39636 39846
intro 39847
dne 39848
mp 39569 3917 39849
intro 39850
gen 39851
mp 39517 39558 39852
intro 39853
dne 39854
intro 39855
intro 39856
gen 39857
mp 39532 39554 39858
mp 39520 39524 39859
intro 39860
intro 39861
gen 39862
gen 39863
mp 1018 39513 39864
intro 39865
s 148
* 17 39867
+ 39868 5
* 112 39869
s 39870
= 39871 1
* 17 17
* 5 39873
* 1 39874
+ 22810 1307
+ 39875 39876
+ 51 39877
s 934
* 39879 39867
= 1 39880
= 39880 1
+ 51 1307
+ 51 22810
* 39883 39884
+ 51 27041
+ 51 355
* 39886 39887
= 39888 1
+ 39875 1307
+ 39884 39890
* 5 38633
+ 39892 27041
+ 39887 39893
= 39894 1
+ 22810 39890
+ 51 39896
+ 355 39893
+ 51 39898
= 39899 304
+ 39892 1
+ 355 39901
+ 39892 14900
= 39902 39903
+ 28186 8
+ 5 28260
= 39905 39906
all 39907
spec 34 22810 3917
spec 39908 39875 39909
spec 39904 1307 39910
refl 39897
law 39912
subst 39900 39896 39877 39911 39913
+ 39887 1
+ 51 14900
= 39915 39916
+ 22801 1
= 39918 23167
all 39919
spec 23 51 3917
spec 39920 22810 39921
spec 39917 39890 39922
subst 39895 39897 39878 39914 39923
* 51 39884
* 1307 39884
+ 39925 39926
* 51 39887
* 27041 39887
+ 39928 39929
= 39930 1
+ 39884 39926
+ 39887 39929
= 39933 39915
= 39929 1
+ 1307 39875
spec 30146 39875 30147
* 1307 22810
+ 38918 39938
* 27041 51
* 27041 355
+ 39940 39941
= 39942 1
+ 1307 39938
+ 27041 39941
= 39945 27042
= 39941 1
* 1 39873
* 5 39948
* 5 38632
* 17 39950
= 39951 1
* 64 39873
spec 38927 39873 38928
* 59 39873
* 69 38632
* 1 38632
= 39956 39957
= 70 22810
spec 66 5 3917
spec 39959 1 39960
refl 39955
law 39962
subst 39958 59 64 39961 39963
= 1 39956
* 148 1
* 112 59
= 39966 39967
all 39968
spec 86 5 3917
spec 39969 1 39970
spec 84 39873 39971
subst 39965 39955 39949 39972 39963
subst 39952 39955 39953 39964 39973
subst 39952 39953 39875 39954 39974
* 17 22810
* 5 39976
* 112 355
* 17 39978
= 39979 70
= 39978 1
* 22810 17
* 355 1
* 5 882
= 39983 39984
spec 85 17 32015
spec 39985 17 39986
* 70 17
* 148 112
= 39989 798
spec 30137 1 30138
refl 39988
law 39992
subst 39990 70 22810 39991 39993
= 1 39989
spec 28217 1 28218
spec 39968 17 39996
subst 39995 39988 39976 39997 39993
subst 39981 39988 39982 39994 39998
subst 39981 39982 39948 39987 39999
refl 39977
law 40001
subst 39980 39976 39948 40000 40002
* 17 882
= 38945 40004
spec 39969 17 39970
spec 40005 22810 40006
subst 39947 39977 39949 40003 40007
subst 39947 39949 39875 39975 40008
refl 39944
law 40010
subst 39946 39938 39875 40009 40011
+ 1 39941
= 39942 40013
spec 53 1307 3917
refl 39939
law 40016
subst 40014 38918 1307 40015 40017
subst 39943 39944 39936 40012 40018
* 27041 304
+ 39940 38945
= 40020 40021
* 25118 8
* 25118 5
+ 40024 38856
= 40023 40025
all 40026
spec 74 1307 3917
spec 40027 51 40028
spec 40022 22810 40029
subst 39935 39939 39936 40019 40030
subst 39935 39936 39890 39937 40031
refl 39932
law 40033
subst 39934 39926 39890 40032 40034
+ 1 39929
= 39930 40036
= 39928 1
* 51 51
* 51 22810
+ 40039 40040
* 51 355
+ 40039 40042
= 40043 1
+ 51 40040
+ 51 40042
= 40046 304
spec 56 22810 3917
refl 40045
law 40049
subst 40047 40040 22810 40048 40050
+ 1 40042
= 40043 40052
spec 56 51 3917
refl 40041
law 40055
subst 40053 40039 51 40054 40056
subst 40044 40045 39884 40051 40057
* 51 304
+ 40039 55
= 40059 40060
spec 39394 51 39395
spec 40061 22810 40062
subst 40038 40041 39884 40058 40063
refl 39927
law 40065
subst 40037 39925 39884 40064 40066
subst 39931 39932 39891 40035 40067
* 39886 1
+ 55 38945
= 40069 40070
spec 22805 1307 22806
spec 40071 39884 40072
subst 39889 39927 39891 40068 40073
subst 39889 39891 39878 39924 40074
* 39883 979
* 39886 39867
= 40077 40069
= 39867 1
+ 22810 51
+ 1 355
= 14900 40081
spec 15 22810 3917
spec 40082 51 40083
s 22810
+ 355 51
= 1 40086
= 40086 1
+ 22810 0
s 40089
+ 355 0
s 40091
= 40092 193
add0 22810
law 40094
refl 40090
law 40096
subst 40093 40089 22810 40095 40097
addS 22810 0
law 40099
subst 40088 40090 40085 40098 40100
refl 40080
law 40102
subst 40087 40080 40085 40101 40103
= 39867 193
refl 979
law 40106
subst 40105 70 22810 39991 40107
subst 40079 40085 40080 40104 40108
subst 40079 40080 39884 40084 40109
refl 40076
law 40111
subst 40078 979 39884 40110 40112
* 1 39867
= 39880 40114
= 39879 1
+ 1307 51
spec 30146 51 30147
s 1307
+ 27041 51
= 1 40120
= 40120 1
+ 1307 0
s 40123
+ 27041 0
s 40125
= 40126 193
add0 1307
law 40128
refl 40124
law 40130
subst 40127 40123 1307 40129 40131
addS 1307 0
law 40133
subst 40122 40124 40119 40132 40134
refl 40117
law 40136
subst 40121 40117 40119 40135 40137
= 39879 193
refl 984
law 40140
subst 40139 69 1307 30139 40141
subst 40116 40119 40117 40138 40142
subst 40116 40117 39883 40118 40143
refl 985
law 40145
subst 40115 984 39883 40144 40146
subst 39882 40076 39885 40113 40147
subst 39882 39885 39878 40075 40148
subst 39881 985 39878 40149 40146
+ 39877 51
+ 355 27041
+ 39892 40152
+ 40153 51
= 40154 1
+ 51 39876
+ 39875 40156
+ 39892 304
+ 51 39901
= 40158 40159
* 17 38655
+ 40161 8
+ 40161 1
+ 5 40163
= 40162 40164
all 40165
spec 34 39875 3917
spec 40166 51 40167
spec 40160 39876 40168
+ 39876 51
+ 39875 40170
+ 40152 51
+ 39892 40172
= 40173 39901
= 40172 1
+ 22810 39883
+ 355 304
= 40177 39916
spec 39908 51 39909
spec 40178 1307 40179
+ 22810 40117
+ 355 40120
= 40182 14900
refl 40181
law 40184
subst 40183 40117 39883 40118 40185
+ 40152 1
+ 355 27042
= 40187 40188
+ 28186 5
+ 40190 1
= 40191 39905
all 40192
spec 23 22810 3917
spec 40193 1307 40194
spec 40189 51 40195
subst 40175 40181 40176 40186 40196
subst 40175 40176 40156 40180 40197
refl 40171
law 40199
subst 40174 40170 40156 40198 40200
+ 40153 1
+ 39892 40187
= 40202 40203
+ 40161 5
+ 40205 1
= 40206 40162
all 40207
spec 23 39875 3917
spec 40208 39876 40209
spec 40204 51 40210
subst 40155 40171 40157 40201 40211
subst 40155 40157 39878 40169 40212
s 39877
= 1 40154
+ 39877 0
s 40216
+ 40153 0
s 40218
= 40219 193
add0 39877
law 40221
refl 40217
law 40223
subst 40220 40216 39877 40222 40224
addS 39877 0
law 40226
subst 40155 40217 40214 40225 40227
refl 40151
law 40229
subst 40215 40151 40214 40228 40230
= 39871 193
= 39870 1
* 1 1307
+ 40234 5
+ 1 40235
* 17 40236
* 5 27041
+ 40238 17
+ 5 40239
* 112 40240
= 40241 1
* 17 40235
+ 70 40243
* 112 40239
+ 148 40245
= 40246 1
+ 22810 40243
+ 355 40245
= 40249 14900
= 40245 1
* 17 40234
+ 40252 69
* 112 40238
+ 40254 934
= 40255 1
+ 39875 69
+ 39892 934
= 40258 39901
refl 40257
law 40260
subst 40259 69 1307 30139 40261
= 40255 30260
= 40254 1
* 17 1307
* 1 40265
* 5 39290
= 40267 59
= 39290 1
* 1307 17
spec 40005 17 40006
* 69 17
= 39296 798
refl 40272
law 40274
subst 40273 69 1307 30139 40275
= 1 39296
* 934 1
* 112 70
= 40278 40279
spec 28217 5 28218
spec 40280 17 40281
subst 40277 40272 40265 40282 40275
subst 40269 40272 40270 40276 40283
subst 40269 40270 39874 40271 40284
refl 40266
law 40286
subst 40268 40265 39874 40285 40287
* 22810 1307
spec 39985 1307 39986
* 70 1307
* 148 27041
= 40292 38631
refl 40291
law 40294
subst 40293 70 22810 39991 40295
= 1 40292
spec 39968 1307 39996
subst 40297 40291 40252 40298 40295
subst 40264 40291 40289 40296 40299
subst 40264 40289 40266 40290 40300
subst 40264 40266 39875 40288 40301
refl 40253
law 40303
subst 40263 40252 39875 40302 40304
subst 40256 40257 39890 40262 40305
+ 40238 1
* 112 40307
+ 40254 882
= 40308 40309
spec 28696 40234 28697
spec 40310 5 40311
subst 40251 40253 39890 40306 40312
refl 40248
law 40314
subst 40250 40243 39890 40313 40315
+ 1 40245
= 40246 40317
refl 40244
law 40319
subst 40318 70 22810 39991 40320
subst 40247 40248 39896 40316 40321
spec 28696 1 28697
spec 38064 40235 40323
subst 40242 40244 39896 40322 40324
subst 40242 39896 39877 39911 40325
= 39870 882
= 39869 1
+ 40235 1
+ 40239 5
= 40330 1
+ 40234 13
+ 40238 8
+ 5 40307
= 40333 40334
* 17 25118
+ 40336 8
+ 40336 1
+ 5 40338
= 40337 40339
all 40340
spec 34 40234 3917
spec 40341 1 40342
spec 40335 5 40343
+ 40234 8
+ 40238 18
= 40346 40307
refl 40345
law 40348
subst 40347 8 13 38239 40349
+ 40239 1
+ 40238 25
= 40351 40352
+ 40336 5
+ 40354 1
= 40355 40337
all 40356
spec 23 40234 3917
spec 40357 5 40358
spec 40353 1 40359
subst 40331 40345 40332 40350 40360
subst 40331 40332 40236 40344 40361
= 39869 13
= 39868 1
* 5 39884
* 17 39887
= 40366 1
+ 5 40234
spec 27838 40234 27839
* 5 22810
+ 38049 40370
* 17 355
+ 28671 40372
= 40373 1
+ 5 40370
+ 17 40372
= 40376 25
= 40372 1
* 64 17
spec 38927 17 38928
* 59 17
* 69 112
= 40382 798
refl 40381
law 40384
subst 40383 59 64 39961 40385
= 1 40382
spec 84 17 39971
subst 40387 40381 40370 40388 40385
subst 40378 40381 40379 40386 40389
subst 40378 40379 40234 40380 40390
refl 40375
law 40392
subst 40377 40370 40234 40391 40393
+ 1 40372
= 40373 40395
refl 40371
law 40397
subst 40396 38049 5 31803 40398
subst 40374 40375 40368 40394 40399
spec 38080 22810 38081
subst 40367 40371 40368 40400 40401
subst 40367 40368 40235 40369 40402
= 39868 70
refl 980
law 40405
subst 40404 979 39884 40110 40406
subst 40364 40365 40235 40403 40407
refl 981
law 40409
subst 40363 980 40235 40408 40410
subst 40328 40329 40236 40362 40411
refl 982
law 40413
subst 40327 981 40236 40412 40414
subst 40233 40237 39877 40326 40415
refl 983
law 40417
subst 40232 982 39877 40416 40418
subst 39872 40214 40151 40231 40419
subst 39872 40151 39878 40213 40420
subst 39872 39878 985 40150 40421
gen 40422
gen 40423
gen 40424
mp 989 39866 40425
intro 40426
* 35501 5
* 36133 1
s 40429
= 40428 40430
imp 40431 89
all 40432
imp 40433 89
imp 40434 89
all 40435
imp 40436 89
= 58 252
imp 40438 89
all 40439
spec 36891 193 3917
spec 483 1 3917
mp 483 40441 40442
imp 1117 186
imp 30210 40444
spec 23341 17 23342
spec 40445 112 40446
+ 193 5
= 40448 17
spec 998 5 3917
+ 6 17
= 40451 1
+ 51 13
+ 168 5
= 1 40454
= 40454 1
+ 30245 5
= 40457 1
+ 51 18
= 40459 304
refl 23167
law 40461
subst 40460 8 13 38239 40462
+ 30245 1
+ 51 25
= 40464 40465
spec 39920 5 39921
spec 40466 1 40467
subst 40458 23167 40453 40463 40468
= 40454 13
refl 7
law 40471
subst 40470 6 22801 27860 40472
subst 40456 39918 40453 40469 40473
subst 40455 7 40453 40474 40472
+ 304 5
spec 39920 1 39921
spec 39919 5 40477
= 40451 42
refl 40448
law 40480
subst 40479 193 304 28086 40481
subst 40452 40476 40453 40478 40482
subst 40452 40453 7 40475 40483
subst 40452 7 17 3917 40484
mp 40449 40450 40485
intro 40486
mp 1000 40447 40487
mp 29237 40488 3917
mp 1360 40443 40489
* 37028 5
s 39789
= 40491 40492
imp 40493 89
all 40494
imp 40495 89
imp 40496 89
all 40497
imp 40498 89
* 35501 1
* 35500 35500
* 35500 40501
s 40502
= 40500 40503
imp 40504 89
all 40505
= 304 35500
imp 40507 89
all 40508
imp 40509 89
spec 932 957 3917
= 304 421
imp 40512 89
all 40513
imp 40514 89
imp 308 40515
imp 33577 40516
spec 816 168 3917
spec 40517 252 40518
mp 33573 40519 37618
mp 2982 40520 3917
mp 40510 40511 40521
* 531 400
s 40523
* 40524 5
s 39774
= 40525 40526
imp 40527 89
all 40528
imp 40529 89
imp 40530 89
all 40531
imp 40532 89
* 420 17
* 420 37027
* 40534 40535
+ 40536 5
* 37028 40537
= 40538 40492
imp 40539 89
all 40540
imp 40541 89
* 329 35500
* 29544 40543
+ 40544 1
spec 40531 40545 3917
* 35501 40545
* 36133 40544
s 40548
= 40547 40549
spec 40540 40544 3917
= 40538 1
* 35501 40544
+ 40553 40500
* 37028 40536
+ 40555 40491
= 40556 1
+ 40553 40503
* 37027 37027
* 37027 40559
s 40560
+ 40555 40561
= 40562 1
* 1070 40544
s 40564
+ 40553 40565
* 36046 40536
s 40567
+ 40555 40568
= 40569 1
+ 35501 1070
* 40571 40544
s 40572
+ 37028 36046
* 40574 40536
s 40575
* 1 40536
s 40577
= 40576 40578
= 1 36162
= 36162 1
+ 329 168
* 40582 395
s 40583
+ 420 329
* 40585 309
s 40586
= 40587 1
+ 35500 1070
s 40589
= 1 40574
+ 37028 1
+ 37027 1
s 40593
= 40592 40594
spec 11 35500 3917
spec 40595 1070 40596
refl 40571
law 40598
subst 40591 40571 40590 40597 40599
= 40587 193
* 40585 1
+ 600 616
= 40602 40603
+ 531 5
* 40605 1
* 531 1
+ 40607 59
= 40606 40608
all 40609
spec 80 329 3917
spec 40610 168 40611
spec 40604 395 40612
refl 40584
law 40614
subst 40601 40583 40589 40613 40615
subst 40588 40590 40571 40600 40616
s 31909
= 36162 40618
+ 329 17
s 40620
= 1 40585
addS 329 17
law 40623
refl 40582
law 40625
subst 40622 40582 40621 40624 40626
= 531 193
+ 420 112
= 1 40629
refl 40620
law 40631
subst 40630 40620 127 3917 40632
refl 420
law 40634
subst 40628 127 40620 40633 40635
subst 38212 40621 40582 40627 40636
refl 36133
law 40638
subst 40619 420 40582 40637 40639
subst 40581 40584 40571 40617 40640
subst 40580 36133 40571 40641 40639
refl 40573
law 40643
subst 40579 40571 36133 40642 40644
+ 40553 40564
s 40646
+ 40555 40567
s 40648
= 40649 193
= 1 40575
* 40574 1
* 37028 1
* 36046 1
+ 40653 40654
= 40652 40655
+ 40524 5
* 40657 1
* 40524 1
+ 40659 59
= 40658 40660
all 40661
spec 80 35501 3917
spec 40662 1070 40663
spec 40656 40544 40664
refl 40572
law 40666
subst 40651 40572 40646 40665 40667
refl 40647
law 40669
subst 40650 40646 40572 40668 40670
addS 40553 40564
law 40672
subst 40570 40647 40573 40671 40673
subst 40570 40573 40549 40645 40674
+ 40555 193
= 40562 40676
= 1 40567
= 40567 1
* 168 29544
* 395 40543
* 40680 40681
* 309 40535
* 1 40683
= 40684 40560
* 329 40534
= 1 40686
= 40686 1
* 329 33635
* 329 17
* 420 40690
= 40691 600
refl 40689
law 40693
subst 40692 33635 395 3917 40694
+ 40238 355
+ 1307 40696
+ 5 40697
= 1 40691
= 40691 1
+ 5 1307
* 23583 40701
* 32126 38635
= 40703 1
+ 40701 40696
+ 38635 1
+ 17 27042
= 40706 40707
spec 37963 1307 37964
spec 40708 40696 40709
* 51 40701
* 112 40701
+ 40711 40712
* 51 38635
* 127 38635
+ 40714 40715
= 40716 1
+ 40701 40712
+ 38635 40715
= 40719 40706
= 40715 1
+ 355 40238
= 28260 28187
spec 15 355 3917
spec 40723 40238 40724
* 112 1307
+ 148 40726
* 127 27041
+ 146 40728
= 40729 1
+ 355 40726
+ 28186 40728
= 40732 28260
= 40728 1
* 5 934
* 17 1552
= 40736 70
refl 40735
law 40738
subst 40737 934 27041 38997 40739
* 355 17
* 28186 1
* 17 28693
= 40742 40743
spec 39969 112 39970
spec 40744 17 40745
* 148 17
* 146 112
= 40748 798
refl 40747
law 40750
subst 40749 148 355 39325 40751
= 1 40748
* 146 1
* 127 70
= 40754 40755
spec 32030 5 32031
spec 40756 17 40757
subst 40753 40747 40726 40758 40751
subst 40734 40747 40741 40752 40759
subst 40734 40741 40735 40746 40760
subst 40734 40735 40238 40740 40761
refl 40731
law 40763
subst 40733 40726 40238 40762 40764
+ 1 40728
= 40729 40766
refl 40727
law 40768
subst 40767 148 355 39325 40769
subst 40730 40731 40722 40765 40770
* 127 25
+ 146 28693
= 40772 40773
* 252 8
+ 16560 27668
= 40775 40776
all 40777
spec 74 112 3917
spec 40778 5 40779
spec 40774 1307 40780
subst 40721 40727 40722 40771 40781
subst 40721 40722 40696 40725 40782
refl 40718
law 40784
subst 40720 40712 40696 40783 40785
+ 1 40715
= 40716 40787
= 40714 1
* 51 1307
+ 218 40790
+ 1874 39370
= 40792 1
+ 5 40790
+ 17 39370
= 40795 25
spec 56 1307 3917
refl 40794
law 40798
subst 40796 40790 1307 40797 40799
+ 1 39370
= 40792 40801
refl 40791
law 40803
subst 40802 218 5 22788 40804
subst 40793 40794 40701 40800 40805
spec 39390 1307 39396
subst 40789 40791 40701 40806 40807
refl 40713
law 40809
subst 40788 40711 40701 40808 40810
subst 40717 40718 40705 40786 40811
spec 39484 40701 39485
subst 40704 40713 40705 40812 40813
subst 40704 40705 40698 40710 40814
* 23583 33635
* 32126 40690
= 40817 39482
= 40690 1
* 30245 5
* 23583 17
= 40821 1
+ 218 69
+ 1874 934
= 40824 1
+ 5 69
+ 17 934
= 40827 25
refl 40826
law 40829
subst 40828 69 1307 30139 40830
= 40824 30260
refl 40823
law 40833
subst 40832 218 5 22788 40834
subst 40825 40826 40701 40831 40835
= 39464 39467
spec 22805 17 22806
spec 40837 5 40838
subst 40822 40823 40701 40836 40839
= 40690 22810
refl 33635
law 40842
subst 40841 168 30245 32116 40843
subst 40819 40820 40701 40840 40844
refl 40816
law 40846
subst 40818 33635 40701 40845 40847
* 1 40690
= 40691 40849
subst 40850 329 23583 23618 40694
subst 40700 40816 40702 40848 40851
subst 40700 40702 40698 40815 40852
subst 40699 40689 40698 40853 40694
+ 5 355
* 30245 40855
+ 17 28186
* 23583 40857
= 40858 1
+ 1307 40238
+ 40855 40860
+ 27041 40336
+ 40857 40862
= 40863 1
+ 355 40860
+ 5 40865
+ 28186 40862
+ 17 40867
= 40868 25
= 40867 1
+ 1307 40722
+ 28186 40336
+ 27041 40872
= 40873 27042
refl 40871
law 40875
subst 40874 40722 40696 40725 40876
+ 28186 27042
+ 27041 28260
= 40878 40879
+ 1219 8
+ 5 28261
= 40881 40882
all 40883
spec 34 355 3917
spec 40884 1307 40885
spec 40880 40238 40886
subst 40870 40871 40697 40877 40887
refl 40866
law 40889
subst 40869 40865 40697 40888 40890
+ 40857 1
+ 17 28260
= 40892 40893
spec 37963 355 37964
spec 40894 40860 40895
subst 40864 40866 40698 40891 40896
* 51 40855
* 17 40855
+ 40898 40899
* 51 40857
* 112 40857
+ 40901 40902
= 40903 1
+ 40855 40899
+ 40857 40902
= 40906 40892
= 40902 1
+ 69 40372
* 112 28186
+ 934 40910
= 40911 1
+ 1307 40372
+ 27041 40910
= 40914 27042
= 40910 1
* 1307 112
spec 40005 112 40006
* 934 127
= 40919 32019
refl 40382
law 40921
subst 40920 69 1307 30139 40922
= 1 40919
spec 40280 112 40281
subst 40924 40382 40372 40925 40922
subst 40916 40382 40917 40923 40926
subst 40916 40917 40238 40918 40927
refl 40913
law 40929
subst 40915 40372 40238 40928 40930
+ 1 40910
= 40911 40932
refl 40909
law 40934
subst 40933 69 1307 30139 40935
subst 40912 40913 40860 40931 40936
* 112 25
+ 934 882
= 40938 40939
spec 28696 5 28697
spec 40940 355 40941
subst 40908 40909 40860 40937 40942
refl 40905
law 40944
subst 40907 40899 40860 40943 40945
+ 1 40902
= 40903 40947
= 40901 1
+ 218 40042
* 51 28186
+ 1874 40951
= 40952 1
+ 5 40042
+ 17 40951
= 40955 25
spec 56 355 3917
refl 40954
law 40958
subst 40956 40042 355 40957 40959
+ 1 40951
= 40952 40961
refl 40950
law 40963
subst 40962 218 5 22788 40964
subst 40953 40954 40855 40960 40965
spec 39390 355 39396
subst 40949 40950 40855 40966 40967
refl 40900
law 40969
subst 40948 40898 40855 40968 40970
subst 40904 40905 40861 40946 40971
spec 40837 40855 40838
subst 40859 40900 40861 40972 40973
subst 40859 40861 40698 40897 40974
* 30245 29544
* 23583 40534
= 40977 39464
= 40534 1
* 23583 5
* 32126 17
= 40981 1
+ 218 148
+ 1874 146
= 40984 1
+ 5 148
+ 17 146
= 40987 25
refl 40986
law 40989
subst 40988 148 355 39325 40990
+ 1 146
= 40984 40992
refl 40983
law 40994
subst 40993 218 5 22788 40995
subst 40985 40986 40855 40991 40996
spec 39484 5 39485
subst 40982 40983 40855 40997 40998
= 40534 22810
refl 29544
law 41001
subst 41000 329 23583 23618 41002
subst 40979 40980 40855 40999 41003
refl 40976
law 41005
subst 40978 29544 40855 41004 41006
* 1 40534
= 40686 41008
refl 40680
law 41010
subst 41009 168 30245 32116 41011
subst 40688 40976 40856 41007 41012
subst 40688 40856 40698 40975 41013
subst 40688 40698 40689 40854 41014
subst 40688 40689 35500 40695 41015
subst 40687 40680 35500 41016 41011
* 37027 1
= 41018 40560
= 1 40683
= 40683 1
* 395 329
* 41022 35500
* 309 420
* 41024 37027
* 1 37027
= 41025 41026
= 28060 31909
spec 66 395 3917
spec 41028 329 41029
refl 41023
law 41031
subst 41027 41022 35500 41030 41032
= 1 41025
* 41024 1
* 309 600
= 41035 41036
* 4029 1
* 400 59
= 41038 41039
all 41040
spec 86 395 3917
spec 41041 329 41042
spec 41037 35500 41043
subst 41034 41023 40681 41044 41032
subst 41021 41023 40501 41033 41045
refl 40681
law 41047
subst 41020 40681 40501 41046 41048
refl 40502
law 41050
subst 41019 40501 40681 41049 41051
subst 40685 35500 40680 41017 41052
* 40534 1
* 36046 41054
* 40686 28060
= 41055 41056
* 36092 59
* 421 33135
= 41058 41059
all 41060
* 531 17
* 41062 59
* 532 70
= 41063 41064
all 41065
all 41066
spec 940 168 3917
spec 41067 395 41068
spec 41061 29544 41069
spec 41057 40543 41070
subst 40679 40682 40502 41053 41071
refl 40564
law 41073
subst 40678 40564 40502 41072 41074
refl 40558
law 41076
subst 40677 40502 40564 41075 41077
subst 40563 40566 40549 40675 41078
+ 40555 1
= 40556 41080
refl 40554
law 41082
subst 41081 40500 40503 3917 41083
subst 40557 40558 40549 41079 41084
+ 40536 1
* 37028 41086
+ 40555 40653
= 41087 41088
* 40524 8
+ 40525 40659
= 41090 41091
all 41092
spec 74 35501 3917
spec 41093 40544 41094
spec 41089 1 41095
subst 40552 40554 40549 41085 41096
mp 40550 40551 41097
intro 41098
mp 40542 40546 41099
intro 41100
mp 40533 3917 41101
intro 41102
gen 41103
mp 40506 40522 41104
intro 41105
dne 41106
mp 40499 3917 41107
intro 41108
gen 41109
mp 40440 40490 41110
intro 41111
dne 41112
mp 40437 3917 41113
intro 41114
gen 41115
mp 291 3917 41116
intro 41117
dne 41118
intro 41119
intro 41120
intro 41121
intro 41122
gen 41123
gen 41124
gen 41125
gen 41126
mp 978 40427 41127
intro 41128
* 1552 69
= 41130 1
* 112 83
* 112 69
* 127 41133
= 41134 1
* 112 38926
* 146 148
= 1 41137
spec 40756 70 40757
refl 936
law 41140
subst 41138 936 41136 41139 41141
= 41134 28693
= 41133 1
* 17 148
= 1 41145
= 41145 1
= 41145 70
refl 38926
law 41149
subst 41148 70 22810 39991 41150
subst 41147 40370 40234 40391 41151
subst 41146 38926 40234 41152 41150
* 17 64
= 40726 1
* 1 69
= 40735 59
refl 41156
law 41158
subst 41157 69 1307 30139 41159
* 22810 5
spec 39985 5 39986
* 70 5
= 40747 22810
refl 41163
law 41165
subst 41164 70 22810 39991 41166
= 1 40747
spec 39968 5 39996
subst 41168 41163 41154 41169 41166
subst 41155 41163 41161 41167 41170
subst 41155 41161 41156 41162 41171
subst 41155 41156 40234 41160 41172
= 41133 882
refl 83
law 41175
subst 41174 59 64 39961 41176
subst 41144 41154 40234 41173 41177
subst 41144 40234 38926 41153 41178
refl 41132
law 41180
subst 41143 83 38926 41179 41181
subst 41135 41136 936 41142 41182
spec 39305 59 39306
subst 41131 41132 936 41183 41184
gen 41185
gen 41186
gen 41187
gen 41188
mp 941 41129 41189
intro 41190
* 17 39873
s 41192
= 33638 41193
imp 41194 89
all 41195
imp 41196 89
s 59
* 6 41198
= 41199 927
spec 41195 41198 3917
s 64
* 193 41202
* 1 1
* 1 41204
s 41205
= 41203 41206
* 6 5
s 41208
* 34542 41209
= 41210 1
+ 41204 41205
+ 41204 41212
+ 41204 41213
+ 1 41214
+ 1 41215
+ 1 41216
+ 51 41217
+ 51 41218
* 193 193
* 193 41220
s 41221
* 6 6
* 6 41223
s 41224
= 1 41225
= 41225 1
+ 41218 51
+ 925 926
+ 925 41229
+ 925 41230
+ 5 41231
+ 5 41232
+ 5 41233
+ 51 41234
+ 41235 51
= 41236 1
+ 41217 51
+ 51 41238
+ 41234 51
+ 51 41240
= 41241 304
= 41240 1
+ 51 41216
+ 1 41244
spec 23168 41216 23170
+ 41216 51
+ 1 41247
+ 41233 51
+ 5 41249
= 41250 8
= 41249 1
+ 51 41215
+ 1 41253
spec 23168 41215 23170
+ 41215 51
+ 1 41256
+ 41232 51
+ 5 41258
= 41259 8
= 41258 1
+ 51 41214
+ 1 41262
spec 23168 41214 23170
+ 41214 51
+ 1 41265
+ 41231 51
+ 5 41267
= 41268 8
= 41267 1
+ 51 41213
+ 41204 41271
+ 925 304
+ 925 1
+ 51 41274
= 41273 41275
+ 39873 8
+ 39873 1
+ 5 41278
= 41277 41279
all 41280
spec 34 41204 3917
spec 41281 51 41282
spec 41276 41213 41283
+ 41213 51
+ 41204 41285
+ 41230 51
+ 925 41287
= 41288 41274
= 41287 1
+ 51 41212
+ 41204 41291
spec 41276 41212 41283
+ 41212 51
+ 41204 41294
+ 41229 51
+ 925 41296
= 41297 41274
= 41296 1
+ 51 41205
+ 41204 41300
spec 41276 41205 41283
+ 41205 51
+ 41204 41303
+ 926 51
+ 925 41305
= 41306 41274
+ 926 1
+ 1 926
= 41308 41309
spec 15 41205 3917
spec 41310 51 41311
refl 41304
law 41313
subst 41307 41303 41300 41312 41314
+ 41229 1
+ 925 41308
= 41316 41317
+ 39873 5
+ 41319 1
= 41320 41277
all 41321
spec 23 41204 3917
spec 41322 41205 41323
spec 41318 51 41324
subst 41299 41304 41301 41315 41325
subst 41299 41301 41291 41302 41326
refl 41295
law 41328
subst 41298 41294 41291 41327 41329
+ 41230 1
+ 925 41316
= 41331 41332
spec 41322 41212 41323
spec 41333 51 41334
subst 41290 41295 41292 41330 41335
subst 41290 41292 41271 41293 41336
refl 41286
law 41338
subst 41289 41285 41271 41337 41339
+ 41231 1
+ 925 41331
= 41341 41342
spec 41322 41213 41323
spec 41343 51 41344
subst 41270 41286 41272 41340 41345
subst 41270 41272 41262 41284 41346
refl 41266
law 41348
subst 41269 41265 41262 41347 41349
+ 41232 1
+ 5 41341
= 41351 41352
spec 22 41214 23185
spec 41353 51 41354
subst 41261 41266 41263 41350 41355
subst 41261 41263 41253 41264 41356
refl 41257
law 41358
subst 41260 41256 41253 41357 41359
+ 41233 1
+ 5 41351
= 41361 41362
spec 22 41215 23185
spec 41363 51 41364
subst 41252 41257 41254 41360 41365
subst 41252 41254 41244 41255 41366
refl 41248
law 41368
subst 41251 41247 41244 41367 41369
+ 41234 1
+ 5 41361
= 41371 41372
spec 22 41216 23185
spec 41373 51 41374
subst 41243 41248 41245 41370 41375
subst 41243 41245 41218 41246 41376
refl 41239
law 41378
subst 41242 41238 41218 41377 41379
+ 41235 1
+ 51 41371
= 41381 41382
spec 39920 41217 39921
spec 41383 51 41384
subst 41237 41239 41219 41380 41385
s 41218
= 1 41236
+ 41218 0
s 41389
+ 41235 0
s 41391
= 41392 193
add0 41218
law 41394
refl 41390
law 41396
subst 41393 41389 41218 41395 41397
addS 41218 0
law 41399
subst 41237 41390 41387 41398 41400
refl 41228
law 41402
subst 41388 41228 41387 41401 41403
= 41225 193
= 41224 1
+ 1 41204
+ 1 41407
+ 51 41408
* 304 41409
+ 5 925
+ 5 41411
+ 51 41412
* 22801 41413
= 41414 1
+ 1 41213
+ 41409 41416
+ 5 41230
+ 41413 41418
= 41419 1
+ 41408 41416
+ 51 41421
+ 41412 41418
+ 51 41423
= 41424 304
= 41423 1
+ 41407 41416
+ 1 41427
+ 41411 41418
+ 5 41429
= 41430 8
= 41429 1
+ 41204 41416
+ 1 41433
+ 925 41418
+ 5 41435
= 41436 8
+ 925 8
+ 5 41274
= 41438 41439
spec 41281 1 41282
spec 41440 41213 41441
refl 41434
law 41443
subst 41437 41433 41215 41442 41444
+ 41411 1
= 41446 41439
spec 22 41204 23185
spec 41447 41416 41448
subst 41432 41434 41216 41445 41449
refl 41428
law 41451
subst 41431 41427 41216 41450 41452
+ 41412 1
+ 5 41446
= 41454 41455
spec 22 41407 23185
spec 41456 41416 41457
subst 41426 41428 41217 41453 41458
refl 41422
law 41460
subst 41425 41421 41217 41459 41461
+ 41413 1
+ 51 41454
= 41463 41464
spec 39920 41408 39921
spec 41465 41416 41466
subst 41420 41422 41218 41462 41467
* 51 41409
* 1 41409
+ 41469 41470
* 51 41413
* 5 41413
+ 41472 41473
= 41474 1
+ 41409 41470
+ 41413 41473
= 41477 41463
= 41473 1
* 1 41408
+ 52 41480
* 5 41412
+ 38049 41482
= 41483 1
+ 1 41480
+ 5 41482
= 41486 8
= 41482 1
* 1 41407
+ 41204 41489
* 5 41411
+ 925 41491
= 41492 41274
* 5 8
+ 925 59
= 41494 41495
spec 73 1 38101
spec 41496 41204 41497
refl 41490
law 41499
subst 41493 41489 41212 41498 41500
spec 41496 41407 41497
subst 41488 41490 41213 41501 41502
refl 41485
law 41504
subst 41487 41480 41213 41503 41505
+ 1 41482
= 41483 41507
refl 41481
law 41509
subst 41508 52 1 38109 41510
subst 41484 41485 41416 41506 41511
spec 38116 41408 38117
subst 41479 41481 41416 41512 41513
refl 41476
law 41515
subst 41478 41470 41416 41514 41516
+ 1 41473
= 41474 41518
= 41472 1
* 51 41408
+ 40039 41521
* 51 41412
+ 40039 41523
= 41524 1
+ 51 41521
+ 51 41523
= 41527 304
= 41523 1
* 51 41407
+ 55 41530
* 51 41411
+ 218 41532
= 41533 1
+ 1 41530
+ 5 41532
= 41536 8
= 41532 1
* 51 41204
+ 55 41539
* 51 925
+ 218 41541
= 41542 1
+ 1 41539
+ 5 41541
= 41545 8
spec 56 41204 3917
refl 41544
law 41548
subst 41546 41539 41204 41547 41549
+ 1 41541
= 41542 41551
refl 41540
law 41553
subst 41552 55 1 23196 41554
subst 41543 41544 41407 41550 41555
spec 39394 1 39395
spec 39393 41204 41557
subst 41538 41540 41407 41556 41558
refl 41535
law 41560
subst 41537 41530 41407 41559 41561
+ 1 41532
= 41533 41563
refl 41531
law 41565
subst 41564 55 1 23196 41566
subst 41534 41535 41408 41562 41567
spec 39393 41407 41557
subst 41529 41531 41408 41568 41569
refl 41526
law 41571
subst 41528 41521 41408 41570 41572
+ 1 41523
= 41524 41574
refl 41522
law 41576
subst 41575 40039 51 40054 41577
subst 41525 41526 41409 41573 41578
spec 40061 41408 40062
subst 41520 41522 41409 41579 41580
refl 41471
law 41582
subst 41519 41469 41409 41581 41583
subst 41475 41476 41417 41517 41584
spec 22805 1 22806
spec 22804 41409 41586
subst 41415 41471 41417 41585 41587
subst 41415 41417 41218 41468 41588
* 304 41220
* 22801 41223
= 41591 22802
= 41223 1
* 304 304
* 22801 22801
= 41595 1
+ 304 41407
spec 39919 41407 40477
* 1 304
+ 40059 41599
* 51 22801
* 5 22801
+ 41601 41602
= 41603 1
+ 304 41599
+ 22801 41602
= 41606 39918
= 41602 1
+ 52 41204
+ 38049 925
+ 1 925
= 41610 41611
refl 41609
law 41613
subst 41612 52 1 38109 41614
spec 38116 1 38117
subst 41608 41609 41407 41615 41616
refl 41605
law 41618
subst 41607 41599 41407 41617 41619
+ 1 41602
= 41603 41621
= 41601 1
+ 40039 218
= 41624 1
+ 51 55
+ 51 218
= 41627 304
refl 41626
law 41629
subst 41628 55 1 23196 41630
= 41624 23200
refl 40060
law 41633
subst 41632 40039 51 40054 41634
subst 41625 41626 304 41631 41635
spec 40061 1 40062
subst 41623 40060 304 41636 41637
refl 41600
law 41639
subst 41622 40059 304 41638 41640
subst 41604 41605 41597 41620 41641
spec 22804 304 41586
subst 41596 41600 41597 41642 41643
subst 41596 41597 41409 41598 41644
* 304 193
* 22801 6
= 41647 22802
refl 41646
law 41649
subst 41648 193 304 28086 41650
* 1 6
= 41223 41652
refl 41220
law 41654
subst 41653 193 304 28086 41655
subst 41593 41646 41594 41651 41656
subst 41593 41594 41409 41645 41657
refl 41590
law 41659
subst 41592 41220 41409 41658 41660
* 1 41223
= 41224 41662
refl 41221
law 41664
subst 41663 193 304 28086 41665
subst 41406 41590 41410 41661 41666
subst 41406 41410 41218 41589 41667
refl 41222
law 41669
subst 41405 41221 41218 41668 41670
subst 41227 41387 41228 41404 41671
subst 41227 41228 41219 41386 41672
subst 41226 41222 41219 41673 41670
+ 51 304
+ 51 41407
* 41675 41676
+ 51 22801
+ 51 41411
* 41678 41679
= 41680 1
+ 1 41416
+ 51 41682
+ 41676 41683
+ 5 41418
+ 51 41685
+ 41679 41686
= 41687 1
+ 41407 41683
+ 51 41689
+ 41411 41686
+ 51 41691
= 41692 304
= 41691 1
+ 41204 41683
+ 1 41695
+ 925 41686
+ 5 41697
= 41698 8
= 41697 1
+ 41204 41682
+ 51 41701
+ 925 41685
+ 51 41703
= 41704 304
= 41703 1
spec 41440 41416 41441
subst 41706 41434 41216 41445 41707
refl 41702
law 41709
subst 41705 41701 41216 41708 41710
spec 41276 41682 41283
subst 41700 41702 41244 41711 41712
refl 41696
law 41714
subst 41699 41695 41244 41713 41715
spec 41447 41683 41448
subst 41694 41696 41245 41716 41717
subst 41694 41245 41218 41246 41718
refl 41690
law 41720
subst 41693 41689 41218 41719 41721
+ 41679 1
+ 51 41446
= 41723 41724
spec 39920 41407 39921
spec 41725 41683 41726
subst 41688 41690 41219 41722 41727
* 51 41676
* 304 41676
+ 41729 41730
* 51 41679
* 22801 41679
+ 41732 41733
= 41734 1
+ 41676 41730
+ 41679 41733
= 41737 41723
= 41733 1
+ 1 41212
+ 41676 41740
+ 5 41229
+ 41679 41742
= 41743 1
+ 41407 41740
+ 51 41745
+ 41411 41742
+ 51 41747
= 41748 304
= 41747 1
+ 41204 41740
+ 1 41751
+ 925 41742
+ 5 41753
= 41754 8
spec 41440 41212 41441
refl 41752
law 41757
subst 41755 41751 41416 41756 41758
spec 41447 41740 41448
subst 41750 41752 41682 41759 41760
refl 41746
law 41762
subst 41749 41745 41682 41761 41763
spec 41725 41740 41726
subst 41744 41746 41683 41764 41765
* 1 41676
+ 41729 41767
* 5 41679
+ 41732 41769
= 41770 1
+ 41676 41767
+ 41679 41769
= 41773 41723
= 41769 1
+ 52 41489
+ 38049 41491
= 41777 1
+ 1 41489
+ 5 41491
= 41780 8
refl 41779
law 41782
subst 41781 41489 41212 41498 41783
+ 1 41491
= 41777 41785
refl 41776
law 41787
subst 41786 52 1 38109 41788
subst 41778 41779 41740 41784 41789
spec 38116 41407 38117
subst 41775 41776 41740 41790 41791
refl 41772
law 41793
subst 41774 41767 41740 41792 41794
+ 1 41769
= 41770 41796
= 41732 1
+ 40039 41530
+ 40039 41532
= 41800 1
+ 51 41530
+ 51 41532
= 41803 304
refl 41802
law 41805
subst 41804 41530 41407 41559 41806
= 41800 41563
refl 41799
law 41809
subst 41808 40039 51 40054 41810
subst 41801 41802 41676 41807 41811
spec 40061 41407 40062
subst 41798 41799 41676 41812 41813
refl 41768
law 41815
subst 41797 41729 41676 41814 41816
subst 41771 41772 41741 41795 41817
spec 22804 41676 41586
subst 41739 41768 41741 41818 41819
subst 41739 41741 41683 41766 41820
refl 41736
law 41822
subst 41738 41730 41683 41821 41823
+ 1 41733
= 41734 41825
refl 41731
law 41827
subst 41826 41729 41676 41814 41828
subst 41735 41736 41684 41824 41829
* 41678 1
+ 55 22802
= 41831 41832
spec 22805 304 22806
spec 41833 41676 41834
subst 41681 41731 41684 41830 41835
subst 41681 41684 41219 41728 41836
* 193 1
s 41838
* 41675 41839
* 41678 41209
= 41841 41831
= 41209 1
+ 41407 51
+ 41411 51
= 41845 1
+ 51 41204
+ 1 41847
spec 23168 41204 23170
+ 41204 51
+ 1 41850
+ 925 51
+ 5 41852
= 41853 8
= 41274 41611
spec 15 41204 3917
spec 41855 51 41856
refl 41851
law 41858
subst 41854 41850 41847 41857 41859
spec 41447 51 41448
subst 41846 41851 41848 41860 41861
subst 41846 41848 41676 41849 41862
s 41407
= 1 41845
+ 41407 0
s 41866
+ 41411 0
s 41868
= 41869 193
add0 41407
law 41871
refl 41867
law 41873
subst 41870 41866 41407 41872 41874
addS 41407 0
law 41876
subst 41846 41867 41864 41875 41877
refl 41844
law 41879
subst 41865 41844 41864 41878 41880
= 41209 193
= 41208 1
* 304 1
* 22801 5
= 41885 1
+ 55 41204
+ 218 925
= 41888 41611
refl 41887
law 41890
subst 41889 55 1 23196 41891
spec 22804 1 41586
subst 41886 41887 41407 41892 41893
= 41208 64
refl 41838
law 41896
subst 41895 193 304 28086 41897
subst 41883 41884 41407 41894 41898
refl 41839
law 41900
subst 41882 41838 41407 41899 41901
subst 41843 41864 41844 41881 41902
subst 41843 41844 41676 41863 41903
refl 41840
law 41905
subst 41842 41839 41676 41904 41906
* 1 41209
= 41210 41908
s 193
= 34542 1
+ 304 51
+ 22801 51
= 41913 1
+ 51 23172
+ 51 23174
= 41916 304
refl 41915
law 41918
subst 41917 23172 304 23178 41919
spec 39919 51 40477
subst 41914 41915 41675 41920 41921
s 304
= 1 41913
+ 304 0
s 41925
+ 22801 0
s 41927
= 41928 193
add0 304
law 41930
refl 41926
law 41932
subst 41929 41925 304 41931 41933
addS 304 0
law 41935
subst 41914 41926 41923 41934 41936
refl 41912
law 41938
subst 41924 41912 41923 41937 41939
= 34542 193
refl 41910
law 41942
subst 41941 193 304 28086 41943
subst 41911 41923 41912 41940 41944
subst 41911 41912 41675 41922 41945
* 41910 41839
refl 41947
law 41948
subst 41909 41910 41675 41946 41949
subst 41211 41840 41677 41907 41950
subst 41211 41677 41219 41837 41951
subst 41211 41219 41222 41674 41952
subst 41207 193 5 34161 41953
mp 41200 41201 41954
intro 41955
mp 41197 3917 41956
intro 41957
gen 41958
mp 196 34154 41959
intro 41960
dne 41961
intro 41962
gen 41963
mp 933 41191 41964
intro 41965
mp 192 34349 34031
intro 41967
gen 41968
mp 924 41966 41969
intro 41970
imp 1263 908
imp 308 41972
all 41973
imp 41974 912
imp 41975 89
imp 41976 89
imp 308 41977
imp 41978 89
imp 41979 89
all 41980
imp 41981 89
imp 920 41982
all 41983
imp 1306 908
imp 308 41985
all 41986
imp 41987 200
imp 41988 89
imp 41989 89
imp 308 41990
imp 41991 89
imp 41992 89
all 41993
imp 41994 89
ind 920
= 59 168
imp 41997 89
all 41998
imp 41999 89
imp 1306 42000
imp 308 42001
all 42002
imp 102 89
imp 42003 42004
imp 42005 89
imp 42006 89
imp 483 42007
imp 42008 89
spec 41993 193 3917
mp 483 3917 40442
spec 29849 0 30753
mp 308 42012 3917
mp 1306 42013 3917
mp 1302 34518 42014
intro 42015
dne 42016
intro 42017
intro 42018
gen 42019
mp 42003 3917 42020
mp 102 42021 37387
intro 42022
mp 42006 42011 42023
intro 42024
mp 42009 42010 42025
intro 42026
mp 41995 41996 42027
imp 34678 908
imp 308 42029
all 42030
imp 42031 34433
imp 42032 89
imp 42033 89
imp 308 42034
imp 42035 89
imp 42036 89
all 42037
imp 42038 89
* 5 168
= 304 42040
imp 42041 89
all 42042
imp 42043 89
* 17 329
= 59 42045
imp 42046 89
all 42047
imp 42048 89
imp 1263 42049
imp 308 42050
all 42051
= 113 42040
imp 42053 89
all 42054
imp 42055 89
imp 42056 89
imp 42052 42057
imp 42058 89
imp 42059 89
imp 42044 42060
imp 42061 89
spec 42037 41652 3917
spec 816 1 3917
spec 815 6 42064
mp 308 42065 3917
mp 1259 42066 34712
mp 42044 3917 42067
= 1 168
imp 42069 89
= 70 112
imp 42071 89
all 42072
imp 42073 89
= 70 148
imp 42075 89
all 42076
imp 42077 89
imp 42074 42078
spec 893 1 3917
spec 892 5 42080
spec 42079 168 42081
imp 562 993
imp 308 42083
spec 42084 1 3917
mp 308 42085 3917
spec 895 17 39755
spec 209 168 39753
mp 1263 42088 3917
mp 42070 42089 3917
mp 628 42087 42090
mp 451 42086 42091
mp 908 42082 42092
mp 42049 3917 42093
intro 42094
= 64 42040
spec 42047 5 3917
= 22810 42045
subst 2101 1 168 3917 20280
* 1 329
= 616 42100
spec 66 168 3917
spec 42101 5 42102
subst 42098 168 1 42099 42103
mp 42096 42097 42104
intro 42105
mp 42049 3917 42106
intro 42107
mp 42070 42095 42108
intro 42109
dne 42110
intro 42111
intro 42112
gen 42113
mp 42052 3917 42114
= 8 42040
imp 42116 89
all 42117
imp 42118 89
spec 29114 1 29115
spec 29684 41652 42120
mp 121 42121 3917
spec 903 1 3917
spec 902 6 42123
mp 1259 42124 34712
mp 42119 42122 42125
mp 42056 42115 42126
intro 42127
mp 42059 42068 42128
intro 42129
mp 42062 42063 42130
intro 42131
intro 42132
mp 121 3917 3917
intro 42134
intro 42135
mp 913 3917 42136
intro 42137
dne 42138
mp 121 42133 42139
intro 42140
mp 911 3917 3917
intro 42142
intro 42143
mp 913 3917 42144
intro 42145
dne 42146
mp 911 42141 42147
intro 42148
mp 914 3917 3917
intro 42150
intro 42151
mp 916 3917 42152
intro 42153
dne 42154
mp 914 42149 42155
intro 42156
mp 916 3917 36716
intro 42158
dne 42159
mp 308 42157 42160
intro 42161
mp 917 42162 3917
mp 42039 3917 42163
intro 42164
gen 42165
mp 919 3917 42166
intro 42167
dne 42168
intro 42169
gen 42170
mp 41984 42028 42171
gen 42172
mp 922 41971 42173
intro 42174
+ 28671 1
= 42176 69
imp 42177 89
all 42178
imp 42179 89
= 25 28671
imp 42181 89
all 42182
imp 42183 89
= 113 28673
imp 42185 89
all 42186
imp 42187 89
= 29038 5
imp 42189 89
all 42190
imp 42191 89
imp 42192 121
imp 42188 42193
spec 29685 38049 29686
spec 42194 59 42195
= 5 38049
imp 1569 121
spec 110 5 3917
spec 42198 38049 42199
= 1 28671
refl 38049
law 42202
subst 42201 38049 5 31803 42203
mp 42197 42200 42204
mp 42184 42196 42205
= 29038 148
imp 42207 89
all 42208
imp 42209 89
imp 308 42210
imp 29952 42211
all 29958
= 16420 148
imp 42214 89
all 42215
imp 42216 89
imp 108 42217
imp 33617 42218
all 42219
all 42220
spec 157 5 3917
spec 42221 5 42222
spec 42213 51 42223
spec 42212 1 42224
mp 36747 42225 36749
mp 308 42226 3917
mp 42180 42206 42227
intro 42228
gen 42229
gen 42230
mp 904 42175 42231
intro 42232
+ 27841 1
= 42234 23174
imp 42235 89
all 42236
imp 42237 89
= 32149 18
imp 42239 89
all 42240
imp 42241 89
imp 42242 29682
all 42243
spec 166 5 3917
spec 42244 1 42245
spec 164 51 42246
= 169 23174
imp 42248 89
all 42249
imp 42250 89
= 42234 168
imp 42252 89
all 42253
imp 42254 89
+ 23586 1
= 42256 329
imp 42257 89
all 42258
imp 42259 89
= 42256 5
imp 42261 89
all 42262
imp 42263 89
imp 3839 42264
imp 42260 42265
+ 23591 1
= 42267 17
imp 42268 89
all 42269
imp 42270 89
= 42267 5
imp 42272 89
all 42273
imp 42274 89
imp 108 42275
imp 42271 42276
all 42277
spec 125 23174 3917
spec 42278 6 42279
spec 42266 23172 42280
= 23174 6
imp 27843 42264
spec 110 23174 3917
spec 42283 6 42284
refl 6
law 42286
subst 42069 6 22801 27860 42287
subst 27843 22801 6 42288 27840
mp 42282 42285 42289
mp 42255 42281 42290
= 7 23174
imp 42292 89
all 42293
imp 42294 89
imp 186 3839
imp 33622 42296
spec 36806 193 36807
spec 42297 23172 42298
mp 173 42299 3917
= 193 23172
imp 28070 186
spec 110 193 3917
spec 42302 23172 42303
subst 28071 23172 304 23178 28084
subst 28070 304 23172 42305 28086
mp 42301 42304 42306
mp 42295 42300 42307
mp 42251 42291 42308
mp 42238 42247 42309
intro 42310
gen 42311
gen 42312
mp 897 42233 42313
intro 42314
= 28693 934
imp 42316 89
all 42317
imp 42318 89
* 112 64
= 42320 69
spec 42317 64 3917
* 127 1307
= 42323 1
* 882 5
* 1562 17
= 42326 22810
refl 42325
law 42328
subst 42327 882 17 3917 42329
= 1 42326
spec 28216 5 32032
subst 42331 42325 42320 42332 42329
subst 42324 42325 69 42330 42333
mp 42321 42322 42334
intro 42335
mp 42319 3917 42336
intro 42337
gen 42338
mp 885 3917 42339
intro 42340
dne 42341
intro 42342
gen 42343
gen 42344
gen 42345
mp 894 42315 42346
intro 42347
= 7 355
imp 42349 89
all 42350
imp 42351 89
imp 503 505
= 330 253
imp 42354 89
all 42355
imp 42356 89
imp 42357 89
imp 451 42358
imp 42359 89
imp 42360 89
imp 32455 42361
imp 42362 89
imp 42363 89
all 42364
imp 42365 89
imp 387 42366
imp 495 42367
imp 42368 89
imp 27040 42369
imp 42370 89
imp 42371 89
imp 42353 42372
imp 42373 89
imp 859 42374
imp 204 42375
imp 797 42376
imp 387 42377
imp 495 42378
imp 1439 393
= 563 691
imp 42381 89
all 42382
imp 42383 89
imp 42384 89
imp 562 42385
imp 42386 89
imp 42387 89
imp 29251 42388
imp 42389 89
imp 42390 89
all 42391
imp 42392 89
imp 499 42393
imp 2606 42394
imp 42395 89
imp 506 42396
imp 42397 89
imp 42398 89
imp 42380 42399
imp 42400 89
imp 42357 42401
imp 451 42402
imp 2500 42403
imp 499 42404
imp 2606 42405
all 42406
= 563 310
imp 42408 89
all 42409
imp 42410 89
imp 42411 89
imp 562 42412
imp 42413 89
imp 42414 89
imp 32533 42415
imp 42416 89
imp 42417 89
all 42418
imp 42419 89
imp 499 42420
imp 29181 42421
imp 42422 89
imp 506 42423
imp 42424 89
imp 42425 89
imp 34873 42426
imp 42427 89
imp 34386 42428
imp 451 42429
imp 34382 42430
imp 499 42431
imp 29181 42432
all 42433
all 42434
spec 592 17 3917
spec 42435 1 42436
spec 42407 5 42437
spec 42379 1 42438
mp 383 42439 3917
imp 797 308
imp 2500 308
all 42442
spec 835 17 3917
spec 29847 17 29852
mp 1622 42445 29854
mp 383 42446 3917
mp 499 42444 42447
spec 42443 5 42448
spec 42441 1 42449
mp 831 42450 3917
mp 308 42440 42451
mp 831 42452 3917
mp 92 42453 39522
+ 219 1
= 42455 355
imp 42456 89
all 42457
imp 42458 89
= 7 219
imp 42460 89
all 42461
imp 42462 89
= 169 23663
imp 42464 89
all 42465
imp 42466 89
= 23664 5
imp 42468 89
all 42469
imp 42470 89
imp 42471 186
imp 42467 42472
s 55
spec 23341 42474 23342
spec 42473 22810 42475
= 193 42474
spec 42302 42474 42303
= 1 219
= 219 1
= 219 193
refl 42474
law 42482
subst 42481 55 1 23196 42483
subst 42480 193 23172 28085 42484
subst 42480 23172 304 23178 42485
subst 42479 42474 304 42486 42483
subst 28070 304 42474 42487 28086
mp 42477 42478 42488
mp 42463 42476 42489
= 2751 355
imp 42491 89
all 42492
imp 42493 89
= 42455 148
imp 42495 89
all 42496
imp 42497 89
= 23664 146
imp 42499 89
all 42500
imp 42501 89
imp 29932 42471
imp 42502 42503
+ 23575 1
= 42505 17
imp 42506 89
all 42507
imp 42508 89
= 42505 5
imp 42510 89
all 42511
imp 42512 89
imp 108 42513
imp 42509 42514
all 42515
spec 125 42474 3917
spec 42516 70 42517
spec 42504 22810 42518
= 23664 1562
imp 42520 89
all 42521
imp 42522 89
imp 108 42523
imp 387 42524
imp 495 42525
= 23664 16560
imp 42527 89
all 42528
imp 42529 89
imp 108 42530
imp 387 42531
imp 2606 42532
all 42533
spec 23681 17 23682
spec 42534 1 42535
spec 42526 1 42536
mp 383 42537 3917
mp 308 42538 42451
mp 92 42539 39522
mp 42498 42519 42540
spec 32741 22810 32742
mp 39959 42542 39991
mp 42494 42541 42543
mp 42459 42490 42544
mp 42352 42454 42545
intro 42546
intro 42547
gen 42548
gen 42549
gen 42550
mp 881 42348 42551
intro 42552
+ 40534 1
= 42554 148
imp 42555 89
all 42556
imp 42557 89
= 842 40534
imp 42559 89
all 42560
imp 42561 89
= 2511 36419
imp 42563 89
all 42564
imp 42565 89
+ 36419 1
= 42567 5
imp 42568 89
all 42569
imp 42570 89
= 2511 5
imp 42572 89
all 42573
imp 42574 89
imp 42571 42575
imp 42566 42576
= 31932 17
imp 42578 89
all 42579
imp 42580 89
= 31932 5
imp 42582 89
all 42583
imp 42584 89
imp 108 42585
imp 42581 42586
all 42587
spec 125 39867 3917
spec 42588 29544 42589
spec 42577 70 42590
+ 146 51
+ 42592 1
= 42593 40534
imp 42594 89
all 42595
imp 42596 89
= 842 42592
imp 42598 89
all 42599
imp 42600 89
+ 2509 51
= 2511 42602
imp 42603 89
all 42604
imp 42605 89
+ 42602 1
= 42607 5
imp 42608 89
all 42609
imp 42610 89
imp 42611 42575
imp 42606 42612
+ 148 51
spec 42588 42614 42589
spec 42613 29544 42615
= 39867 42614
= 841 1
imp 42618 42575
spec 110 39867 3917
spec 42619 42614 42620
= 1 42592
= 42592 1
spec 40723 51 40724
= 42592 23172
refl 42614
law 42626
subst 42625 148 355 39325 42627
subst 42623 40086 39887 42624 42628
subst 42622 42614 39887 42629 42627
s 355
+ 28186 51
= 1 42632
= 42632 1
+ 28186 0
s 42635
= 42636 193
add0 355
law 42638
refl 40092
law 42640
subst 42637 40091 355 42639 42641
addS 355 0
law 42643
subst 42634 40092 42631 42642 42644
refl 40086
law 42646
subst 42633 40086 42631 42645 42647
= 841 193
refl 39867
law 42650
subst 42649 148 355 39325 42651
subst 42618 42631 40086 42648 42652
subst 42618 40086 39887 42624 42653
subst 42618 39887 42614 42630 42654
mp 42617 42621 42655
mp 42601 42616 42656
+ 146 17
+ 42658 1
= 42659 40534
imp 42660 89
all 42661
imp 42662 89
= 42593 42658
imp 42664 89
all 42665
imp 42666 89
+ 2509 112
= 42607 42668
imp 42669 89
all 42670
imp 42671 89
+ 42668 1
= 42673 5
imp 42674 89
all 42675
imp 42676 89
imp 42677 42611
imp 42672 42678
+ 27418 51
+ 42680 1
= 42681 17
imp 42682 89
all 42683
imp 42684 89
= 42681 5
imp 42686 89
all 42687
imp 42688 89
imp 108 42689
imp 42685 42690
all 42691
+ 148 5
spec 125 42614 3917
spec 42692 42693 42694
spec 42679 29544 42695
= 147 146
imp 42697 89
all 42698
imp 42699 89
= 28458 2509
imp 42701 89
all 42702
imp 42703 89
= 42607 28143
imp 42705 89
all 42706
imp 42707 89
imp 308 42708
imp 42704 42709
+ 27418 1
= 42711 27418
imp 42712 89
all 42713
imp 42714 89
+ 27418 17
+ 42716 1
+ 27418 5
= 42717 42718
imp 42719 89
all 42720
imp 42721 89
imp 108 42722
imp 42715 42723
all 42724
= 1801 112
imp 42726 89
all 42727
imp 42728 89
+ 1800 17
+ 42730 1
= 42731 135
imp 42732 89
all 42733
imp 42734 89
imp 108 42735
imp 42729 42736
all 42737
all 42738
spec 144 148 3917
spec 42739 148 42740
spec 42725 51 42741
spec 42710 5 42742
spec 92 148 3917
mp 42700 42743 42744
mp 387 42745 3917
mp 42667 42696 42746
= 42693 29544
= 42658 1
imp 42749 42677
spec 110 42693 3917
spec 42750 29544 42751
= 1 40534
subst 42753 29544 40855 41004 41002
+ 355 5
spec 40723 5 40724
= 42658 42
refl 42693
law 42758
subst 42757 148 355 39325 42759
subst 42749 42755 40855 42756 42760
subst 42749 40855 29544 42754 42761
mp 42748 42752 42762
mp 42663 42747 42763
mp 42597 42657 42764
mp 42562 42591 42765
= 42567 1562
imp 42767 89
all 42768
imp 42769 89
imp 121 42770
imp 21004 42771
* 748 17
+ 42773 1
= 42774 16560
imp 42775 89
all 42776
imp 42777 89
imp 108 42778
imp 21008 42779
all 42780
* 2281 17
+ 42782 1
= 42783 148
imp 42784 89
all 42785
imp 42786 89
imp 108 42787
imp 30390 42788
all 42789
all 42790
spec 157 329 3917
spec 42791 17 42792
spec 42781 5 42793
spec 42772 1 42794
mp 840 42795 3917
mp 108 42796 3917
mp 42558 42766 42797
intro 42798
intro 42799
intro 42800
gen 42801
gen 42802
gen 42803
gen 42804
mp 853 42553 42805
intro 42806
imp 783 308
all 42808
imp 833 42809
all 42810
imp 720 308
all 42812
ind 833
imp 354 721
spec 723 5 3917
spec 42815 1 42816
mp 720 42817 3917
subst 2101 1 51 42818 20280
subst 308 51 1 42819 32867
intro 42820
gen 42821
mp 42813 42814 42822
= 5 32019
imp 42824 89
imp 32455 42825
imp 42826 89
imp 42827 89
all 42828
imp 42829 89
imp 32396 42830
imp 31851 89
imp 31663 42832
all 42833
spec 808 17 3917
spec 42834 5 42835
spec 42831 1 42836
mp 783 42837 3917
mp 799 3917 3917
intro 42839
intro 42840
mp 801 3917 42841
intro 42842
dne 42843
subst 1406 5 798 42844 24374
spec 815 112 42064
imp 32455 308
spec 42847 1 3917
mp 797 3917 3917
intro 42849
intro 42850
mp 801 3917 42851
intro 42852
dne 42853
mp 797 42848 42854
mp 308 42846 42855
mp 945 42856 3917
subst 308 798 5 42845 42857
mp 387 3917 42858
intro 42859
gen 42860
mp 804 42838 42861
intro 42862
dne 42863
intro 42864
gen 42865
intro 42866
gen 42867
mp 42811 42823 42868
intro 42869
gen 42870
mp 836 42807 42871
intro 42872
+ 40039 1
= 42874 69
imp 42875 89
all 42876
imp 42877 89
= 304 40039
imp 42879 89
all 42880
imp 42881 89
= 42874 5
imp 42883 89
all 42884
imp 42885 89
imp 42886 308
imp 42882 42887
spec 29850 40039 29851
spec 42888 59 42889
= 51 40039
= 51 1
imp 42892 308
spec 110 51 3917
spec 42893 40039 42894
= 1 40039
refl 40039
law 42897
subst 42896 40039 51 40054 42898
mp 42891 42895 42899
mp 42882 42890 42900
= 42874 148
imp 42902 89
all 42903
imp 42904 89
imp 308 42905
imp 499 42906
= 24128 1562
imp 42908 89
all 42909
imp 42910 89
imp 108 42911
imp 945 42912
all 42913
spec 37613 5 37614
spec 42914 51 42915
spec 42907 1 42916
mp 387 42917 3917
mp 308 42918 3917
mp 42878 42901 42919
intro 42920
intro 42921
gen 42922
gen 42923
mp 817 42873 42924
intro 42925
imp 32461 89
= 112 27815
imp 42928 89
imp 32499 42929
imp 42930 89
imp 42931 89
all 42932
imp 42933 89
s 41062
= 7 42935
imp 42936 89
all 42937
imp 42938 89
* 1 42935
+ 42940 5
= 112 42941
imp 42942 89
all 42943
imp 42944 89
imp 42945 89
imp 42939 42946
imp 42947 89
imp 42948 89
all 42949
imp 35343 89
all 42951
imp 42952 89
all 42953
spec 746 5 3917
spec 42954 1 42955
spec 744 112 42956
= 127 27867
imp 42958 89
imp 32599 42959
imp 42960 89
imp 42961 89
all 42962
imp 42963 89
spec 42962 1 3917
= 127 225
imp 42966 89
all 42967
imp 42968 89
imp 42969 89
imp 223 42970
imp 42971 89
= 395 244
imp 42973 89
all 42974
imp 42975 89
imp 42976 89
imp 242 42977
imp 42978 89
= 395 519
imp 42980 89
all 42981
imp 42982 89
imp 42983 89
imp 518 42984
imp 42985 89
imp 42979 42986
imp 2551 42987
all 42988
all 42989
= 169 2556
imp 42991 89
all 42992
imp 42993 89
+ 2561 17
= 127 42995
imp 42996 89
all 42997
imp 42998 89
imp 42999 89
imp 42994 43000
imp 43001 89
imp 43002 89
imp 42990 43003
imp 43004 89
imp 43005 89
imp 42972 43006
imp 43007 89
imp 43008 89
all 43009
imp 43010 89
spec 32497 17 3917
= 217 23663
imp 43013 89
all 43014
imp 43015 89
+ 35411 51
= 112 43017
imp 43018 89
all 43019
imp 43020 89
imp 43021 89
imp 43016 43022
imp 43023 89
* 256 127
s 43025
= 403 43026
imp 43027 89
all 43028
imp 43029 89
* 1 43026
+ 43031 401
= 252 43032
imp 43033 89
all 43034
imp 43035 89
imp 43036 89
imp 43030 43037
imp 43038 89
imp 1208 43039
imp 510 43040
all 43041
all 43042
imp 43043 42949
imp 43044 89
imp 43045 89
imp 43024 43046
imp 43047 89
spec 43009 5 3917
mp 43024 3917 3917
= 330 2952
imp 43051 89
all 43052
imp 43053 89
* 1264 252
s 43055
= 514 43056
imp 43057 89
all 43058
imp 43059 89
* 1 43056
+ 43061 512
= 395 43062
imp 43063 89
all 43064
imp 43065 89
imp 43066 89
imp 43060 43067
imp 43068 89
imp 36131 43069
imp 43054 43070
* 256 395
s 43072
= 2611 43073
imp 43074 89
all 43075
imp 43076 89
* 1 43073
+ 43078 2609
= 309 43079
imp 43080 89
all 43081
imp 43082 89
imp 43083 89
imp 43077 43084
imp 43085 89
imp 1084 43086
imp 28820 43087
all 43088
spec 43089 5 3917
spec 43071 1 43090
= 1425 2281
imp 43092 89
all 43093
imp 43094 89
imp 18114 3839
imp 28490 43096
spec 36806 395 36807
spec 43097 748 43098
mp 510 43099 3917
spec 102 395 3917
mp 43095 43100 43101
mp 31855 43091 43102
mp 1208 43103 3917
intro 43104
intro 43105
gen 43106
gen 43107
mp 43043 3917 43108
mp 42948 43109 3917
intro 43110
mp 43045 43050 43111
intro 43112
mp 43048 43049 43113
intro 43114
mp 43011 43012 43115
intro 43116
mp 32499 3917 43117
* 31859 17
s 43119
= 693 43120
imp 43121 89
all 43122
imp 43123 89
* 1 43120
+ 43125 691
= 112 43126
imp 43127 89
all 43128
imp 43129 89
imp 43130 89
imp 43124 43131
imp 43132 89
= 563 43120
imp 43134 89
all 43135
imp 43136 89
+ 43125 127
= 112 43138
imp 43139 89
all 43140
imp 43141 89
imp 43142 89
imp 43137 43143
imp 43144 89
* 28743 112
s 43146
= 2059 43147
imp 43148 89
all 43149
imp 43150 89
* 1 43147
+ 43152 252
= 127 43153
imp 43154 89
all 43155
imp 43156 89
imp 43157 89
imp 43151 43158
imp 43159 89
= 7 43147
imp 43161 89
all 43162
imp 43163 89
+ 43152 5
= 127 43165
imp 43166 89
all 43167
imp 43168 89
imp 43169 89
imp 43164 43170
imp 43171 89
imp 43172 20408
imp 43160 43173
* 28824 127
s 43175
= 169 43176
imp 43177 89
all 43178
imp 43179 89
* 1 43176
+ 43181 17
= 252 43182
imp 43183 89
all 43184
imp 43185 89
imp 43186 89
imp 43180 43187
imp 43188 89
= 7 43176
imp 43190 89
all 43191
imp 43192 89
+ 43181 5
= 252 43194
imp 43195 89
all 43196
imp 43197 89
imp 43198 89
imp 43193 43199
imp 43200 89
imp 43201 104
imp 43189 43202
all 43203
imp 36131 104
imp 36119 43205
all 43206
all 43207
= 309 664
imp 43209 89
all 43210
imp 43211 89
imp 43212 89
imp 662 43213
imp 43214 89
= 309 676
imp 43216 89
all 43217
imp 43218 89
imp 43219 89
imp 675 43220
imp 43221 89
imp 43222 104
imp 43215 43223
all 43224
all 43225
all 43226
spec 689 17 3917
spec 43227 5 43228
spec 43208 420 43229
spec 43204 112 43230
spec 43174 27815 43231
mp 43145 43232 3917
= 2301 748
imp 43234 89
all 43235
imp 43236 89
* 748 112
s 43238
= 7 43239
imp 43240 89
all 43241
imp 43242 89
* 1 43239
+ 43244 5
= 127 43245
imp 43246 89
all 43247
imp 43248 89
imp 43249 89
imp 43243 43250
imp 43251 89
= 312 43147
imp 43253 89
all 43254
imp 43255 89
+ 43152 310
= 127 43257
imp 43258 89
all 43259
imp 43260 89
imp 43261 89
imp 43256 43262
imp 43263 89
imp 43252 43264
imp 43237 43265
imp 31855 43040
all 43267
spec 43268 127 3917
spec 43266 1 43269
spec 92 420 3917
mp 28816 43270 43271
mp 42948 43272 3917
mp 43133 43233 43273
mp 42928 43118 43274
intro 43275
mp 42931 42965 43276
intro 43277
mp 42964 3917 43278
intro 43279
gen 43280
mp 42950 42957 43281
intro 43282
dne 43283
intro 43284
mp 771 3917 3917
intro 43286
intro 43287
mp 773 3917 43288
intro 43289
dne 43290
mp 771 43285 43291
intro 43292
mp 755 3917 3917
intro 43294
intro 43295
mp 773 3917 43296
intro 43297
dne 43298
mp 755 43293 43299
intro 43300
mp 774 3917 3917
intro 43302
intro 43303
mp 776 3917 43304
intro 43305
dne 43306
mp 774 43301 43307
intro 43308
mp 776 3917 36021
intro 43310
dne 43311
mp 232 43309 43312
intro 43313
mp 777 43314 3917
mp 42934 3917 43315
intro 43316
gen 43317
mp 779 3917 43318
intro 43319
dne 43320
mp 42927 3917 43321
intro 43322
gen 43323
mp 782 3917 43324
intro 43325
dne 43326
intro 43327
gen 43328
gen 43329
gen 43330
mp 809 42926 43331
intro 43332
imp 651 89
all 43334
+ 1032 5
= 43336 17
imp 43337 89
all 43338
imp 43339 89
imp 43340 89
imp 675 43341
imp 43342 89
imp 43343 89
all 43344
imp 43345 89
* 193 5
spec 735 43347 3917
spec 43346 17 43348
imp 683 89
all 43350
imp 43351 89
spec 43350 1 3917
= 43336 252
imp 43354 89
all 43355
imp 43356 89
imp 43357 89
imp 675 43358
imp 43359 89
imp 43360 683
* 958 1
+ 43362 5
= 43363 395
imp 43364 89
all 43365
imp 43366 89
imp 43367 89
imp 35212 43368
imp 43369 89
imp 43370 35221
all 43371
= 644 309
imp 43373 89
all 43374
imp 43375 89
imp 43376 89
imp 242 43377
imp 43378 89
= 309 244
imp 43380 89
all 43381
imp 43382 89
imp 43383 89
imp 242 43384
imp 43385 89
imp 43379 43386
all 43387
all 43388
spec 740 112 3917
spec 43389 17 43390
spec 43372 5 43391
spec 43361 1 43392
mp 651 43393 3917
mp 251 43353 43394
intro 43395
mp 43352 3917 43396
intro 43397
gen 43398
mp 43335 43349 43399
intro 43400
dne 43401
gen 43402
gen 43403
gen 43404
mp 747 43333 43405
intro 43406
mp 242 3917 3917
intro 43408
intro 43409
mp 650 3917 43410
intro 43411
dne 43412
mp 242 3917 43413
mp 648 3917 3917
intro 43415
intro 43416
mp 650 3917 43417
intro 43418
dne 43419
spec 666 1 3917
+ 37492 17
= 43422 42
= 1032 663
spec 66 238 3917
spec 43424 1 43425
refl 644
law 43427
subst 43423 643 243 43426 43428
= 1 43422
subst 43430 644 127 3917 43428
subst 10545 644 244 43429 43431
mp 245 43421 43432
intro 43433
mp 668 3917 43434
intro 43435
gen 43436
mp 647 43420 43437
intro 43438
dne 43439
mp 248 43414 43440
intro 43441
intro 43442
gen 43443
gen 43444
gen 43445
gen 43446
mp 741 43407 43447
intro 43448
= 629 168
imp 43450 89
all 43451
imp 43452 89
imp 43453 89
imp 628 43454
imp 43455 89
imp 43456 89
all 43457
imp 43458 89
imp 734 43459
all 43460
= 34162 0
imp 43462 89
all 43463
imp 43464 89
imp 43465 89
imp 23318 43466
imp 43467 89
imp 43468 89
all 43469
imp 43470 89
ind 734
+ 58 0
= 43473 0
imp 43474 89
all 43475
imp 43476 89
imp 43477 89
imp 483 43478
imp 43479 89
spec 43469 0 3917
* 193 0
+ 43482 0
= 43483 0
spec 43475 0 3917
* 6 0
+ 43486 0
= 43487 1
mul0 193
law 43489
add0 43482
law 43491
subst 43488 43482 0 43490 43492
mp 43484 43485 43493
intro 43494
mp 43477 42011 43495
intro 43496
mp 43480 43481 43497
intro 43498
mp 43471 43472 43499
+ 600 5
= 43501 329
imp 43502 89
all 43503
imp 43504 89
imp 43505 89
imp 34177 43506
imp 43507 89
imp 43508 89
all 43509
imp 43510 89
mp 728 3917 3917
intro 43512
intro 43513
mp 730 3917 43514
intro 43515
dne 43516
+ 40607 5
= 43518 420
imp 43519 89
all 43520
imp 43521 89
imp 43522 89
imp 34192 43523
imp 43524 89
imp 43525 89
all 43526
imp 43527 89
= 6 329
imp 43529 89
= 35444 420
imp 43531 89
all 43532
imp 43533 89
+ 600 168
= 43535 329
imp 43536 89
all 43537
imp 43538 89
imp 43539 89
imp 43534 43540
imp 43541 89
spec 43526 6 3917
imp 27837 89
= 1265 5
imp 43545 89
all 43546
imp 43547 89
imp 43544 43548
imp 3839 43549
spec 210 6 3917
spec 43550 329 43551
mp 36755 43552 3917
mp 43530 43553 3917
mp 43534 3917 43554
+ 616 6
= 43556 168
spec 43537 1 3917
+ 421 168
= 43559 1
s 629
+ 421 17
s 43562
= 43563 193
refl 43561
law 43565
subst 43564 629 17 3917 43566
addS 616 5
law 43568
subst 43560 43561 168 43567 43569
mp 43557 43558 43570
intro 43571
mp 43539 43555 43572
intro 43573
mp 43542 43543 43574
intro 43575
mp 43528 3917 43576
intro 43577
+ 600 0
= 43579 329
imp 43580 89
all 43581
imp 43582 89
imp 43583 89
imp 33577 43584
imp 43585 89
spec 43526 0 3917
spec 483 112 3917
mp 33577 3917 43588
* 329 193
+ 43590 0
= 43591 168
spec 43581 193 3917
* 420 6
+ 43594 0
= 43595 1
+ 616 329
+ 421 420
= 43598 1
+ 64 1
+ 64 168
= 43600 43601
= 1 420
subst 42069 6 329 3917 42287
subst 43603 329 6 43604 30159
+ 58 6
refl 43606
law 43607
subst 43602 6 329 43605 43608
subst 43599 43556 168 43570 43609
mulS 329 1
law 43611
add0 43590
law 43613
subst 43596 43590 43597 43612 43614
subst 43596 43597 168 43610 43615
mp 43592 43593 43616
intro 43617
mp 43583 43589 43618
intro 43619
mp 43586 43587 43620
intro 43621
mp 43528 3917 43622
intro 43623
mp 43530 43578 43624
intro 43625
dne 43626
mp 43528 3917 43627
intro 43628
gen 43629
mp 727 43517 43630
intro 43631
dne 43632
intro 43633
mp 628 3917 3917
intro 43635
intro 43636
mp 730 3917 43637
intro 43638
dne 43639
mp 628 43634 43640
mp 43511 3917 43641
intro 43642
gen 43643
mp 733 3917 43644
intro 43645
dne 43646
intro 43647
gen 43648
mp 43461 43500 43649
gen 43650
mp 736 43449 43651
intro 43652
= 563 23663
imp 43654 89
all 43655
imp 43656 89
+ 35411 127
= 112 43658
imp 43659 89
all 43660
imp 43661 89
imp 43662 89
imp 43657 43663
imp 43664 89
imp 35419 3227
imp 43665 43666
= 169 23575
imp 43668 89
all 43669
imp 43670 89
+ 35377 17
= 127 43672
imp 43673 89
all 43674
imp 43675 89
imp 43676 89
imp 43671 43677
imp 43678 89
= 7 23575
imp 43680 89
all 43681
imp 43682 89
+ 35377 5
= 127 43684
imp 43685 89
all 43686
imp 43687 89
imp 43688 89
imp 43683 43689
imp 43690 89
imp 43691 104
imp 43679 43692
all 43693
= 395 664
imp 43695 89
all 43696
imp 43697 89
imp 43698 89
imp 662 43699
imp 43700 89
= 395 676
imp 43702 89
all 43703
imp 43704 89
imp 43705 89
imp 675 43706
imp 43707 89
imp 43708 104
imp 43701 43709
all 43710
all 43711
all 43712
spec 689 5 3917
spec 43713 1 43714
spec 687 0 43715
spec 43694 17 43716
spec 43667 51 43717
mp 342 43718 3917
mp 232 43719 3917
intro 43720
mp 342 3917 3917
intro 43722
intro 43723
mp 710 3917 43724
intro 43725
dne 43726
mp 342 43721 43727
intro 43728
mp 709 3917 3917
intro 43730
intro 43731
mp 710 3917 43732
intro 43733
dne 43734
mp 709 43729 43735
intro 43736
mp 711 3917 3917
intro 43738
intro 43739
mp 713 3917 43740
intro 43741
dne 43742
mp 711 43737 43743
intro 43744
mp 713 3917 36021
intro 43746
dne 43747
mp 232 43745 43748
intro 43749
mp 714 43750 3917
mp 1467 3917 43751
intro 43752
gen 43753
mp 716 3917 43754
intro 43755
dne 43756
mp 1485 3917 43757
intro 43758
gen 43759
mp 719 3917 43760
intro 43761
dne 43762
intro 43763
gen 43764
gen 43765
mp 724 43653 43766
intro 43767
+ 1032 17
= 43769 252
imp 43770 89
all 43771
imp 43772 89
imp 43773 89
imp 662 43774
imp 43775 89
+ 37639 112
= 43777 395
imp 43778 89
all 43779
imp 43780 89
imp 43781 89
imp 37473 43782
imp 43783 89
= 7 36863
imp 43785 89
all 43786
imp 43787 89
+ 37639 5
= 43789 395
imp 43790 89
all 43791
imp 43792 89
imp 43793 89
imp 43788 43794
imp 43795 89
imp 43796 1569
imp 43784 43797
+ 37651 17
= 43799 309
imp 43800 89
all 43801
imp 43802 89
imp 43803 89
imp 36898 43804
imp 43805 89
= 7 36894
imp 43807 89
all 43808
imp 43809 89
+ 37651 5
= 43811 309
imp 43812 89
all 43813
imp 43814 89
imp 43815 89
imp 43810 43816
imp 43817 89
imp 43818 104
imp 43806 43819
all 43820
= 617 400
imp 43822 89
all 43823
imp 43824 89
imp 43825 89
imp 615 43826
imp 43827 89
= 629 400
imp 43829 89
all 43830
imp 43831 89
imp 43832 89
imp 628 43833
imp 43834 89
imp 43835 104
imp 43828 43836
all 43837
all 43838
spec 641 127 3917
spec 43839 237 43840
spec 43821 5 43841
spec 43798 1 43842
+ 36868 5
= 395 43844
imp 43845 89
all 43846
imp 43847 89
imp 43848 89
imp 43788 43849
imp 43850 89
imp 43851 43796
+ 37673 5
= 43853 309
imp 43854 89
all 43855
imp 43856 89
imp 43857 89
imp 1075 43858
imp 43859 89
imp 1084 43860
all 43861
= 400 244
imp 43863 89
all 43864
imp 43865 89
imp 43866 89
imp 242 43867
imp 43868 89
= 644 400
imp 43870 89
all 43871
imp 43872 89
imp 43873 89
imp 242 43874
imp 43875 89
imp 43869 43876
all 43877
all 43878
spec 655 127 3917
spec 43879 112 43880
spec 43862 17 43881
spec 43852 5 43882
mp 671 43883 3917
mp 43776 43843 43884
spec 43852 1 43882
mp 683 43886 3917
mp 43360 43885 43887
intro 43888
intro 43889
gen 43890
gen 43891
gen 43892
gen 43893
gen 43894
mp 690 43768 43895
intro 43896
mp 250 3917 43410
intro 43898
dne 43899
mp 242 3917 43900
spec 43771 1 3917
= 43422 1
subst 43903 244 127 37417 43429
mp 645 43902 43904
intro 43905
mp 43773 3917 43906
intro 43907
gen 43908
mp 247 37410 43909
intro 43910
dne 43911
mp 648 43901 43912
intro 43913
intro 43914
gen 43915
gen 43916
gen 43917
gen 43918
mp 656 43897 43919
intro 43920
imp 602 89
all 43922
= 598 43562
= 23587 30249
imp 43925 23402
spec 33733 17 33734
spec 43926 421 43927
+ 41062 127
= 43929 1
+ 40607 112
+ 41062 112
= 43931 43932
spec 28620 1 28621
= 330 531
imp 43935 89
all 43936
imp 43937 89
= 563 748
imp 43939 89
all 43940
imp 43941 89
+ 532 112
= 43943 395
+ 40607 127
= 43945 395
imp 43946 204
imp 43944 43947
imp 43942 43948
= 2059 2281
imp 43950 89
all 43951
imp 43952 89
+ 2555 127
= 43954 309
* 748 1
+ 43956 252
= 43957 309
imp 43958 204
imp 43955 43959
imp 43953 43960
all 43961
= 2301 2952
imp 43963 89
all 43964
imp 43965 89
+ 3459 252
= 43967 400
* 2281 1
+ 43969 17
= 43970 400
imp 43971 204
imp 43968 43972
imp 43966 43973
all 43974
all 43975
= 563 1745
imp 43977 89
all 43978
imp 43979 89
+ 16383 112
= 43981 511
* 2952 1
+ 43983 17
= 43984 511
imp 43985 204
imp 43982 43986
imp 43980 43987
all 43988
all 43989
all 43990
all 33664
spec 610 252 3917
spec 43992 127 43993
spec 43991 17 43994
spec 43976 112 43995
spec 43962 1 43996
spec 43949 5 43997
mp 43938 43998 3917
mp 602 43999 3917
mp 599 44000 3917
mp 108 43934 44001
= 2059 748
imp 44003 89
all 44004
imp 44005 89
= 43929 395
= 43931 395
imp 44008 451
imp 44007 44009
imp 44006 44010
= 2301 2281
imp 44012 89
all 44013
imp 44014 89
+ 2555 252
= 44016 309
+ 43956 127
= 44018 309
imp 44019 204
imp 44017 44020
imp 44015 44021
all 44022
= 2282 2952
imp 44024 89
all 44025
imp 44026 89
+ 3459 395
= 44028 400
imp 44029 43972
imp 44027 44030
all 44031
all 44032
spec 43991 112 43994
spec 44033 17 44034
spec 44023 5 44035
spec 44011 1 44036
mp 597 44037 3917
mp 599 44038 3917
mp 602 44039 3917
mp 204 44002 44040
subst 1406 5 1 44041 24374
subst 2101 1 5 44042 20280
refl 43562
law 44044
subst 43933 5 1 44043 44045
= 1 43943
refl 601
law 44048
subst 44047 601 252 3917 44049
subst 20459 601 43562 44046 44050
subst 43930 252 43562 44051 3917
mp 43924 43928 44052
mp 23382 3917 44053
intro 44054
gen 44055
mp 43923 3917 44056
intro 44057
dne 44058
mp 37 3917 44059
intro 44060
gen 44061
mp 620 3917 44062
intro 44063
dne 44064
intro 44065
mp 633 3917 3917
intro 44067
intro 44068
mp 635 3917 44069
intro 44070
dne 44071
mp 633 44066 44072
intro 44073
mp 635 3917 43637
intro 44075
dne 44076
mp 628 44074 44077
intro 44078
mp 636 44079 3917
intro 44080
mp 621 3917 3917
intro 44082
intro 44083
mp 623 3917 44084
intro 44085
dne 44086
mp 621 44081 44087
intro 44088
intro 34208
intro 44090
mp 623 3917 44091
intro 44092
dne 44093
mp 615 44089 44094
intro 44095
mp 624 44096 3917
intro 44097
intro 44098
gen 44099
gen 44100
gen 44101
gen 44102
mp 642 43921 44103
intro 44104
s 43929
+ 44106 1
= 44107 43929
imp 44108 89
all 44109
imp 44110 89
spec 181 598 3917
+ 43943 1
= 44113 43929
imp 44114 89
all 44115
imp 44116 89
= 44107 43943
imp 44118 89
all 44119
imp 44120 89
+ 43238 252
s 44122
+ 44123 1
+ 42773 127
= 44124 44125
imp 44126 89
all 44127
imp 44128 89
+ 44125 1
= 44130 5
imp 44131 89
all 44132
imp 44133 89
= 44124 5
imp 44135 89
all 44136
imp 44137 89
imp 44134 44138
imp 44129 44139
* 2281 127
+ 44141 395
s 44142
+ 44143 1
= 44144 17
imp 44145 89
all 44146
imp 44147 89
= 44144 5
imp 44149 89
all 44150
imp 44151 89
imp 108 44152
imp 44148 44153
all 44154
s 598
spec 125 44156 3917
spec 44155 601 44157
spec 44140 598 44158
+ 41062 531
+ 44160 1
= 44161 43943
imp 44162 89
all 44163
imp 44164 89
= 44107 44160
imp 44166 89
all 44167
imp 44168 89
+ 43238 748
= 44124 44170
imp 44171 89
all 44172
imp 44173 89
+ 44170 1
= 44175 5
imp 44176 89
all 44177
imp 44178 89
imp 44179 44138
imp 44174 44180
spec 44155 43598 44157
spec 44181 601 44182
+ 41062 420
+ 44184 1
= 44185 44160
imp 44186 89
all 44187
imp 44188 89
= 44107 44184
imp 44190 89
all 44191
imp 44192 89
+ 43238 531
= 44124 44194
imp 44195 89
all 44196
imp 44197 89
+ 44194 1
= 44199 5
imp 44200 89
all 44201
imp 44202 89
imp 44203 44138
imp 44198 44204
+ 421 329
spec 44155 44206 44157
spec 44205 43598 44207
= 44156 44206
= 44106 1
imp 44210 44138
spec 110 44156 3917
spec 44211 44206 44212
= 1 44184
addS 421 112
law 44215
refl 44206
law 44217
subst 44214 44206 44156 44216 44218
mp 44209 44213 44219
mp 44193 44208 44220
+ 41062 1
= 44222 41062
imp 44223 89
all 44224
imp 44225 89
+ 43238 1
= 44227 43238
imp 44228 89
all 44229
imp 44230 89
+ 43238 5
= 44199 44232
imp 44233 89
all 44234
imp 44235 89
imp 23540 44236
imp 44231 44237
+ 44141 1
= 44239 44141
imp 44240 89
all 44241
imp 44242 89
+ 44141 17
+ 44244 1
+ 44141 5
= 44245 44246
imp 44247 89
all 44248
imp 44249 89
imp 108 44250
imp 44243 44251
all 44252
+ 35887 1
= 44254 112
imp 44255 89
all 44256
imp 44257 89
+ 35887 17
+ 44259 1
= 44260 135
imp 44261 89
all 44262
imp 44263 89
imp 108 44264
imp 44258 44265
all 44266
all 44267
spec 144 421 3917
spec 44268 421 44269
spec 44253 329 44270
spec 44238 420 44271
spec 92 421 3917
mp 44226 44272 44273
mp 597 44274 3917
mp 44189 44221 44275
mp 44169 44183 44276
+ 532 1
= 44278 43943
imp 44279 89
all 44280
imp 44281 89
= 44161 532
imp 44283 89
all 44284
imp 44285 89
= 44175 42773
imp 44287 89
all 44288
imp 44289 89
= 42774 5
imp 44291 89
all 44292
imp 44293 89
imp 44294 44179
imp 44290 44295
+ 44141 2281
+ 44297 1
= 44298 17
imp 44299 89
all 44300
imp 44301 89
= 44298 5
imp 44303 89
all 44304
imp 44305 89
imp 108 44306
imp 44302 44307
all 44308
spec 125 43598 3917
spec 44309 600 44310
spec 44296 601 44311
* 531 168
+ 44313 1
= 44314 532
imp 44315 89
all 44316
imp 44317 89
= 44161 44313
imp 44319 89
all 44320
imp 44321 89
* 748 329
= 44175 44323
imp 44324 89
all 44325
imp 44326 89
+ 44323 1
= 44328 5
imp 44329 89
all 44330
imp 44331 89
imp 44332 44179
imp 44327 44333
spec 44309 43594 44310
spec 44334 600 44335
= 43598 43594
= 44160 1
imp 44338 44179
spec 110 43598 3917
spec 44339 43594 44340
= 1 44313
mulS 420 5
law 44343
refl 43594
law 44345
subst 44342 43594 43598 44344 44346
mp 44337 44341 44347
mp 44322 44336 44348
= 44328 2555
imp 44350 89
all 44351
imp 44352 89
imp 3839 44353
imp 43237 44354
= 2282 2281
imp 44356 89
all 44357
imp 44358 89
= 42783 3459
imp 44360 89
all 44361
imp 44362 89
imp 108 44363
imp 44359 44364
all 44365
* 2952 17
+ 44367 1
= 44368 148
imp 44369 89
all 44370
imp 44371 89
imp 108 44372
imp 16439 44373
all 44374
all 44375
spec 157 420 3917
spec 44376 420 44377
spec 44366 6 44378
spec 44355 1 44379
mp 28816 44380 43271
mp 186 44381 3917
mp 44318 44349 44382
mp 44286 44312 44383
= 601 601
spec 44280 17 3917
mp 44385 44386 44049
intro 44387
mp 44282 44384 44388
mp 44165 44277 44389
mp 44121 44159 44390
= 601 598
= 43943 1
imp 44393 44134
spec 110 601 3917
spec 44394 598 44395
= 1 43929
refl 598
law 44398
subst 44397 598 252 3917 44399
subst 44393 252 598 44400 3917
mp 44392 44396 44401
mp 44117 44391 44402
mp 44111 44112 44403
intro 44404
mp 186 44405 30076
intro 44406
dne 44407
intro 44408
intro 44409
intro 44410
gen 44411
gen 44412
gen 44413
gen 44414
gen 44415
gen 44416
mp 611 44105 44417
intro 44418
imp 23655 1253
imp 2606 44420
spec 34496 112 34497
spec 44421 51 44422
mp 495 44423 3917
mp 503 44424 3917
mp 2792 34491 44425
intro 44426
dne 44427
intro 44428
mp 504 3917 44429
= 113 0
imp 44431 89
all 44432
imp 44433 89
imp 1117 308
imp 945 44435
spec 29850 17 29851
spec 44436 0 44437
mp 499 44438 3917
imp 3227 1117
spec 110 17 3917
spec 44440 0 44441
mp 505 44442 3917
mp 44434 44439 44443
mp 1302 34518 44444
intro 44445
dne 44446
intro 44447
mp 506 3917 44448
spec 574 1 3917
mp 456 36824 3917
intro 44451
mp 459 35127 44452
intro 44453
mp 462 44450 44454
intro 44455
intro 44456
intro 44457
mp 578 44449 44458
intro 44459
mp 581 44430 44460
intro 44461
intro 44462
intro 44463
intro 44464
intro 44465
intro 44466
gen 44467
gen 44468
gen 44469
gen 44470
mp 593 44419 44471
intro 44472
mp 186 3917 30076
intro 44474
dne 44475
intro 44476
gen 44477
gen 44478
mp 491 44473 44479
intro 44480
imp 2101 89
spec 209 5 39753
imp 912 451
spec 206 5 3917
spec 44484 1 44485
mp 200 44486 3917
mp 204 44483 44487
spec 42198 1 42199
subst 2101 1 5 3917 20280
mp 104 44489 44490
mp 108 3917 44491
intro 44492
mp 44482 44488 44493
intro 44494
gen 44495
gen 44496
mp 487 44481 44497
intro 44498
gen 34053
mp 484 44499 44500
intro 44501
mp 470 3917 3917
intro 44503
intro 44504
mp 472 3917 44505
intro 44506
dne 44507
mp 467 3917 3917
intro 44509
intro 44510
mp 469 44508 44511
intro 44512
dne 44513
mp 383 44514 3917
mp 387 44515 3917
intro 44516
intro 44517
intro 44518
gen 44519
gen 44520
gen 44521
mp 479 44502 44522
intro 44523
imp 709 276
imp 44525 89
imp 44526 89
imp 232 44527
imp 44528 89
imp 44529 89
all 44530
imp 44531 89
imp 44532 89
all 44533
imp 44534 89
= 7 1874
imp 44536 89
all 44537
imp 44538 89
imp 44539 89
imp 308 44540
imp 44541 89
imp 44542 89
imp 44535 44543
imp 44544 89
spec 366 51 3917
spec 287 5 3917
mp 44535 3917 44547
refl 218
law 44549
subst 1875 218 5 22788 44550
subst 186 5 218 44551 3917
mp 44539 36714 44552
intro 44553
mp 44542 44548 44554
intro 44555
mp 44545 44546 44556
intro 44557
intro 44558
intro 44559
mp 370 34125 44560
intro 44561
mp 373 34490 44562
intro 44563
intro 44564
gen 44565
gen 44566
mp 379 44524 44567
intro 44568
= 51 225
imp 44570 89
all 44571
imp 44572 89
imp 44573 89
imp 223 44574
imp 44575 89
= 51 244
imp 44577 89
all 44578
imp 44579 89
imp 44580 89
imp 242 44581
imp 44582 89
s 452
+ 44584 1
= 44585 258
imp 44586 89
all 44587
imp 44588 89
+ 263 452
= 51 44590
imp 44591 89
all 44592
imp 44593 89
imp 44594 89
imp 44589 44595
imp 44596 89
imp 44583 44597
imp 236 44598
all 44599
all 44600
imp 44576 89
imp 44601 44602
imp 44603 89
imp 44604 89
imp 44576 44605
imp 44606 89
imp 44607 89
all 44608
imp 44609 89
spec 285 51 3917
s 40039
= 217 44612
imp 44613 89
all 44614
imp 44615 89
* 1 44612
+ 44617 51
= 51 44618
imp 44619 89
all 44620
imp 44621 89
imp 44622 89
imp 44616 44623
imp 44624 89
* 168 51
s 44626
= 7 44627
imp 44628 89
all 44629
imp 44630 89
* 1 44627
+ 44632 5
= 51 44633
imp 44634 89
all 44635
imp 44636 89
imp 44637 89
imp 44631 44638
imp 44639 89
+ 42631 1
* 256 51
s 44642
= 44641 44643
imp 44644 89
all 44645
imp 44646 89
* 1 44643
+ 44648 355
= 51 44649
imp 44650 89
all 44651
imp 44652 89
imp 44653 89
imp 44647 44654
imp 44655 89
imp 44640 44656
imp 236 44657
all 44658
all 44659
imp 44625 89
imp 44660 44661
imp 44662 89
imp 44663 89
imp 44625 44664
imp 44665 89
spec 44608 51 3917
+ 216 0
= 44668 44612
spec 44614 0 3917
= 44668 1
= 1 44612
= 44612 1
= 44612 193
refl 44612
law 44675
subst 44674 40039 51 40054 44676
subst 44673 216 22778 22827 44677
subst 44672 44612 22778 44678 44676
+ 22778 0
add0 22778
law 44681
= 44668 22592
refl 44668
law 44684
subst 44683 216 22778 22827 44685
subst 44671 44680 22778 44682 44686
subst 44671 22778 44612 44679 44687
mp 44669 44670 44688
intro 44689
mp 44616 3917 44690
* 0 44612
+ 44692 51
= 51 44693
spec 44620 0 3917
= 1 44693
= 44693 1
= 44693 23172
= 44692 1
* 0 22778
spec 49 22778 3917
= 44692 48
refl 44692
law 44703
subst 44702 44612 22778 44678 44704
subst 44699 44700 0 44701 44705
refl 44693
law 44707
subst 44698 44692 0 44706 44708
subst 44697 32871 51 32872 44709
subst 44696 44693 51 44710 44708
mp 44694 44695 44711
intro 44712
mp 44622 44691 44713
intro 44714
mp 44625 3917 44715
mp 44660 3917 36819
mp 44625 44717 44715
intro 44718
mp 44663 44716 44719
intro 44720
mp 44666 44667 44721
intro 44722
mp 44610 44611 44723
intro 44724
gen 44725
mp 288 44569 44726
intro 44727
spec 36806 1 36807
spec 23340 5 44729
spec 35717 1 35718
mp 108 44731 3917
mp 187 44732 3917
mp 186 44730 44733
mp 204 44734 3917
mp 36792 36793 44735
intro 44736
dne 44737
intro 44738
intro 44739
gen 44740
gen 44741
mp 215 44728 44742
intro 44743
spec 838 1 3917
+ 420 5
= 44746 1
= 1 133
refl 135
law 44749
subst 44748 135 17 3917 44750
subst 1387 17 135 44751 21399
= 44746 128
+ 51 30249
+ 112 193
+ 127 6
= 1 44756
= 44756 1
+ 127 22801
= 44759 1
+ 51 30211
= 44761 304
spec 23588 1 23589
refl 32129
law 44764
subst 44762 113 30249 44763 44765
+ 127 304
+ 51 128
= 44767 44768
spec 38436 51 38437
spec 44769 1 44770
subst 44760 32129 44754 44766 44771
= 44756 128
refl 44755
law 44774
subst 44773 193 304 28086 44775
subst 44758 32128 44754 44772 44776
subst 44757 44755 44754 44777 44775
+ 23583 1
+ 32126 5
= 44780 1
+ 32126 1
= 44782 44768
spec 39920 112 39921
spec 44783 1 44784
subst 44781 32129 44754 44766 44785
= 44746 13
refl 330
law 44788
subst 44787 329 23583 23618 44789
subst 44747 44779 44754 44786 44790
subst 44747 44754 44755 44778 44791
subst 44753 193 5 34161 44792
subst 44747 135 17 44752 44793
mp 2677 44745 44794
intro 44795
mp 840 3917 44796
intro 44797
gen 44798
mp 196 34350 44799
intro 44800
dne 44801
mp 2680 3917 44802
intro 44803
= 112 113
subst 44805 0 1 20281 31840
subst 3227 25 5 3917 44806
mp 37 3917 44807
intro 44808
dne 44809
mp 2680 3917 44810
intro 44811
mp 192 44804 44812
intro 44813
dne 44814
mp 2680 3917 44815
intro 44816
gen 44817
mp 107 3917 44818
intro 44819
dne 44820
intro 44821
intro 44822
gen 44823
gen 44824
mp 211 44744 44825
intro 44826
= 8 168
imp 44828 89
all 44829
imp 44830 89
imp 488 44831
all 44832
imp 206 44833
all 44834
imp 97 89
imp 44836 1306
all 44837
ind 206
mp 97 3917 22709
intro 44840
dne 44841
intro 44842
gen 44843
mp 44838 44839 44844
= 25 329
imp 44846 89
all 44847
imp 44848 89
spec 175 1 3917
spec 174 17 44850
imp 34433 562
spec 44852 1 3917
imp 1117 33601
spec 175 17 3917
spec 44854 1 44855
mp 121 44856 3917
subst 2684 193 5 34161 44857
mp 2680 3917 44858
intro 44859
mp 912 44853 44860
mp 451 44851 44861
subst 34678 193 5 34161 44862
mp 44849 3917 44863
intro 44864
gen 44865
mp 196 34350 44866
intro 44867
dne 44868
mp 44831 3917 44869
intro 44870
spec 97 6 3917
subst 1263 0 1 20281 44872
mp 44831 3917 44873
intro 44874
mp 192 44871 44875
intro 44876
dne 44877
intro 44878
gen 44879
intro 44880
gen 44881
mp 44835 44845 44882
mp 207 44827 44883
intro 44884
= 193 0
imp 44886 89
= 6 193
imp 44888 89
all 44889
imp 44890 89
imp 44887 44891
imp 198 44892
all 44893
imp 297 89
= 0 193
imp 44896 89
all 44897
imp 44898 89
imp 44895 44899
ind 198
mp 297 3917 18547
intro 44902
dne 44903
intro 44904
mp 44900 44901 44905
= 193 193
spec 44889 1 3917
refl 193
law 44909
mp 44907 44908 44910
intro 44911
intro 44912
intro 44913
gen 44914
mp 44894 44906 44915
mp 199 44885 44916
intro 44917
mp 186 44730 3917
spec 110 1 3917
spec 109 5 44920
subst 1406 5 1 3917 24374
mp 2101 44921 44922
mp 204 44919 44923
mp 36792 36793 44924
intro 44925
intro 44926
gen 44927
gen 44928
mp 190 44918 44929
intro 44930
nz 1
law 44932
+ 5 193
= 44934 27844
+ 1 6
= 44936 22592
imp 44937 1254
= 27864 13
= 168 5
imp 44939 44940
all 44941
spec 46 193 3917
spec 44942 0 44943
spec 44938 5 44944
+ 17 6
= 44946 1
= 1 27846
refl 27844
law 44949
subst 44948 27844 5 27850 44950
subst 40456 5 27844 44951 3917
+ 17 22801
= 44953 1
+ 17 304
= 44955 40465
spec 38280 51 38281
spec 44956 1 44957
subst 44954 23167 40453 40463 44958
= 44946 25
refl 44934
law 44961
subst 44960 193 304 28086 44962
subst 44947 23166 40453 44959 44963
subst 44947 40453 7 40475 44964
subst 44947 7 27844 44952 44965
mp 44935 44945 44966
mp 44886 44933 44967
mp 89 3917 44968
intro 44969
gen 44970
mp 179 3917 44971
intro 44972
dne 44973
intro 44974
gen 44975
mp 182 44931 44976
intro 44977
spec 33620 1 3917
= 30352 193
= 1 135
refl 25
law 44982
subst 44981 25 5 3917 44983
subst 1406 5 25 44984 24374
= 30352 1
+ 51 42
s 25
= 1 30353
= 30353 1
+ 42 51
+ 5 112
+ 44992 51
= 44993 1
+ 1 30245
spec 23168 17 23170
+ 1 27841
+ 5 23586
= 44998 8
refl 44997
law 45000
subst 44999 27841 30245 32103 45001
+ 44992 1
= 45003 38278
spec 22 17 23185
spec 45004 51 45005
subst 44994 44997 44995 45002 45006
subst 44994 44995 44987 44996 45007
s 42
= 1 44993
+ 42 0
s 45011
+ 44992 0
s 45013
= 45014 193
add0 42
law 45016
refl 45012
law 45018
subst 45015 45011 42 45017 45019
addS 42 0
law 45021
subst 44994 45012 45009 45020 45022
refl 44991
law 45024
subst 45010 44991 45009 45023 45025
= 30353 193
spec 30250 1 30251
refl 44988
law 45029
subst 45027 25 42 45028 45030
subst 44990 45009 44991 45026 45031
subst 44990 44991 44987 45008 45032
subst 44989 44988 44987 45033 45030
+ 23583 5
= 45035 1
+ 51 135
= 45037 304
refl 40465
law 45039
subst 45038 25 42 45028 45040
= 44779 32129
spec 39920 17 39921
spec 45042 1 45043
subst 45036 40465 44987 45041 45044
= 30352 13
refl 169
law 45047
subst 45046 168 30245 32116 45048
subst 44986 40464 44987 45045 45049
subst 44986 44987 44988 45034 45050
subst 44980 25 5 44985 45051
mp 170 44979 45052
intro 45053
mp 33622 3917 45054
intro 45055
gen 45056
mp 107 3917 45057
intro 45058
dne 45059
intro 45060
gen 45061
gen 45062
mp 176 44978 45063
intro 45064
spec 130 1 3917
+ 113 5
= 45067 18
= 32149 113
= 30211 112
imp 45069 45070
= 36279 8
= 36278 5
imp 45072 45073
all 45074
spec 40 113 3917
spec 45075 17 45076
spec 45071 5 45077
+ 30211 17
= 45079 1
+ 1 44992
+ 133 5
= 1 45082
= 45082 1
+ 32073 5
= 45085 1
+ 5 30249
spec 32 112 38296
+ 17 30211
= 45089 25
refl 38278
law 45091
subst 45090 113 30249 44763 45092
+ 32073 1
+ 17 128
= 45094 45095
spec 37963 112 37964
spec 45096 1 45097
subst 45086 38278 45087 45093 45098
subst 45086 45087 45081 45088 45099
= 45082 13
spec 23588 5 23589
refl 159
law 45103
subst 45101 135 44992 45102 45104
subst 45084 45003 45081 45100 45105
subst 45083 159 45081 45106 45104
+ 30249 5
+ 5 127
+ 45109 17
= 45110 1
+ 1 135
+ 5 133
= 45113 8
refl 45112
law 45115
subst 45114 135 44992 45102 45116
+ 45109 1
= 45118 32132
spec 22 112 23185
spec 45119 5 45120
subst 45111 45112 45081 45117 45121
= 45079 42
refl 45067
law 45124
subst 45123 113 30249 44763 45125
subst 45080 45108 45081 45122 45126
subst 45080 45081 159 45107 45127
subst 45080 159 18 3917 45128
mp 45068 45078 45129
mp 114 45066 45130
intro 45131
mp 132 3917 45132
intro 45133
gen 45134
mp 162 3917 45135
intro 45136
dne 45137
intro 45138
gen 45139
gen 45140
gen 45141
mp 167 45065 45142
intro 45143
= 28458 146
imp 45145 89
all 45146
imp 45147 89
= 42711 2509
imp 45149 89
all 45150
imp 45151 89
+ 355 28693
+ 2509 45153
= 45154 146
spec 45150 45153 3917
+ 28186 64
+ 27418 45157
= 45158 798
= 1 37857
refl 1037
law 45161
subst 45160 1037 127 3917 45162
subst 1679 127 1037 45163 20410
* 37857 5
+ 28186 45165
+ 27418 45166
* 37857 1
= 45167 45168
= 1 30211
refl 113
law 45171
subst 45170 113 17 3917 45172
subst 1387 17 113 45173 21399
= 45167 1
+ 355 1219
+ 27815 45176
+ 64 45177
* 1037 113
* 37857 30211
= 1 45180
= 45180 1
+ 5 252
* 45183 30249
+ 17 395
* 45185 45109
= 45186 1
+ 64 355
+ 27815 1219
+ 45188 45189
+ 1307 28186
+ 691 35155
+ 45191 45192
= 45193 1
+ 355 45189
+ 64 45195
+ 28186 45192
+ 1307 45197
= 45198 30144
+ 28186 27822
+ 691 28260
= 45200 45201
spec 40884 27815 40885
spec 45202 1219 45203
refl 45196
law 45205
subst 45199 45195 45177 45204 45206
+ 45191 1
+ 1307 28260
= 45208 45209
spec 38774 355 38775
spec 45210 45189 45211
subst 45194 45196 45178 45207 45212
* 5 30249
* 252 30249
+ 45214 45215
* 17 45109
* 395 45109
+ 45217 45218
= 45219 1
+ 45188 45215
+ 45191 45218
= 45222 45208
= 45218 1
+ 27668 2509
+ 3989 27418
= 45226 1
+ 27815 2509
+ 691 27418
= 45229 27822
spec 27868 112 27869
refl 45228
law 45232
subst 45230 2509 1219 45231 45233
+ 1 27418
= 45226 45235
refl 45225
law 45237
subst 45236 27668 27815 27870 45238
subst 45227 45228 45189 45234 45239
spec 28254 112 28255
subst 45224 45225 45189 45240 45241
refl 45221
law 45243
subst 45223 45215 45189 45242 45244
+ 1 45218
= 45219 45246
= 45217 1
+ 59 355
+ 69 28186
= 45250 28187
refl 45249
law 45252
subst 45251 59 64 39961 45253
spec 38065 1 38066
spec 72 112 45255
subst 45248 45249 45188 45254 45256
refl 45216
law 45258
subst 45247 45214 45188 45257 45259
subst 45220 45221 45190 45245 45260
* 45185 1
+ 70 27866
= 45262 45263
* 135 1
+ 882 59
= 45265 45266
all 45267
spec 80 5 3917
spec 45268 252 45269
spec 45264 30249 45270
subst 45187 45216 45190 45261 45271
subst 45187 45190 45178 45213 45272
* 45183 113
* 45185 30211
= 45275 45262
refl 45274
law 45277
subst 45276 113 30249 44763 45278
* 1 30211
= 45180 45280
spec 28035 5 28036
refl 45179
law 45283
subst 45281 1037 45183 45282 45284
subst 45182 45274 45184 45279 45285
subst 45182 45184 45178 45273 45286
subst 45181 45179 45178 45287 45284
+ 27815 355
+ 64 45289
+ 1219 45290
+ 691 28186
+ 1307 45292
+ 35155 45293
= 45294 1
+ 1219 45289
+ 64 45296
+ 35155 45292
+ 1307 45298
= 45299 30144
= 45298 1
+ 1219 355
+ 27815 45302
+ 35155 28186
+ 691 45304
= 45305 27822
+ 35155 1
+ 1 35155
= 45307 45308
spec 15 1219 3917
spec 45309 355 45310
refl 45303
law 45312
subst 45306 45302 45176 45311 45313
+ 35155 27822
+ 691 45307
= 45315 45316
+ 35182 8
+ 35182 1
+ 5 45319
= 45318 45320
all 45321
spec 34 1219 3917
spec 45322 27815 45323
spec 45317 355 45324
subst 45301 45303 45177 45314 45325
refl 45297
law 45327
subst 45300 45296 45177 45326 45328
+ 35155 30144
+ 1307 45307
= 45330 45331
spec 45322 64 45323
spec 45332 45289 45333
subst 45295 45297 45178 45329 45334
* 1037 1
+ 355 45336
+ 1219 45337
+ 35155 45166
= 45339 45307
= 45166 1
+ 64 27815
+ 355 45342
+ 1307 691
+ 28186 45344
= 45345 1
+ 355 27815
+ 64 45347
+ 28186 691
+ 1307 45349
= 45350 30144
spec 40723 27815 40724
refl 45348
law 45353
subst 45351 45347 45289 45352 45354
+ 28186 30144
= 45356 45209
spec 40884 64 40885
spec 45357 27815 45358
subst 45346 45348 45290 45355 45359
= 45166 28260
= 45165 1
* 45183 1
* 45185 5
= 45364 1
+ 59 27668
+ 69 3989
= 45367 1
+ 64 27668
+ 1307 3989
= 45370 30144
refl 45369
law 45372
subst 45371 27668 27815 27870 45373
= 45367 28049
refl 45366
law 45376
subst 45375 59 64 39961 45377
subst 45368 45369 45342 45374 45378
spec 45264 1 45270
subst 45365 45366 45342 45379 45380
= 45165 64
refl 45336
law 45383
subst 45382 1037 45183 45282 45384
subst 45362 45363 45342 45381 45385
refl 45337
law 45387
subst 45361 45336 45342 45386 45388
subst 45341 45343 45290 45360 45389
refl 45338
law 45391
subst 45340 45337 45290 45390 45392
+ 1 45166
= 45167 45394
+ 2509 45337
refl 45396
law 45397
subst 45395 2509 1219 45231 45398
subst 45175 45338 45291 45393 45399
subst 45175 45291 45178 45335 45400
subst 45175 45178 45179 45288 45401
subst 45169 113 17 45174 45402
subst 45159 1037 127 45164 45403
mp 45155 45156 45404
intro 45405
mp 45152 3917 45406
intro 45407
gen 45408
mp 116 3917 45409
intro 45410
dne 45411
mp 45148 3917 45412
intro 45413
gen 45414
mp 131 3917 45415
intro 45416
dne 45417
intro 45418
intro 45419
gen 45420
gen 45421
gen 45422
gen 45423
mp 158 45144 45424
intro 45425
+ 30321 1
= 45427 133
imp 45428 89
all 45429
imp 45430 89
+ 2512 1
= 45432 30321
imp 45433 89
all 45434
imp 45435 89
+ 30321 8
= 45437 133
spec 45434 8 3917
+ 2512 18
= 45440 30249
+ 37857 1
= 45440 45442
= 45440 1
+ 5 32123
+ 1 45445
+ 1037 113
+ 37857 30211
= 1 45448
= 45448 1
+ 45183 30249
+ 45185 45109
= 45452 1
+ 1 32123
+ 5 45454
spec 32 32123 38296
+ 252 30249
+ 5 45457
+ 395 45109
+ 17 45459
= 45460 25
= 45459 1
+ 1 30321
+ 5 2512
= 45464 8
spec 28035 112 28036
refl 45463
law 45467
subst 45465 30321 32123 45466 45468
+ 309 8
+ 5 1425
= 45470 45471
all 45472
spec 34 252 3917
spec 45473 1 45474
spec 32095 112 45475
subst 45462 45463 45454 45469 45476
refl 45458
law 45478
subst 45461 45457 45454 45477 45479
+ 45185 1
+ 17 1430
= 45481 45482
spec 37963 252 37964
spec 45483 30249 45484
subst 45453 45458 45455 45480 45485
subst 45453 45455 45446 45456 45486
+ 45183 113
+ 45185 30211
= 45489 45481
refl 45488
law 45491
subst 45490 113 30249 44763 45492
+ 1 30211
= 45448 45494
refl 45447
law 45496
subst 45495 1037 45183 45282 45497
subst 45450 45488 45451 45493 45498
subst 45450 45451 45446 45487 45499
subst 45449 45447 45446 45500 45497
+ 32123 13
+ 127 395
+ 45503 38007
= 45504 1
+ 1 45183
+ 112 45506
+ 5 45185
+ 127 45508
= 45509 1
+ 112 45183
+ 1 45511
+ 127 45185
+ 5 45513
= 45514 8
+ 127 25
= 45516 45095
spec 38436 5 38437
spec 45517 252 45518
refl 45512
law 45520
subst 45515 45511 45445 45519 45521
spec 32133 45183 38444
subst 45510 45512 45446 45522 45523
+ 252 13
+ 112 45525
+ 395 38007
+ 127 45527
= 45528 128
= 45527 1
+ 1 1037
+ 5 37857
= 45532 8
refl 45531
law 45534
subst 45533 1037 45183 45282 45535
spec 32095 5 45475
subst 45530 45531 45506 45536 45537
refl 45526
law 45539
subst 45529 45525 45506 45538 45540
+ 45503 1
+ 127 1430
= 45542 45543
+ 1037 1
= 45545 38433
all 45546
spec 23 112 3917
spec 45547 252 45548
spec 45544 13 45549
subst 45505 45526 45507 45541 45550
subst 45505 45507 45446 45524 45551
+ 32123 8
+ 45503 18
= 45554 45542
refl 45553
law 45556
subst 45555 8 13 38239 45557
+ 1 18
= 45440 45559
refl 45437
law 45561
subst 45560 30321 32123 45466 45562
subst 45444 45553 45502 45558 45563
subst 45444 45502 45446 45552 45564
subst 45444 45446 45447 45501 45565
subst 45443 113 17 45174 45566
subst 45441 1037 127 45164 45567
mp 45438 45439 45568
intro 45569
mp 45436 3917 45570
intro 45571
gen 45572
mp 116 3917 45573
intro 45574
dne 45575
mp 45431 3917 45576
intro 45577
gen 45578
mp 131 3917 45579
intro 45580
dne 45581
intro 45582
intro 45583
gen 45584
gen 45585
gen 45586
gen 45587
mp 145 45426 45588
intro 45589
= 32131 17
spec 33615 8 3917
+ 252 18
= 45593 1
= 45593 13
= 1 36278
subst 45596 30211 112 3917 36400
subst 5392 112 30211 45597 21788
+ 1 45109
+ 36278 5
= 1 45600
= 45600 1
+ 36564 5
= 45603 1
+ 5 23587
spec 32 127 38296
+ 17 1037
= 45607 25
spec 32084 1 32085
refl 32132
law 45610
subst 45608 128 23587 45609 45611
+ 36564 1
+ 17 1435
= 45613 45614
spec 37963 127 37964
spec 45615 1 45616
subst 45604 32132 45605 45612 45617
subst 45604 45605 45599 45606 45618
= 45600 13
spec 32084 5 32085
refl 32149
law 45622
subst 45620 30211 45109 45621 45623
subst 45602 45118 45599 45619 45624
subst 45601 32149 45599 45625 45623
+ 127 13
+ 252 38007
= 45628 1
+ 5 36278
= 45630 8
refl 45494
law 45632
subst 45631 30211 45109 45621 45633
spec 32096 1 32097
spec 38435 5 45635
subst 45629 45494 45599 45634 45636
= 45593 1435
refl 32131
law 45639
subst 45638 8 13 38239 45640
subst 45594 45627 45599 45637 45641
subst 45594 45599 32149 45626 45642
subst 45595 30211 112 45598 45643
subst 45594 113 17 45174 45644
mp 45591 45592 45645
intro 45646
mp 33617 3917 45647
intro 45648
gen 45649
mp 116 3917 45650
intro 45651
dne 45652
mp 29682 3917 45653
intro 45654
gen 45655
mp 116 3917 45656
intro 45657
dne 45658
intro 45659
intro 45660
gen 45661
gen 45662
gen 45663
mp 126 45590 45664
intro 45665
= 27844 1
spec 106 0 3917
= 27846 1
subst 45669 5 1 3917 27850
mp 45667 45668 45670
intro 45671
intro 45672
gen 45673
gen 45674
mp 111 45666 45675
intro 45676
= 23172 193
spec 100 51 3917
= 1 6
subst 45680 193 304 28086 44910
subst 28072 304 193 45681 23178
mp 45678 45679 45682
intro 45683
gen 45684
mp 103 45677 45685
intro 45686
spec 95 1 3917
mp 3 45688 30527
intro 45689
gen 45690
mp 98 45687 45691
intro 45692
= 22592 1
spec 90 0 3917
mp 45694 45695 28076
intro 45696
gen 45697
mp 93 45693 45698
intro 45699
* 69 193
* 5 193
* 17 45702
= 45701 45703
imp 84 45704
all 45705
* 59 0
* 5 32878
= 45707 45708
ind 84
* 69 0
= 45711 1
= 16596 70
= 1 24948
mul0 1
law 45715
refl 32878
law 45717
subst 45714 32878 0 45716 45718
refl 24948
law 45720
subst 45713 0 32878 45719 45721
= 1 16596
subst 45723 24948 0 24963 45721
subst 3400 24948 45708 45722 45724
mul0 59
law 45726
subst 45712 0 45708 45725 45727
mp 45709 45710 45728
* 934 6
= 45730 1
+ 82 69
* 934 5
+ 45733 934
= 45734 1
+ 83 69
+ 41133 934
= 45737 1
+ 59 5
* 17 45739
+ 69 17
* 112 45741
= 45742 882
= 1 2741
mulS 5 1
law 45745
refl 45702
law 45747
subst 45744 45702 45739 45746 45748
refl 45740
law 45750
subst 45743 45739 45702 45749 45751
= 1 45742
* 112 1343
+ 41133 882
= 45754 45755
spec 28696 59 28697
spec 45756 5 45757
subst 45753 45740 45736 45758 45751
subst 45738 45740 45703 45752 45759
= 45734 30260
refl 45732
law 45762
subst 45761 82 83 3917 45763
subst 45735 45736 45703 45760 45764
mulS 69 1
law 45766
subst 45731 45732 45703 45765 45767
intro 45768
gen 45769
mp 45706 45729 45770
gen 45771
gen 45772
mp 87 45700 45773
intro 45774
* 30218 5
= 45776 1
* 1 18
* 5 30218
= 45779 1
+ 22810 64
+ 355 1307
= 45782 1
+ 70 64
+ 148 1307
= 45785 2751
spec 66 1 3917
spec 65 5 45787
refl 45784
law 45789
subst 45786 64 59 45788 45790
= 45782 30134
spec 65 17 45787
refl 45781
law 45794
subst 45792 22810 70 45793 45795
subst 45783 45784 77 45791 45796
* 5 113
+ 355 59
= 45798 45799
spec 73 17 38101
spec 45800 5 45801
subst 45780 45781 77 45797 45802
* 30218 1
* 1 30218
= 45804 45805
spec 66 18 3917
spec 45806 1 45807
subst 45777 45778 77 45803 45808
gen 45809
gen 45810
gen 45811
mp 81 45775 45812
intro 45813
* 17 44934
* 17 193
+ 69 45816
= 45815 45817
imp 72 45818
all 45819
* 5 22592
+ 59 24948
= 45821 45822
ind 72
* 17 27844
= 45825 1
= 69 1
+ 59 0
+ 69 0
= 45829 1343
refl 45828
law 45831
subst 45830 0 24948 45724 45832
= 1 45829
add0 59
law 45835
subst 45834 45828 59 45836 45832
subst 45827 45828 45822 45833 45837
= 45825 70
refl 45821
law 45840
subst 45839 22592 1 28076 45841
subst 45826 59 45822 45838 45842
mp 45823 45824 45843
* 112 44946
= 45845 1
* 17 9
s 18
* 112 45848
= 45849 1
+ 68 17
* 112 18
+ 45852 112
= 45853 1
+ 71 17
+ 934 148
+ 45856 112
= 45857 1
+ 70 17
+ 69 45859
+ 148 112
+ 934 45861
= 45862 1361
* 112 6
= 1 45864
mulS 17 1
law 45866
refl 45816
law 45868
subst 45865 45816 45859 45867 45869
refl 45860
law 45871
subst 45863 45859 45816 45870 45872
+ 45856 1
+ 934 2751
= 45874 45875
+ 28444 1
+ 1552 8
= 45877 45878
all 45879
spec 23 69 3917
spec 45880 70 45881
spec 45876 17 45882
subst 45858 45860 45817 45873 45883
= 45853 30249
refl 45851
law 45886
subst 45885 68 71 3917 45887
subst 45854 45855 45817 45884 45888
mulS 17 8
law 45890
subst 45850 45851 45817 45889 45891
= 45845 882
addS 5 1
law 45894
refl 45815
law 45896
subst 45893 44934 9 45895 45897
subst 45846 45847 45817 45892 45898
intro 45899
gen 45900
mp 45820 45844 45901
gen 45902
gen 45903
mp 75 45814 45904
intro 45905
= 45702 43347
imp 65 45907
all 45908
= 32878 48
ind 65
= 24948 1
= 1 30529
spec 49 1 3917
refl 48
law 45915
subst 45913 48 0 45914 45916
subst 45912 0 48 45917 45716
mp 45910 45911 45918
= 2741 1
= 45741 1
+ 64 5
* 6 17
= 1 45923
spec 62 1 3917
spec 61 5 45925
refl 43347
law 45927
subst 45924 43347 45922 45926 45928
= 45741 42
refl 45739
law 45931
subst 45930 59 64 3917 45932
subst 45921 45922 43347 45929 45933
subst 45920 45739 43347 45934 45746
intro 45935
gen 45936
mp 45909 45919 45937
gen 45938
mp 67 45906 45939
intro 45940
* 6 193
+ 45702 193
= 45942 45943
imp 61 45944
all 45945
+ 32878 0
= 43482 45947
ind 61
= 43486 1
= 1 24949
add0 32878
law 45952
refl 45947
law 45954
subst 45951 45947 32878 45953 45955
subst 3400 32878 45947 45956 45719
subst 45950 0 45947 45957 43490
mp 45948 45949 45958
* 168 6
= 45960 1
+ 33635 168
= 45962 1
+ 60 6
+ 69 5
+ 45965 168
= 45966 1
+ 60 5
s 45968
+ 45965 17
s 45970
= 45971 1
+ 45739 1
s 45973
+ 45741 5
s 45975
= 45976 1
+ 45739 193
+ 45741 6
= 45979 44936
refl 45978
law 45981
subst 45980 45739 45702 45749 45982
= 1 45979
addS 45739 1
law 45985
subst 45984 45978 45974 45986 45982
subst 45977 45978 45943 45983 45987
= 45971 193
+ 45965 1
+ 1343 5
= 45990 45991
+ 1020 1
+ 1361 5
= 45993 45994
all 45995
spec 29 59 3917
spec 45996 1 45997
spec 45992 5 45998
refl 45969
law 46000
subst 45989 45968 45973 45999 46001
subst 45972 45974 45943 45988 46002
addS 60 5
law 46004
subst 45967 45969 45943 46003 46005
= 45962 27864
subst 46007 58 60 3917 43608
subst 45963 45964 45943 46006 46008
mulS 6 1
law 46010
subst 45961 43606 45943 46009 46011
intro 46012
gen 46013
mp 45946 45959 46014
gen 46015
mp 63 45941 46016
intro 46017
* 51 193
= 46019 193
imp 56 46020
all 46021
* 51 0
= 46023 0
ind 56
mul0 51
law 46026
mp 46024 46025 46027
* 51 6
= 46029 1
+ 55 51
+ 218 51
= 46032 1
+ 55 0
s 46034
+ 218 0
s 46036
= 46037 1
subst 42481 55 1 3917 42483
= 46037 193
add0 55
law 46041
refl 46035
law 46043
subst 46040 46034 55 46042 46044
subst 46038 42474 193 46039 46045
addS 55 0
law 46047
subst 46033 46035 193 46046 46048
mulS 51 1
law 46050
subst 46030 46031 193 46049 46051
intro 46052
gen 46053
mp 46022 46028 46054
mp 57 46018 46055
intro 46056
= 38049 1
+ 32878 1
+ 24948 5
= 46060 1
= 46060 13
refl 46059
law 46063
subst 46062 32878 0 45716 46064
subst 46061 2 1 30527 46065
mulS 1 0
law 46067
subst 46058 46059 1 46066 46068
gen 46069
mp 54 46057 46070
intro 46071
* 0 193
= 46073 0
imp 49 46074
all 46075
* 0 0
= 46077 0
ind 49
mul0 0
law 46080
mp 46078 46079 46081
* 0 6
= 46083 1
+ 48 0
+ 30529 0
= 46086 1
add0 48
law 46088
subst 46087 48 0 3917 46089
mulS 0 1
law 46091
subst 46084 46085 0 46090 46092
intro 46093
gen 46094
mp 46076 46082 46095
mp 50 46072 46096
intro 46097
= 113 25
imp 46099 23382
= 128 8
imp 46101 12291
all 46102
spec 40 17 3917
spec 46103 5 46104
spec 46100 1 46105
= 135 1
= 44992 1
spec 14 5 23177
subst 46108 13 8 46109 3917
subst 46107 42 8 46110 45028
mp 36 46106 46111
intro 46112
gen 46113
gen 46114
gen 46115
mp 47 46098 46116
intro 46117
+ 17 193
= 46119 44934
imp 46120 37
imp 38 46121
all 46122
= 27844 22592
imp 46124 104
ind 38
subst 45669 22592 1 28076 3917
subst 1569 27844 1 46127 44951
intro 46128
mp 46125 46126 46129
= 44988 9
inj 25 8
law 46132
+ 112 6
= 46134 1
subst 46135 44934 9 45895 3917
= 1 46134
addS 17 1
law 46138
refl 46119
law 46140
subst 46137 46119 44988 46139 46141
subst 44990 46119 9 46136 46142
mp 46131 46133 46143
mp 36 3917 46144
intro 46145
intro 46146
gen 46147
mp 46123 46130 46148
gen 46149
gen 46150
mp 41 46118 46151
intro 46152
+ 112 18
= 46154 1
+ 30218 5
= 46156 1
+ 38007 1
+ 17 112
+ 46159 1
= 46160 38694
spec 37963 17 37964
spec 46161 1 46162
= 46156 13
spec 30250 5 30251
refl 19
law 46166
subst 46164 18 38007 46165 46167
subst 46157 46158 31 46163 46168
= 1 46156
+ 30218 1
= 46171 38693
spec 32151 5 32152
spec 46172 1 46173
subst 46170 19 20 46174 46167
subst 46155 19 31 46169 46175
gen 46176
gen 46177
gen 46178
mp 35 46153 46179
intro 46180
+ 17 13
+ 135 17
= 1 46183
spec 32151 1 32152
spec 37962 5 46185
refl 26
law 46187
subst 46184 26 46182 46186 46188
= 46154 113
refl 20
law 46191
subst 46190 8 13 38239 46192
subst 46155 46182 26 46189 46193
subst 46157 20 26 46194 46174
gen 46195
gen 46196
gen 46197
mp 30 46181 46198
intro 46199
+ 18 193
+ 17 44934
= 46201 46202
imp 21 46203
all 46204
+ 8 0
+ 5 22592
= 46206 46207
ind 21
+ 18 0
= 46210 1
= 18 25
= 1 27844
refl 22592
law 46214
subst 46213 22592 1 28076 46215
refl 8
law 46217
subst 46212 1 22592 46216 46218
add0 8
law 46220
subst 46211 8 46207 46219 46221
mp 46208 46209 46222
+ 30218 6
= 46224 1
s 19
s 46156
= 46227 1
s 20
s 46154
= 46230 1
+ 17 9
+ 112 45848
= 46233 113
= 1 44946
subst 46235 44934 9 45895 44962
refl 46232
law 46237
subst 46234 9 44934 46236 46238
= 1 46233
addS 17 8
law 46241
subst 46240 46232 46229 46242 46238
subst 46231 46232 46202 46239 46243
= 46227 193
refl 46226
law 46246
subst 46245 19 20 3917 46247
subst 46228 46229 46202 46244 46248
addS 18 1
law 46250
subst 46225 46226 46202 46249 46251
intro 46252
gen 46253
mp 46205 46223 46254
gen 46255
gen 46256
mp 24 46200 46257
intro 46258
= 44934 40448
imp 14 46260
all 46261
= 22592 2
ind 14
+ 0 5
= 1 46265
refl 2
law 46267
subst 46266 2 1 30527 46268
subst 45667 1 2 46269 28076
mp 46263 46264 46270
= 45848 1
s 13
= 1 40451
spec 11 1 3917
spec 10 5 46275
subst 46274 40448 46273 46276 40481
= 45848 193
refl 9
law 46279
subst 46278 8 13 3917 46280
subst 46272 46273 40448 46277 46281
subst 44947 9 40448 46282 45895
intro 46283
gen 46284
mp 46262 46271 46285
gen 46286
mp 16 46259 46287
intro 46288
+ 6 193
s 44934
= 46290 46291
imp 10 46292
all 46293
+ 193 0
= 46295 28073
ind 10
+ 6 0
= 46298 1
subst 44888 1 22592 46216 44910
add0 193
law 46301
subst 46299 193 28073 46300 46302
mp 46296 46297 46303
+ 168 6
= 46305 1
s 7
s 40454
= 46308 1
s 9
s 45848
= 46311 193
refl 46310
law 46313
subst 46312 9 44934 46236 46314
= 46308 193
refl 46307
law 46317
subst 46316 7 9 3917 46318
subst 46309 46310 46291 46315 46319
addS 6 1
law 46321
subst 46306 46307 46291 46320 46322
intro 46323
gen 46324
mp 46294 46304 46325
gen 46326
mp 12 46289 46327
intro 46328
+ 0 193
= 46330 193
imp 3 46331
all 46332
= 24958 0
ind 3
mp 46334 46335 24960
+ 0 6
= 46337 1
s 2
s 46265
= 46340 193
refl 46339
law 46342
subst 46341 2 1 3917 46343
addS 0 1
law 46345
subst 46338 46339 193 46344 46346
intro 46347
gen 46348
mp 46333 46336 46349
mp 4 46329 46350"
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
noncomputable def part20 := take Peanis.Theory.pa part19.rest 1
theorem result20 : part20.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part20.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part19.rest 1 result20 bodyOk)))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n9) + n15) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n10 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n10) + n15) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n11 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n11) + n15) = n3) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) → (((((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) → ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n9) + n15) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n10 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n10) + n15) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n11 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n11) + n15) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) → (((((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) → ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n9) + n15) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n10 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n10) + n15) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n11 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n11) + n15) = n5) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) → (((((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) → ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n8 = 0) → (n9 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n9) + n15) = n3) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n10 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n10) + n15) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n8 = 0) → (n11 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n8) → False)) → False) → ((((n8 * n11) + n15) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n15 : Nat, (((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) → (((((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) → ((((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) → ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (((n6 = 0) → False) → ((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → False) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n2) → False)) → False) → False) → False))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n9) + n15) = n0))))) → ((((n8 = 0) → (n10 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n10) + n15) = n1))))) → ((((n8 = 0) → (n11 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n11) + n15) = n3))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11))))) → (((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) ∧ (((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) ∧ (((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))))))))))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n9) + n15) = n1))))) → ((((n8 = 0) → (n10 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n10) + n15) = n2))))) → ((((n8 = 0) → (n11 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n11) + n15) = n4))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11))))) → (((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) ∧ (((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) ∧ (((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))))))))))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n9) + n15) = n2))))) → ((((n8 = 0) → (n10 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n10) + n15) = n0))))) → ((((n8 = 0) → (n11 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n11) + n15) = n5))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11))))) → (((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) ∧ (((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) ∧ (((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))))))))))))))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * (Nat.succ (Nat.succ 0)))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n8)))))))) → ((((n8 = 0) → (n9 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n9) + n15) = n3))))) → ((((n8 = 0) → (n10 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n10) + n15) = n2))))) → ((((n8 = 0) → (n11 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n8)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n8)) ∧ (((n8 * n11) + n15) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n12) = n9))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ (Nat.succ 0)))) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n15 : Nat, ((((Nat.succ (Nat.succ 0)) * n15) + n14) = n11))))) → (((n9 = 0) → (n14 = ((Nat.succ 0) * n13))) ∧ (((n10 = 0) → (n14 = ((Nat.succ 0) * n12))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = 0) → (n14 = 0))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = 0) → ((n13 = (Nat.succ 0)) → (n14 = (Nat.succ 0)))))) ∧ ((((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = 0) → (n14 = (Nat.succ 0)))))) ∧ (((n9 = 0) → False) → (((n10 = 0) → False) → ((n12 = (Nat.succ 0)) → ((n13 = (Nat.succ 0)) → (n14 = 0))))))))))))))))))))))))) → (((n6 = 0) → False) → (((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) → False) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → False) → (((∃ n7 : Nat, (((Nat.succ n3) + n7) = n2)) → False) → False))))))))))))))) :=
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
