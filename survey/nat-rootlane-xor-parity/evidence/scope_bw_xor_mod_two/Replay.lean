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
v n13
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
= 137 25
imp 138 9
imp 119 139
imp 140 9
imp 141 9
all 142
imp 143 9
imp 114 144
imp 145 9
imp 135 146
imp 147 9
= 32 0
imp 105 149
* 110 39
+ 151 3
v n11
= 152 153
imp 154 9
imp 119 155
imp 156 9
imp 157 9
all 158
imp 159 9
imp 114 160
imp 161 9
imp 150 162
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
imp 148 274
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
= 5 13
imp 165 286
= 197 32
imp 288 9
all 289
imp 290 9
imp 291 9
imp 196 292
imp 293 9
imp 171 294
imp 295 9
imp 287 296
imp 297 9
+ 39 32
= 3 299
imp 165 300
+ 106 39
= 215 302
imp 303 9
all 304
imp 305 9
imp 306 9
imp 214 307
imp 308 9
imp 171 309
imp 310 9
imp 301 311
imp 312 9
= 5 3
imp 313 314
imp 298 315
imp 285 316
all 317
all 318
all 319
all 320
all 321"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
+ 51 1
= 215 5
imp 216 83
all 217
imp 218 83
imp 219 196
all 220
= 215 6
imp 222 83
all 223
imp 224 83
all 225
s 111
= 7 227
imp 228 83
all 229
imp 230 83
* 227 1
+ 232 5
= 233 17
imp 234 83
all 235
imp 236 83
imp 237 83
imp 231 238
imp 239 83
imp 240 83
all 241
imp 242 83
all 243
all 244
= 7 111
imp 246 83
all 247
imp 248 83
+ 69 1
= 250 111
imp 251 83
imp 249 252
imp 253 83
imp 254 83
all 255
imp 256 83
imp 257 83
all 258
imp 259 83
imp 219 260
all 261
all 262
= 17 0
= 1 111
imp 264 265
= 215 111
imp 267 83
all 268
imp 269 83
* 111 1
+ 271 5
= 272 126
imp 273 83
all 274
imp 275 83
imp 276 83
imp 249 277
imp 278 83
imp 270 279
imp 280 83
imp 266 281
imp 282 83
imp 254 283
all 284
all 285
all 286
all 287
= 5 0
= 1 17
imp 289 290
= 215 17
imp 292 83
all 293
imp 294 83
= 7 17
imp 296 83
all 297
imp 298 83
+ 70 5
= 300 111
imp 301 83
all 302
imp 303 83
imp 304 83
imp 299 305
imp 306 83
imp 295 307
imp 308 83
imp 291 309
imp 310 83
imp 311 83
all 312
imp 313 83
all 314
all 315
imp 172 107
all 317
all 318
imp 199 299
all 320
all 321
s 126
+ 323 1
v n5
s 325
= 324 326
imp 327 83
all 328
imp 329 83
* 323 5
+ 331 111
= 332 325
* 323 1
+ 334 17
= 335 325
imp 336 203
imp 333 337
imp 330 338
all 339
all 340
all 341
all 342
all 343
all 344
+ 227 1
= 346 325
imp 347 83
all 348
imp 349 83
* 126 111
+ 351 17
= 352 325
imp 353 83
imp 350 354
imp 355 83
= 7 325
imp 357 83
all 358
imp 359 83
* 126 5
+ 361 1
= 362 325
imp 363 83
imp 360 364
imp 365 83
= 111 5
= 17 1
imp 368 83
imp 367 369
imp 370 83
imp 366 371
imp 356 372
all 373
all 374
all 375
all 376
all 377
all 378
= 5 111
imp 264 380
= 168 111
imp 382 83
all 383
imp 384 83
+ 271 17
= 386 126
imp 387 83
all 388
imp 389 83
imp 390 83
imp 385 391
imp 392 83
imp 270 393
imp 394 83
imp 381 395
imp 396 83
imp 283 103
imp 397 398
all 399
all 400
all 401
all 402
imp 289 190
= 300 0
imp 405 83
all 406
imp 407 83
imp 408 83
imp 299 409
imp 410 83
imp 295 411
imp 412 83
imp 404 413
imp 414 83
imp 415 190
all 416
all 417
v n8
= 419 0
s 51
= 421 0
= 17 126
imp 422 423
= 215 421
imp 425 83
all 426
imp 427 83
= 346 421
imp 429 83
all 430
imp 431 83
* 421 1
+ 433 111
= 434 325
imp 435 83
all 436
imp 437 83
imp 438 83
imp 432 439
imp 440 83
imp 428 441
imp 442 83
imp 424 443
imp 444 83
imp 422 380
= 168 421
imp 447 83
all 448
imp 449 83
+ 433 17
= 451 126
imp 452 83
all 453
imp 454 83
imp 455 83
imp 450 456
imp 457 83
imp 428 458
imp 459 83
imp 446 460
imp 461 83
= 126 0
v n7
* 464 5
= 1 465
imp 463 466
= 111 0
v n6
* 469 17
= 1 470
imp 468 471
imp 463 83
imp 468 83
= 1 419
imp 289 475
imp 264 476
imp 474 477
imp 473 478
= 5 51
= 1 464
imp 480 481
imp 264 482
imp 474 483
imp 473 484
= 17 51
= 1 469
imp 289 487
imp 486 488
imp 474 489
imp 473 490
= 1 325
imp 480 492
imp 486 493
imp 474 494
imp 473 495
imp 496 83
imp 491 497
imp 498 83
imp 499 83
imp 485 500
imp 501 83
imp 502 83
imp 479 503
imp 504 83
imp 505 83
imp 472 506
imp 507 83
imp 508 83
imp 467 509
imp 510 83
imp 494 83
imp 489 512
imp 513 83
imp 514 83
imp 483 515
imp 516 83
imp 517 83
imp 477 518
imp 519 83
imp 511 520
imp 462 521
imp 445 522
imp 420 523
all 524
all 525
all 526
all 527
all 528
all 529
all 530
all 531
all 532
+ 421 1
* 51 5
s 535
= 534 536
imp 537 83
all 538
imp 539 83
* 1 536
+ 541 51
= 17 542
imp 543 83
all 544
imp 545 83
imp 546 83
imp 540 547
imp 548 83
= 168 0
imp 550 83
all 551
imp 552 83
* 167 111
s 554
= 7 555
imp 556 83
all 557
imp 558 83
* 1 555
+ 560 5
= 126 561
imp 562 83
all 563
imp 564 83
imp 565 83
imp 559 566
imp 567 83
* 5 325
s 569
+ 570 1
s 167
* 572 111
s 573
= 571 574
imp 575 83
all 576
imp 577 83
* 1 574
+ 579 569
= 126 580
imp 581 83
all 582
imp 583 83
imp 584 83
imp 578 585
imp 586 83
imp 568 587
imp 553 588
all 589
all 590
imp 549 83
imp 591 592
imp 593 83
imp 594 83
imp 549 595
imp 596 83
imp 597 83
all 598
imp 599 83
imp 600 83
all 601
imp 602 83
all 603
imp 264 289
= 7 126
imp 606 83
all 607
imp 608 83
* 111 17
+ 610 1
= 611 126
imp 612 83
imp 609 613
imp 614 83
imp 615 83
all 616
imp 617 83
imp 270 618
imp 619 83
imp 605 620
imp 621 83
imp 254 622
all 623
all 624
all 625
all 626
= 25 69
imp 628 83
all 629
imp 630 83
imp 219 631
all 632
all 633
= 70 5
imp 635 83
all 636
imp 637 83
imp 191 107
imp 638 639
all 640
all 641
= 8 0
imp 643 83
all 644
imp 645 83
imp 646 190
all 647
= 271 17
imp 649 83
all 650
imp 651 83
= 271 18
imp 653 83
all 654
imp 655 83
= 271 5
imp 657 83
all 658
imp 659 83
imp 656 660
imp 652 661
all 662
all 663
all 664
imp 656 652
imp 660 666
all 667
all 668
all 669
+ 17 147
+ 0 271
= 671 672
imp 673 83
all 674
imp 675 83
imp 676 83
all 677
imp 678 83
imp 679 638
all 680
all 681
+ 17 126
* 325 5
+ 683 684
+ 17 111
* 325 1
+ 686 687
= 685 688
imp 689 83
all 690
imp 691 83
imp 692 83
all 693
imp 694 83
+ 126 684
+ 111 687
= 696 697
imp 698 83
all 699
imp 700 83
imp 701 83
all 702
imp 703 83
imp 695 704
all 705
all 706
all 707
all 708
+ 111 361
* 126 1
+ 17 711
= 710 712
imp 713 83
all 714
imp 715 83
imp 716 83
all 717
imp 718 83
+ 17 361
+ 111 711
= 720 721
imp 722 83
all 723
imp 724 83
imp 725 83
all 726
imp 727 83
imp 719 728
all 729
all 730
all 731
imp 704 695
all 733
all 734
all 735
all 736
imp 638 679
all 738
all 739
+ 111 17
+ 741 711
= 710 742
imp 743 83
all 744
imp 745 83
imp 746 83
all 747
imp 748 83
imp 749 660
imp 660 749
imp 751 83
imp 750 752
imp 753 83
all 754
all 755
all 756
+ 686 1
= 758 5
imp 759 83
all 760
imp 761 83
imp 185 762
imp 719 763
all 764
all 765
all 766
+ 5 111
= 168 768
imp 769 83
all 770
imp 771 83
imp 772 107
imp 719 773
all 774
all 775
all 776
imp 249 103
imp 385 778
imp 719 779
all 780
all 781
all 782
+ 111 684
+ 17 687
= 784 785
imp 786 83
all 787
imp 788 83
imp 789 83
all 790
imp 791 83
= 696 785
imp 793 83
all 794
imp 795 83
imp 796 83
all 797
imp 798 83
imp 792 799
imp 704 800
all 801
all 802
all 803
all 804
imp 295 257
imp 806 83
imp 404 807
imp 808 83
imp 809 83
all 810
imp 811 83
all 812
all 813
imp 283 254
imp 622 815
imp 270 816
all 817
all 818
all 819
all 820
imp 283 251
imp 622 822
all 823
all 824
all 825
all 826
+ 126 271
= 671 828
imp 829 83
all 830
imp 831 83
imp 832 83
all 833
imp 834 83
imp 311 835
all 836
all 837
all 838
+ 17 271
= 671 840
imp 841 83
all 842
imp 843 83
imp 844 83
all 845
imp 846 83
all 847
all 848
* 0 5
+ 111 850
+ 17 48
= 851 852
imp 853 83
all 854
imp 855 83
imp 856 83
all 857
imp 858 83
imp 859 103
imp 103 859
imp 861 83
imp 860 862
imp 863 83
all 864
all 865
imp 463 380
= 215 325
imp 868 83
all 869
imp 870 83
= 168 325
imp 872 83
all 873
imp 874 83
+ 687 17
= 876 126
imp 877 83
all 878
imp 879 83
imp 880 83
imp 875 881
imp 882 83
imp 871 883
imp 884 83
imp 867 885
imp 886 83
imp 463 290
+ 687 5
= 889 111
imp 890 83
all 891
imp 892 83
imp 893 83
imp 360 894
imp 895 83
imp 871 896
imp 897 83
imp 888 898
imp 899 83
* 469 5
+ 325 901
* 469 1
+ 126 903
= 902 904
imp 905 83
all 906
imp 907 83
imp 908 83
all 909
imp 910 83
imp 911 103
imp 103 911
imp 913 83
imp 912 914
imp 915 83
imp 900 916
imp 887 917
all 918
all 919
all 920
all 921
all 922
+ 132 684
+ 741 687
= 924 925
imp 926 83
all 927
imp 928 83
imp 929 83
all 930
imp 931 83
imp 704 932
all 933
all 934
all 935
all 936
+ 111 901
+ 17 903
= 938 939
imp 940 83
all 941
imp 942 83
imp 943 83
all 944
imp 945 83
+ 325 111
+ 947 901
+ 132 903
= 948 949
imp 950 83
all 951
imp 952 83
imp 953 83
all 954
imp 955 83
imp 946 956
imp 911 957
all 958
all 959
all 960
all 961
all 962
+ 325 126
= 111 964
imp 422 965
= 324 421
imp 967 83
all 968
imp 969 83
+ 433 126
+ 469 325
= 971 972
imp 973 83
all 974
imp 975 83
imp 976 83
imp 970 977
imp 978 83
imp 428 979
imp 980 83
imp 966 981
imp 982 83
= 17 325
imp 422 984
= 434 469
imp 986 83
all 987
imp 988 83
imp 989 83
imp 432 990
imp 991 83
imp 428 992
imp 993 83
imp 985 994
imp 995 83
= 5 126
imp 422 997
= 451 325
imp 999 83
all 1000
imp 1001 83
imp 1002 83
imp 450 1003
imp 1004 83
imp 428 1005
imp 1006 83
imp 998 1007
imp 1008 83
= 1 18
imp 422 1010
= 7 421
imp 1012 83
all 1013
imp 1014 83
+ 433 5
= 1016 741
imp 1017 83
all 1018
imp 1019 83
imp 1020 83
imp 1015 1021
imp 1022 83
imp 428 1023
imp 1024 83
imp 1011 1025
imp 1026 83
= 111 1
imp 1027 1028
imp 1009 1029
imp 996 1030
imp 983 1031
all 1032
all 1033
all 1034
all 1035
all 1036
all 1037
imp 422 492
= 1016 469
imp 1040 83
all 1041
imp 1042 83
imp 1043 83
imp 1015 1044
imp 1045 83
imp 428 1046
imp 1047 83
imp 1039 1048
imp 1049 83
imp 1050 83
all 1051
= 300 464
imp 1053 83
all 1054
imp 1055 83
imp 1056 83
imp 299 1057
imp 1058 83
imp 295 1059
imp 1060 83
imp 488 1061
imp 1062 83
imp 1063 83
all 1064
imp 1065 83
hyp
spec 315 126 1067
spec 1066 421 1068
= 111 17
imp 1027 83
all 1071
= 1 741
imp 289 1073
+ 126 111
= 300 1075
imp 1076 83
all 1077
imp 1078 83
imp 1079 83
imp 299 1080
imp 1081 83
imp 295 1082
imp 1083 83
imp 1074 1084
imp 1085 83
imp 1086 83
all 1087
imp 1088 83
spec 315 8 1067
spec 1089 421 1090
= 126 111
imp 264 83
imp 289 83
= 325 1
= 0 1
= 1 126
= 5 469
imp 422 1098
= 451 464
imp 1100 83
all 1101
imp 1102 83
imp 1103 83
imp 450 1104
imp 1105 83
imp 428 1106
imp 1107 83
imp 1099 1108
imp 1109 83
= 17 464
imp 422 1111
= 434 419
imp 1113 83
all 1114
imp 1115 83
imp 1116 83
imp 432 1117
imp 1118 83
imp 428 1119
imp 1120 83
imp 1112 1121
imp 1122 83
+ 464 469
= 111 1124
imp 422 1125
+ 419 464
= 971 1127
imp 1128 83
all 1129
imp 1130 83
imp 1131 83
imp 970 1132
imp 1133 83
imp 428 1134
imp 1135 83
imp 1126 1136
imp 1137 83
= 126 1127
imp 422 1139
+ 326 1
= 1141 421
imp 1142 83
all 1143
imp 1144 83
+ 433 325
v n9
+ 1147 419
= 1146 1148
imp 1149 83
all 1150
imp 1151 83
imp 1152 83
imp 1145 1153
imp 1154 83
imp 428 1155
imp 1156 83
imp 1140 1157
imp 1158 83
= 111 419
imp 422 1160
= 971 1147
imp 1162 83
all 1163
imp 1164 83
imp 1165 83
imp 970 1166
imp 1167 83
imp 428 1168
imp 1169 83
imp 1161 1170
imp 1171 83
imp 422 1073
= 1016 1075
imp 1174 83
all 1175
imp 1176 83
imp 1177 83
imp 1015 1178
imp 1179 83
imp 428 1180
imp 1181 83
imp 1173 1182
imp 1183 83
= 126 1
imp 1184 1185
imp 1123 1186
imp 1172 1187
imp 1159 1188
= 325 1148
imp 422 1190
s 469
+ 1192 1
= 1193 421
imp 1194 83
all 1195
imp 1196 83
+ 433 469
v n10
+ 1199 1147
= 1198 1200
imp 1201 83
all 1202
imp 1203 83
imp 1204 83
imp 1197 1205
imp 1206 83
imp 428 1207
imp 1208 83
imp 1191 1209
imp 1210 83
= 126 1147
imp 422 1212
= 1146 1199
imp 1214 83
all 1215
imp 1216 83
imp 1217 83
imp 1145 1218
imp 1219 83
imp 428 1220
imp 1221 83
imp 1213 1222
imp 1223 83
= 5 419
imp 422 1225
= 451 1147
imp 1227 83
all 1228
imp 1229 83
imp 1230 83
imp 450 1231
imp 1232 83
imp 428 1233
imp 1234 83
imp 1226 1235
imp 1236 83
+ 126 5
= 1 1238
imp 422 1239
+ 325 17
= 1016 1241
imp 1242 83
all 1243
imp 1244 83
imp 1245 83
imp 1015 1246
imp 1247 83
imp 428 1248
imp 1249 83
imp 1240 1250
imp 1251 83
imp 1252 1095
imp 1237 1253
imp 1224 1254
imp 1211 1255
all 1256
= 469 1200
imp 422 1258
s 464
+ 1260 1
= 1261 421
imp 1262 83
all 1263
imp 1264 83
+ 433 464
v n11
+ 1267 1199
= 1266 1268
imp 1269 83
all 1270
imp 1271 83
imp 1272 83
imp 1265 1273
imp 1274 83
imp 428 1275
imp 1276 83
imp 1259 1277
imp 1278 83
= 17 1199
imp 422 1280
= 434 1267
imp 1282 83
all 1283
imp 1284 83
imp 1285 83
imp 432 1286
imp 1287 83
imp 428 1288
imp 1289 83
imp 1281 1290
imp 1291 83
= 5 1147
imp 422 1293
= 451 1199
imp 1295 83
all 1296
imp 1297 83
imp 1298 83
imp 450 1299
imp 1300 83
imp 428 1301
imp 1302 83
imp 1294 1303
imp 1304 83
= 469 1
imp 1027 1306
imp 1305 1307
imp 1292 1308
imp 1279 1309
all 1310
all 1311
= 111 1268
imp 422 1313
v n12
+ 1315 1267
= 971 1316
imp 1317 83
all 1318
imp 1319 83
imp 1320 83
imp 970 1321
imp 1322 83
imp 428 1323
imp 1324 83
imp 1314 1325
imp 1326 83
= 17 1267
imp 422 1328
= 434 1315
imp 1330 83
all 1331
imp 1332 83
imp 1333 83
imp 432 1334
imp 1335 83
imp 428 1336
imp 1337 83
imp 1329 1338
imp 1339 83
= 5 1199
imp 422 1341
= 451 1267
imp 1343 83
all 1344
imp 1345 83
imp 1346 83
imp 450 1347
imp 1348 83
imp 428 1349
imp 1350 83
imp 1342 1351
imp 1352 83
imp 1353 1029
imp 1340 1354
imp 1327 1355
all 1356
all 1357
all 1358
+ 1315 126
= 111 1360
imp 422 1361
v n13
+ 1363 325
= 971 1364
imp 1365 83
all 1366
imp 1367 83
imp 1368 83
imp 970 1369
imp 1370 83
imp 428 1371
imp 1372 83
imp 1362 1373
imp 1374 83
= 17 1315
imp 422 1376
= 434 1363
imp 1378 83
all 1379
imp 1380 83
imp 1381 83
imp 432 1382
imp 1383 83
imp 428 1384
imp 1385 83
imp 1377 1386
imp 1387 83
imp 1388 1030
imp 1375 1389
all 1390
all 1391
all 1392
all 1393
spec 1037 464 1067
spec 1394 469 1395
spec 1359 111 1396
spec 1312 17 1397
spec 1257 5 1398
spec 1189 1 1399
mp 1138 1400 1067
mp 1123 1401 1067
mp 1110 1402 1067
mp 1027 1403 1067
refl 111
law 1405
subst 1097 111 1 1404 1406
= 1 5
= 0 421
imp 422 1409
+ 433 0
= 1411 421
imp 1412 83
all 1413
imp 1414 83
imp 1415 83
imp 428 1416
imp 1417 83
imp 428 1418
imp 1419 83
imp 1410 1420
imp 1421 83
= 1 421
imp 422 1423
= 1016 421
imp 1425 83
all 1426
imp 1427 83
imp 1428 83
imp 1015 1429
imp 1430 83
imp 428 1431
imp 1432 83
imp 1424 1433
imp 1434 83
= 5 421
imp 422 1436
= 451 421
imp 1438 83
all 1439
imp 1440 83
imp 1441 83
imp 450 1442
imp 1443 83
imp 428 1444
imp 1445 83
imp 1437 1446
imp 1447 83
imp 1435 103
imp 1448 1449
all 1450
imp 264 1436
= 386 421
imp 1453 83
all 1454
imp 1455 83
imp 1456 83
imp 385 1457
imp 1458 83
imp 270 1459
imp 1460 83
imp 1452 1461
imp 1462 83
imp 264 1423
= 272 421
imp 1465 83
all 1466
imp 1467 83
imp 1468 83
imp 249 1469
imp 1470 83
imp 270 1471
imp 1472 83
imp 1464 1473
imp 1474 83
imp 1475 103
imp 1463 1476
all 1477
all 1478
spec 402 421 1067
spec 1479 421 1480
spec 1451 1 1481
spec 1450 0 1482
imp 422 103
= 451 5
imp 1485 83
all 1486
imp 1487 83
imp 1488 83
imp 450 1489
imp 1490 83
imp 428 1491
imp 1492 83
imp 1484 1493
imp 1494 83
= 42 421
refl 17
law 1497
subst 265 17 51 1067 1498
refl 5
law 1500
subst 290 5 51 1067 1501
+ 51 51
= 1 1503
= 1503 1
+ 51 0
s 1506
= 1507 192
add0 51
law 1509
refl 1507
law 1511
subst 1508 1506 51 1510 1512
addS 51 0
law 1514
subst 1505 1507 421 1513 1515
refl 1503
law 1517
subst 1504 1503 421 1516 1518
refl 421
law 1520
subst 1423 421 1503 1519 1521
subst 425 51 5 1502 1522
subst 1496 51 17 1499 1523
subst 1495 18 421 1524 1067
mp 1435 1483 1525
* 421 51
+ 1527 0
= 1528 421
imp 1529 83
imp 428 1530
imp 1531 83
+ 1527 1
= 1533 421
imp 1534 83
imp 1015 1535
imp 1536 83
imp 1537 1435
* 421 5
+ 1539 1
= 1540 421
imp 1541 83
imp 1015 1542
imp 1543 83
imp 1544 1435
all 1545
= 250 421
imp 1547 83
imp 249 1548
imp 1549 83
imp 1550 1475
all 1551
all 1552
spec 287 421 1067
spec 1553 421 1554
spec 1546 51 1555
spec 1538 0 1556
spec 225 51 1067
mp 428 1067 1558
= 1528 1
+ 1503 0
add0 1503
law 1562
+ 1 0
= 1528 1564
= 1527 1
* 1503 51
= 1567 1
* 51 51
+ 1569 1569
= 1570 1
+ 51 1569
= 1572 215
spec 56 51 1067
refl 1572
law 1575
subst 1573 1569 51 1574 1576
+ 1 1569
= 1570 1578
refl 1570
law 1580
subst 1579 1569 51 1574 1581
subst 1571 1572 1503 1577 1582
* 1503 1
+ 55 55
= 1584 1585
+ 51 5
* 1587 1
+ 55 59
= 1588 1589
all 1590
spec 80 51 1067
spec 1591 51 1592
spec 1586 51 1593
subst 1568 1570 1503 1583 1594
= 1527 52
refl 1527
law 1597
subst 1596 421 1503 1519 1598
subst 1566 1567 1503 1595 1599
refl 1528
law 1601
subst 1565 1527 1503 1600 1602
subst 1560 1561 1503 1563 1603
subst 1560 1503 421 1522 1604
mp 1529 1559 1605
intro 1606
mp 1532 1557 1607
mp 1422 1526 1608
refl 1
law 1610
subst 1408 1 0 1609 1611
subst 1096 1 111 1407 1612
= 126 51
imp 289 1614
imp 486 1615
imp 480 463
imp 486 1617
imp 1618 83
imp 1616 1619
imp 480 1614
imp 264 1621
imp 1620 83
imp 1623 83
imp 1622 1624
imp 289 463
imp 264 1626
imp 1625 83
imp 1628 83
imp 1627 1629
= 464 0
= 126 535
imp 1631 1632
= 469 0
* 51 17
= 126 1635
imp 1634 1636
imp 1631 83
imp 1634 83
imp 1639 1627
imp 1638 1640
imp 1639 1622
imp 1638 1642
imp 1639 1616
imp 1638 1644
imp 1639 1618
imp 1638 1646
imp 1647 83
imp 1645 1648
imp 1649 83
imp 1650 83
imp 1643 1651
imp 1652 83
imp 1653 83
imp 1641 1654
imp 1655 83
imp 1656 83
imp 1637 1657
imp 1658 83
imp 1659 83
imp 1633 1660
imp 1661 83
= 0 0
= 1 1635
imp 420 1664
* 51 111
= 1 1666
imp 1631 1667
imp 420 83
imp 264 190
imp 468 1670
imp 1638 1671
imp 1669 1672
= 1 51
imp 486 1674
imp 468 1675
imp 1638 1676
imp 1669 1677
= 111 51
imp 264 1674
imp 1679 1680
imp 1638 1681
imp 1669 1682
imp 486 190
imp 1679 1684
imp 1638 1685
imp 1669 1686
imp 1687 83
imp 1683 1688
imp 1689 83
imp 1690 83
imp 1678 1691
imp 1692 83
imp 1693 83
imp 1673 1694
imp 1695 83
imp 1696 83
imp 1668 1697
imp 1698 83
imp 1699 83
imp 1665 1700
imp 1701 83
imp 1685 83
imp 1681 1703
imp 1704 83
imp 1705 83
imp 1676 1706
imp 1707 83
imp 1708 83
imp 1671 1709
imp 1710 83
imp 1702 1711
imp 1123 1712
imp 1172 1713
imp 1663 1714
= 1147 0
= 1 535
imp 1716 1717
* 51 126
= 1 1719
imp 420 1720
imp 1716 83
imp 463 404
imp 1669 1723
imp 1722 1724
imp 480 1674
imp 463 1726
imp 1669 1727
imp 1722 1728
imp 289 1674
imp 1614 1730
imp 1669 1731
imp 1722 1732
imp 480 190
imp 1614 1734
imp 1669 1735
imp 1722 1736
imp 1737 83
imp 1733 1738
imp 1739 83
imp 1740 83
imp 1729 1741
imp 1742 83
imp 1743 83
imp 1725 1744
imp 1745 83
imp 1746 83
imp 1721 1747
imp 1748 83
imp 1749 83
imp 1718 1750
imp 1751 83
imp 1735 83
imp 1731 1753
imp 1754 83
imp 1755 83
imp 1727 1756
imp 1757 83
imp 1758 83
imp 1723 1759
imp 1760 83
imp 1752 1761
imp 1237 1762
imp 1224 1763
imp 1663 1764
all 1765
= 1199 0
imp 1767 1717
imp 1716 1664
imp 1767 83
imp 264 404
imp 1722 1771
imp 1770 1772
imp 264 1726
imp 1722 1774
imp 1770 1775
imp 486 1730
imp 1722 1777
imp 1770 1778
imp 486 1734
imp 1722 1780
imp 1770 1781
imp 1782 83
imp 1779 1783
imp 1784 83
imp 1785 83
imp 1776 1786
imp 1787 83
imp 1788 83
imp 1773 1789
imp 1790 83
imp 1791 83
imp 1769 1792
imp 1793 83
imp 1794 83
imp 1768 1795
imp 1796 83
imp 1780 83
imp 1777 1798
imp 1799 83
imp 1800 83
imp 1774 1801
imp 1802 83
imp 1803 83
imp 1771 1804
imp 1805 83
imp 1797 1806
imp 1305 1807
imp 1292 1808
imp 1663 1809
all 1810
all 1811
= 1267 0
imp 1813 1717
imp 468 1664
imp 1813 83
imp 474 1771
imp 1816 1817
imp 474 1774
imp 1816 1819
imp 474 1777
imp 1816 1821
imp 474 1780
imp 1816 1823
imp 1824 83
imp 1822 1825
imp 1826 83
imp 1827 83
imp 1820 1828
imp 1829 83
imp 1830 83
imp 1818 1831
imp 1832 83
imp 1833 83
imp 1815 1834
imp 1835 83
imp 1836 83
imp 1814 1837
imp 1838 83
imp 1839 1806
imp 462 1840
imp 1340 1841
imp 1663 1842
all 1843
all 1844
all 1845
imp 463 1717
imp 473 1817
imp 473 1819
imp 473 1821
imp 473 1823
imp 1851 83
imp 1850 1852
imp 1853 83
imp 1854 83
imp 1849 1855
imp 1856 83
imp 1857 83
imp 1848 1858
imp 1859 83
imp 1860 83
imp 1815 1861
imp 1862 83
imp 1863 83
imp 1847 1864
imp 1865 83
imp 1866 1806
imp 462 1867
imp 445 1868
imp 1663 1869
all 1870
all 1871
all 1872
all 1873
imp 1850 497
imp 1875 83
imp 1876 83
imp 1849 1877
imp 1878 83
imp 1879 83
imp 1848 1880
imp 1881 83
imp 1882 83
imp 1815 1883
imp 1884 83
imp 1885 83
imp 1847 1886
imp 1887 83
imp 1777 512
imp 1889 83
imp 1890 83
imp 1774 1891
imp 1892 83
imp 1893 83
imp 1771 1894
imp 1895 83
imp 1888 1896
imp 462 1897
imp 445 1898
imp 1663 1899
all 1900
all 1901
all 1902
all 1903
all 1904
imp 1849 500
imp 1906 83
imp 1907 83
imp 1848 1908
imp 1909 83
imp 1910 83
imp 472 1911
imp 1912 83
imp 1913 83
imp 1847 1914
imp 1915 83
imp 1774 515
imp 1917 83
imp 1918 83
imp 1771 1919
imp 1920 83
imp 1916 1921
imp 462 1922
imp 445 1923
imp 1663 1924
all 1925
all 1926
all 1927
all 1928
all 1929
all 1930
imp 1848 503
imp 1932 83
imp 1933 83
imp 472 1934
imp 1935 83
imp 1936 83
imp 467 1937
imp 1938 83
imp 1771 518
imp 1940 83
imp 1939 1941
imp 462 1942
imp 445 1943
imp 1663 1944
all 1945
all 1946
all 1947
all 1948
all 1949
all 1950
all 1951
spec 532 0 1067
spec 1952 51 1953
spec 1931 51 1954
spec 1905 0 1955
spec 1874 464 1956
spec 1846 469 1957
spec 1812 17 1958
spec 1766 5 1959
spec 1715 126 1960
refl 0
law 1962
mp 1663 1961 1963
mp 1123 1964 1067
mp 1110 1965 1067
= 126 325
imp 422 1967
= 1146 469
imp 1969 83
all 1970
imp 1971 83
imp 1972 83
imp 1145 1973
imp 1974 83
imp 428 1975
imp 1976 83
imp 1968 1977
imp 1978 83
= 51 0
= 325 0
imp 1980 1981
= 215 51
imp 1983 83
all 1984
imp 1985 83
= 7 51
imp 1987 83
all 1988
imp 1989 83
* 51 469
+ 1991 1
= 1992 469
imp 1993 83
imp 1990 1994
imp 1995 83
imp 1996 83
all 1997
imp 1998 83
imp 1986 1999
imp 2000 83
imp 1982 2001
imp 2002 83
imp 1980 1634
* 51 464
+ 2005 1
= 2006 464
imp 2007 83
imp 1990 2008
imp 2009 83
imp 2010 83
all 2011
imp 2012 83
imp 1986 2013
imp 2014 83
imp 2004 2015
imp 2016 83
imp 1980 1631
* 51 419
+ 2019 1
= 2020 419
imp 2021 83
imp 1990 2022
imp 2023 83
imp 2024 83
all 2025
imp 2026 83
imp 1986 2027
imp 2028 83
imp 2018 2029
imp 2030 83
* 5 421
s 2032
+ 2033 1
= 2034 574
imp 2035 83
all 2036
imp 2037 83
+ 579 2032
= 126 2039
imp 2040 83
all 2041
imp 2042 83
imp 2043 83
imp 2038 2044
imp 2045 83
imp 568 2046
imp 553 2047
all 2048
all 2049
imp 2050 592
imp 2051 83
imp 2052 83
imp 549 2053
imp 2054 83
imp 2055 83
all 2056
imp 2057 83
imp 2058 83
all 2059
imp 2060 83
imp 1980 420
* 51 1147
+ 2063 1
= 2064 1147
imp 2065 83
imp 1990 2066
imp 2067 83
imp 2068 83
all 2069
imp 2070 83
imp 1986 2071
imp 2072 83
imp 2062 2073
imp 2074 83
imp 422 487
= 1016 464
imp 2077 83
all 2078
imp 2079 83
imp 2080 83
imp 1015 2081
imp 2082 83
imp 428 2083
imp 2084 83
imp 2076 2085
imp 2086 83
imp 2087 1702
imp 1123 2088
imp 1172 2089
imp 2017 2090
imp 2031 2091
imp 2075 2092
imp 2061 2093
imp 1980 1716
* 51 1199
+ 2096 1
= 2097 1199
imp 2098 83
imp 1990 2099
imp 2100 83
imp 2101 83
all 2102
imp 2103 83
imp 1986 2104
imp 2105 83
imp 2095 2106
imp 2107 83
imp 422 481
= 1016 419
imp 2110 83
all 2111
imp 2112 83
imp 2113 83
imp 1015 2114
imp 2115 83
imp 428 2116
imp 2117 83
imp 2109 2118
imp 2119 83
imp 2120 1752
imp 1237 2121
imp 1224 2122
imp 2031 2123
imp 2075 2124
imp 2108 2125
imp 2061 2126
all 2127
imp 1980 1767
* 51 1267
+ 2130 1
= 2131 1267
imp 2132 83
imp 1990 2133
imp 2134 83
imp 2135 83
all 2136
imp 2137 83
imp 1986 2138
imp 2139 83
imp 2129 2140
imp 2141 83
imp 422 475
= 1016 1147
imp 2144 83
all 2145
imp 2146 83
imp 2147 83
imp 1015 2148
imp 2149 83
imp 428 2150
imp 2151 83
imp 2143 2152
imp 2153 83
imp 2154 1797
imp 1305 2155
imp 1292 2156
imp 2075 2157
imp 2108 2158
imp 2142 2159
imp 2061 2160
all 2161
all 2162
imp 1980 1813
* 51 1315
+ 2165 1
= 2166 1315
imp 2167 83
imp 1990 2168
imp 2169 83
imp 2170 83
all 2171
imp 2172 83
imp 1986 2173
imp 2174 83
imp 2164 2175
imp 2176 83
imp 1980 468
+ 1719 1
= 2179 1199
imp 2180 83
imp 1990 2181
imp 2182 83
imp 2183 83
all 2184
imp 2185 83
imp 1986 2186
imp 2187 83
imp 2178 2188
imp 2189 83
imp 422 265
= 1016 126
imp 2192 83
all 2193
imp 2194 83
imp 2195 83
imp 1015 2196
imp 2197 83
imp 428 2198
imp 2199 83
imp 2191 2200
imp 2201 83
imp 1767 1664
imp 1770 1771
imp 1816 2204
imp 1770 1774
imp 1816 2206
imp 1770 1777
imp 1816 2208
imp 1770 1780
imp 1816 2210
imp 2211 83
imp 2209 2212
imp 2213 83
imp 2214 83
imp 2207 2215
imp 2216 83
imp 2217 83
imp 2205 2218
imp 2219 83
imp 2220 83
imp 2203 2221
imp 2222 83
imp 2223 83
imp 1814 2224
imp 2225 83
imp 2202 2226
imp 1353 2227
imp 1340 2228
imp 2190 2229
imp 2142 2230
imp 2177 2231
imp 2061 2232
all 2233
all 2234
all 2235
= 1315 0
imp 1980 2237
* 51 1363
+ 2239 1
= 2240 1363
imp 2241 83
imp 1990 2242
imp 2243 83
imp 2244 83
all 2245
imp 2246 83
imp 1986 2247
imp 2248 83
imp 2238 2249
imp 2250 83
imp 1980 463
* 51 325
+ 2253 1
= 2254 1315
imp 2255 83
imp 1990 2256
imp 2257 83
imp 2258 83
all 2259
imp 2260 83
imp 1986 2261
imp 2262 83
imp 2252 2263
imp 2264 83
= 2179 1267
imp 2266 83
imp 1990 2267
imp 2268 83
imp 2269 83
all 2270
imp 2271 83
imp 1986 2272
imp 2273 83
imp 2178 2274
imp 2275 83
imp 2237 1717
imp 463 1664
imp 2237 83
imp 473 1771
imp 2279 2280
imp 473 1774
imp 2279 2282
imp 473 1777
imp 2279 2284
imp 473 1780
imp 2279 2286
imp 2287 83
imp 2285 2288
imp 2289 83
imp 2290 83
imp 2283 2291
imp 2292 83
imp 2293 83
imp 2281 2294
imp 2295 83
imp 2296 83
imp 2278 2297
imp 2298 83
imp 2299 83
imp 2277 2300
imp 2301 83
imp 2202 2302
imp 1009 2303
imp 1388 2304
imp 2276 2305
imp 2265 2306
imp 2251 2307
imp 2061 2308
all 2309
all 2310
all 2311
all 2312
v n14
= 1992 2314
imp 2315 83
imp 1990 2316
imp 2317 83
imp 2318 83
all 2319
imp 2320 83
imp 1986 2321
imp 2322 83
imp 1982 2323
imp 2324 83
= 2254 1363
imp 2326 83
imp 1990 2327
imp 2328 83
imp 2329 83
all 2330
imp 2331 83
imp 1986 2332
imp 2333 83
imp 2252 2334
imp 2335 83
= 2179 1315
imp 2337 83
imp 1990 2338
imp 2339 83
imp 2340 83
all 2341
imp 2342 83
imp 1986 2343
imp 2344 83
imp 2178 2345
imp 2346 83
imp 1981 1717
imp 1981 83
imp 2349 2280
imp 2349 2282
imp 2349 2284
imp 2349 2286
imp 2353 83
imp 2352 2354
imp 2355 83
imp 2356 83
imp 2351 2357
imp 2358 83
imp 2359 83
imp 2350 2360
imp 2361 83
imp 2362 83
imp 2278 2363
imp 2364 83
imp 2365 83
imp 2348 2366
imp 2367 83
imp 2202 2368
imp 1009 2369
imp 996 2370
imp 2347 2371
imp 2336 2372
imp 2325 2373
imp 2061 2374
all 2375
all 2376
all 2377
all 2378
all 2379
s 1147
+ 2381 1
= 2382 536
imp 2383 83
all 2384
imp 2385 83
+ 541 1147
= 17 2387
imp 2388 83
all 2389
imp 2390 83
imp 2391 83
imp 2386 2392
imp 2393 83
imp 2394 83
imp 2050 2395
imp 2396 83
imp 2397 83
imp 549 2398
imp 2399 83
imp 2400 83
all 2401
imp 2402 83
imp 2403 83
all 2404
imp 2405 83
imp 1634 1981
= 215 464
imp 2408 83
all 2409
imp 2410 83
= 7 419
imp 2412 83
all 2413
imp 2414 83
* 464 469
+ 2416 1
v n15
= 2417 2418
imp 2419 83
imp 2415 2420
imp 2421 83
imp 2422 83
all 2423
imp 2424 83
imp 2411 2425
imp 2426 83
imp 2407 2427
imp 2428 83
imp 1634 463
* 464 325
+ 2431 1
= 2432 2314
imp 2433 83
imp 2415 2434
imp 2435 83
imp 2436 83
all 2437
imp 2438 83
imp 2411 2439
imp 2440 83
imp 2430 2441
imp 2442 83
imp 1634 468
* 464 126
+ 2445 1
= 2446 1363
imp 2447 83
imp 2415 2448
imp 2449 83
imp 2450 83
all 2451
imp 2452 83
imp 2411 2453
imp 2454 83
imp 2444 2455
imp 2456 83
imp 2457 2371
imp 2443 2458
imp 2429 2459
imp 2406 2460
all 2461
all 2462
all 2463
all 2464
all 2465
all 2466
= 168 1315
imp 2468 83
all 2469
imp 2470 83
imp 2471 2047
all 2472
all 2473
s 1199
* 2475 5
s 2476
= 2382 2477
imp 2478 83
all 2479
imp 2480 83
* 1 2477
+ 2482 1147
= 17 2483
imp 2484 83
all 2485
imp 2486 83
imp 2487 83
imp 2481 2488
imp 2489 83
imp 2490 83
imp 2474 2491
imp 2492 83
imp 2493 83
imp 549 2494
imp 2495 83
imp 2496 83
all 2497
imp 2498 83
imp 2499 83
all 2500
imp 2501 83
v n16
= 2417 2503
imp 2504 83
imp 2415 2505
imp 2506 83
imp 2507 83
all 2508
imp 2509 83
imp 2411 2510
imp 2511 83
imp 2407 2512
imp 2513 83
= 2432 2418
imp 2515 83
imp 2415 2516
imp 2517 83
imp 2518 83
all 2519
imp 2520 83
imp 2411 2521
imp 2522 83
imp 2430 2523
imp 2524 83
= 2446 2314
imp 2526 83
imp 2415 2527
imp 2528 83
imp 2529 83
all 2530
imp 2531 83
imp 2411 2532
imp 2533 83
imp 2444 2534
imp 2535 83
imp 2536 2371
imp 2525 2537
imp 2514 2538
imp 2502 2539
all 2540
all 2541
all 2542
all 2543
all 2544
all 2545
all 2546
spec 2547 0 1067
spec 2467 51 2548
spec 2380 464 2549
spec 2313 469 2550
spec 2236 325 2551
spec 2163 17 2552
spec 2128 5 2553
spec 2094 126 2554
spec 603 421 1067
mp 2061 2555 2556
+ 2005 0
= 2558 464
imp 2559 83
imp 1986 2560
imp 2561 83
imp 2024 2075
+ 535 1
= 2564 1147
imp 2565 83
imp 1990 2566
imp 2567 83
imp 1980 289
+ 1635 1
= 2570 1199
imp 2571 83
imp 1990 2572
imp 2573 83
imp 2574 83
all 2575
imp 2576 83
imp 1986 2577
imp 2578 83
imp 2569 2579
imp 2580 83
imp 2568 2581
all 2582
= 250 1199
imp 2584 83
imp 249 2585
imp 2586 83
= 611 1267
imp 2588 83
imp 609 2589
imp 2590 83
imp 2591 83
all 2592
imp 2593 83
imp 270 2594
imp 2595 83
imp 605 2596
imp 2597 83
imp 2587 2598
all 2599
all 2600
spec 626 464 1067
spec 2601 51 2602
spec 2583 464 2603
spec 2563 0 2604
spec 225 0 1067
mp 1986 1067 2606
+ 2019 0
= 2608 1
+ 464 0
add0 464
law 2611
= 2608 1564
spec 56 464 1067
refl 2558
law 2615
subst 2613 2005 464 2614 2616
subst 2609 2610 464 2612 2617
mp 2559 2607 2618
intro 2619
mp 2562 2605 2620
mp 2031 2557 2621
+ 1991 0
= 2623 469
imp 2624 83
imp 1986 2625
imp 2626 83
imp 2010 2031
= 2564 419
imp 2629 83
imp 1990 2630
imp 2631 83
= 2570 1147
imp 2633 83
imp 1990 2634
imp 2635 83
imp 2636 83
all 2637
imp 2638 83
imp 1986 2639
imp 2640 83
imp 2569 2641
imp 2642 83
imp 2632 2643
all 2644
= 250 1147
imp 2646 83
imp 249 2647
imp 2648 83
= 611 1199
imp 2650 83
imp 609 2651
imp 2652 83
imp 2653 83
all 2654
imp 2655 83
imp 270 2656
imp 2657 83
imp 605 2658
imp 2659 83
imp 2649 2660
all 2661
all 2662
spec 626 469 1067
spec 2663 51 2664
spec 2645 469 2665
spec 2628 0 2666
= 2558 1
+ 469 0
add0 469
law 2670
= 2558 1564
spec 56 469 1067
refl 2623
law 2674
subst 2672 1991 469 2673 2675
subst 2668 2669 469 2671 2676
mp 2624 2607 2677
intro 2678
mp 2627 2667 2679
mp 2017 2622 2680
+ 2253 0
= 2682 325
imp 2683 83
imp 1986 2684
imp 2685 83
imp 1996 2017
= 2564 464
imp 2688 83
imp 1990 2689
imp 2690 83
= 2570 419
imp 2692 83
imp 1990 2693
imp 2694 83
imp 2695 83
all 2696
imp 2697 83
imp 1986 2698
imp 2699 83
imp 2569 2700
imp 2701 83
imp 2691 2702
all 2703
= 250 419
imp 2705 83
imp 249 2706
imp 2707 83
= 611 1147
imp 2709 83
imp 609 2710
imp 2711 83
imp 2712 83
all 2713
imp 2714 83
imp 270 2715
imp 2716 83
imp 605 2717
imp 2718 83
imp 2708 2719
all 2720
all 2721
spec 626 325 1067
spec 2722 51 2723
spec 2704 325 2724
spec 2687 0 2725
= 2623 1
+ 325 0
add0 325
law 2729
= 2623 1564
spec 56 325 1067
refl 2682
law 2733
subst 2731 2253 325 2732 2734
subst 2727 2728 325 2730 2735
mp 2683 2607 2736
intro 2737
mp 2686 2726 2738
mp 2003 2681 2739
mp 1123 2740 1067
mp 1110 2741 1067
mp 1979 2742 1067
mp 1662 1966 2743
mp 1628 1067 1067
intro 2745
intro 2746
mp 1630 2744 2747
intro 2748
dne 2749
mp 1623 1067 1067
intro 2751
intro 2752
mp 1625 2750 2753
intro 2754
dne 2755
mp 1618 1067 1067
intro 2757
intro 2758
mp 1620 2756 2759
intro 2760
dne 2761
mp 486 2762 1067
mp 480 2763 1067
subst 1095 0 111 1613 2764
intro 2765
= 25 51
imp 2767 83
all 2768
imp 2769 83
= 8 111
imp 2771 83
all 2772
imp 2773 83
imp 2774 368
imp 120 2775
spec 213 5 1067
spec 2776 51 2777
= 346 6
imp 2779 83
all 2780
imp 2781 83
imp 2782 120
spec 318 5 1067
spec 2783 51 2784
mp 1107 1067 1067
intro 2786
intro 2787
mp 1109 1067 2788
intro 2789
dne 2790
mp 428 2791 1558
mp 450 1067 1067
intro 2793
intro 2794
mp 1105 2792 2795
intro 2796
dne 2797
mp 450 2785 2798
mp 2770 2778 2799
= 0 5
imp 2801 83
= 2 17
imp 2803 83
all 2804
imp 2805 83
imp 1096 83
imp 2807 219
imp 96 2808
spec 209 0 1067
spec 2809 5 2810
spec 96 5 1067
mp 2806 2811 2812
subst 190 0 5 1067 1963
mp 289 1067 2814
intro 2815
mp 2802 2813 2816
mp 295 2800 2817
mp 480 2766 2818
mp 1092 1067 2819
intro 2820
= 51 1
= 51 51
imp 422 2823
= 534 421
imp 2825 83
all 2826
imp 2827 83
+ 433 51
= 2829 51
imp 2830 83
all 2831
imp 2832 83
imp 2833 83
imp 2828 2834
imp 2835 83
imp 428 2836
imp 2837 83
imp 2824 2838
imp 2839 83
imp 422 1674
= 1016 51
imp 2842 83
all 2843
imp 2844 83
imp 2845 83
imp 1015 2846
imp 2847 83
imp 428 2848
imp 2849 83
imp 2841 2850
imp 2851 83
imp 422 480
= 451 51
imp 2854 83
all 2855
imp 2856 83
imp 2857 83
imp 450 2858
imp 2859 83
imp 428 2860
imp 2861 83
imp 2853 2862
imp 2863 83
imp 2852 103
imp 2864 2865
all 2866
imp 264 480
= 386 51
imp 2869 83
all 2870
imp 2871 83
imp 2872 83
imp 385 2873
imp 2874 83
imp 270 2875
imp 2876 83
imp 2868 2877
imp 2878 83
= 272 51
imp 2880 83
all 2881
imp 2882 83
imp 2883 83
imp 249 2884
imp 2885 83
imp 270 2886
imp 2887 83
imp 1680 2888
imp 2889 83
imp 2890 103
imp 2879 2891
all 2892
all 2893
spec 402 51 1067
spec 2894 421 2895
spec 2867 1 2896
spec 2866 51 2897
= 42 51
subst 290 5 0 1067 1501
subst 1983 0 5 2900 1510
subst 2899 51 17 1499 2901
subst 1495 18 51 2902 1067
mp 2852 2898 2903
* 421 0
+ 2905 51
= 2906 51
imp 2907 83
imp 2828 2908
imp 2909 83
+ 2905 1
= 2911 51
imp 2912 83
imp 1015 2913
imp 2914 83
imp 2915 2852
= 1540 51
imp 2917 83
imp 1015 2918
imp 2919 83
imp 2920 2852
all 2921
= 250 51
imp 2923 83
imp 249 2924
imp 2925 83
imp 2926 2890
all 2927
all 2928
spec 287 51 1067
spec 2929 421 2930
spec 2922 0 2931
spec 2916 51 2932
spec 91 421 1067
mp 2828 1067 2934
= 2906 1
+ 0 51
spec 3 51 1067
+ 1 51
= 2906 2939
= 2905 1
* 1503 0
mul0 1503
law 2943
* 1 0
= 2905 2945
refl 2905
law 2947
subst 2946 421 1503 1519 2948
subst 2941 2942 0 2944 2949
refl 2906
law 2951
subst 2940 2905 0 2950 2952
subst 2936 2937 51 2938 2953
mp 2907 2935 2954
intro 2955
mp 2910 2933 2956
mp 2840 2904 2957
subst 1408 1 51 2958 1611
subst 2822 1 111 1407 2959
mp 1616 1067 1067
intro 2961
intro 2962
mp 1620 2756 2963
intro 2964
dne 2965
mp 486 2966 1067
mp 289 2967 1067
subst 1095 51 111 2960 2968
mp 1092 1067 2969
intro 2970
mp 1094 2821 2971
intro 2972
dne 2973
intro 2974
= 112 51
imp 2976 83
all 2977
imp 2978 83
= 127 5
imp 2980 83
all 2981
imp 2982 83
= 8 126
imp 2984 83
all 2985
imp 2986 83
imp 2987 1028
imp 2983 2988
spec 213 17 1067
spec 2989 51 2990
= 324 6
imp 2992 83
all 2993
imp 2994 83
imp 2995 2983
spec 318 17 1067
spec 2996 51 2997
mp 1120 1067 1067
intro 2999
intro 3000
mp 1122 1067 3001
intro 3002
dne 3003
mp 428 3004 1558
mp 432 1067 1067
intro 3006
intro 3007
mp 1118 3005 3008
intro 3009
dne 3010
mp 432 2998 3011
mp 2979 2991 3012
= 0 17
imp 3014 83
= 2 111
imp 3016 83
all 3017
imp 3018 83
spec 2809 17 2810
spec 96 17 1067
mp 3019 3020 3021
subst 190 0 17 1067 1963
mp 264 1067 3023
intro 3024
mp 3015 3022 3025
mp 270 3013 3026
mp 486 2975 3027
mp 1092 1067 3028
intro 3029
subst 265 17 0 1067 1498
= 2 51
subst 3032 51 5 1502 2938
subst 2899 0 17 3031 3033
subst 1495 18 51 3034 1067
mp 2852 2898 3035
mp 2840 3036 2957
subst 1408 1 51 3037 1611
subst 2822 1 111 1407 3038
mp 1622 1067 1067
intro 3040
intro 3041
mp 1625 2750 3042
intro 3043
dne 3044
mp 264 3045 1067
mp 480 3046 1067
subst 1095 51 111 3039 3047
intro 3048
mp 480 3049 2818
mp 1092 1067 3050
intro 3051
imp 422 1663
= 1411 0
imp 3054 83
all 3055
imp 3056 83
imp 3057 83
imp 428 3058
imp 3059 83
imp 428 3060
imp 3061 83
imp 3053 3062
imp 3063 83
imp 422 190
= 1016 0
imp 3066 83
all 3067
imp 3068 83
imp 3069 83
imp 1015 3070
imp 3071 83
imp 428 3072
imp 3073 83
imp 3065 3074
imp 3075 83
imp 422 289
= 451 0
imp 3078 83
all 3079
imp 3080 83
imp 3081 83
imp 450 3082
imp 3083 83
imp 428 3084
imp 3085 83
imp 3077 3086
imp 3087 83
imp 3076 103
imp 3088 3089
all 3090
= 386 0
imp 3092 83
all 3093
imp 3094 83
imp 3095 83
imp 385 3096
imp 3097 83
imp 270 3098
imp 3099 83
imp 605 3100
imp 3101 83
= 272 0
imp 3103 83
all 3104
imp 3105 83
imp 3106 83
imp 249 3107
imp 3108 83
imp 270 3109
imp 3110 83
imp 1670 3111
imp 3112 83
imp 3113 103
imp 3102 3114
all 3115
all 3116
spec 402 0 1067
spec 3117 421 3118
spec 3091 1 3119
spec 3090 0 3120
= 42 0
= 2 0
add0 0
law 3124
subst 3123 0 5 2900 3125
subst 3122 0 17 3031 3126
subst 1495 18 0 3127 1067
mp 3076 3121 3128
+ 2905 0
= 3130 0
imp 3131 83
imp 428 3132
imp 3133 83
= 2911 0
imp 3135 83
imp 1015 3136
imp 3137 83
imp 3138 3076
= 1540 0
imp 3140 83
imp 1015 3141
imp 3142 83
imp 3143 3076
all 3144
= 250 0
imp 3146 83
imp 249 3147
imp 3148 83
imp 3149 3113
all 3150
all 3151
spec 287 0 1067
spec 3152 421 3153
spec 3145 0 3154
spec 3139 0 3155
= 3130 1
+ 0 0
= 3130 1564
refl 3130
law 3160
subst 3159 2905 0 2950 3161
subst 3157 3158 0 3125 3162
mp 3131 1559 3163
intro 3164
mp 3134 3156 3165
mp 3064 3129 3166
subst 1408 1 0 3167 1611
subst 1096 1 111 1407 3168
mp 1627 1067 1067
intro 3170
intro 3171
mp 1630 2744 3172
intro 3173
dne 3174
mp 264 3175 1067
mp 289 3176 1067
subst 1095 0 111 3169 3177
mp 1092 1067 3178
intro 3179
mp 1094 3052 3180
intro 3181
dne 3182
mp 1092 1067 3183
intro 3184
mp 1093 3030 3185
intro 3186
dne 3187
mp 1092 1067 3188
intro 3189
gen 3190
mp 1072 1091 3191
intro 3192
dne 3193
mp 1070 1067 3194
intro 3195
gen 3196
mp 1052 1069 3197
intro 3198
dne 3199
mp 37 1067 3200
intro 3201
gen 3202
mp 1052 1069 3203
intro 3204
dne 3205
intro 3206
intro 3207
intro 3208
gen 3209
gen 3210
gen 3211
gen 3212
gen 3213
intro 3214
+ 1124 1539
+ 1075 433
= 3216 3217
imp 3218 83
all 3219
imp 3220 83
imp 3221 83
all 3222
imp 3223 83
imp 3224 1028
imp 1028 3224
imp 3226 83
imp 3225 3227
= 126 972
imp 422 3229
= 1146 1124
imp 3231 83
all 3232
imp 3233 83
imp 3234 83
imp 1145 3235
imp 3236 83
imp 428 3237
imp 3238 83
imp 3230 3239
imp 3240 83
+ 1127 1539
+ 964 433
= 3242 3243
imp 3244 83
all 3245
imp 3246 83
imp 3247 83
all 3248
imp 3249 83
imp 3250 1185
imp 1185 3250
imp 3252 83
imp 3251 3253
imp 3254 83
imp 1184 3255
imp 3241 3256
= 5 1124
imp 422 3258
= 451 1127
imp 3260 83
all 3261
imp 3262 83
imp 3263 83
imp 450 3264
imp 3265 83
imp 428 3266
imp 3267 83
imp 3259 3268
imp 3269 83
= 1 1075
imp 422 3271
= 1016 964
imp 3273 83
all 3274
imp 3275 83
imp 3276 83
imp 1015 3277
imp 3278 83
imp 428 3279
imp 3280 83
imp 3272 3281
imp 3282 83
+ 1148 1539
+ 972 433
= 3284 3285
imp 3286 83
all 3287
imp 3288 83
imp 3289 83
all 3290
imp 3291 83
imp 3292 103
imp 103 3292
imp 3294 83
imp 3293 3295
imp 3296 83
imp 3283 3297
imp 3270 3298
all 3299
= 5 1127
imp 422 3301
= 451 1148
imp 3303 83
all 3304
imp 3305 83
imp 3306 83
imp 450 3307
imp 3308 83
imp 428 3309
imp 3310 83
imp 3302 3311
imp 3312 83
imp 422 290
= 1016 111
imp 3315 83
all 3316
imp 3317 83
imp 3318 83
imp 1015 3319
imp 3320 83
imp 428 3321
imp 3322 83
imp 3314 3323
imp 3324 83
+ 1200 1539
+ 126 433
= 3326 3327
imp 3328 83
all 3329
imp 3330 83
imp 3331 83
all 3332
imp 3333 83
imp 3334 103
imp 103 3334
imp 3336 83
imp 3335 3337
imp 3338 83
imp 3325 3339
imp 3313 3340
all 3341
all 3342
+ 325 1539
= 3344 3327
imp 3345 83
all 3346
imp 3347 83
imp 3348 83
all 3349
imp 3350 83
imp 3351 103
imp 103 3351
imp 3353 83
imp 3352 3354
imp 3355 83
imp 3325 3356
imp 462 3357
all 3358
all 3359
all 3360
spec 922 421 1067
spec 3361 964 3362
spec 3343 18 3363
spec 3300 111 3364
spec 3257 1 3365
mp 983 3366 1067
mp 1027 3367 1067
mp 3225 1067 1067
intro 3369
intro 3370
mp 3228 3368 3371
intro 3372
dne 3373
+ 469 1539
+ 111 433
= 3375 3376
imp 3377 83
all 3378
imp 3379 83
imp 3380 83
all 3381
imp 3382 83
+ 464 1539
= 3384 3327
imp 3385 83
all 3386
imp 3387 83
imp 3388 83
all 3389
imp 3390 83
+ 419 1539
+ 325 433
= 3392 3393
imp 3394 83
all 3395
imp 3396 83
imp 3397 83
all 3398
imp 3399 83
+ 17 433
= 3384 3401
imp 3402 83
all 3403
imp 3404 83
imp 3405 83
all 3406
imp 3407 83
+ 1241 433
= 3242 3409
imp 3410 83
all 3411
imp 3412 83
imp 3413 83
all 3414
imp 3415 83
imp 3408 3416
imp 3400 3417
+ 1147 1539
+ 469 433
= 3419 3420
imp 3421 83
all 3422
imp 3423 83
imp 3424 83
all 3425
imp 3426 83
+ 111 1539
= 3428 3401
imp 3429 83
all 3430
imp 3431 83
imp 3432 83
all 3433
imp 3434 83
+ 1147 111
+ 3436 1539
+ 469 17
+ 3438 433
= 3437 3439
imp 3440 83
all 3441
imp 3442 83
imp 3443 83
all 3444
imp 3445 83
imp 3435 3446
imp 3427 3447
all 3448
+ 1199 1539
= 3450 3327
imp 3451 83
all 3452
imp 3453 83
imp 3454 83
all 3455
imp 3456 83
+ 1199 111
+ 3458 1539
+ 132 433
= 3459 3460
imp 3461 83
all 3462
imp 3463 83
imp 3464 83
all 3465
imp 3466 83
imp 3435 3467
imp 3457 3468
all 3469
all 3470
+ 947 1539
= 3472 3460
imp 3473 83
all 3474
imp 3475 83
imp 3476 83
all 3477
imp 3478 83
imp 3435 3479
imp 3351 3480
all 3481
all 3482
all 3483
spec 962 421 1067
spec 3484 325 3485
spec 3471 17 3486
spec 3449 126 3487
spec 3418 5 3488
= 17 17
imp 3391 3490
imp 3490 3391
imp 3492 83
imp 3491 3493
imp 422 3490
= 434 111
imp 3496 83
all 3497
imp 3498 83
imp 3499 83
imp 432 3500
imp 3501 83
imp 428 3502
imp 3503 83
imp 3495 3504
imp 3505 83
= 111 469
imp 422 3507
= 971 464
imp 3509 83
all 3510
imp 3511 83
imp 3512 83
imp 970 3513
imp 3514 83
imp 428 3515
imp 3516 83
imp 3508 3517
imp 3518 83
imp 3400 1028
imp 1028 3400
imp 3521 83
imp 3520 3522
imp 3523 83
imp 2202 3524
imp 3519 3525
= 5 464
imp 422 3527
= 451 419
imp 3529 83
all 3530
imp 3531 83
imp 3532 83
imp 450 3533
imp 3534 83
imp 428 3535
imp 3536 83
imp 3528 3537
imp 3538 83
imp 422 1097
= 1016 325
imp 3541 83
all 3542
imp 3543 83
imp 3544 83
imp 1015 3545
imp 3546 83
imp 428 3547
imp 3548 83
imp 3540 3549
imp 3550 83
imp 3427 103
imp 103 3427
imp 3553 83
imp 3552 3554
imp 3555 83
imp 3551 3556
imp 3539 3557
all 3558
imp 3457 103
imp 103 3457
imp 3561 83
imp 3560 3562
imp 3563 83
imp 3325 3564
imp 1237 3565
all 3566
all 3567
spec 3361 325 3362
spec 3568 17 3569
spec 3559 17 3570
spec 3526 17 3571
mp 996 3572 1067
+ 2905 17
= 3574 17
imp 3575 83
imp 432 3576
imp 3577 83
= 2911 111
imp 3579 83
imp 1015 3580
imp 3581 83
imp 3582 2202
= 1540 126
imp 3584 83
imp 1015 3585
imp 3586 83
imp 3587 3551
all 3588
= 250 325
imp 3590 83
imp 249 3591
imp 3592 83
imp 264 492
= 272 469
imp 3595 83
all 3596
imp 3597 83
imp 3598 83
imp 249 3599
imp 3600 83
imp 270 3601
imp 3602 83
imp 3594 3603
imp 3604 83
imp 3593 3605
all 3606
all 3607
spec 287 17 1067
spec 3608 421 3609
spec 3589 0 3610
spec 3583 17 3611
imp 2983 2995
spec 174 17 1067
spec 3613 51 3614
mp 993 1067 1067
intro 3616
intro 3617
mp 995 1067 3618
intro 3619
dne 3620
mp 428 3621 1558
mp 991 3622 3008
intro 3623
dne 3624
mp 432 2998 3625
mp 2979 3615 3626
mp 432 1067 3627
+ 2905 111
= 3629 1
+ 0 17
spec 3 17 1067
+ 1 111
= 3629 3633
refl 3574
law 3635
subst 3634 2905 0 2950 3636
subst 3630 3631 17 3632 3637
mp 3575 3628 3638
intro 3639
mp 3578 3612 3640
mp 3506 3573 3641
mp 3492 1067 1067
intro 3643
intro 3644
mp 3494 3642 3645
intro 3646
dne 3647
mp 3490 3648 1498
mp 3391 3489 3649
= 5 5
imp 3383 3651
imp 3651 3383
imp 3653 83
imp 3652 3654
imp 422 3651
= 451 17
imp 3657 83
all 3658
imp 3659 83
imp 3660 83
imp 450 3661
imp 3662 83
imp 428 3663
imp 3664 83
imp 3656 3665
imp 3666 83
imp 3391 368
imp 368 3391
imp 3669 83
imp 3668 3670
imp 3671 83
imp 3325 3672
imp 996 3673
imp 3400 103
imp 103 3400
imp 3676 83
imp 3675 3677
imp 3678 83
imp 2202 3679
imp 1110 3680
all 3681
= 3419 3327
imp 3683 83
all 3684
imp 3685 83
imp 3686 83
all 3687
imp 3688 83
imp 3689 103
imp 103 3689
imp 3691 83
imp 3690 3692
imp 3693 83
imp 3325 3694
imp 3539 3695
all 3696
all 3697
spec 3361 126 3362
spec 3698 5 3699
spec 3682 5 3700
spec 3674 5 3701
mp 1009 3702 1067
+ 2905 5
= 3704 5
imp 3705 83
imp 450 3706
imp 3707 83
= 2911 17
imp 3709 83
imp 1015 3710
imp 3711 83
imp 3712 3325
= 1540 111
imp 3714 83
imp 1015 3715
imp 3716 83
imp 3717 2202
all 3718
= 250 126
imp 3720 83
imp 249 3721
imp 3722 83
imp 264 1097
= 272 325
imp 3725 83
all 3726
imp 3727 83
imp 3728 83
imp 249 3729
imp 3730 83
imp 270 3731
imp 3732 83
imp 3724 3733
imp 3734 83
imp 3723 3735
all 3736
all 3737
spec 287 5 1067
spec 3738 421 3739
spec 3719 0 3740
spec 3713 5 3741
imp 120 2782
spec 174 5 1067
spec 3743 51 3744
mp 1006 1067 1067
intro 3746
intro 3747
mp 1008 1067 3748
intro 3749
dne 3750
mp 428 3751 1558
mp 1004 3752 2795
intro 3753
dne 3754
mp 450 2785 3755
mp 2770 3745 3756
mp 450 1067 3757
= 3574 1
+ 0 5
spec 3 5 1067
= 3574 42
refl 3704
law 3763
subst 3762 2905 0 2950 3764
subst 3759 3760 5 3761 3765
mp 3705 3758 3766
intro 3767
mp 3708 3742 3768
mp 3667 3703 3769
mp 3653 1067 1067
intro 3771
intro 3772
mp 3655 3770 3773
intro 3774
dne 3775
mp 3651 3776 1501
mp 3383 3650 3777
mp 3224 3374 3778
intro 3779
intro 3780
intro 3781
intro 3782
gen 3783
gen 3784
gen 3785
gen 3786
gen 3787
gen 3788
mp 1038 3215 3789
intro 3790
+ 1075 901
= 3792 949
imp 3793 83
all 3794
imp 3795 83
imp 3796 83
all 3797
imp 3798 83
+ 1075 903
= 948 3800
imp 3801 83
all 3802
imp 3803 83
imp 3804 83
all 3805
imp 3806 83
+ 469 126
+ 3808 465
* 464 1
+ 964 3810
= 3809 3811
imp 3812 83
all 3813
imp 3814 83
imp 3815 83
all 3816
imp 3817 83
+ 964 465
+ 17 3810
= 3819 3820
imp 3821 83
all 3822
imp 3823 83
imp 3824 83
all 3825
imp 3826 83
= 3809 3820
imp 3828 83
all 3829
imp 3830 83
imp 3831 83
all 3832
imp 3833 83
imp 3827 3834
imp 3818 3835
+ 464 325
* 419 5
+ 3837 3838
* 419 1
+ 111 3840
= 3839 3841
imp 3842 83
all 3843
imp 3844 83
imp 3845 83
all 3846
imp 3847 83
+ 111 3838
+ 17 3840
= 3849 3850
imp 3851 83
all 3852
imp 3853 83
imp 3854 83
all 3855
imp 3856 83
= 3839 3850
imp 3858 83
all 3859
imp 3860 83
imp 3861 83
all 3862
imp 3863 83
imp 3857 3864
imp 3848 3865
all 3866
* 1147 5
+ 126 3868
* 1147 1
+ 111 3870
= 3869 3871
imp 3872 83
all 3873
imp 3874 83
imp 3875 83
all 3876
imp 3877 83
+ 111 3868
+ 17 3870
= 3879 3880
imp 3881 83
all 3882
imp 3883 83
imp 3884 83
all 3885
imp 3886 83
= 3869 3880
imp 3888 83
all 3889
imp 3890 83
imp 3891 83
all 3892
imp 3893 83
imp 3887 3894
imp 3878 3895
all 3896
all 3897
spec 804 126 1067
spec 3898 134 3899
spec 3867 18 3900
spec 3836 25 3901
+ 469 465
+ 325 3810
= 3903 3904
imp 3905 83
all 3906
imp 3907 83
imp 3908 83
all 3909
imp 3910 83
+ 3438 465
+ 1241 3810
= 3912 3913
imp 3914 83
all 3915
imp 3916 83
imp 3917 83
all 3918
imp 3919 83
imp 3911 3920
+ 464 3838
= 3922 3841
imp 3923 83
all 3924
imp 3925 83
imp 3926 83
all 3927
imp 3928 83
+ 464 17
+ 3930 3838
+ 741 3840
= 3931 3932
imp 3933 83
all 3934
imp 3935 83
imp 3936 83
all 3937
imp 3938 83
imp 3929 3939
all 3940
+ 132 3868
+ 741 3870
= 3942 3943
imp 3944 83
all 3945
imp 3946 83
imp 3947 83
all 3948
imp 3949 83
imp 3878 3950
all 3951
all 3952
spec 936 126 1067
spec 3953 111 3954
spec 3941 17 3955
spec 3921 5 3956
mp 911 3957 1067
mp 3807 3902 3958
+ 126 465
+ 111 3810
= 3960 3961
imp 3962 83
all 3963
imp 3964 83
imp 3965 83
all 3966
imp 3967 83
+ 683 465
+ 686 3810
= 3969 3970
imp 3971 83
all 3972
imp 3973 83
imp 3974 83
all 3975
imp 3976 83
imp 3968 3977
+ 325 3838
= 3979 3841
imp 3980 83
all 3981
imp 3982 83
imp 3983 83
all 3984
imp 3985 83
+ 17 325
+ 3987 3838
+ 686 3840
= 3988 3989
imp 3990 83
all 3991
imp 3992 83
imp 3993 83
all 3994
imp 3995 83
imp 3986 3996
all 3997
+ 683 3868
+ 686 3870
= 3999 4000
imp 4001 83
all 4002
imp 4003 83
imp 4004 83
all 4005
imp 4006 83
imp 3878 4007
all 4008
all 4009
spec 736 126 1067
spec 4010 5 4011
spec 3998 1 4012
spec 3978 17 4013
mp 946 4014 1067
mp 3799 3959 4015
intro 4016
intro 4017
gen 4018
gen 4019
gen 4020
gen 4021
gen 4022
mp 963 3791 4023
intro 4024
+ 947 470
= 4026 3800
imp 4027 83
all 4028
imp 4029 83
spec 3816 5 1067
spec 4028 1 1067
= 4026 1
+ 696 17
+ 325 470
+ 4035 111
= 4036 1
+ 697 17
+ 126 901
+ 4039 111
= 4040 1
* 1 325
+ 4042 686
= 1 3792
= 3792 1
+ 686 4042
+ 111 126
* 5 469
+ 4047 4048
= 4049 1
+ 4042 111
+ 17 4051
+ 4048 1
+ 111 4053
+ 4048 112
= 4054 4055
+ 126 8
+ 5 127
= 4057 4058
all 4059
spec 34 17 1067
spec 4060 4042 4061
spec 4056 111 4062
+ 111 4042
+ 17 4064
+ 126 4048
+ 111 4066
= 4067 112
+ 1 126
= 127 4069
spec 15 111 1067
spec 4070 4042 4071
refl 4065
law 4073
subst 4068 4064 4051 4072 4074
+ 4047 1
+ 111 127
= 4076 4077
+ 1238 1
= 4079 4057
all 4080
spec 23 17 1067
spec 4081 111 4082
spec 4078 4042 4083
subst 4050 4065 4052 4075 4084
subst 4050 4052 4043 4063 4085
+ 4047 901
= 4087 4076
* 1 469
= 903 4089
spec 66 325 1067
spec 4090 1 4091
refl 688
law 4093
subst 4088 687 4042 4092 4094
+ 1 901
= 3792 4096
spec 4070 17 4071
refl 925
law 4099
subst 4097 741 686 4098 4100
subst 4045 688 4046 4095 4101
subst 4045 4046 4043 4086 4102
subst 4044 925 4043 4103 4100
+ 4051 17
+ 4048 126
+ 4106 111
= 4107 1
+ 4042 741
+ 4048 1075
= 4110 4053
refl 4109
law 4112
subst 4111 741 686 4098 4113
+ 4106 1
+ 4048 127
= 4115 4116
* 17 464
+ 4118 5
+ 4119 1
+ 4118 8
= 4120 4121
all 4122
spec 23 4042 1067
spec 4123 111 4124
spec 4117 17 4125
subst 4108 4109 4043 4114 4126
= 4040 3633
= 4039 1
= 4039 127
refl 697
law 4131
subst 4130 687 4042 4092 4132
subst 4129 4064 4051 4072 4133
refl 4038
law 4135
subst 4128 697 4051 4134 4136
subst 4041 4105 4043 4127 4137
subst 4041 4043 925 4104 4138
= 4036 3633
refl 4034
law 4141
subst 4140 696 697 1067 4142
subst 4037 4038 925 4139 4143
+ 569 683
= 1 4036
+ 569 126
+ 4147 17
* 17 469
+ 4149 325
+ 4150 111
= 4151 1
+ 569 132
+ 4149 947
+ 4149 1
= 4154 4155
+ 325 1
+ 1 325
= 4157 4158
spec 15 126 1067
spec 4159 17 4160
refl 4153
law 4162
subst 4156 132 683 4161 4163
+ 4150 1
+ 4149 4157
= 4165 4166
* 111 464
+ 4168 5
+ 4169 1
+ 4168 8
= 4170 4171
all 4172
spec 23 569 1067
spec 4173 126 4174
spec 4167 17 4175
subst 4152 4153 4145 4164 4176
= 4035 1
+ 126 569
spec 4159 569 4160
= 4035 4157
spec 4090 5 4091
refl 696
law 4183
subst 4181 684 569 4182 4184
subst 4178 4179 4147 4180 4185
subst 4140 696 4147 4186 4142
subst 4037 4148 4145 4177 4187
subst 4146 4034 4145 4188 4142
+ 683 569
+ 111 325
+ 4191 4149
= 4192 1
+ 17 4147
+ 111 4155
+ 4149 112
= 4195 4196
spec 4060 569 4061
spec 4197 126 4198
+ 17 4179
+ 325 4149
+ 111 4201
= 4202 112
refl 4200
law 4204
subst 4203 4179 4147 4180 4205
+ 4191 1
+ 111 4157
= 4207 4208
spec 4081 126 4082
spec 4209 569 4210
subst 4193 4200 4194 4206 4211
subst 4193 4194 4145 4199 4212
+ 4191 470
= 4214 4207
refl 685
law 4216
subst 4215 684 569 4182 4217
+ 1 470
= 4026 4219
refl 924
law 4221
subst 4220 132 683 4161 4222
subst 4033 685 4190 4218 4223
subst 4033 4190 4145 4213 4224
subst 4033 4145 4034 4189 4225
subst 4033 4034 925 4144 4226
mp 926 4032 4227
intro 4228
mp 4030 4031 4229
intro 4230
mp 3818 1067 4231
intro 4232
gen 4233
mp 700 1067 4234
intro 4235
dne 4236
mp 3807 1067 4237
intro 4238
gen 4239
mp 703 1067 4240
intro 4241
dne 4242
intro 4243
gen 4244
gen 4245
gen 4246
gen 4247
mp 937 4025 4248
intro 4249
= 3960 3820
imp 4251 83
all 4252
imp 4253 83
imp 4254 83
all 4255
imp 4256 83
= 346 469
imp 4258 83
all 4259
imp 4260 83
= 7 469
imp 4262 83
all 4263
imp 4264 83
imp 4265 368
imp 4261 4266
imp 4257 4267
= 168 464
imp 4269 83
all 4270
imp 4271 83
= 7 464
imp 4273 83
all 4274
imp 4275 83
imp 4276 103
imp 4272 4277
imp 3857 4278
all 4279
spec 782 126 1067
spec 4280 5 4281
spec 4268 1 4282
= 902 939
imp 4284 83
all 4285
imp 4286 83
imp 4287 83
all 4288
imp 4289 83
+ 325 903
= 938 4291
imp 4292 83
all 4293
imp 4294 83
imp 4295 83
all 4296
imp 4297 83
+ 469 3810
= 3960 4299
imp 4300 83
all 4301
imp 4302 83
imp 4303 83
all 4304
imp 4305 83
= 3903 3820
imp 4307 83
all 4308
imp 4309 83
imp 4310 83
all 4311
imp 4312 83
imp 4313 4257
imp 4306 4314
= 3979 3850
imp 4316 83
all 4317
imp 4318 83
imp 4319 83
all 4320
imp 4321 83
imp 3857 4322
imp 3986 4323
all 4324
spec 3898 5 3899
spec 4325 111 4326
spec 4315 1 4327
imp 1981 1097
= 215 469
imp 4330 83
all 4331
imp 4332 83
+ 903 5
= 4334 325
imp 4335 83
all 4336
imp 4337 83
imp 4338 83
imp 4265 4339
imp 4340 83
imp 4333 4341
imp 4342 83
imp 4329 4343
imp 4344 83
+ 17 465
= 4346 4299
imp 4347 83
all 4348
imp 4349 83
imp 4350 83
all 4351
imp 4352 83
imp 4345 4353
imp 289 492
= 300 469
imp 4356 83
all 4357
imp 4358 83
imp 4359 83
imp 299 4360
imp 4361 83
imp 295 4362
imp 4363 83
imp 4355 4364
imp 4365 83
+ 464 271
= 671 4367
imp 4368 83
all 4369
imp 4370 83
imp 4371 83
all 4372
imp 4373 83
imp 4366 4374
all 4375
spec 838 111 1067
spec 4376 126 4377
spec 4354 5 4378
mp 887 4379 1067
mp 4298 4328 4380
= 4039 939
imp 4382 83
all 4383
imp 4384 83
imp 4385 83
all 4386
imp 4387 83
+ 325 465
= 4389 3820
imp 4390 83
all 4391
imp 4392 83
imp 4393 83
all 4394
imp 4395 83
imp 4396 4313
imp 3911 4397
= 3922 3850
imp 4399 83
all 4400
imp 4401 83
imp 4402 83
all 4403
imp 4404 83
imp 3857 4405
imp 3929 4406
all 4407
spec 3898 111 3899
spec 4408 17 4409
spec 4398 1 4410
mp 911 4411 1067
+ 17 901
= 4413 904
imp 4414 83
all 4415
imp 4416 83
imp 4417 83
all 4418
imp 4419 83
+ 111 465
= 4421 3820
imp 4422 83
all 4423
imp 4424 83
imp 4425 83
all 4426
imp 4427 83
= 4346 3961
imp 4429 83
all 4430
imp 4431 83
imp 4432 83
all 4433
imp 4434 83
imp 4428 4435
+ 17 3838
= 4437 3841
imp 4438 83
all 4439
imp 4440 83
imp 4441 83
all 4442
imp 4443 83
imp 3857 4444
all 4445
spec 731 126 1067
spec 4446 1 4447
spec 4436 17 4448
imp 1981 265
= 4334 126
imp 4451 83
all 4452
imp 4453 83
imp 4454 83
imp 4265 4455
imp 4456 83
imp 4333 4457
imp 4458 83
imp 4450 4459
imp 4460 83
= 4346 3904
imp 4462 83
all 4463
imp 4464 83
imp 4465 83
all 4466
imp 4467 83
imp 4461 4468
imp 289 1097
= 300 325
imp 4471 83
all 4472
imp 4473 83
imp 4474 83
imp 299 4475
imp 4476 83
imp 295 4477
imp 4478 83
imp 4470 4479
imp 4480 83
+ 469 271
= 671 4482
imp 4483 83
all 4484
imp 4485 83
imp 4486 83
all 4487
imp 4488 83
imp 4481 4489
all 4490
spec 838 17 1067
spec 4491 126 4492
spec 4469 1 4493
mp 900 4494 1067
mp 4420 4449 4495
mp 4388 4412 4496
mp 4290 4381 4497
mp 946 4283 4498
mp 884 1067 1067
intro 4500
intro 4501
mp 886 1067 4502
intro 4503
dne 4504
= 0 126
imp 4506 83
= 2 325
imp 4508 83
all 4509
imp 4510 83
spec 2809 126 2810
spec 96 126 1067
mp 4511 4512 4513
subst 190 0 126 1067 1963
mp 463 1067 4515
intro 4516
mp 4507 4514 4517
mp 871 4505 4518
mp 875 1067 1067
intro 4520
intro 4521
mp 882 4519 4522
intro 4523
dne 4524
mp 875 4499 4525
mp 897 1067 1067
intro 4527
intro 4528
mp 899 1067 4529
intro 4530
dne 4531
mp 871 4532 4518
mp 360 1067 1067
intro 4534
intro 4535
mp 895 4533 4536
intro 4537
dne 4538
mp 360 4526 4539
mp 103 1067 4540
intro 4541
mp 888 1067 1067
intro 4543
intro 4544
mp 899 1067 4545
intro 4546
dne 4547
mp 463 4548 1067
subst 1408 1 17 4549 1611
+ 325 850
+ 126 48
= 4551 4552
imp 4553 83
all 4554
imp 4555 83
imp 4556 83
all 4557
imp 4558 83
imp 4559 1070
imp 1070 4559
imp 4561 83
imp 4560 4562
+ 469 850
= 4564 852
imp 4565 83
all 4566
imp 4567 83
imp 4568 83
all 4569
imp 4570 83
imp 4571 1185
imp 1185 4571
imp 4573 83
imp 4572 4574
imp 4575 83
spec 865 111 1067
spec 4576 17 4577
mp 4560 1067 1067
intro 4579
intro 4580
mp 4563 4578 4581
intro 4582
dne 4583
+ 469 69
+ 325 70
= 4585 4586
imp 4587 83
all 4588
imp 4589 83
imp 4590 83
all 4591
imp 4592 83
subst 4593 126 0 1067 1067
mp 4559 4584 4594
subst 1185 17 1 4550 4595
mp 867 1067 1067
intro 4597
intro 4598
mp 886 1067 4599
intro 4600
dne 4601
mp 463 4602 1067
subst 368 111 1 4596 4603
mp 103 1067 4604
intro 4605
mp 473 4542 4606
intro 4607
dne 4608
intro 4609
mp 912 1067 4610
= 938 904
imp 4612 83
all 4613
imp 4614 83
imp 4615 83
all 4616
imp 4617 83
+ 111 903
= 902 4619
imp 4620 83
all 4621
imp 4622 83
imp 4623 83
all 4624
imp 4625 83
+ 126 3810
= 3903 4627
imp 4628 83
all 4629
imp 4630 83
imp 4631 83
all 4632
imp 4633 83
imp 4257 4313
imp 4634 4635
spec 4408 5 4409
spec 4636 17 4637
= 4346 4627
imp 4639 83
all 4640
imp 4641 83
imp 4642 83
all 4643
imp 4644 83
imp 4257 4645
spec 4446 5 4447
spec 4646 111 4647
mp 4298 4648 4380
mp 4626 4638 4649
subst 290 5 1 1067 1501
subst 4468 1 5 4651 4495
mp 4618 4650 4652
intro 4653
mp 913 4611 4654
intro 4655
intro 4656
intro 4657
gen 4658
gen 4659
gen 4660
gen 4661
gen 4662
mp 923 4250 4663
intro 4664
* 0 17
+ 126 4666
= 4667 1
= 851 1
+ 17 0
add0 17
law 4671
= 851 112
spec 49 1 1067
refl 852
law 4675
subst 4673 48 0 4674 4676
subst 4669 4670 17 4672 4677
subst 4668 852 17 4678 1067
= 1 4667
+ 111 0
add0 111
law 4682
= 4667 127
spec 49 5 1067
refl 851
law 4686
subst 4684 850 0 4685 4687
subst 4668 4681 111 4683 4688
subst 4680 851 111 4689 4687
subst 1185 851 17 4679 4690
mp 1070 1067 4691
intro 4692
gen 4693
mp 855 1067 4694
intro 4695
dne 4696
mp 37 1067 4697
intro 4698
gen 4699
mp 858 1067 4700
intro 4701
dne 4702
intro 4703
mp 860 1067 4704
+ 126 850
= 4706 852
imp 4707 83
all 4708
imp 4709 83
imp 4710 83
all 4711
imp 4712 83
+ 17 850
= 4714 852
imp 4715 83
all 4716
imp 4717 83
imp 4718 83
all 4719
imp 4720 83
spec 848 0 1067
spec 4721 5 4722
subst 4713 5 1 1067 4723
intro 4724
mp 861 4705 4725
intro 4726
gen 4727
gen 4728
mp 866 4665 4729
intro 4730
* 17 0
+ 5 4732
+ 5 70
= 4733 4734
imp 4735 83
all 4736
imp 4737 83
spec 845 0 1067
* 5 0
+ 1 4740
= 4741 4741
spec 4736 0 1067
refl 4741
law 4744
mp 4742 4743 4745
intro 4746
mp 4738 4739 4747
intro 4748
gen 4749
gen 4750
mp 849 4731 4751
intro 4752
+ 147 1
= 4754 126
imp 4755 83
imp 609 4756
imp 4757 83
imp 4758 83
all 4759
imp 4760 83
imp 270 4761
imp 4762 83
imp 1670 4763
imp 4764 83
imp 4765 83
all 4766
imp 3593 83
all 4768
imp 4769 83
imp 295 4770
imp 4771 83
imp 404 4772
imp 4773 83
imp 4774 83
all 4775
imp 4776 83
spec 813 17 1067
spec 4777 5 4778
+ 325 711
= 710 4780
imp 4781 83
all 4782
imp 4783 83
imp 4784 83
all 4785
imp 4786 83
spec 4785 1 1067
+ 111 4732
= 4734 4789
spec 830 0 1067
= 671 1
+ 147 17
= 4793 1
* 111 0
+ 126 4795
= 1 4796
= 4796 1
= 4796 127
mul0 17
law 4800
refl 4789
law 4802
subst 4799 4732 0 4801 4803
subst 4798 4681 111 4683 4804
subst 4797 4789 111 4805 4803
imp 468 289
= 215 126
imp 4808 83
all 4809
imp 4810 83
= 146 325
imp 4812 83
imp 360 4813
imp 4814 83
imp 4815 83
all 4816
imp 4817 83
imp 4811 4818
imp 4819 83
imp 4807 4820
imp 4821 83
imp 468 1097
+ 711 5
= 4824 325
imp 4825 83
all 4826
imp 4827 83
imp 4828 83
imp 609 4829
imp 4830 83
imp 4811 4831
imp 4832 83
imp 4823 4833
imp 4834 83
imp 4835 4755
imp 4822 4836
imp 463 289
* 325 17
+ 4839 1
= 4840 469
imp 4841 83
imp 4265 4842
imp 4843 83
imp 4844 83
all 4845
imp 4846 83
imp 871 4847
imp 4848 83
imp 4838 4849
imp 4850 83
imp 463 492
= 889 469
imp 4853 83
all 4854
imp 4855 83
imp 4856 83
imp 360 4857
imp 4858 83
imp 871 4859
imp 4860 83
imp 4852 4861
imp 4862 83
imp 4863 363
imp 4851 4864
all 4865
= 611 464
imp 4867 83
imp 609 4868
imp 4869 83
imp 4870 83
all 4871
imp 4872 83
imp 270 4873
imp 4874 83
imp 605 4875
imp 4876 83
imp 264 487
= 272 464
imp 4879 83
all 4880
imp 4881 83
imp 4882 83
imp 249 4883
imp 4884 83
imp 270 4885
imp 4886 83
imp 4878 4887
imp 4888 83
= 250 469
imp 4889 4890
imp 4877 4891
all 4892
all 4893
spec 826 111 1067
spec 4894 17 4895
spec 4866 1 4896
spec 4837 5 4897
mp 4765 4898 1067
mp 397 4899 1067
subst 4794 111 4789 4806 4900
* 1 17
+ 4902 5
= 1 4793
= 4793 42
* 1 111
= 271 4906
spec 66 17 1067
spec 4907 1 4908
refl 300
law 4910
subst 4905 70 4902 4909 4911
subst 4904 300 4903 4912 4911
+ 5 4902
= 25 42
spec 15 5 1067
spec 4915 4902 4916
= 671 25
refl 4734
law 4919
subst 4918 70 4902 4909 4920
subst 4792 4914 4903 4917 4921
subst 4792 4903 300 4913 4922
subst 4792 300 4789 4901 4923
mp 4790 4791 4924
intro 4925
mp 832 4788 4926
intro 4927
mp 4787 1067 4928
intro 4929
gen 4930
mp 4767 4779 4931
intro 4932
dne 4933
intro 4934
gen 4935
gen 4936
gen 4937
mp 839 4753 4938
intro 4939
imp 468 264
+ 351 1
= 4942 325
imp 4943 83
imp 360 4944
imp 4945 83
imp 4946 83
all 4947
imp 4948 83
imp 4811 4949
imp 4950 83
imp 4941 4951
imp 4952 83
imp 4835 615
imp 4953 4954
imp 4811 4955
imp 4863 366
imp 4851 4957
imp 871 4958
all 4959
imp 4890 83
imp 249 4961
imp 4962 83
imp 4889 4963
imp 4877 4964
imp 270 4965
all 4966
all 4967
spec 820 111 1067
spec 4968 17 4969
spec 4960 5 4970
spec 4956 1 4971
mp 270 4972 3026
mp 622 4973 1067
mp 283 4974 1067
mp 251 1067 1067
intro 4976
intro 4977
mp 253 4975 4978
intro 4979
dne 4980
mp 251 1067 4981
intro 4982
+ 610 5
= 4984 1
mp 266 1067 1067
intro 4986
intro 4987
mp 282 1067 4988
intro 4989
dne 4990
mp 264 4991 1067
spec 3 1 1067
= 4984 13
= 610 1
= 610 4902
refl 69
law 4997
subst 4996 17 0 1067 4998
subst 4995 850 0 4685 4999
refl 250
law 5001
subst 4994 69 0 5000 5002
subst 4985 2 1 4993 5003
subst 4985 1 111 4992 5004
mp 251 1067 5005
intro 5006
mp 1093 4983 5007
intro 5008
dne 5009
intro 5010
intro 5011
gen 5012
gen 5013
gen 5014
gen 5015
mp 827 4940 5016
intro 5017
mp 619 1067 1067
intro 5019
intro 5020
mp 621 1067 5021
intro 5022
dne 5023
mp 270 5024 1067
= 168 126
imp 5026 83
all 5027
imp 5028 83
= 4984 126
imp 5030 83
imp 5029 5031
imp 5032 83
+ 711 17
= 5034 325
imp 5035 83
all 5036
imp 5037 83
imp 5038 83
imp 5029 5039
imp 5040 83
imp 350 5036
imp 5042 83
* 325 126
+ 5044 1
= 5045 469
imp 5046 83
imp 4265 5047
imp 5048 83
= 5 17
imp 5050 83
imp 1028 5051
+ 351 5
= 5053 325
imp 5054 83
imp 875 5055
imp 5056 83
+ 5044 17
= 5058 469
imp 5059 83
imp 4261 5060
imp 5061 83
+ 684 1
= 5063 469
imp 5064 83
imp 4265 5065
imp 5066 83
= 126 5
imp 5068 369
imp 5069 83
imp 5067 5070
imp 5062 5071
= 324 464
imp 5073 83
all 5074
imp 5075 83
* 469 325
+ 5077 111
= 5078 464
imp 5079 83
imp 5076 5080
imp 5081 83
+ 901 1
= 5083 464
imp 5084 83
imp 4276 5085
imp 5086 83
= 325 5
imp 1028 83
imp 5088 5089
imp 5090 83
imp 5087 5091
imp 5082 5092
all 5093
= 346 419
imp 5095 83
all 5096
imp 5097 83
+ 2416 17
= 5099 419
imp 5100 83
imp 5098 5101
imp 5102 83
+ 465 1
= 5104 419
imp 5105 83
imp 2415 5106
imp 5107 83
= 469 5
imp 5109 369
imp 5110 83
imp 5108 5111
imp 5103 5112
all 5113
all 5114
= 346 1147
imp 5116 83
all 5117
imp 5118 83
* 419 111
+ 5120 17
= 5121 1147
imp 5122 83
imp 5119 5123
imp 5124 83
= 7 1147
imp 5126 83
all 5127
imp 5128 83
+ 3838 1
= 5130 1147
imp 5131 83
imp 5129 5132
imp 5133 83
imp 5134 371
imp 5125 5135
all 5136
all 5137
all 5138
= 352 1199
imp 5140 83
imp 350 5141
imp 5142 83
= 362 1199
imp 5144 83
imp 360 5145
imp 5146 83
imp 5147 371
imp 5143 5148
all 5149
all 5150
all 5151
all 5152
spec 378 325 1067
spec 5153 126 5154
spec 5139 111 5155
spec 5115 5 5156
spec 5094 1 5157
spec 5072 17 5158
mp 5057 5159 1067
mp 5043 5160 1067
mp 5050 1067 1067
intro 5162
intro 5163
mp 5052 5161 5164
intro 5165
dne 5166
subst 5049 5 17 5167 1067
intro 5168
mp 350 1067 1067
mp 5035 5170 1067
intro 5171
mp 5043 5169 5172
mp 356 1067 5173
intro 5174
gen 5175
mp 5037 1067 5176
intro 5177
dne 5178
intro 5179
mp 5038 1067 1067
intro 5181
intro 5182
mp 5040 1067 5183
intro 5184
dne 5185
mp 5038 5180 5186
intro 5187
mp 5029 1067 1067
intro 5189
intro 5190
mp 5040 1067 5191
intro 5192
dne 5193
mp 5029 5188 5194
intro 5195
imp 468 997
imp 4811 5041
imp 5198 83
imp 5197 5199
mp 5198 1067 1067
intro 5201
intro 5202
mp 5200 1067 5203
intro 5204
dne 5205
mp 4811 5206 1067
mp 5041 5196 5207
intro 5208
mp 612 1067 1067
intro 5210
intro 5211
mp 614 1067 5212
intro 5213
dne 5214
mp 612 5209 5215
intro 5216
mp 609 1067 1067
intro 5218
intro 5219
mp 614 1067 5220
intro 5221
dne 5222
mp 609 5217 5223
intro 5224
mp 615 5225 1067
mp 5033 1067 5226
intro 5227
gen 5228
mp 617 5025 5229
intro 5230
dne 5231
intro 5232
intro 5233
intro 5234
gen 5235
gen 5236
gen 5237
gen 5238
mp 821 5018 5239
intro 5240
imp 3723 83
all 5242
imp 5243 83
imp 5244 83
all 5245
imp 5246 83
imp 219 5247
spec 262 5 1067
spec 5248 1 5249
spec 2809 1 2810
spec 96 1 1067
mp 96 5251 5252
subst 190 0 1 1067 1963
mp 190 1067 5254
intro 5255
mp 2807 5253 5256
mp 219 5250 5257
imp 4767 83
imp 468 190
imp 366 83
all 5261
imp 5262 83
imp 4811 5263
imp 5264 83
imp 5260 5265
imp 5266 83
imp 5267 83
all 5268
imp 5269 83
spec 5268 5 1067
imp 615 4953
imp 366 4851
all 5273
imp 4963 4877
all 5275
all 5276
spec 626 111 1067
spec 5277 17 5278
spec 5274 5 5279
spec 5272 1 5280
mp 254 5281 1067
mp 622 5271 5282
intro 5283
mp 5270 1067 5284
intro 5285
gen 5286
mp 256 1067 5287
intro 5288
dne 5289
mp 5259 1067 5290
intro 5291
gen 5292
mp 259 5258 5293
intro 5294
dne 5295
mp 812 1067 5296
intro 5297
imp 190 1663
+ 4740 1
= 5300 17
imp 5301 83
imp 299 5302
imp 5303 83
imp 5304 83
all 5305
imp 5306 83
imp 219 5307
imp 5308 83
imp 5299 5309
imp 5310 83
spec 810 0 1067
intro 1963
mp 5299 1067 5313
imp 219 2807
spec 188 0 1067
spec 5315 1 5316
mp 219 5317 1067
subst 1408 1 0 1067 1611
mp 1096 5318 5319
intro 5320
dne 5321
intro 5322
mp 5308 5314 5323
intro 5324
mp 5311 5312 5325
intro 5326
mp 812 1067 5327
intro 5328
mp 191 5298 5329
intro 5330
dne 5331
gen 5332
gen 5333
mp 814 5241 5334
intro 5335
= 4389 4627
imp 5337 83
all 5338
imp 5339 83
imp 5340 83
all 5341
+ 325 3840
= 3922 5343
imp 5344 83
all 5345
imp 5346 83
imp 5347 83
all 5348
imp 5349 83
+ 419 3868
+ 469 3870
= 5351 5352
imp 5353 83
all 5354
imp 5355 83
imp 5356 83
all 5357
imp 5358 83
* 419 132
+ 464 5360
= 5361 5343
imp 5362 83
all 5363
imp 5364 83
spec 5357 134 1067
* 464 134
+ 469 5367
* 464 25
+ 126 5369
= 5368 5370
spec 5363 25 1067
= 5361 1
* 464 111
+ 469 5374
+ 5375 465
* 419 126
+ 464 5377
* 419 17
+ 5378 5379
= 5380 1
* 464 17
+ 325 5382
+ 5383 465
+ 469 5120
+ 5385 5379
= 5386 1
+ 4389 5382
+ 469 5379
+ 5389 5120
= 5390 1
+ 4627 5382
+ 3979 5120
= 5393 1
* 1 464
+ 4118 126
+ 5395 5396
* 419 134
+ 325 5398
= 1 5399
= 5399 1
+ 5395 4118
+ 126 5402
* 5 419
* 111 419
+ 5404 5405
+ 325 5406
= 5407 1
+ 126 4118
+ 5395 5409
+ 325 5405
+ 5404 5411
+ 5404 1
= 5412 5413
spec 4159 4118 4160
refl 5410
law 5416
subst 5414 5409 5396 5415 5417
+ 325 5413
+ 5404 4157
= 5419 5420
+ 469 8
+ 469 1
+ 5 5423
= 5422 5424
all 5425
spec 34 126 1067
spec 5426 5395 5427
spec 5421 4118 5428
subst 5408 5410 5397 5418 5429
= 5399 4157
= 5398 1
* 464 42
* 419 768
= 5434 1
+ 3810 5382
+ 3838 5120
= 5437 1
+ 5395 5382
+ 5404 5120
= 5440 5413
* 1 419
= 3840 5442
spec 66 464 1067
spec 5443 17 5444
refl 5439
law 5446
subst 5441 5382 4118 5445 5447
+ 1 5120
= 5437 5449
spec 5443 1 5444
refl 5436
law 5452
subst 5450 3810 5395 5451 5453
subst 5438 5439 5402 5448 5454
* 419 8
+ 3838 3840
= 5456 5457
* 1147 8
+ 3868 3870
= 5459 5460
all 5461
spec 74 464 1067
spec 5462 1 5463
spec 5458 17 5464
subst 5435 5436 5402 5455 5465
= 5398 3840
= 112 3633
spec 15 17 1067
spec 5468 1 5469
refl 5369
law 5471
subst 5467 25 42 5470 5472
subst 5432 5433 5402 5466 5473
refl 5370
law 5475
subst 5431 5369 5402 5474 5476
subst 5401 5403 5397 5430 5477
subst 5400 5370 5397 5478 5476
+ 5395 126
+ 5480 4118
+ 5404 325
+ 5482 5405
= 5483 1
+ 5482 1
= 5485 5420
* 17 1147
+ 5487 5
+ 5488 1
+ 5487 8
= 5489 5490
all 5491
spec 23 5395 1067
spec 5492 126 5493
spec 5486 4118 5494
subst 5484 5410 5397 5418 5495
+ 5480 5382
+ 5482 5120
= 5498 5485
refl 5497
law 5500
subst 5499 5382 4118 5445 5501
= 5393 5449
= 3979 1
+ 126 5395
spec 4159 5395 4160
= 3979 4157
refl 4627
law 5508
subst 5507 3810 5395 5451 5509
subst 5504 5505 5480 5506 5510
refl 5392
law 5512
subst 5503 4627 5480 5511 5513
subst 5394 5497 5481 5502 5514
subst 5394 5481 5397 5496 5515
subst 5394 5397 5370 5479 5516
= 5390 5449
refl 5388
law 5519
subst 5518 4389 4627 1067 5520
subst 5391 5392 5370 5517 5521
* 5 464
+ 4118 325
+ 5523 5524
= 1 5390
+ 5523 325
+ 5527 4118
* 17 419
+ 5529 469
+ 5530 5405
= 5531 1
+ 325 4118
+ 5523 5533
+ 469 5405
+ 5529 5535
+ 5529 1
= 5536 5537
+ 1 469
= 5423 5539
spec 15 325 1067
spec 5540 4118 5541
refl 5534
law 5543
subst 5538 5533 5524 5542 5544
+ 5530 1
+ 5529 5423
= 5546 5547
* 111 1147
+ 5549 5
+ 5550 1
+ 5549 8
= 5551 5552
all 5553
spec 23 5523 1067
spec 5554 325 5555
spec 5548 4118 5556
subst 5532 5534 5525 5545 5557
+ 5527 5382
+ 5530 5120
= 5560 5546
refl 5559
law 5562
subst 5561 5382 4118 5445 5563
= 5389 1
+ 325 5523
spec 5540 5523 5541
= 5389 5423
spec 5443 5 5444
refl 4389
law 5570
subst 5568 465 5523 5569 5571
subst 5565 5566 5527 5567 5572
subst 5518 4389 5527 5573 5520
subst 5391 5559 5528 5564 5574
subst 5391 5528 5525 5558 5575
subst 5526 5388 5525 5576 5520
+ 5524 5523
+ 5405 469
+ 5579 5529
= 5580 1
+ 4118 5527
+ 5405 5537
+ 5405 1
+ 5529 5584
= 5583 5585
* 126 1147
+ 5587 8
+ 5587 1
+ 5 5589
= 5588 5590
all 5591
spec 34 4118 1067
spec 5592 5523 5593
spec 5586 325 5594
+ 4118 5566
+ 469 5529
+ 5405 5597
= 5598 5584
refl 5596
law 5600
subst 5599 5566 5527 5567 5601
+ 5579 1
+ 5405 5423
= 5603 5604
+ 5587 5
+ 5606 1
= 5607 5588
all 5608
spec 23 4118 1067
spec 5609 325 5610
spec 5605 5523 5611
subst 5581 5596 5582 5602 5612
subst 5581 5582 5525 5595 5613
+ 5524 465
+ 5579 5379
= 5616 5603
refl 5615
law 5618
subst 5617 465 5523 5569 5619
+ 1 5379
= 5386 5621
= 5385 1
= 5385 5423
refl 5383
law 5625
subst 5624 5382 4118 5445 5626
subst 5623 5533 5524 5542 5627
refl 5384
law 5629
subst 5622 5383 5524 5628 5630
subst 5387 5615 5578 5620 5631
subst 5387 5578 5525 5614 5632
subst 5387 5525 5388 5577 5633
subst 5387 5388 5370 5522 5634
= 5380 5621
refl 5376
law 5637
subst 5636 5375 5383 1067 5638
subst 5381 5384 5370 5635 5639
+ 4168 469
+ 5523 5641
= 1 5380
+ 5641 5523
* 126 419
+ 5645 464
+ 5646 5529
= 5647 1
+ 5523 469
+ 4168 5649
+ 5645 5537
+ 5645 1
+ 5529 5652
= 5651 5653
* 325 1147
+ 5655 8
+ 5655 1
+ 5 5657
= 5656 5658
all 5659
spec 34 4168 1067
spec 5660 5523 5661
spec 5654 469 5662
+ 469 5523
+ 4168 5664
+ 464 5529
+ 5645 5666
= 5667 5652
+ 464 1
+ 1 464
= 5669 5670
spec 15 469 1067
spec 5671 5523 5672
refl 5665
law 5674
subst 5668 5664 5649 5673 5675
+ 5646 1
+ 5645 5669
= 5677 5678
+ 5655 5
+ 5680 1
= 5681 5656
all 5682
spec 23 4168 1067
spec 5683 469 5684
spec 5679 5523 5685
subst 5648 5665 5650 5676 5686
subst 5648 5650 5642 5663 5687
+ 5641 465
+ 5646 5379
= 5690 5677
refl 5689
law 5692
subst 5691 465 5523 5569 5693
= 5378 1
+ 469 4168
spec 5671 4168 5672
= 5378 5669
spec 5443 111 5444
refl 5375
law 5700
subst 5698 5374 4168 5699 5701
subst 5695 5696 5641 5697 5702
subst 5636 5375 5641 5703 5638
subst 5381 5689 5644 5694 5704
subst 5381 5644 5642 5688 5705
subst 5643 5376 5642 5706 5638
+ 5523 4168
+ 469 5708
+ 5529 5645
+ 464 5710
= 5711 1
+ 5523 5696
+ 464 5645
+ 5529 5714
= 5715 5537
refl 5713
law 5717
subst 5716 5696 5641 5697 5718
+ 464 5537
+ 5529 5669
= 5720 5721
+ 419 8
+ 419 1
+ 5 5724
= 5723 5725
all 5726
spec 34 469 1067
spec 5727 5523 5728
spec 5722 4168 5729
subst 5712 5713 5642 5719 5730
= 5361 5669
= 5360 1
* 464 768
* 419 683
= 5735 1
+ 465 5374
+ 5379 5377
= 5738 1
+ 5523 5374
+ 5529 5377
= 5741 5537
refl 5740
law 5743
subst 5742 5374 4168 5699 5744
+ 1 5377
= 5738 5746
refl 5737
law 5748
subst 5747 465 5523 5569 5749
subst 5739 5740 5708 5745 5750
* 419 25
+ 5379 3840
= 5752 5753
spec 5462 5 5463
spec 5754 111 5755
subst 5736 5737 5708 5751 5756
= 5360 3840
spec 4070 5 4071
refl 5367
law 5760
subst 5758 134 768 5759 5761
subst 5733 5734 5708 5757 5762
refl 5368
law 5764
subst 5732 5367 5708 5763 5765
subst 5373 5709 5642 5731 5766
subst 5373 5642 5376 5707 5767
subst 5373 5376 5370 5640 5768
mp 5371 5372 5769
intro 5770
mp 5365 5366 5771
intro 5772
mp 5359 1067 5773
intro 5774
gen 5775
mp 5339 1067 5776
intro 5777
dne 5778
mp 5350 1067 5779
intro 5780
gen 5781
mp 5342 1067 5782
intro 5783
dne 5784
mp 4634 1067 5785
intro 5786
gen 5787
mp 700 1067 5788
intro 5789
dne 5790
mp 4626 1067 5791
intro 5792
gen 5793
mp 703 1067 5794
intro 5795
dne 5796
intro 5797
intro 5798
gen 5799
gen 5800
gen 5801
gen 5802
mp 805 5336 5803
intro 5804
spec 2776 1 2777
+ 5 126
= 346 5807
imp 5808 83
all 5809
imp 5810 83
imp 5811 120
imp 799 5812
+ 5 325
= 168 5814
imp 5815 83
all 5816
imp 5817 83
imp 5818 107
imp 946 5819
all 5820
spec 776 17 1067
spec 5821 5 5822
spec 5813 1 5823
mp 719 5824 1067
= 112 768
imp 5826 83
all 5827
imp 5828 83
= 346 126
imp 5830 83
all 5831
imp 5832 83
= 346 5
imp 5834 83
all 5835
imp 5836 83
imp 2983 5837
imp 5833 5838
= 324 17
imp 5840 83
all 5841
imp 5842 83
= 324 5
imp 5844 83
all 5845
imp 5846 83
imp 107 5847
imp 5843 5848
all 5849
spec 124 6 1067
spec 5850 17 5851
spec 5839 42 5852
mp 385 5853 1067
spec 5827 1 1067
mp 4915 5855 5470
intro 5856
mp 5829 5854 5857
mp 772 5825 5858
mp 107 5806 5859
= 7 686
imp 5861 83
all 5862
imp 5863 83
= 168 5807
imp 5865 83
all 5866
imp 5867 83
imp 5868 107
imp 792 5869
spec 5821 1 5822
spec 5870 5 5871
+ 17 684
+ 126 687
= 5873 5874
imp 5875 83
all 5876
imp 5877 83
imp 5878 83
all 5879
imp 5880 83
imp 799 5881
= 4413 4619
imp 5883 83
all 5884
imp 5885 83
imp 5886 83
all 5887
imp 5888 83
imp 946 5889
all 5890
spec 731 17 1067
spec 5891 5 5892
spec 5882 1 5893
mp 719 5894 1067
mp 728 5872 5895
= 112 686
imp 5897 83
all 5898
imp 5899 83
imp 2983 185
imp 5029 5901
+ 5 17
= 346 17
imp 5904 83
all 5905
imp 5906 83
imp 107 5837
imp 5907 5908
all 5909
spec 124 192 1067
spec 5910 17 5911
spec 5902 5903 5912
mp 249 5913 1067
= 18 5903
spec 5898 5 1067
spec 5468 5 5469
mp 5915 5916 5917
intro 5918
mp 5900 5914 5919
mp 5864 5896 5920
mp 203 5860 5921
intro 5922
intro 5923
intro 5924
gen 5925
gen 5926
gen 5927
mp 783 5805 5928
intro 5929
= 168 17
imp 5931 83
all 5932
imp 5933 83
spec 180 5 1067
+ 768 1
= 5936 17
imp 5937 83
all 5938
imp 5939 83
= 346 683
imp 5941 83
all 5942
imp 5943 83
+ 683 1
= 5945 5
imp 5946 83
all 5947
imp 5948 83
imp 5949 5837
imp 5944 5950
spec 5850 42 5851
spec 5951 5 5952
mp 772 5953 1067
imp 185 5949
imp 792 5955
+ 3987 1
= 5957 5
imp 5958 83
all 5959
imp 5960 83
imp 185 5961
imp 946 5962
all 5963
spec 766 17 1067
spec 5964 1 5965
spec 5956 5 5966
mp 728 5967 5895
imp 120 83
imp 5969 249
spec 321 5 1067
spec 5970 1 5971
mp 199 5972 1067
mp 299 5968 5973
mp 5940 5954 5974
mp 5934 5935 5975
intro 5976
dne 5977
intro 5978
intro 5979
gen 5980
gen 5981
gen 5982
mp 777 5930 5983
intro 5984
= 25 167
imp 5986 83
all 5987
imp 5988 83
= 112 227
imp 5990 83
all 5991
imp 5992 83
imp 5837 120
imp 5993 5994
= 127 17
imp 5996 83
all 5997
imp 5998 83
imp 107 2983
imp 5999 6000
all 6001
spec 124 5 1067
spec 6002 6 6003
spec 5995 1 6004
spec 101 5 1067
mp 5989 6005 6006
mp 185 6007 1067
= 4076 17
imp 6009 83
all 6010
imp 6011 83
= 158 17
imp 6013 83
all 6014
imp 6015 83
= 4076 134
imp 6017 83
all 6018
imp 6019 83
+ 126 325
+ 6021 1
= 6022 132
imp 6023 83
all 6024
imp 6025 83
= 133 5
imp 6027 83
all 6028
imp 6029 83
= 6022 5
imp 6031 83
all 6032
imp 6033 83
imp 6030 6034
imp 6026 6035
+ 325 469
+ 6037 1
= 6038 17
imp 6039 83
all 6040
imp 6041 83
= 6038 5
imp 6043 83
all 6044
imp 6045 83
imp 107 6046
imp 6042 6047
all 6048
spec 124 686 1067
spec 6049 25 6050
spec 6036 5 6051
= 112 111
imp 6053 83
all 6054
imp 6055 83
= 127 126
imp 6057 83
all 6058
imp 6059 83
= 4157 5
imp 6061 83
all 6062
imp 6063 83
= 6022 1238
imp 6065 83
all 6066
imp 6067 83
imp 6064 6068
imp 6060 6069
= 4157 325
imp 6071 83
all 6072
imp 6073 83
+ 1241 1
+ 325 5
= 6075 6076
imp 6077 83
all 6078
imp 6079 83
imp 107 6080
imp 6074 6081
all 6082
= 5423 111
imp 6084 83
all 6085
imp 6086 83
+ 3438 1
= 6088 134
imp 6089 83
all 6090
imp 6091 83
imp 107 6092
imp 6087 6093
all 6094
all 6095
spec 143 17 1067
spec 6096 17 6097
spec 6083 111 6098
spec 6070 1 6099
spec 91 17 1067
mp 6056 6100 6101
= 711 5
imp 6103 83
all 6104
imp 6105 83
= 687 5
imp 6107 83
all 6108
imp 6109 83
imp 191 6064
imp 6110 6111
spec 641 111 1067
spec 6112 1 6113
+ 132 687
= 696 6115
imp 6116 83
all 6117
imp 6118 83
imp 6119 83
all 6120
imp 6121 83
imp 6122 6106
imp 6106 6122
imp 6124 83
imp 6123 6125
+ 1241 903
= 902 6127
imp 6128 83
all 6129
imp 6130 83
imp 6131 83
all 6132
imp 6133 83
imp 6134 6110
imp 6110 6134
imp 6136 83
imp 6135 6137
imp 6138 83
+ 741 3810
= 4421 6140
imp 6141 83
all 6142
imp 6143 83
imp 6144 83
all 6145
imp 6146 83
= 903 5
imp 6148 83
all 6149
imp 6150 83
imp 6147 6151
imp 6151 6147
imp 6153 83
imp 6152 6154
imp 6155 83
all 6156
spec 756 111 1067
spec 6157 17 6158
spec 6139 1 6159
mp 6123 1067 1067
intro 6161
intro 6162
mp 6126 6160 6163
intro 6164
dne 6165
= 1 134
refl 25
law 6168
subst 6167 25 5 1067 6169
subst 4290 5 25 6170 1067
mp 6122 6166 6171
mp 6106 6114 6172
mp 191 6173 1067
mp 2983 6102 6174
mp 6020 6052 6175
= 134 1
imp 6177 6030
spec 109 25 1067
spec 6178 5 6179
mp 104 6180 1067
mp 6016 6176 6181
intro 6182
imp 5847 5089
spec 188 17 1067
spec 6184 5 6185
mp 5907 6186 1067
= 4681 1
= 4681 112
refl 4670
law 6190
subst 6189 0 1 5319 6191
subst 6188 25 5 1067 6192
= 1 4681
subst 6194 4670 17 4672 6191
subst 1028 4670 5 6193 6195
mp 37 6187 6196
intro 6197
mp 191 6183 6198
mp 6012 1067 6199
intro 6200
gen 6201
mp 106 6008 6202
intro 6203
dne 6204
intro 6205
intro 6206
gen 6207
gen 6208
gen 6209
mp 767 5985 6210
intro 6211
+ 0 711
= 720 6213
imp 6214 83
all 6215
imp 6216 83
imp 6217 83
all 6218
imp 6219 83
+ 0 687
= 5873 6221
imp 6222 83
all 6223
imp 6224 83
imp 6225 83
all 6226
imp 6227 83
imp 6228 6106
spec 681 17 1067
spec 6229 1 6230
+ 741 361
+ 4681 711
= 6232 6233
imp 6234 83
all 6235
imp 6236 83
imp 6237 83
all 6238
imp 6239 83
+ 686 684
+ 4670 687
= 6241 6242
imp 6243 83
all 6244
imp 6245 83
imp 6246 83
all 6247
imp 6248 83
= 784 6221
imp 6250 83
all 6251
imp 6252 83
imp 6253 83
all 6254
imp 6255 83
imp 6249 6256
+ 683 901
+ 686 903
= 6258 6259
imp 6260 83
all 6261
imp 6262 83
imp 6263 83
all 6264
imp 6265 83
= 4039 4619
imp 6267 83
all 6268
imp 6269 83
imp 6270 83
all 6271
imp 6272 83
imp 6266 6273
all 6274
imp 3977 3968
all 6276
all 6277
spec 708 17 1067
spec 6278 1 6279
spec 6275 0 6280
spec 6257 5 6281
+ 1075 684
= 6283 785
imp 6284 83
all 6285
imp 6286 83
imp 6287 83
all 6288
imp 6289 83
+ 5 0
= 1 4670
add0 5
law 6293
refl 6291
law 6295
subst 6292 6291 5 6294 6296
refl 8
law 6298
spec 5882 8 5893
mp 749 6300 1067
subst 5881 8 8 6299 6301
subst 6290 5 6291 6297 6302
mp 6240 6282 6303
mp 6220 6231 6304
intro 6305
mp 750 1067 6306
= 6232 721
imp 6308 83
all 6309
imp 6310 83
imp 6311 83
all 6312
imp 6313 83
+ 1075 687
= 5873 6315
imp 6316 83
all 6317
imp 6318 83
imp 6319 83
all 6320
imp 6321 83
imp 6290 6322
spec 5891 8 5892
spec 6323 5 6324
+ 126 0
+ 6326 687
= 5873 6327
imp 6328 83
all 6329
imp 6330 83
imp 6331 83
all 6332
imp 6333 83
imp 6256 6249
imp 6273 6266
all 6336
all 3978
all 6338
spec 736 17 1067
spec 6339 1 6340
spec 6337 0 6341
spec 6335 5 6342
imp 6106 6228
spec 739 17 1067
spec 6344 1 6345
mp 660 6346 1067
mp 6220 6343 6347
subst 6334 8 8 6299 6348
subst 6290 6291 5 6294 6349
mp 6314 6325 6350
intro 6351
mp 751 6307 6352
intro 6353
gen 6354
gen 6355
gen 6356
mp 757 6212 6357
intro 6358
= 710 6213
imp 6360 83
all 6361
imp 6362 83
imp 6363 83
all 6364
imp 6365 83
+ 17 4795
= 6367 672
imp 6368 83
all 6369
imp 6370 83
spec 6364 0 1067
+ 0 70
= 4733 6373
spec 6369 1 1067
= 6367 1
= 147 1
+ 0 147
= 1 6378
= 6378 1
+ 0 4902
spec 3 4902 1067
= 6378 2
refl 6373
law 6384
subst 6383 70 4902 4909 6385
subst 6380 6381 4902 6382 6386
subst 6379 6373 4902 6387 6385
subst 6377 4902 6373 6388 4909
= 1 147
refl 70
law 6391
subst 6390 70 5 1067 6392
subst 368 70 6373 6389 6393
= 6367 25
refl 4733
law 6396
subst 6395 4732 0 4801 6397
subst 6376 6291 5 6294 6398
subst 6376 5 6373 6394 6399
mp 6374 6375 6400
intro 6401
mp 6371 6372 6402
intro 6403
mp 6366 1067 6404
intro 6405
gen 6406
mp 637 1067 6407
intro 6408
dne 6409
intro 6410
gen 6411
gen 6412
mp 740 6359 6413
intro 6414
+ 4191 901
+ 4047 903
= 6416 6417
imp 6418 83
all 6419
imp 6420 83
imp 6421 83
all 6422
imp 6423 83
+ 126 469
+ 6425 465
+ 6021 3810
= 6426 6427
imp 6428 83
all 6429
imp 6430 83
imp 6431 83
all 6432
imp 6433 83
= 4214 6417
imp 6435 83
all 6436
imp 6437 83
spec 6432 5 1067
spec 6436 1 1067
= 4214 1
+ 17 696
+ 111 4035
= 6443 1
+ 17 697
+ 111 4039
= 6446 1
= 1 4087
= 4087 1
subst 6449 4046 4043 4086 4095
subst 6448 688 4043 6450 4094
= 6446 112
refl 6445
law 6453
subst 6452 697 4051 4134 6454
subst 6447 4052 4043 4063 6455
subst 6447 4043 688 6451 6456
= 6443 112
refl 6442
law 6459
subst 6458 696 697 1067 6460
subst 6444 6445 688 6457 6461
= 1 6443
subst 6458 696 4147 4186 6460
subst 6444 4194 4145 4199 6464
subst 6463 6442 4145 6465 6460
subst 6441 4190 4145 4213 4218
subst 6441 4145 6442 6466 6467
subst 6441 6442 688 6462 6468
mp 689 6440 6469
intro 6470
mp 6438 6439 6471
intro 6472
mp 6434 1067 6473
intro 6474
gen 6475
mp 700 1067 6476
intro 6477
dne 6478
mp 6424 1067 6479
intro 6480
gen 6481
mp 703 1067 6482
intro 6483
dne 6484
intro 6485
gen 6486
gen 6487
gen 6488
gen 6489
mp 737 6415 6490
intro 6491
= 784 5874
imp 6493 83
all 6494
imp 6495 83
imp 6496 83
all 6497
imp 6498 83
= 4039 4291
imp 6500 83
all 6501
imp 6502 83
imp 6503 83
all 6504
imp 6505 83
spec 6504 1 1067
= 712 710
spec 6494 5 1067
+ 126 4839
= 1 6510
refl 710
law 6512
subst 6511 710 712 1067 6513
mp 6508 6509 6514
intro 6515
mp 6496 6507 6516
intro 6517
mp 6506 1067 6518
intro 6519
gen 6520
mp 715 1067 6521
intro 6522
dne 6523
mp 6499 1067 6524
intro 6525
gen 6526
mp 718 1067 6527
intro 6528
dne 6529
intro 6530
gen 6531
gen 6532
gen 6533
mp 732 6492 6534
intro 6535
= 4035 904
imp 6537 83
all 6538
imp 6539 83
spec 3909 5 1067
spec 6538 1 1067
= 6442 6445
+ 1 4035
+ 1 4039
= 6544 6545
= 4035 4039
imp 6546 6547
+ 1 5375
= 6549 13
= 5375 5
imp 6550 6551
all 6552
spec 46 696 1067
spec 6553 697 6554
spec 6548 17 6555
= 1 6446
subst 6557 6445 4043 6456 6454
subst 6449 4043 6445 6558 6450
subst 6441 688 6445 6559 1067
= 1 4214
subst 6561 685 4145 6467 4217
subst 6444 4145 685 6562 6465
subst 6444 685 6445 6560 6563
mp 6543 6556 6564
mp 698 6542 6565
intro 6566
mp 6540 6541 6567
intro 6568
mp 3911 1067 6569
intro 6570
gen 6571
mp 691 1067 6572
intro 6573
dne 6574
mp 911 1067 6575
intro 6576
gen 6577
mp 694 1067 6578
intro 6579
dne 6580
intro 6581
gen 6582
gen 6583
gen 6584
gen 6585
mp 709 6536 6586
intro 6587
= 711 111
imp 6589 83
all 6590
imp 6591 83
+ 111 145
= 711 6593
imp 6594 83
all 6595
imp 6596 83
= 711 145
imp 6598 83
all 6599
imp 6600 83
= 687 1238
imp 6602 83
all 6603
imp 6604 83
= 687 126
imp 6606 83
all 6607
imp 6608 83
imp 6605 6609
imp 6110 6610
= 903 18
imp 6612 83
all 6613
imp 6614 83
= 903 17
imp 6616 83
all 6617
imp 6618 83
imp 6615 6619
imp 6151 6620
all 6621
spec 669 111 1067
spec 6622 17 6623
spec 6611 147 6624
= 147 147
spec 6599 5 1067
refl 147
law 6628
mp 6626 6627 6629
intro 6630
mp 6601 6625 6631
= 271 671
spec 6595 1 1067
= 361 1
= 1 6593
refl 671
law 6637
subst 6636 671 672 1067 6638
+ 0 361
= 1 6640
= 6640 1
+ 0 4906
spec 3 4906 1067
= 6640 2
* 1 126
= 711 6646
spec 66 111 1067
spec 6647 1 6648
refl 672
law 6650
subst 6645 271 4906 6649 6651
subst 6642 6643 4906 6644 6652
subst 6641 672 4906 6653 6651
subst 6635 4906 672 6654 6649
subst 6635 672 671 6639 6655
mp 6633 6634 6656
intro 6657
mp 6597 6632 6658
mp 6592 1067 6659
intro 6660
gen 6661
mp 675 1067 6662
intro 6663
dne 6664
mp 652 1067 6665
intro 6666
gen 6667
mp 678 1067 6668
intro 6669
dne 6670
intro 6671
gen 6672
gen 6673
mp 682 6588 6674
intro 6675
= 271 5903
imp 6677 83
all 6678
imp 6679 83
= 711 17
imp 6681 83
all 6682
imp 6683 83
= 711 18
imp 6685 83
all 6686
imp 6687 83
imp 6688 6106
imp 6684 6689
= 687 17
imp 6691 83
all 6692
imp 6693 83
= 687 18
imp 6695 83
all 6696
imp 6697 83
imp 6698 6110
imp 6694 6699
all 6700
spec 664 17 1067
spec 6701 1 6702
spec 6690 5 6703
mp 660 6704 1067
spec 4915 1 4916
subst 6106 8 13 6706 1067
mp 6680 6705 6707
intro 6708
intro 6709
gen 6710
gen 6711
gen 6712
mp 670 6676 6713
intro 6714
= 711 741
imp 6716 83
all 6717
= 687 111
imp 6719 83
all 6720
imp 6721 83
+ 1075 1
= 6723 126
imp 6724 83
all 6725
imp 6726 83
spec 86 126 1067
subst 6151 0 17 3031 6728
intro 6729
= 112 0
imp 6731 83
all 6732
imp 6733 83
spec 647 17 1067
+ 0 126
= 4076 6736
imp 6737 83
all 6738
imp 6739 83
= 4079 3760
imp 6741 83
all 6742
imp 6743 83
= 127 0
imp 6745 83
all 6746
imp 6747 83
imp 6744 6748
+ 6076 1
= 6750 18
imp 6751 83
all 6752
imp 6753 83
= 4157 17
imp 6755 83
all 6756
imp 6757 83
imp 6754 6758
all 6759
spec 165 17 1067
spec 6760 0 6761
spec 6749 111 6762
= 6723 6736
imp 6764 83
all 6765
imp 6766 83
= 4076 1075
imp 6768 83
all 6769
imp 6770 83
= 6022 964
imp 6772 83
all 6773
imp 6774 83
+ 964 1
= 6776 5
imp 6777 83
all 6778
imp 6779 83
imp 6780 6034
imp 6775 6781
+ 0 111
spec 6049 741 6050
spec 6782 6783 6784
= 686 741
= 4047 1
imp 6787 6034
spec 109 686 1067
spec 6788 741 6789
refl 741
law 6791
subst 3271 741 686 4098 6792
mp 6786 6790 6793
mp 6771 6785 6794
= 127 6736
imp 6796 83
all 6797
imp 6798 83
= 6776 325
imp 6800 83
all 6801
imp 6802 83
imp 6064 6780
imp 6803 6804
+ 972 1
= 6806 17
imp 6807 83
all 6808
imp 6809 83
= 6806 5
imp 6811 83
all 6812
imp 6813 83
imp 107 6814
imp 6810 6815
all 6816
spec 124 741 1067
spec 6817 111 6818
spec 6805 6783 6819
mp 6727 6820 1067
= 111 6783
imp 1185 6064
spec 109 111 1067
spec 6823 6783 6824
= 1 6736
spec 3 111 1067
refl 6783
law 6828
subst 6826 6783 111 6827 6829
mp 6822 6825 6830
mp 6799 6821 6831
mp 6767 6795 6832
mp 6740 6763 6833
mp 6734 6735 6834
mp 264 6730 6835
intro 6836
= 5063 126
imp 6838 83
all 6839
imp 6840 83
= 6723 684
imp 6842 83
all 6843
imp 6844 83
= 6776 470
imp 6846 83
all 6847
imp 6848 83
+ 470 1
= 6850 5
imp 6851 83
all 6852
imp 6853 83
imp 6854 6780
imp 6849 6855
spec 6817 711 6818
spec 6856 111 6857
= 741 711
= 1075 1
imp 6860 6780
spec 109 741 1067
spec 6861 711 6862
= 1 684
refl 711
law 6865
subst 6864 711 741 1067 6866
mp 6859 6863 6867
mp 6845 6858 6868
= 4840 126
imp 6870 83
all 6871
imp 6872 83
= 5063 4839
imp 6874 83
all 6875
imp 6876 83
* 469 111
= 6850 6878
imp 6879 83
all 6880
imp 6881 83
+ 6878 1
= 6883 5
imp 6884 83
all 6885
imp 6886 83
imp 6887 6854
imp 6882 6888
+ 5374 1
= 6890 17
imp 6891 83
all 6892
imp 6893 83
= 6890 5
imp 6895 83
all 6896
imp 6897 83
imp 107 6898
imp 6894 6899
all 6900
spec 124 711 1067
spec 6901 361 6902
spec 6889 111 6903
= 5423 469
imp 6905 83
all 6906
imp 6907 83
= 6850 901
imp 6909 83
all 6910
imp 6911 83
imp 107 6912
imp 6908 6913
= 5669 464
imp 6915 83
all 6916
imp 6917 83
+ 5382 1
= 6919 465
imp 6920 83
all 6921
imp 6922 83
imp 107 6923
imp 6918 6924
all 6925
= 5724 111
imp 6927 83
all 6928
imp 6929 83
+ 5379 1
= 6931 147
imp 6932 83
all 6933
imp 6934 83
imp 107 6935
imp 6930 6936
all 6937
all 6938
spec 156 126 1067
spec 6939 126 6940
spec 6926 1 6941
spec 6914 5 6942
spec 91 126 1067
mp 6074 6943 6944
imp 5969 2774
spec 205 5 1067
spec 6946 1 6947
mp 199 6948 1067
mp 203 6945 6949
mp 6877 6904 6950
= 361 111
= 4839 1
imp 6953 6887
spec 109 361 1067
spec 6954 111 6955
mp 6952 6956 1067
mp 6873 6951 6957
mp 6841 6869 6958
mp 6727 6837 6959
mp 6722 1067 6960
intro 6961
= 903 126
imp 6963 83
all 6964
imp 6965 83
spec 6964 1 1067
= 5874 1075
= 4096 4069
= 901 126
imp 6969 6970
+ 1 5382
= 6972 13
= 5382 5
imp 6973 6974
all 6975
spec 46 687 1067
spec 6976 111 6977
spec 6971 126 6978
= 902 1
+ 4839 687
+ 6878 901
= 6982 1
* 325 25
* 469 134
= 6985 1
= 6985 903
refl 6984
law 6988
subst 6987 25 5 1067 6989
subst 6986 684 1075 1067 6990
= 1 6985
* 469 112
+ 6878 903
= 6993 6994
* 464 8
+ 465 3810
= 6996 6997
all 6998
spec 74 325 1067
spec 6999 17 7000
spec 6995 1 7001
subst 6992 6984 6981 7002 6989
subst 6983 6984 1075 6991 7003
= 902 4096
= 1 6878
refl 4839
law 7007
subst 7006 4839 126 1067 7008
refl 5874
law 7010
subst 7005 126 4839 7009 7011
subst 6980 6981 1075 7004 7012
mp 6968 6979 7013
mp 6719 6967 7014
intro 7015
mp 6966 1067 7016
intro 7017
gen 7018
mp 106 1067 7019
intro 7020
dne 7021
mp 6722 1067 7022
intro 7023
mp 199 6962 7024
intro 7025
dne 7026
mp 6722 1067 7027
intro 7028
gen 7029
mp 6718 1067 7030
intro 7031
dne 7032
mp 6684 1067 7033
intro 7034
gen 7035
mp 651 1067 7036
intro 7037
dne 7038
intro 7039
intro 7040
gen 7041
gen 7042
gen 7043
mp 665 6715 7044
intro 7045
spec 213 1 1067
spec 212 0 7047
mp 646 7048 1067
mp 96 7049 5252
intro 7050
gen 7051
mp 648 7046 7052
intro 7053
= 4754 17
imp 7055 83
all 7056
imp 7057 83
= 112 147
imp 7059 83
all 7060
imp 7061 83
= 127 145
imp 7063 83
all 7064
imp 7065 83
= 146 5
imp 7067 83
all 7068
imp 7069 83
imp 7070 2983
imp 7066 7071
imp 107 6064
imp 6758 7073
all 7074
spec 124 17 1067
spec 7075 70 7076
spec 7072 5 7077
= 127 361
imp 7079 83
all 7080
imp 7081 83
imp 219 7082
spec 633 17 1067
spec 7083 1 7084
mp 219 7085 5257
mp 7062 7078 7086
imp 6377 7070
spec 109 70 1067
spec 7088 5 7089
mp 635 7090 1067
mp 7058 7087 7091
intro 7092
= 147 271
subst 7094 1 0 1067 6392
subst 6377 4732 0 4801 7095
subst 368 70 0 7096 6393
mp 289 1067 7097
intro 7098
mp 191 7093 7099
mp 116 1067 7100
intro 7101
gen 7102
mp 637 1067 7103
intro 7104
dne 7105
intro 7106
intro 7107
gen 7108
gen 7109
mp 642 7054 7110
intro 7111
* 17 51
+ 7113 1
= 7114 69
imp 7115 83
all 7116
imp 7117 83
= 25 7113
imp 7119 83
all 7120
imp 7121 83
* 111 51
= 112 7123
imp 7124 83
all 7125
imp 7126 83
+ 7123 1
= 7128 5
imp 7129 83
all 7130
imp 7131 83
imp 7132 120
imp 7127 7133
* 5 51
spec 6002 7135 6003
spec 7134 59 7136
= 5 7135
imp 368 120
spec 109 5 1067
spec 7139 7135 7140
= 1 7113
spec 53 5 1067
refl 7135
law 7144
subst 7142 7135 5 7143 7145
mp 7138 7141 7146
mp 7122 7137 7147
= 25 17
imp 7149 83
all 7150
imp 7151 83
= 7128 147
imp 7153 83
all 7154
imp 7155 83
imp 219 7156
imp 6056 7157
= 146 361
imp 7159 83
all 7160
imp 7161 83
imp 107 7162
imp 6060 7163
all 7164
= 4157 111
imp 7166 83
all 7167
imp 7168 83
= 4840 147
imp 7170 83
all 7171
imp 7172 83
imp 107 7173
imp 7169 7174
all 7175
all 7176
spec 156 5 1067
spec 7177 5 7178
spec 7165 51 7179
spec 7158 1 7180
spec 91 5 1067
mp 7152 7181 7182
mp 219 7183 1067
mp 7118 7148 7184
intro 7185
gen 7186
gen 7187
mp 634 7112 7188
intro 7189
spec 5315 17 5316
= 215 167
imp 7192 83
all 7193
imp 7194 83
imp 185 219
imp 7195 7196
imp 107 219
imp 295 7198
all 7199
spec 124 51 1067
spec 7200 192 7201
spec 7197 17 7202
imp 96 225
spec 174 0 1067
spec 7204 1 7205
mp 96 7206 5252
mp 225 7203 7207
mp 249 1067 1067
intro 7209
intro 7210
mp 253 1067 7211
intro 7212
dne 7213
mp 249 7208 7214
mp 270 7191 7215
mp 3014 7216 3031
intro 7217
dne 7218
intro 7219
mp 605 1067 7220
spec 616 1 1067
mp 254 7222 1067
intro 7223
intro 7224
mp 619 7221 7225
intro 7226
intro 7227
gen 7228
gen 7229
gen 7230
gen 7231
mp 627 7190 7232
intro 7233
= 51 542
imp 7235 83
all 7236
imp 7237 83
imp 7238 83
imp 540 7239
imp 7240 83
= 51 561
imp 7242 83
all 7243
imp 7244 83
imp 7245 83
imp 559 7246
imp 7247 83
* 5 126
s 7249
+ 7250 1
= 7251 574
imp 7252 83
all 7253
imp 7254 83
+ 579 7249
= 51 7256
imp 7257 83
all 7258
imp 7259 83
imp 7260 83
imp 7255 7261
imp 7262 83
imp 7248 7263
imp 553 7264
all 7265
all 7266
imp 7241 83
imp 7267 7268
imp 7269 83
imp 7270 83
imp 7241 7271
imp 7272 83
imp 7273 83
all 7274
imp 7275 83
spec 601 51 1067
s 1569
= 534 7278
imp 7279 83
all 7280
imp 7281 83
* 1 7278
+ 7283 51
= 51 7284
imp 7285 83
all 7286
imp 7287 83
imp 7288 83
imp 7282 7289
imp 7290 83
* 167 51
s 7292
= 7 7293
imp 7294 83
all 7295
imp 7296 83
* 1 7293
+ 7298 5
= 51 7299
imp 7300 83
all 7301
imp 7302 83
imp 7303 83
imp 7297 7304
imp 7305 83
* 5 111
s 7307
+ 7308 1
* 572 51
s 7310
= 7309 7311
imp 7312 83
all 7313
imp 7314 83
* 1 7311
+ 7316 7307
= 51 7317
imp 7318 83
all 7319
imp 7320 83
imp 7321 83
imp 7315 7322
imp 7323 83
imp 7306 7324
imp 553 7325
all 7326
all 7327
imp 7291 83
imp 7328 7329
imp 7330 83
imp 7331 83
imp 7291 7332
imp 7333 83
spec 7274 51 1067
+ 421 0
= 7336 7278
spec 7280 0 1067
= 7336 1
= 1 7278
= 7278 1
= 7278 192
refl 7278
law 7343
subst 7342 1569 51 1574 7344
subst 7341 421 1503 1519 7345
subst 7340 7278 1503 7346 7344
= 7336 1564
refl 7336
law 7349
subst 7348 421 1503 1519 7350
subst 7339 1561 1503 1563 7351
subst 7339 1503 7278 7347 7352
mp 7337 7338 7353
intro 7354
mp 7282 1067 7355
* 0 7278
+ 7357 51
= 51 7358
spec 7286 0 1067
= 1 7358
= 7358 1
= 7358 2939
= 7357 1
* 0 1503
spec 49 1503 1067
= 7357 48
refl 7357
law 7368
subst 7367 7278 1503 7346 7369
subst 7364 7365 0 7366 7370
refl 7358
law 7372
subst 7363 7357 0 7371 7373
subst 7362 2937 51 2938 7374
subst 7361 7358 51 7375 7373
mp 7359 7360 7376
intro 7377
mp 7288 7356 7378
intro 7379
mp 7291 1067 7380
= 346 0
imp 7382 83
all 7383
imp 7384 83
imp 96 5837
imp 7385 7386
spec 5850 0 5851
spec 7387 5 7388
mp 553 7389 1067
mp 2806 7390 2812
mp 5934 5935 7391
intro 7392
dne 7393
intro 7394
intro 7395
gen 7396
gen 7397
mp 7328 1067 7398
mp 7291 7399 7380
intro 7400
mp 7331 7381 7401
intro 7402
mp 7334 7335 7403
intro 7404
mp 7276 7277 7405
intro 7406
gen 7407
mp 604 7234 7408
intro 7409
mp 508 1067 1067
intro 7411
intro 7412
mp 510 1067 7413
intro 7414
dne 7415
mp 505 1067 1067
intro 7417
intro 7418
mp 507 7416 7419
intro 7420
dne 7421
mp 479 1067 1067
intro 7423
intro 7424
mp 504 7422 7425
intro 7426
dne 7427
mp 473 7428 1067
mp 474 7429 1067
mp 264 7430 1067
mp 289 7431 1067
mp 475 1067 7432
intro 7433
= 3810 1147
* 464 0
= 7436 1
= 1 1147
refl 419
law 7439
subst 7438 419 0 1067 7440
mul0 469
law 7442
subst 7437 0 419 7441 7443
subst 7435 0 17 3031 7444
mp 472 1067 1067
intro 7446
intro 7447
mp 507 7416 7448
intro 7449
dne 7450
mp 468 7451 1067
subst 103 470 419 7445 7452
mp 475 1067 7453
intro 7454
mp 474 7434 7455
intro 7456
dne 7457
mp 475 1067 7458
intro 7459
= 3840 1147
* 419 0
= 7462 1
mul0 464
law 7464
subst 7463 0 419 7441 7465
subst 7461 0 5 2900 7466
mp 467 1067 1067
intro 7468
intro 7469
mp 510 1067 7470
intro 7471
dne 7472
mp 463 7473 1067
subst 103 465 419 7467 7474
mp 475 1067 7475
intro 7476
mp 473 7460 7477
intro 7478
dne 7479
intro 7480
intro 7481
mp 477 1067 7482
mp 502 1067 1067
intro 7484
intro 7485
mp 504 7422 7486
intro 7487
dne 7488
mp 485 1067 1067
intro 7490
intro 7491
mp 501 7489 7492
intro 7493
dne 7494
mp 473 7495 1067
mp 474 7496 1067
mp 264 7497 1067
mp 480 7498 1067
mp 481 1067 7499
intro 7500
= 0 51
spec 5315 51 5316
mp 1986 7503 2606
imp 3076 190
spec 417 421 1067
spec 7505 5 7506
imp 422 368
= 434 5
imp 7509 83
all 7510
imp 7511 83
imp 7512 83
imp 432 7513
imp 7514 83
imp 428 7515
imp 7516 83
imp 7508 7517
imp 7518 83
subst 7519 111 0 1067 1067
mp 3088 7507 7520
subst 290 5 0 7521 1501
subst 1096 5 51 1067 7522
mp 7502 7504 7523
intro 7524
dne 7525
mp 481 1067 7526
intro 7527
mp 474 7501 7528
intro 7529
dne 7530
mp 481 1067 7531
intro 7532
= 3840 419
spec 53 464 1067
subst 7534 51 5 1502 7535
subst 103 465 464 7536 7474
mp 481 1067 7537
intro 7538
mp 473 7533 7539
intro 7540
dne 7541
intro 7542
intro 7543
mp 483 1067 7544
mp 499 1067 1067
intro 7546
intro 7547
mp 501 7489 7548
intro 7549
dne 7550
mp 491 1067 1067
intro 7552
intro 7553
mp 498 7551 7554
intro 7555
dne 7556
mp 473 7557 1067
mp 474 7558 1067
mp 486 7559 1067
mp 289 7560 1067
mp 487 1067 7561
intro 7562
= 3810 464
spec 53 469 1067
subst 7564 51 17 1499 7565
subst 103 470 469 7566 7452
mp 487 1067 7567
intro 7568
mp 474 7563 7569
intro 7570
dne 7571
mp 487 1067 7572
intro 7573
imp 422 264
= 434 0
imp 7576 83
all 7577
imp 7578 83
imp 7579 83
imp 432 7580
imp 7581 83
imp 428 7582
imp 7583 83
imp 7575 7584
imp 7585 83
spec 7505 17 7506
imp 422 1028
= 971 5
imp 7589 83
all 7590
imp 7591 83
imp 7592 83
imp 970 7593
imp 7594 83
imp 428 7595
imp 7596 83
imp 7588 7597
imp 7598 83
subst 7599 126 0 1067 1067
mp 7586 7587 7600
subst 265 17 0 7601 1498
subst 1096 17 51 1067 7602
mp 7502 7504 7603
intro 7604
dne 7605
mp 487 1067 7606
intro 7607
mp 473 7574 7608
intro 7609
dne 7610
intro 7611
intro 7612
mp 489 1067 7613
mp 496 1067 1067
intro 7615
intro 7616
mp 498 7551 7617
intro 7618
dne 7619
mp 473 7620 1067
mp 474 7621 1067
mp 486 7622 1067
mp 480 7623 1067
mp 492 1067 7624
intro 7625
mp 492 1067 7526
intro 7627
mp 474 7626 7628
intro 7629
dne 7630
mp 492 1067 7631
intro 7632
mp 492 1067 7606
intro 7634
mp 473 7633 7635
intro 7636
dne 7637
intro 7638
intro 7639
mp 494 7614 7640
intro 7641
mp 514 7545 7642
intro 7643
mp 517 7483 7644
intro 7645
intro 7646
intro 7647
intro 7648
intro 7649
gen 7650
gen 7651
gen 7652
gen 7653
gen 7654
gen 7655
gen 7656
gen 7657
gen 7658
mp 533 7410 7659
intro 7660
imp 289 1663
+ 70 0
= 7663 0
imp 7664 83
all 7665
imp 7666 83
imp 7667 83
imp 295 7668
imp 7669 83
imp 295 7670
imp 7671 83
imp 7662 7672
imp 7673 83
= 5034 0
imp 7675 83
all 7676
imp 7677 83
imp 7678 83
imp 5029 7679
imp 7680 83
imp 4811 7681
imp 7682 83
imp 4807 7683
imp 7684 83
= 4824 0
imp 7686 83
all 7687
imp 7688 83
imp 7689 83
imp 609 7690
imp 7691 83
imp 4811 7692
imp 7693 83
imp 5260 7694
imp 7695 83
imp 7696 103
imp 7685 7697
all 7698
spec 3117 5 3118
spec 7699 1 7700
spec 3115 0 7701
mp 415 7702 1067
mp 7662 1067 5313
mp 295 1067 1067
+ 4740 0
= 7706 0
spec 7665 0 1067
+ 4732 0
= 7709 1
= 7709 1564
mul0 5
law 7712
refl 7706
law 7714
subst 7711 4740 0 7713 7715
subst 7710 3158 0 3125 7716
mp 7707 7708 7717
intro 7718
mp 7667 7705 7719
intro 7720
intro 7721
mp 7671 7704 7722
intro 7723
mp 7674 7703 7724
intro 7725
gen 7726
gen 7727
mp 418 7661 7728
intro 7729
imp 5833 388
imp 7731 83
imp 1070 83
imp 103 7733
= 324 325
imp 7735 83
all 7736
imp 7737 83
+ 361 111
= 7739 325
imp 7740 83
imp 7738 7741
imp 7742 83
= 1141 469
imp 7744 83
all 7745
imp 7746 83
+ 4839 126
= 7748 469
imp 7749 83
imp 7747 7750
imp 7751 83
imp 1185 83
imp 37 7753
imp 7754 83
imp 5067 7755
imp 7752 7756
= 1193 464
imp 7758 83
all 7759
imp 7760 83
+ 6878 325
= 7762 464
imp 7763 83
imp 7761 7764
imp 7765 83
imp 1095 83
imp 367 7767
imp 7768 83
imp 5087 7769
imp 7766 7770
all 7771
+ 2445 17
= 7773 419
imp 7774 83
imp 5098 7775
imp 7776 83
imp 5108 5070
imp 7777 7778
all 7779
all 7780
spec 5139 5 5155
spec 7781 111 7782
spec 7772 1 7783
spec 7757 17 7784
mp 7743 7785 1067
mp 5043 7786 1067
mp 1070 1067 1067
intro 7788
intro 7789
mp 7734 7787 7790
intro 7791
dne 7792
intro 7793
mp 5043 7794 5172
mp 1070 1067 7795
intro 7796
gen 7797
mp 5037 1067 7798
intro 7799
dne 7800
intro 7801
mp 5038 7802 5186
intro 7803
mp 5029 7804 5194
intro 7805
= 0 111
imp 7807 83
= 2 126
imp 7809 83
all 7810
imp 7811 83
spec 2809 111 2810
spec 96 111 1067
mp 7812 7813 7814
subst 190 0 111 1067 1963
mp 468 1067 7816
intro 7817
mp 7808 7815 7818
mp 4811 5206 7819
mp 5041 7806 7820
intro 7821
mp 5833 1067 1067
mp 387 7823 1067
intro 7824
mp 7732 7822 7825
mp 37 1067 7826
intro 7827
gen 7828
mp 389 1067 7829
intro 7830
dne 7831
intro 7832
mp 390 1067 1067
intro 7834
intro 7835
mp 392 1067 7836
intro 7837
dne 7838
mp 390 7833 7839
intro 7840
mp 385 1067 1067
intro 7842
intro 7843
mp 392 1067 7844
intro 7845
dne 7846
mp 385 7841 7847
intro 7848
mp 394 1067 1067
intro 7850
intro 7851
mp 396 1067 7852
intro 7853
dne 7854
mp 270 7855 3026
mp 393 7849 7856
mp 103 1067 7857
intro 7858
subst 1408 1 111 4992 1611
mp 381 1067 1067
intro 7861
intro 7862
mp 396 1067 7863
intro 7864
dne 7865
mp 264 7866 1067
subst 368 111 1 7860 7867
mp 103 1067 7868
intro 7869
mp 1093 7859 7870
intro 7871
dne 7872
intro 7873
intro 7874
gen 7875
gen 7876
gen 7877
gen 7878
mp 403 7730 7879
intro 7880
= 325 192
imp 7882 83
all 7883
spec 220 126 1067
= 215 227
imp 7886 83
all 7887
imp 7888 83
= 215 323
imp 7890 83
all 7891
imp 7892 83
imp 5847 219
imp 7893 7894
spec 7200 167 7201
spec 7895 126 7896
spec 7204 17 7205
mp 3019 7898 3021
mp 7889 7897 7899
intro 5170
intro 7901
mp 355 1067 7902
intro 7903
dne 7904
mp 350 7900 7905
mp 871 7885 7906
= 126 17
imp 367 83
imp 7908 7909
imp 7910 83
* 192 126
+ 7912 111
= 7913 469
imp 7914 83
imp 2995 7915
imp 7916 83
* 192 17
+ 7918 5
= 7919 469
imp 7920 83
imp 172 7921
imp 7922 83
= 112 325
imp 7924 83
all 7925
imp 7926 83
= 5423 5
imp 7928 83
all 7929
imp 7930 83
= 8 469
imp 7932 83
all 7933
imp 7934 83
imp 7935 1095
imp 7931 7936
spec 213 126 1067
spec 7937 17 7938
= 346 167
imp 7940 83
all 7941
imp 7942 83
* 6 111
+ 7944 17
= 7945 464
+ 58 126
= 7947 464
imp 7948 2987
imp 7946 7949
imp 7943 7950
= 324 227
imp 7952 83
all 7953
imp 7954 83
* 167 5
+ 7956 111
= 7957 419
* 167 1
+ 7959 325
= 7960 419
imp 7961 203
imp 7958 7962
imp 7955 7963
all 7964
= 1141 323
imp 7966 83
all 7967
imp 7968 83
* 227 5
+ 7970 126
= 7971 1147
+ 232 17
= 7973 1147
imp 7974 203
imp 7972 7975
imp 7969 7976
all 7977
all 7978
= 332 1199
= 335 1199
imp 7981 203
imp 7980 7982
imp 330 7983
all 7984
all 7985
all 7986
= 332 1267
= 335 1267
imp 7989 203
imp 7988 7990
imp 330 7991
all 7992
all 7993
all 7994
all 7995
spec 344 469 1067
spec 7996 1 7997
spec 7987 5 7998
spec 7979 111 7999
spec 7965 17 8000
spec 7951 126 8001
mp 172 8002 1067
mp 7920 8003 1067
mp 7914 8004 1067
mp 7169 7939 8005
= 1141 167
imp 8007 83
all 8008
imp 8009 83
* 6 325
+ 8011 126
= 8012 464
+ 58 17
= 8014 464
imp 8015 7935
imp 8013 8016
imp 8010 8017
= 1193 227
imp 8019 83
all 8020
imp 8021 83
+ 7956 325
= 8023 419
+ 7959 111
= 8025 419
imp 8026 203
imp 8024 8027
imp 8022 8028
all 8029
= 1261 323
imp 8031 83
all 8032
imp 8033 83
+ 7970 469
= 8035 1147
imp 8036 7975
imp 8034 8037
all 8038
all 8039
spec 7987 111 7998
spec 8040 5 8041
spec 8030 126 8042
spec 8018 17 8043
mp 2995 8044 1067
mp 7914 8045 1067
mp 7920 8046 1067
mp 7927 8006 8047
mp 7908 1067 8048
+ 7912 5
= 7913 8050
= 4069 42
imp 8052 7908
= 4158 13
imp 8054 5088
all 8055
spec 46 111 1067
spec 8056 5 8057
spec 8053 7912 8058
= 8012 1
= 464 1
= 7945 8014
refl 126
law 8063
subst 492 126 17 8048 8064
refl 7919
law 8066
subst 8062 17 126 8065 8067
= 1 7945
subst 8069 7919 469 1067 8067
subst 8061 7919 8050 8068 8070
subst 8060 469 8050 8071 1067
mp 8051 8059 8072
mp 367 8049 8073
intro 8074
intro 8075
mp 7920 1067 1067
intro 8077
intro 8078
mp 7922 1067 8079
intro 8080
dne 8081
mp 7920 8076 8082
intro 8083
mp 172 1067 1067
intro 8085
intro 8086
mp 7922 1067 8087
intro 8088
dne 8089
mp 172 8084 8090
intro 8091
+ 4906 17
= 8093 464
imp 8094 83
imp 5837 8095
imp 8096 83
subst 8097 325 192 1067 1067
mp 7923 8092 8098
intro 8099
mp 7914 1067 1067
intro 8101
intro 8102
mp 7916 1067 8103
intro 8104
dne 8105
mp 7914 8100 8106
intro 8107
mp 2995 1067 1067
intro 8109
intro 8110
mp 7916 1067 8111
intro 8112
dne 8113
mp 2995 8108 8114
intro 8115
= 1141 5
imp 8117 83
all 8118
imp 8119 83
+ 4042 126
= 8121 464
imp 8122 83
imp 8120 8123
imp 8124 83
subst 8125 325 192 1067 1067
mp 7917 8116 8126
mp 7911 1067 8127
intro 8128
gen 8129
mp 7884 7907 8130
intro 8131
dne 8132
intro 8133
intro 8134
gen 8135
gen 8136
gen 8137
gen 8138
gen 8139
gen 8140
mp 379 7881 8141
intro 8142
* 326 17
+ 8144 126
s 8145
+ 8146 1
= 8147 8145
imp 8148 83
all 8149
imp 8150 83
spec 180 332 1067
* 326 5
+ 8153 111
+ 8154 1
= 8155 8145
imp 8156 83
all 8157
imp 8158 83
= 8147 8154
imp 8160 83
all 8161
imp 8162 83
* 1192 111
+ 8164 325
s 8165
+ 8166 1
* 1192 17
+ 8168 126
= 8167 8169
imp 8170 83
all 8171
imp 8172 83
+ 8169 1
= 8174 5
imp 8175 83
all 8176
imp 8177 83
= 8167 5
imp 8179 83
all 8180
imp 8181 83
imp 8178 8182
imp 8173 8183
* 1260 126
+ 8185 469
s 8186
+ 8187 1
= 8188 17
imp 8189 83
all 8190
imp 8191 83
= 8188 5
imp 8193 83
all 8194
imp 8195 83
imp 107 8196
imp 8192 8197
all 8198
s 332
spec 124 8200 1067
spec 8199 335 8201
spec 8184 332 8202
+ 8144 326
+ 8204 1
= 8205 8154
imp 8206 83
all 8207
imp 8208 83
= 8147 8204
imp 8210 83
all 8211
imp 8212 83
+ 8164 1192
= 8167 8214
imp 8215 83
all 8216
imp 8217 83
+ 8214 1
= 8219 5
imp 8220 83
all 8221
imp 8222 83
imp 8223 8182
imp 8218 8224
+ 331 323
spec 8199 8226 8201
spec 8225 335 8227
+ 8144 323
+ 8229 1
= 8230 8204
imp 8231 83
all 8232
imp 8233 83
= 8147 8229
imp 8235 83
all 8236
imp 8237 83
+ 8164 326
= 8167 8239
imp 8240 83
all 8241
imp 8242 83
+ 8239 1
= 8244 5
imp 8245 83
all 8246
imp 8247 83
imp 8248 8182
imp 8243 8249
+ 331 227
spec 8199 8251 8201
spec 8250 8226 8252
= 8200 8251
= 8146 1
imp 8255 8182
spec 109 8200 1067
spec 8256 8251 8257
= 1 8229
addS 331 111
law 8260
refl 8251
law 8262
subst 8259 8251 8200 8261 8263
mp 8254 8258 8264
mp 8238 8253 8265
+ 8144 1
= 8267 8144
imp 8268 83
all 8269
imp 8270 83
+ 8164 1
= 8272 8164
imp 8273 83
all 8274
imp 8275 83
+ 8164 5
= 8244 8277
imp 8278 83
all 8279
imp 8280 83
imp 8120 8281
imp 8276 8282
+ 8185 1
= 8284 8185
imp 8285 83
all 8286
imp 8287 83
+ 8185 17
+ 8289 1
+ 8185 5
= 8290 8291
imp 8292 83
all 8293
imp 8294 83
imp 107 8295
imp 8288 8296
all 8297
s 419
* 8299 325
+ 8300 1
= 8301 111
imp 8302 83
all 8303
imp 8304 83
+ 8300 17
+ 8306 1
= 8307 134
imp 8308 83
all 8309
imp 8310 83
imp 107 8311
imp 8305 8312
all 8313
all 8314
spec 143 331 1067
spec 8315 331 8316
spec 8298 227 8317
spec 8283 323 8318
spec 91 331 1067
mp 8271 8319 8320
mp 330 8321 1067
mp 8234 8266 8322
mp 8213 8228 8323
+ 8153 1
= 8325 8154
imp 8326 83
all 8327
imp 8328 83
= 8205 8153
imp 8330 83
all 8331
imp 8332 83
= 8219 8168
imp 8334 83
all 8335
imp 8336 83
+ 8168 1
= 8338 5
imp 8339 83
all 8340
imp 8341 83
imp 8342 8223
imp 8337 8343
+ 8185 1260
+ 8345 1
= 8346 17
imp 8347 83
all 8348
imp 8349 83
= 8346 5
imp 8351 83
all 8352
imp 8353 83
imp 107 8354
imp 8350 8355
all 8356
spec 124 8226 1067
spec 8357 334 8358
spec 8344 335 8359
* 326 167
+ 8361 1
= 8362 8153
imp 8363 83
all 8364
imp 8365 83
= 8205 8361
imp 8367 83
all 8368
imp 8369 83
* 1192 227
= 8219 8371
imp 8372 83
all 8373
imp 8374 83
+ 8371 1
= 8376 5
imp 8377 83
all 8378
imp 8379 83
imp 8380 8223
imp 8375 8381
* 323 6
spec 8357 8383 8358
spec 8382 334 8384
= 8226 8383
= 8204 1
imp 8387 8223
spec 109 8226 1067
spec 8388 8383 8389
= 1 8361
mulS 323 5
law 8392
refl 8383
law 8394
subst 8391 8383 8226 8393 8395
mp 8386 8390 8396
mp 8370 8385 8397
= 1141 326
imp 8399 83
all 8400
imp 8401 83
= 1193 1192
imp 8403 83
all 8404
imp 8405 83
* 1192 5
= 8376 8407
imp 8408 83
all 8409
imp 8410 83
imp 5837 8411
imp 8406 8412
= 1261 1260
imp 8414 83
all 8415
imp 8416 83
* 1260 17
+ 8418 1
* 1260 5
= 8419 8420
imp 8421 83
all 8422
imp 8423 83
imp 107 8424
imp 8417 8425
all 8426
+ 8299 1
= 8428 111
imp 8429 83
all 8430
imp 8431 83
* 8299 17
+ 8433 1
= 8434 147
imp 8435 83
all 8436
imp 8437 83
imp 107 8438
imp 8432 8439
all 8440
all 8441
spec 156 323 1067
spec 8442 323 8443
spec 8427 6 8444
spec 8413 1 8445
spec 91 323 1067
mp 8402 8446 8447
mp 185 8448 1067
mp 8366 8398 8449
mp 8333 8360 8450
= 335 335
spec 8327 17 1067
refl 335
law 8454
mp 8452 8453 8455
intro 8456
mp 8329 8451 8457
mp 8209 8324 8458
mp 8163 8203 8459
= 335 332
= 8154 1
imp 8462 8178
spec 109 335 1067
spec 8463 332 8464
= 1 8145
refl 332
law 8467
subst 8466 332 325 1067 8468
subst 8462 325 332 8469 1067
mp 8461 8465 8470
mp 8159 8460 8471
mp 8151 8152 8472
intro 8473
imp 203 83
spec 321 1 1067
spec 320 5 8476
mp 8475 8477 1067
mp 185 8474 8478
intro 8479
dne 8480
intro 8481
intro 8482
intro 8483
gen 8484
gen 8485
gen 8486
gen 8487
gen 8488
gen 8489
mp 345 8143 8490
intro 8491
imp 1408 83
spec 209 1 1067
spec 208 5 8494
mp 203 8495 6949
spec 7139 1 7140
subst 1408 1 5 1067 1611
mp 103 8497 8498
mp 107 1067 8499
intro 8500
mp 8493 8496 8501
intro 8502
gen 8503
gen 8504
mp 322 8492 8505
intro 8506
+ 17 51
+ 8508 1
+ 5 51
= 8509 8510
imp 8511 83
all 8512
imp 8513 83
= 4079 18
imp 8515 83
all 8516
imp 8517 83
imp 8518 5999
all 8519
spec 165 5 1067
spec 8520 1 8521
spec 163 51 8522
= 168 8510
imp 8524 83
all 8525
imp 8526 83
= 8509 167
imp 8528 83
all 8529
imp 8530 83
+ 111 51
+ 8532 1
= 8533 227
imp 8534 83
all 8535
imp 8536 83
= 8533 5
imp 8538 83
all 8539
imp 8540 83
imp 5837 8541
imp 8537 8542
+ 126 51
+ 8544 1
= 8545 17
imp 8546 83
all 8547
imp 8548 83
= 8545 5
imp 8550 83
all 8551
imp 8552 83
imp 107 8553
imp 8549 8554
all 8555
spec 124 8510 1067
spec 8556 6 8557
spec 8543 2939 8558
= 8510 6
= 8508 1
imp 8561 8541
spec 109 8510 1067
spec 8562 6 8563
= 1 167
= 167 1
spec 4915 51 4916
= 1 8508
s 6291
s 4670
= 8570 192
refl 8569
law 8572
subst 8571 6291 5 6294 8573
addS 5 0
law 8575
subst 8561 8569 6 8574 8576
refl 8510
law 8578
subst 8568 8510 6 8577 8579
subst 8566 8510 1587 8567 8580
refl 6
law 8582
subst 8565 6 1587 8581 8583
subst 8561 1587 6 8584 8567
mp 8560 8564 8585
mp 8531 8559 8586
= 7 8510
imp 8588 83
all 8589
imp 8590 83
imp 185 5837
imp 7943 8592
spec 5850 192 5851
spec 8593 2939 8594
mp 172 8595 1067
= 192 2939
= 6 1
imp 8598 185
spec 109 192 1067
spec 8599 2939 8600
= 1 8510
spec 15 1 1067
spec 14 51 8603
refl 2939
law 8605
subst 8602 2939 215 8604 8606
= 8510 1
s 1564
= 8569 192
add0 1
law 8611
refl 8609
law 8613
subst 8610 1564 1 8612 8614
addS 1 0
law 8616
subst 8608 8609 192 8615 8617
subst 8602 2939 192 8618 8606
subst 8598 2939 215 8604 8619
subst 8598 215 2939 8607 8620
mp 8597 8601 8621
mp 8591 8596 8622
mp 8527 8587 8623
mp 8514 8523 8624
intro 8625
gen 8626
gen 8627
mp 319 8507 8628
intro 8629
imp 283 83
all 8631
imp 8632 83
imp 4835 83
all 8634
imp 8635 83
spec 8634 1 1067
imp 615 4835
imp 366 4863
all 8639
imp 4963 4889
all 8641
all 8642
spec 287 111 1067
spec 8643 17 8644
spec 8640 5 8645
spec 8638 1 8646
mp 254 8647 1067
mp 283 8637 8648
intro 8649
mp 8636 1067 8650
intro 8651
gen 8652
mp 256 1067 8653
intro 8654
dne 8655
mp 8633 1067 8656
intro 8657
gen 8658
mp 259 5258 8659
intro 8660
dne 8661
mp 314 1067 8662
intro 8663
imp 190 3651
+ 59 17
= 8666 17
imp 8667 83
all 8668
imp 8669 83
imp 8670 83
imp 185 8671
imp 8672 83
imp 219 8673
imp 8674 83
imp 8665 8675
imp 8676 83
spec 312 5 1067
intro 1501
mp 8665 1067 8679
mp 8674 8680 5323
intro 8681
mp 8677 8678 8682
intro 8683
mp 314 1067 8684
intro 8685
mp 191 8664 8686
intro 8687
dne 8688
gen 8689
gen 8690
mp 316 8630 8691
intro 8692
mp 266 1067 7220
mp 249 1067 7214
spec 274 5 1067
mp 253 1067 4978
intro 8697
dne 8698
mp 251 8696 8699
intro 8700
mp 276 8695 8701
intro 8702
intro 8703
mp 280 8694 8704
intro 8705
intro 8706
gen 8707
gen 8708
gen 8709
gen 8710
mp 288 8693 8711
intro 8712
spec 220 1 1067
mp 219 8714 1067
imp 4761 83
all 8716
imp 8717 83
imp 4770 83
all 8719
imp 8720 83
subst 290 5 192 1067 1501
= 7 167
imp 8723 83
all 8724
imp 8725 83
+ 7959 5
= 8727 126
imp 8728 83
all 8729
imp 8730 83
imp 8731 83
imp 8726 8732
imp 8733 83
imp 8734 83
all 8735
spec 244 1 1067
spec 243 17 8737
= 7 323
imp 8739 83
all 8740
imp 8741 83
+ 7970 1
= 8743 325
imp 8744 83
imp 8742 8745
imp 8746 83
imp 8747 83
all 8748
imp 8749 83
imp 8750 83
all 8751
imp 8752 83
= 7 326
imp 8754 83
all 8755
imp 8756 83
+ 331 1
= 8758 469
imp 8759 83
imp 8757 8760
imp 8761 83
imp 8762 83
all 8763
imp 8764 83
imp 8765 83
all 8766
imp 8767 83
spec 8766 1 1067
= 168 227
imp 8770 83
all 8771
imp 8772 83
imp 8773 8729
imp 8774 83
spec 8748 5 1067
mp 8773 1067 1067
mp 8728 8777 1067
intro 8778
mp 8775 8776 8779
intro 8780
mp 8750 8769 8781
intro 8782
mp 8768 1067 8783
intro 8784
gen 8785
mp 8730 1067 8786
intro 8787
dne 8788
intro 8789
mp 8731 1067 1067
intro 8791
intro 8792
mp 8733 1067 8793
intro 8794
dne 8795
mp 8731 8790 8796
intro 8797
mp 8726 1067 1067
intro 8799
intro 8800
mp 8733 1067 8801
intro 8802
dne 8803
mp 8726 8798 8804
intro 8805
mp 8734 8806 1067
mp 8753 1067 8807
intro 8808
gen 8809
mp 8736 8738 8810
intro 8811
dne 8812
subst 8721 192 5 8722 8813
mp 8718 1067 8814
intro 8815
gen 8816
mp 195 8715 8817
intro 8818
dne 8819
intro 8820
gen 8821
gen 8822
mp 263 8713 8823
intro 8824
= 233 167
imp 8826 83
all 8827
imp 8828 83
imp 8829 83
imp 231 8830
imp 8831 83
imp 8832 83
all 8833
imp 8834 83
imp 243 8835
all 8836
= 8727 0
imp 8838 83
all 8839
imp 8840 83
imp 8841 83
imp 8726 8842
imp 8843 83
imp 8844 83
all 8845
imp 8846 83
ind 243
+ 58 0
= 8849 0
imp 8850 83
all 8851
imp 8852 83
imp 8853 83
imp 225 8854
imp 8855 83
spec 8845 0 1067
spec 225 1 1067
mp 225 1067 8858
* 192 0
+ 8860 0
= 8861 0
spec 8851 0 1067
* 6 0
+ 8864 0
= 8865 1
mul0 192
law 8867
add0 8860
law 8869
subst 8866 8860 0 8868 8870
mp 8862 8863 8871
intro 8872
mp 8853 8859 8873
intro 8874
mp 8856 8857 8875
intro 8876
mp 8847 8848 8877
+ 334 5
= 8879 227
imp 8880 83
all 8881
imp 8882 83
imp 8883 83
imp 8742 8884
imp 8885 83
imp 8886 83
all 8887
imp 8888 83
mp 237 1067 1067
intro 8890
intro 8891
mp 239 1067 8892
intro 8893
dne 8894
* 326 1
+ 8896 5
= 8897 323
imp 8898 83
all 8899
imp 8900 83
imp 8901 83
imp 8757 8902
imp 8903 83
imp 8904 83
all 8905
imp 8906 83
= 6 227
imp 8908 83
+ 572 1
= 8910 323
imp 8911 83
all 8912
imp 8913 83
+ 334 167
= 8915 227
imp 8916 83
all 8917
imp 8918 83
imp 8919 83
imp 8914 8920
imp 8921 83
spec 8905 6 1067
= 168 323
imp 8924 83
all 8925
imp 8926 83
imp 8566 83
s 227
+ 8929 1
= 8930 5
imp 8931 83
all 8932
imp 8933 83
imp 8928 8934
imp 5837 8935
spec 209 6 1067
spec 8936 227 8937
mp 8927 8938 1067
mp 8909 8939 1067
mp 8914 1067 8940
+ 232 6
= 8942 167
spec 8917 1 1067
+ 331 167
= 8945 1
s 233
+ 331 17
s 8948
= 8949 192
refl 8947
law 8951
subst 8950 233 17 1067 8952
addS 232 5
law 8954
subst 8946 8947 167 8953 8955
mp 8943 8944 8956
intro 8957
mp 8919 8941 8958
intro 8959
mp 8922 8923 8960
intro 8961
mp 8907 1067 8962
intro 8963
+ 334 0
= 8965 227
imp 8966 83
all 8967
imp 8968 83
imp 8969 83
imp 7893 8970
imp 8971 83
spec 8905 0 1067
spec 225 111 1067
mp 7893 1067 8974
* 227 192
+ 8976 0
= 8977 167
spec 8967 192 1067
+ 8383 0
= 8980 1
+ 232 227
= 8226 1
+ 64 1
+ 64 167
= 8984 8985
= 1 323
subst 8565 6 227 1067 8583
refl 227
law 8989
subst 8987 227 6 8988 8990
+ 58 6
refl 8992
law 8993
subst 8986 6 227 8991 8994
subst 8983 8942 167 8956 8995
mulS 227 1
law 8997
add0 8976
law 8999
subst 8981 8976 8982 8998 9000
subst 8981 8982 167 8996 9001
mp 8978 8979 9002
intro 9003
mp 8969 8975 9004
intro 9005
mp 8972 8973 9006
intro 9007
mp 8907 1067 9008
intro 9009
mp 8909 8964 9010
intro 9011
dne 9012
mp 8907 1067 9013
intro 9014
gen 9015
mp 236 8895 9016
intro 9017
dne 9018
intro 9019
mp 231 1067 1067
intro 9021
intro 9022
mp 239 1067 9023
intro 9024
dne 9025
mp 231 9020 9026
mp 8889 1067 9027
intro 9028
gen 9029
mp 242 1067 9030
intro 9031
dne 9032
intro 9033
gen 9034
mp 8837 8878 9035
gen 9036
mp 245 8825 9037
intro 9038
gen 7207
mp 226 9039 9040
intro 9041
spec 197 1 1067
mp 191 9043 5321
intro 9044
gen 9045
mp 221 9042 9046
intro 9047
spec 5850 1 5851
spec 5909 5 9049
imp 369 5837
imp 120 9051
spec 209 5 1067
spec 9052 1 9053
mp 107 9054 1067
mp 186 9055 1067
mp 185 9050 9056
mp 203 9057 1067
mp 5934 5935 9058
intro 9059
dne 9060
intro 9061
intro 9062
gen 9063
gen 9064
mp 214 9048 9065
intro 9066
mp 191 9043 1067
= 324 111
imp 9069 83
all 9070
imp 9071 83
spec 9070 1 1067
+ 323 5
= 9074 1
= 1 132
refl 134
law 9077
subst 9076 134 17 1067 9078
subst 265 17 134 9079 1498
= 9074 127
+ 51 3633
+ 111 192
+ 126 6
= 1 9084
= 9084 1
+ 111 215
+ 126 1587
= 9088 1
+ 51 112
+ 51 1238
= 9091 215
spec 4070 1 4071
refl 9090
law 9094
subst 9092 112 3633 9093 9095
+ 126 215
+ 51 127
= 9097 9098
+ 325 8
+ 5 4157
= 9100 9101
all 9102
spec 34 111 1067
spec 9103 51 9104
spec 9099 1 9105
subst 9089 9090 9082 9096 9106
= 9084 127
refl 9083
law 9109
subst 9108 192 215 8620 9110
subst 9086 9087 9082 9107 9111
subst 9085 9083 9082 9112 9110
+ 51 111
+ 9114 1
+ 51 126
+ 9116 5
= 9117 1
+ 9116 1
= 9119 9098
+ 1587 1
+ 51 8
= 9121 9122
all 9123
spec 23 51 1067
spec 9124 111 9125
spec 9120 1 9126
subst 9118 9090 9082 9096 9127
= 9074 13
= 323 1
spec 4070 51 4071
= 1 8544
= 8544 1
s 4681
s 6326
= 9135 192
refl 9134
law 9137
subst 9136 4681 111 4683 9138
addS 111 0
law 9140
subst 9133 9134 227 9139 9141
refl 8532
law 9143
subst 9132 8532 227 9142 9144
subst 9130 8532 9114 9131 9145
refl 346
law 9147
subst 9129 227 9114 9146 9148
subst 9075 9115 9082 9128 9149
subst 9075 9082 9083 9113 9150
subst 9081 192 5 8722 9151
subst 9075 134 17 9080 9152
mp 5904 9073 9153
intro 9154
mp 9072 1067 9155
intro 9156
gen 9157
mp 195 9068 9158
intro 9159
dne 9160
mp 5907 1067 9161
intro 9162
= 111 112
subst 9164 0 1 5319 6195
subst 1028 25 5 1067 9165
mp 37 1067 9166
intro 9167
dne 9168
mp 5907 1067 9169
intro 9170
mp 191 9163 9171
intro 9172
dne 9173
mp 5907 1067 9174
intro 9175
gen 9176
mp 106 1067 9177
intro 9178
dne 9179
intro 9180
intro 9181
gen 9182
gen 9183
mp 210 9067 9184
intro 9185
imp 185 83
= 8 167
imp 9188 83
all 9189
imp 9190 83
imp 9187 9191
all 9192
imp 205 9193
all 9194
imp 96 83
imp 9196 646
all 9197
ind 205
mp 96 1067 5252
intro 9200
dne 9201
intro 9202
gen 9203
mp 9198 9199 9204
= 25 227
imp 9206 83
all 9207
imp 9208 83
= 8 323
imp 9210 83
all 9211
imp 9212 83
spec 174 1 1067
spec 173 17 9214
imp 2983 83
imp 9216 2987
spec 9217 1 1067
spec 3613 1 3614
mp 120 9219 1067
subst 5847 192 5 8722 9220
mp 5907 1067 9221
intro 9222
mp 5969 9218 9223
mp 2774 9215 9224
subst 9213 192 5 8722 9225
mp 9209 1067 9226
intro 9227
gen 9228
mp 195 9068 9229
intro 9230
dne 9231
mp 9191 1067 9232
intro 9233
= 8 227
imp 9235 83
all 9236
imp 9237 83
spec 96 6 1067
subst 9238 0 1 5319 9239
mp 9191 1067 9240
intro 9241
mp 191 9234 9242
intro 9243
dne 9244
intro 9245
gen 9246
intro 9247
gen 9248
mp 9195 9205 9249
mp 206 9186 9250
intro 9251
= 192 0
imp 9253 83
= 6 192
imp 9255 83
all 9256
imp 9257 83
imp 9254 9258
imp 197 9259
all 9260
imp 1663 83
= 0 192
imp 9263 83
all 9264
imp 9265 83
imp 9262 9266
ind 197
mp 1663 1067 1963
intro 9269
dne 9270
intro 9271
mp 9267 9268 9272
= 192 192
spec 9256 1 1067
refl 192
law 9276
mp 9274 9275 9277
intro 9278
intro 9279
intro 9280
gen 9281
mp 9261 9273 9282
mp 198 9252 9283
intro 9284
mp 185 9050 1067
spec 109 1 1067
spec 108 5 9287
mp 1408 9288 4651
mp 203 9286 9289
mp 5934 5935 9290
intro 9291
intro 9292
gen 9293
gen 9294
mp 189 9285 9295
intro 9296
nz 1
law 9298
+ 5 192
= 9300 6291
+ 1 6
= 9302 1564
= 6 0
imp 9303 9304
+ 1 167
= 9306 13
= 167 5
imp 9307 9308
all 9309
spec 46 192 1067
spec 9310 0 9311
spec 9305 5 9312
+ 17 6
= 9314 1
+ 167 5
= 9316 1
subst 9317 5 6291 6297 1067
+ 51 13
= 1 9316
+ 51 17
+ 9321 5
= 9322 1
+ 51 18
= 9324 215
refl 9122
law 9326
subst 9325 8 13 6706 9327
+ 9321 1
+ 51 25
= 9329 9330
spec 9124 5 9125
spec 9331 1 9332
subst 9323 9122 9319 9328 9333
= 9316 13
refl 7
law 9336
subst 9335 6 1587 8581 9337
subst 9317 9121 9319 9334 9338
subst 9320 7 9319 9339 9337
+ 5 215
+ 17 1587
= 9342 1
+ 17 215
= 9344 9330
+ 111 8
+ 5 112
= 9346 9347
all 9348
spec 34 5 1067
spec 9349 51 9350
spec 9345 1 9351
subst 9343 9122 9319 9328 9352
= 9314 25
refl 9300
law 9355
subst 9354 192 215 8620 9356
subst 9315 9341 9319 9353 9357
subst 9315 9319 7 9340 9358
subst 9315 7 6291 9318 9359
mp 9301 9313 9360
mp 9253 9299 9361
mp 83 1067 9362
intro 9363
gen 9364
mp 178 1067 9365
intro 9366
dne 9367
intro 9368
gen 9369
mp 181 9297 9370
intro 9371
spec 7941 1 1067
+ 227 5
= 9374 192
subst 290 5 25 6170 1501
= 9374 1
+ 51 42
s 25
s 134
= 1 9380
= 9380 1
+ 42 51
+ 768 51
= 9384 1
+ 1 9321
= 9341 9122
spec 34 1 1067
spec 33 51 9388
spec 9387 17 9389
+ 1 8508
+ 5 8532
= 9392 8
spec 5468 51 5469
refl 9391
law 9395
subst 9393 8508 9321 9394 9396
= 5936 9347
spec 23 1 1067
spec 22 17 9399
spec 9398 51 9400
subst 9385 9391 9386 9397 9401
subst 9385 9386 9378 9390 9402
s 42
= 1 9384
+ 42 0
s 9406
+ 768 0
s 9408
= 9409 192
add0 42
law 9411
refl 9407
law 9413
subst 9410 9406 42 9412 9414
addS 42 0
law 9416
subst 9385 9407 9404 9415 9417
refl 9383
law 9419
subst 9405 9383 9404 9418 9420
= 9380 192
refl 9379
law 9423
subst 9422 25 42 5470 9424
subst 9382 9404 9383 9421 9425
subst 9382 9383 9378 9403 9426
subst 9381 9379 9378 9427 9424
+ 9114 5
= 9429 1
+ 51 134
= 9431 215
refl 9330
law 9433
subst 9432 25 42 5470 9434
= 9115 9090
spec 9124 17 9125
spec 9436 1 9437
subst 9430 9330 9378 9435 9438
= 9374 13
= 227 1
= 1 8532
= 8532 1
= 9134 192
refl 8570
law 9445
subst 9444 4670 17 4672 9446
addS 17 0
law 9448
subst 9443 8570 167 9447 9449
refl 8508
law 9451
subst 9442 8508 167 9450 9452
subst 9441 8508 9321 9394 9453
refl 168
law 9455
subst 9440 167 9321 9454 9456
subst 9377 9329 9378 9439 9457
subst 9377 9378 9379 9428 9458
subst 9375 25 5 9376 9459
mp 169 9373 9460
intro 9461
mp 7943 1067 9462
intro 9463
gen 9464
mp 106 1067 9465
intro 9466
dne 9467
intro 9468
gen 9469
gen 9470
mp 175 9372 9471
intro 9472
spec 129 1 1067
+ 112 5
= 9475 18
= 4079 112
= 1238 111
imp 9477 9478
= 6075 8
= 1241 5
imp 9480 9481
all 9482
spec 40 112 1067
spec 9483 17 9484
spec 9479 5 9485
+ 1238 17
= 9487 1
+ 1 768
+ 132 5
= 1 9490
= 9490 1
+ 683 5
= 9493 1
+ 5 3633
spec 9349 1 9350
spec 32 111 9496
+ 17 1238
= 9498 25
refl 9347
law 9500
subst 9499 112 3633 9093 9501
+ 17 127
= 5945 9503
= 158 9346
all 9505
spec 23 5 1067
spec 9506 111 9507
spec 9504 1 9508
subst 9494 9347 9495 9502 9509
subst 9494 9495 9489 9497 9510
= 9490 13
refl 158
law 9513
subst 9512 134 768 5759 9514
subst 9492 5936 9489 9511 9515
subst 9491 158 9489 9516 9514
+ 3633 5
+ 5807 17
= 9519 1
+ 1 134
+ 5 132
= 9522 8
refl 9521
law 9524
subst 9523 134 768 5759 9525
+ 5807 1
= 9527 4058
spec 22 111 9399
spec 9528 5 9529
subst 9520 9521 9489 9526 9530
= 9487 42
refl 9475
law 9533
subst 9532 112 3633 9093 9534
subst 9488 9518 9489 9531 9535
subst 9488 9489 158 9517 9536
subst 9488 158 18 1067 9537
mp 9476 9486 9538
mp 113 9474 9539
intro 9540
mp 131 1067 9541
intro 9542
gen 9543
mp 161 1067 9544
intro 9545
dne 9546
intro 9547
gen 9548
gen 9549
gen 9550
mp 166 9473 9551
intro 9552
* 325 111
+ 9554 1
= 9555 145
imp 9556 83
all 9557
imp 9558 83
* 469 126
+ 9560 1
= 9561 9554
imp 9562 83
all 9563
imp 9564 83
+ 7307 711
+ 9554 9566
= 9567 145
spec 9563 9566 1067
* 17 126
+ 9570 64
+ 9560 9571
= 9572 4906
= 1 3438
refl 6076
law 9575
subst 9574 6076 126 1067 9576
subst 492 126 6076 9577 8064
* 3438 5
+ 9570 9579
+ 9560 9580
* 3438 1
= 9581 9582
refl 112
law 9584
subst 1239 112 17 1067 9585
subst 265 17 112 9586 1498
= 9581 1
* 111 325
+ 7307 9589
+ 4042 9590
+ 64 9591
* 6076 112
* 3438 1238
= 1 9594
= 9594 1
* 5814 3633
+ 17 469
* 9598 5807
= 9599 1
+ 64 7307
+ 4042 9589
+ 9601 9602
* 5 17
+ 9604 9570
* 126 469
+ 4048 9606
+ 9605 9607
= 9608 1
+ 7307 9602
+ 64 9610
+ 9570 9607
+ 9604 9612
+ 9604 1
= 9613 9614
+ 9570 4053
+ 9570 1
+ 4048 9617
= 9616 9618
+ 9589 8
+ 9589 1
+ 5 9621
= 9620 9622
all 9623
spec 34 7307 1067
spec 9624 4042 9625
spec 9619 9589 9626
refl 9611
law 9628
subst 9615 9610 9591 9627 9629
+ 9605 1
+ 9604 9617
= 9631 9632
* 17 111
+ 9634 5
+ 9635 1
+ 9634 8
= 9636 9637
all 9638
spec 23 64 1067
spec 9639 7307 9640
spec 9633 9602 9641
subst 9609 9611 9592 9630 9642
* 5 3633
* 325 3633
+ 9644 9645
* 17 5807
* 469 5807
+ 9647 9648
= 9649 1
+ 9601 9645
+ 9605 9648
= 9652 9631
= 9648 1
+ 687 9554
+ 901 9560
= 9656 1
+ 4042 9554
+ 4048 9560
= 9659 4053
spec 4090 111 4091
refl 9658
law 9662
subst 9660 9554 9589 9661 9663
+ 1 9560
= 9656 9665
refl 9655
law 9667
subst 9666 687 4042 4092 9668
subst 9657 9658 9602 9664 9669
* 469 8
+ 901 903
= 9671 9672
spec 6999 1 7000
spec 9673 111 9674
subst 9654 9655 9602 9670 9675
refl 9651
law 9677
subst 9653 9645 9602 9676 9678
+ 1 9648
= 9649 9680
= 9647 1
+ 59 7307
+ 69 9570
+ 1 9570
= 9684 9685
= 70 4902
spec 66 5 1067
spec 9687 1 9688
refl 9683
law 9690
subst 9686 59 64 9689 9691
* 111 8
+ 147 271
= 9693 9694
all 9695
spec 74 5 1067
spec 9696 1 9697
spec 72 111 9698
subst 9682 9683 9601 9692 9699
refl 9646
law 9701
subst 9681 9644 9601 9700 9702
subst 9650 9651 9603 9679 9703
* 9598 1
+ 70 903
= 9705 9706
* 134 1
+ 271 59
= 9708 9709
all 9710
spec 80 5 1067
spec 9711 325 9712
spec 9707 3633 9713
subst 9600 9646 9603 9704 9714
subst 9600 9603 9592 9643 9715
* 5814 112
* 9598 1238
= 9718 9705
refl 9717
law 9720
subst 9719 112 3633 9093 9721
* 1 1238
= 9594 9723
spec 5540 5 5541
refl 9593
law 9726
subst 9724 6076 5814 9725 9727
subst 9596 9717 9597 9722 9728
subst 9596 9597 9592 9716 9729
subst 9595 9593 9592 9730 9727
+ 4042 7307
+ 64 9732
+ 9589 9733
+ 4048 9570
+ 9604 9735
+ 9606 9736
= 9737 1
+ 9589 9732
+ 64 9739
+ 9606 9735
+ 9604 9741
= 9742 9614
= 9741 1
+ 9589 7307
+ 4042 9745
+ 9606 9570
+ 4048 9747
= 9748 4053
+ 9606 1
+ 1 9606
= 9750 9751
spec 15 9589 1067
spec 9752 7307 9753
refl 9746
law 9755
subst 9749 9745 9590 9754 9756
+ 9606 4053
+ 4048 9750
= 9758 9759
* 325 464
+ 9761 8
+ 9761 1
+ 5 9763
= 9762 9764
all 9765
spec 34 9589 1067
spec 9766 4042 9767
spec 9760 7307 9768
subst 9744 9746 9591 9757 9769
refl 9740
law 9771
subst 9743 9739 9591 9770 9772
+ 9606 9614
+ 9604 9750
= 9774 9775
spec 9766 64 9767
spec 9776 9732 9777
subst 9738 9740 9592 9773 9778
* 6076 1
+ 7307 9780
+ 9589 9781
+ 9606 9580
= 9783 9750
= 9580 1
+ 64 4042
+ 7307 9786
+ 9604 4048
+ 9570 9788
= 9789 1
+ 7307 4042
+ 64 9791
+ 9570 4048
+ 9604 9793
= 9794 9614
= 9617 9685
spec 15 7307 1067
spec 9796 4042 9797
refl 9792
law 9799
subst 9795 9791 9732 9798 9800
+ 9570 9614
= 9802 9632
spec 9624 64 9625
spec 9803 4042 9804
subst 9790 9792 9733 9801 9805
= 9580 9617
= 9579 1
* 5814 1
* 9598 5
= 9810 1
+ 59 687
+ 69 901
= 9813 1
+ 64 687
+ 9604 901
= 9816 9614
refl 9815
law 9818
subst 9817 687 4042 4092 9819
= 9813 4096
refl 9812
law 9822
subst 9821 59 64 9689 9823
subst 9814 9815 9786 9820 9824
spec 9707 1 9713
subst 9811 9812 9786 9825 9826
= 9579 64
refl 9780
law 9829
subst 9828 6076 5814 9725 9830
subst 9808 9809 9786 9827 9831
refl 9781
law 9833
subst 9807 9780 9786 9832 9834
subst 9785 9787 9733 9806 9835
refl 9782
law 9837
subst 9784 9781 9733 9836 9838
+ 1 9580
= 9581 9840
+ 9554 9781
refl 9842
law 9843
subst 9841 9554 9589 9661 9844
subst 9588 9782 9734 9839 9845
subst 9588 9734 9592 9779 9846
subst 9588 9592 9593 9731 9847
subst 9583 112 17 9587 9848
subst 9573 6076 126 9578 9849
mp 9568 9569 9850
intro 9851
mp 9565 1067 9852
intro 9853
gen 9854
mp 115 1067 9855
intro 9856
dne 9857
mp 9559 1067 9858
intro 9859
gen 9860
mp 130 1067 9861
intro 9862
dne 9863
intro 9864
intro 9865
gen 9866
gen 9867
gen 9868
gen 9869
mp 157 9553 9870
intro 9871
+ 947 1
= 9873 132
imp 9874 83
all 9875
imp 9876 83
+ 3808 1
= 9878 947
imp 9879 83
all 9880
imp 9881 83
+ 947 8
= 9883 132
spec 9880 8 1067
+ 3808 18
= 9886 3633
= 9886 6088
= 9886 1
+ 5 4191
+ 1 9890
+ 6076 112
+ 3438 1238
= 1 9893
= 9893 1
+ 5814 3633
+ 9598 5807
= 9897 1
+ 1 4191
+ 5 9899
spec 32 4191 9496
+ 325 3633
+ 5 9902
+ 469 5807
+ 17 9904
= 9905 25
= 9904 1
+ 1 947
+ 5 3808
= 9909 8
spec 5540 111 5541
refl 9908
law 9912
subst 9910 947 4191 9911 9913
+ 464 8
+ 5 5669
= 9915 9916
all 9917
spec 34 325 1067
spec 9918 1 9919
spec 5425 111 9920
subst 9907 9908 9899 9914 9921
refl 9903
law 9923
subst 9906 9902 9899 9922 9924
+ 9598 1
+ 17 5423
= 9926 9927
spec 9506 325 9507
spec 9928 3633 9929
subst 9898 9903 9900 9925 9930
subst 9898 9900 9891 9901 9931
+ 5814 112
+ 9598 1238
= 9934 9926
refl 9933
law 9936
subst 9935 112 3633 9093 9937
+ 1 1238
= 9893 9939
refl 9892
law 9941
subst 9940 6076 5814 9725 9942
subst 9895 9933 9896 9938 9943
subst 9895 9896 9891 9932 9944
subst 9894 9892 9891 9945 9942
+ 4191 13
+ 6425 5903
= 9948 1
+ 1 5814
+ 111 9950
+ 5 9598
+ 126 9952
= 9953 1
+ 111 5814
+ 1 9955
+ 126 9598
+ 5 9957
= 9958 8
+ 126 25
= 9960 9503
spec 9103 5 9104
spec 9961 325 9962
refl 9956
law 9964
subst 9959 9955 9890 9963 9965
spec 9103 1 9104
spec 4059 5814 9967
subst 9954 9956 9891 9966 9968
+ 325 13
+ 111 9970
+ 469 5903
+ 126 9972
= 9973 127
= 9972 1
+ 1 6076
+ 5 3438
= 9977 8
refl 9976
law 9979
subst 9978 6076 5814 9725 9980
spec 5425 5 9920
subst 9975 9976 9950 9981 9982
refl 9971
law 9984
subst 9974 9970 9950 9983 9985
+ 6425 1
+ 126 5423
= 9987 9988
= 6750 9100
all 9990
spec 23 111 1067
spec 9991 325 9992
spec 9989 13 9993
subst 9949 9971 9951 9986 9994
subst 9949 9951 9891 9969 9995
+ 4191 8
+ 6425 18
= 9998 9987
refl 9997
law 10000
subst 9999 8 13 6706 10001
+ 1 18
= 9886 10003
refl 9883
law 10005
subst 10004 947 4191 9911 10006
subst 9889 9997 9947 10002 10007
subst 9889 9947 9891 9996 10008
subst 9889 9891 9892 9946 10009
subst 9888 112 17 9587 10010
subst 9887 6076 126 9578 10011
mp 9884 9885 10012
intro 10013
mp 9882 1067 10014
intro 10015
gen 10016
mp 115 1067 10017
intro 10018
dne 10019
mp 9877 1067 10020
intro 10021
gen 10022
mp 130 1067 10023
intro 10024
dne 10025
intro 10026
intro 10027
gen 10028
gen 10029
gen 10030
gen 10031
mp 144 9872 10032
intro 10033
= 4057 17
spec 7167 8 1067
+ 325 18
= 10037 1
= 10037 13
= 1 1241
refl 1238
law 10041
subst 10040 1238 111 1067 10042
subst 1097 111 1238 10043 1406
+ 1 5807
+ 1241 5
= 1 10046
= 10046 1
+ 3987 5
= 10049 1
+ 5 4069
spec 32 126 9496
+ 17 6076
= 10053 25
spec 4159 1 4160
refl 4058
law 10056
subst 10054 127 4069 10055 10057
+ 17 4157
= 5957 10059
spec 9506 126 9507
spec 10060 1 10061
subst 10050 4058 10051 10058 10062
subst 10050 10051 10045 10052 10063
= 10046 13
spec 4159 5 4160
refl 4079
law 10067
subst 10065 1238 5807 10066 10068
subst 10048 9527 10045 10064 10069
subst 10047 4079 10045 10070 10068
+ 126 13
+ 325 5903
= 10073 1
+ 5 1241
= 10075 8
refl 9939
law 10077
subst 10076 1238 5807 10066 10078
spec 5426 1 5427
spec 9102 5 10080
subst 10074 9939 10045 10079 10081
= 10037 4157
refl 4057
law 10084
subst 10083 8 13 6706 10085
subst 10038 10072 10045 10082 10086
subst 10038 10045 4079 10071 10087
subst 10039 1238 111 10044 10088
subst 10038 112 17 9587 10089
mp 10035 10036 10090
intro 10091
mp 7169 1067 10092
intro 10093
gen 10094
mp 115 1067 10095
intro 10096
dne 10097
mp 5999 1067 10098
intro 10099
gen 10100
mp 115 1067 10101
intro 10102
dne 10103
intro 10104
intro 10105
gen 10106
gen 10107
gen 10108
mp 125 10034 10109
intro 10110
= 6291 1
spec 105 0 1067
= 4670 1
subst 10114 5 1 1067 6294
mp 10112 10113 10115
intro 10116
intro 10117
gen 10118
gen 10119
mp 110 10111 10120
intro 10121
= 2939 192
spec 99 51 1067
= 1 6
subst 10125 192 215 8620 9277
subst 8608 215 192 10126 8604
mp 10123 10124 10127
intro 10128
gen 10129
mp 102 10122 10130
intro 10131
spec 94 1 1067
mp 3 10133 4993
intro 10134
gen 10135
mp 97 10132 10136
intro 10137
= 1564 1
spec 89 0 1067
mp 10139 10140 8612
intro 10141
gen 10142
mp 92 10138 10143
intro 10144
= 2945 0
spec 84 0 1067
mul0 1
law 10148
mp 10146 10147 10149
intro 10150
gen 10151
mp 87 10145 10152
intro 10153
* 741 5
= 10155 1
* 1 18
* 5 741
= 10158 1
+ 4902 64
+ 7307 9604
= 10161 1
+ 70 64
+ 147 9604
= 10164 4754
spec 66 1 1067
spec 65 5 10166
refl 10163
law 10168
subst 10165 64 59 10167 10169
+ 1 9604
= 10161 10171
spec 65 17 10166
refl 10160
law 10174
subst 10172 4902 70 10173 10175
subst 10162 10163 77 10170 10176
* 5 112
+ 7307 59
= 10178 10179
spec 74 1 1067
spec 73 17 10181
spec 10180 5 10182
subst 10159 10160 77 10177 10183
* 741 1
* 1 741
= 10185 10186
spec 66 18 1067
spec 10187 1 10188
subst 10156 10157 77 10184 10189
gen 10190
gen 10191
gen 10192
mp 81 10154 10193
intro 10194
* 17 9300
* 17 192
+ 69 10197
= 10196 10198
imp 72 10199
all 10200
* 5 1564
+ 59 4740
= 10202 10203
ind 72
* 17 6291
= 10206 1
= 69 1
+ 59 0
+ 69 0
= 10210 250
= 1 4732
refl 4740
law 10213
subst 10212 4740 0 7713 10214
refl 10209
law 10216
subst 10211 0 4740 10215 10217
= 1 10210
add0 59
law 10220
subst 10219 10209 59 10221 10217
subst 10208 10209 10203 10218 10222
= 10206 70
refl 10202
law 10225
subst 10224 1564 1 8612 10226
subst 10207 59 10203 10223 10227
mp 10204 10205 10228
* 111 9314
= 10230 1
* 17 9
s 18
* 111 10233
= 10234 1
+ 68 17
* 111 18
+ 10237 111
= 10238 1
+ 71 17
+ 610 147
+ 10241 111
= 10242 1
+ 70 17
+ 69 10244
+ 147 111
+ 610 10246
= 10247 611
* 111 6
= 1 10249
mulS 17 1
law 10251
refl 10197
law 10253
subst 10250 10197 10244 10252 10254
refl 10245
law 10256
subst 10248 10244 10197 10255 10257
+ 10241 1
+ 610 4754
= 10259 10260
+ 5053 1
+ 351 8
= 10262 10263
all 10264
spec 23 69 1067
spec 10265 70 10266
spec 10261 17 10267
subst 10243 10245 10198 10258 10268
= 10238 3633
refl 10236
law 10271
subst 10270 68 71 1067 10272
subst 10239 10240 10198 10269 10273
mulS 17 8
law 10275
subst 10235 10236 10198 10274 10276
= 10230 271
addS 5 1
law 10279
refl 10196
law 10281
subst 10278 9300 9 10280 10282
subst 10231 10232 10198 10277 10283
intro 10284
gen 10285
mp 10201 10229 10286
gen 10287
gen 10288
mp 75 10195 10289
intro 10290
* 5 192
* 192 5
= 10292 10293
imp 65 10294
all 10295
= 2945 48
ind 65
= 4740 1
= 1 850
refl 48
law 10301
subst 10300 48 0 4674 10302
subst 10299 0 48 10303 10149
mp 10297 10298 10304
* 17 6
= 10306 1
+ 59 5
+ 69 17
= 10309 1
+ 64 5
* 6 17
= 1 10312
spec 62 1 1067
spec 61 5 10314
refl 10293
law 10316
subst 10313 10293 10311 10315 10317
= 10309 42
refl 10308
law 10320
subst 10319 59 64 1067 10321
subst 10310 10311 10293 10318 10322
mulS 5 1
law 10324
subst 10307 10308 10293 10323 10325
intro 10326
gen 10327
mp 10296 10305 10328
gen 10329
mp 67 10291 10330
intro 10331
* 6 192
+ 10292 192
= 10333 10334
imp 61 10335
all 10336
+ 2945 0
= 8860 10338
ind 61
= 8864 1
= 1 7706
add0 2945
law 10343
refl 10338
law 10345
subst 10342 10338 2945 10344 10346
= 1 4740
refl 2945
law 10349
subst 10348 2945 0 10149 10350
subst 1096 2945 10338 10347 10351
subst 10341 0 10338 10352 8868
mp 10339 10340 10353
* 167 6
= 10355 1
+ 7956 167
= 10357 1
+ 60 6
+ 69 5
+ 10360 167
= 10361 1
+ 60 5
s 10363
+ 10360 17
s 10365
= 10366 1
+ 10308 1
s 10368
+ 10309 5
s 10370
= 10371 1
+ 10308 192
+ 10309 6
= 10374 9302
= 1 10306
refl 10292
law 10377
subst 10376 10292 10308 10325 10378
refl 10373
law 10380
subst 10375 10308 10292 10379 10381
= 1 10374
addS 10308 1
law 10384
subst 10383 10373 10369 10385 10381
subst 10372 10373 10334 10382 10386
= 10366 192
+ 10360 1
+ 250 5
= 10389 10390
+ 4984 1
+ 611 5
= 10392 10393
all 10394
spec 29 59 1067
spec 10395 1 10396
spec 10391 5 10397
refl 10364
law 10399
subst 10388 10363 10368 10398 10400
subst 10367 10369 10334 10387 10401
addS 60 5
law 10403
subst 10362 10364 10334 10402 10404
= 10357 9306
subst 10406 58 60 1067 8994
subst 10358 10359 10334 10405 10407
mulS 6 1
law 10409
subst 10356 8992 10334 10408 10410
intro 10411
gen 10412
mp 10337 10354 10413
gen 10414
mp 63 10332 10415
intro 10416
* 51 192
= 10418 192
imp 56 10419
all 10420
* 51 0
= 10422 0
ind 56
mul0 51
law 10425
mp 10423 10424 10426
* 51 6
= 10428 1
+ 55 51
+ 535 51
= 10431 1
+ 55 0
s 10433
+ 535 0
s 10435
= 10436 1
s 55
= 536 192
refl 10438
law 10440
subst 10439 55 1 1067 10441
= 10436 192
add0 55
law 10444
refl 10434
law 10446
subst 10443 10433 55 10445 10447
subst 10437 10438 192 10442 10448
addS 55 0
law 10450
subst 10432 10434 192 10449 10451
mulS 51 1
law 10453
subst 10429 10430 192 10452 10454
intro 10455
gen 10456
mp 10421 10427 10457
mp 57 10417 10458
intro 10459
= 7135 1
+ 2945 1
+ 4740 5
= 10463 1
= 10463 13
refl 10462
law 10466
subst 10465 2945 0 10149 10467
subst 10464 2 1 4993 10468
mulS 1 0
law 10470
subst 10461 10462 1 10469 10471
gen 10472
mp 54 10460 10473
intro 10474
* 0 192
= 10476 0
imp 49 10477
all 10478
* 0 0
= 10480 0
ind 49
mul0 0
law 10483
mp 10481 10482 10484
* 0 6
= 10486 1
+ 48 0
+ 850 0
= 10489 1
add0 48
law 10491
subst 10490 48 0 1067 10492
mulS 0 1
law 10494
subst 10487 10488 0 10493 10495
intro 10496
gen 10497
mp 10479 10485 10498
mp 50 10475 10499
intro 10500
= 112 25
imp 10502 1070
= 127 8
imp 10504 5068
all 10505
spec 40 17 1067
spec 10506 5 10507
spec 10503 1 10508
= 768 1
spec 14 5 8603
subst 10510 13 8 10511 1067
subst 6177 42 8 10512 5470
mp 36 10509 10513
intro 10514
gen 10515
gen 10516
gen 10517
mp 47 10501 10518
intro 10519
+ 17 192
= 10521 9300
imp 10522 37
imp 38 10523
all 10524
= 6291 1564
imp 10526 103
ind 38
subst 10114 1564 1 8612 1067
subst 368 6291 1 10529 6297
intro 10530
mp 10527 10528 10531
= 9379 9
inj 25 8
law 10534
+ 111 6
= 10536 1
subst 10537 9300 9 10280 1067
= 1 10536
addS 17 1
law 10540
refl 10521
law 10542
subst 10539 10521 9379 10541 10543
subst 9382 10521 9 10538 10544
mp 10533 10535 10545
mp 36 1067 10546
intro 10547
intro 10548
gen 10549
mp 10525 10532 10550
gen 10551
gen 10552
mp 41 10520 10553
intro 10554
+ 111 18
= 10556 1
+ 741 5
= 10558 1
+ 5903 1
+ 17 112
= 758 10561
spec 9506 17 9507
spec 10562 1 10563
= 10558 13
refl 19
law 10566
subst 10565 18 5903 5917 10567
subst 10559 10560 31 10564 10568
= 1 10558
+ 741 1
+ 111 25
= 10571 10572
spec 4081 5 4082
spec 10573 1 10574
subst 10570 19 20 10575 10567
subst 10557 19 31 10569 10576
gen 10577
gen 10578
gen 10579
mp 35 10555 10580
intro 10581
+ 17 13
+ 134 17
= 1 10584
spec 4081 1 4082
spec 9505 5 10586
refl 26
law 10588
subst 10585 26 10583 10587 10589
= 10556 112
refl 20
law 10592
subst 10591 8 13 6706 10593
subst 10557 10583 26 10590 10594
subst 10559 20 26 10595 10575
gen 10596
gen 10597
gen 10598
mp 30 10582 10599
intro 10600
+ 18 192
+ 17 9300
= 10602 10603
imp 21 10604
all 10605
+ 8 0
+ 5 1564
= 10607 10608
ind 21
+ 18 0
= 10611 1
= 18 25
= 1 6291
refl 1564
law 10615
subst 10614 1564 1 8612 10616
subst 10613 1 1564 10617 6299
add0 8
law 10619
subst 10612 8 10608 10618 10620
mp 10609 10610 10621
+ 741 6
= 10623 1
s 19
s 10558
= 10626 1
s 20
s 10556
= 10629 1
+ 17 9
+ 111 10233
= 10632 112
= 1 9314
subst 10634 9300 9 10280 9356
refl 10631
law 10636
subst 10633 9 9300 10635 10637
= 1 10632
addS 17 8
law 10640
subst 10639 10631 10628 10641 10637
subst 10630 10631 10603 10638 10642
= 10626 192
refl 10625
law 10645
subst 10644 19 20 1067 10646
subst 10627 10628 10603 10643 10647
addS 18 1
law 10649
subst 10624 10625 10603 10648 10650
intro 10651
gen 10652
mp 10606 10622 10653
gen 10654
gen 10655
mp 24 10601 10656
intro 10657
+ 192 5
= 9300 10659
imp 14 10660
all 10661
= 1564 2
ind 14
= 1 3760
refl 2
law 10666
subst 10665 2 1 4993 10667
subst 10112 1 2 10668 8612
mp 10663 10664 10669
= 10233 1
s 13
+ 6 17
= 1 10673
spec 11 1 1067
spec 10 5 10675
refl 10659
law 10677
subst 10674 10659 10672 10676 10678
= 10233 192
refl 9
law 10681
subst 10680 8 13 1067 10682
subst 10671 10672 10659 10679 10683
subst 9315 9 10659 10684 10280
intro 10685
gen 10686
mp 10662 10670 10687
gen 10688
mp 16 10658 10689
intro 10690
+ 6 192
s 9300
= 10692 10693
imp 10 10694
all 10695
+ 192 0
= 10697 8609
ind 10
+ 6 0
= 10700 1
subst 9255 1 1564 10617 9277
add0 192
law 10703
subst 10701 192 8609 10702 10704
mp 10698 10699 10705
+ 167 6
= 10707 1
s 7
s 9316
= 10710 1
s 9
s 10233
= 10713 192
refl 10712
law 10715
subst 10714 9 9300 10635 10716
= 10710 192
refl 10709
law 10719
subst 10718 7 9 1067 10720
subst 10711 10712 10693 10717 10721
addS 6 1
law 10723
subst 10708 10709 10693 10722 10724
intro 10725
gen 10726
mp 10696 10706 10727
gen 10728
mp 12 10691 10729
intro 10730
+ 0 192
= 10732 192
imp 3 10733
all 10734
= 3158 0
ind 3
mp 10736 10737 3125
+ 0 6
= 10739 1
s 2
s 3760
= 10742 192
refl 10741
law 10744
subst 10743 2 1 1067 10745
addS 0 1
law 10747
subst 10740 10741 192 10746 10748
intro 10749
gen 10750
mp 10735 10738 10751
mp 4 10731 10752"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 11
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 11 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 4 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n5) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ (n16 * (Nat.succ (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n6) + n15) = (Nat.succ ((Nat.succ n5) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n5) * n14))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n6 = 0) → (n7 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n6) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n6) → False)) → False) → ((((n6 * n7) + n13) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n6 = 0) → (n8 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n6) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n6) → False)) → False) → ((((n6 * n8) + n13) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n6 = 0) → (n9 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n6) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n6) → False)) → False) → ((((n6 * n9) + n13) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n13 : Nat, (((((Nat.succ (Nat.succ 0)) * n13) + n10) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n13 : Nat, (((((Nat.succ (Nat.succ 0)) * n13) + n11) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n13 : Nat, (((((Nat.succ (Nat.succ 0)) * n13) + n12) = n9) → False)) → False) → False)) → False)) → False)) → False) → ((((n7 = 0) → (n12 = ((Nat.succ 0) * n11))) → (((((n8 = 0) → (n12 = ((Nat.succ 0) * n10))) → ((((((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = 0) → ((n11 = 0) → (n12 = 0))))) → ((((((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = 0) → ((n11 = (Nat.succ 0)) → (n12 = (Nat.succ 0)))))) → ((((((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = (Nat.succ 0)) → ((n11 = 0) → (n12 = (Nat.succ 0)))))) → ((((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = (Nat.succ 0)) → ((n11 = (Nat.succ 0)) → (n12 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n2)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n3) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = (n0 + n1))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n4) = (n0 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n4))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n5)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ (n16 * (Nat.succ (Nat.succ 0)))) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n6) + n15) = (Nat.succ ((Nat.succ n5) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n5) * n14))) + n6)))))))) → ((((n6 = 0) → (n7 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n6)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n6)) ∧ (((n6 * n7) + n13) = n0))))) → ((((n6 = 0) → (n8 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n6)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n6)) ∧ (((n6 * n8) + n13) = n1))))) → ((((n6 = 0) → (n9 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n6)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n6)) ∧ (((n6 * n9) + n13) = n2))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ (Nat.succ 0)))) → ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n13 : Nat, ((((Nat.succ (Nat.succ 0)) * n13) + n10) = n7))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ (Nat.succ 0)))) → ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n13 : Nat, ((((Nat.succ (Nat.succ 0)) * n13) + n11) = n8))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n12 = n9)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ (Nat.succ 0)))) → ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n13 : Nat, ((((Nat.succ (Nat.succ 0)) * n13) + n12) = n9))))) → (((n7 = 0) → (n12 = ((Nat.succ 0) * n11))) ∧ (((n8 = 0) → (n12 = ((Nat.succ 0) * n10))) ∧ ((((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = 0) → ((n11 = 0) → (n12 = 0))))) ∧ ((((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = 0) → ((n11 = (Nat.succ 0)) → (n12 = (Nat.succ 0)))))) ∧ ((((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = (Nat.succ 0)) → ((n11 = 0) → (n12 = (Nat.succ 0)))))) ∧ (((n7 = 0) → False) → (((n8 = 0) → False) → ((n10 = (Nat.succ 0)) → ((n11 = (Nat.succ 0)) → (n12 = 0))))))))))))))))))))))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n2)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n3) = n2))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = (n0 + n1))) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n4) = (n0 + n1)))))) → (n3 = n4))))))))) :=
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
