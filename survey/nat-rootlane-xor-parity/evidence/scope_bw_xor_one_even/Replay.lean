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
  peanis_table% "v n3
z
s 1
s 2
v n2
* 3 4
+ 5 1
= 0 6
v n0
+ 3 8
v n1
* 2 10
s 11
= 9 12
bot
imp 13 14
all 15
imp 16 14
* 8 12
+ 18 2
= 4 19
imp 20 14
all 21
imp 22 14
imp 23 14
imp 17 24
imp 25 14
s 4
+ 27 8
v n12
= 28 29
imp 30 14
all 31
imp 32 14
s 10
+ 34 8
* 27 0
s 36
= 35 37
imp 38 14
all 39
imp 40 14
v n4
* 8 37
+ 43 10
= 42 44
imp 45 14
all 46
imp 47 14
imp 48 14
imp 41 49
imp 50 14
* 10 3
s 52
+ 53 8
s 27
* 55 0
s 56
= 54 57
imp 58 14
all 59
imp 60 14
* 8 57
+ 62 52
= 42 63
imp 64 14
all 65
imp 66 14
imp 67 14
imp 61 68
imp 69 14
imp 51 70
imp 33 71
all 72
all 73
v n9
s 75
+ 76 8
v n10
s 78
* 79 10
s 80
= 77 81
imp 82 14
all 83
imp 84 14
* 8 81
+ 86 75
= 4 87
imp 88 14
all 89
imp 90 14
imp 91 14
imp 85 92
imp 93 14
imp 94 14
imp 74 95
imp 96 14
imp 97 14
imp 26 98
imp 99 14
imp 100 14
all 101
imp 102 14
imp 103 14
all 104
imp 105 14
v n6
= 107 1
v n5
= 109 1
imp 108 110
+ 2 8
v n7
= 112 113
imp 114 14
all 115
imp 116 14
v n8
= 35 118
imp 119 14
all 120
imp 121 14
* 113 107
+ 123 8
= 124 29
imp 125 14
imp 122 126
imp 127 14
imp 128 14
all 129
imp 130 14
imp 117 131
imp 132 14
imp 111 133
imp 134 14
= 42 1
imp 108 136
* 113 109
+ 138 8
= 139 2
imp 140 14
imp 122 141
imp 142 14
imp 143 14
all 144
imp 145 14
imp 117 146
imp 147 14
imp 137 148
imp 149 14
= 0 1
imp 108 151
* 113 42
+ 153 8
= 154 78
imp 155 14
imp 122 156
imp 157 14
imp 158 14
all 159
imp 160 14
imp 117 161
imp 162 14
imp 152 163
imp 164 14
= 3 1
= 4 109
imp 166 167
= 112 3
imp 169 14
all 170
imp 171 14
s 0
+ 173 8
= 174 3
imp 175 14
all 176
imp 177 14
* 3 8
+ 179 0
= 180 107
imp 181 14
all 182
imp 183 14
imp 184 14
imp 178 185
imp 186 14
imp 172 187
imp 188 14
imp 168 189
imp 190 14
= 10 42
imp 166 192
= 28 3
imp 194 14
all 195
imp 196 14
+ 179 4
= 198 109
imp 199 14
all 200
imp 201 14
imp 202 14
imp 197 203
imp 204 14
imp 172 205
imp 206 14
imp 193 207
imp 208 14
= 8 0
imp 166 210
= 35 3
imp 212 14
all 213
imp 214 14
+ 179 10
= 216 42
imp 217 14
all 218
imp 219 14
imp 220 14
imp 215 221
imp 222 14
imp 172 223
imp 224 14
imp 211 225
imp 226 14
= 8 11
imp 110 228
* 2 4
= 8 230
imp 136 231
imp 110 14
imp 136 14
= 4 1
= 10 1
= 8 1
imp 236 237
imp 235 238
imp 234 239
imp 233 240
= 10 2
= 8 2
imp 242 243
imp 235 244
imp 234 245
imp 233 246
= 4 2
imp 236 243
imp 248 249
imp 234 250
imp 233 251
imp 242 237
imp 248 253
imp 234 254
imp 233 255
imp 256 14
imp 252 257
imp 258 14
imp 259 14
imp 247 260
imp 261 14
imp 262 14
imp 241 263
imp 264 14
imp 265 14
imp 232 266
imp 267 14
imp 268 14
imp 229 269
imp 270 14
imp 227 271
imp 209 272
imp 191 273
imp 165 274
imp 150 275
imp 135 276
imp 106 277
all 278
all 279
all 280
all 281
all 282
all 283
all 284
all 285
v n11
= 124 287
imp 288 14
imp 122 289
imp 290 14
imp 291 14
all 292
imp 293 14
imp 117 294
imp 295 14
imp 111 296
imp 297 14
= 139 1
imp 299 14
imp 122 300
imp 301 14
imp 302 14
all 303
imp 304 14
imp 117 305
imp 306 14
imp 137 307
imp 308 14
= 154 75
imp 310 14
imp 122 311
imp 312 14
imp 313 14
all 314
imp 315 14
imp 117 316
imp 317 14
imp 152 318
imp 319 14
imp 320 274
imp 309 321
imp 298 322
imp 106 323
all 324
all 325
all 326
all 327
all 328
all 329
all 330
all 331
= 10 173
imp 332 333
imp 286 334
imp 7 335
all 336
all 337
all 338
all 339"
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
imp 173 108
all 216
all 217
+ 51 1
= 219 5
imp 220 89
all 221
imp 222 89
imp 223 197
all 224
= 219 6
imp 226 89
all 227
imp 228 89
all 229
s 112
= 7 231
imp 232 89
all 233
imp 234 89
* 231 1
+ 236 5
= 237 17
imp 238 89
all 239
imp 240 89
imp 241 89
imp 235 242
imp 243 89
imp 244 89
all 245
imp 246 89
all 247
all 248
= 7 112
imp 250 89
all 251
imp 252 89
+ 69 1
= 254 112
imp 255 89
imp 253 256
imp 257 89
imp 258 89
all 259
imp 260 89
imp 261 89
all 262
imp 263 89
imp 223 264
all 265
all 266
= 17 0
= 5 0
imp 268 269
= 219 112
imp 271 89
all 272
imp 273 89
= 7 127
imp 275 89
all 276
imp 277 89
* 112 17
+ 279 1
= 280 127
imp 281 89
imp 278 282
imp 283 89
imp 284 89
all 285
imp 286 89
imp 274 287
imp 288 89
imp 270 289
imp 290 89
imp 258 291
all 292
all 293
all 294
all 295
imp 269 191
= 219 17
imp 298 89
all 299
imp 300 89
imp 301 261
imp 302 89
imp 297 303
imp 304 89
imp 305 89
all 306
imp 307 89
all 308
all 309
= 1 112
imp 268 311
* 112 1
+ 313 5
= 314 127
imp 315 89
all 316
imp 317 89
imp 318 89
imp 253 319
imp 320 89
imp 274 321
imp 322 89
imp 312 323
imp 324 89
imp 258 325
all 326
all 327
all 328
all 329
= 1 17
imp 269 331
= 7 17
imp 333 89
all 334
imp 335 89
+ 70 5
= 337 112
imp 338 89
all 339
imp 340 89
imp 341 89
imp 336 342
imp 343 89
imp 301 344
imp 345 89
imp 332 346
imp 347 89
imp 348 89
all 349
imp 350 89
all 351
all 352
imp 200 336
all 354
all 355
s 127
+ 357 1
v n5
s 359
= 358 360
imp 361 89
all 362
imp 363 89
* 357 5
+ 365 112
= 366 359
* 357 1
+ 368 17
= 369 359
imp 370 204
imp 367 371
imp 364 372
all 373
all 374
all 375
all 376
all 377
all 378
+ 231 1
= 380 359
imp 381 89
all 382
imp 383 89
* 127 112
+ 385 17
= 386 359
imp 387 89
imp 384 388
imp 389 89
= 7 359
imp 391 89
all 392
imp 393 89
* 127 5
+ 395 1
= 396 359
imp 397 89
imp 394 398
imp 399 89
= 112 5
= 17 1
imp 402 89
imp 401 403
imp 404 89
imp 400 405
imp 390 406
all 407
all 408
all 409
all 410
all 411
all 412
imp 325 258
imp 291 414
imp 274 415
all 416
all 417
all 418
all 419
imp 325 255
imp 291 421
all 422
all 423
all 424
all 425
= 358 112
imp 427 89
all 428
imp 429 89
s 146
+ 431 1
= 432 148
imp 433 89
all 434
imp 435 89
imp 108 436
imp 301 437
imp 430 438
all 439
all 440
all 441
all 442
all 256
imp 444 89
imp 305 445
all 446
all 447
all 448
s 51
+ 450 1
* 51 5
s 452
= 451 453
imp 454 89
all 455
imp 456 89
* 1 453
+ 458 51
= 17 459
imp 460 89
all 461
imp 462 89
imp 463 89
imp 457 464
imp 465 89
= 169 0
imp 467 89
all 468
imp 469 89
* 168 112
s 471
= 7 472
imp 473 89
all 474
imp 475 89
* 1 472
+ 477 5
= 127 478
imp 479 89
all 480
imp 481 89
imp 482 89
imp 476 483
imp 484 89
* 5 359
s 486
+ 487 1
s 168
* 489 112
s 490
= 488 491
imp 492 89
all 493
imp 494 89
* 1 491
+ 496 486
= 127 497
imp 498 89
all 499
imp 500 89
imp 501 89
imp 495 502
imp 503 89
imp 485 504
imp 470 505
all 506
all 507
imp 466 89
imp 508 509
imp 510 89
imp 511 89
imp 466 512
imp 513 89
imp 514 89
all 515
imp 516 89
imp 517 89
all 518
imp 519 89
all 520
= 219 69
imp 522 89
all 523
imp 524 89
imp 223 525
imp 301 526
all 527
all 528
= 313 17
imp 530 89
all 531
imp 532 89
= 313 69
imp 534 89
all 535
imp 536 89
imp 533 537
all 538
all 539
all 540
= 25 69
imp 542 89
all 543
imp 544 89
imp 223 545
all 546
all 547
= 8 112
imp 549 89
all 550
imp 551 89
= 59 17
imp 553 89
all 554
imp 555 89
imp 552 556
imp 223 557
all 558
imp 121 89
imp 559 560
imp 561 89
imp 562 89
imp 223 563
imp 564 89
imp 565 89
all 566
imp 567 89
all 568
all 569
* 472 1
+ 571 5
= 572 127
imp 573 89
all 574
imp 575 89
imp 576 89
imp 476 577
imp 578 89
imp 579 485
all 580
all 581
all 582
all 583
imp 485 89
all 585
imp 586 89
all 587
all 588
all 589
* 5 5
* 5 591
s 592
= 58 593
imp 594 89
all 595
imp 596 89
imp 223 597
all 598
* 279 59
* 148 70
= 600 601
all 602
all 603
all 604
all 605
= 219 127
imp 607 89
all 608
imp 609 89
= 8 127
imp 611 89
all 612
imp 613 89
= 59 359
imp 615 89
all 616
imp 617 89
imp 614 618
imp 223 619
all 620
= 25 112
imp 622 89
all 623
imp 624 89
* 168 359
s 626
* 627 5
* 231 359
s 629
* 630 1
s 631
= 628 632
imp 633 89
all 634
imp 635 89
imp 636 89
all 637
imp 638 89
imp 336 639
imp 625 640
imp 621 641
imp 610 642
all 643
all 644
all 645
all 646
s 70
* 5 648
+ 649 1
* 17 650
s 651
s 69
* 653 648
= 652 654
all 655
all 656
all 657
= 59 112
imp 659 89
all 660
imp 661 89
imp 204 662
imp 223 663
all 664
* 6 127
s 666
* 667 1
* 231 127
s 669
* 670 17
s 671
= 668 672
imp 673 89
all 674
imp 675 89
imp 253 676
all 677
imp 678 89
all 679
imp 680 89
imp 665 681
imp 301 682
all 683
all 684
s 236
+ 279 5
* 686 687
+ 17 688
* 1 687
+ 690 17
* 691 231
+ 692 5
= 689 693
all 694
all 695
all 696
all 697
= 169 670
imp 699 89
all 700
imp 701 89
* 1 670
+ 703 17
= 359 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 702 709
imp 710 89
* 670 1
= 712 5
imp 713 89
all 714
imp 715 89
+ 359 5
= 717 704
imp 718 89
all 719
imp 720 89
imp 721 89
imp 702 722
imp 723 89
imp 716 724
imp 711 725
all 726
all 727
all 728
all 729
all 730
= 59 127
imp 732 89
all 733
imp 734 89
imp 552 735
imp 223 736
all 737
= 5 704
imp 739 89
all 740
imp 741 89
imp 742 89
imp 702 743
imp 744 89
= 169 359
imp 746 89
all 747
imp 748 89
v n6
* 168 750
s 751
= 7 752
imp 753 89
all 754
imp 755 89
v n7
* 1 752
+ 758 5
= 757 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 756 764
imp 765 89
= 112 759
imp 767 89
all 768
imp 769 89
imp 770 89
imp 756 771
imp 772 89
imp 766 773
imp 749 774
all 775
all 776
imp 777 89
imp 745 778
imp 779 89
imp 780 89
all 781
imp 782 89
imp 552 783
imp 738 784
imp 274 785
all 786
all 787
all 788
all 789
imp 485 614
all 791
all 792
all 793
all 794
= 169 231
imp 796 89
all 797
imp 798 89
+ 236 17
= 800 127
imp 801 89
all 802
imp 803 89
imp 804 89
imp 799 805
imp 806 89
= 237 127
imp 808 89
all 809
imp 810 89
imp 811 89
imp 235 812
imp 813 89
imp 814 104
imp 807 815
all 816
all 817
all 818
all 819
imp 485 579
all 821
all 822
all 823
all 824
= 7 670
imp 826 89
all 827
imp 828 89
+ 703 5
= 359 830
imp 831 89
all 832
imp 833 89
imp 834 89
imp 829 835
imp 836 89
imp 837 104
imp 711 838
all 839
all 840
all 841
all 842
all 843
= 128 5
imp 845 89
all 846
imp 847 89
* 168 127
s 849
= 7 850
imp 851 89
all 852
imp 853 89
* 1 850
+ 855 5
= 112 856
imp 857 89
all 858
imp 859 89
imp 860 89
imp 854 861
imp 862 89
imp 766 863
imp 749 864
all 865
all 866
imp 867 89
all 868
imp 869 89
imp 848 870
imp 559 871
imp 223 872
all 873
all 874
all 875
all 876
s 365
= 380 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 112
= 17 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
= 169 750
imp 892 89
all 893
imp 894 89
* 168 757
s 896
= 7 897
imp 898 89
all 899
imp 900 89
v n8
* 1 897
+ 903 5
= 902 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 901 909
imp 910 89
imp 911 485
imp 895 912
all 913
all 914
imp 915 89
imp 891 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
all 924
all 925
all 926
all 927
* 168 902
s 929
= 7 930
imp 931 89
all 932
imp 933 89
v n9
* 1 930
+ 936 5
= 935 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 934 942
imp 943 89
imp 944 766
imp 749 945
all 946
all 947
= 169 112
imp 949 89
all 950
imp 951 89
= 359 856
imp 953 89
all 954
imp 955 89
imp 956 89
imp 854 957
imp 958 89
imp 959 766
imp 952 960
imp 948 961
all 962
all 963
all 964
all 965
all 966
all 967
all 968
* 5 757
s 970
+ 971 1
= 972 491
imp 973 89
all 974
imp 975 89
+ 496 970
= 127 977
imp 978 89
all 979
imp 980 89
imp 981 89
imp 976 982
imp 983 89
imp 485 984
imp 895 985
all 986
all 987
imp 891 89
imp 988 989
imp 990 89
imp 991 89
imp 466 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 997 89
all 998
imp 999 89
s 750
= 169 1001
imp 1002 89
all 1003
imp 1004 89
imp 1005 985
all 1006
all 1007
* 112 359
s 1009
+ 1010 1
s 357
* 1012 5
s 1013
= 1011 1014
imp 1015 89
all 1016
imp 1017 89
* 1 1014
+ 1019 1009
= 17 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1018 1025
imp 1026 89
imp 1027 89
imp 1008 1028
imp 1029 89
imp 1030 89
imp 466 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1000 1039
all 1040
all 1041
all 1042
imp 1000 89
all 1044
imp 1045 89
all 1046
all 1047
= 5 112
imp 268 1049
+ 313 17
= 1051 127
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 952 1056
imp 1057 89
imp 274 1058
imp 1059 89
imp 1050 1060
imp 1061 89
imp 325 104
imp 1062 1063
all 1064
all 1065
all 1066
all 1067
imp 268 191
+ 148 1
= 1070 127
imp 1071 89
imp 278 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 274 1077
imp 1078 89
imp 1069 1079
imp 1080 89
imp 1081 104
imp 291 1082
all 1083
all 1084
all 1085
all 1086
* 5 750
s 1088
+ 1089 1
= 1090 491
imp 1091 89
all 1092
imp 1093 89
+ 496 1088
= 127 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1094 1100
imp 1101 89
imp 485 1102
imp 470 1103
all 1104
all 1105
= 380 453
imp 1107 89
all 1108
imp 1109 89
+ 458 112
= 17 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
imp 1110 1116
imp 1117 89
imp 1118 89
imp 1106 1119
imp 1120 89
imp 1121 89
imp 466 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
= 1 51
imp 1130 1131
all 1132
all 1133
= 380 1014
imp 1135 89
all 1136
imp 1137 89
+ 1019 112
= 17 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1138 1144
imp 1145 89
imp 1146 89
imp 1008 1147
imp 1148 89
imp 1149 89
imp 466 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
= 169 757
imp 1159 89
all 1160
imp 1161 89
* 5 902
s 1163
+ 1164 1
= 1165 491
imp 1166 89
all 1167
imp 1168 89
+ 496 1163
= 127 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
imp 1169 1175
imp 1176 89
imp 485 1177
imp 1162 1178
all 1179
all 1180
* 360 5
s 1182
= 380 1183
imp 1184 89
all 1185
imp 1186 89
* 1 1183
+ 1188 112
= 17 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
imp 1187 1194
imp 1195 89
imp 1196 89
imp 1181 1197
imp 1198 89
imp 1199 89
imp 466 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
* 1 112
= 5 1209
imp 1210 89
imp 1208 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1158 1216
all 1217
all 1218
all 1219
= 358 1183
imp 1221 89
all 1222
imp 1223 89
+ 1188 127
= 17 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
imp 1224 1230
imp 1231 89
imp 1232 89
imp 1181 1233
imp 1234 89
imp 1235 89
imp 466 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1208 104
imp 1244 1245
all 1246
all 1247
all 1248
all 1249
* 5 935
s 1251
+ 1252 1
= 1253 491
imp 1254 89
all 1255
imp 1256 89
+ 496 1251
= 127 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1257 1263
imp 1264 89
imp 485 1265
imp 895 1266
all 1267
all 1268
imp 1269 989
imp 1270 89
imp 1271 89
imp 466 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
+ 902 750
= 169 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 1266
all 1286
all 1287
* 359 112
s 1289
+ 1290 1
+ 750 127
s 1292
* 1293 5
s 1294
= 1291 1295
imp 1296 89
all 1297
imp 1298 89
* 1 1295
+ 1300 1289
= 17 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1299 1306
imp 1307 89
imp 1308 89
imp 1288 1309
imp 1310 89
imp 1311 89
imp 466 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1280 1320
all 1321
all 1322
imp 1000 1323
all 1324
all 1325
all 1326
= 112 0
imp 1328 269
= 147 359
imp 1330 89
imp 394 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 610 1336
imp 1337 89
imp 1329 1338
imp 1339 89
= 1070 17
imp 1341 89
imp 278 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 274 1347
imp 1348 89
imp 1069 1349
imp 1350 89
= 279 0
imp 1352 191
= 219 385
imp 1354 89
all 1355
imp 1356 89
* 359 127
= 7 1358
imp 1359 89
all 1360
imp 1361 89
* 385 5
+ 1363 1
= 1364 359
imp 1365 89
imp 1362 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1357 1371
imp 1372 89
imp 1353 1373
imp 1374 89
imp 1351 1375
imp 1340 1376
imp 274 1377
imp 610 1378
all 1379
all 1380
all 1381
all 1382
all 1383
imp 1000 223
all 1385
all 1386
imp 223 1387
all 1388
v n12
= 169 1390
imp 1391 89
all 1392
imp 1393 89
* 5 450
s 1395
+ 1396 1
= 1397 491
imp 1398 89
all 1399
imp 1400 89
+ 496 1395
= 127 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1401 1407
imp 1408 89
imp 485 1409
imp 1394 1410
all 1411
all 1412
s 902
+ 1414 1
v n10
s 1416
* 1417 5
s 1418
= 1415 1419
imp 1420 89
all 1421
imp 1422 89
* 1 1419
+ 1424 902
= 17 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1423 1430
imp 1431 89
imp 1432 89
imp 1413 1433
imp 1434 89
imp 1435 89
imp 466 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
= 359 0
= 127 0
imp 1445 1446
= 219 750
imp 1448 89
all 1449
imp 1450 89
= 7 757
imp 1452 89
all 1453
imp 1454 89
* 750 359
+ 1456 1
= 1457 935
imp 1458 89
imp 1455 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1451 1464
imp 1465 89
imp 1447 1466
imp 1467 89
v n11
= 169 1469
imp 1470 89
all 1471
imp 1472 89
imp 1473 1410
all 1474
all 1475
+ 1001 1
s 935
* 1478 5
s 1479
= 1477 1480
imp 1481 89
all 1482
imp 1483 89
* 1 1480
+ 1485 750
= 17 1486
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
imp 1484 1491
imp 1492 89
imp 1493 89
imp 1476 1494
imp 1495 89
imp 1496 89
imp 466 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1328 268
+ 385 1
= 1507 359
imp 1508 89
imp 394 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 610 1514
imp 1515 89
imp 1506 1516
imp 1517 89
+ 1390 1469
= 169 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 1410
all 1524
all 1525
+ 1416 935
s 1527
* 1528 5
s 1529
= 358 1530
imp 1531 89
all 1532
imp 1533 89
* 1 1530
+ 1535 127
= 17 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
imp 1534 1541
imp 1542 89
imp 1543 89
imp 1526 1544
imp 1545 89
imp 1546 89
imp 466 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
= 254 935
imp 1556 89
imp 253 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 301 1562
imp 1563 89
imp 297 1564
imp 1565 89
imp 1566 402
imp 1555 1567
imp 1518 1568
imp 1505 1569
imp 1468 1570
imp 1444 1571
all 1572
all 1573
all 1574
all 1575
all 1576
all 1577
all 1578
all 1579
all 1580
= 169 902
imp 1582 89
all 1583
imp 1584 89
imp 1585 1410
all 1586
all 1587
+ 360 1
* 1001 5
s 1590
= 1589 1591
imp 1592 89
all 1593
imp 1594 89
* 1 1591
+ 1596 359
= 17 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1595 1602
imp 1603 89
imp 1604 89
imp 1588 1605
imp 1606 89
imp 1607 89
imp 466 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
= 280 750
imp 1617 89
imp 278 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 274 1623
imp 1624 89
imp 270 1625
imp 1626 89
= 1070 359
imp 1628 89
imp 278 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 274 1634
imp 1635 89
imp 1069 1636
imp 1637 89
v n15
+ 1639 1469
= 169 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 1410
all 1645
all 1646
v n13
+ 1648 935
s 1649
* 1650 5
s 1651
= 1415 1652
imp 1653 89
all 1654
imp 1655 89
* 1 1652
+ 1657 902
= 17 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1656 1663
imp 1664 89
imp 1665 89
imp 1647 1666
imp 1667 89
imp 1668 89
imp 466 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
= 1457 1648
imp 1678 89
imp 1455 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1451 1684
imp 1685 89
imp 1447 1686
imp 1687 89
= 450 0
= 112 127
imp 1689 1690
= 219 450
imp 1692 89
all 1693
imp 1694 89
= 358 450
imp 1696 89
all 1697
imp 1698 89
* 450 1
+ 1700 127
= 1701 359
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1699 1706
imp 1707 89
imp 1695 1708
imp 1709 89
imp 1691 1710
imp 1711 89
= 1589 1652
imp 1713 89
all 1714
imp 1715 89
+ 1657 359
= 17 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1716 1722
imp 1723 89
imp 1724 89
imp 1647 1725
imp 1726 89
imp 1727 89
imp 466 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
= 280 1390
imp 1737 89
imp 278 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 274 1743
imp 1744 89
imp 270 1745
imp 1746 89
= 1 5
imp 1689 1748
= 7 450
imp 1750 89
all 1751
imp 1752 89
+ 1700 5
= 1754 17
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 1753 1759
imp 1760 89
imp 1695 1761
imp 1762 89
imp 1749 1763
imp 1764 89
= 112 1
imp 1765 1766
imp 1747 1767
imp 1736 1768
imp 1712 1769
imp 1688 1770
imp 1677 1771
all 1772
all 1773
all 1774
all 1775
all 1776
all 1777
all 1778
= 1415 1480
imp 1780 89
all 1781
imp 1782 89
+ 1485 902
= 17 1784
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1783 1789
imp 1790 89
imp 1791 89
imp 1476 1792
imp 1793 89
imp 1794 89
imp 466 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
= 1589 1480
imp 1804 89
all 1805
imp 1806 89
+ 1485 359
= 17 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1807 1813
imp 1814 89
imp 1815 89
imp 1476 1816
imp 1817 89
imp 1818 89
imp 466 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
= 280 902
imp 1828 89
imp 278 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 274 1834
imp 1835 89
imp 270 1836
imp 1837 89
imp 1838 1767
imp 1827 1839
imp 1712 1840
imp 1468 1841
imp 1803 1842
all 1843
all 1844
all 1845
all 1846
all 1847
all 1848
all 1849
imp 1779 1850
imp 1638 1851
imp 1627 1852
imp 1616 1853
all 1854
all 1855
all 1856
all 1857
all 1858
all 1859
= 169 51
imp 1861 89
all 1862
imp 1863 89
imp 1864 505
all 1865
all 1866
* 450 5
s 1868
= 380 1869
imp 1870 89
all 1871
imp 1872 89
* 1 1869
+ 1874 112
= 17 1875
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 1873 1880
imp 1881 89
imp 1882 89
imp 1867 1883
imp 1884 89
imp 1885 89
imp 466 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
all 1894
= 25 51
imp 1896 89
all 1897
imp 1898 89
= 0 0
imp 1899 1900
imp 191 1900
= 451 17
imp 1903 89
all 1904
imp 1905 89
imp 470 985
all 1907
all 1908
imp 1909 1119
imp 1910 89
imp 1911 89
imp 466 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
* 5 112
= 169 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 204 1926
imp 1927 89
imp 1928 89
imp 1920 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 223 1934
imp 1906 1935
imp 1936 89
imp 1902 1937
imp 1938 89
imp 1939 89
imp 1901 1940
imp 1941 89
imp 336 1942
all 1943
all 1944
= 451 112
imp 1946 89
all 1947
imp 1948 89
= 113 51
imp 1950 89
all 1951
imp 1952 89
imp 1953 191
imp 895 1178
all 1955
all 1956
imp 1957 989
imp 1958 89
imp 1959 89
imp 466 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
* 5 127
= 380 1969
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 552 1974
imp 1975 89
imp 1976 89
imp 1968 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 301 1982
imp 1949 1983
imp 1984 89
imp 297 1985
imp 1986 89
imp 1987 89
imp 1954 1988
imp 1989 89
imp 1990 1982
imp 301 1991
imp 1949 1992
all 1993
all 1994
all 1995
imp 186 89
imp 1997 204
all 1998
all 1999
= 451 127
imp 2001 89
all 2002
imp 2003 89
= 128 51
imp 2005 89
all 2006
imp 2007 89
imp 2008 269
imp 1162 1266
all 2010
all 2011
imp 2012 1197
imp 2013 89
imp 2014 89
imp 466 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
= 358 486
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 614 2028
imp 2029 89
imp 2030 89
imp 2023 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 274 2036
imp 2004 2037
imp 2038 89
imp 270 2039
imp 2040 89
imp 2041 89
imp 2009 2042
imp 2043 89
imp 1973 2044
imp 552 2045
imp 1968 2046
imp 274 2047
imp 2004 2048
all 2049
all 2050
all 2051
all 2052
imp 1953 269
imp 191 269
= 169 1969
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
imp 204 2060
imp 2061 89
imp 2062 89
imp 1208 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 223 2068
imp 1949 2069
imp 2070 89
imp 2055 2071
imp 2072 89
imp 2073 89
imp 2054 2074
imp 2075 89
imp 1000 2076
imp 1949 2077
all 2078
all 2079
all 2080
= 451 5
imp 2082 89
all 2083
imp 2084 89
= 6 0
imp 2086 191
= 219 168
imp 2088 89
all 2089
imp 2090 89
= 8 231
imp 2092 89
all 2093
imp 2094 89
s 231
+ 2096 1
= 2097 1969
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2095 2102
imp 2103 89
imp 2104 89
imp 1968 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2091 2110
imp 1949 2111
imp 2112 89
imp 2087 2113
imp 2114 89
imp 2115 89
imp 1954 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
all 2121
imp 2085 2122
all 2123
= 8 51
imp 2125 89
all 2126
imp 2127 89
imp 2128 1900
imp 1900 1900
= 219 0
imp 2131 89
all 2132
imp 2133 89
= 8 0
imp 2135 89
all 2136
imp 2137 89
* 5 17
= 219 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2138 2144
imp 2145 89
imp 2146 89
imp 1130 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2134 2152
imp 2085 2153
imp 2154 89
imp 2130 2155
imp 2156 89
imp 2157 89
imp 2129 2158
imp 2159 89
all 2160
imp 1899 1942
all 2162
all 2163
imp 1990 89
all 2165
imp 2166 89
all 2167
all 2168
imp 1689 1131
= 1754 51
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 1753 2175
imp 2176 89
imp 1695 2177
imp 2178 89
imp 2170 2179
imp 2180 89
imp 2181 1131
all 2182
= 70 5
imp 2184 89
all 2185
imp 2186 89
imp 192 108
imp 2187 2188
all 2189
all 2190
imp 1585 1266
all 2192
all 2193
= 358 1591
imp 2195 89
all 2196
imp 2197 89
+ 1596 127
= 17 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2198 2204
imp 2205 89
imp 2206 89
imp 2194 2207
imp 2208 89
imp 2209 89
imp 466 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2023 2187
imp 2218 2219
imp 132 2220
all 2221
all 2222
all 2223
all 2224
all 2225
= 219 359
imp 2227 89
all 2228
imp 2229 89
imp 2023 108
imp 2218 2231
imp 132 2232
imp 2230 2233
all 2234
all 2235
all 2236
all 2237
all 2238
= 451 359
imp 2240 89
all 2241
imp 2242 89
+ 359 1
= 2244 51
imp 2245 89
all 2246
imp 2247 89
imp 2248 268
* 5 1416
s 2250
+ 2251 1
= 2252 491
imp 2253 89
all 2254
imp 2255 89
+ 496 2250
= 127 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2256 2262
imp 2263 89
imp 485 2264
imp 1585 2265
all 2266
all 2267
= 380 1591
imp 2269 89
all 2270
imp 2271 89
+ 1596 112
= 17 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2272 2278
imp 2279 89
imp 2280 89
imp 2268 2281
imp 2282 89
imp 2283 89
imp 466 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
= 8 359
imp 2293 89
all 2294
imp 2295 89
= 1589 1088
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2296 2301
imp 2302 89
imp 2303 89
imp 2292 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 610 2309
imp 2243 2310
imp 2311 89
imp 1506 2312
imp 2313 89
imp 2314 89
imp 2249 2315
imp 2316 89
= 380 17
imp 2318 89
all 2319
imp 2320 89
= 358 5
imp 2322 89
all 2323
imp 2324 89
imp 1280 2325
imp 2321 2326
imp 2317 2327
imp 610 2328
imp 2243 2329
all 2330
all 2331
all 2332
all 2333
all 2334
imp 614 625
imp 1280 2336
imp 2317 2337
imp 2243 2338
all 2339
all 2340
all 2341
all 2342
all 2343
imp 2243 2328
all 2345
all 2346
all 2347
all 2348
all 2349
s 133
+ 2351 1
= 2352 135
imp 2353 89
all 2354
imp 2355 89
imp 108 2356
imp 430 2357
all 2358
all 2359
all 2360
all 2361
* 17 6
= 380 2363
imp 2364 89
all 2365
imp 2366 89
imp 305 2367
imp 301 2368
all 2369
all 2370
all 2371
all 1072
imp 2373 89
imp 204 2374
imp 2374 204
imp 2376 89
imp 2375 2377
imp 2378 89
imp 291 2379
imp 274 2380
all 2381
all 2382
all 2383
all 2384
imp 1280 614
imp 625 2386
imp 2317 2387
imp 610 2388
imp 2243 2389
all 2390
all 2391
all 2392
all 2393
all 2394
imp 2138 191
all 2396
imp 1990 191
imp 1953 2398
all 2399
all 2400
all 2401
all 2389
all 2403
all 2404
all 2405
all 2406
imp 269 89
= 451 51
imp 2409 89
all 2410
imp 2411 89
imp 2412 191
= 451 450
imp 2414 89
all 2415
imp 2416 89
imp 895 1410
all 2418
all 2419
imp 2420 989
imp 2421 89
imp 2422 89
imp 466 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
= 380 1395
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 552 2436
imp 2437 89
imp 2438 89
imp 2431 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 301 2444
imp 2417 2445
imp 2446 89
imp 297 2447
imp 2448 89
imp 2449 89
imp 2413 2450
imp 2451 89
= 280 359
imp 2453 89
imp 278 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 274 2459
imp 2460 89
imp 270 2461
imp 2462 89
imp 1765 1131
imp 2463 2464
imp 1616 2465
all 2466
all 2467
all 2468
imp 2452 2469
imp 2408 2470
all 2471
all 2472
imp 1765 191
imp 2463 2474
imp 1616 2475
all 2476
all 2477
all 2478
all 2479
imp 2480 191
all 2481
= 337 0
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 336 2487
imp 2488 89
imp 301 2489
imp 2490 89
imp 297 2491
imp 2492 89
imp 2493 191
all 2494
all 2495
= 254 0
imp 2497 89
imp 253 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 301 2503
imp 2504 89
imp 297 2505
imp 2506 89
imp 2507 191
all 2508
all 2509
= 1457 0
imp 2511 89
imp 1455 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 1451 2517
imp 2518 89
imp 1447 2519
imp 2520 89
imp 2521 1841
imp 1803 2522
all 2523
all 2524
all 2525
all 2526
all 2527
all 2528
all 2529
= 0 1
imp 2530 2531
all 2532
imp 1850 104
all 2534
all 2535
= 5 757
imp 268 2537
imp 1328 2538
= 17 51
= 5 750
imp 2540 2541
imp 1328 2542
= 112 51
= 5 359
imp 268 2545
imp 2544 2546
= 5 127
imp 2540 2548
imp 2544 2549
imp 2550 89
imp 2547 2551
imp 2552 89
imp 2553 89
imp 2543 2554
imp 2555 89
imp 2556 89
imp 2539 2557
imp 2558 89
= 1 757
imp 268 2560
imp 1328 2561
= 1 750
imp 2540 2563
imp 1328 2564
= 1 359
imp 268 2566
imp 2544 2567
= 1 127
imp 2540 2569
imp 2544 2570
imp 2571 89
imp 2568 2572
imp 2573 89
imp 2574 89
imp 2565 2575
imp 2576 89
imp 2577 89
imp 2562 2578
imp 2579 89
imp 2580 104
imp 2559 2581
imp 1953 2582
imp 2008 2583
all 2584
all 2585
all 2586
all 2587
all 2588
all 2589
all 2590
all 2591
= 902 0
= 17 127
imp 1689 2594
= 380 450
imp 2596 89
all 2597
imp 2598 89
+ 1700 112
= 2600 359
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 2599 2605
imp 2606 89
imp 1695 2607
imp 2608 89
imp 2595 2609
imp 2610 89
imp 1689 1049
= 169 450
imp 2613 89
all 2614
imp 2615 89
+ 1700 17
= 2617 127
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
imp 2616 2622
imp 2623 89
imp 1695 2624
imp 2625 89
imp 2612 2626
imp 2627 89
* 757 5
= 1 2629
imp 1446 2630
* 750 17
= 1 2632
imp 1328 2633
imp 1446 89
imp 1328 89
= 1 902
imp 269 2637
imp 268 2638
imp 2636 2639
imp 2635 2640
= 5 51
imp 2642 2560
imp 268 2643
imp 2636 2644
imp 2635 2645
imp 269 2563
imp 2540 2647
imp 2636 2648
imp 2635 2649
imp 2642 2566
imp 2540 2651
imp 2636 2652
imp 2635 2653
imp 2654 89
imp 2650 2655
imp 2656 89
imp 2657 89
imp 2646 2658
imp 2659 89
imp 2660 89
imp 2641 2661
imp 2662 89
imp 2663 89
imp 2634 2664
imp 2665 89
imp 2666 89
imp 2631 2667
imp 2668 89
imp 2652 89
imp 2648 2670
imp 2671 89
imp 2672 89
imp 2644 2673
imp 2674 89
imp 2675 89
imp 2639 2676
imp 2677 89
imp 2669 2678
imp 2628 2679
imp 2611 2680
imp 2593 2681
all 2682
all 2683
all 2684
all 2685
all 2686
all 2687
all 2688
all 2689
all 2690
= 51 0
imp 2692 191
= 219 51
imp 2694 89
all 2695
imp 2696 89
= 7 51
imp 2698 89
all 2699
imp 2700 89
+ 452 1
= 2702 17
imp 2703 89
imp 2701 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2697 2709
imp 2710 89
imp 2693 2711
imp 2712 89
imp 2713 1748
all 2714
all 2715
+ 1868 17
= 1 2717
imp 1689 2718
* 450 17
+ 2720 112
= 1754 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 1753 2726
imp 2727 89
imp 1695 2728
imp 2729 89
imp 2719 2730
imp 2731 89
imp 2732 331
all 2733
imp 1899 2734
all 2735
all 2736
+ 1478 1
= 2738 1419
imp 2739 89
all 2740
imp 2741 89
+ 1424 935
= 17 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 2742 2748
imp 2749 89
imp 2750 89
imp 1413 2751
imp 2752 89
imp 2753 89
imp 466 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
= 750 0
imp 2763 1445
= 219 757
imp 2765 89
all 2766
imp 2767 89
= 7 902
imp 2769 89
all 2770
imp 2771 89
* 757 750
+ 2773 1
= 2774 1639
imp 2775 89
imp 2772 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2768 2781
imp 2782 89
imp 2764 2783
imp 2784 89
imp 2763 1446
* 757 359
+ 2787 1
v n14
= 2788 2789
imp 2790 89
imp 2772 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2768 2796
imp 2797 89
imp 2786 2798
imp 2799 89
imp 2763 1328
* 757 127
+ 2802 1
= 2803 1648
imp 2804 89
imp 2772 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2768 2810
imp 2811 89
imp 2801 2812
imp 2813 89
= 17 359
imp 1689 2815
= 2600 750
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 2599 2821
imp 2822 89
imp 1695 2823
imp 2824 89
imp 2816 2825
imp 2826 89
imp 1689 2548
= 2617 359
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
imp 2616 2833
imp 2834 89
imp 1695 2835
imp 2836 89
imp 2828 2837
imp 2838 89
imp 1689 311
= 1754 127
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 1753 2845
imp 2846 89
imp 1695 2847
imp 2848 89
imp 2840 2849
imp 2850 89
v n17
* 2852 5
= 1 2853
imp 1445 2854
v n16
* 2856 17
= 1 2857
imp 1446 2858
imp 1445 89
v n18
= 1 2861
imp 269 2862
imp 268 2863
imp 2635 2864
imp 2860 2865
= 1 2852
imp 2642 2867
imp 268 2868
imp 2635 2869
imp 2860 2870
= 1 2856
imp 269 2872
imp 2540 2873
imp 2635 2874
imp 2860 2875
= 1 1639
imp 2642 2877
imp 2540 2878
imp 2635 2879
imp 2860 2880
imp 2881 89
imp 2876 2882
imp 2883 89
imp 2884 89
imp 2871 2885
imp 2886 89
imp 2887 89
imp 2866 2888
imp 2889 89
imp 2890 89
imp 2859 2891
imp 2892 89
imp 2893 89
imp 2855 2894
imp 2895 89
imp 2851 2896
imp 2839 2897
imp 2827 2898
imp 2814 2899
imp 2800 2900
imp 2785 2901
imp 2762 2902
all 2903
all 2904
all 2905
all 2906
all 2907
all 2908
all 2909
all 2910
* 450 1639
+ 2912 1469
= 2774 2913
imp 2914 89
imp 2772 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2768 2920
imp 2921 89
imp 2764 2922
imp 2923 89
* 450 2789
+ 2925 1416
= 2788 2926
imp 2927 89
imp 2772 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2768 2933
imp 2934 89
imp 2786 2935
imp 2936 89
= 2803 1390
imp 2938 89
imp 2772 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2768 2944
imp 2945 89
imp 2801 2946
imp 2947 89
imp 2948 2899
imp 2937 2949
imp 2924 2950
imp 2762 2951
all 2952
all 2953
all 2954
all 2955
all 2956
all 2957
all 2958
all 2959
= 1416 0
= 1 1416
imp 269 2962
imp 268 2963
= 1 935
imp 2642 2965
imp 268 2966
imp 2540 2638
imp 2540 2643
imp 2969 89
imp 2968 2970
imp 2971 89
imp 2972 89
imp 2967 2973
imp 2974 89
imp 2975 89
imp 2964 2976
imp 2977 89
imp 470 1410
all 2979
all 2980
= 1415 453
imp 2982 89
all 2983
imp 2984 89
+ 458 902
= 17 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
imp 2985 2991
imp 2992 89
imp 2993 89
imp 2981 2994
imp 2995 89
imp 2996 89
imp 466 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
= 1457 1416
imp 3006 89
imp 1455 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 1451 3012
imp 3013 89
imp 1447 3014
imp 3015 89
= 1589 453
imp 3017 89
all 3018
imp 3019 89
+ 458 359
= 17 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3020 3026
imp 3027 89
imp 3028 89
imp 2981 3029
imp 3030 89
imp 3031 89
imp 466 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
* 450 1469
+ 3041 757
= 280 3042
imp 3043 89
imp 278 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 274 3049
imp 3050 89
imp 270 3051
imp 3052 89
imp 3053 1767
imp 3040 3054
imp 1712 3055
imp 3016 3056
imp 3005 3057
all 3058
all 3059
all 3060
all 3061
all 3062
all 3063
imp 2978 3064
imp 2961 3065
imp 2960 3066
imp 2911 3067
imp 2128 3068
imp 1899 3069
imp 1953 3070
all 3071
all 3072
all 3073
all 3074
all 3075
all 3076
all 3077
all 3078
all 3079
all 3080
all 3081
* 902 17
= 5 3083
imp 1445 3084
* 757 112
= 5 3086
imp 1446 3087
= 5 935
imp 268 3089
imp 1328 3090
imp 2635 3091
imp 2860 3092
= 5 902
imp 2540 3094
imp 1328 3095
imp 2635 3096
imp 2860 3097
imp 2544 2538
imp 2635 3099
imp 2860 3100
imp 2544 2542
imp 2635 3102
imp 2860 3103
imp 3104 89
imp 3101 3105
imp 3106 89
imp 3107 89
imp 3098 3108
imp 3109 89
imp 3110 89
imp 3093 3111
imp 3112 89
imp 3113 89
imp 3088 3114
imp 3115 89
imp 3116 89
imp 3085 3117
imp 3118 89
= 1 3083
imp 1445 3120
= 1 3086
imp 1446 3122
imp 268 2965
imp 1328 3124
imp 2635 3125
imp 2860 3126
imp 2540 2637
imp 1328 3128
imp 2635 3129
imp 2860 3130
imp 2544 2561
imp 2635 3132
imp 2860 3133
imp 2544 2564
imp 2635 3135
imp 2860 3136
imp 3137 89
imp 3134 3138
imp 3139 89
imp 3140 89
imp 3131 3141
imp 3142 89
imp 3143 89
imp 3127 3144
imp 3145 89
imp 3146 89
imp 3123 3147
imp 3148 89
imp 3149 89
imp 3121 3150
imp 3151 89
imp 3152 104
imp 3119 3153
imp 1953 3154
imp 2008 3155
all 3156
all 3157
all 3158
all 3159
all 3160
all 3161
all 3162
all 3163
all 3164
all 3165
s 757
= 169 3167
imp 3168 89
all 3169
imp 3170 89
imp 3171 1178
all 3172
all 3173
s 360
* 3175 5
s 3176
= 380 3177
imp 3178 89
all 3179
imp 3180 89
* 1 3177
+ 3182 112
= 17 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 3181 3188
imp 3189 89
imp 3190 89
imp 3174 3191
imp 3192 89
imp 3193 89
imp 466 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
= 1 1921
imp 3202 3203
imp 1244 3204
all 3205
all 3206
all 3207
all 3208
= 254 127
imp 3210 89
imp 253 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 301 3216
imp 3217 89
imp 297 3218
imp 3219 89
= 1868 0
imp 3221 191
= 219 2720
imp 3223 89
all 3224
imp 3225 89
* 450 112
= 7 3227
imp 3228 89
all 3229
imp 3230 89
* 2720 5
+ 3232 1
* 450 127
+ 3234 112
= 3233 3235
imp 3236 89
imp 3231 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3226 3242
imp 3243 89
imp 3222 3244
imp 3245 89
imp 3220 3246
imp 301 3247
imp 1953 3248
all 3249
all 3250
all 3251
all 3252
s 1648
= 169 3254
imp 3255 89
all 3256
imp 3257 89
imp 3258 1410
all 3259
all 3260
s 1469
s 3262
* 3263 5
s 3264
= 1415 3265
imp 3266 89
all 3267
imp 3268 89
* 1 3265
+ 3270 902
= 17 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 3269 3276
imp 3277 89
imp 3278 89
imp 3261 3279
imp 3280 89
imp 3281 89
imp 466 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
* 450 757
+ 3291 902
= 1457 3292
imp 3293 89
imp 1455 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 1451 3299
imp 3300 89
imp 1447 3301
imp 3302 89
= 169 1648
imp 3304 89
all 3305
imp 3306 89
imp 3307 1410
all 3308
all 3309
* 3262 5
s 3311
= 1589 3312
imp 3313 89
all 3314
imp 3315 89
* 1 3312
+ 3317 359
= 17 3318
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
imp 3316 3323
imp 3324 89
imp 3325 89
imp 3310 3326
imp 3327 89
imp 3328 89
imp 466 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
= 280 757
imp 3338 89
imp 278 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 274 3344
imp 3345 89
imp 270 3346
imp 3347 89
imp 3348 1767
imp 3337 3349
imp 1712 3350
imp 3303 3351
imp 3290 3352
all 3353
all 3354
all 3355
all 3356
all 3357
all 3358
imp 1899 3359
all 3360
all 3361
all 3362
= 2774 2856
imp 3364 89
imp 2772 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 2768 3370
imp 3371 89
imp 2764 3372
imp 3373 89
= 2788 1639
imp 3375 89
imp 2772 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 2768 3381
imp 3382 89
imp 2786 3383
imp 3384 89
= 2803 2789
imp 3386 89
imp 2772 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 2768 3392
imp 3393 89
imp 2801 3394
imp 3395 89
* 2861 5
= 1 3397
imp 1445 3398
* 2852 17
= 1 3400
imp 1446 3401
v n19
= 1 3403
imp 269 3404
imp 268 3405
imp 2635 3406
imp 2860 3407
imp 2642 2862
imp 268 3409
imp 2635 3410
imp 2860 3411
imp 269 2867
imp 2540 3413
imp 2635 3414
imp 2860 3415
imp 2642 2872
imp 2540 3417
imp 2635 3418
imp 2860 3419
imp 3420 89
imp 3416 3421
imp 3422 89
imp 3423 89
imp 3412 3424
imp 3425 89
imp 3426 89
imp 3408 3427
imp 3428 89
imp 3429 89
imp 3402 3430
imp 3431 89
imp 3432 89
imp 3399 3433
imp 3434 89
imp 2851 3435
imp 2839 3436
imp 2827 3437
imp 3396 3438
imp 3385 3439
imp 3374 3440
imp 2762 3441
all 3442
all 3443
all 3444
all 3445
all 3446
all 3447
all 3448
all 3449
* 450 2856
+ 3451 1390
= 2774 3452
imp 3453 89
imp 2772 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 2768 3459
imp 3460 89
imp 2764 3461
imp 3462 89
= 2788 2913
imp 3464 89
imp 2772 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 2768 3470
imp 3471 89
imp 2786 3472
imp 3473 89
imp 2814 3438
imp 3474 3475
imp 3463 3476
imp 2762 3477
all 3478
all 3479
all 3480
all 3481
all 3482
all 3483
all 3484
all 3485
= 169 3262
imp 3487 89
all 3488
imp 3489 89
imp 3490 1410
all 3491
all 3492
s 1478
* 3494 5
s 3495
= 1415 3496
imp 3497 89
all 3498
imp 3499 89
* 1 3496
+ 3501 902
= 17 3502
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
imp 3500 3507
imp 3508 89
imp 3509 89
imp 3493 3510
imp 3511 89
imp 3512 89
imp 466 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
= 1457 1469
imp 3522 89
imp 1455 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 1451 3528
imp 3529 89
imp 1447 3530
imp 3531 89
= 1589 3496
imp 3533 89
all 3534
imp 3535 89
+ 3501 359
= 17 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 3536 3542
imp 3543 89
imp 3544 89
imp 3493 3545
imp 3546 89
imp 3547 89
imp 466 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
* 450 1390
+ 3557 902
= 280 3558
imp 3559 89
imp 278 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 274 3565
imp 3566 89
imp 270 3567
imp 3568 89
imp 3569 1767
imp 3556 3570
imp 1712 3571
imp 3532 3572
imp 3521 3573
all 3574
all 3575
all 3576
all 3577
all 3578
all 3579
imp 3486 3580
imp 3450 3581
imp 1899 3582
imp 1953 3583
imp 2008 3584
all 3585
all 3586
all 3587
all 3588
all 3589
all 3590
all 3591
all 3592
all 3593
all 3594
all 3595
all 3596
+ 3234 1
= 112 3598
imp 2978 3599
imp 2961 3600
imp 2960 3601
imp 2911 3602
imp 2128 3603
imp 1899 3604
imp 1953 3605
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
= 2774 1416
imp 3618 89
imp 2772 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 2768 3624
imp 3625 89
imp 2764 3626
imp 3627 89
= 2788 0
imp 3629 89
imp 2772 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 2768 3635
imp 3636 89
imp 2786 3637
imp 3638 89
= 2803 935
imp 3640 89
imp 2772 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 2768 3646
imp 3647 89
imp 2801 3648
imp 3649 89
* 1390 5
= 1 3651
imp 1445 3652
* 1469 17
= 1 3654
imp 1446 3655
= 1 1648
imp 269 3657
imp 268 3658
imp 2635 3659
imp 2860 3660
= 1 1390
imp 2642 3662
imp 268 3663
imp 2635 3664
imp 2860 3665
= 1 1469
imp 269 3667
imp 2540 3668
imp 2635 3669
imp 2860 3670
imp 2642 2962
imp 2540 3672
imp 2635 3673
imp 2860 3674
imp 3675 89
imp 3671 3676
imp 3677 89
imp 3678 89
imp 3666 3679
imp 3680 89
imp 3681 89
imp 3661 3682
imp 3683 89
imp 3684 89
imp 3656 3685
imp 3686 89
imp 3687 89
imp 3653 3688
imp 3689 89
imp 2851 3690
imp 2839 3691
imp 2827 3692
imp 3650 3693
imp 3639 3694
imp 3628 3695
imp 2762 3696
all 3697
all 3698
all 3699
all 3700
all 3701
all 3702
all 3703
all 3704
imp 2544 1748
imp 3705 3706
all 3707
all 3708
all 3709
all 3710
all 3711
all 3712
+ 1700 51
+ 1868 51
= 3715 1
+ 2720 51
+ 3227 51
= 3718 193
+ 2720 0
hyp
refl 112
law 3722
subst 2569 112 3720 3721 3723
= 3718 1
+ 17 17
+ 51 3726
s 3720
+ 3227 0
s 3729
= 1 3730
= 3730 1
+ 3726 51
+ 112 112
+ 3734 51
= 3735 1
+ 51 17
+ 17 3737
+ 112 219
+ 51 113
= 3739 3740
+ 127 8
+ 5 128
= 3742 3743
all 3744
spec 34 17 3721
spec 3745 51 3746
spec 3741 17 3747
+ 17 51
+ 17 3749
+ 112 51
+ 112 3751
= 3752 113
+ 1 112
= 113 3754
spec 15 17 3721
spec 3755 51 3756
refl 3750
law 3758
subst 3753 3749 3737 3757 3759
+ 3734 1
+ 112 113
= 3761 3762
+ 127 5
+ 3764 1
= 3765 3742
all 3766
spec 23 17 3721
spec 3767 17 3768
spec 3763 51 3769
subst 3736 3750 3738 3760 3770
subst 3736 3738 3727 3748 3771
s 3726
= 1 3735
+ 3726 0
s 3775
+ 3734 0
s 3777
= 3778 193
add0 3726
law 3780
refl 3776
law 3782
subst 3779 3775 3726 3781 3783
addS 3726 0
law 3785
subst 3736 3776 3773 3784 3786
refl 3733
law 3788
subst 3774 3733 3773 3787 3789
= 3730 193
= 3729 1
+ 1 0
= 3729 3793
= 3227 1
+ 51 51
* 3796 17
* 3796 112
= 3798 1
* 51 17
+ 3800 3800
* 51 112
+ 3802 3802
= 3803 1
+ 17 3800
+ 112 3802
= 3806 113
spec 56 17 3721
refl 3805
law 3809
subst 3807 3800 17 3808 3810
+ 1 3802
= 3803 3812
refl 3801
law 3814
subst 3813 3800 17 3808 3815
subst 3804 3805 3726 3811 3816
* 3796 1
+ 55 55
= 3818 3819
+ 51 5
* 3821 1
+ 55 59
= 3822 3823
all 3824
spec 80 51 3721
spec 3825 51 3826
spec 3820 17 3827
subst 3799 3801 3726 3817 3828
= 3227 1209
= 1 3796
= 3796 1
+ 51 0
s 3833
= 3834 193
add0 51
law 3836
refl 3834
law 3838
subst 3835 3833 51 3837 3839
addS 51 0
law 3841
subst 3832 3834 450 3840 3842
refl 3796
law 3844
subst 3831 3796 450 3843 3845
refl 2720
law 3847
subst 3830 450 3796 3846 3848
subst 3795 3797 3726 3829 3849
refl 3720
law 3851
subst 3794 2720 3726 3850 3852
subst 3792 3775 3726 3781 3853
refl 3728
law 3855
subst 3791 3720 3726 3854 3856
subst 3732 3773 3733 3790 3857
subst 3732 3733 3727 3772 3858
subst 3731 3728 3727 3859 3856
+ 1 51
= 3718 3861
refl 3717
law 3863
subst 3862 2720 3726 3850 3864
subst 3725 3733 3727 3772 3865
subst 3725 3727 3728 3860 3866
subst 3719 3720 112 3724 3867
= 3714 3718
= 51 51
= 2774 1469
imp 3871 89
imp 2772 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 2768 3877
imp 3878 89
imp 2764 3879
imp 3880 89
= 1 452
imp 1445 3882
= 1 3800
imp 1446 3884
imp 268 297
imp 2635 3886
imp 2860 3887
imp 2642 1131
imp 268 3889
imp 2635 3890
imp 2860 3891
imp 269 1131
imp 2540 3893
imp 2635 3894
imp 2860 3895
imp 2642 191
imp 2540 3897
imp 2635 3898
imp 2860 3899
imp 3900 89
imp 3896 3901
imp 3902 89
imp 3903 89
imp 3892 3904
imp 3905 89
imp 3906 89
imp 3888 3907
imp 3908 89
imp 3909 89
imp 3885 3910
imp 3911 89
imp 3912 89
imp 3883 3913
imp 3914 89
imp 2851 3915
imp 2839 3916
imp 2827 3917
imp 3650 3918
imp 3639 3919
imp 3881 3920
imp 2762 3921
all 3922
all 3923
all 3924
all 3925
all 3926
all 3927
all 3928
all 3929
= 2774 1390
imp 3931 89
imp 2772 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 2768 3937
imp 3938 89
imp 2764 3939
imp 3940 89
imp 3941 3920
imp 2762 3942
all 3943
all 3944
all 3945
all 3946
all 3947
all 3948
all 3949
all 3950
imp 3870 311
imp 3951 3952
imp 3628 3920
imp 2762 3954
all 3955
all 3956
all 3957
all 3958
all 3959
all 3960
all 3961
all 3962
imp 3870 1748
imp 3963 3964
all 3965
imp 3896 3676
imp 3967 89
imp 3968 89
imp 3892 3969
imp 3970 89
imp 3971 89
imp 3888 3972
imp 3973 89
imp 3974 89
imp 3885 3975
imp 3976 89
imp 3977 89
imp 3883 3978
imp 3979 89
imp 2851 3980
imp 2839 3981
imp 2827 3982
imp 3650 3983
imp 3639 3984
imp 3628 3985
imp 2762 3986
all 3987
all 3988
all 3989
all 3990
all 3991
all 3992
all 3993
all 3994
imp 3995 3964
all 3996
all 3997
imp 3892 3679
imp 3999 89
imp 4000 89
imp 3888 4001
imp 4002 89
imp 4003 89
imp 3656 4004
imp 4005 89
imp 4006 89
imp 3883 4007
imp 4008 89
imp 2851 4009
imp 2839 4010
imp 2827 4011
imp 3650 4012
imp 3639 4013
imp 3628 4014
imp 2762 4015
all 4016
all 4017
all 4018
all 4019
all 4020
all 4021
all 4022
all 4023
imp 4024 3706
all 4025
all 4026
all 4027
imp 3888 3682
imp 4029 89
imp 4030 89
imp 3656 4031
imp 4032 89
imp 4033 89
imp 3653 4034
imp 4035 89
imp 2851 4036
imp 2839 4037
imp 2827 4038
imp 3650 4039
imp 3639 4040
imp 3628 4041
imp 2762 4042
all 4043
all 4044
all 4045
all 4046
all 4047
all 4048
all 4049
all 4050
imp 4051 3706
all 4052
all 4053
all 4054
all 4055
spec 3712 0 3721
spec 4056 51 4057
spec 4028 51 4058
spec 3998 0 4059
spec 3966 17 4060
spec 3953 1 4061
mp 3930 4062 3721
refl 51
law 4064
mp 3870 4063 4065
refl 1
law 4067
subst 1748 1 17 4066 4068
subst 3869 17 1 4069 3864
subst 3716 3717 231 3868 4070
imp 2692 2692
imp 1900 4072
imp 3870 3870
imp 1900 4074
= 0 51
imp 2692 3870
imp 4076 4077
imp 3870 2692
imp 4076 4079
imp 4080 89
imp 4078 4081
imp 4082 89
imp 4083 89
imp 4075 4084
imp 4085 89
imp 4086 89
imp 4073 4087
imp 4088 89
+ 3041 0
= 2774 4090
imp 4091 89
imp 2772 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 2768 4097
imp 4098 89
imp 2764 4099
imp 4100 89
* 450 0
+ 4102 51
= 2788 4103
imp 4104 89
imp 2772 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 2768 4110
imp 4111 89
imp 2786 4112
imp 4113 89
= 2803 1416
imp 4115 89
imp 2772 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 2768 4121
imp 4122 89
imp 2801 4123
imp 4124 89
imp 4125 3918
imp 4114 4126
imp 4101 4127
imp 2762 4128
all 4129
all 4130
all 4131
all 4132
all 4133
all 4134
all 4135
all 4136
= 2 51
imp 4138 89
all 4139
imp 4140 89
imp 3639 4126
imp 3941 4142
imp 2762 4143
all 4144
all 4145
all 4146
all 4147
all 4148
all 4149
all 4150
all 4151
+ 3557 0
= 2774 4153
imp 4154 89
imp 2772 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 2768 4160
imp 4161 89
imp 2764 4162
imp 4163 89
= 2803 1469
imp 4165 89
imp 2772 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 2768 4171
imp 4172 89
imp 2801 4173
imp 4174 89
imp 4175 3918
imp 4114 4176
imp 4164 4177
imp 2762 4178
all 4179
all 4180
all 4181
all 4182
all 4183
all 4184
all 4185
all 4186
imp 1900 2693
imp 3870 1131
imp 1900 4189
imp 2692 1131
imp 4076 4191
imp 3870 191
imp 4076 4193
imp 4194 89
imp 4192 4195
imp 4196 89
imp 4197 89
imp 4190 4198
imp 4199 89
imp 4200 89
imp 4188 4201
imp 4202 89
+ 1868 1
= 17 4204
imp 4203 4205
imp 1900 4206
imp 4187 4207
imp 4152 4208
imp 2128 4209
imp 2697 4210
imp 4141 4211
= 2774 1648
imp 4213 89
imp 2772 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 2768 4219
imp 4220 89
imp 2764 4221
imp 4222 89
imp 3639 4176
imp 4223 4224
imp 2762 4225
all 4226
all 4227
all 4228
all 4229
all 4230
all 4231
all 4232
all 4233
* 450 1648
+ 4235 0
= 2774 4236
imp 4237 89
imp 2772 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 2768 4243
imp 4244 89
imp 2764 4245
imp 4246 89
+ 4102 1416
= 2788 4248
imp 4249 89
imp 2772 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 2768 4255
imp 4256 89
imp 2786 4257
imp 4258 89
imp 2948 3918
imp 4259 4260
imp 4247 4261
imp 2762 4262
all 4263
all 4264
all 4265
all 4266
all 4267
all 4268
all 4269
all 4270
imp 1900 297
imp 1900 3889
imp 4076 3893
imp 4076 3897
imp 4275 89
imp 4274 4276
imp 4277 89
imp 4278 89
imp 4273 4279
imp 4280 89
imp 4281 89
imp 4272 4282
imp 4283 89
+ 2720 1
= 112 4285
imp 4284 4286
imp 1900 4287
imp 4271 4288
imp 4234 4289
imp 2128 4290
imp 1899 4291
imp 4141 4292
all 4293
= 2774 2789
imp 4295 89
imp 2772 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 2768 4301
imp 4302 89
imp 2764 4303
imp 4304 89
imp 3639 4260
imp 4305 4306
imp 2762 4307
all 4308
all 4309
all 4310
all 4311
all 4312
all 4313
all 4314
all 4315
+ 2925 1469
= 2774 4317
imp 4318 89
imp 2772 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 2768 4324
imp 4325 89
imp 2764 4326
imp 4327 89
imp 2814 3918
imp 4259 4329
imp 4328 4330
imp 2762 4331
all 4332
all 4333
all 4334
all 4335
all 4336
all 4337
all 4338
all 4339
imp 3898 89
imp 3894 4341
imp 4342 89
imp 4343 89
imp 3890 4344
imp 4345 89
imp 4346 89
imp 3886 4347
imp 4348 89
+ 3227 1
= 127 4350
imp 4349 4351
imp 1900 4352
imp 4340 4353
imp 4316 4354
imp 2128 4355
imp 1899 4356
imp 1953 4357
all 4358
all 4359
imp 3639 4329
imp 2785 4361
imp 2762 4362
all 4363
all 4364
all 4365
all 4366
all 4367
all 4368
all 4369
all 4370
imp 2924 4261
imp 2762 4372
all 4373
all 4374
all 4375
all 4376
all 4377
all 4378
all 4379
all 4380
imp 4349 3599
imp 1900 4382
imp 4381 4383
imp 4371 4384
imp 2128 4385
imp 1899 4386
imp 1953 4387
all 4388
all 4389
all 4390
imp 3374 4361
imp 2762 4392
all 4393
all 4394
all 4395
all 4396
all 4397
all 4398
all 4399
all 4400
+ 3451 1469
= 2774 4402
imp 4403 89
imp 2772 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 2768 4409
imp 4410 89
imp 2764 4411
imp 4412 89
imp 4413 4261
imp 2762 4414
all 4415
all 4416
all 4417
all 4418
all 4419
all 4420
all 4421
all 4422
imp 4423 4383
imp 4401 4424
imp 2128 4425
imp 1899 4426
imp 1953 4427
all 4428
all 4429
all 4430
all 4431
= 2774 2852
imp 4433 89
imp 2772 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 2768 4439
imp 4440 89
imp 2764 4441
imp 4442 89
imp 2800 4329
imp 4443 4444
imp 2762 4445
all 4446
all 4447
all 4448
all 4449
all 4450
all 4451
all 4452
all 4453
* 450 2852
+ 4455 1469
= 2774 4456
imp 4457 89
imp 2772 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 2768 4463
imp 4464 89
imp 2764 4465
imp 4466 89
imp 2937 4260
imp 4467 4468
imp 2762 4469
all 4470
all 4471
all 4472
all 4473
all 4474
all 4475
all 4476
all 4477
imp 4478 4383
imp 4454 4479
imp 2128 4480
imp 1899 4481
imp 1953 4482
all 4483
all 4484
all 4485
all 4486
all 4487
imp 2785 4444
imp 2762 4489
all 4490
all 4491
all 4492
all 4493
all 4494
all 4495
all 4496
all 4497
imp 2924 4468
imp 2762 4499
all 4500
all 4501
all 4502
all 4503
all 4504
all 4505
all 4506
all 4507
imp 4508 4383
imp 4498 4509
imp 2128 4510
imp 1899 4511
imp 1953 4512
all 4513
all 4514
all 4515
all 4516
all 4517
all 4518
imp 3896 2882
imp 4520 89
imp 4521 89
imp 3892 4522
imp 4523 89
imp 4524 89
imp 3888 4525
imp 4526 89
imp 4527 89
imp 3885 4528
imp 4529 89
imp 4530 89
imp 3883 4531
imp 4532 89
imp 2851 4533
imp 2839 4534
imp 2827 4535
imp 2814 4536
imp 2800 4537
imp 2785 4538
imp 2762 4539
all 4540
all 4541
all 4542
all 4543
all 4544
all 4545
all 4546
all 4547
imp 2948 4536
imp 2937 4549
imp 2924 4550
imp 2762 4551
all 4552
all 4553
all 4554
all 4555
all 4556
all 4557
all 4558
all 4559
imp 3894 2970
imp 4561 89
imp 4562 89
imp 3890 4563
imp 4564 89
imp 4565 89
imp 3886 4566
imp 4567 89
imp 4568 3599
imp 1900 4569
imp 4560 4570
imp 4548 4571
imp 2128 4572
imp 1899 4573
imp 1953 4574
all 4575
all 4576
all 4577
all 4578
all 4579
all 4580
all 4581
imp 3892 2885
imp 4583 89
imp 4584 89
imp 3888 4585
imp 4586 89
imp 4587 89
imp 2859 4588
imp 4589 89
imp 4590 89
imp 3883 4591
imp 4592 89
imp 2851 4593
imp 2839 4594
imp 2827 4595
imp 2814 4596
imp 2800 4597
imp 2785 4598
imp 2762 4599
all 4600
all 4601
all 4602
all 4603
all 4604
all 4605
all 4606
all 4607
imp 2948 4596
imp 2937 4609
imp 2924 4610
imp 2762 4611
all 4612
all 4613
all 4614
all 4615
all 4616
all 4617
all 4618
all 4619
imp 3890 2973
imp 4621 89
imp 4622 89
imp 3886 4623
imp 4624 89
imp 4625 3599
imp 1900 4626
imp 4620 4627
imp 4608 4628
imp 2128 4629
imp 1899 4630
imp 1953 4631
all 4632
all 4633
all 4634
all 4635
all 4636
all 4637
all 4638
all 4639
imp 3888 2888
imp 4641 89
imp 4642 89
imp 2859 4643
imp 4644 89
imp 4645 89
imp 2855 4646
imp 4647 89
imp 2851 4648
imp 2839 4649
imp 2827 4650
imp 2814 4651
imp 2800 4652
imp 2785 4653
imp 2762 4654
all 4655
all 4656
all 4657
all 4658
all 4659
all 4660
all 4661
all 4662
imp 2948 4651
imp 2937 4664
imp 2924 4665
imp 2762 4666
all 4667
all 4668
all 4669
all 4670
all 4671
all 4672
all 4673
all 4674
imp 3886 2976
imp 4676 89
imp 4677 3599
imp 1900 4678
imp 4675 4679
imp 4663 4680
imp 2128 4681
imp 1899 4682
imp 1953 4683
all 4684
all 4685
all 4686
all 4687
all 4688
all 4689
all 4690
all 4691
all 4692
spec 3616 0 3721
spec 4693 51 4694
spec 4640 51 4695
spec 4582 0 4696
spec 4519 17 4697
spec 4488 0 4698
spec 4432 1 4699
spec 4391 5 4700
spec 4360 0 4701
spec 4294 51 4702
spec 4212 51 4703
spec 97 51 3721
mp 4141 4704 4705
spec 92 51 3721
mp 2697 4706 4707
mp 2697 4708 4707
mp 3930 4709 3721
= 2788 935
imp 4711 89
imp 2772 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 2768 4717
imp 4718 89
imp 2786 4719
imp 4720 89
imp 4721 4176
imp 4164 4722
imp 2762 4723
all 4724
all 4725
all 4726
all 4727
all 4728
all 4729
all 4730
all 4731
= 1 4103
= 4103 1
+ 0 51
spec 3 51 3721
= 4103 3861
= 4102 1
* 3796 0
mul0 3796
law 4740
* 1 0
= 4102 4742
refl 4102
law 4744
subst 4743 450 3796 3846 4745
subst 4738 4739 0 4741 4746
refl 4103
law 4748
subst 4737 4102 0 4747 4749
subst 4734 4735 51 4736 4750
subst 4733 4103 51 4751 4749
= 2774 935
imp 4753 89
imp 2772 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 2768 4759
imp 4760 89
imp 2764 4761
imp 4762 89
= 2788 51
imp 4764 89
imp 2772 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 2768 4770
imp 4771 89
imp 2786 4772
imp 4773 89
imp 4774 4176
imp 4763 4775
imp 2762 4776
all 4777
all 4778
all 4779
all 4780
all 4781
all 4782
all 4783
all 4784
subst 4785 112 3720 3721 3721
subst 4732 51 4103 4752 4786
mp 4137 4710 4787
refl 0
law 4789
mp 1900 4788 4790
imp 2531 89
imp 223 4792
spec 189 0 3721
spec 4793 51 4794
spec 229 0 3721
mp 2697 4795 4796
subst 1131 51 0 3721 4065
mp 4076 4797 4798
intro 4799
dne 4800
intro 4801
intro 4802
mp 4073 3721 4803
intro 4065
intro 4805
mp 4075 3721 4806
mp 4078 3721 4806
mp 4076 4797 3721
intro 4809
dne 4810
intro 4811
intro 4812
mp 4080 4808 4813
intro 4814
mp 4083 4807 4815
intro 4816
mp 4086 4804 4817
intro 4818
mp 4089 4791 4819
subst 402 3714 231 4071 4820
intro 4821
intro 4822
intro 4823
gen 4824
gen 4825
gen 4826
gen 4827
intro 4828
= 1457 902
imp 4830 89
imp 1455 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 1451 4836
imp 4837 89
imp 1447 4838
imp 4839 89
= 280 935
imp 4841 89
imp 278 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 274 4847
imp 4848 89
imp 270 4849
imp 4850 89
imp 4851 1767
imp 1827 4852
imp 1712 4853
imp 4840 4854
imp 1803 4855
all 4856
all 4857
all 4858
all 4859
all 4860
all 4861
all 4862
spec 2535 1 3721
spec 2534 5 4864
imp 2763 191
+ 2629 1
= 4867 0
imp 4868 89
imp 2772 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 2768 4874
imp 4875 89
imp 4866 4876
imp 4877 89
imp 4878 89
all 4879
imp 2507 89
all 4881
imp 4882 89
spec 309 0 3721
spec 4883 359 4884
= 127 5
imp 1765 89
all 4887
spec 352 1 3721
spec 351 450 4889
= 359 17
= 750 1
* 1390 17
= 1209 112
refl 1390
law 4895
subst 3657 1390 51 3721 4896
subst 4894 51 1390 4897 3808
= 359 4893
imp 269 4899
= 359 2789
imp 191 4901
imp 268 4902
imp 2408 4903
imp 2636 4904
= 359 1648
imp 1131 4906
imp 268 4907
imp 2408 4908
imp 2636 4909
= 359 1390
imp 191 4911
imp 2540 4912
imp 2408 4913
imp 2636 4914
= 359 1469
imp 1131 4916
imp 2540 4917
imp 2408 4918
imp 2636 4919
imp 4920 89
imp 4915 4921
imp 4922 89
imp 4923 89
imp 4910 4924
imp 4925 89
imp 4926 89
imp 4905 4927
imp 4928 89
imp 4929 89
imp 4900 4930
* 1648 1
= 359 4932
imp 1328 4933
imp 4931 89
imp 4935 89
imp 4934 4936
= 359 750
imp 1689 4938
= 1477 450
imp 4940 89
all 4941
imp 4942 89
+ 1700 750
= 4944 757
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
imp 4943 4949
imp 4950 89
imp 1695 4951
imp 4952 89
imp 4939 4953
imp 4954 89
= 17 112
imp 1689 4956
= 2600 127
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
imp 2599 4962
imp 4963 89
imp 1695 4964
imp 4965 89
imp 4957 4966
imp 4967 89
= 757 0
imp 4969 2763
= 219 902
imp 4971 89
all 4972
imp 4973 89
= 7 935
imp 4975 89
all 4976
imp 4977 89
* 902 757
+ 4979 1
= 4980 1416
imp 4981 89
imp 4978 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4974 4987
imp 4988 89
imp 4970 4989
imp 4990 89
imp 4969 269
+ 3083 1
= 4993 0
imp 4994 89
imp 4978 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 4974 5000
imp 5001 89
imp 4992 5002
imp 5003 89
imp 4969 1328
* 902 127
+ 5006 1
= 5007 1469
imp 5008 89
imp 4978 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 4974 5014
imp 5015 89
imp 5005 5016
imp 5017 89
+ 1417 1
= 5019 3312
imp 5020 89
all 5021
imp 5022 89
+ 3317 1416
= 17 5024
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 5023 5029
imp 5030 89
imp 5031 89
imp 3310 5032
imp 5033 89
imp 5034 89
imp 466 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
= 169 2789
imp 5044 89
all 5045
imp 5046 89
imp 5047 1410
all 5048
all 5049
+ 3262 1
s 1390
* 5052 5
s 5053
= 5051 5054
imp 5055 89
all 5056
imp 5057 89
* 1 5054
+ 5059 1469
= 17 5060
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
imp 5058 5065
imp 5066 89
imp 5067 89
imp 5050 5068
imp 5069 89
imp 5070 89
imp 466 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 2593 1446
= 219 935
imp 5081 89
all 5082
imp 5083 89
= 7 1416
imp 5085 89
all 5086
imp 5087 89
* 935 359
+ 5089 1
= 5090 1390
imp 5091 89
imp 5088 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5084 5097
imp 5098 89
imp 5080 5099
imp 5100 89
imp 2593 268
* 935 112
+ 5103 1
= 5104 0
imp 5105 89
imp 5088 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5084 5111
imp 5112 89
imp 5102 5113
imp 5114 89
imp 2593 4969
* 935 902
+ 5117 1
= 5118 1469
imp 5119 89
imp 5088 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5084 5125
imp 5126 89
imp 5116 5127
imp 5128 89
= 5 17
imp 1689 5130
= 2617 112
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
imp 2616 5136
imp 5137 89
imp 1695 5138
imp 5139 89
imp 5131 5140
imp 5141 89
imp 1689 2560
= 1754 902
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 1753 5148
imp 5149 89
imp 1695 5150
imp 5151 89
imp 5143 5152
imp 5153 89
* 2789 5
= 1 5155
imp 1446 5156
* 1648 112
= 1 5158
imp 268 5159
imp 268 89
imp 269 2877
imp 1328 5162
imp 5161 5163
imp 2635 5164
= 1 2789
imp 2642 5166
imp 1328 5167
imp 5161 5168
imp 2635 5169
imp 2544 3658
imp 5161 5171
imp 2635 5172
imp 2544 3663
imp 5161 5174
imp 2635 5175
imp 5176 89
imp 5173 5177
imp 5178 89
imp 5179 89
imp 5170 5180
imp 5181 89
imp 5182 89
imp 5165 5183
imp 5184 89
imp 5185 89
imp 5160 5186
imp 5187 89
imp 5188 89
imp 5157 5189
imp 5190 89
imp 5154 5191
imp 5142 5192
imp 1712 5193
imp 5129 5194
imp 5115 5195
imp 5101 5196
imp 5079 5197
= 169 1639
imp 5199 89
all 5200
imp 5201 89
imp 5202 1410
all 5203
all 5204
+ 5052 1
* 3254 5
s 5207
= 5206 5208
imp 5209 89
all 5210
imp 5211 89
* 1 5208
+ 5213 1390
= 17 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 5212 5219
imp 5220 89
imp 5221 89
imp 5205 5222
imp 5223 89
imp 5224 89
imp 466 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
= 935 0
imp 5234 1445
= 219 1416
imp 5236 89
all 5237
imp 5238 89
= 7 1469
imp 5240 89
all 5241
imp 5242 89
* 1416 750
+ 5244 1
= 5245 1648
imp 5246 89
imp 5243 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5239 5252
imp 5253 89
imp 5235 5254
imp 5255 89
imp 5234 1328
* 1416 127
+ 5258 1
= 5259 0
imp 5260 89
imp 5243 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5239 5266
imp 5267 89
imp 5257 5268
imp 5269 89
imp 5234 2593
* 1416 935
+ 5272 1
= 5273 1390
imp 5274 89
imp 5243 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5239 5280
imp 5281 89
imp 5271 5282
imp 5283 89
= 127 359
imp 1689 5285
= 1589 450
imp 5287 89
all 5288
imp 5289 89
+ 1700 359
= 5291 750
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
imp 5290 5296
imp 5297 89
imp 1695 5298
imp 5299 89
imp 5286 5300
imp 5301 89
imp 1689 2637
= 1754 935
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
imp 1753 5308
imp 5309 89
imp 1695 5310
imp 5311 89
imp 5303 5312
imp 5313 89
* 1639 5
= 1 5315
imp 1445 5316
* 2789 127
= 1 5318
imp 1328 5319
imp 1446 2873
imp 2636 5321
imp 2860 5322
imp 1446 2878
imp 2636 5324
imp 2860 5325
= 127 51
imp 269 5166
imp 5327 5328
imp 2636 5329
imp 2860 5330
imp 2642 3657
imp 5327 5332
imp 2636 5333
imp 2860 5334
imp 5335 89
imp 5331 5336
imp 5337 89
imp 5338 89
imp 5326 5339
imp 5340 89
imp 5341 89
imp 5323 5342
imp 5343 89
imp 5344 89
imp 5320 5345
imp 5346 89
imp 5347 89
imp 5317 5348
imp 5349 89
imp 5314 5350
imp 2628 5351
imp 5302 5352
imp 5284 5353
imp 5270 5354
imp 5256 5355
imp 5233 5356
all 5357
= 169 2856
imp 5359 89
all 5360
imp 5361 89
imp 5362 1410
all 5363
all 5364
+ 3254 1
s 2789
* 5367 5
s 5368
= 5366 5369
imp 5370 89
all 5371
imp 5372 89
* 1 5369
+ 5374 1648
= 17 5375
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
imp 5373 5380
imp 5381 89
imp 5382 89
imp 5365 5383
imp 5384 89
imp 5385 89
imp 466 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 2961 2763
= 219 1469
imp 5396 89
all 5397
imp 5398 89
= 7 1390
imp 5400 89
all 5401
imp 5402 89
* 1469 757
+ 5404 1
= 5405 2789
imp 5406 89
imp 5403 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5399 5412
imp 5413 89
imp 5395 5414
imp 5415 89
imp 2961 1446
* 1469 359
+ 5418 1
= 5419 0
imp 5420 89
imp 5403 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5399 5426
imp 5427 89
imp 5417 5428
imp 5429 89
imp 2961 5234
* 1469 1416
+ 5432 1
= 5433 1648
imp 5434 89
imp 5403 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5399 5440
imp 5441 89
imp 5431 5442
imp 5443 89
= 17 750
imp 1689 5445
= 2600 757
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
imp 2599 5451
imp 5452 89
imp 1695 5453
imp 5454 89
imp 5446 5455
imp 5456 89
imp 1689 2965
= 1754 1416
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
imp 1753 5463
imp 5464 89
imp 1695 5465
imp 5466 89
imp 5458 5467
imp 5468 89
* 2856 5
= 1 5470
imp 2763 5471
* 1639 17
= 1 5473
imp 1446 5474
imp 2763 89
imp 268 3413
imp 2635 5477
imp 5476 5478
imp 268 3417
imp 2635 5480
imp 5476 5481
imp 2540 5162
imp 2635 5483
imp 5476 5484
imp 2540 5167
imp 2635 5486
imp 5476 5487
imp 5488 89
imp 5485 5489
imp 5490 89
imp 5491 89
imp 5482 5492
imp 5493 89
imp 5494 89
imp 5479 5495
imp 5496 89
imp 5497 89
imp 5475 5498
imp 5499 89
imp 5500 89
imp 5472 5501
imp 5502 89
imp 5469 5503
imp 2839 5504
imp 5457 5505
imp 5444 5506
imp 5430 5507
imp 5416 5508
imp 5394 5509
all 5510
all 5511
= 169 2852
imp 5513 89
all 5514
imp 5515 89
imp 5516 1410
all 5517
all 5518
+ 5367 1
s 1639
* 5521 5
s 5522
= 5520 5523
imp 5524 89
all 5525
imp 5526 89
* 1 5523
+ 5528 2789
= 17 5529
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
imp 5527 5534
imp 5535 89
imp 5536 89
imp 5519 5537
imp 5538 89
imp 5539 89
imp 466 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
= 1469 0
imp 5549 4969
= 219 1390
imp 5551 89
all 5552
imp 5553 89
= 7 1648
imp 5555 89
all 5556
imp 5557 89
* 1390 902
+ 5559 1
= 5560 1639
imp 5561 89
imp 5558 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5554 5567
imp 5568 89
imp 5550 5569
imp 5570 89
imp 5549 1445
* 1390 750
+ 5573 1
= 5574 0
imp 5575 89
imp 5558 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5554 5581
imp 5582 89
imp 5572 5583
imp 5584 89
imp 5549 1328
* 1390 127
+ 5587 1
= 5588 2789
imp 5589 89
imp 5558 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5554 5595
imp 5596 89
imp 5586 5597
imp 5598 89
= 17 757
imp 1689 5600
= 2600 902
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 2599 5606
imp 5607 89
imp 1695 5608
imp 5609 89
imp 5601 5610
imp 5611 89
imp 1689 2545
= 2617 750
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
imp 2616 5618
imp 5619 89
imp 1695 5620
imp 5621 89
imp 5613 5622
imp 5623 89
imp 4969 2854
imp 1445 2858
imp 4969 89
imp 2860 2864
imp 5627 5628
imp 2860 2869
imp 5627 5630
imp 2860 2874
imp 5627 5632
imp 2860 2879
imp 5627 5634
imp 5635 89
imp 5633 5636
imp 5637 89
imp 5638 89
imp 5631 5639
imp 5640 89
imp 5641 89
imp 5629 5642
imp 5643 89
imp 5644 89
imp 5626 5645
imp 5646 89
imp 5647 89
imp 5625 5648
imp 5649 89
imp 2851 5650
imp 5624 5651
imp 5612 5652
imp 5599 5653
imp 5585 5654
imp 5571 5655
imp 5548 5656
all 5657
all 5658
all 5659
= 169 2861
imp 5661 89
all 5662
imp 5663 89
imp 5664 1410
all 5665
all 5666
+ 5521 1
s 2856
* 5669 5
s 5670
= 5668 5671
imp 5672 89
all 5673
imp 5674 89
* 1 5671
+ 5676 1639
= 17 5677
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
imp 5675 5682
imp 5683 89
imp 5684 89
imp 5667 5685
imp 5686 89
imp 5687 89
imp 466 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
= 1390 0
imp 5697 2593
= 219 1648
imp 5699 89
all 5700
imp 5701 89
= 7 2789
imp 5703 89
all 5704
imp 5705 89
* 1648 935
+ 5707 1
= 5708 2856
imp 5709 89
imp 5706 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5702 5715
imp 5716 89
imp 5698 5717
imp 5718 89
imp 5697 1446
* 1648 359
+ 5721 1
= 5722 0
imp 5723 89
imp 5706 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 5702 5729
imp 5730 89
imp 5720 5731
imp 5732 89
imp 5697 1328
* 1648 127
+ 5735 1
= 5736 1639
imp 5737 89
imp 5706 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5702 5743
imp 5744 89
imp 5734 5745
imp 5746 89
= 17 902
imp 1689 5748
= 2600 935
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
imp 2599 5754
imp 5755 89
imp 1695 5756
imp 5757 89
imp 5749 5758
imp 5759 89
imp 2593 3398
imp 2593 89
imp 5762 3407
imp 5762 3411
imp 5762 3415
imp 5762 3419
imp 5766 89
imp 5765 5767
imp 5768 89
imp 5769 89
imp 5764 5770
imp 5771 89
imp 5772 89
imp 5763 5773
imp 5774 89
imp 5775 89
imp 3402 5776
imp 5777 89
imp 5778 89
imp 5761 5779
imp 5780 89
imp 2851 5781
imp 2839 5782
imp 5760 5783
imp 5747 5784
imp 5733 5785
imp 5719 5786
imp 5696 5787
all 5788
all 5789
all 5790
all 5791
= 169 3403
imp 5793 89
all 5794
imp 5795 89
imp 5796 1410
all 5797
all 5798
+ 5669 1
s 2852
* 5801 5
s 5802
= 5800 5803
imp 5804 89
all 5805
imp 5806 89
* 1 5803
+ 5808 2856
= 17 5809
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
imp 5807 5814
imp 5815 89
imp 5816 89
imp 5799 5817
imp 5818 89
imp 5819 89
imp 466 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
= 1648 0
imp 5829 1445
= 219 2789
imp 5831 89
all 5832
imp 5833 89
= 7 1639
imp 5835 89
all 5836
imp 5837 89
* 2789 750
+ 5839 1
= 5840 2852
imp 5841 89
imp 5838 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5834 5847
imp 5848 89
imp 5830 5849
imp 5850 89
imp 5829 1446
* 2789 359
+ 5853 1
= 5854 0
imp 5855 89
imp 5838 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
imp 5834 5861
imp 5862 89
imp 5852 5863
imp 5864 89
imp 5829 1328
+ 5318 1
= 5867 2856
imp 5868 89
imp 5838 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5834 5874
imp 5875 89
imp 5866 5876
imp 5877 89
* 3403 5
= 1 5879
imp 1445 5880
* 2861 17
= 1 5882
imp 1446 5883
v n20
= 1 5885
imp 269 5886
imp 268 5887
imp 2635 5888
imp 2860 5889
imp 2642 3404
imp 268 5891
imp 2635 5892
imp 2860 5893
imp 2540 2863
imp 2635 5895
imp 2860 5896
imp 2540 2868
imp 2635 5898
imp 2860 5899
imp 5900 89
imp 5897 5901
imp 5902 89
imp 5903 89
imp 5894 5904
imp 5905 89
imp 5906 89
imp 5890 5907
imp 5908 89
imp 5909 89
imp 5884 5910
imp 5911 89
imp 5912 89
imp 5881 5913
imp 5914 89
imp 2851 5915
imp 2839 5916
imp 2827 5917
imp 5878 5918
imp 5865 5919
imp 5851 5920
imp 5828 5921
all 5922
all 5923
all 5924
all 5925
all 5926
= 169 5885
imp 5928 89
all 5929
imp 5930 89
imp 5931 1410
all 5932
all 5933
s 2861
* 5935 5
s 5936
= 2738 5937
imp 5938 89
all 5939
imp 5940 89
* 1 5937
+ 5942 935
= 17 5943
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 5941 5948
imp 5949 89
imp 5950 89
imp 5934 5951
imp 5952 89
imp 5953 89
imp 466 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
= 2774 2861
imp 5963 89
imp 2772 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 2768 5969
imp 5970 89
imp 2764 5971
imp 5972 89
= 2803 2852
imp 5974 89
imp 2772 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 2768 5980
imp 5981 89
imp 2801 5982
imp 5983 89
* 5885 5
= 1 5985
imp 1445 5986
* 3403 17
= 1 5988
imp 1446 5989
v n21
= 1 5991
imp 269 5992
imp 268 5993
imp 2635 5994
imp 2860 5995
imp 2642 5886
imp 268 5997
imp 2635 5998
imp 2860 5999
imp 2540 3405
imp 2635 6001
imp 2860 6002
imp 2540 3409
imp 2635 6004
imp 2860 6005
imp 6006 89
imp 6003 6007
imp 6008 89
imp 6009 89
imp 6000 6010
imp 6011 89
imp 6012 89
imp 5996 6013
imp 6014 89
imp 6015 89
imp 5990 6016
imp 6017 89
imp 6018 89
imp 5987 6019
imp 6020 89
imp 2851 6021
imp 2839 6022
imp 2827 6023
imp 5984 6024
imp 3639 6025
imp 5973 6026
imp 5962 6027
all 6028
all 6029
all 6030
all 6031
all 6032
all 6033
= 2774 3403
imp 6035 89
imp 2772 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 2768 6041
imp 6042 89
imp 2764 6043
imp 6044 89
= 2803 2861
imp 6046 89
imp 2772 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 2768 6052
imp 6053 89
imp 2801 6054
imp 6055 89
* 5991 5
= 1 6057
imp 1445 6058
* 5885 17
= 1 6060
imp 1446 6061
v n22
= 1 6063
imp 269 6064
imp 268 6065
imp 2635 6066
imp 2860 6067
imp 2642 5992
imp 268 6069
imp 2635 6070
imp 2860 6071
imp 2540 5887
imp 2635 6073
imp 2860 6074
imp 2540 5891
imp 2635 6076
imp 2860 6077
imp 6078 89
imp 6075 6079
imp 6080 89
imp 6081 89
imp 6072 6082
imp 6083 89
imp 6084 89
imp 6068 6085
imp 6086 89
imp 6087 89
imp 6062 6088
imp 6089 89
imp 6090 89
imp 6059 6091
imp 6092 89
imp 2851 6093
imp 2839 6094
imp 2827 6095
imp 6056 6096
imp 3639 6097
imp 6045 6098
imp 2762 6099
all 6100
all 6101
all 6102
all 6103
all 6104
all 6105
all 6106
spec 6107 902 3721
spec 6034 757 6108
spec 5927 112 6109
spec 5792 5 6110
spec 5660 750 6111
spec 5512 17 6112
spec 5358 1 6113
spec 5198 359 6114
mp 5043 6115 3721
imp 191 1446
+ 486 1
= 6118 1390
imp 6119 89
imp 336 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 223 6125
imp 6126 89
imp 6117 6127
imp 6128 89
+ 3167 1
= 6130 3312
imp 6131 89
all 6132
imp 6133 89
+ 3317 757
= 17 6135
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
imp 6134 6140
imp 6141 89
imp 6142 89
imp 3310 6143
imp 6144 89
imp 6145 89
imp 466 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
= 1415 5054
imp 6155 89
all 6156
imp 6157 89
+ 5059 902
= 17 6159
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
imp 6158 6164
imp 6165 89
imp 6166 89
imp 5050 6167
imp 6168 89
imp 6169 89
imp 466 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
= 380 5054
imp 6179 89
all 6180
imp 6181 89
+ 5059 112
= 17 6183
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 6182 6188
imp 6189 89
imp 6190 89
imp 5050 6191
imp 6192 89
imp 6193 89
imp 466 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
= 359 1
imp 6202 6203
imp 6178 6204
= 358 5208
imp 6206 89
all 6207
imp 6208 89
+ 5213 127
= 17 6210
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
imp 6209 6215
imp 6216 89
imp 6217 89
imp 5205 6218
imp 6219 89
imp 6220 89
imp 466 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
= 380 5208
imp 6230 89
all 6231
imp 6232 89
+ 5213 112
= 17 6234
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
imp 6233 6239
imp 6240 89
imp 6241 89
imp 5205 6242
imp 6243 89
imp 6244 89
imp 466 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 104
imp 6229 6254
all 6255
imp 1162 1410
all 6257
all 6258
imp 6259 1233
imp 6260 89
imp 6261 89
imp 466 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6259 1197
imp 6271 89
imp 6272 89
imp 466 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 104
imp 6270 6282
all 6283
all 6284
spec 1249 450 3721
spec 6285 902 6286
spec 6256 127 6287
spec 6205 757 6288
mp 6154 6289 3721
mp 5043 6290 3721
subst 6129 127 757 6291 3721
mp 5018 6116 6292
mp 5004 6293 3721
mp 4991 6294 3721
mp 4968 6295 3721
mp 1765 6296 3721
mp 4955 6297 3721
mp 4935 3721 3721
intro 6299
intro 6300
mp 4937 6298 6301
intro 6302
dne 6303
mp 4900 3721 3721
intro 6305
intro 6306
mp 4931 6304 6307
intro 6308
dne 6309
imp 2593 191
* 935 5
+ 6312 1
= 6313 0
imp 6314 89
imp 5088 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 5084 6320
imp 6321 89
imp 6311 6322
imp 6323 89
imp 6324 191
spec 2509 757 3721
spec 6325 5 6326
mp 5004 6327 3721
mp 269 6310 6328
subst 4892 4893 17 4898 6329
mp 4891 3721 6330
intro 6331
gen 6332
mp 4888 4890 6333
intro 6334
dne 6335
mp 4886 3721 6336
intro 6337
gen 6338
mp 4880 4885 6339
intro 6340
dne 6341
intro 6342
intro 6343
intro 6344
intro 6345
intro 6346
intro 6347
gen 6348
gen 6349
gen 6350
gen 6351
gen 6352
gen 6353
gen 6354
mp 4863 4865 6355
intro 6356
intro 6357
gen 6358
gen 6359
gen 6360
gen 6361
gen 6362
gen 6363
mp 3713 4829 6364
intro 6365
imp 1827 3570
imp 1712 6367
imp 3532 6368
imp 1803 6369
all 6370
all 6371
all 6372
all 6373
all 6374
all 6375
all 6376
= 1457 1390
imp 6378 89
imp 1455 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 1451 6384
imp 6385 89
imp 1447 6386
imp 6387 89
imp 6388 1841
imp 1803 6389
all 6390
all 6391
all 6392
all 6393
all 6394
all 6395
all 6396
= 127 1
imp 6397 6398
spec 2535 112 3721
spec 6399 3598 6400
imp 6376 3580
all 6402
ind 6376
imp 268 3667
imp 1328 6405
imp 2540 2962
imp 1328 6407
imp 2544 3124
imp 2544 3128
imp 6410 89
imp 6409 6411
imp 6412 89
imp 6413 89
imp 6408 6414
imp 6415 89
imp 6416 89
imp 6406 6417
imp 6418 89
+ 3557 757
= 280 6420
imp 6421 89
imp 278 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 274 6427
imp 6428 89
imp 270 6429
imp 6430 89
imp 6431 1767
imp 3040 6432
imp 1712 6433
imp 3532 6434
imp 3005 6435
all 6436
all 6437
all 6438
all 6439
all 6440
all 6441
imp 6419 6442
imp 5549 6443
imp 3486 6444
imp 3450 6445
imp 2128 6446
imp 1953 6447
imp 2008 6448
= 2788 2856
imp 6450 89
imp 2772 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 2768 6456
imp 6457 89
imp 2786 6458
imp 6459 89
= 2803 1639
imp 6461 89
imp 2772 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 2768 6467
imp 6468 89
imp 2801 6469
imp 6470 89
imp 6471 5918
imp 6460 6472
imp 4443 6473
imp 2762 6474
all 6475
all 6476
all 6477
all 6478
all 6479
all 6480
all 6481
all 6482
+ 4455 1648
= 2774 6484
imp 6485 89
imp 2772 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 2768 6491
imp 6492 89
imp 2764 6493
imp 6494 89
+ 3451 1416
= 2788 6496
imp 6497 89
imp 2772 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 2768 6503
imp 6504 89
imp 2786 6505
imp 6506 89
imp 3396 5918
imp 6507 6508
imp 6495 6509
imp 2762 6510
all 6511
all 6512
all 6513
all 6514
all 6515
all 6516
all 6517
all 6518
imp 269 3662
imp 1446 6520
imp 2642 3667
imp 1446 6522
imp 5327 2963
imp 5327 2966
imp 6525 89
imp 6524 6526
imp 6527 89
imp 6528 89
imp 6523 6529
imp 6530 89
imp 6531 89
imp 6521 6532
imp 6533 89
+ 4235 757
= 280 6535
imp 6536 89
imp 278 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 274 6542
imp 6543 89
imp 270 6544
imp 6545 89
imp 6546 1767
imp 3040 6547
imp 1712 6548
imp 6388 6549
imp 3005 6550
all 6551
all 6552
all 6553
all 6554
all 6555
all 6556
imp 6534 6557
imp 5697 6558
imp 6519 6559
imp 6483 6560
imp 2128 6561
imp 1899 6562
imp 2248 6563
all 6564
= 2788 2852
imp 6566 89
imp 2772 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 2768 6572
imp 6573 89
imp 2786 6574
imp 6575 89
= 2803 2856
imp 6577 89
imp 2772 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 2768 6583
imp 6584 89
imp 2801 6585
imp 6586 89
imp 6587 6024
imp 6576 6588
imp 5973 6589
imp 2762 6590
all 6591
all 6592
all 6593
all 6594
all 6595
all 6596
all 6597
all 6598
* 450 2861
+ 6600 1469
= 2774 6601
imp 6602 89
imp 2772 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 2768 6608
imp 6609 89
imp 2764 6610
imp 6611 89
+ 4455 1416
= 2788 6613
imp 6614 89
imp 2772 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 2768 6620
imp 6621 89
imp 2786 6622
imp 6623 89
imp 6471 6024
imp 6624 6625
imp 6612 6626
imp 2762 6627
all 6628
all 6629
all 6630
all 6631
all 6632
all 6633
all 6634
all 6635
imp 3673 89
imp 3669 6637
imp 6638 89
imp 6639 89
imp 3664 6640
imp 6641 89
imp 6642 89
imp 3659 6643
imp 6644 89
+ 2925 757
= 280 6646
imp 6647 89
imp 278 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 274 6653
imp 6654 89
imp 270 6655
imp 6656 89
imp 6657 1767
imp 3040 6658
imp 1712 6659
imp 1688 6660
imp 3005 6661
all 6662
all 6663
all 6664
all 6665
all 6666
all 6667
imp 6645 6668
imp 5829 6669
imp 6636 6670
imp 6599 6671
imp 2128 6672
imp 1899 6673
imp 1953 6674
all 6675
all 6676
= 2788 2861
imp 6678 89
imp 2772 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 2768 6684
imp 6685 89
imp 2786 6686
imp 6687 89
imp 5984 6096
imp 6688 6689
imp 6045 6690
imp 2762 6691
all 6692
all 6693
all 6694
all 6695
all 6696
all 6697
all 6698
all 6699
* 450 3403
+ 6701 1469
= 2774 6702
imp 6703 89
imp 2772 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 2768 6709
imp 6710 89
imp 2764 6711
imp 6712 89
+ 6600 1416
= 2788 6714
imp 6715 89
imp 2772 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 2768 6721
imp 6722 89
imp 2786 6723
imp 6724 89
imp 2948 6096
imp 6725 6726
imp 6713 6727
imp 2762 6728
all 6729
all 6730
all 6731
all 6732
all 6733
all 6734
all 6735
all 6736
= 2789 0
imp 268 5328
imp 268 5332
imp 2540 6520
imp 2540 6522
imp 6742 89
imp 6741 6743
imp 6744 89
imp 6745 89
imp 6740 6746
imp 6747 89
imp 6748 89
imp 6739 6749
imp 6750 89
+ 2912 757
= 280 6752
imp 6753 89
imp 278 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
imp 274 6759
imp 6760 89
imp 270 6761
imp 6762 89
imp 6763 1767
imp 3040 6764
imp 1712 6765
imp 3016 6766
imp 3005 6767
all 6768
all 6769
all 6770
all 6771
all 6772
all 6773
imp 6751 6774
imp 6738 6775
imp 6737 6776
imp 6700 6777
imp 2128 6778
imp 1899 6779
imp 1953 6780
all 6781
all 6782
all 6783
= 2774 5885
imp 6785 89
imp 2772 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 2768 6791
imp 6792 89
imp 2764 6793
imp 6794 89
= 2788 3403
imp 6796 89
imp 2772 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 2768 6802
imp 6803 89
imp 2786 6804
imp 6805 89
* 6063 5
= 1 6807
imp 1445 6808
* 5991 17
= 1 6810
imp 1446 6811
v n23
= 1 6813
imp 269 6814
imp 268 6815
imp 2635 6816
imp 2860 6817
imp 2642 6064
imp 268 6819
imp 2635 6820
imp 2860 6821
imp 2540 5993
imp 2635 6823
imp 2860 6824
imp 2540 5997
imp 2635 6826
imp 2860 6827
imp 6828 89
imp 6825 6829
imp 6830 89
imp 6831 89
imp 6822 6832
imp 6833 89
imp 6834 89
imp 6818 6835
imp 6836 89
imp 6837 89
imp 6812 6838
imp 6839 89
imp 6840 89
imp 6809 6841
imp 6842 89
imp 2851 6843
imp 2839 6844
imp 2827 6845
imp 2814 6846
imp 6806 6847
imp 6795 6848
imp 2762 6849
all 6850
all 6851
all 6852
all 6853
all 6854
all 6855
all 6856
all 6857
* 450 5885
+ 6859 1469
= 2774 6860
imp 6861 89
imp 2772 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 2768 6867
imp 6868 89
imp 2764 6869
imp 6870 89
+ 6701 1416
= 2788 6872
imp 6873 89
imp 2772 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 2768 6879
imp 6880 89
imp 2786 6881
imp 6882 89
imp 2948 6846
imp 6883 6884
imp 6871 6885
imp 2762 6886
all 6887
all 6888
all 6889
all 6890
all 6891
all 6892
all 6893
all 6894
= 1639 0
imp 268 5162
imp 268 5167
imp 2540 3658
imp 2540 3663
imp 6900 89
imp 6899 6901
imp 6902 89
imp 6903 89
imp 6898 6904
imp 6905 89
imp 6906 89
imp 6897 6907
imp 6908 89
imp 6909 3064
imp 6896 6910
imp 6895 6911
imp 6858 6912
imp 2128 6913
imp 1899 6914
imp 1953 6915
all 6916
all 6917
all 6918
all 6919
= 2774 5991
imp 6921 89
imp 2772 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 2768 6927
imp 6928 89
imp 2764 6929
imp 6930 89
* 6813 5
= 1 6932
imp 1445 6933
* 6063 17
= 1 6935
imp 1446 6936
v n24
= 1 6938
imp 269 6939
imp 268 6940
imp 2635 6941
imp 2860 6942
imp 2642 6814
imp 268 6944
imp 2635 6945
imp 2860 6946
imp 2540 6065
imp 2635 6948
imp 2860 6949
imp 2540 6069
imp 2635 6951
imp 2860 6952
imp 6953 89
imp 6950 6954
imp 6955 89
imp 6956 89
imp 6947 6957
imp 6958 89
imp 6959 89
imp 6943 6960
imp 6961 89
imp 6962 89
imp 6937 6963
imp 6964 89
imp 6965 89
imp 6934 6966
imp 6967 89
imp 2851 6968
imp 2839 6969
imp 2827 6970
imp 2814 6971
imp 2800 6972
imp 6931 6973
imp 2762 6974
all 6975
all 6976
all 6977
all 6978
all 6979
all 6980
all 6981
all 6982
* 450 5991
+ 6984 1469
= 2774 6985
imp 6986 89
imp 2772 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 2768 6992
imp 6993 89
imp 2764 6994
imp 6995 89
imp 2948 6971
imp 2937 6997
imp 6996 6998
imp 2762 6999
all 7000
all 7001
all 7002
all 7003
all 7004
all 7005
all 7006
all 7007
= 2856 0
imp 268 2873
imp 268 2878
imp 2540 5328
imp 2540 5332
imp 7013 89
imp 7012 7014
imp 7015 89
imp 7016 89
imp 7011 7017
imp 7018 89
imp 7019 89
imp 7010 7020
imp 7021 89
imp 7022 3064
imp 7009 7023
imp 7008 7024
imp 6983 7025
imp 2128 7026
imp 1899 7027
imp 1953 7028
all 7029
all 7030
all 7031
all 7032
all 7033
* 6938 5
= 1 7035
imp 1445 7036
* 6813 17
= 1 7038
imp 1446 7039
v n25
= 1 7041
imp 269 7042
imp 268 7043
imp 2635 7044
imp 2860 7045
imp 2642 6939
imp 268 7047
imp 2635 7048
imp 2860 7049
imp 2540 6815
imp 2635 7051
imp 2860 7052
imp 2540 6819
imp 2635 7054
imp 2860 7055
imp 7056 89
imp 7053 7057
imp 7058 89
imp 7059 89
imp 7050 7060
imp 7061 89
imp 7062 89
imp 7046 7063
imp 7064 89
imp 7065 89
imp 7040 7066
imp 7067 89
imp 7068 89
imp 7037 7069
imp 7070 89
imp 2851 7071
imp 2839 7072
imp 2827 7073
imp 2814 7074
imp 2800 7075
imp 2785 7076
imp 2762 7077
all 7078
all 7079
all 7080
all 7081
all 7082
all 7083
all 7084
all 7085
imp 2948 7074
imp 2937 7087
imp 2924 7088
imp 2762 7089
all 7090
all 7091
all 7092
all 7093
all 7094
all 7095
all 7096
all 7097
= 2852 0
imp 5486 89
imp 5483 7100
imp 7101 89
imp 7102 89
imp 5480 7103
imp 7104 89
imp 7105 89
imp 5477 7106
imp 7107 89
imp 7108 3064
imp 7099 7109
imp 7098 7110
imp 7086 7111
imp 2128 7112
imp 1899 7113
imp 1953 7114
all 7115
all 7116
all 7117
all 7118
all 7119
all 7120
* 7041 5
= 1 7122
imp 1445 7123
* 6938 17
= 1 7125
imp 1446 7126
v n26
= 1 7128
imp 269 7129
imp 268 7130
imp 2635 7131
imp 2860 7132
imp 2642 7042
imp 268 7134
imp 2635 7135
imp 2860 7136
imp 2540 6940
imp 2635 7138
imp 2860 7139
imp 7140 2882
imp 7141 89
imp 7142 89
imp 7137 7143
imp 7144 89
imp 7145 89
imp 7133 7146
imp 7147 89
imp 7148 89
imp 7127 7149
imp 7150 89
imp 7151 89
imp 7124 7152
imp 7153 89
imp 2851 7154
imp 2839 7155
imp 2827 7156
imp 2814 7157
imp 2800 7158
imp 2785 7159
imp 2762 7160
all 7161
all 7162
all 7163
all 7164
all 7165
all 7166
all 7167
all 7168
imp 2948 7157
imp 2937 7170
imp 2924 7171
imp 2762 7172
all 7173
all 7174
all 7175
all 7176
all 7177
all 7178
all 7179
all 7180
= 2861 0
imp 2874 2970
imp 7183 89
imp 7184 89
imp 2869 7185
imp 7186 89
imp 7187 89
imp 2864 7188
imp 7189 89
imp 7190 3064
imp 7182 7191
imp 7181 7192
imp 7169 7193
imp 2128 7194
imp 1899 7195
imp 1953 7196
all 7197
all 7198
all 7199
all 7200
all 7201
all 7202
all 7203
* 7128 5
= 1 7205
imp 1445 7206
v n27
= 1 7208
imp 269 7209
imp 268 7210
imp 2635 7211
imp 2860 7212
imp 2642 7129
imp 268 7214
imp 2635 7215
imp 2860 7216
imp 7217 2885
imp 7218 89
imp 7219 89
imp 7213 7220
imp 7221 89
imp 7222 89
imp 2859 7223
imp 7224 89
imp 7225 89
imp 7207 7226
imp 7227 89
imp 2851 7228
imp 2839 7229
imp 2827 7230
imp 2814 7231
imp 2800 7232
imp 2785 7233
imp 2762 7234
all 7235
all 7236
all 7237
all 7238
all 7239
all 7240
all 7241
all 7242
imp 2948 7231
imp 2937 7244
imp 2924 7245
imp 2762 7246
all 7247
all 7248
all 7249
all 7250
all 7251
all 7252
all 7253
all 7254
= 3403 0
imp 3410 2973
imp 7257 89
imp 7258 89
imp 3406 7259
imp 7260 89
imp 7261 3064
imp 7256 7262
imp 7255 7263
imp 7243 7264
imp 2128 7265
imp 1899 7266
imp 1953 7267
all 7268
all 7269
all 7270
all 7271
all 7272
all 7273
all 7274
all 7275
v n28
= 1 7277
imp 269 7278
imp 268 7279
imp 2635 7280
imp 2860 7281
imp 7282 2888
imp 7283 89
imp 7284 89
imp 2859 7285
imp 7286 89
imp 7287 89
imp 2855 7288
imp 7289 89
imp 2851 7290
imp 2839 7291
imp 2827 7292
imp 2814 7293
imp 2800 7294
imp 2785 7295
imp 2762 7296
all 7297
all 7298
all 7299
all 7300
all 7301
all 7302
all 7303
all 7304
imp 2948 7293
imp 2937 7306
imp 2924 7307
imp 2762 7308
all 7309
all 7310
all 7311
all 7312
all 7313
all 7314
all 7315
all 7316
= 5885 0
imp 5888 2976
imp 7319 89
imp 7320 3064
imp 7318 7321
imp 7317 7322
imp 7305 7323
imp 2128 7324
imp 1899 7325
imp 1953 7326
all 7327
all 7328
all 7329
all 7330
all 7331
all 7332
all 7333
all 7334
all 7335
spec 3081 1416 3721
spec 7336 935 7337
spec 7276 902 7338
spec 7204 757 7339
spec 7121 750 7340
spec 7034 359 7341
spec 6920 127 7342
spec 6784 112 7343
spec 6677 17 7344
spec 6565 5 7345
spec 6449 1 7346
mp 1953 7347 3721
mp 1899 7348 3721
mp 2128 7349 3721
mp 2911 7350 3721
mp 2960 7351 3721
mp 2961 7352 3721
mp 2978 7353 3721
mp 3064 6404 7354
= 2788 3452
imp 7356 89
imp 2772 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
imp 2768 7362
imp 7363 89
imp 2786 7364
imp 7365 89
imp 7366 6508
imp 6495 7367
imp 2762 7368
all 7369
all 7370
all 7371
all 7372
all 7373
all 7374
all 7375
all 7376
+ 4235 935
= 280 7378
imp 7379 89
imp 278 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 274 7385
imp 7386 89
imp 270 7387
imp 7388 89
imp 7389 1767
imp 3556 7390
imp 1712 7391
imp 6388 7392
imp 3521 7393
all 7394
all 7395
all 7396
all 7397
all 7398
all 7399
imp 7377 7400
imp 6483 7401
imp 1953 7402
imp 2008 7403
imp 2248 7404
+ 750 1
= 7406 51
imp 7407 89
all 7408
imp 7409 89
+ 6600 2789
= 2774 7411
imp 7412 89
imp 2772 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 2768 7418
imp 7419 89
imp 2764 7420
imp 7421 89
= 2788 6484
imp 7423 89
imp 2772 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
imp 2768 7429
imp 7430 89
imp 2786 7431
imp 7432 89
imp 7433 6625
imp 7422 7434
imp 2762 7435
all 7436
all 7437
all 7438
all 7439
all 7440
all 7441
all 7442
all 7443
+ 2925 902
= 280 7445
imp 7446 89
imp 278 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 274 7452
imp 7453 89
imp 270 7454
imp 7455 89
imp 7456 1767
imp 3556 7457
imp 1712 7458
imp 1688 7459
imp 3521 7460
all 7461
all 7462
all 7463
all 7464
all 7465
all 7466
imp 7444 7467
imp 6599 7468
imp 1899 7469
imp 2248 7470
imp 7410 7471
all 7472
+ 757 1
= 7474 51
imp 7475 89
all 7476
imp 7477 89
+ 6701 1639
= 2774 7479
imp 7480 89
imp 2772 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
imp 2768 7486
imp 7487 89
imp 2764 7488
imp 7489 89
= 2788 6601
imp 7491 89
imp 2772 7492
imp 7493 89
imp 7494 89
all 7495
imp 7496 89
imp 2768 7497
imp 7498 89
imp 2786 7499
imp 7500 89
imp 6587 6096
imp 7501 7502
imp 7490 7503
imp 2762 7504
all 7505
all 7506
all 7507
all 7508
all 7509
all 7510
all 7511
all 7512
= 1457 2789
imp 7514 89
imp 1455 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 1451 7520
imp 7521 89
imp 1447 7522
imp 7523 89
+ 2912 902
= 280 7525
imp 7526 89
imp 278 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 274 7532
imp 7533 89
imp 270 7534
imp 7535 89
imp 7536 1767
imp 3556 7537
imp 1712 7538
imp 7524 7539
imp 3521 7540
all 7541
all 7542
all 7543
all 7544
all 7545
all 7546
imp 7513 7547
imp 6700 7548
imp 1899 7549
imp 1953 7550
imp 7478 7551
all 7552
all 7553
imp 6056 6846
imp 6806 7555
imp 6795 7556
imp 2762 7557
all 7558
all 7559
all 7560
all 7561
all 7562
all 7563
all 7564
all 7565
+ 6859 1390
= 2774 7567
imp 7568 89
imp 2772 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 2768 7574
imp 7575 89
imp 2764 7576
imp 7577 89
= 2788 6702
imp 7579 89
imp 2772 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 2768 7585
imp 7586 89
imp 2786 7587
imp 7588 89
imp 5984 6846
imp 7589 7590
imp 7578 7591
imp 2762 7592
all 7593
all 7594
all 7595
all 7596
all 7597
all 7598
all 7599
all 7600
= 1457 1639
imp 7602 89
imp 1455 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 1451 7608
imp 7609 89
imp 1447 7610
imp 7611 89
+ 3451 902
= 280 7613
imp 7614 89
imp 278 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 274 7620
imp 7621 89
imp 270 7622
imp 7623 89
imp 7624 1767
imp 3556 7625
imp 1712 7626
imp 7612 7627
imp 3521 7628
all 7629
all 7630
all 7631
all 7632
all 7633
all 7634
imp 7601 7635
imp 7566 7636
imp 1899 7637
imp 1953 7638
imp 2008 7639
all 7640
all 7641
all 7642
= 2788 5885
imp 7644 89
imp 2772 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 2768 7650
imp 7651 89
imp 2786 7652
imp 7653 89
= 2803 3403
imp 7655 89
imp 2772 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 2768 7661
imp 7662 89
imp 2801 7663
imp 7664 89
imp 7665 6971
imp 7654 7666
imp 6931 7667
imp 2762 7668
all 7669
all 7670
all 7671
all 7672
all 7673
all 7674
all 7675
all 7676
+ 6984 1390
= 2774 7678
imp 7679 89
imp 2772 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 2768 7685
imp 7686 89
imp 2764 7687
imp 7688 89
= 2788 6860
imp 7690 89
imp 2772 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 2768 7696
imp 7697 89
imp 2786 7698
imp 7699 89
imp 7700 6972
imp 7689 7701
imp 2762 7702
all 7703
all 7704
all 7705
all 7706
all 7707
all 7708
all 7709
all 7710
+ 4455 902
= 280 7712
imp 7713 89
imp 278 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 274 7719
imp 7720 89
imp 270 7721
imp 7722 89
imp 7723 1767
imp 3556 7724
imp 1712 7725
imp 3532 7726
imp 3521 7727
all 7728
all 7729
all 7730
all 7731
all 7732
all 7733
imp 7711 7734
imp 7677 7735
imp 1899 7736
imp 1953 7737
imp 2008 7738
all 7739
all 7740
all 7741
all 7742
= 2774 6063
imp 7744 89
imp 2772 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 2768 7750
imp 7751 89
imp 2764 7752
imp 7753 89
= 2788 5991
imp 7755 89
imp 2772 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 2768 7761
imp 7762 89
imp 2786 7763
imp 7764 89
imp 3396 7074
imp 7765 7766
imp 7754 7767
imp 2762 7768
all 7769
all 7770
all 7771
all 7772
all 7773
all 7774
all 7775
all 7776
* 450 6063
+ 7778 1390
= 2774 7779
imp 7780 89
imp 2772 7781
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
imp 2768 7786
imp 7787 89
imp 2764 7788
imp 7789 89
= 2788 6985
imp 7791 89
imp 2772 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
imp 2768 7797
imp 7798 89
imp 2786 7799
imp 7800 89
imp 7801 7075
imp 7790 7802
imp 2762 7803
all 7804
all 7805
all 7806
all 7807
all 7808
all 7809
all 7810
all 7811
imp 7812 3580
imp 7777 7813
imp 1899 7814
imp 1953 7815
imp 2008 7816
all 7817
all 7818
all 7819
all 7820
all 7821
= 2774 6813
imp 7823 89
imp 2772 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 2768 7829
imp 7830 89
imp 2764 7831
imp 7832 89
imp 2540 6944
imp 2635 7834
imp 2860 7835
imp 7836 89
imp 7140 7837
imp 7838 89
imp 7839 89
imp 7137 7840
imp 7841 89
imp 7842 89
imp 7133 7843
imp 7844 89
imp 7845 89
imp 7127 7846
imp 7847 89
imp 7848 89
imp 7124 7849
imp 7850 89
imp 2851 7851
imp 2839 7852
imp 2827 7853
imp 3396 7854
imp 3385 7855
imp 7833 7856
imp 2762 7857
all 7858
all 7859
all 7860
all 7861
all 7862
all 7863
all 7864
all 7865
* 450 6813
+ 7867 1390
= 2774 7868
imp 7869 89
imp 2772 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 2768 7875
imp 7876 89
imp 2764 7877
imp 7878 89
imp 2814 7854
imp 3474 7880
imp 7879 7881
imp 2762 7882
all 7883
all 7884
all 7885
all 7886
all 7887
all 7888
all 7889
all 7890
imp 7891 3580
imp 7866 7892
imp 1899 7893
imp 1953 7894
imp 2008 7895
all 7896
all 7897
all 7898
all 7899
all 7900
all 7901
* 7041 17
= 1 7903
imp 1446 7904
imp 2540 7043
imp 2635 7906
imp 2860 7907
imp 2540 7047
imp 2635 7909
imp 2860 7910
imp 7911 89
imp 7908 7912
imp 7913 89
imp 7914 89
imp 7217 7915
imp 7916 89
imp 7917 89
imp 7213 7918
imp 7919 89
imp 7920 89
imp 7905 7921
imp 7922 89
imp 7923 89
imp 7207 7924
imp 7925 89
imp 2851 7926
imp 2839 7927
imp 2827 7928
imp 3396 7929
imp 3385 7930
imp 3374 7931
imp 2762 7932
all 7933
all 7934
all 7935
all 7936
all 7937
all 7938
all 7939
all 7940
imp 2814 7929
imp 3474 7942
imp 3463 7943
imp 2762 7944
all 7945
all 7946
all 7947
all 7948
all 7949
all 7950
all 7951
all 7952
imp 7953 3580
imp 7941 7954
imp 1899 7955
imp 1953 7956
imp 2008 7957
all 7958
all 7959
all 7960
all 7961
all 7962
all 7963
all 7964
* 7208 5
= 1 7966
imp 1445 7967
* 7128 17
= 1 7969
imp 1446 7970
imp 2642 7209
imp 268 7972
imp 2635 7973
imp 2860 7974
imp 2540 7130
imp 2635 7976
imp 2860 7977
imp 7978 3421
imp 7979 89
imp 7980 89
imp 7975 7981
imp 7982 89
imp 7983 89
imp 7282 7984
imp 7985 89
imp 7986 89
imp 7971 7987
imp 7988 89
imp 7989 89
imp 7968 7990
imp 7991 89
imp 2851 7992
imp 2839 7993
imp 2827 7994
imp 3396 7995
imp 3385 7996
imp 3374 7997
imp 2762 7998
all 7999
all 8000
all 8001
all 8002
all 8003
all 8004
all 8005
all 8006
imp 2814 7995
imp 3474 8008
imp 3463 8009
imp 2762 8010
all 8011
all 8012
all 8013
all 8014
all 8015
all 8016
all 8017
all 8018
imp 8019 3580
imp 8007 8020
imp 1899 8021
imp 1953 8022
imp 2008 8023
all 8024
all 8025
all 8026
all 8027
all 8028
all 8029
all 8030
all 8031
* 7277 5
= 1 8033
imp 1445 8034
v n29
= 1 8036
imp 269 8037
imp 268 8038
imp 2635 8039
imp 2860 8040
imp 2642 7278
imp 268 8042
imp 2635 8043
imp 2860 8044
imp 8045 3424
imp 8046 89
imp 8047 89
imp 8041 8048
imp 8049 89
imp 8050 89
imp 3402 8051
imp 8052 89
imp 8053 89
imp 8035 8054
imp 8055 89
imp 2851 8056
imp 2839 8057
imp 2827 8058
imp 3396 8059
imp 3385 8060
imp 3374 8061
imp 2762 8062
all 8063
all 8064
all 8065
all 8066
all 8067
all 8068
all 8069
all 8070
imp 2814 8059
imp 3474 8072
imp 3463 8073
imp 2762 8074
all 8075
all 8076
all 8077
all 8078
all 8079
all 8080
all 8081
all 8082
imp 8083 3580
imp 8071 8084
imp 1899 8085
imp 1953 8086
imp 2008 8087
all 8088
all 8089
all 8090
all 8091
all 8092
all 8093
all 8094
all 8095
all 8096
v n30
= 1 8098
imp 269 8099
imp 268 8100
imp 2635 8101
imp 2860 8102
imp 8103 3427
imp 8104 89
imp 8105 89
imp 3402 8106
imp 8107 89
imp 8108 89
imp 3399 8109
imp 8110 89
imp 2851 8111
imp 2839 8112
imp 2827 8113
imp 3396 8114
imp 3385 8115
imp 3374 8116
imp 2762 8117
all 8118
all 8119
all 8120
all 8121
all 8122
all 8123
all 8124
all 8125
imp 2814 8114
imp 3474 8127
imp 3463 8128
imp 2762 8129
all 8130
all 8131
all 8132
all 8133
all 8134
all 8135
all 8136
all 8137
imp 8138 3580
imp 8126 8139
imp 1899 8140
imp 1953 8141
imp 2008 8142
all 8143
all 8144
all 8145
all 8146
all 8147
all 8148
all 8149
all 8150
all 8151
all 8152
spec 3596 1469 3721
spec 8153 1416 8154
spec 8097 935 8155
spec 8032 902 8156
spec 7965 757 8157
spec 7902 750 8158
spec 7822 359 8159
spec 7743 127 8160
spec 7643 112 8161
spec 7554 17 8162
spec 7473 5 8163
spec 7405 1 8164
mp 2008 8165 3721
mp 1953 8166 3721
mp 1899 8167 3721
mp 3450 8168 3721
mp 3486 8169 3721
intro 8170
gen 8171
mp 6403 7355 8172
mp 6377 6401 8173
intro 8174
intro 8175
intro 8176
intro 8177
intro 8178
intro 8179
intro 8180
gen 8181
gen 8182
gen 8183
gen 8184
gen 8185
gen 8186
gen 8187
gen 8188
gen 8189
gen 8190
gen 8191
mp 3617 6366 8192
intro 8193
= 380 1419
imp 8195 89
all 8196
imp 8197 89
+ 1424 112
= 17 8199
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
imp 8198 8204
imp 8205 89
imp 8206 89
imp 1413 8207
imp 8208 89
imp 8209 89
imp 466 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
all 8219
imp 2431 89
all 8221
imp 8222 89
spec 1047 450 3721
spec 8223 750 8224
= 254 2856
imp 8226 89
imp 253 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
imp 301 8232
imp 8233 89
imp 297 8234
imp 8235 89
imp 8236 89
all 8237
= 254 2852
imp 8239 89
imp 253 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 301 8245
imp 8246 89
imp 297 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
spec 309 2789 3721
spec 8252 1 8253
= 1070 2856
imp 8255 89
imp 278 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 274 8261
imp 8262 89
imp 1069 8263
imp 8264 89
imp 8265 89
all 8266
spec 8252 5 8253
= 750 112
imp 1328 191
= 396 2856
imp 8271 89
imp 394 8272
imp 8273 89
imp 8274 89
all 8275
imp 8276 89
imp 610 8277
imp 8278 89
imp 8270 8279
imp 8280 89
imp 8281 89
all 8282
spec 8252 17 8253
= 757 127
imp 2851 89
all 8286
imp 269 2569
= 337 359
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
imp 336 8293
imp 8294 89
imp 301 8295
imp 8296 89
imp 8288 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
spec 352 17 3721
spec 8302 450 8303
= 902 359
= 935 750
= 1416 757
= 1469 1
= 2738 5671
imp 8309 89
all 8310
imp 8311 89
+ 5676 935
= 17 8313
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
imp 8312 8318
imp 8319 89
imp 8320 89
imp 5667 8321
imp 8322 89
imp 8323 89
imp 466 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
= 757 902
imp 1689 8333
= 1415 450
imp 8335 89
all 8336
imp 8337 89
+ 1700 902
= 8339 935
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 8338 8344
imp 8345 89
imp 1695 8346
imp 8347 89
imp 8334 8348
imp 8349 89
= 5273 7479
imp 8351 89
imp 5243 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
imp 5239 8357
imp 8358 89
imp 5271 8359
imp 8360 89
= 169 5935
imp 8362 89
all 8363
imp 8364 89
imp 8365 1410
all 8366
all 8367
s 5669
* 8369 5
s 8370
= 5206 8371
imp 8372 89
all 8373
imp 8374 89
* 1 8371
+ 8376 1390
= 17 8377
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
imp 8375 8382
imp 8383 89
imp 8384 89
imp 8368 8385
imp 8386 89
imp 8387 89
imp 466 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
s 3403
= 169 8397
imp 8398 89
all 8399
imp 8400 89
imp 8401 1410
all 8402
all 8403
s 5801
* 8405 5
s 8406
= 5366 8407
imp 8408 89
all 8409
imp 8410 89
* 1 8407
+ 8412 1648
= 17 8413
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 8411 8418
imp 8419 89
imp 8420 89
imp 8404 8421
imp 8422 89
imp 8423 89
imp 466 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
+ 6859 2856
= 5433 8433
imp 8434 89
imp 5403 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 5399 8440
imp 8441 89
imp 5431 8442
imp 8443 89
= 902 935
imp 1689 8445
= 2738 450
imp 8447 89
all 8448
imp 8449 89
+ 1700 935
= 8451 1416
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
imp 8450 8456
imp 8457 89
imp 1695 8458
imp 8459 89
imp 8446 8460
imp 8461 89
= 5019 5803
imp 8463 89
all 8464
imp 8465 89
+ 5808 1416
= 17 8467
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
imp 8466 8472
imp 8473 89
imp 8474 89
imp 5799 8475
imp 8476 89
imp 8477 89
imp 466 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
imp 4969 1446
* 902 359
+ 8488 1
= 8489 5885
imp 8490 89
imp 4978 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
imp 4974 8496
imp 8497 89
imp 8487 8498
imp 8499 89
imp 1689 2569
= 1754 359
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
imp 1753 8506
imp 8507 89
imp 1695 8508
imp 8509 89
imp 8501 8510
imp 8511 89
= 902 1
imp 8512 8513
imp 8500 8514
imp 8486 8515
imp 8462 8516
imp 8444 8517
imp 8432 8518
s 5885
= 169 8520
imp 8521 89
all 8522
imp 8523 89
imp 8524 1410
all 8525
all 8526
s 5935
* 8528 5
s 8529
= 5520 8530
imp 8531 89
all 8532
imp 8533 89
* 1 8530
+ 8535 2789
= 17 8536
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
imp 8534 8541
imp 8542 89
imp 8543 89
imp 8527 8544
imp 8545 89
imp 8546 89
imp 466 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
imp 5549 2961
* 1390 1469
+ 8557 1
+ 6984 2852
= 8558 8559
imp 8560 89
imp 5558 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 5554 8566
imp 8567 89
imp 8556 8568
imp 8569 89
= 935 1416
imp 1689 8571
= 5019 450
imp 8573 89
all 8574
imp 8575 89
+ 1700 1416
= 8577 1469
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
imp 8576 8582
imp 8583 89
imp 1695 8584
imp 8585 89
imp 8572 8586
imp 8587 89
= 5051 5937
imp 8589 89
all 8590
imp 8591 89
+ 5942 1469
= 17 8593
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
imp 8592 8598
imp 8599 89
imp 8600 89
imp 5934 8601
imp 8602 89
imp 8603 89
imp 466 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
all 8610
imp 8611 89
imp 2593 269
* 935 17
+ 8614 1
= 8615 5991
imp 8616 89
imp 5088 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 5084 8622
imp 8623 89
imp 8613 8624
imp 8625 89
= 935 1
imp 1765 8627
imp 8626 8628
imp 8612 8629
imp 8588 8630
imp 8570 8631
imp 8555 8632
all 8633
s 5991
= 169 8635
imp 8636 89
all 8637
imp 8638 89
imp 8639 1410
all 8640
all 8641
s 8397
* 8643 5
s 8644
= 5668 8645
imp 8646 89
all 8647
imp 8648 89
* 1 8645
+ 8650 1639
= 17 8651
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
imp 8649 8656
imp 8657 89
imp 8658 89
imp 8642 8659
imp 8660 89
imp 8661 89
imp 466 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
imp 5697 5549
* 1648 1390
+ 8672 1
+ 7778 2861
= 8673 8674
imp 8675 89
imp 5706 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
imp 5702 8681
imp 8682 89
imp 8671 8683
imp 8684 89
= 1416 1469
imp 1689 8686
= 5051 450
imp 8688 89
all 8689
imp 8690 89
+ 1700 1469
= 8692 1390
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
imp 8691 8697
imp 8698 89
imp 1695 8699
imp 8700 89
imp 8687 8701
imp 8702 89
= 169 5991
imp 8704 89
all 8705
imp 8706 89
imp 8707 1410
all 8708
all 8709
* 8397 5
s 8711
= 1589 8712
imp 8713 89
all 8714
imp 8715 89
* 1 8712
+ 8717 359
= 17 8718
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
imp 8716 8723
imp 8724 89
imp 8725 89
imp 8710 8726
imp 8727 89
imp 8728 89
imp 466 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
all 8735
imp 8736 89
= 280 6063
imp 8738 89
imp 278 8739
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
imp 274 8744
imp 8745 89
imp 270 8746
imp 8747 89
= 1416 1
imp 1765 8749
imp 8748 8750
imp 8737 8751
imp 8703 8752
imp 8685 8753
imp 8670 8754
all 8755
all 8756
s 6063
= 169 8758
imp 8759 89
all 8760
imp 8761 89
imp 8762 1410
all 8763
all 8764
s 8520
* 8766 5
s 8767
= 5800 8768
imp 8769 89
all 8770
imp 8771 89
* 1 8768
+ 8773 2856
= 17 8774
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
imp 8772 8779
imp 8780 89
imp 8781 89
imp 8765 8782
imp 8783 89
imp 8784 89
imp 466 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
imp 5829 5697
* 2789 1648
+ 8795 1
+ 7867 3403
= 8796 8797
imp 8798 89
imp 5838 8799
imp 8800 89
imp 8801 89
all 8802
imp 8803 89
imp 5834 8804
imp 8805 89
imp 8794 8806
imp 8807 89
= 112 1390
imp 1689 8809
= 1701 1648
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 1699 8815
imp 8816 89
imp 1695 8817
imp 8818 89
imp 8810 8819
imp 8820 89
= 169 6063
imp 8822 89
all 8823
imp 8824 89
imp 8825 1410
all 8826
all 8827
* 8520 5
s 8829
= 1589 8830
imp 8831 89
all 8832
imp 8833 89
* 1 8830
+ 8835 359
= 17 8836
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 8834 8841
imp 8842 89
imp 8843 89
imp 8828 8844
imp 8845 89
imp 8846 89
imp 466 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
= 280 6813
imp 8856 89
imp 278 8857
imp 8858 89
imp 8859 89
all 8860
imp 8861 89
imp 274 8862
imp 8863 89
imp 270 8864
imp 8865 89
imp 8866 1767
imp 8855 8867
imp 8821 8868
imp 8808 8869
imp 8793 8870
all 8871
all 8872
all 8873
s 6813
= 169 8875
imp 8876 89
all 8877
imp 8878 89
imp 8879 1410
all 8880
all 8881
+ 5801 1
s 8635
* 8884 5
s 8885
= 8883 8886
imp 8887 89
all 8888
imp 8889 89
* 1 8886
+ 8891 2852
= 17 8892
imp 8893 89
all 8894
imp 8895 89
imp 8896 89
imp 8890 8897
imp 8898 89
imp 8899 89
imp 8882 8900
imp 8901 89
imp 8902 89
imp 466 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
all 8909
imp 8910 89
imp 6738 1446
= 219 1639
imp 8913 89
all 8914
imp 8915 89
= 7 2856
imp 8917 89
all 8918
imp 8919 89
* 1639 359
+ 8921 1
* 450 6938
+ 8923 5885
= 8922 8924
imp 8925 89
imp 8920 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8916 8931
imp 8932 89
imp 8912 8933
imp 8934 89
= 169 6813
imp 8936 89
all 8937
imp 8938 89
imp 8939 1410
all 8940
all 8941
* 8635 5
s 8943
= 1589 8944
imp 8945 89
all 8946
imp 8947 89
* 1 8944
+ 8949 359
= 17 8950
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
imp 8948 8955
imp 8956 89
imp 8957 89
imp 8942 8958
imp 8959 89
imp 8960 89
imp 466 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
= 280 6938
imp 8970 89
imp 278 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 274 8976
imp 8977 89
imp 270 8978
imp 8979 89
imp 8980 1767
imp 8969 8981
imp 1712 8982
imp 8935 8983
imp 8911 8984
all 8985
all 8986
all 8987
all 8988
s 6938
= 169 8990
imp 8991 89
all 8992
imp 8993 89
imp 8994 1410
all 8995
all 8996
s 8758
* 8998 5
s 8999
= 1415 9000
imp 9001 89
all 9002
imp 9003 89
* 1 9000
+ 9005 902
= 17 9006
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
imp 9004 9011
imp 9012 89
imp 9013 89
imp 8997 9014
imp 9015 89
imp 9016 89
imp 466 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
* 450 7041
+ 9026 5991
= 1457 9027
imp 9028 89
imp 1455 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
imp 1451 9034
imp 9035 89
imp 1447 9036
imp 9037 89
= 169 6938
imp 9039 89
all 9040
imp 9041 89
imp 9042 1410
all 9043
all 9044
* 8758 5
s 9046
= 1589 9047
imp 9048 89
all 9049
imp 9050 89
* 1 9047
+ 9052 359
= 17 9053
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
imp 9051 9058
imp 9059 89
imp 9060 89
imp 9045 9061
imp 9062 89
imp 9063 89
imp 466 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
= 280 7041
imp 9073 89
imp 278 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
imp 274 9079
imp 9080 89
imp 270 9081
imp 9082 89
imp 9083 1767
imp 9072 9084
imp 1712 9085
imp 9038 9086
imp 9025 9087
all 9088
all 9089
all 9090
all 9091
all 9092
+ 1639 1
= 9094 51
imp 9095 89
all 9096
imp 9097 89
+ 2856 1
= 9099 51
imp 9100 89
all 9101
imp 9102 89
s 7041
= 169 9104
imp 9105 89
all 9106
imp 9107 89
imp 9108 1410
all 9109
all 9110
s 8875
* 9112 5
s 9113
= 1415 9114
imp 9115 89
all 9116
imp 9117 89
* 1 9114
+ 9119 902
= 17 9120
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
imp 9118 9125
imp 9126 89
imp 9127 89
imp 9111 9128
imp 9129 89
imp 9130 89
imp 466 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
+ 3291 6063
= 1457 9140
imp 9141 89
imp 1455 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 1451 9147
imp 9148 89
imp 1447 9149
imp 9150 89
= 169 7041
imp 9152 89
all 9153
imp 9154 89
imp 9155 1410
all 9156
all 9157
* 8875 5
s 9159
= 1589 9160
imp 9161 89
all 9162
imp 9163 89
* 1 9160
+ 9165 359
= 17 9166
imp 9167 89
all 9168
imp 9169 89
imp 9170 89
imp 9164 9171
imp 9172 89
imp 9173 89
imp 9158 9174
imp 9175 89
imp 9176 89
imp 466 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
imp 9185 3349
imp 1712 9186
imp 9151 9187
imp 9139 9188
all 9189
all 9190
all 9191
all 9192
all 9193
all 9194
imp 9103 9195
s 7128
= 169 9197
imp 9198 89
all 9199
imp 9200 89
imp 9201 1410
all 9202
all 9203
s 8990
* 9205 5
s 9206
= 1415 9207
imp 9208 89
all 9209
imp 9210 89
* 1 9207
+ 9212 902
= 17 9213
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
imp 9211 9218
imp 9219 89
imp 9220 89
imp 9204 9221
imp 9222 89
imp 9223 89
imp 466 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
= 169 7128
imp 9233 89
all 9234
imp 9235 89
imp 9236 1410
all 9237
all 9238
* 8990 5
s 9240
= 1589 9241
imp 9242 89
all 9243
imp 9244 89
* 1 9241
+ 9246 359
= 17 9247
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
imp 9245 9252
imp 9253 89
imp 9254 89
imp 9239 9255
imp 9256 89
imp 9257 89
imp 466 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
imp 9266 3349
imp 1712 9267
imp 3303 9268
imp 9232 9269
all 9270
all 9271
all 9272
all 9273
all 9274
all 9275
imp 1899 9276
all 9277
spec 3362 1648 3721
spec 9278 2789 9279
spec 9196 2861 9280
mp 9098 9281 3721
spec 9093 935 9282
spec 8989 902 9283
spec 8874 757 9284
spec 8757 750 9285
spec 8634 112 9286
spec 8519 1 9287
mp 8396 9288 3721
mp 8361 9289 3721
mp 8350 9290 3721
mp 8332 9291 3721
mp 7665 9292 3721
mp 2851 9293 3721
refl 757
law 9295
subst 2637 757 1 9294 9296
= 1416 6932
imp 1445 9298
= 1416 6935
imp 1446 9300
= 1416 6938
imp 269 9302
imp 268 9303
imp 2635 9304
imp 2860 9305
= 1416 6813
imp 2642 9307
imp 268 9308
imp 2635 9309
imp 2860 9310
= 1416 6063
imp 269 9312
imp 2540 9313
imp 2635 9314
imp 2860 9315
= 1416 5991
imp 2642 9317
imp 2540 9318
imp 2635 9319
imp 2860 9320
imp 9321 89
imp 9316 9322
imp 9323 89
imp 9324 89
imp 9311 9325
imp 9326 89
imp 9327 89
imp 9306 9328
imp 9329 89
imp 9330 89
imp 9301 9331
imp 9332 89
imp 9333 89
imp 9299 9334
imp 9335 89
= 1469 7125
imp 2763 9337
* 6813 112
= 1469 9339
imp 1445 9340
= 1469 7041
imp 268 9342
imp 1328 9343
imp 2860 9344
imp 5476 9345
= 1469 6938
imp 2540 9347
imp 1328 9348
imp 2860 9349
imp 5476 9350
= 1469 6813
imp 268 9352
imp 2544 9353
imp 2860 9354
imp 5476 9355
= 1469 6063
imp 2540 9357
imp 2544 9358
imp 2860 9359
imp 5476 9360
imp 9361 89
imp 9356 9362
imp 9363 89
imp 9364 89
imp 9351 9365
imp 9366 89
imp 9367 89
imp 9346 9368
imp 9369 89
imp 9370 89
imp 9341 9371
imp 9372 89
imp 9373 89
imp 9338 9374
imp 9375 89
imp 2763 7126
= 1 9339
imp 1445 9378
imp 268 7042
imp 1328 9380
imp 2860 9381
imp 5476 9382
imp 2540 6939
imp 1328 9384
imp 2860 9385
imp 5476 9386
imp 268 6814
imp 2544 9388
imp 2860 9389
imp 5476 9390
imp 2540 6064
imp 2544 9392
imp 2860 9393
imp 5476 9394
imp 9395 89
imp 9391 9396
imp 9397 89
imp 9398 89
imp 9387 9399
imp 9400 89
imp 9401 89
imp 9383 9402
imp 9403 89
imp 9404 89
imp 9379 9405
imp 9406 89
imp 9407 89
imp 9377 9408
imp 9409 89
imp 9410 8308
imp 9376 9411
imp 1953 9412
imp 2008 9413
* 7041 112
= 5 9415
imp 4969 9416
* 6938 127
= 5 9418
imp 2763 9419
= 5 7128
imp 1328 9421
imp 1446 9422
imp 5476 9423
imp 5627 9424
= 5 7041
imp 2544 9426
imp 1446 9427
imp 5476 9428
imp 5627 9429
= 5 6938
imp 1328 9431
imp 5327 9432
imp 5476 9433
imp 5627 9434
= 5 6813
imp 2544 9436
imp 5327 9437
imp 5476 9438
imp 5627 9439
imp 9440 89
imp 9435 9441
imp 9442 89
imp 9443 89
imp 9430 9444
imp 9445 89
imp 9446 89
imp 9425 9447
imp 9448 89
imp 9449 89
imp 9420 9450
imp 9451 89
imp 9452 89
imp 9417 9453
imp 9454 89
= 1 9415
imp 4969 9456
= 1 9418
imp 2763 9458
imp 1328 7129
imp 1446 9460
imp 5476 9461
imp 5627 9462
imp 2544 7042
imp 1446 9464
imp 5476 9465
imp 5627 9466
imp 1328 6939
imp 5327 9468
imp 5476 9469
imp 5627 9470
imp 2544 6814
imp 5327 9472
imp 5476 9473
imp 5627 9474
imp 9475 89
imp 9471 9476
imp 9477 89
imp 9478 89
imp 9467 9479
imp 9480 89
imp 9481 89
imp 9463 9482
imp 9483 89
imp 9484 89
imp 9459 9485
imp 9486 89
imp 9487 89
imp 9457 9488
imp 9489 89
imp 9490 104
imp 9455 9491
imp 2008 9492
imp 2248 9493
all 9494
= 5 7969
imp 2593 9496
* 7041 359
= 5 9498
imp 4969 9499
= 5 7208
imp 268 9501
imp 1445 9502
imp 5627 9503
imp 5762 9504
imp 2540 9421
imp 1445 9506
imp 5627 9507
imp 5762 9508
= 359 51
imp 268 9426
imp 9510 9511
imp 5627 9512
imp 5762 9513
imp 2540 9431
imp 9510 9515
imp 5627 9516
imp 5762 9517
imp 9518 89
imp 9514 9519
imp 9520 89
imp 9521 89
imp 9509 9522
imp 9523 89
imp 9524 89
imp 9505 9525
imp 9526 89
imp 9527 89
imp 9500 9528
imp 9529 89
imp 9530 89
imp 9497 9531
imp 9532 89
imp 2593 7970
= 1 9498
imp 4969 9535
imp 268 7209
imp 1445 9537
imp 5627 9538
imp 5762 9539
imp 2540 7129
imp 1445 9541
imp 5627 9542
imp 5762 9543
imp 9510 9380
imp 5627 9545
imp 5762 9546
imp 9510 9384
imp 5627 9548
imp 5762 9549
imp 9550 89
imp 9547 9551
imp 9552 89
imp 9553 89
imp 9544 9554
imp 9555 89
imp 9556 89
imp 9540 9557
imp 9558 89
imp 9559 89
imp 9536 9560
imp 9561 89
imp 9562 89
imp 9534 9563
imp 9564 89
imp 9565 104
imp 9533 9566
imp 1953 9567
imp 7410 9568
all 9569
all 9570
* 7208 17
= 5 9572
imp 5234 9573
* 7128 112
= 5 9575
imp 2593 9576
imp 5234 89
= 5 7277
imp 268 9579
imp 1328 9580
imp 5762 9581
imp 9578 9582
imp 2540 9501
imp 1328 9584
imp 5762 9585
imp 9578 9586
imp 268 9421
imp 2544 9588
imp 5762 9589
imp 9578 9590
imp 2540 9426
imp 2544 9592
imp 5762 9593
imp 9578 9594
imp 9595 89
imp 9591 9596
imp 9597 89
imp 9598 89
imp 9587 9599
imp 9600 89
imp 9601 89
imp 9583 9602
imp 9603 89
imp 9604 89
imp 9577 9605
imp 9606 89
imp 9607 89
imp 9574 9608
imp 9609 89
= 1 9572
imp 5234 9611
= 1 9575
imp 2593 9613
imp 268 7278
imp 1328 9615
imp 5762 9616
imp 9578 9617
imp 2540 7209
imp 1328 9619
imp 5762 9620
imp 9578 9621
imp 268 7129
imp 2544 9623
imp 5762 9624
imp 9578 9625
imp 2540 7042
imp 2544 9627
imp 5762 9628
imp 9578 9629
imp 9630 89
imp 9626 9631
imp 9632 89
imp 9633 89
imp 9622 9634
imp 9635 89
imp 9636 89
imp 9618 9637
imp 9638 89
imp 9639 89
imp 9614 9640
imp 9641 89
imp 9642 89
imp 9612 9643
imp 9644 89
imp 9645 104
imp 9610 9646
imp 1953 9647
imp 2008 9648
all 9649
all 9650
all 9651
* 7277 17
= 5 9653
imp 2961 9654
* 7208 112
= 5 9656
imp 1446 9657
imp 2961 89
= 5 8036
imp 268 9660
imp 1328 9661
imp 2635 9662
imp 9659 9663
imp 2540 9579
imp 1328 9665
imp 2635 9666
imp 9659 9667
imp 2544 9502
imp 2635 9669
imp 9659 9670
imp 2544 9506
imp 2635 9672
imp 9659 9673
imp 9674 89
imp 9671 9675
imp 9676 89
imp 9677 89
imp 9668 9678
imp 9679 89
imp 9680 89
imp 9664 9681
imp 9682 89
imp 9683 89
imp 9658 9684
imp 9685 89
imp 9686 89
imp 9655 9687
imp 9688 89
= 1 9653
imp 2961 9690
= 1 9656
imp 1446 9692
imp 268 8037
imp 1328 9694
imp 2635 9695
imp 9659 9696
imp 2540 7278
imp 1328 9698
imp 2635 9699
imp 9659 9700
imp 2544 9537
imp 2635 9702
imp 9659 9703
imp 2544 9541
imp 2635 9705
imp 9659 9706
imp 9707 89
imp 9704 9708
imp 9709 89
imp 9710 89
imp 9701 9711
imp 9712 89
imp 9713 89
imp 9697 9714
imp 9715 89
imp 9716 89
imp 9693 9717
imp 9718 89
imp 9719 89
imp 9691 9720
imp 9721 89
imp 9722 104
imp 9689 9723
imp 1953 9724
imp 2008 9725
all 9726
all 9727
all 9728
all 9729
* 8036 17
= 5 9731
imp 1445 9732
* 7277 112
= 5 9734
imp 1446 9735
= 5 8098
imp 268 9737
imp 1328 9738
imp 2635 9739
imp 2860 9740
imp 2540 9660
imp 1328 9742
imp 2635 9743
imp 2860 9744
imp 2544 9580
imp 2635 9746
imp 2860 9747
imp 2544 9584
imp 2635 9749
imp 2860 9750
imp 9751 89
imp 9748 9752
imp 9753 89
imp 9754 89
imp 9745 9755
imp 9756 89
imp 9757 89
imp 9741 9758
imp 9759 89
imp 9760 89
imp 9736 9761
imp 9762 89
imp 9763 89
imp 9733 9764
imp 9765 89
= 1 9731
imp 1445 9767
= 1 9734
imp 1446 9769
imp 268 8099
imp 1328 9771
imp 2635 9772
imp 2860 9773
imp 2540 8037
imp 1328 9775
imp 2635 9776
imp 2860 9777
imp 2544 9615
imp 2635 9779
imp 2860 9780
imp 2544 9619
imp 2635 9782
imp 2860 9783
imp 9784 89
imp 9781 9785
imp 9786 89
imp 9787 89
imp 9778 9788
imp 9789 89
imp 9790 89
imp 9774 9791
imp 9792 89
imp 9793 89
imp 9770 9794
imp 9795 89
imp 9796 89
imp 9768 9797
imp 9798 89
imp 9799 104
imp 9766 9800
imp 1953 9801
imp 2008 9802
all 9803
all 9804
all 9805
all 9806
all 9807
* 8098 17
= 5 9809
imp 1445 9810
* 8036 112
= 5 9812
imp 1446 9813
v n31
= 5 9815
imp 268 9816
imp 1328 9817
imp 2635 9818
imp 2860 9819
imp 2540 9737
imp 1328 9821
imp 2635 9822
imp 2860 9823
imp 2544 9661
imp 2635 9825
imp 2860 9826
imp 9827 3105
imp 9828 89
imp 9829 89
imp 9824 9830
imp 9831 89
imp 9832 89
imp 9820 9833
imp 9834 89
imp 9835 89
imp 9814 9836
imp 9837 89
imp 9838 89
imp 9811 9839
imp 9840 89
= 1 9809
imp 1445 9842
= 1 9812
imp 1446 9844
= 1 9815
imp 268 9846
imp 1328 9847
imp 2635 9848
imp 2860 9849
imp 2540 8099
imp 1328 9851
imp 2635 9852
imp 2860 9853
imp 2544 9694
imp 2635 9855
imp 2860 9856
imp 9857 3138
imp 9858 89
imp 9859 89
imp 9854 9860
imp 9861 89
imp 9862 89
imp 9850 9863
imp 9864 89
imp 9865 89
imp 9845 9866
imp 9867 89
imp 9868 89
imp 9843 9869
imp 9870 89
imp 9871 104
imp 9841 9872
imp 1953 9873
imp 2008 9874
all 9875
all 9876
all 9877
all 9878
all 9879
all 9880
* 9815 17
= 5 9882
imp 1445 9883
v n32
= 5 9885
imp 268 9886
imp 1328 9887
imp 2635 9888
imp 2860 9889
imp 2540 9816
imp 1328 9891
imp 2635 9892
imp 2860 9893
imp 9894 3108
imp 9895 89
imp 9896 89
imp 9890 9897
imp 9898 89
imp 9899 89
imp 3088 9900
imp 9901 89
imp 9902 89
imp 9884 9903
imp 9904 89
= 1 9882
imp 1445 9906
= 1 9885
imp 268 9908
imp 1328 9909
imp 2635 9910
imp 2860 9911
imp 2540 9846
imp 1328 9913
imp 2635 9914
imp 2860 9915
imp 9916 3141
imp 9917 89
imp 9918 89
imp 9912 9919
imp 9920 89
imp 9921 89
imp 3123 9922
imp 9923 89
imp 9924 89
imp 9907 9925
imp 9926 89
imp 9927 104
imp 9905 9928
imp 1953 9929
imp 2008 9930
all 9931
all 9932
all 9933
all 9934
all 9935
all 9936
all 9937
v n33
= 5 9939
imp 268 9940
imp 1328 9941
imp 2635 9942
imp 2860 9943
imp 9944 3111
imp 9945 89
imp 9946 89
imp 3088 9947
imp 9948 89
imp 9949 89
imp 3085 9950
imp 9951 89
= 1 9939
imp 268 9953
imp 1328 9954
imp 2635 9955
imp 2860 9956
imp 9957 3144
imp 9958 89
imp 9959 89
imp 3123 9960
imp 9961 89
imp 9962 89
imp 3121 9963
imp 9964 89
imp 9965 104
imp 9952 9966
imp 1953 9967
imp 2008 9968
all 9969
all 9970
all 9971
all 9972
all 9973
all 9974
all 9975
all 9976
spec 3165 6938 3721
spec 9977 6813 9978
spec 9938 6063 9979
spec 9881 5991 9980
spec 9808 359 9981
spec 9730 127 9982
spec 9652 17 9983
spec 9571 5 9984
spec 9495 1416 9985
spec 9414 1 9986
= 358 6
imp 9988 89
all 9989
imp 9990 89
imp 9991 848
spec 217 17 3721
spec 9992 51 9993
mp 2824 3721 3721
intro 9995
intro 9996
mp 2826 3721 9997
intro 9998
dne 9999
spec 229 51 3721
mp 1695 10000 10001
mp 2599 3721 3721
intro 10003
intro 10004
mp 2822 10002 10005
intro 10006
dne 10007
mp 2599 9994 10008
mp 1953 9987 10009
= 380 6
imp 10011 89
all 10012
imp 10013 89
imp 10014 121
spec 217 5 3721
spec 10015 51 10016
mp 2836 3721 3721
intro 10018
intro 10019
mp 2838 3721 10020
intro 10021
dne 10022
mp 1695 10023 10001
mp 2616 3721 3721
intro 10025
intro 10026
mp 2834 10024 10027
intro 10028
dne 10029
mp 2616 10017 10030
mp 1899 10010 10031
= 8673 2861
imp 10033 89
imp 5706 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 5702 10039
imp 10040 89
imp 8671 10041
imp 10042 89
= 5722 8433
imp 10044 89
imp 5706 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 5702 10050
imp 10051 89
imp 5720 10052
imp 10053 89
imp 5697 1445
* 1648 750
+ 10056 1
= 10057 8559
imp 10058 89
imp 5706 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 5702 10064
imp 10065 89
imp 10055 10066
imp 10067 89
= 5668 8371
imp 10069 89
all 10070
imp 10071 89
+ 8376 1639
= 17 10073
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
imp 10072 10078
imp 10079 89
imp 10080 89
imp 8368 10081
imp 10082 89
imp 10083 89
imp 466 10084
imp 10085 89
imp 10086 89
all 10087
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
= 5800 8407
imp 10093 89
all 10094
imp 10095 89
+ 8412 2856
= 17 10097
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
imp 10096 10102
imp 10103 89
imp 10104 89
imp 8404 10105
imp 10106 89
imp 10107 89
imp 466 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
imp 5829 2763
* 2789 757
+ 10118 1
= 10119 8674
imp 10120 89
imp 5838 10121
imp 10122 89
imp 10123 89
all 10124
imp 10125 89
imp 5834 10126
imp 10127 89
imp 10117 10128
imp 10129 89
= 5840 8559
imp 10131 89
imp 5838 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
imp 5834 10137
imp 10138 89
imp 5830 10139
imp 10140 89
= 8796 3403
imp 10142 89
imp 5838 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
imp 5834 10148
imp 10149 89
imp 8794 10150
imp 10151 89
= 112 750
imp 1689 10153
= 1701 757
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
imp 1699 10159
imp 10160 89
imp 1695 10161
imp 10162 89
imp 10154 10163
imp 10164 89
imp 1689 3662
= 1754 1648
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
imp 1753 10171
imp 10172 89
imp 1695 10173
imp 10174 89
imp 10166 10175
imp 10176 89
imp 10177 9410
imp 2827 10178
imp 10165 10179
imp 10152 10180
imp 10141 10181
imp 10130 10182
imp 10116 10183
= 8883 8530
imp 10185 89
all 10186
imp 10187 89
+ 8535 2852
= 17 10189
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
imp 10188 10194
imp 10195 89
imp 10196 89
imp 8527 10197
imp 10198 89
imp 10199 89
imp 466 10200
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
imp 6738 4969
* 1639 902
+ 10210 1
= 10211 8797
imp 10212 89
imp 8920 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
imp 8916 10218
imp 10219 89
imp 10209 10220
imp 10221 89
imp 6738 2763
* 1639 757
+ 10224 1
= 10225 8674
imp 10226 89
imp 8920 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
imp 8916 10232
imp 10233 89
imp 10223 10234
imp 10235 89
imp 6738 5829
* 1639 2789
+ 10238 1
= 10239 5885
imp 10240 89
imp 8920 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 8916 10246
imp 10247 89
imp 10237 10248
imp 10249 89
= 127 757
imp 1689 10251
= 5291 902
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
imp 5290 10257
imp 10258 89
imp 1695 10259
imp 10260 89
imp 10252 10261
imp 10262 89
imp 1689 2541
= 2617 757
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
imp 2616 10269
imp 10270 89
imp 1695 10271
imp 10272 89
imp 10264 10273
imp 10274 89
imp 1689 3657
= 1754 2789
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
imp 1753 10281
imp 10282 89
imp 1695 10283
imp 10284 89
imp 10276 10285
imp 10286 89
imp 4969 7123
imp 1446 7130
imp 5476 10289
imp 5627 10290
imp 1446 7134
imp 5476 10292
imp 5627 10293
imp 5327 6940
imp 5476 10295
imp 5627 10296
imp 5327 6944
imp 5476 10298
imp 5627 10299
imp 10300 89
imp 10297 10301
imp 10302 89
imp 10303 89
imp 10294 10304
imp 10305 89
imp 10306 89
imp 10291 10307
imp 10308 89
imp 10309 89
imp 9459 10310
imp 10311 89
imp 10312 89
imp 10288 10313
imp 10314 89
imp 10287 10315
imp 10275 10316
imp 10263 10317
imp 10250 10318
imp 10236 10319
imp 10222 10320
imp 10208 10321
all 10322
+ 5935 1
= 10324 8645
imp 10325 89
all 10326
imp 10327 89
+ 8650 2861
= 17 10329
imp 10330 89
all 10331
imp 10332 89
imp 10333 89
imp 10328 10334
imp 10335 89
imp 10336 89
imp 8642 10337
imp 10338 89
imp 10339 89
imp 466 10340
imp 10341 89
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
all 10346
imp 10347 89
imp 6896 2593
= 219 2856
imp 10350 89
all 10351
imp 10352 89
= 7 2852
imp 10354 89
all 10355
imp 10356 89
* 2856 935
+ 10358 1
= 10359 8924
imp 10360 89
imp 10357 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10353 10366
imp 10367 89
imp 10349 10368
imp 10369 89
imp 6896 4969
* 2856 902
+ 10372 1
= 10373 8797
imp 10374 89
imp 10357 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
imp 10353 10380
imp 10381 89
imp 10371 10382
imp 10383 89
imp 6896 6738
* 2856 1639
+ 10386 1
= 10387 5991
imp 10388 89
imp 10357 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 10353 10394
imp 10395 89
imp 10385 10396
imp 10397 89
imp 1689 2537
= 2617 902
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
imp 2616 10404
imp 10405 89
imp 1695 10406
imp 10407 89
imp 10399 10408
imp 10409 89
imp 1689 5166
= 1754 1639
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
imp 1753 10416
imp 10417 89
imp 1695 10418
imp 10419 89
imp 10411 10420
imp 10421 89
imp 2593 7206
imp 4969 7904
imp 5627 7211
imp 5762 10425
imp 5627 7215
imp 5762 10427
imp 5627 7906
imp 5762 10429
imp 5627 7909
imp 5762 10431
imp 10432 89
imp 10430 10433
imp 10434 89
imp 10435 89
imp 10428 10436
imp 10437 89
imp 10438 89
imp 10426 10439
imp 10440 89
imp 10441 89
imp 10424 10442
imp 10443 89
imp 10444 89
imp 10423 10445
imp 10446 89
imp 10422 10447
imp 10410 10448
imp 5760 10449
imp 10398 10450
imp 10384 10451
imp 10370 10452
imp 10348 10453
all 10454
all 10455
+ 8397 1
= 10457 8768
imp 10458 89
all 10459
imp 10460 89
+ 8773 3403
= 17 10462
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
imp 10461 10467
imp 10468 89
imp 10469 89
imp 8765 10470
imp 10471 89
imp 10472 89
imp 466 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
imp 7009 5234
= 219 2852
imp 10483 89
all 10484
imp 10485 89
= 7 2861
imp 10487 89
all 10488
imp 10489 89
* 2852 1416
+ 10491 1
= 10492 9027
imp 10493 89
imp 10490 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 10486 10499
imp 10500 89
imp 10482 10501
imp 10502 89
imp 7009 2593
* 2852 935
+ 10505 1
= 10506 8924
imp 10507 89
imp 10490 10508
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
imp 10486 10513
imp 10514 89
imp 10504 10515
imp 10516 89
imp 7009 1328
* 2852 127
+ 10519 1
= 10520 6063
imp 10521 89
imp 10490 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 10486 10527
imp 10528 89
imp 10518 10529
imp 10530 89
= 17 935
imp 1689 10532
= 2600 1416
imp 10534 89
all 10535
imp 10536 89
imp 10537 89
imp 2599 10538
imp 10539 89
imp 1695 10540
imp 10541 89
imp 10533 10542
imp 10543 89
imp 1689 3094
= 2617 935
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
imp 2616 10550
imp 10551 89
imp 1695 10552
imp 10553 89
imp 10545 10554
imp 10555 89
imp 5234 7967
imp 5762 7280
imp 9578 10558
imp 5762 7973
imp 9578 10560
imp 5762 7976
imp 9578 10562
imp 2540 7134
imp 5762 10564
imp 9578 10565
imp 10566 89
imp 10563 10567
imp 10568 89
imp 10569 89
imp 10561 10570
imp 10571 89
imp 10572 89
imp 10559 10573
imp 10574 89
imp 10575 89
imp 9534 10576
imp 10577 89
imp 10578 89
imp 10557 10579
imp 10580 89
imp 2851 10581
imp 10556 10582
imp 10544 10583
imp 10531 10584
imp 10517 10585
imp 10503 10586
imp 10481 10587
all 10588
all 10589
all 10590
+ 8520 1
= 10592 8886
imp 10593 89
all 10594
imp 10595 89
+ 8891 5885
= 17 10597
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
imp 10596 10602
imp 10603 89
imp 10604 89
imp 8882 10605
imp 10606 89
imp 10607 89
imp 466 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
imp 7099 2961
= 219 2861
imp 10618 89
all 10619
imp 10620 89
= 7 3403
imp 10622 89
all 10623
imp 10624 89
* 2861 1469
+ 10626 1
* 450 7128
+ 10628 6063
= 10627 10629
imp 10630 89
imp 10625 10631
imp 10632 89
imp 10633 89
all 10634
imp 10635 89
imp 10621 10636
imp 10637 89
imp 10617 10638
imp 10639 89
imp 7099 1446
* 2861 359
+ 10642 1
= 10643 9027
imp 10644 89
imp 10625 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
imp 10621 10650
imp 10651 89
imp 10641 10652
imp 10653 89
imp 7099 1328
* 2861 127
+ 10656 1
= 10657 6813
imp 10658 89
imp 10625 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
imp 10621 10664
imp 10665 89
imp 10655 10666
imp 10667 89
= 17 1416
imp 1689 10669
= 2600 1469
imp 10671 89
all 10672
imp 10673 89
imp 10674 89
imp 2599 10675
imp 10676 89
imp 1695 10677
imp 10678 89
imp 10670 10679
imp 10680 89
imp 2961 8034
imp 1446 9611
imp 9659 8040
imp 9659 8044
imp 2540 7210
imp 2635 10686
imp 9659 10687
imp 2540 7214
imp 2635 10689
imp 9659 10690
imp 10691 89
imp 10688 10692
imp 10693 89
imp 10694 89
imp 10685 10695
imp 10696 89
imp 10697 89
imp 10684 10698
imp 10699 89
imp 10700 89
imp 10683 10701
imp 10702 89
imp 10703 89
imp 10682 10704
imp 10705 89
imp 2851 10706
imp 2839 10707
imp 10681 10708
imp 10668 10709
imp 10654 10710
imp 10640 10711
imp 10616 10712
all 10713
all 10714
all 10715
all 10716
+ 8635 1
= 10718 9000
imp 10719 89
all 10720
imp 10721 89
+ 9005 5991
= 17 10723
imp 10724 89
all 10725
imp 10726 89
imp 10727 89
imp 10722 10728
imp 10729 89
imp 10730 89
imp 8997 10731
imp 10732 89
imp 10733 89
imp 466 10734
imp 10735 89
imp 10736 89
all 10737
imp 10738 89
imp 10739 89
all 10740
imp 10741 89
imp 7182 1445
= 219 3403
imp 10744 89
all 10745
imp 10746 89
= 7 5885
imp 10748 89
all 10749
imp 10750 89
* 3403 750
+ 10752 1
* 450 7208
+ 10754 6813
= 10753 10755
imp 10756 89
imp 10751 10757
imp 10758 89
imp 10759 89
all 10760
imp 10761 89
imp 10747 10762
imp 10763 89
imp 10743 10764
imp 10765 89
imp 7182 1446
* 3403 359
+ 10768 1
= 10769 10629
imp 10770 89
imp 10751 10771
imp 10772 89
imp 10773 89
all 10774
imp 10775 89
imp 10747 10776
imp 10777 89
imp 10767 10778
imp 10779 89
imp 7182 1328
* 3403 127
+ 10782 1
= 10783 6938
imp 10784 89
imp 10751 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10747 10790
imp 10791 89
imp 10781 10792
imp 10793 89
* 8036 5
= 1 10795
imp 1445 10796
imp 1446 9690
imp 2642 8037
imp 268 10799
imp 2635 10800
imp 2860 10801
imp 2540 7279
imp 2635 10803
imp 2860 10804
imp 2540 7972
imp 2635 10806
imp 2860 10807
imp 10808 89
imp 10805 10809
imp 10810 89
imp 10811 89
imp 10802 10812
imp 10813 89
imp 10814 89
imp 8103 10815
imp 10816 89
imp 10817 89
imp 10798 10818
imp 10819 89
imp 10820 89
imp 10797 10821
imp 10822 89
imp 2851 10823
imp 2839 10824
imp 2827 10825
imp 10794 10826
imp 10780 10827
imp 10766 10828
imp 10742 10829
all 10830
all 10831
all 10832
all 10833
all 10834
= 2738 9114
imp 10836 89
all 10837
imp 10838 89
+ 9119 935
= 17 10840
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
imp 10839 10845
imp 10846 89
imp 10847 89
imp 9111 10848
imp 10849 89
imp 10850 89
imp 466 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
all 10857
imp 10858 89
* 450 7277
+ 10860 6938
= 2774 10861
imp 10862 89
imp 2772 10863
imp 10864 89
imp 10865 89
all 10866
imp 10867 89
imp 2768 10868
imp 10869 89
imp 2764 10870
imp 10871 89
= 2788 10755
imp 10873 89
imp 2772 10874
imp 10875 89
imp 10876 89
all 10877
imp 10878 89
imp 2768 10879
imp 10880 89
imp 2786 10881
imp 10882 89
= 2803 7041
imp 10884 89
imp 2772 10885
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
imp 2768 10890
imp 10891 89
imp 2801 10892
imp 10893 89
* 8098 5
= 1 10895
imp 1445 10896
imp 1446 9767
imp 269 9846
imp 268 10899
imp 2635 10900
imp 2860 10901
imp 2642 8099
imp 268 10903
imp 2635 10904
imp 2860 10905
imp 2540 8038
imp 2635 10907
imp 2860 10908
imp 2540 8042
imp 2635 10910
imp 2860 10911
imp 10912 89
imp 10909 10913
imp 10914 89
imp 10915 89
imp 10906 10916
imp 10917 89
imp 10918 89
imp 10902 10919
imp 10920 89
imp 10921 89
imp 10898 10922
imp 10923 89
imp 10924 89
imp 10897 10925
imp 10926 89
imp 2851 10927
imp 2839 10928
imp 2827 10929
imp 10894 10930
imp 10883 10931
imp 10872 10932
imp 10859 10933
all 10934
all 10935
all 10936
all 10937
all 10938
all 10939
* 450 8036
+ 10941 7041
= 2774 10942
imp 10943 89
imp 2772 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
imp 2768 10949
imp 10950 89
imp 2764 10951
imp 10952 89
= 2788 10861
imp 10954 89
imp 2772 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
imp 2768 10960
imp 10961 89
imp 2786 10962
imp 10963 89
= 2803 7128
imp 10965 89
imp 2772 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 2768 10971
imp 10972 89
imp 2801 10973
imp 10974 89
* 9815 5
= 1 10976
imp 1445 10977
imp 1446 9842
imp 269 9908
imp 268 10980
imp 2635 10981
imp 2860 10982
imp 2642 9846
imp 268 10984
imp 2635 10985
imp 2860 10986
imp 2540 8100
imp 2635 10988
imp 2860 10989
imp 2540 10799
imp 2635 10991
imp 2860 10992
imp 10993 89
imp 10990 10994
imp 10995 89
imp 10996 89
imp 10987 10997
imp 10998 89
imp 10999 89
imp 10983 11000
imp 11001 89
imp 11002 89
imp 10979 11003
imp 11004 89
imp 11005 89
imp 10978 11006
imp 11007 89
imp 2851 11008
imp 2839 11009
imp 2827 11010
imp 10975 11011
imp 10964 11012
imp 10953 11013
imp 2762 11014
all 11015
all 11016
all 11017
all 11018
all 11019
all 11020
all 11021
spec 11022 3254 3721
spec 10940 1390 11023
spec 10835 359 11024
spec 10717 127 11025
spec 10591 1469 11026
spec 10456 17 11027
spec 10323 5 11028
spec 10184 1416 11029
mp 10092 11030 3721
imp 191 2763
+ 970 1
= 11033 8674
imp 11034 89
imp 336 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 223 11040
imp 11041 89
imp 11032 11042
imp 11043 89
* 450 750
= 1648 1
* 750 450
* 757 450
= 11048 1
+ 750 750
= 1 3291
= 3291 1
* 3796 750
* 3796 757
= 11054 1
* 51 750
+ 11056 11056
* 51 757
+ 11058 11058
= 11059 1
+ 750 11056
+ 757 11058
= 11062 7474
spec 56 750 3721
refl 11061
law 11065
subst 11063 11056 750 11064 11066
+ 1 11058
= 11059 11068
refl 11057
law 11070
subst 11069 11056 750 11064 11071
subst 11060 11061 11050 11067 11072
spec 3820 750 3827
subst 11055 11057 11050 11073 11074
* 1 757
= 3291 11076
refl 11045
law 11078
subst 11077 450 3796 3846 11079
subst 11052 11053 11050 11075 11080
subst 11051 11045 11050 11081 11079
* 750 3796
* 757 3796
= 11084 1
* 750 51
+ 11086 11086
* 757 51
+ 11088 11088
= 11089 1
+ 750 11086
+ 757 11088
= 11092 7474
spec 53 750 3721
refl 11091
law 11095
subst 11093 11086 750 11094 11096
+ 1 11088
= 11089 11098
refl 11087
law 11100
subst 11099 11086 750 11094 11101
subst 11090 11091 11050 11097 11102
* 757 219
* 757 1
+ 11088 11105
= 11104 11106
* 902 8
* 902 5
* 902 1
+ 11109 11110
= 11108 11111
all 11112
spec 74 750 3721
spec 11113 51 11114
spec 11107 51 11115
subst 11085 11087 11050 11103 11116
= 11048 11105
refl 11047
law 11119
subst 11118 450 3796 3846 11120
subst 11049 11083 11050 11117 11121
subst 11049 11050 11045 11082 11122
= 380 8407
imp 11124 89
all 11125
imp 11126 89
+ 8412 112
= 17 11128
imp 11129 89
all 11130
imp 11131 89
imp 11132 89
imp 11127 11133
imp 11134 89
imp 11135 89
imp 8404 11136
imp 11137 89
imp 11138 89
imp 466 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
all 11145
imp 11146 89
= 1 11048
imp 11147 11148
imp 8486 11149
= 358 5937
imp 11151 89
all 11152
imp 11153 89
+ 5942 127
= 17 11155
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
imp 11154 11160
imp 11161 89
imp 11162 89
imp 5934 11163
imp 11164 89
imp 11165 89
imp 466 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
= 380 8530
imp 11175 89
all 11176
imp 11177 89
+ 8535 112
= 17 11179
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
imp 11178 11184
imp 11185 89
imp 11186 89
imp 8527 11187
imp 11188 89
imp 11189 89
imp 466 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
= 1 1395
imp 11198 11199
imp 11174 11200
all 11201
imp 3171 1410
all 11203
all 11204
imp 11205 3191
imp 11206 89
imp 11207 89
imp 466 11208
imp 11209 89
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 11216 11199
imp 6270 11217
all 11218
all 11219
spec 3208 450 3721
spec 11220 1648 11221
spec 11202 750 11222
spec 11150 1390 11223
mp 8332 11224 3721
mp 10092 11225 3721
subst 11046 11047 11045 11123 11226
subst 3657 1390 11045 11227 4896
+ 2852 1
= 11229 51
imp 11230 89
all 11231
imp 11232 89
+ 2861 1
= 11234 51
imp 11235 89
all 11236
imp 11237 89
imp 4969 191
+ 11109 1
= 11240 6063
imp 11241 89
imp 4978 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
imp 4974 11247
imp 11248 89
imp 11239 11249
imp 11250 89
= 3291 0
imp 11252 191
* 450 902
= 219 11254
imp 11255 89
all 11256
imp 11257 89
* 450 935
= 7 11259
imp 11260 89
all 11261
imp 11262 89
* 11254 5
+ 11264 1
= 11265 8674
imp 11266 89
imp 11263 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
imp 11258 11272
imp 11273 89
imp 11253 11274
imp 11275 89
imp 11251 11276
imp 4974 11277
imp 11238 11278
+ 3403 1
= 11280 51
imp 11281 89
all 11282
imp 11283 89
= 254 6813
imp 11285 89
imp 253 11286
imp 11287 89
imp 11288 89
all 11289
imp 11290 89
imp 301 11291
imp 11292 89
imp 297 11293
imp 11294 89
= 3233 8797
imp 11296 89
imp 3231 11297
imp 11298 89
imp 11299 89
all 11300
imp 11301 89
imp 3226 11302
imp 11303 89
imp 3222 11304
imp 11305 89
imp 11295 11306
imp 301 11307
imp 11284 11308
all 11309
= 254 6938
imp 11311 89
imp 253 11312
imp 11313 89
imp 11314 89
all 11315
imp 11316 89
imp 301 11317
imp 11318 89
imp 297 11319
imp 11320 89
+ 8923 112
= 3233 11322
imp 11323 89
imp 3231 11324
imp 11325 89
imp 11326 89
all 11327
imp 11328 89
imp 3226 11329
imp 11330 89
imp 3222 11331
imp 11332 89
imp 11321 11333
imp 301 11334
imp 1953 11335
all 11336
all 11337
spec 3252 5885 3721
spec 11338 2856 11339
spec 11310 750 11340
spec 11279 359 11341
mp 11233 11342 3721
= 380 5803
imp 11344 89
all 11345
imp 11346 89
+ 5808 112
= 17 11348
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
imp 11347 11353
imp 11354 89
imp 11355 89
imp 5799 11356
imp 11357 89
imp 11358 89
imp 466 11359
imp 11360 89
imp 11361 89
all 11362
imp 11363 89
imp 11364 89
all 11365
imp 11366 89
imp 11367 223
imp 2431 223
all 11369
spec 1388 450 3721
mp 1695 11371 10001
spec 11370 1648 11372
spec 11368 750 11373
mp 8332 11374 3721
mp 2768 11343 11375
mp 6931 11376 3721
subst 11044 11045 1390 11228 11377
mp 10068 11031 11378
imp 191 1445
+ 1088 1
= 11381 8559
imp 11382 89
imp 336 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
imp 223 11388
imp 11389 89
imp 11380 11390
imp 11391 89
= 11240 5991
imp 11393 89
imp 4978 11394
imp 11395 89
imp 11396 89
all 11397
imp 11398 89
imp 4974 11399
imp 11400 89
imp 11239 11401
imp 11402 89
= 11265 8559
imp 11404 89
imp 11263 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 11258 11410
imp 11411 89
imp 11253 11412
imp 11413 89
imp 11403 11414
imp 4974 11415
imp 11233 11416
= 254 6063
imp 11418 89
imp 253 11419
imp 11420 89
imp 11421 89
all 11422
imp 11423 89
imp 301 11424
imp 11425 89
imp 297 11426
imp 11427 89
= 3233 8674
imp 11429 89
imp 3231 11430
imp 11431 89
imp 11432 89
all 11433
imp 11434 89
imp 3226 11435
imp 11436 89
imp 3222 11437
imp 11438 89
imp 11428 11439
imp 301 11440
imp 11238 11441
all 11442
+ 7867 112
= 3233 11444
imp 11445 89
imp 3231 11446
imp 11447 89
imp 11448 89
all 11449
imp 11450 89
imp 3226 11451
imp 11452 89
imp 3222 11453
imp 11454 89
imp 11295 11455
imp 301 11456
imp 1953 11457
all 11458
all 11459
spec 3252 3403 3721
spec 11460 1639 11461
spec 11443 750 11462
spec 11417 127 11463
mp 9103 11464 3721
mp 2768 11465 11375
mp 7654 11466 3721
subst 11392 11045 1390 11228 11467
mp 10054 11379 11468
mp 10043 11469 3721
mp 2827 11470 3721
mp 2839 11471 3721
mp 8703 11472 3721
mp 9336 10032 11473
= 4980 6063
imp 11475 89
imp 4978 11476
imp 11477 89
imp 11478 89
all 11479
imp 11480 89
imp 4974 11481
imp 11482 89
imp 4970 11483
imp 11484 89
imp 4969 1445
* 902 750
+ 11487 1
= 11488 5991
imp 11489 89
imp 4978 11490
imp 11491 89
imp 11492 89
all 11493
imp 11494 89
imp 4974 11495
imp 11496 89
imp 11486 11497
imp 11498 89
imp 8512 9410
imp 2827 11500
imp 10165 11501
imp 8500 11502
imp 11499 11503
imp 11485 11504
imp 8486 11505
= 5118 6813
imp 11507 89
imp 5088 11508
imp 11509 89
imp 11510 89
all 11511
imp 11512 89
imp 5084 11513
imp 11514 89
imp 5116 11515
imp 11516 89
imp 2593 2763
* 935 757
+ 11519 1
= 11520 6063
imp 11521 89
imp 5088 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 5084 11527
imp 11528 89
imp 11518 11529
imp 11530 89
imp 2593 1445
* 935 750
+ 11533 1
= 11534 5991
imp 11535 89
imp 5088 11536
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
imp 5084 11541
imp 11542 89
imp 11532 11543
imp 11544 89
imp 1689 2566
= 1754 750
imp 11547 89
all 11548
imp 11549 89
imp 11550 89
imp 1753 11551
imp 11552 89
imp 1695 11553
imp 11554 89
imp 11546 11555
imp 11556 89
imp 11557 10315
imp 10275 11558
imp 10263 11559
imp 11545 11560
imp 11531 11561
imp 11517 11562
imp 8612 11563
all 11564
= 5206 8712
imp 11566 89
all 11567
imp 11568 89
+ 8717 1390
= 17 11570
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
imp 11569 11575
imp 11576 89
imp 11577 89
imp 8710 11578
imp 11579 89
imp 11580 89
imp 466 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
= 5273 6938
imp 11590 89
imp 5243 11591
imp 11592 89
imp 11593 89
all 11594
imp 11595 89
imp 5239 11596
imp 11597 89
imp 5271 11598
imp 11599 89
imp 5234 4969
* 1416 902
+ 11602 1
= 11603 6813
imp 11604 89
imp 5243 11605
imp 11606 89
imp 11607 89
all 11608
imp 11609 89
imp 5239 11610
imp 11611 89
imp 11601 11612
imp 11613 89
imp 5234 2763
* 1416 757
+ 11616 1
= 11617 6063
imp 11618 89
imp 5243 11619
imp 11620 89
imp 11621 89
all 11622
imp 11623 89
imp 5239 11624
imp 11625 89
imp 11615 11626
imp 11627 89
imp 1689 2563
= 1754 757
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
imp 1753 11634
imp 11635 89
imp 1695 11636
imp 11637 89
imp 11629 11638
imp 11639 89
imp 11640 10447
imp 10410 11641
imp 5760 11642
imp 11628 11643
imp 11614 11644
imp 11600 11645
imp 11589 11646
all 11647
all 11648
= 5366 8830
imp 11650 89
all 11651
imp 11652 89
+ 8835 1648
= 17 11654
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
imp 11653 11659
imp 11660 89
imp 11661 89
imp 8828 11662
imp 11663 89
imp 11664 89
imp 466 11665
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
all 11671
imp 11672 89
= 5433 7041
imp 11674 89
imp 5403 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 5399 11680
imp 11681 89
imp 5431 11682
imp 11683 89
imp 2961 2593
* 1469 935
+ 11686 1
= 11687 6938
imp 11688 89
imp 5403 11689
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 5399 11694
imp 11695 89
imp 11685 11696
imp 11697 89
imp 2961 1328
* 1469 127
+ 11700 1
= 11701 6813
imp 11702 89
imp 5403 11703
imp 11704 89
imp 11705 89
all 11706
imp 11707 89
imp 5399 11708
imp 11709 89
imp 11699 11710
imp 11711 89
imp 11712 10584
imp 11698 11713
imp 11684 11714
imp 11673 11715
all 11716
all 11717
all 11718
= 5520 8944
imp 11720 89
all 11721
imp 11722 89
+ 8949 2789
= 17 11724
imp 11725 89
all 11726
imp 11727 89
imp 11728 89
imp 11723 11729
imp 11730 89
imp 11731 89
imp 8942 11732
imp 11733 89
imp 11734 89
imp 466 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
all 11741
imp 11742 89
= 8558 7128
imp 11744 89
imp 5558 11745
imp 11746 89
imp 11747 89
all 11748
imp 11749 89
imp 5554 11750
imp 11751 89
imp 8556 11752
imp 11753 89
imp 5549 1446
* 1390 359
+ 11756 1
= 11757 7041
imp 11758 89
imp 5558 11759
imp 11760 89
imp 11761 89
all 11762
imp 11763 89
imp 5554 11764
imp 11765 89
imp 11755 11766
imp 11767 89
= 5588 6938
imp 11769 89
imp 5558 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
imp 5554 11775
imp 11776 89
imp 5586 11777
imp 11778 89
imp 11779 10709
imp 11768 11780
imp 11754 11781
imp 11743 11782
all 11783
all 11784
all 11785
all 11786
= 5668 9047
imp 11788 89
all 11789
imp 11790 89
+ 9052 1639
= 17 11792
imp 11793 89
all 11794
imp 11795 89
imp 11796 89
imp 11791 11797
imp 11798 89
imp 11799 89
imp 9045 11800
imp 11801 89
imp 11802 89
imp 466 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
imp 11808 89
all 11809
imp 11810 89
= 10057 7208
imp 11812 89
imp 5706 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
imp 5702 11818
imp 11819 89
imp 10055 11820
imp 11821 89
= 5722 7128
imp 11823 89
imp 5706 11824
imp 11825 89
imp 11826 89
all 11827
imp 11828 89
imp 5702 11829
imp 11830 89
imp 5720 11831
imp 11832 89
= 5736 7041
imp 11834 89
imp 5706 11835
imp 11836 89
imp 11837 89
all 11838
imp 11839 89
imp 5702 11840
imp 11841 89
imp 5734 11842
imp 11843 89
imp 11844 10826
imp 11833 11845
imp 11822 11846
imp 11811 11847
all 11848
all 11849
all 11850
all 11851
all 11852
= 2738 9160
imp 11854 89
all 11855
imp 11856 89
+ 9165 935
= 17 11858
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
imp 11857 11863
imp 11864 89
imp 11865 89
imp 9158 11866
imp 11867 89
imp 11868 89
imp 466 11869
imp 11870 89
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
all 11875
imp 11876 89
= 2774 7277
imp 11878 89
imp 2772 11879
imp 11880 89
imp 11881 89
all 11882
imp 11883 89
imp 2768 11884
imp 11885 89
imp 2764 11886
imp 11887 89
= 2788 7208
imp 11889 89
imp 2772 11890
imp 11891 89
imp 11892 89
all 11893
imp 11894 89
imp 2768 11895
imp 11896 89
imp 2786 11897
imp 11898 89
imp 10975 10930
imp 11899 11900
imp 11888 11901
imp 11877 11902
all 11903
all 11904
all 11905
all 11906
all 11907
all 11908
= 2774 8036
imp 11910 89
imp 2772 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 2768 11916
imp 11917 89
imp 2764 11918
imp 11919 89
= 2788 7277
imp 11921 89
imp 2772 11922
imp 11923 89
imp 11924 89
all 11925
imp 11926 89
imp 2768 11927
imp 11928 89
imp 2786 11929
imp 11930 89
= 2803 7208
imp 11932 89
imp 2772 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
imp 2768 11938
imp 11939 89
imp 2801 11940
imp 11941 89
imp 11942 11011
imp 11931 11943
imp 11920 11944
imp 2762 11945
all 11946
all 11947
all 11948
all 11949
all 11950
all 11951
all 11952
spec 11953 1648 3721
spec 11909 750 11954
spec 11853 359 11955
spec 11787 127 11956
spec 11719 112 11957
spec 11649 17 11958
spec 11565 5 11959
spec 11506 1 11960
mp 8332 11961 3721
mp 6931 11962 3721
mp 7654 11963 3721
mp 7665 11964 3721
mp 2827 11965 3721
mp 2839 11966 3721
mp 2851 11967 3721
mp 6968 11474 11968
subst 8308 1 757 9297 11969
mp 8307 3721 11970
intro 11971
gen 11972
mp 8287 8304 11973
intro 11974
dne 11975
mp 8306 3721 11976
intro 11977
gen 11978
mp 8287 8304 11979
intro 11980
dne 11981
mp 8305 3721 11982
intro 11983
gen 11984
mp 8287 8304 11985
intro 11986
dne 11987
mp 8285 3721 11988
intro 11989
gen 11990
mp 8283 8284 11991
intro 11992
dne 11993
mp 8269 3721 11994
intro 11995
gen 11996
mp 8267 8268 11997
intro 11998
dne 11999
mp 4891 3721 12000
intro 12001
gen 12002
mp 8238 8254 12003
intro 12004
dne 12005
mp 4886 3721 12006
intro 12007
gen 12008
mp 8220 8225 12009
intro 12010
dne 12011
intro 12012
intro 12013
intro 12014
intro 12015
intro 12016
intro 12017
gen 12018
gen 12019
gen 12020
gen 12021
gen 12022
gen 12023
intro 12024
intro 12025
intro 12026
intro 12027
intro 12028
gen 12029
gen 12030
gen 12031
gen 12032
gen 12033
gen 12034
gen 12035
gen 12036
gen 12037
gen 12038
gen 12039
gen 12040
mp 3597 8194 12041
intro 12042
imp 1689 401
= 1701 17
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
imp 1699 12049
imp 12050 89
imp 1695 12051
imp 12052 89
imp 12044 12053
imp 12054 89
= 127 17
imp 1689 12056
= 5291 112
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
imp 5290 12062
imp 12063 89
imp 1695 12064
imp 12065 89
imp 12057 12066
imp 12067 89
imp 1689 331
= 1754 112
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
imp 1753 12074
imp 12075 89
imp 1695 12076
imp 12077 89
imp 12069 12078
imp 12079 89
imp 12080 6398
imp 12068 12081
imp 2851 104
imp 2628 12083
all 12084
imp 268 2548
= 1051 359
imp 12087 89
all 12088
imp 12089 89
imp 12090 89
imp 952 12091
imp 12092 89
imp 274 12093
imp 12094 89
imp 12086 12095
imp 12096 89
imp 268 2569
= 314 359
imp 12099 89
all 12100
imp 12101 89
imp 12102 89
imp 253 12103
imp 12104 89
imp 274 12105
imp 12106 89
imp 12098 12107
imp 12108 89
imp 12109 104
imp 12097 12110
all 12111
all 12112
spec 1067 5 3721
spec 12113 450 12114
spec 12085 112 12115
spec 12082 1 12116
imp 1689 6398
= 5291 5
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
imp 5290 12123
imp 12124 89
imp 1695 12125
imp 12126 89
imp 12118 12127
imp 12128 89
imp 1445 269
+ 2632 1
= 12131 3292
imp 12132 89
imp 1455 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
imp 1451 12138
imp 12139 89
imp 12130 12140
imp 12141 89
+ 11254 935
= 2774 12143
imp 12144 89
imp 2772 12145
imp 12146 89
imp 12147 89
all 12148
imp 12149 89
imp 2768 12150
imp 12151 89
imp 2764 12152
imp 12153 89
= 4867 12143
imp 12155 89
imp 2772 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
imp 2768 12161
imp 12162 89
imp 4866 12163
imp 12164 89
imp 12165 6203
imp 12154 12166
+ 11259 1416
= 4993 12168
imp 12169 89
imp 4978 12170
imp 12171 89
imp 12172 89
all 12173
imp 12174 89
imp 4974 12175
imp 12176 89
imp 4992 12177
imp 12178 89
= 11240 12168
imp 12180 89
imp 4978 12181
imp 12182 89
imp 12183 89
all 12184
imp 12185 89
imp 4974 12186
imp 12187 89
imp 11239 12188
imp 12189 89
imp 12190 104
imp 12179 12191
all 12192
* 450 1416
+ 12194 1469
= 280 12195
imp 12196 89
imp 278 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 274 12202
imp 12203 89
imp 270 12204
imp 12205 89
= 1070 12195
imp 12207 89
imp 278 12208
imp 12209 89
imp 12210 89
all 12211
imp 12212 89
imp 274 12213
imp 12214 89
imp 1069 12215
imp 12216 89
imp 12217 104
imp 12206 12218
all 12219
all 12220
+ 11045 757
spec 1086 12222 3721
spec 12221 359 12223
spec 12193 127 12224
spec 12167 5 12225
mp 3303 12226 3721
imp 191 268
+ 1921 1
= 12229 12143
imp 12230 89
imp 336 12231
imp 12232 89
imp 12233 89
all 12234
imp 12235 89
imp 223 12236
imp 12237 89
imp 12228 12238
imp 12239 89
* 17 450
* 112 450
= 12242 1
= 1 3227
subst 12244 2720 3726 3850 3848
* 17 3796
* 112 3796
= 12247 1
* 17 51
+ 12249 12249
* 112 51
+ 12251 12251
= 12252 1
+ 17 12249
+ 112 12251
= 12255 113
spec 53 17 3721
refl 12254
law 12258
subst 12256 12249 17 12257 12259
+ 1 12251
= 12252 12261
refl 12250
law 12263
subst 12262 12249 17 12257 12264
subst 12253 12254 3726 12260 12265
* 112 219
+ 12251 313
= 12267 12268
* 127 8
* 127 1
+ 395 12271
= 12270 12272
all 12273
spec 74 17 3721
spec 12274 51 12275
spec 12269 51 12276
subst 12248 12250 3726 12266 12277
= 12242 313
refl 12241
law 12280
subst 12279 450 3796 3846 12281
subst 12243 12246 3726 12278 12282
subst 12243 3726 2720 12245 12283
= 1477 5054
imp 12285 89
all 12286
imp 12287 89
+ 5059 750
= 17 12289
imp 12290 89
all 12291
imp 12292 89
imp 12293 89
imp 12288 12294
imp 12295 89
imp 12296 89
imp 5050 12297
imp 12298 89
imp 12299 89
imp 466 12300
imp 12301 89
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
all 12306
imp 12307 89
= 169 5367
imp 12309 89
all 12310
imp 12311 89
imp 12312 1410
all 12313
all 12314
s 5052
* 12316 5
s 12317
= 380 12318
imp 12319 89
all 12320
imp 12321 89
* 1 12318
+ 12323 112
= 17 12324
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
imp 12322 12329
imp 12330 89
imp 12331 89
imp 12315 12332
imp 12333 89
imp 12334 89
imp 466 12335
imp 12336 89
imp 12337 89
all 12338
imp 12339 89
imp 12340 89
all 12341
imp 12342 89
= 1 12242
imp 12343 12344
imp 12308 12345
= 169 5521
imp 12347 89
all 12348
imp 12349 89
imp 12350 1410
all 12351
all 12352
s 3254
* 12354 5
s 12355
= 380 12356
imp 12357 89
all 12358
imp 12359 89
* 1 12356
+ 12361 112
= 17 12362
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
imp 12360 12367
imp 12368 89
imp 12369 89
imp 12353 12370
imp 12371 89
imp 12372 89
imp 466 12373
imp 12374 89
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 12381 11199
imp 6229 12382
all 12383
spec 11220 902 11221
spec 12384 17 12385
spec 12346 359 12386
mp 3337 12387 3721
mp 3290 12388 3721
subst 4892 12241 2720 12284 12389
refl 359
law 12391
subst 2563 359 2720 12390 12392
+ 902 1
= 12394 51
imp 12395 89
all 12396
imp 12397 89
+ 935 1
= 12399 51
imp 12400 89
all 12401
imp 12402 89
= 396 902
imp 12404 89
imp 394 12405
imp 12406 89
imp 12407 89
all 12408
imp 12409 89
imp 610 12410
imp 12411 89
imp 8270 12412
imp 12413 89
= 3227 0
imp 12415 191
= 219 3234
imp 12417 89
all 12418
imp 12419 89
* 450 359
= 7 12421
imp 12422 89
all 12423
imp 12424 89
* 3234 5
+ 12426 1
= 12427 12143
imp 12428 89
imp 12425 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
imp 12420 12434
imp 12435 89
imp 12416 12436
imp 12437 89
imp 12414 12438
imp 610 12439
imp 12403 12440
+ 1416 1
= 12442 51
imp 12443 89
all 12444
imp 12445 89
= 3233 12168
imp 12447 89
imp 3231 12448
imp 12449 89
imp 12450 89
all 12451
imp 12452 89
imp 3226 12453
imp 12454 89
imp 3222 12455
imp 12456 89
imp 1566 12457
imp 301 12458
imp 12446 12459
all 12460
= 254 1416
imp 12462 89
imp 253 12463
imp 12464 89
imp 12465 89
all 12466
imp 12467 89
imp 301 12468
imp 12469 89
imp 297 12470
imp 12471 89
+ 12194 112
= 3233 12473
imp 12474 89
imp 3231 12475
imp 12476 89
imp 12477 89
all 12478
imp 12479 89
imp 3226 12480
imp 12481 89
imp 3222 12482
imp 12483 89
imp 12472 12484
imp 301 12485
imp 1953 12486
all 12487
all 12488
spec 3252 750 3721
spec 12489 757 12490
spec 12461 17 12491
spec 12441 5 12492
mp 12398 12493 3721
imp 6202 223
spec 11370 902 11372
spec 12495 17 12496
mp 3337 12497 3721
mp 274 12494 12498
mp 3348 12499 3721
subst 12240 2720 359 12393 12500
mp 12142 12227 12501
subst 12129 127 5 12502 3721
mp 12055 12117 12503
mp 1765 12504 3721
intro 12505
intro 12506
intro 12507
intro 12508
intro 12509
intro 12510
gen 12511
gen 12512
gen 12513
gen 12514
gen 12515
gen 12516
intro 12517
gen 12518
gen 12519
gen 12520
mp 3363 12043 12521
intro 12522
mp 3217 3721 3721
intro 12524
intro 12525
mp 3219 3721 12526
intro 12527
dne 12528
mp 301 12529 3721
= 2720 0
imp 12531 269
= 219 3227
imp 12533 89
all 12534
imp 12535 89
= 7 3234
imp 12537 89
all 12538
imp 12539 89
* 3227 17
+ 12541 1
+ 12421 127
= 12542 12543
imp 12544 89
imp 12540 12545
imp 12546 89
imp 12547 89
all 12548
imp 12549 89
imp 12536 12550
imp 12551 89
imp 12532 12552
imp 12553 89
+ 1868 127
s 12555
+ 12556 1
= 12557 3227
imp 12558 89
all 12559
imp 12560 89
+ 3232 2600
= 12562 3235
imp 12563 89
imp 12561 12564
imp 12565 89
imp 12415 268
* 3234 112
+ 12568 1
+ 11045 359
= 12569 12570
imp 12571 89
imp 12425 12572
imp 12573 89
imp 12574 89
all 12575
imp 12576 89
imp 12420 12577
imp 12578 89
imp 12567 12579
imp 12580 89
imp 12547 12581
= 12427 12570
imp 12583 89
imp 12425 12584
imp 12585 89
= 3234 0
imp 12587 269
= 219 12421
imp 12589 89
all 12590
imp 12591 89
= 7 11045
imp 12593 89
all 12594
imp 12595 89
* 12421 17
+ 12597 1
+ 3291 750
= 12598 12599
imp 12600 89
imp 12596 12601
imp 12602 89
imp 12603 89
all 12604
imp 12605 89
imp 12592 12606
imp 12607 89
imp 12588 12608
imp 12609 89
imp 12586 12610
all 12611
= 254 12599
imp 12613 89
imp 253 12614
imp 12615 89
+ 11254 757
= 280 12617
imp 12618 89
imp 278 12619
imp 12620 89
imp 12621 89
all 12622
imp 12623 89
imp 274 12624
imp 12625 89
imp 270 12626
imp 12627 89
imp 12616 12628
all 12629
all 12630
spec 295 3235 3721
spec 12631 2720 12632
spec 12612 5 12633
spec 12582 2600 12634
+ 1868 357
+ 12636 1
= 12637 3227
imp 12638 89
all 12639
imp 12640 89
= 12557 12636
imp 12642 89
all 12643
imp 12644 89
+ 2720 359
s 12646
+ 12647 1
+ 2720 360
= 12648 12649
imp 12650 89
all 12651
imp 12652 89
+ 12649 1
= 12654 5
imp 12655 89
all 12656
imp 12657 89
= 12648 5
imp 12659 89
all 12660
imp 12661 89
imp 12658 12662
imp 12653 12663
+ 3227 750
s 12665
+ 12666 1
= 12667 17
imp 12668 89
all 12669
imp 12670 89
= 12667 5
imp 12672 89
all 12673
imp 12674 89
imp 108 12675
imp 12671 12676
all 12677
+ 1700 231
s 2600
spec 125 12680 3721
spec 12678 12679 12681
spec 12664 2720 12682
= 12680 12679
= 12556 1
imp 12685 12662
spec 110 12680 3721
spec 12686 12679 12687
+ 1 3754
+ 51 12689
= 1 12636
= 12636 1
+ 1 1
+ 51 112
+ 12693 12694
+ 5 5
+ 51 127
+ 12696 12697
= 12698 1
+ 51 3754
+ 1 12700
+ 5 219
+ 51 8
= 12702 12703
spec 34 1 3721
spec 33 51 12705
spec 12704 3754 12706
+ 1 12694
+ 1 12708
+ 5 12697
+ 5 12710
= 12711 8
spec 12704 112 12706
refl 12709
law 12714
subst 12712 12708 12700 12713 12715
+ 12696 1
+ 5 8
= 12717 12718
spec 23 1 3721
spec 22 1 12720
spec 12719 12694 12721
subst 12699 12709 12701 12716 12722
subst 12699 12701 12690 12707 12723
+ 12693 231
+ 12696 357
= 12726 12717
= 357 1
+ 1 127
= 128 12729
spec 15 112 3721
spec 12730 51 12731
+ 127 51
= 1 12733
= 12733 1
+ 112 0
s 12736
+ 127 0
s 12738
= 12739 193
add0 112
law 12741
refl 12737
law 12743
subst 12740 12736 112 12742 12744
addS 112 0
law 12746
subst 12735 12737 231 12745 12747
refl 3751
law 12749
subst 12734 3751 231 12748 12750
subst 12728 3751 12694 12732 12751
refl 12725
law 12753
subst 12727 231 12694 12752 12754
+ 1 357
= 12636 12756
= 1868 1
* 3796 5
= 12759 1
+ 452 452
= 12761 1
+ 1 55
+ 5 452
= 12764 8
spec 56 1 3721
refl 12763
law 12767
subst 12765 55 1 12766 12768
+ 1 452
= 12761 12770
refl 3819
law 12772
subst 12771 55 1 12766 12773
subst 12762 12763 12693 12769 12774
spec 3820 1 3827
subst 12760 3819 12693 12775 12776
= 1868 64
refl 1700
law 12779
subst 12778 450 3796 3846 12780
subst 12758 3818 12693 12777 12781
refl 12679
law 12783
subst 12757 1700 12693 12782 12784
subst 12692 12725 12695 12755 12785
subst 12692 12695 12690 12724 12786
subst 12691 12679 12690 12787 12784
+ 12689 51
+ 5 127
+ 5 12790
+ 12791 51
= 12792 1
+ 3754 51
+ 1 12794
+ 12790 51
+ 5 12796
= 12797 8
= 12796 1
+ 1 3751
+ 5 12733
= 12801 8
refl 12800
law 12803
subst 12802 3751 12694 12732 12804
+ 12790 1
= 12806 3743
spec 22 112 12720
spec 12807 51 12808
subst 12799 12800 12708 12805 12809
subst 12799 12708 12700 12713 12810
refl 12795
law 12812
subst 12798 12794 12700 12811 12813
+ 12791 1
+ 5 12806
= 12815 12816
spec 22 3754 12720
spec 12817 51 12818
subst 12793 12795 12701 12814 12819
subst 12793 12701 12690 12707 12820
s 12689
= 1 12792
+ 12689 0
s 12824
+ 12791 0
s 12826
= 12827 193
add0 12689
law 12829
refl 12825
law 12831
subst 12828 12824 12689 12830 12832
addS 12689 0
law 12834
subst 12793 12825 12822 12833 12835
refl 12789
law 12837
subst 12823 12789 12822 12836 12838
= 12556 193
= 12555 1
+ 12693 112
spec 12719 112 12721
= 12555 12729
refl 2600
law 12845
subst 12844 1700 12693 12782 12846
subst 12841 12842 12689 12843 12847
refl 12680
law 12849
subst 12840 2600 12689 12848 12850
subst 12685 12822 12789 12839 12851
subst 12685 12789 12690 12821 12852
subst 12685 12690 12679 12788 12853
mp 12684 12688 12854
mp 12645 12683 12855
= 4350 3227
imp 12857 89
all 12858
imp 12859 89
= 12654 3234
imp 12861 89
all 12862
imp 12863 89
= 3598 5
imp 12865 89
all 12866
imp 12867 89
imp 12868 12658
imp 12864 12869
+ 3227 1001
+ 12871 1
= 12872 17
imp 12873 89
all 12874
imp 12875 89
= 12872 5
imp 12877 89
all 12878
imp 12879 89
imp 108 12880
imp 12876 12881
all 12882
spec 125 12679 3721
spec 12883 2720 12884
spec 12870 2720 12885
+ 1868 450
+ 12887 1
= 12888 3227
imp 12889 89
all 12890
imp 12891 89
= 12637 12887
imp 12893 89
all 12894
imp 12895 89
+ 2720 450
= 12654 12897
imp 12898 89
all 12899
imp 12900 89
+ 12897 1
= 12902 5
imp 12903 89
all 12904
imp 12905 89
imp 12906 12658
imp 12901 12907
+ 1700 450
spec 12883 12909 12884
spec 12908 2720 12910
= 4204 1868
imp 12912 89
all 12913
imp 12914 89
= 4285 2720
imp 12916 89
all 12917
imp 12918 89
= 1589 5
imp 12920 89
all 12921
imp 12922 89
+ 2720 5
= 12654 12924
imp 12925 89
all 12926
imp 12927 89
imp 12923 12928
imp 12919 12929
+ 3227 17
+ 12931 1
+ 3227 5
= 12932 12933
imp 12934 89
all 12935
imp 12936 89
imp 108 12937
imp 12860 12938
all 12939
= 3598 112
imp 12941 89
all 12942
imp 12943 89
+ 3234 17
+ 12945 1
= 12946 135
imp 12947 89
all 12948
imp 12949 89
imp 108 12950
imp 12944 12951
all 12952
all 12953
spec 144 1700 3721
spec 12954 1700 12955
spec 12940 231 12956
spec 12930 450 12957
spec 92 1700 3721
mp 12915 12958 12959
= 2244 5
imp 12961 89
all 12962
imp 12963 89
= 1589 6
imp 12965 89
all 12966
imp 12967 89
imp 12964 12968
spec 175 112 3721
spec 12969 51 12970
mp 2008 12971 3721
mp 1699 12960 12972
mp 12896 12911 12973
* 450 6
+ 12975 1
= 12976 3227
imp 12977 89
all 12978
imp 12979 89
= 12888 12975
imp 12981 89
all 12982
imp 12983 89
* 450 168
= 12902 12985
imp 12986 89
all 12987
imp 12988 89
+ 12985 1
= 12990 5
imp 12991 89
all 12992
imp 12993 89
imp 12994 12906
imp 12989 12995
+ 3227 450
+ 12997 1
= 12998 17
imp 12999 89
all 13000
imp 13001 89
= 12998 5
imp 13003 89
all 13004
imp 13005 89
imp 108 13006
imp 13002 13007
all 13008
* 450 193
spec 125 12909 3721
spec 13009 13010 13011
spec 12996 2720 13012
= 12909 13010
= 12887 1
imp 13015 12906
spec 110 12909 3721
spec 13016 13010 13017
+ 51 12693
+ 51 13019
= 1 12975
= 12975 1
* 3796 219
* 3796 3821
= 13024 1
+ 219 219
+ 3821 3821
= 13027 1
+ 1 219
+ 51 13029
+ 5 3821
+ 51 13031
= 13032 219
spec 12704 1 12706
refl 13030
law 13035
subst 13033 13029 13019 13034 13036
+ 3821 1
= 13038 12703
all 13039
spec 23 51 3721
spec 13040 1 13041
spec 13039 219 13042
subst 13028 13030 13020 13037 13043
* 51 219
+ 13045 13045
* 51 3821
+ 13047 13047
= 13048 1
+ 219 13045
+ 3821 13047
= 13051 13038
= 13047 1
* 51 51
+ 13054 55
+ 13054 452
= 13056 1
+ 51 55
+ 51 452
= 13059 219
refl 13058
law 13061
subst 13060 55 1 12766 13062
= 13056 12770
spec 56 51 3721
refl 13055
law 13066
subst 13064 13054 51 13065 13067
subst 13057 13058 219 13063 13068
= 13045 13055
* 51 8
+ 452 55
= 13071 13072
all 13073
spec 74 51 3721
spec 13074 51 13075
spec 13070 1 13076
subst 13053 13055 219 13069 13077
refl 13050
law 13079
subst 13052 13045 219 13078 13080
+ 1 13047
= 13048 13082
refl 13046
law 13084
subst 13083 13045 219 13078 13085
subst 13049 13050 13026 13081 13086
spec 3820 219 3827
subst 13025 13046 13026 13087 13088
subst 13025 13026 13020 13044 13089
* 3796 193
* 3796 6
= 13092 3818
= 6 1
spec 15 1 3721
spec 14 51 13095
+ 5 51
= 1 13097
= 13097 1
s 3793
+ 5 0
s 13101
= 13102 193
add0 1
law 13104
refl 13100
law 13106
subst 13103 3793 1 13105 13107
addS 1 0
law 13109
subst 13099 13100 193 13108 13110
refl 3861
law 13112
subst 13098 3861 193 13111 13113
subst 13094 3861 219 13096 13114
refl 13091
law 13116
subst 13093 193 219 13115 13117
* 1 6
= 12975 13119
refl 13010
law 13121
subst 13120 450 3796 3846 13122
subst 13022 13091 13023 13118 13123
subst 13022 13023 13020 13090 13124
subst 13021 13010 13020 13125 13122
+ 12693 3796
+ 12696 3796
= 13128 1
+ 51 219
+ 1 13130
+ 51 3821
+ 5 13132
= 13133 1
spec 12704 219 12706
subst 13134 13030 13020 13037 13135
+ 1 3796
+ 1 13137
+ 5 3796
+ 5 13139
= 13140 8
= 13139 1
+ 51 3861
+ 51 13097
= 13144 219
refl 13143
law 13146
subst 13145 3861 219 13096 13147
spec 12704 51 12706
subst 13142 13143 13130 13148 13149
refl 13138
law 13151
subst 13141 13137 13130 13150 13152
spec 12719 3796 12721
subst 13129 13138 13131 13153 13154
subst 13129 13131 13020 13136 13155
+ 12693 450
+ 12696 450
= 13158 12717
refl 13157
law 13160
subst 13159 450 3796 3846 13161
+ 1 450
= 12887 13163
refl 12909
law 13165
subst 13164 1700 12693 12782 13166
subst 13015 13157 13127 13162 13167
subst 13015 13127 13020 13156 13168
subst 13015 13020 13010 13126 13169
mp 13014 13018 13170
mp 12984 13013 13171
= 12990 3234
imp 13173 89
all 13174
imp 13175 89
imp 12868 12994
imp 13176 13177
* 450 231
+ 13179 1
= 13180 17
imp 13181 89
all 13182
imp 13183 89
= 13180 5
imp 13185 89
all 13186
imp 13187 89
imp 108 13188
imp 13184 13189
all 13190
spec 125 13010 3721
spec 13191 2720 13192
spec 13178 2720 13193
= 12990 1868
imp 13195 89
all 13196
imp 13197 89
imp 186 13198
imp 2417 13199
= 4285 1868
imp 13201 89
all 13202
imp 13203 89
imp 108 13204
imp 2417 13205
all 13206
= 4285 148
imp 13208 89
all 13209
imp 13210 89
imp 108 13211
imp 1949 13212
all 13213
all 13214
spec 157 450 3721
spec 13215 450 13216
spec 13207 193 13217
spec 13200 17 13218
spec 92 450 3721
mp 2417 13219 13220
mp 253 13221 3721
mp 12980 13194 13222
= 2720 2720
imp 3795 12868
spec 110 2720 3721
spec 13225 2720 13226
mp 13224 13227 3848
mp 12860 13223 13228
mp 12980 13172 13229
mp 12892 12974 13230
mp 12641 12886 13231
mp 12860 13232 13228
mp 12641 12856 13233
mp 12561 3721 13234
+ 12541 12555
= 13236 1
* 450 254
+ 13238 112
* 450 687
+ 13240 127
= 13241 1701
refl 13239
law 13243
subst 13242 254 127 3721 13244
+ 2139 112
+ 2139 13246
+ 1 13247
+ 1 13248
= 1 13241
= 13241 1
+ 2139 2139
+ 1 13252
+ 1 13253
+ 13254 112
* 17 112
+ 13256 13256
+ 5 13257
+ 5 13258
+ 13259 127
= 13260 1
+ 13253 112
+ 1 13262
+ 13258 127
+ 5 13264
= 13265 8
= 13264 1
+ 13252 112
+ 1 13268
+ 13257 127
+ 5 13270
= 13271 8
+ 13257 1
+ 13256 1
+ 13256 13274
= 13273 13275
* 112 127
+ 13277 5
+ 13278 1
+ 13277 8
= 13279 13280
all 13281
spec 23 2139 3721
spec 13282 2139 13283
spec 13276 112 13284
refl 13269
law 13286
subst 13272 13268 13247 13285 13287
+ 13258 1
+ 5 13273
= 13289 13290
spec 22 13252 12720
spec 13291 112 13292
subst 13267 13269 13248 13288 13293
refl 13263
law 13295
subst 13266 13262 13248 13294 13296
+ 13259 1
+ 5 13289
= 13298 13299
spec 22 13253 12720
spec 13300 112 13301
subst 13261 13263 13249 13297 13302
= 13241 12729
= 13240 1
+ 1 2139
* 3796 13306
+ 5 13256
* 3796 13308
= 13309 1
+ 13306 13306
+ 13308 13308
= 13312 1
+ 2139 13306
+ 1 13314
+ 13256 13308
+ 5 13316
= 13317 8
+ 13256 8
+ 5 13274
= 13319 13320
+ 13277 1
+ 5 13322
= 13280 13323
all 13324
spec 34 2139 3721
spec 13325 1 13326
spec 13321 2139 13327
refl 13315
law 13329
subst 13318 13314 13253 13328 13330
+ 13308 1
= 13332 13320
spec 22 2139 12720
spec 13333 13306 13334
subst 13313 13315 13254 13331 13335
* 51 13306
+ 13337 13337
* 51 13308
+ 13339 13339
= 13340 1
+ 13306 13337
+ 13308 13339
= 13343 13332
= 13339 1
* 51 2139
+ 55 13346
* 51 13256
+ 452 13348
= 13349 1
+ 1 13346
+ 5 13348
= 13352 8
spec 56 2139 3721
refl 13351
law 13355
subst 13353 13346 2139 13354 13356
+ 1 13348
= 13349 13358
refl 13347
law 13360
subst 13359 55 1 12766 13361
subst 13350 13351 13306 13357 13362
spec 13074 1 13075
spec 13073 2139 13364
subst 13345 13347 13306 13363 13365
refl 13342
law 13367
subst 13344 13337 13306 13366 13368
+ 1 13339
= 13340 13370
refl 13338
law 13372
subst 13371 13337 13306 13366 13373
subst 13341 13342 13311 13369 13374
spec 3820 13306 3827
subst 13310 13338 13311 13375 13376
subst 13310 13311 13254 13336 13377
* 3796 254
* 3796 687
= 13380 3818
= 687 1
+ 2139 1
+ 1 13256
= 13274 13384
spec 15 2139 3721
spec 13385 1 13386
= 687 13
= 313 1209
spec 66 17 3721
spec 13389 5 13390
refl 254
law 13392
subst 13388 69 2139 13391 13393
subst 13382 13383 13306 13387 13394
refl 13379
law 13396
subst 13381 254 13306 13395 13397
= 13240 690
refl 13238
law 13400
subst 13399 450 3796 3846 13401
subst 13305 13379 13307 13398 13402
subst 13305 13307 13254 13378 13403
subst 13304 13238 13254 13404 13244
subst 13251 13255 13249 13303 13405
subst 13250 13239 13249 13406 13244
+ 13252 12689
+ 13257 12791
= 13409 1
+ 1 13246
+ 1 13411
+ 2139 13412
+ 13256 127
+ 5 13414
+ 5 13415
+ 13256 13416
= 13417 1
+ 2139 13411
+ 1 13419
+ 13256 13415
+ 5 13421
= 13422 8
spec 13321 13246 13327
refl 13420
law 13425
subst 13423 13419 13248 13424 13426
spec 13321 13411 13327
subst 13418 13420 13249 13427 13428
+ 2139 12689
+ 2139 13430
+ 13256 12791
+ 13256 13432
= 13433 13274
= 13432 1
+ 2139 3754
+ 1 13436
+ 13256 12790
+ 5 13438
= 13439 8
spec 13321 112 13327
refl 13437
law 13442
subst 13440 13436 13411 13441 13443
spec 13321 3754 13327
subst 13435 13437 13412 13444 13445
refl 13431
law 13447
subst 13434 13430 13412 13446 13448
spec 13276 12689 13284
subst 13410 13431 13413 13449 13450
subst 13410 13413 13249 13429 13451
+ 13252 2600
+ 13257 12555
= 13454 13273
refl 13453
law 13456
subst 13455 2600 12689 12848 13457
+ 1 12555
= 13236 13459
= 12541 1
* 3726 5
* 3734 17
= 13463 1
+ 69 69
+ 279 279
= 13466 1
+ 2139 69
+ 13256 279
= 13469 13274
refl 13468
law 13471
subst 13470 69 2139 13391 13472
+ 1 279
= 13466 13474
refl 13465
law 13476
subst 13475 69 2139 13391 13477
subst 13467 13468 13252 13473 13478
* 3734 1
+ 313 313
= 13480 13481
* 3764 1
+ 12271 59
= 13483 13484
all 13485
spec 80 17 3721
spec 13486 17 13487
spec 13482 5 13488
subst 13464 13465 13252 13479 13489
* 1 17
= 12541 13491
refl 3232
law 13493
subst 13492 2720 3726 3850 13494
subst 13461 13462 13252 13490 13495
refl 12562
law 13497
subst 13460 3232 13252 13496 13498
subst 13237 13453 13408 13458 13499
subst 13237 13408 13249 13452 13500
subst 13237 13249 13239 13407 13501
subst 13237 13239 3235 13245 13502
mp 12563 13235 13503
intro 13504
mp 12566 12635 13505
intro 13506
mp 3210 3721 3721
intro 13508
intro 13509
mp 3212 3721 13510
intro 13511
dne 13512
mp 3210 13507 13513
intro 13514
mp 253 3721 3721
intro 13516
intro 13517
mp 3212 3721 13518
intro 13519
dne 13520
mp 253 13515 13521
intro 13522
mp 3213 13523 3721
mp 12554 3721 13524
intro 13525
gen 13526
mp 3215 12530 13527
intro 13528
dne 13529
intro 13530
intro 13531
intro 13532
gen 13533
gen 13534
gen 13535
gen 13536
mp 3253 12523 13537
intro 13538
* 127 750
s 13540
+ 13541 1
= 13542 3177
imp 13543 89
all 13544
imp 13545 89
+ 3182 13540
= 17 13547
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
imp 13546 13552
imp 13553 89
imp 13554 89
imp 3174 13555
imp 13556 89
imp 13557 89
imp 466 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
all 13564
imp 13565 89
= 169 1414
imp 13567 89
all 13568
imp 13569 89
imp 13570 1266
all 13571
all 13572
s 1001
* 13574 5
s 13575
= 358 13576
imp 13577 89
all 13578
imp 13579 89
* 1 13576
+ 13581 127
= 17 13582
imp 13583 89
all 13584
imp 13585 89
imp 13586 89
imp 13580 13587
imp 13588 89
imp 13589 89
imp 13573 13590
imp 13591 89
imp 13592 89
imp 466 13593
imp 13594 89
imp 13595 89
all 13596
imp 13597 89
imp 13598 89
all 13599
imp 13600 89
= 380 13576
imp 13602 89
all 13603
imp 13604 89
+ 13581 112
= 17 13606
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
imp 13605 13611
imp 13612 89
imp 13613 89
imp 13573 13614
imp 13615 89
imp 13616 89
imp 466 13617
imp 13618 89
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
imp 13625 104
imp 13601 13626
= 169 1478
imp 13628 89
all 13629
imp 13630 89
imp 13631 2265
all 13632
all 13633
s 3167
* 13635 5
s 13636
= 358 13637
imp 13638 89
all 13639
imp 13640 89
* 1 13637
+ 13642 127
= 17 13643
imp 13644 89
all 13645
imp 13646 89
imp 13647 89
imp 13641 13648
imp 13649 89
imp 13650 89
imp 13634 13651
imp 13652 89
imp 13653 89
imp 466 13654
imp 13655 89
imp 13656 89
all 13657
imp 13658 89
imp 13659 89
all 13660
imp 13661 89
= 380 13637
imp 13663 89
all 13664
imp 13665 89
+ 13642 112
= 17 13667
imp 13668 89
all 13669
imp 13670 89
imp 13671 89
imp 13666 13672
imp 13673 89
imp 13674 89
imp 13634 13675
imp 13676 89
imp 13677 89
imp 466 13678
imp 13679 89
imp 13680 89
all 13681
imp 13682 89
imp 13683 89
all 13684
imp 13685 89
imp 13686 104
imp 13662 13687
all 13688
* 5 1469
s 13690
+ 13691 1
= 13692 491
imp 13693 89
all 13694
imp 13695 89
+ 496 13690
= 127 13697
imp 13698 89
all 13699
imp 13700 89
imp 13701 89
imp 13696 13702
imp 13703 89
imp 485 13704
imp 1162 13705
all 13706
all 13707
imp 13708 1233
imp 13709 89
imp 13710 89
imp 466 13711
imp 13712 89
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 13708 1197
imp 13720 89
imp 13721 89
imp 466 13722
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
imp 13727 89
all 13728
imp 13729 89
imp 13730 104
imp 13719 13731
all 13732
all 13733
spec 1249 112 3721
spec 13734 168 13735
spec 13689 1 13736
spec 13627 1921 13737
mp 3202 13738 3721
imp 2194 2281
imp 13740 89
imp 13741 89
imp 466 13742
imp 13743 89
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
all 13748
imp 13749 89
* 112 757
s 13751
+ 13752 1
= 13753 13576
imp 13754 89
all 13755
imp 13756 89
+ 13581 13751
= 17 13758
imp 13759 89
all 13760
imp 13761 89
imp 13762 89
imp 13757 13763
imp 13764 89
imp 13765 89
imp 13573 13766
imp 13767 89
imp 13768 89
imp 466 13769
imp 13770 89
imp 13771 89
all 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
imp 13750 13777
imp 895 2265
all 13779
all 13780
imp 13781 989
imp 13782 89
imp 13783 89
imp 466 13784
imp 13785 89
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
all 13790
imp 13791 89
imp 1005 2265
all 13793
all 13794
* 112 902
s 13796
+ 13797 1
= 13798 1014
imp 13799 89
all 13800
imp 13801 89
+ 1019 13796
= 17 13803
imp 13804 89
all 13805
imp 13806 89
imp 13807 89
imp 13802 13808
imp 13809 89
imp 13810 89
imp 13795 13811
imp 13812 89
imp 13813 89
imp 466 13814
imp 13815 89
imp 13816 89
all 13817
imp 13818 89
imp 13819 89
all 13820
imp 13821 89
imp 13792 13822
all 13823
spec 1042 112 3721
spec 13824 17 13825
spec 13778 5 13826
mp 1244 13827 3721
mp 13566 13739 13828
intro 13829
intro 13830
gen 13831
gen 13832
gen 13833
gen 13834
mp 3209 13539 13835
intro 13836
mp 3149 3721 3721
intro 13838
intro 13839
mp 3151 3721 13840
intro 13841
dne 13842
mp 3146 3721 3721
intro 13844
intro 13845
mp 3148 13843 13846
intro 13847
dne 13848
mp 3143 3721 3721
intro 13850
intro 13851
mp 3145 13849 13852
intro 13853
dne 13854
mp 3140 3721 3721
intro 13856
intro 13857
mp 3142 13855 13858
intro 13859
dne 13860
mp 3137 3721 3721
intro 13862
intro 13863
mp 3139 13861 13864
intro 13865
dne 13866
mp 2860 13867 3721
mp 2635 13868 3721
mp 2544 13869 3721
mp 2540 13870 3721
subst 1748 1 750 13871 4068
mp 3116 3721 3721
intro 13873
intro 13874
mp 3118 3721 13875
intro 13876
dne 13877
mp 3113 3721 3721
intro 13879
intro 13880
mp 3115 13878 13881
intro 13882
dne 13883
mp 3110 3721 3721
intro 13885
intro 13886
mp 3112 13884 13887
intro 13888
dne 13889
mp 3107 3721 3721
intro 13891
intro 13892
mp 3109 13890 13893
intro 13894
dne 13895
mp 3104 3721 3721
intro 13897
intro 13898
mp 3106 13896 13899
intro 13900
dne 13901
mp 2860 13902 3721
mp 2635 13903 3721
mp 2544 13904 3721
mp 2540 13905 3721
subst 402 750 1 13872 13906
intro 13907
imp 614 1766
imp 848 13909
spec 214 17 3721
spec 13910 51 13911
mp 1953 13912 3721
= 0 17
imp 13914 89
= 2 112
imp 13916 89
all 13917
imp 13918 89
imp 4792 223
imp 97 13920
spec 210 0 3721
spec 13921 17 13922
spec 97 17 3721
mp 13919 13923 13924
subst 191 0 17 3721 4790
mp 268 3721 13926
intro 13927
mp 13915 13925 13928
mp 274 13913 13929
mp 2540 13908 13930
mp 104 3721 13931
intro 13932
mp 3134 3721 3721
intro 13934
intro 13935
mp 3139 13861 13936
intro 13937
dne 13938
mp 2860 13939 3721
mp 2635 13940 3721
mp 2544 13941 3721
mp 268 13942 3721
subst 1748 1 757 13943 4068
mp 3101 3721 3721
intro 13945
intro 13946
mp 3106 13896 13947
intro 13948
dne 13949
mp 2860 13950 3721
mp 2635 13951 3721
mp 2544 13952 3721
mp 268 13953 3721
subst 402 757 1 13944 13954
mp 104 3721 13955
intro 13956
mp 5161 13933 13957
intro 13958
dne 13959
intro 13960
imp 2296 6398
imp 12964 13962
spec 214 112 3721
spec 13963 51 13964
mp 2008 13965 3721
= 0 112
imp 13967 89
= 2 127
imp 13969 89
all 13970
imp 13971 89
spec 13921 112 13922
spec 97 112 3721
mp 13972 13973 13974
subst 191 0 112 3721 4790
mp 1328 3721 13976
intro 13977
mp 13968 13975 13978
mp 610 13966 13979
mp 2544 13961 13980
mp 104 3721 13981
intro 13982
mp 3131 3721 3721
intro 13984
intro 13985
mp 3142 13855 13986
intro 13987
dne 13988
mp 2860 13989 3721
mp 2635 13990 3721
mp 1328 13991 3721
mp 2540 13992 3721
subst 1748 1 902 13993 4068
mp 3098 3721 3721
intro 13995
intro 13996
mp 3109 13890 13997
intro 13998
dne 13999
mp 2860 14000 3721
mp 2635 14001 3721
mp 1328 14002 3721
mp 2540 14003 3721
subst 402 902 1 13994 14004
intro 14005
mp 2540 14006 13930
mp 104 3721 14007
intro 14008
mp 3127 3721 3721
intro 14010
intro 14011
mp 3145 13849 14012
intro 14013
dne 14014
mp 2860 14015 3721
mp 2635 14016 3721
mp 1328 14017 3721
mp 268 14018 3721
subst 1748 1 935 14019 4068
mp 3093 3721 3721
intro 14021
intro 14022
mp 3112 13884 14023
intro 14024
dne 14025
mp 2860 14026 3721
mp 2635 14027 3721
mp 1328 14028 3721
mp 268 14029 3721
subst 402 935 1 14020 14030
mp 104 3721 14031
intro 14032
mp 5161 14009 14033
intro 14034
dne 14035
mp 104 3721 14036
intro 14037
mp 2636 13983 14038
intro 14039
dne 14040
mp 104 3721 14041
intro 14042
mp 3123 3721 3721
intro 14044
intro 14045
mp 3148 13843 14046
intro 14047
dne 14048
mp 1446 14049 3721
subst 1748 1 3086 14050 4068
mp 3088 3721 3721
intro 14052
intro 14053
mp 3115 13878 14054
intro 14055
dne 14056
mp 1446 14057 3721
subst 402 3086 1 14051 14058
mp 104 3721 14059
intro 14060
mp 2635 14043 14061
intro 14062
dne 14063
mp 104 3721 14064
intro 14065
mp 3121 3721 3721
intro 14067
intro 14068
mp 3151 3721 14069
intro 14070
dne 14071
mp 1445 14072 3721
subst 1748 1 3083 14073 4068
mp 3085 3721 3721
intro 14075
intro 14076
mp 3118 3721 14077
intro 14078
dne 14079
mp 1445 14080 3721
subst 402 3083 1 14074 14081
mp 104 3721 14082
intro 14083
mp 2860 14066 14084
intro 14085
dne 14086
intro 14087
intro 14088
intro 14089
intro 14090
gen 14091
gen 14092
gen 14093
gen 14094
gen 14095
gen 14096
gen 14097
gen 14098
gen 14099
gen 14100
mp 3166 13837 14101
intro 14102
+ 12194 750
= 1 14104
imp 1689 14105
= 1754 3042
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
imp 1753 14111
imp 14112 89
imp 1695 14113
imp 14114 89
imp 14106 14115
imp 14116 89
= 1 3042
imp 1689 14118
= 1754 3558
imp 14120 89
all 14121
imp 14122 89
imp 14123 89
imp 1753 14124
imp 14125 89
imp 1695 14126
imp 14127 89
imp 14119 14128
imp 14129 89
imp 14130 2560
+ 1868 902
= 1 14132
imp 1689 14133
+ 2720 935
= 1754 14135
imp 14136 89
all 14137
imp 14138 89
imp 14139 89
imp 1753 14140
imp 14141 89
imp 1695 14142
imp 14143 89
imp 14134 14144
imp 14145 89
imp 14146 2637
all 14147
imp 12398 14148
spec 2736 750 3721
spec 14149 1416 14150
mp 7478 14151 3721
spec 14131 1 14152
imp 1689 104
= 2617 5
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
imp 2616 14159
imp 14160 89
imp 1695 14161
imp 14162 89
imp 14154 14163
imp 14164 89
imp 2692 269
+ 3800 1
= 14167 3042
imp 14168 89
imp 2701 14169
imp 14170 89
imp 14171 89
all 14172
imp 14173 89
imp 2697 14174
imp 14175 89
imp 14166 14176
imp 14177 89
= 2702 3558
imp 14179 89
imp 2701 14180
imp 14181 89
imp 14182 89
all 14183
imp 14184 89
imp 2697 14185
imp 14186 89
imp 2693 14187
imp 14188 89
imp 14189 14118
spec 2715 14104 3721
spec 14190 5 14191
= 12229 3558
imp 14193 89
imp 336 14194
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
imp 223 14199
imp 14200 89
imp 12228 14201
imp 14202 89
imp 2981 1119
imp 14204 89
imp 14205 89
imp 466 14206
imp 14207 89
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
all 14212
imp 14213 89
imp 14214 1131
spec 1133 450 3721
spec 14215 17 14216
mp 3040 14217 3721
subst 14203 17 51 14218 3721
mp 14178 14192 14219
subst 14165 5 14104 14220 3721
mp 14117 14153 14221
subst 1748 1 750 14222 4068
= 750 2856
imp 4969 14224
imp 2593 14225
= 757 51
= 750 1639
imp 14227 14228
imp 2593 14229
= 902 51
= 750 2789
imp 4969 14232
imp 14231 14233
= 750 1648
imp 14227 14235
imp 14231 14236
imp 14237 89
imp 14234 14238
imp 14239 89
imp 14240 89
imp 14230 14241
imp 14242 89
imp 14243 89
imp 14226 14244
imp 14245 89
= 112 2856
imp 4969 14247
imp 2593 14248
= 112 1639
imp 14227 14250
imp 2593 14251
= 112 2789
imp 4969 14253
imp 14231 14254
= 112 1648
imp 14227 14256
imp 14231 14257
imp 14258 89
imp 14255 14259
imp 14260 89
imp 14261 89
imp 14252 14262
imp 14263 89
imp 14264 89
imp 14249 14265
imp 14266 89
= 127 2852
imp 2593 14268
imp 5234 14269
= 127 2856
imp 14231 14271
imp 5234 14272
= 935 51
= 127 1639
imp 2593 14275
imp 14274 14276
= 127 2789
imp 14231 14278
imp 14274 14279
imp 14280 89
imp 14277 14281
imp 14282 89
imp 14283 89
imp 14273 14284
imp 14285 89
imp 14286 89
imp 14270 14287
imp 14288 89
imp 2593 2867
imp 5234 14290
imp 14231 2872
imp 5234 14292
imp 2593 2877
imp 14274 14294
imp 14231 5166
imp 14274 14296
imp 14297 89
imp 14295 14298
imp 14299 89
imp 14300 89
imp 14293 14301
imp 14302 89
imp 14303 89
imp 14291 14304
imp 14305 89
imp 14306 6398
imp 14289 14307
imp 12403 14308
imp 12446 14309
+ 1469 1
= 14311 51
imp 14312 89
all 14313
imp 14314 89
= 5 2861
imp 5234 14316
imp 2961 14317
= 5 2852
imp 14274 14319
imp 2961 14320
= 1416 51
= 5 2856
imp 5234 14323
imp 14322 14324
= 5 1639
imp 14274 14326
imp 14322 14327
imp 14328 89
imp 14325 14329
imp 14330 89
imp 14331 89
imp 14321 14332
imp 14333 89
imp 14334 89
imp 14318 14335
imp 14336 89
imp 5234 2862
imp 2961 14338
imp 14274 2867
imp 2961 14340
imp 5234 2872
imp 14322 14342
imp 14274 2877
imp 14322 14344
imp 14345 89
imp 14343 14346
imp 14347 89
imp 14348 89
imp 14341 14349
imp 14350 89
imp 14351 89
imp 14339 14352
imp 14353 89
imp 14354 104
imp 14337 14355
imp 12446 14356
imp 14315 14357
all 14358
+ 1390 1
= 14360 51
imp 14361 89
all 14362
imp 14363 89
= 5 3403
imp 268 14365
imp 5549 14366
imp 2540 14316
imp 5549 14368
= 1469 51
imp 268 14319
imp 14370 14371
imp 2540 14323
imp 14370 14373
imp 14374 89
imp 14372 14375
imp 14376 89
imp 14377 89
imp 14369 14378
imp 14379 89
imp 14380 89
imp 14367 14381
imp 14382 89
imp 268 3404
imp 5549 14384
imp 2540 2862
imp 5549 14386
imp 268 2867
imp 14370 14388
imp 2540 2872
imp 14370 14390
imp 14391 89
imp 14389 14392
imp 14393 89
imp 14394 89
imp 14387 14395
imp 14396 89
imp 14397 89
imp 14385 14398
imp 14399 89
imp 14400 104
imp 14383 14401
imp 1953 14402
imp 14364 14403
all 14404
all 14405
= 5 5885
imp 268 14407
imp 1328 14408
imp 2540 14365
imp 1328 14410
imp 268 14316
imp 2544 14412
imp 2540 14319
imp 2544 14414
imp 14415 89
imp 14413 14416
imp 14417 89
imp 14418 89
imp 14411 14419
imp 14420 89
imp 14421 89
imp 14409 14422
imp 14423 89
imp 268 5886
imp 1328 14425
imp 2540 3404
imp 1328 14427
imp 268 2862
imp 2544 14429
imp 2540 2867
imp 2544 14431
imp 14432 89
imp 14430 14433
imp 14434 89
imp 14435 89
imp 14428 14436
imp 14437 89
imp 14438 89
imp 14426 14439
imp 14440 89
imp 14441 104
imp 14424 14442
imp 1953 14443
imp 2008 14444
all 14445
all 14446
all 14447
= 5 5991
imp 268 14449
imp 1328 14450
imp 2540 14407
imp 1328 14452
imp 2544 14366
imp 14454 2551
imp 14455 89
imp 14456 89
imp 14453 14457
imp 14458 89
imp 14459 89
imp 14451 14460
imp 14461 89
imp 268 5992
imp 1328 14463
imp 2540 5886
imp 1328 14465
imp 2544 14384
imp 14467 2572
imp 14468 89
imp 14469 89
imp 14466 14470
imp 14471 89
imp 14472 89
imp 14464 14473
imp 14474 89
imp 14475 104
imp 14462 14476
imp 1953 14477
imp 2008 14478
all 14479
all 14480
all 14481
all 14482
= 5 6063
imp 268 14484
imp 1328 14485
imp 2540 14449
imp 1328 14487
imp 14488 2554
imp 14489 89
imp 14490 89
imp 14486 14491
imp 14492 89
imp 268 6064
imp 1328 14494
imp 2540 5992
imp 1328 14496
imp 14497 2575
imp 14498 89
imp 14499 89
imp 14495 14500
imp 14501 89
imp 14502 104
imp 14493 14503
imp 1953 14504
imp 2008 14505
all 14506
all 14507
all 14508
all 14509
all 14510
imp 268 9436
imp 1328 14512
imp 14513 2557
imp 14514 89
imp 1328 9388
imp 14516 2578
imp 14517 89
imp 14518 104
imp 14515 14519
imp 1953 14520
imp 2008 14521
all 14522
all 14523
all 14524
all 14525
all 14526
all 14527
spec 2591 2856 3721
spec 14528 1639 14529
spec 14511 2789 14530
spec 14483 1648 14531
spec 14448 902 14532
spec 14406 757 14533
spec 14359 112 14534
spec 14310 750 14535
mp 12403 14536 3721
mp 12398 14537 3721
= 3558 0
= 112 10224
imp 14539 14540
= 3042 0
* 2789 902
= 112 14543
imp 14542 14544
imp 14539 89
imp 14542 89
imp 14547 14249
imp 14546 14548
imp 14547 14252
imp 14546 14550
imp 14547 14255
imp 14546 14552
imp 14547 14258
imp 14546 14554
imp 14555 89
imp 14553 14556
imp 14557 89
imp 14558 89
imp 14551 14559
imp 14560 89
imp 14561 89
imp 14549 14562
imp 14563 89
imp 14564 89
imp 14545 14565
imp 14566 89
imp 14567 89
imp 14541 14568
imp 14569 89
= 757 3042
imp 1689 14571
= 8339 3558
imp 14573 89
all 14574
imp 14575 89
imp 14576 89
imp 8338 14577
imp 14578 89
imp 1695 14579
imp 14580 89
imp 14572 14581
imp 14582 89
= 902 3558
imp 1689 14584
= 8451 7378
imp 14586 89
all 14587
imp 14588 89
imp 14589 89
imp 8450 14590
imp 14591 89
imp 1695 14592
imp 14593 89
imp 14585 14594
imp 14595 89
= 935 7378
imp 1689 14597
= 8577 2926
imp 14599 89
all 14600
imp 14601 89
imp 14602 89
imp 8576 14603
imp 14604 89
imp 1695 14605
imp 14606 89
imp 14598 14607
imp 14608 89
= 7378 0
= 1 10372
imp 14610 14611
* 1639 935
= 1 14613
imp 14539 14614
imp 14610 89
imp 14546 14291
imp 14616 14617
imp 14546 14293
imp 14616 14619
imp 14546 14295
imp 14616 14621
imp 14546 14297
imp 14616 14623
imp 14624 89
imp 14622 14625
imp 14626 89
imp 14627 89
imp 14620 14628
imp 14629 89
imp 14630 89
imp 14618 14631
imp 14632 89
imp 14633 89
imp 14615 14634
imp 14635 89
imp 14636 89
imp 14612 14637
imp 14638 89
imp 14639 14306
imp 14596 14640
imp 14609 14641
imp 7099 14642
= 1416 2926
imp 1689 14644
= 8692 2913
imp 14646 89
all 14647
imp 14648 89
imp 14649 89
imp 8691 14650
imp 14651 89
imp 1695 14652
imp 14653 89
imp 14645 14654
imp 14655 89
= 5 7378
imp 1689 14657
= 2617 2926
imp 14659 89
all 14660
imp 14661 89
imp 14662 89
imp 2616 14663
imp 14664 89
imp 1695 14665
imp 14666 89
imp 14658 14667
imp 14668 89
= 2926 0
imp 14670 2854
* 2856 1416
= 1 14672
imp 14610 14673
imp 14670 89
imp 2961 2863
imp 14616 14676
imp 14675 14677
imp 2961 2868
imp 14616 14679
imp 14675 14680
imp 14322 2873
imp 14616 14682
imp 14675 14683
imp 14322 2878
imp 14616 14685
imp 14675 14686
imp 14687 89
imp 14684 14688
imp 14689 89
imp 14690 89
imp 14681 14691
imp 14692 89
imp 14693 89
imp 14678 14694
imp 14695 89
imp 14696 89
imp 14674 14697
imp 14698 89
imp 14699 89
imp 14671 14700
imp 14701 89
imp 14685 89
imp 14682 14703
imp 14704 89
imp 14705 89
imp 14679 14706
imp 14707 89
imp 14708 89
imp 14676 14709
imp 14710 89
imp 14702 14711
imp 14669 14712
imp 14656 14713
imp 7182 14714
all 14715
= 17 2913
imp 1689 14717
= 2600 3452
imp 14719 89
all 14720
imp 14721 89
imp 14722 89
imp 2599 14723
imp 14724 89
imp 1695 14725
imp 14726 89
imp 14718 14727
imp 14728 89
= 5 2926
imp 1689 14730
= 2617 2913
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
imp 2616 14736
imp 14737 89
imp 1695 14738
imp 14739 89
imp 14731 14740
imp 14741 89
= 2913 0
imp 14743 3398
imp 14670 3401
imp 14743 89
imp 14675 3406
imp 14746 14747
imp 14675 3410
imp 14746 14749
imp 14675 3414
imp 14746 14751
imp 14675 3418
imp 14746 14753
imp 14754 89
imp 14752 14755
imp 14756 89
imp 14757 89
imp 14750 14758
imp 14759 89
imp 14760 89
imp 14748 14761
imp 14762 89
imp 14763 89
imp 14745 14764
imp 14765 89
imp 14766 89
imp 14744 14767
imp 14768 89
imp 3418 89
imp 3414 14770
imp 14771 89
imp 14772 89
imp 3410 14773
imp 14774 89
imp 14775 89
imp 3406 14776
imp 14777 89
imp 14769 14778
imp 14742 14779
imp 14729 14780
imp 7256 14781
all 14782
all 14783
= 17 3452
imp 1689 14785
= 2600 6484
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
imp 2599 14791
imp 14792 89
imp 1695 14793
imp 14794 89
imp 14786 14795
imp 14796 89
= 3452 0
imp 14798 5880
imp 1328 5883
imp 14798 89
imp 2636 5888
imp 14801 14802
imp 2636 5892
imp 14801 14804
imp 2636 5895
imp 14801 14806
imp 2636 5898
imp 14801 14808
imp 14809 89
imp 14807 14810
imp 14811 89
imp 14812 89
imp 14805 14813
imp 14814 89
imp 14815 89
imp 14803 14816
imp 14817 89
imp 14818 89
imp 14800 14819
imp 14820 89
imp 14821 89
imp 14799 14822
imp 14823 89
imp 5898 89
imp 5895 14825
imp 14826 89
imp 14827 89
imp 5892 14828
imp 14829 89
imp 14830 89
imp 5888 14831
imp 14832 89
imp 14824 14833
imp 2628 14834
imp 14797 14835
imp 7318 14836
all 14837
all 14838
all 14839
= 5991 0
imp 1446 5986
imp 1328 5989
imp 2636 5994
imp 2635 14844
imp 2636 5998
imp 2635 14846
imp 2636 6001
imp 2635 14848
imp 2636 6004
imp 2635 14850
imp 14851 89
imp 14849 14852
imp 14853 89
imp 14854 89
imp 14847 14855
imp 14856 89
imp 14857 89
imp 14845 14858
imp 14859 89
imp 14860 89
imp 14843 14861
imp 14862 89
imp 14863 89
imp 14842 14864
imp 14865 89
imp 6004 89
imp 6001 14867
imp 14868 89
imp 14869 89
imp 5998 14870
imp 14871 89
imp 14872 89
imp 5994 14873
imp 14874 89
imp 14866 14875
imp 2628 14876
imp 2611 14877
imp 14841 14878
all 14879
all 14880
all 14881
all 14882
= 6063 0
imp 1446 6058
imp 1328 6061
imp 2636 6066
imp 2635 14887
imp 2636 6070
imp 2635 14889
imp 2636 6073
imp 2635 14891
imp 14892 2655
imp 14893 89
imp 14894 89
imp 14890 14895
imp 14896 89
imp 14897 89
imp 14888 14898
imp 14899 89
imp 14900 89
imp 14886 14901
imp 14902 89
imp 14903 89
imp 14885 14904
imp 14905 89
imp 6073 2670
imp 14907 89
imp 14908 89
imp 6070 14909
imp 14910 89
imp 14911 89
imp 6066 14912
imp 14913 89
imp 14906 14914
imp 2628 14915
imp 2611 14916
imp 14884 14917
all 14918
all 14919
all 14920
all 14921
all 14922
= 6813 0
imp 1446 6808
imp 2636 6816
imp 2635 14926
imp 2636 6820
imp 2635 14928
imp 14929 2658
imp 14930 89
imp 14931 89
imp 14927 14932
imp 14933 89
imp 14934 89
imp 2634 14935
imp 14936 89
imp 14937 89
imp 14925 14938
imp 14939 89
imp 6820 2673
imp 14941 89
imp 14942 89
imp 6816 14943
imp 14944 89
imp 14940 14945
imp 2628 14946
imp 2611 14947
imp 14924 14948
all 14949
all 14950
all 14951
all 14952
all 14953
all 14954
= 6938 0
imp 2636 6941
imp 2635 14957
imp 14958 2661
imp 14959 89
imp 14960 89
imp 2634 14961
imp 14962 89
imp 14963 89
imp 2631 14964
imp 14965 89
imp 6941 2676
imp 14967 89
imp 14966 14968
imp 2628 14969
imp 2611 14970
imp 14956 14971
all 14972
all 14973
all 14974
all 14975
all 14976
all 14977
all 14978
spec 2690 2856 3721
spec 14979 1639 14980
spec 14955 2789 14981
spec 14923 1648 14982
spec 14883 3558 14983
spec 14840 3042 14984
spec 14784 902 14985
spec 14716 757 14986
spec 14643 112 14987
mp 7009 14988 3721
= 3558 3558
imp 14990 89
imp 8450 14991
imp 14992 89
+ 4235 1
= 14994 7378
imp 14995 89
imp 1753 14996
imp 14997 89
= 1 7378
imp 1689 14999
= 1754 2926
imp 15001 89
all 15002
imp 15003 89
imp 15004 89
imp 1753 15005
imp 15006 89
imp 1695 15007
imp 15008 89
imp 15000 15009
imp 15010 89
imp 14998 15011
= 4204 2926
imp 15013 89
imp 1753 15014
imp 15015 89
= 1 2926
imp 1689 15017
= 1754 2913
imp 15019 89
all 15020
imp 15021 89
imp 15022 89
imp 1753 15023
imp 15024 89
imp 1695 15025
imp 15026 89
imp 15018 15027
imp 15028 89
imp 15016 15029
all 15030
= 254 2913
imp 15032 89
imp 253 15033
imp 15034 89
= 1 2913
imp 268 15036
= 314 3452
imp 15038 89
all 15039
imp 15040 89
imp 15041 89
imp 253 15042
imp 15043 89
imp 274 15044
imp 15045 89
imp 15037 15046
imp 15047 89
imp 15035 15048
all 15049
all 15050
spec 329 3558 3721
spec 15051 450 15052
spec 15031 1390 15053
spec 15012 902 15054
= 12442 5
imp 15056 89
all 15057
imp 15058 89
= 5019 6
imp 15060 89
all 15061
imp 15062 89
imp 15059 15063
spec 175 902 3721
spec 15064 51 15065
mp 12403 15066 3721
mp 8450 3721 15067
refl 3558
law 15069
mp 14990 15068 15070
intro 15071
mp 14993 15055 15072
mp 14596 14989 15073
= 3042 3042
imp 15075 89
imp 8338 15076
imp 15077 89
+ 3557 1
= 15079 3558
imp 15080 89
imp 1753 15081
imp 15082 89
= 1 3558
imp 1689 15084
= 1754 7378
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
imp 1753 15090
imp 15091 89
imp 1695 15092
imp 15093 89
imp 15085 15094
imp 15095 89
imp 15083 15096
= 4204 7378
imp 15098 89
imp 1753 15099
imp 15100 89
imp 15101 15011
all 15102
= 254 2926
imp 15104 89
imp 253 15105
imp 15106 89
imp 268 15017
= 314 2913
imp 15109 89
all 15110
imp 15111 89
imp 15112 89
imp 253 15113
imp 15114 89
imp 274 15115
imp 15116 89
imp 15108 15117
imp 15118 89
imp 15107 15119
all 15120
all 15121
spec 329 3042 3721
spec 15122 450 15123
spec 15103 1469 15124
spec 15097 757 15125
= 12399 5
imp 15127 89
all 15128
imp 15129 89
= 2738 6
imp 15131 89
all 15132
imp 15133 89
imp 15130 15134
spec 175 757 3721
spec 15135 51 15136
mp 12398 15137 3721
mp 8338 3721 15138
refl 3042
law 15140
mp 15075 15139 15141
intro 15142
mp 15078 15126 15143
mp 14583 15074 15144
= 112 935
imp 1689 15146
= 1701 1416
imp 15148 89
all 15149
imp 15150 89
imp 15151 89
imp 1699 15152
imp 15153 89
imp 1695 15154
imp 15155 89
imp 15147 15156
imp 15157 89
imp 2692 5234
* 51 1416
+ 15160 1
= 15161 1416
imp 15162 89
imp 2701 15163
imp 15164 89
imp 15165 89
all 15166
imp 15167 89
imp 2697 15168
imp 15169 89
imp 15159 15170
imp 15171 89
imp 2692 14542
* 51 3558
+ 15174 1
= 15175 3558
imp 15176 89
imp 2701 15177
imp 15178 89
imp 15179 89
all 15180
imp 15181 89
imp 2697 15182
imp 15183 89
imp 15173 15184
imp 15185 89
imp 2692 14539
* 51 7378
+ 15188 1
= 15189 7378
imp 15190 89
imp 2701 15191
imp 15192 89
imp 15193 89
all 15194
imp 15195 89
imp 2697 15196
imp 15197 89
imp 15187 15198
imp 15199 89
imp 2981 509
imp 15201 89
imp 15202 89
imp 466 15203
imp 15204 89
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
all 15209
imp 15210 89
imp 2692 14610
* 51 2926
+ 15213 1
= 15214 2926
imp 15215 89
imp 2701 15216
imp 15217 89
imp 15218 89
all 15219
imp 15220 89
imp 2697 15221
imp 15222 89
imp 15212 15223
imp 15224 89
imp 2692 2961
* 51 1469
+ 15227 1
= 15228 1469
imp 15229 89
imp 2701 15230
imp 15231 89
imp 15232 89
all 15233
imp 15234 89
imp 2697 15235
imp 15236 89
imp 15226 15237
imp 15238 89
imp 1689 2962
= 1754 1469
imp 15241 89
all 15242
imp 15243 89
imp 15244 89
imp 1753 15245
imp 15246 89
imp 1695 15247
imp 15248 89
imp 15240 15249
imp 15250 89
imp 15251 14639
imp 14596 15252
imp 14609 15253
imp 15239 15254
imp 15200 15255
imp 15225 15256
imp 15211 15257
imp 2692 14670
* 51 2913
+ 15260 1
= 15261 2913
imp 15262 89
imp 2701 15263
imp 15264 89
imp 15265 89
all 15266
imp 15267 89
imp 2697 15268
imp 15269 89
imp 15259 15270
imp 15271 89
imp 2692 5549
* 51 1390
+ 15274 1
= 15275 1390
imp 15276 89
imp 2701 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
imp 2697 15282
imp 15283 89
imp 15273 15284
imp 15285 89
imp 1689 3667
= 1754 1390
imp 15288 89
all 15289
imp 15290 89
imp 15291 89
imp 1753 15292
imp 15293 89
imp 1695 15294
imp 15295 89
imp 15287 15296
imp 15297 89
imp 15298 14702
imp 14669 15299
imp 14656 15300
imp 15286 15301
imp 15225 15302
imp 15272 15303
imp 15211 15304
all 15305
imp 2692 14743
* 51 3452
+ 15308 1
= 15309 3452
imp 15310 89
imp 2701 15311
imp 15312 89
imp 15313 89
all 15314
imp 15315 89
imp 2697 15316
imp 15317 89
imp 15307 15318
imp 15319 89
imp 2692 5697
* 51 1648
+ 15322 1
= 15323 1648
imp 15324 89
imp 2701 15325
imp 15326 89
imp 15327 89
all 15328
imp 15329 89
imp 2697 15330
imp 15331 89
imp 15321 15332
imp 15333 89
imp 10177 14769
imp 14742 15335
imp 14729 15336
imp 15334 15337
imp 15272 15338
imp 15320 15339
imp 15211 15340
all 15341
all 15342
imp 2692 14798
* 51 6484
+ 15345 1
= 15346 6484
imp 15347 89
imp 2701 15348
imp 15349 89
imp 15350 89
all 15351
imp 15352 89
imp 2697 15353
imp 15354 89
imp 15344 15355
imp 15356 89
imp 2692 1328
* 51 127
+ 15359 1
= 15360 2789
imp 15361 89
imp 2701 15362
imp 15363 89
imp 15364 89
all 15365
imp 15366 89
imp 2697 15367
imp 15368 89
imp 15358 15369
imp 15370 89
= 5 2913
imp 1689 15372
= 2617 3452
imp 15374 89
all 15375
imp 15376 89
imp 15377 89
imp 2616 15378
imp 15379 89
imp 1695 15380
imp 15381 89
imp 15373 15382
imp 15383 89
imp 14743 5883
imp 14746 5888
imp 14801 15386
imp 14746 5892
imp 14801 15388
imp 14746 5895
imp 14801 15390
imp 14746 5898
imp 14801 15392
imp 15393 89
imp 15391 15394
imp 15395 89
imp 15396 89
imp 15389 15397
imp 15398 89
imp 15399 89
imp 15387 15400
imp 15401 89
imp 15402 89
imp 15385 15403
imp 15404 89
imp 15405 89
imp 14799 15406
imp 15407 89
imp 2851 15408
imp 15384 15409
imp 14797 15410
imp 15371 15411
imp 15320 15412
imp 15357 15413
imp 15211 15414
all 15415
all 15416
all 15417
= 6484 0
imp 2692 15419
* 51 7411
+ 15421 1
= 15422 7411
imp 15423 89
imp 2701 15424
imp 15425 89
imp 15426 89
all 15427
imp 15428 89
imp 2697 15429
imp 15430 89
imp 15420 15431
imp 15432 89
imp 2692 1446
* 51 359
+ 15435 1
= 15436 6484
imp 15437 89
imp 2701 15438
imp 15439 89
imp 15440 89
all 15441
imp 15442 89
imp 2697 15443
imp 15444 89
imp 15434 15445
imp 15446 89
= 15360 1639
imp 15448 89
imp 2701 15449
imp 15450 89
imp 15451 89
all 15452
imp 15453 89
imp 2697 15454
imp 15455 89
imp 15358 15456
imp 15457 89
= 17 6484
imp 1689 15459
= 2600 7411
imp 15461 89
all 15462
imp 15463 89
imp 15464 89
imp 2599 15465
imp 15466 89
imp 1695 15467
imp 15468 89
imp 15460 15469
imp 15470 89
imp 15419 5986
imp 15419 89
imp 15473 5995
imp 15473 5999
imp 15473 6002
imp 15473 6005
imp 15477 89
imp 15476 15478
imp 15479 89
imp 15480 89
imp 15475 15481
imp 15482 89
imp 15483 89
imp 15474 15484
imp 15485 89
imp 15486 89
imp 5990 15487
imp 15488 89
imp 15489 89
imp 15472 15490
imp 15491 89
imp 2851 15492
imp 2839 15493
imp 15471 15494
imp 15458 15495
imp 15447 15496
imp 15433 15497
imp 15211 15498
all 15499
all 15500
all 15501
all 15502
imp 2692 1445
+ 11056 1
= 15505 7479
imp 15506 89
imp 2701 15507
imp 15508 89
imp 15509 89
all 15510
imp 15511 89
imp 2697 15512
imp 15513 89
imp 15504 15514
imp 15515 89
= 15436 7411
imp 15517 89
imp 2701 15518
imp 15519 89
imp 15520 89
all 15521
imp 15522 89
imp 2697 15523
imp 15524 89
imp 15434 15525
imp 15526 89
= 15360 2856
imp 15528 89
imp 2701 15529
imp 15530 89
imp 15531 89
all 15532
imp 15533 89
imp 2697 15534
imp 15535 89
imp 15358 15536
imp 15537 89
imp 15538 6096
imp 15527 15539
imp 15516 15540
imp 15211 15541
all 15542
all 15543
all 15544
all 15545
all 15546
= 2738 453
imp 15548 89
all 15549
imp 15550 89
+ 458 935
= 17 15552
imp 15553 89
all 15554
imp 15555 89
imp 15556 89
imp 15551 15557
imp 15558 89
imp 15559 89
imp 2981 15560
imp 15561 89
imp 15562 89
imp 466 15563
imp 15564 89
imp 15565 89
all 15566
imp 15567 89
imp 15568 89
all 15569
imp 15570 89
= 2774 8433
imp 15572 89
imp 2772 15573
imp 15574 89
imp 15575 89
all 15576
imp 15577 89
imp 2768 15578
imp 15579 89
imp 2764 15580
imp 15581 89
= 2788 7479
imp 15583 89
imp 2772 15584
imp 15585 89
imp 15586 89
all 15587
imp 15588 89
imp 2768 15589
imp 15590 89
imp 2786 15591
imp 15592 89
imp 15593 7590
imp 15582 15594
imp 15571 15595
all 15596
all 15597
all 15598
all 15599
all 15600
all 15601
= 2774 8559
imp 15603 89
imp 2772 15604
imp 15605 89
imp 15606 89
all 15607
imp 15608 89
imp 2768 15609
imp 15610 89
imp 2764 15611
imp 15612 89
= 2788 8433
imp 15614 89
imp 2772 15615
imp 15616 89
imp 15617 89
all 15618
imp 15619 89
imp 2768 15620
imp 15621 89
imp 2786 15622
imp 15623 89
imp 6056 6971
imp 15624 15625
imp 15613 15626
imp 2762 15627
all 15628
all 15629
all 15630
all 15631
all 15632
all 15633
all 15634
spec 15635 0 3721
spec 15602 51 15636
spec 15547 3558 15637
spec 15503 3042 15638
spec 15418 935 15639
spec 15343 902 15640
spec 15306 757 15641
spec 15258 112 15642
spec 520 450 3721
mp 15211 15643 15644
+ 15174 0
= 15646 3558
imp 15647 89
imp 2697 15648
imp 15649 89
imp 15193 15225
= 2702 2926
imp 15652 89
imp 2701 15653
imp 15654 89
= 14167 2913
imp 15656 89
imp 2701 15657
imp 15658 89
imp 15659 89
all 15660
imp 15661 89
imp 2697 15662
imp 15663 89
imp 14166 15664
imp 15665 89
imp 15655 15666
all 15667
= 280 3452
imp 15669 89
imp 278 15670
imp 15671 89
imp 15672 89
all 15673
imp 15674 89
imp 274 15675
imp 15676 89
imp 270 15677
imp 15678 89
imp 15035 15679
all 15680
all 15681
spec 295 3558 3721
spec 15682 51 15683
spec 15668 3558 15684
spec 15651 0 15685
mp 2697 3721 4796
+ 15188 0
= 15688 1
+ 1390 1390
+ 902 15690
= 7378 1
+ 15690 902
+ 1648 1648
+ 15694 935
= 15695 1
+ 902 1390
+ 1390 15697
+ 1648 12399
+ 1648 1
+ 935 15700
= 15699 15701
+ 2789 8
+ 2789 1
+ 5 15704
= 15703 15705
all 15706
spec 34 1390 3721
spec 15707 902 15708
spec 15702 1390 15709
+ 1390 902
+ 1390 15711
+ 1648 1649
= 15713 15700
+ 1 1648
= 15700 15715
spec 15 1390 3721
spec 15716 902 15717
refl 15712
law 15719
subst 15714 15711 15697 15718 15720
+ 15694 1
+ 1648 15700
= 15722 15723
+ 2789 5
+ 15725 1
= 15726 15703
all 15727
spec 23 1390 3721
spec 15728 1390 15729
spec 15724 902 15730
subst 15696 15712 15698 15721 15731
subst 15696 15698 15691 15710 15732
+ 1 935
= 7378 15734
= 4235 1
* 3796 1390
* 3796 1648
= 15738 1
+ 15274 15274
+ 15322 15322
= 15741 1
+ 1390 15274
+ 1648 15322
= 15744 15700
spec 56 1390 3721
refl 15743
law 15747
subst 15745 15274 1390 15746 15748
+ 1 15322
= 15741 15750
refl 15740
law 15752
subst 15751 15274 1390 15746 15753
subst 15742 15743 15690 15749 15754
spec 3820 1390 3827
subst 15739 15740 15690 15755 15756
* 1 1648
= 4235 15758
refl 3557
law 15760
subst 15759 450 3796 3846 15761
subst 15736 15737 15690 15757 15762
subst 15735 3557 15690 15763 15070
subst 15692 15693 15691 15733 15764
subst 14999 3558 15691 15765 15070
+ 15691 0
add0 15691
law 15768
= 15688 3793
= 15188 1
* 51 15691
+ 935 15694
* 51 15773
= 15774 1
* 51 902
* 51 15690
+ 15776 15777
* 51 935
* 51 15694
+ 15779 15780
= 15781 1
+ 902 15777
+ 935 15780
= 15784 12399
= 15780 1
* 51 15700
+ 15322 55
= 15787 15788
spec 13074 1390 13075
spec 15789 1390 15790
subst 15786 15740 15690 15755 15791
refl 15783
law 15793
subst 15785 15777 15690 15792 15794
+ 1 15780
= 15781 15796
spec 56 902 3721
refl 15778
law 15799
subst 15797 15776 902 15798 15800
subst 15782 15783 15691 15795 15801
* 51 12399
+ 15779 55
= 15803 15804
spec 13074 902 13075
spec 15805 15690 15806
subst 15775 15778 15691 15802 15807
= 15188 55
refl 15174
law 15810
subst 15809 3558 15691 15765 15811
subst 15771 15772 15691 15808 15812
refl 15646
law 15814
subst 15770 15174 15691 15813 15815
subst 15689 15767 15691 15769 15816
subst 15689 15691 3558 15766 15817
mp 15647 15687 15818
intro 15819
mp 15650 15686 15820
mp 15200 15645 15821
* 51 3042
+ 15823 0
= 15824 3042
imp 15825 89
imp 2697 15826
imp 15827 89
imp 15179 15200
= 2702 7378
imp 15830 89
imp 2701 15831
imp 15832 89
= 14167 2926
imp 15834 89
imp 2701 15835
imp 15836 89
imp 15837 89
all 15838
imp 15839 89
imp 2697 15840
imp 15841 89
imp 14166 15842
imp 15843 89
imp 15833 15844
all 15845
= 280 2913
imp 15847 89
imp 278 15848
imp 15849 89
imp 15850 89
all 15851
imp 15852 89
imp 274 15853
imp 15854 89
imp 270 15855
imp 15856 89
imp 15107 15857
all 15858
all 15859
spec 295 3042 3721
spec 15860 51 15861
spec 15846 3042 15862
spec 15829 0 15863
= 15646 1
+ 1469 1469
+ 757 15866
= 3558 1
+ 15866 757
= 15693 1
+ 757 1469
+ 1469 15871
+ 1390 12394
+ 902 14360
= 15873 15874
+ 1648 8
+ 5 15700
= 15876 15877
all 15878
spec 34 1469 3721
spec 15879 757 15880
spec 15875 1469 15881
+ 1469 757
+ 1469 15883
= 15712 14360
+ 1 1390
= 14360 15886
spec 15 1469 3721
spec 15887 757 15888
refl 15884
law 15890
subst 15885 15883 15871 15889 15891
+ 15690 1
+ 1390 14360
= 15893 15894
+ 1648 5
+ 15896 1
= 15897 15876
all 15898
spec 23 1469 3721
spec 15899 1469 15900
spec 15895 757 15901
subst 15870 15884 15872 15892 15902
subst 15870 15872 15867 15882 15903
+ 1 902
= 3558 15905
= 3557 1
* 3796 1469
= 15737 1
+ 15227 15227
= 15740 1
+ 1469 15227
= 15743 14360
spec 56 1469 3721
refl 15912
law 15915
subst 15913 15227 1469 15914 15916
+ 1 15274
= 15740 15918
refl 15910
law 15920
subst 15919 15227 1469 15914 15921
subst 15911 15912 15866 15917 15922
spec 3820 1469 3827
subst 15909 15910 15866 15923 15924
* 1 1390
= 3557 15926
refl 3041
law 15928
subst 15927 450 3796 3846 15929
subst 15907 15908 15866 15925 15930
subst 15906 3041 15866 15931 15141
subst 15868 15869 15867 15904 15932
subst 15084 3042 15867 15933 15141
+ 15867 0
add0 15867
law 15936
= 15646 3793
= 15174 1
* 51 15867
= 15772 1
* 51 15866
+ 11058 15942
= 15778 1
+ 757 15942
= 15783 12394
= 15777 1
* 51 14360
+ 15274 55
= 15948 15949
spec 13074 1469 13075
spec 15950 1469 15951
subst 15947 15910 15866 15923 15952
refl 15945
law 15954
subst 15946 15942 15866 15953 15955
+ 1 15777
= 15778 15957
spec 56 757 3721
refl 15943
law 15960
subst 15958 11058 757 15959 15961
subst 15944 15945 15867 15956 15962
* 51 12394
+ 15776 55
= 15964 15965
spec 13074 757 13075
spec 15966 15866 15967
subst 15941 15943 15867 15963 15968
= 15174 55
refl 15823
law 15971
subst 15970 3042 15867 15933 15972
subst 15939 15940 15867 15969 15973
refl 15824
law 15975
subst 15938 15823 15867 15974 15976
subst 15865 15935 15867 15937 15977
subst 15865 15867 3042 15934 15978
mp 15825 15687 15979
intro 15980
mp 15828 15864 15981
mp 15186 15822 15982
+ 15779 0
= 15984 935
imp 15985 89
imp 2697 15986
imp 15987 89
imp 15165 15239
= 2702 1469
imp 15990 89
imp 2701 15991
imp 15992 89
= 14167 1390
imp 15994 89
imp 2701 15995
imp 15996 89
imp 15997 89
all 15998
imp 15999 89
imp 2697 16000
imp 16001 89
imp 14166 16002
imp 16003 89
imp 15993 16004
all 16005
= 254 1390
imp 16007 89
imp 253 16008
imp 16009 89
= 280 1648
imp 16011 89
imp 278 16012
imp 16013 89
imp 16014 89
all 16015
imp 16016 89
imp 274 16017
imp 16018 89
imp 270 16019
imp 16020 89
imp 16010 16021
all 16022
all 16023
spec 295 935 3721
spec 16024 51 16025
spec 16006 935 16026
spec 15989 0 16027
+ 15160 0
= 16029 1
+ 935 0
add0 935
law 16032
= 16029 3793
spec 56 935 3721
refl 15984
law 16036
subst 16034 15779 935 16035 16037
subst 16030 16031 935 16033 16038
mp 15985 15687 16039
intro 16040
mp 15988 16028 16041
mp 15172 15983 16042
mp 14596 16043 15073
mp 14583 16044 15144
= 15436 1416
imp 16046 89
imp 2701 16047
imp 16048 89
imp 16049 89
all 16050
imp 16051 89
imp 2697 16052
imp 16053 89
imp 15434 16054
imp 16055 89
imp 15993 89
all 16057
imp 16058 89
imp 2697 16059
imp 16060 89
imp 2693 16061
imp 16062 89
imp 16063 2962
spec 2715 935 3721
spec 16064 127 16065
= 11381 1469
imp 16067 89
imp 336 16068
imp 16069 89
imp 16070 89
all 16071
imp 16072 89
imp 223 16073
imp 16074 89
imp 11380 16075
imp 16076 89
spec 14215 359 14216
mp 3005 16078 3721
subst 16077 359 51 16079 3721
mp 16056 16066 16080
subst 12129 127 935 16081 3721
mp 15158 16045 16082
mp 14570 15145 16083
mp 14267 14538 16084
mp 14246 16085 3721
subst 6398 750 1 14223 16086
intro 16087
intro 16088
intro 16089
intro 16090
intro 16091
intro 16092
gen 16093
gen 16094
gen 16095
gen 16096
gen 16097
gen 16098
intro 16099
intro 16100
intro 16101
intro 16102
intro 16103
intro 16104
intro 16105
gen 16106
gen 16107
gen 16108
gen 16109
gen 16110
gen 16111
gen 16112
gen 16113
gen 16114
gen 16115
gen 16116
mp 3082 14103 16117
intro 16118
= 17 2717
imp 1689 16120
= 2600 2721
imp 16122 89
all 16123
imp 16124 89
imp 16125 89
imp 2599 16126
imp 16127 89
imp 1695 16128
imp 16129 89
imp 16121 16130
imp 16131 89
= 5 2721
imp 1689 16133
+ 3227 127
= 2617 16135
imp 16136 89
all 16137
imp 16138 89
imp 16139 89
imp 2616 16140
imp 16141 89
imp 1695 16142
imp 16143 89
imp 16134 16144
imp 16145 89
= 1 2721
imp 1689 16147
= 1754 16135
imp 16149 89
all 16150
imp 16151 89
imp 16152 89
imp 1753 16153
imp 16154 89
imp 1695 16155
imp 16156 89
imp 16148 16157
imp 16158 89
imp 16159 104
imp 16146 16160
= 5 16135
imp 1689 16162
+ 3234 359
= 2617 16164
imp 16165 89
all 16166
imp 16167 89
imp 16168 89
imp 2616 16169
imp 16170 89
imp 1695 16171
imp 16172 89
imp 16163 16173
imp 16174 89
= 1 16135
imp 1689 16176
= 1754 16164
imp 16178 89
all 16179
imp 16180 89
imp 16181 89
imp 1753 16182
imp 16183 89
imp 1695 16184
imp 16185 89
imp 16177 16186
imp 16187 89
imp 16188 104
imp 16175 16189
all 16190
= 5 16164
imp 268 16192
+ 12421 750
= 1051 16194
imp 16195 89
all 16196
imp 16197 89
imp 16198 89
imp 952 16199
imp 16200 89
imp 274 16201
imp 16202 89
imp 16193 16203
imp 16204 89
= 1 16164
imp 268 16206
= 314 16194
imp 16208 89
all 16209
imp 16210 89
imp 16211 89
imp 253 16212
imp 16213 89
imp 274 16214
imp 16215 89
imp 16207 16216
imp 16217 89
imp 16218 104
imp 16205 16219
all 16220
all 16221
spec 1067 2717 3721
spec 16222 450 16223
spec 16191 1 16224
spec 16161 17 16225
mp 2732 16226 3721
= 2717 2717
imp 16228 89
imp 2599 16229
imp 16230 89
= 4285 2721
imp 16232 89
imp 1753 16233
imp 16234 89
imp 16235 16159
= 4204 16135
imp 16237 89
imp 1753 16238
imp 16239 89
imp 16240 16188
all 16241
= 254 16164
imp 16243 89
imp 253 16244
imp 16245 89
imp 16246 16218
all 16247
all 16248
spec 329 2717 3721
spec 16249 450 16250
spec 16242 5 16251
spec 16236 17 16252
imp 848 9991
spec 175 17 3721
spec 16254 51 16255
mp 1953 16256 3721
mp 2599 3721 16257
refl 2717
law 16259
mp 16228 16258 16260
intro 16261
mp 16231 16253 16262
mp 16132 16227 16263
intro 16264
gen 16265
intro 16266
gen 16267
gen 16268
mp 2737 16119 16269
intro 16270
= 14167 17
imp 16272 89
imp 2701 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
imp 2697 16278
imp 16279 89
imp 14166 16280
imp 16281 89
= 14167 112
imp 16283 89
imp 2701 16284
imp 16285 89
imp 16286 89
all 16287
imp 16288 89
imp 2697 16289
imp 16290 89
imp 14166 16291
imp 16292 89
= 2702 112
imp 16294 89
imp 2701 16295
imp 16296 89
imp 16297 89
all 16298
imp 16299 89
imp 2697 16300
imp 16301 89
imp 2693 16302
imp 16303 89
imp 16304 104
imp 16293 16305
= 14167 127
imp 16307 89
imp 2701 16308
imp 16309 89
imp 16310 89
all 16311
imp 16312 89
imp 2697 16313
imp 16314 89
imp 14166 16315
imp 16316 89
= 2702 127
imp 16318 89
imp 2701 16319
imp 16320 89
imp 16321 89
all 16322
imp 16323 89
imp 2697 16324
imp 16325 89
imp 2693 16326
imp 16327 89
imp 16328 104
imp 16317 16329
all 16330
imp 1638 104
imp 2463 16332
all 16333
all 16334
spec 1086 5 3721
spec 16335 51 16336
spec 16331 1 16337
spec 16306 5 16338
mp 2713 16339 3721
+ 452 0
= 16341 5
imp 16342 89
imp 2697 16343
imp 16344 89
imp 2692 268
+ 3802 1
= 16347 112
imp 16348 89
imp 2701 16349
imp 16350 89
imp 16351 89
all 16352
imp 16353 89
imp 2697 16354
imp 16355 89
imp 16346 16356
imp 16357 89
imp 16275 16358
imp 16297 16317
all 16360
imp 3213 2463
all 16362
all 16363
spec 295 5 3721
spec 16364 51 16365
spec 16361 5 16366
spec 16359 0 16367
+ 3800 0
= 16369 1
add0 5
law 16371
= 16369 3793
spec 56 5 3721
refl 16341
law 16375
subst 16373 452 5 16374 16376
subst 16370 13101 5 16372 16377
mp 16342 15687 16378
intro 16379
mp 16345 16368 16380
mp 16282 16340 16381
intro 16382
gen 16383
gen 16384
mp 2716 16271 16385
intro 16386
mp 2666 3721 3721
intro 16388
intro 16389
mp 2668 3721 16390
intro 16391
dne 16392
mp 2663 3721 3721
intro 16394
intro 16395
mp 2665 16393 16396
intro 16397
dne 16398
mp 2641 3721 3721
intro 16400
intro 16401
mp 2662 16399 16402
intro 16403
dne 16404
mp 2635 16405 3721
mp 2636 16406 3721
mp 268 16407 3721
mp 269 16408 3721
mp 2637 3721 16409
intro 16410
= 11105 935
refl 17
law 16413
subst 311 17 0 3721 16414
* 757 0
= 16416 1
refl 902
law 16418
subst 2965 902 0 3721 16419
mul0 750
law 16421
subst 16417 0 902 16420 16422
subst 16412 0 17 16415 16423
mp 2634 3721 3721
intro 16425
intro 16426
mp 2665 16393 16427
intro 16428
dne 16429
mp 1328 16430 3721
subst 104 2632 902 16424 16431
mp 2637 3721 16432
intro 16433
mp 2636 16411 16434
intro 16435
dne 16436
mp 2637 3721 16437
intro 16438
= 11110 935
refl 5
law 16441
subst 331 5 0 3721 16442
* 902 0
= 16444 1
mul0 757
law 16446
subst 16445 0 902 16420 16447
subst 16440 0 5 16443 16448
mp 2631 3721 3721
intro 16450
intro 16451
mp 2668 3721 16452
intro 16453
dne 16454
mp 1446 16455 3721
subst 104 2629 902 16449 16456
mp 2637 3721 16457
intro 16458
mp 2635 16439 16459
intro 16460
dne 16461
intro 16462
intro 16463
mp 2639 3721 16464
mp 2660 3721 3721
intro 16466
intro 16467
mp 2662 16399 16468
intro 16469
dne 16470
mp 2646 3721 3721
intro 16472
intro 16473
mp 2659 16471 16474
intro 16475
dne 16476
mp 2635 16477 3721
mp 2636 16478 3721
mp 268 16479 3721
mp 2642 16480 3721
mp 2560 3721 16481
intro 16482
imp 1689 269
= 2617 0
imp 16485 89
all 16486
imp 16487 89
imp 16488 89
imp 2616 16489
imp 16490 89
imp 1695 16491
imp 16492 89
imp 16484 16493
imp 16494 89
imp 1689 191
= 1754 0
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
imp 1753 16501
imp 16502 89
imp 1695 16503
imp 16504 89
imp 16496 16505
imp 16506 89
imp 16507 191
spec 2495 450 3721
spec 16508 5 16509
imp 1689 402
= 2600 5
imp 16512 89
all 16513
imp 16514 89
imp 16515 89
imp 2599 16516
imp 16517 89
imp 1695 16518
imp 16519 89
imp 16511 16520
imp 16521 89
subst 16522 112 0 3721 3721
mp 16495 16510 16523
subst 331 5 0 16524 16442
subst 2531 5 51 3721 16525
mp 4076 4797 16526
intro 16527
dne 16528
mp 2560 3721 16529
intro 16530
mp 2636 16483 16531
intro 16532
dne 16533
mp 2560 3721 16534
intro 16535
= 11110 902
subst 331 5 51 3721 16442
spec 53 757 3721
subst 16537 51 5 16538 16539
subst 104 2629 757 16540 16456
mp 2560 3721 16541
intro 16542
mp 2635 16536 16543
intro 16544
dne 16545
intro 16546
intro 16547
mp 2644 3721 16548
mp 2657 3721 3721
intro 16550
intro 16551
mp 2659 16471 16552
intro 16553
dne 16554
mp 2650 3721 3721
intro 16556
intro 16557
mp 2656 16555 16558
intro 16559
dne 16560
mp 2635 16561 3721
mp 2636 16562 3721
mp 2540 16563 3721
mp 269 16564 3721
mp 2563 3721 16565
intro 16566
= 11105 757
subst 311 17 51 3721 16414
subst 16568 51 17 16569 11094
subst 104 2632 750 16570 16431
mp 2563 3721 16571
intro 16572
mp 2636 16567 16573
intro 16574
dne 16575
mp 2563 3721 16576
intro 16577
imp 1689 268
= 2600 0
imp 16580 89
all 16581
imp 16582 89
imp 16583 89
imp 2599 16584
imp 16585 89
imp 1695 16586
imp 16587 89
imp 16579 16588
imp 16589 89
spec 16508 17 16509
imp 1689 1766
= 1701 5
imp 16593 89
all 16594
imp 16595 89
imp 16596 89
imp 1699 16597
imp 16598 89
imp 1695 16599
imp 16600 89
imp 16592 16601
imp 16602 89
subst 16603 127 0 3721 3721
mp 16590 16591 16604
subst 311 17 0 16605 16414
subst 2531 17 51 3721 16606
mp 4076 4797 16607
intro 16608
dne 16609
mp 2563 3721 16610
intro 16611
mp 2635 16578 16612
intro 16613
dne 16614
intro 16615
intro 16616
mp 2648 3721 16617
mp 2654 3721 3721
intro 16619
intro 16620
mp 2656 16555 16621
intro 16622
dne 16623
mp 2635 16624 3721
mp 2636 16625 3721
mp 2540 16626 3721
mp 2642 16627 3721
mp 2566 3721 16628
intro 16629
mp 2566 3721 16529
intro 16631
mp 2636 16630 16632
intro 16633
dne 16634
mp 2566 3721 16635
intro 16636
mp 2566 3721 16610
intro 16638
mp 2635 16637 16639
intro 16640
dne 16641
intro 16642
intro 16643
mp 2652 16618 16644
intro 16645
mp 2672 16549 16646
intro 16647
mp 2675 16465 16648
intro 16649
intro 16650
intro 16651
intro 16652
intro 16653
gen 16654
gen 16655
gen 16656
gen 16657
gen 16658
gen 16659
gen 16660
gen 16661
gen 16662
mp 2691 16387 16663
intro 16664
mp 2577 3721 3721
intro 16666
intro 16667
mp 2579 3721 16668
intro 16669
dne 16670
mp 2574 3721 3721
intro 16672
intro 16673
mp 2576 16671 16674
intro 16675
dne 16676
mp 2571 3721 3721
intro 16678
intro 16679
mp 2573 16677 16680
intro 16681
dne 16682
mp 2544 16683 3721
mp 2540 16684 3721
subst 1748 1 127 16685 4068
mp 2556 3721 3721
intro 16687
intro 16688
mp 2558 3721 16689
intro 16690
dne 16691
mp 2553 3721 3721
intro 16693
intro 16694
mp 2555 16692 16695
intro 16696
dne 16697
mp 2550 3721 3721
intro 16699
intro 16700
mp 2552 16698 16701
intro 16702
dne 16703
mp 2544 16704 3721
mp 2540 16705 3721
subst 402 127 1 16686 16706
intro 16707
mp 2540 16708 13930
mp 104 3721 16709
intro 16710
mp 2568 3721 3721
intro 16712
intro 16713
mp 2573 16677 16714
intro 16715
dne 16716
mp 2544 16717 3721
mp 268 16718 3721
subst 1748 1 359 16719 4068
mp 2547 3721 3721
intro 16721
intro 16722
mp 2552 16698 16723
intro 16724
dne 16725
mp 2544 16726 3721
mp 268 16727 3721
subst 402 359 1 16720 16728
mp 104 3721 16729
intro 16730
mp 5161 16711 16731
intro 16732
dne 16733
intro 16734
mp 2544 16735 13980
mp 104 3721 16736
intro 16737
mp 2565 3721 3721
intro 16739
intro 16740
mp 2576 16671 16741
intro 16742
dne 16743
mp 1328 16744 3721
mp 2540 16745 3721
subst 1748 1 750 16746 4068
mp 2543 3721 3721
intro 16748
intro 16749
mp 2555 16692 16750
intro 16751
dne 16752
mp 1328 16753 3721
mp 2540 16754 3721
subst 402 750 1 16747 16755
intro 16756
mp 2540 16757 13930
mp 104 3721 16758
intro 16759
mp 2562 3721 3721
intro 16761
intro 16762
mp 2579 3721 16763
intro 16764
dne 16765
mp 1328 16766 3721
mp 268 16767 3721
subst 1748 1 757 16768 4068
mp 2539 3721 3721
intro 16770
intro 16771
mp 2558 3721 16772
intro 16773
dne 16774
mp 1328 16775 3721
mp 268 16776 3721
subst 402 757 1 16769 16777
mp 104 3721 16778
intro 16779
mp 5161 16760 16780
intro 16781
dne 16782
mp 104 3721 16783
intro 16784
mp 2636 16738 16785
intro 16786
dne 16787
intro 16788
intro 16789
intro 16790
intro 16791
gen 16792
gen 16793
gen 16794
gen 16795
gen 16796
gen 16797
gen 16798
gen 16799
mp 2592 16665 16800
intro 16801
imp 336 2535
all 16803
all 16804
= 7 6
imp 16806 89
all 16807
imp 16808 89
= 7 168
imp 16810 89
all 16811
imp 16812 89
imp 16813 2535
spec 16804 193 3721
spec 16814 1 16815
spec 92 193 3721
mp 16809 16816 16817
gen 16818
intro 16819
all 16814
imp 16804 16821
all 16822
= 7 0
imp 16824 89
all 16825
imp 16826 89
imp 16827 2535
all 16828
ind 16804
spec 181 1 3721
imp 97 186
imp 470 16832
= 380 5
imp 16834 89
all 16835
imp 16836 89
imp 108 16837
imp 2321 16838
all 16839
spec 125 193 3721
spec 16840 0 16841
spec 16833 1 16842
mp 16827 16843 3721
spec 97 1 3721
mp 97 16844 16845
mp 180 16831 16846
intro 16847
dne 16848
intro 16849
gen 16850
mp 16829 16830 16851
= 4204 112
imp 16853 89
imp 1753 16854
imp 16855 89
imp 16856 89
all 16857
imp 16858 89
imp 1695 16859
imp 16860 89
imp 16496 16861
imp 16862 89
imp 16863 89
all 16864
imp 3220 89
all 16866
imp 16867 89
spec 309 5 3721
spec 16868 450 16869
= 112 17
imp 8512 89
all 16872
imp 269 2566
= 337 750
imp 16875 89
all 16876
imp 16877 89
imp 16878 89
imp 336 16879
imp 16880 89
imp 301 16881
imp 16882 89
imp 16874 16883
imp 16884 89
imp 16885 89
all 16886
imp 16887 89
spec 352 112 3721
spec 16888 450 16889
= 127 112
= 359 127
= 12945 1
= 4350 359
imp 16894 89
imp 1753 16895
imp 16896 89
imp 16897 89
all 16898
imp 16899 89
imp 1695 16900
imp 16901 89
imp 16579 16902
imp 16903 89
imp 1689 1328
= 3598 750
imp 16906 89
imp 1753 16907
imp 16908 89
imp 16909 89
all 16910
imp 16911 89
imp 1695 16912
imp 16913 89
imp 16905 16914
imp 16915 89
imp 11557 16894
imp 16916 16917
= 4285 757
imp 16919 89
imp 1753 16920
imp 16921 89
imp 16922 89
all 16923
imp 16924 89
imp 1695 16925
imp 16926 89
imp 16484 16927
imp 16928 89
= 4204 750
imp 11640 16930
imp 16929 16931
all 16932
= 314 902
imp 16934 89
all 16935
imp 16936 89
imp 16937 89
imp 253 16938
imp 16939 89
imp 274 16940
imp 16941 89
imp 2561 16942
imp 16943 89
= 254 757
imp 16944 16945
imp 1838 16946
all 16947
all 16948
spec 425 127 3721
spec 16949 450 16950
spec 16933 17 16951
spec 16918 1 16952
mp 16904 16953 3721
mp 8512 16954 3721
= 2617 12933
= 280 1416
imp 16957 89
imp 278 16958
imp 16959 89
imp 16960 89
all 16961
imp 16962 89
imp 274 16963
imp 16964 89
imp 270 16965
imp 16966 89
imp 16967 1767
imp 1827 16968
imp 1712 16969
imp 3532 16970
imp 1803 16971
all 16972
all 16973
all 16974
all 16975
all 16976
all 16977
all 16978
= 358 750
imp 16980 89
all 16981
imp 16982 89
imp 1455 2535
spec 16984 112 3721
all 16907
imp 16986 89
= 358 3234
imp 16988 89
all 16989
imp 16990 89
= 1589 12421
imp 16992 89
all 16993
imp 16994 89
+ 12421 1
= 16996 5
imp 16997 89
all 16998
imp 16999 89
imp 17000 12923
imp 16995 17001
= 1477 17
imp 17003 89
all 17004
imp 17005 89
= 1477 5
imp 17007 89
all 17008
imp 17009 89
imp 108 17010
imp 17006 17011
all 17012
spec 125 231 3721
spec 17013 3227 17014
spec 17002 359 17015
s 15359
+ 17017 1
= 17018 3234
imp 17019 89
all 17020
imp 17021 89
= 358 17017
imp 17023 89
all 17024
imp 17025 89
s 15435
= 1589 17027
imp 17028 89
all 17029
imp 17030 89
+ 17027 1
= 17032 5
imp 17033 89
all 17034
imp 17035 89
imp 17036 12923
imp 17031 17037
s 3802
spec 17013 17039 17014
spec 17038 3227 17040
= 231 17039
imp 12728 12923
spec 110 231 3721
spec 17043 17039 17044
= 1 17017
= 17017 1
= 17017 193
spec 56 112 3721
refl 17039
law 17050
subst 17048 3802 112 17049 17051
subst 17047 231 3751 12751 17052
subst 17047 3751 12694 12732 17053
subst 17046 17039 12694 17054 17051
subst 12728 12694 17039 17055 12752
mp 17042 17045 17056
mp 17026 17041 17057
= 3598 3234
imp 17059 89
all 17060
imp 17061 89
= 17032 12421
imp 17063 89
all 17064
imp 17065 89
imp 17000 17036
imp 17066 17067
s 11056
+ 17069 1
= 17070 17
imp 17071 89
all 17072
imp 17073 89
= 17070 5
imp 17075 89
all 17076
imp 17077 89
imp 108 17078
imp 17074 17079
all 17080
spec 125 17039 3721
spec 17081 3227 17082
spec 17068 3227 17083
= 128 127
imp 17085 89
all 17086
imp 17087 89
= 17032 1868
imp 17089 89
all 17090
imp 17091 89
imp 12964 17092
imp 2230 17093
imp 2417 17094
s 3800
+ 17096 1
= 17097 1868
imp 17098 89
all 17099
imp 17100 89
imp 108 17101
imp 301 17102
imp 2417 17103
all 17104
= 17097 148
imp 17106 89
all 17107
imp 17108 89
imp 108 17109
imp 301 17110
imp 1949 17111
all 17112
all 17113
spec 442 51 3721
spec 17114 450 17115
spec 17105 112 17116
spec 17095 112 17117
mp 2417 17118 13220
mp 610 17119 13979
spec 92 112 3721
mp 17088 17120 17121
mp 17022 17084 17122
= 3227 3227
= 3234 1
imp 17125 17000
spec 110 3227 3721
spec 17126 3227 17127
refl 3227
law 17129
mp 17124 17128 17130
mp 17062 17123 17131
mp 17022 17058 17132
mp 16991 17016 17133
= 4204 757
imp 17135 89
imp 1753 17136
imp 17137 89
imp 17138 89
all 17139
imp 17140 89
imp 1695 17141
imp 17142 89
imp 16496 17143
imp 17144 89
all 17136
imp 17146 89
imp 17145 17147
= 254 902
imp 17149 89
imp 253 17150
imp 17151 89
imp 17152 89
all 17153
imp 17154 89
imp 301 17155
imp 17156 89
imp 297 17157
imp 17158 89
all 17150
imp 17160 89
imp 17159 17161
all 17162
spec 448 359 3721
spec 17163 450 17164
spec 17148 112 17165
mp 16916 17166 3721
mp 16987 17134 17167
mp 16983 3721 17168
intro 17169
subst 2569 112 0 3721 3723
= 0 359
imp 17172 89
= 2 750
imp 17174 89
all 17175
imp 17176 89
spec 13921 359 13922
spec 97 359 3721
mp 17177 17178 17179
subst 191 0 359 3721 4790
mp 1445 3721 17181
intro 17182
mp 17173 17180 17183
subst 1455 0 112 17171 17184
mp 16983 3721 17185
intro 17186
mp 2636 17170 17187
intro 17188
dne 17189
mp 16983 16985 17190
spec 6399 17 17191
+ 51 1469
= 169 17193
imp 17194 89
all 17195
imp 17196 89
imp 17197 1410
all 17198
all 17199
+ 51 935
s 17201
* 17202 5
s 17203
= 1415 17204
imp 17205 89
all 17206
imp 17207 89
* 1 17204
+ 17209 902
= 17 17210
imp 17211 89
all 17212
imp 17213 89
imp 17214 89
imp 17208 17215
imp 17216 89
imp 17217 89
imp 17200 17218
imp 17219 89
imp 17220 89
imp 466 17221
imp 17222 89
imp 17223 89
all 17224
imp 17225 89
imp 17226 89
all 17227
imp 17228 89
= 1589 17204
imp 17230 89
all 17231
imp 17232 89
+ 17209 359
= 17 17234
imp 17235 89
all 17236
imp 17237 89
imp 17238 89
imp 17233 17239
imp 17240 89
imp 17241 89
imp 17200 17242
imp 17243 89
imp 17244 89
imp 466 17245
imp 17246 89
imp 17247 89
all 17248
imp 17249 89
imp 17250 89
all 17251
imp 17252 89
imp 17253 1768
imp 1712 17254
imp 1688 17255
imp 17229 17256
all 17257
all 17258
all 17259
all 17260
all 17261
all 17262
all 17263
imp 1864 1410
all 17265
all 17266
s 450
+ 17268 1
= 17269 1869
imp 17270 89
all 17271
imp 17272 89
+ 1874 450
= 17 17274
imp 17275 89
all 17276
imp 17277 89
imp 17278 89
imp 17273 17279
imp 17280 89
imp 17281 89
imp 17267 17282
imp 17283 89
imp 17284 89
imp 466 17285
imp 17286 89
imp 17287 89
all 17288
imp 17289 89
imp 17290 89
all 17291
imp 17292 89
imp 1689 1446
= 16996 757
imp 17295 89
imp 1753 17296
imp 17297 89
imp 17298 89
all 17299
imp 17300 89
imp 1695 17301
imp 17302 89
imp 17294 17303
imp 17304 89
imp 16930 89
imp 1753 17306
imp 17307 89
imp 17308 89
all 17309
imp 17310 89
imp 1695 17311
imp 17312 89
imp 16496 17313
imp 17314 89
imp 16021 1767
imp 17253 17316
imp 1712 17317
imp 7524 17318
imp 17229 17319
all 17320
all 17321
all 17322
all 17323
all 17324
all 17325
all 17326
imp 17327 6397
imp 17315 17328
imp 17305 17329
imp 17293 17330
= 4285 902
imp 17332 89
imp 1753 17333
imp 17334 89
imp 17335 89
all 17336
imp 17337 89
imp 1695 17338
imp 17339 89
imp 16484 17340
imp 17341 89
= 280 2789
imp 17343 89
imp 278 17344
imp 17345 89
imp 17346 89
all 17347
imp 17348 89
imp 274 17349
imp 17350 89
imp 270 17351
imp 17352 89
imp 17353 1767
imp 17253 17354
imp 1712 17355
imp 7612 17356
imp 17229 17357
all 17358
all 17359
all 17360
all 17361
all 17362
all 17363
all 17364
imp 17365 1850
imp 17145 17366
imp 17342 17367
imp 17293 17368
all 17369
= 1589 1869
imp 17371 89
all 17372
imp 17373 89
+ 1874 359
= 17 17375
imp 17376 89
all 17377
imp 17378 89
imp 17379 89
imp 17374 17380
imp 17381 89
imp 17382 89
imp 17267 17383
imp 17384 89
imp 17385 89
imp 466 17386
imp 17387 89
imp 17388 89
all 17389
imp 17390 89
imp 17391 89
all 17392
imp 17393 89
= 1070 902
imp 17395 89
imp 278 17396
imp 17397 89
imp 17398 89
all 17399
imp 17400 89
imp 274 17401
imp 17402 89
imp 1069 17403
imp 17404 89
= 1457 2856
imp 17406 89
imp 1455 17407
imp 17408 89
imp 17409 89
all 17410
imp 17411 89
imp 1451 17412
imp 17413 89
imp 1447 17414
imp 17415 89
= 280 1639
imp 17417 89
imp 278 17418
imp 17419 89
imp 17420 89
all 17421
imp 17422 89
imp 274 17423
imp 17424 89
imp 270 17425
imp 17426 89
imp 17427 1767
imp 17253 17428
imp 1712 17429
imp 17416 17430
imp 17229 17431
all 17432
all 17433
all 17434
all 17435
all 17436
all 17437
all 17438
imp 17439 1850
imp 17405 17440
imp 4851 17441
imp 17394 17442
all 17443
all 17444
= 1070 935
imp 17446 89
imp 278 17447
imp 17448 89
imp 17449 89
all 17450
imp 17451 89
imp 274 17452
imp 17453 89
imp 1069 17454
imp 17455 89
= 1457 2852
imp 17457 89
imp 1455 17458
imp 17459 89
imp 17460 89
all 17461
imp 17462 89
imp 1451 17463
imp 17464 89
imp 1447 17465
imp 17466 89
= 280 2856
imp 17468 89
imp 278 17469
imp 17470 89
imp 17471 89
all 17472
imp 17473 89
imp 274 17474
imp 17475 89
imp 270 17476
imp 17477 89
imp 17478 1767
imp 1736 17479
imp 1712 17480
imp 17467 17481
imp 1677 17482
all 17483
all 17484
all 17485
all 17486
all 17487
all 17488
all 17489
imp 17490 1850
imp 17456 17491
imp 16967 17492
imp 1616 17493
all 17494
all 17495
all 17496
= 280 1469
imp 17498 89
imp 278 17499
imp 17500 89
imp 17501 89
all 17502
imp 17503 89
imp 274 17504
imp 17505 89
imp 270 17506
imp 17507 89
= 1457 2861
imp 17509 89
imp 1455 17510
imp 17511 89
imp 17512 89
all 17513
imp 17514 89
imp 1451 17515
imp 17516 89
imp 1447 17517
imp 17518 89
imp 17519 1770
imp 1677 17520
all 17521
all 17522
all 17523
all 17524
all 17525
all 17526
all 17527
imp 17528 1850
imp 1638 17529
imp 17508 17530
imp 1616 17531
all 17532
all 17533
all 17534
all 17535
spec 1859 359 3721
spec 17536 127 17537
spec 17497 51 17538
spec 17445 450 17539
spec 17370 112 17540
spec 17331 17 17541
spec 1894 450 3721
mp 17293 17542 17543
mp 16916 17544 3721
mp 16904 17545 3721
imp 1827 17316
imp 1712 17547
imp 7524 17548
imp 1803 17549
all 17550
all 17551
all 17552
all 17553
all 17554
all 17555
spec 17556 219 3721
gen 17557
mp 17264 17546 17558
mp 16979 17192 17559
subst 2569 112 17 17560 3723
= 4350 12933
= 15436 359
imp 17563 89
imp 2701 17564
imp 17565 89
imp 17566 89
all 17567
imp 17568 89
imp 2697 17569
imp 17570 89
imp 15434 17571
imp 17572 89
= 15505 750
imp 17574 89
imp 2701 17575
imp 17576 89
imp 17577 89
all 17578
imp 17579 89
imp 2697 17580
imp 17581 89
imp 15504 17582
imp 17583 89
imp 2692 2763
+ 11058 1
= 17586 757
imp 17587 89
imp 2701 17588
imp 17589 89
imp 17590 89
all 17591
imp 17592 89
imp 2697 17593
imp 17594 89
imp 17585 17595
imp 17596 89
imp 11557 402
imp 17584 17598
imp 15211 17599
imp 5457 17600
imp 17597 17601
imp 15211 17602
imp 2692 4969
+ 15776 1
= 17605 902
imp 17606 89
imp 2701 17607
imp 17608 89
imp 17609 89
all 17610
imp 17611 89
imp 2697 17612
imp 17613 89
imp 17604 17614
imp 17615 89
= 112 757
imp 1689 17617
= 1701 902
imp 17619 89
all 17620
imp 17621 89
imp 17622 89
imp 1699 17623
imp 17624 89
imp 1695 17625
imp 17626 89
imp 17618 17627
imp 17628 89
= 14167 757
imp 17630 89
imp 2701 17631
imp 17632 89
imp 17633 89
all 17634
imp 17635 89
imp 2697 17636
imp 17637 89
imp 14166 17638
imp 17639 89
imp 17640 1767
imp 15211 17641
imp 17629 17642
imp 17616 17643
imp 15211 17644
all 17645
imp 2692 2593
+ 15779 1
= 17648 935
imp 17649 89
imp 2701 17650
imp 17651 89
imp 17652 89
all 17653
imp 17654 89
imp 2697 17655
imp 17656 89
imp 17647 17657
imp 17658 89
= 127 902
imp 1689 17660
= 5291 935
imp 17662 89
all 17663
imp 17664 89
imp 17665 89
imp 5290 17666
imp 17667 89
imp 1695 17668
imp 17669 89
imp 17661 17670
imp 17671 89
imp 1765 6398
imp 1838 17673
imp 3040 17674
imp 17672 17675
imp 17659 17676
imp 15211 17677
all 17678
all 17679
imp 3040 4852
imp 15158 17681
imp 15172 17682
imp 15211 17683
all 17684
all 17685
all 17686
= 15436 1469
imp 17688 89
imp 2701 17689
imp 17690 89
imp 17691 89
all 17692
imp 17693 89
imp 2697 17694
imp 17695 89
imp 15434 17696
imp 17697 89
imp 3040 16968
imp 1712 17699
imp 17698 17700
imp 15211 17701
all 17702
all 17703
all 17704
all 17705
imp 17508 1767
imp 3040 17707
imp 1712 17708
imp 6388 17709
imp 3005 17710
all 17711
all 17712
all 17713
all 17714
all 17715
imp 1827 1768
imp 1712 17717
imp 1688 17718
imp 1803 17719
all 17720
all 17721
all 17722
all 17723
all 17724
all 17725
spec 17726 0 3721
spec 17716 51 17727
spec 17706 359 17728
spec 17687 5 17729
spec 17680 51 17730
spec 17646 127 17731
spec 17603 1 17732
mp 15211 17733 15644
+ 15435 0
= 17735 359
imp 17736 89
imp 2697 17737
imp 17738 89
imp 17577 17597
= 2702 757
imp 17741 89
imp 2701 17742
imp 17743 89
= 14167 902
imp 17745 89
imp 2701 17746
imp 17747 89
imp 17748 89
all 17749
imp 17750 89
imp 2697 17751
imp 17752 89
imp 14166 17753
imp 17754 89
imp 17744 17755
all 17756
imp 17152 4851
all 17758
all 17759
spec 295 359 3721
spec 17760 51 17761
spec 17757 359 17762
spec 17740 0 17763
+ 11056 0
= 17765 1
+ 359 0
add0 359
law 17768
= 17765 3793
spec 56 359 3721
refl 17735
law 17772
subst 17770 15435 359 17771 17773
subst 17766 17767 359 17769 17774
mp 17736 15687 17775
intro 17776
mp 17739 17764 17777
mp 17584 17734 17778
mp 5624 17779 3721
mp 15211 17780 15644
+ 15359 0
= 17782 127
imp 17783 89
imp 2697 17784
imp 17785 89
imp 17566 17584
= 2702 750
imp 17788 89
imp 2701 17789
imp 17790 89
imp 17791 17640
all 17792
imp 16945 89
imp 253 17794
imp 17795 89
imp 17796 1838
all 17797
all 17798
spec 295 127 3721
spec 17799 51 17800
spec 17793 127 17801
spec 17787 0 17802
= 17735 1
add0 127
law 17805
= 17735 3793
spec 56 127 3721
refl 17782
law 17809
subst 17807 15359 127 17808 17810
subst 17804 12738 127 17806 17811
mp 17783 15687 17812
intro 17813
mp 17786 17803 17814
mp 17573 17781 17815
mp 8512 17816 3721
subst 331 5 1 17817 16442
refl 4285
law 17819
subst 17562 1 5 17818 17820
subst 16956 17 112 17561 17821
subst 16893 4285 127 16955 17822
= 1 12945
imp 11640 16906
imp 17305 17825
imp 5154 17135
imp 17342 17827
all 17828
imp 268 2637
= 314 935
imp 17831 89
all 17832
imp 17833 89
imp 17834 89
imp 253 17835
imp 17836 89
imp 274 17837
imp 17838 89
imp 17830 17839
imp 17840 89
imp 17841 17149
imp 4851 17842
all 17843
all 17844
spec 425 359 3721
spec 17845 450 17846
spec 17829 112 17847
spec 17826 5 17848
mp 16916 17849 3721
mp 5624 17850 3721
refl 12933
law 17852
subst 17824 12933 359 17851 17853
subst 4892 12933 127 17823 17854
mp 16892 3721 17855
intro 17856
gen 17857
mp 16873 16890 17858
intro 17859
dne 17860
mp 16891 3721 17861
intro 17862
gen 17863
mp 16873 16890 17864
intro 17865
dne 17866
mp 16871 3721 17867
intro 17868
gen 17869
mp 16865 16870 17870
intro 17871
dne 17872
mp 37 3721 17873
intro 17874
gen 17875
mp 16865 16870 17876
intro 17877
dne 17878
mp 104 3721 17879
intro 17880
spec 2532 1 3721
subst 4863 5 0 3721 3721
mp 2530 17882 17883
subst 402 0 1 17884 3721
mp 104 3721 17885
intro 17886
mp 2408 17881 17887
intro 17888
dne 17889
intro 17890
gen 17891
intro 17892
imp 278 2535
spec 17894 1 3721
imp 121 186
imp 952 17896
spec 16840 5 16841
spec 17897 17 17898
mp 336 17899 3721
spec 10015 17 10016
mp 799 17901 3721
mp 625 17900 17902
mp 253 17895 17903
intro 17904
gen 17905
mp 16804 17893 17906
intro 17907
gen 17908
intro 17909
gen 17910
mp 16823 16852 17911
mp 16805 16820 17912
mp 2536 16802 17913
intro 17914
spec 2481 1 3721
= 169 935
imp 17917 89
all 17918
imp 17919 89
imp 17920 1410
all 17921
all 17922
* 3167 5
s 17924
= 380 17925
imp 17926 89
all 17927
imp 17928 89
* 1 17925
+ 17930 112
= 17 17931
imp 17932 89
all 17933
imp 17934 89
imp 17935 89
imp 17929 17936
imp 17937 89
imp 17938 89
imp 17923 17939
imp 17940 89
imp 17941 89
imp 466 17942
imp 17943 89
imp 17944 89
all 17945
imp 17946 89
imp 17947 89
all 17948
imp 17949 89
imp 17950 89
all 17951
spec 8223 112 8224
spec 4883 1 4884
spec 16508 1 16509
= 280 0
imp 17956 89
imp 278 17957
imp 17958 89
imp 17959 89
all 17960
imp 17961 89
imp 274 17962
imp 17963 89
imp 270 17964
imp 17965 89
= 396 0
imp 17967 89
imp 394 17968
imp 17969 89
imp 17970 89
all 17971
imp 17972 89
imp 610 17973
imp 17974 89
imp 8270 17975
imp 17976 89
imp 17977 191
spec 2509 17 3721
spec 17978 5 17979
mp 17966 17980 3721
subst 14165 5 0 17981 3721
mp 16507 17955 17982
= 1477 1419
imp 17984 89
all 17985
imp 17986 89
+ 1424 750
= 17 17988
imp 17989 89
all 17990
imp 17991 89
imp 17992 89
imp 17987 17993
imp 17994 89
imp 17995 89
imp 1413 17996
imp 17997 89
imp 17998 89
imp 466 17999
imp 18000 89
imp 18001 89
all 18002
imp 18003 89
imp 18004 89
all 18005
imp 18006 89
= 1507 0
imp 18008 89
imp 394 18009
imp 18010 89
imp 18011 89
all 18012
imp 18013 89
imp 610 18014
imp 18015 89
imp 1506 18016
imp 18017 89
imp 11557 104
imp 4763 18019
imp 2762 18020
imp 5142 18021
imp 18018 18022
imp 18007 18023
imp 1446 1328
= 7 750
imp 18026 89
all 18027
imp 18028 89
+ 1358 1
= 18030 0
imp 18031 89
imp 18029 18032
imp 18033 89
imp 18034 89
all 18035
imp 18036 89
imp 2230 18037
imp 18038 89
imp 18025 18039
imp 18040 89
= 4993 1416
imp 18042 89
imp 4978 18043
imp 18044 89
imp 18045 89
all 18046
imp 18047 89
imp 4974 18048
imp 18049 89
imp 4992 18050
imp 18051 89
imp 1765 402
imp 18052 18053
imp 5043 18054
imp 4968 18055
imp 18041 18056
imp 6154 18057
all 18058
= 1589 5054
imp 18060 89
all 18061
imp 18062 89
+ 5059 359
= 17 18064
imp 18065 89
all 18066
imp 18067 89
imp 18068 89
imp 18063 18069
imp 18070 89
imp 18071 89
imp 5050 18072
imp 18073 89
imp 18074 89
imp 466 18075
imp 18076 89
imp 18077 89
all 18078
imp 18079 89
imp 18080 89
all 18081
imp 18082 89
imp 18083 17707
imp 1712 18084
imp 2521 18085
imp 6178 18086
all 18087
all 18088
= 2738 5208
imp 18090 89
all 18091
imp 18092 89
+ 5213 935
= 17 18094
imp 18095 89
all 18096
imp 18097 89
imp 18098 89
imp 18093 18099
imp 18100 89
imp 18101 89
imp 5205 18102
imp 18103 89
imp 18104 89
imp 466 18105
imp 18106 89
imp 18107 89
all 18108
imp 18109 89
imp 18110 89
all 18111
imp 18112 89
= 2774 0
imp 18114 89
imp 2772 18115
imp 18116 89
imp 18117 89
all 18118
imp 18119 89
imp 2768 18120
imp 18121 89
imp 2764 18122
imp 18123 89
= 112 359
imp 1689 18125
= 1701 750
imp 18127 89
all 18128
imp 18129 89
imp 18130 89
imp 1699 18131
imp 18132 89
imp 1695 18133
imp 18134 89
imp 18126 18135
imp 18136 89
= 1589 5208
imp 18138 89
all 18139
imp 18140 89
+ 5213 359
= 17 18142
imp 18143 89
all 18144
imp 18145 89
imp 18146 89
imp 18141 18147
imp 18148 89
imp 18149 89
imp 5205 18150
imp 18151 89
imp 18152 89
imp 466 18153
imp 18154 89
imp 18155 89
all 18156
imp 18157 89
imp 18158 89
all 18159
imp 18160 89
imp 18161 1768
imp 18137 18162
imp 18124 18163
imp 18113 18164
all 18165
all 18166
all 18167
= 5019 5369
imp 18169 89
all 18170
imp 18171 89
+ 5374 1416
= 17 18173
imp 18174 89
all 18175
imp 18176 89
imp 18177 89
imp 18172 18178
imp 18179 89
imp 18180 89
imp 5365 18181
imp 18182 89
imp 18183 89
imp 466 18184
imp 18185 89
imp 18186 89
all 18187
imp 18188 89
imp 18189 89
all 18190
imp 18191 89
= 8489 0
imp 18193 89
imp 4978 18194
imp 18195 89
imp 18196 89
all 18197
imp 18198 89
imp 4974 18199
imp 18200 89
imp 8487 18201
imp 18202 89
= 1589 5369
imp 18204 89
all 18205
imp 18206 89
+ 5374 359
= 17 18208
imp 18209 89
all 18210
imp 18211 89
imp 18212 89
imp 18207 18213
imp 18214 89
imp 18215 89
imp 5365 18216
imp 18217 89
imp 18218 89
imp 466 18219
imp 18220 89
imp 18221 89
all 18222
imp 18223 89
imp 18224 89
all 18225
imp 18226 89
imp 18227 17316
imp 1712 18228
imp 18203 18229
imp 18192 18230
all 18231
all 18232
all 18233
all 18234
= 1415 5523
imp 18236 89
all 18237
imp 18238 89
+ 5528 902
= 17 18240
imp 18241 89
all 18242
imp 18243 89
imp 18244 89
imp 18239 18245
imp 18246 89
imp 18247 89
imp 5519 18248
imp 18249 89
imp 18250 89
imp 466 18251
imp 18252 89
imp 18253 89
all 18254
imp 18255 89
imp 18256 89
all 18257
imp 18258 89
= 1589 5523
imp 18260 89
all 18261
imp 18262 89
+ 5528 359
= 17 18264
imp 18265 89
all 18266
imp 18267 89
imp 18268 89
imp 18263 18269
imp 18270 89
imp 18271 89
imp 5519 18272
imp 18273 89
imp 18274 89
imp 466 18275
imp 18276 89
imp 18277 89
all 18278
imp 18279 89
imp 18280 89
all 18281
imp 18282 89
imp 18283 17354
imp 1712 18284
imp 2521 18285
imp 18259 18286
all 18287
all 18288
all 18289
all 18290
all 18291
imp 1827 17428
imp 1712 18293
imp 2521 18294
imp 1803 18295
all 18296
all 18297
all 18298
all 18299
all 18300
all 18301
spec 18302 750 3721
spec 18292 17 18303
spec 18235 5 18304
spec 18168 1 18305
spec 18089 359 18306
spec 18059 127 18307
spec 18024 112 18308
mp 1827 18309 3721
mp 17966 18310 3721
mp 1765 18311 3721
mp 1803 18312 3721
mp 4840 18313 3721
mp 1712 18314 3721
subst 1748 1 112 18315 4068
subst 6398 1 0 17983 18316
mp 1328 3721 18317
intro 18318
gen 18319
mp 4888 4890 18320
intro 18321
dne 18322
mp 268 3721 18323
intro 18324
gen 18325
mp 4882 17954 18326
intro 18327
dne 18328
mp 269 3721 18329
intro 18330
gen 18331
mp 17952 17953 18332
intro 18333
dne 18334
intro 18335
intro 18336
intro 18337
gen 18338
gen 18339
gen 18340
gen 18341
mp 2480 17916 18342
subst 1748 1 0 18343 4068
intro 18344
gen 18345
mp 2533 17915 18346
intro 18347
imp 269 1900
* 17 0
+ 18350 1
= 18351 0
imp 18352 89
imp 253 18353
imp 18354 89
imp 18355 89
all 18356
imp 18357 89
imp 301 18358
imp 18359 89
imp 18349 18360
imp 18361 89
= 1070 0
imp 18363 89
imp 278 18364
imp 18365 89
imp 18366 89
all 18367
imp 18368 89
imp 274 18369
imp 18370 89
imp 1069 18371
imp 18372 89
imp 18373 104
imp 17966 18374
= 147 0
imp 18376 89
imp 394 18377
imp 18378 89
imp 18379 89
all 18380
imp 18381 89
imp 610 18382
imp 18383 89
imp 1329 18384
imp 18385 89
imp 17977 104
imp 18386 18387
all 18388
all 18375
all 18390
spec 1086 0 3721
spec 18391 5 18392
spec 18389 1 18393
spec 18375 0 18394
mp 2507 18395 3721
intro 4790
mp 18349 3721 18397
* 5 0
+ 18399 0
= 18400 0
imp 18401 89
imp 301 18402
imp 18403 89
spec 18356 0 3721
mp 301 3721 3721
+ 18350 0
= 18407 1
+ 0 0
add0 0
law 18410
= 18407 3793
mul0 5
law 18413
refl 18400
law 18415
subst 18412 18399 0 18414 18416
subst 18408 18409 0 18411 18417
mp 18401 18406 18418
intro 18419
mp 18404 18405 18420
intro 18421
intro 18422
mp 18359 18398 18423
intro 18424
mp 18362 18396 18425
intro 18426
gen 18427
gen 18428
mp 2510 18348 18429
intro 18430
+ 70 0
= 18432 0
imp 18433 89
all 18434
imp 18435 89
imp 18436 89
imp 301 18437
imp 18438 89
imp 301 18439
imp 18440 89
imp 18349 18441
imp 18442 89
= 1051 0
imp 18444 89
all 18445
imp 18446 89
imp 18447 89
imp 952 18448
imp 18449 89
imp 274 18450
imp 18451 89
imp 270 18452
imp 18453 89
= 314 0
imp 18455 89
all 18456
imp 18457 89
imp 18458 89
imp 253 18459
imp 18460 89
imp 274 18461
imp 18462 89
imp 1069 18463
imp 18464 89
imp 18465 104
imp 18454 18466
= 169 127
imp 18468 89
all 18469
imp 18470 89
+ 12271 17
= 18472 0
imp 18473 89
all 18474
imp 18475 89
imp 18476 89
imp 18471 18477
imp 18478 89
imp 610 18479
imp 18480 89
imp 1329 18481
imp 18482 89
+ 12271 5
= 18484 0
imp 18485 89
all 18486
imp 18487 89
imp 18488 89
imp 278 18489
imp 18490 89
imp 610 18491
imp 18492 89
imp 8270 18493
imp 18494 89
imp 18495 104
imp 18483 18496
all 18497
all 18467
all 18499
spec 1067 0 3721
spec 18500 5 18501
spec 18498 1 18502
spec 18467 0 18503
mp 2493 18504 3721
spec 18434 0 3721
mp 18401 18506 18418
intro 18507
mp 18436 18406 18508
intro 18509
intro 18510
mp 18440 18398 18511
intro 18512
mp 18443 18505 18513
intro 18514
gen 18515
gen 18516
mp 2496 18431 18517
intro 18518
imp 2452 89
all 18520
imp 18521 89
spec 2168 450 3721
spec 18522 1 18523
spec 8223 1 8224
= 254 359
imp 18526 89
imp 253 18527
imp 18528 89
imp 18529 89
all 18530
imp 18531 89
imp 301 18532
imp 18533 89
imp 297 18534
imp 18535 89
imp 18536 89
all 18537
imp 18538 89
spec 309 17 3721
spec 18539 1 18540
= 1477 17925
imp 18542 89
all 18543
imp 18544 89
+ 17930 750
= 17 18546
imp 18547 89
all 18548
imp 18549 89
imp 18550 89
imp 18545 18551
imp 18552 89
imp 18553 89
imp 17923 18554
imp 18555 89
imp 18556 89
imp 466 18557
imp 18558 89
imp 18559 89
all 18560
imp 18561 89
imp 18562 89
all 18563
imp 18564 89
= 1507 750
imp 18566 89
imp 394 18567
imp 18568 89
imp 18569 89
all 18570
imp 18571 89
imp 610 18572
imp 18573 89
imp 1506 18574
imp 18575 89
imp 12080 1131
imp 18576 18577
imp 18565 18578
= 169 1416
imp 18580 89
all 18581
imp 18582 89
imp 18583 1410
all 18584
all 18585
* 1414 5
s 18587
= 6130 18588
imp 18589 89
all 18590
imp 18591 89
* 1 18588
+ 18593 757
= 17 18594
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
imp 18592 18599
imp 18600 89
imp 18601 89
imp 18586 18602
imp 18603 89
imp 18604 89
imp 466 18605
imp 18606 89
imp 18607 89
all 18608
imp 18609 89
imp 18610 89
all 18611
imp 18612 89
imp 1446 269
* 359 17
+ 18615 1
= 18616 757
imp 18617 89
imp 18029 18618
imp 18619 89
imp 18620 89
all 18621
imp 18622 89
imp 2230 18623
imp 18624 89
imp 18614 18625
imp 18626 89
imp 18627 2464
imp 18613 18628
all 18629
imp 1838 2464
imp 1827 18631
all 18632
all 18633
imp 2412 1328
= 8 750
imp 18636 89
all 18637
imp 18638 89
= 1477 1395
imp 18640 89
all 18641
imp 18642 89
imp 18643 89
imp 18639 18644
imp 18645 89
imp 18646 89
imp 17950 18647
imp 18648 89
imp 18649 89
all 18650
imp 18651 89
imp 2230 18652
imp 2417 18653
imp 18654 89
imp 18025 18655
imp 18656 89
imp 18657 89
imp 18635 18658
imp 18659 89
imp 1445 191
= 8 757
imp 18662 89
all 18663
imp 18664 89
= 6130 1395
imp 18666 89
all 18667
imp 18668 89
imp 18669 89
imp 18665 18670
imp 18671 89
imp 18672 89
imp 2431 18673
imp 18674 89
imp 18675 89
all 18676
imp 18677 89
imp 1451 18678
imp 2417 18679
imp 18680 89
imp 18661 18681
imp 18682 89
imp 18683 89
imp 2413 18684
imp 18685 89
imp 4851 2464
imp 1616 18687
all 18688
all 18689
all 18690
imp 18686 18691
imp 2860 18692
spec 2472 127 3721
spec 18693 112 18694
mp 2635 18695 3721
mp 18660 18696 3721
spec 18634 17 18697
spec 18630 5 18698
spec 18579 1 18699
mp 1616 18700 3721
mp 2463 18701 3721
mp 1765 18702 3721
imp 12080 191
imp 18576 18704
imp 18565 18705
imp 18627 2474
imp 18613 18707
all 18708
imp 1838 2474
imp 1827 18710
all 18711
all 18712
imp 4851 2474
imp 1616 18714
all 18715
all 18716
all 18717
spec 18718 112 3721
spec 18713 17 18719
spec 18709 5 18720
spec 18706 1 18721
mp 1616 18722 3721
mp 2463 18723 3721
mp 1765 18724 3721
subst 1748 1 0 18725 4068
subst 2531 1 51 18703 18726
mp 4076 4797 18727
mp 89 3721 18728
intro 18729
gen 18730
mp 4888 4890 18731
intro 18732
dne 18733
mp 89 3721 18734
intro 18735
gen 18736
mp 16867 18541 18737
intro 18738
dne 18739
mp 89 3721 18740
intro 18741
gen 18742
mp 8222 18525 18743
intro 18744
dne 18745
mp 89 3721 18746
intro 18747
gen 18748
mp 18521 18524 18749
intro 18750
dne 18751
intro 18752
dne 18753
intro 18754
gen 18755
mp 2482 18519 18756
intro 18757
spec 2182 1 3721
imp 552 402
imp 121 18760
spec 214 5 3721
spec 18761 51 18762
imp 1906 89
imp 2085 89
imp 18765 2128
spec 1999 51 3721
spec 18766 5 18767
= 1589 359
imp 18769 89
all 18770
imp 18771 89
spec 181 127 3721
+ 12242 1
= 18774 359
imp 18775 89
all 18776
imp 18777 89
= 1589 12242
imp 18779 89
all 18780
imp 18781 89
* 127 450
= 1477 18783
imp 18784 89
all 18785
imp 18786 89
+ 18783 1
= 18788 5
imp 18789 89
all 18790
imp 18791 89
imp 18792 17010
imp 18787 18793
= 6130 17
imp 18795 89
all 18796
imp 18797 89
= 6130 5
imp 18799 89
all 18800
imp 18801 89
imp 108 18802
imp 18798 18803
all 18804
spec 125 357 3721
spec 18805 12241 18806
spec 18794 127 18807
subst 12344 12241 3726 12283 12281
subst 3795 3726 12241 18809 3850
imp 13570 1410
all 18811
all 18812
* 359 450
s 18814
+ 18815 1
= 18816 13576
imp 18817 89
all 18818
imp 18819 89
+ 13581 18814
= 17 18821
imp 18822 89
all 18823
imp 18824 89
imp 18825 89
imp 18820 18826
imp 18827 89
imp 18828 89
imp 18813 18829
imp 18830 89
imp 18831 89
imp 466 18832
imp 18833 89
imp 18834 89
all 18835
imp 18836 89
imp 18837 89
all 18838
imp 18839 89
= 358 357
imp 18841 89
all 18842
imp 18843 89
imp 2412 1446
= 380 18588
imp 18846 89
all 18847
imp 18848 89
+ 18593 112
= 17 18850
imp 18851 89
all 18852
imp 18853 89
imp 18854 89
imp 18849 18855
imp 18856 89
imp 18857 89
imp 18586 18858
imp 18859 89
imp 18860 89
imp 466 18861
imp 18862 89
imp 18863 89
all 18864
imp 18865 89
imp 18866 89
all 18867
imp 18868 89
imp 18869 18673
imp 18870 89
imp 18871 89
all 18872
imp 18873 89
imp 1451 18874
imp 2417 18875
imp 18876 89
imp 1447 18877
imp 18878 89
imp 18879 89
imp 18845 18880
imp 18881 89
= 1589 360
imp 18883 89
all 18884
imp 18885 89
imp 13631 1410
all 18887
all 18888
imp 18889 13675
imp 18890 89
imp 18891 89
imp 466 18892
imp 18893 89
imp 18894 89
all 18895
imp 18896 89
imp 18897 89
all 18898
imp 18899 89
imp 18900 17010
imp 18886 18901
imp 18882 18902
imp 2417 18903
imp 2412 1445
= 380 1480
imp 18906 89
all 18907
imp 18908 89
+ 1485 112
= 17 18910
imp 18911 89
all 18912
imp 18913 89
imp 18914 89
imp 18909 18915
imp 18916 89
imp 18917 89
imp 1476 18918
imp 18919 89
imp 18920 89
imp 466 18921
imp 18922 89
imp 18923 89
all 18924
imp 18925 89
imp 18926 89
all 18927
imp 18928 89
= 8 902
imp 18930 89
all 18931
imp 18932 89
= 1415 1395
imp 18934 89
all 18935
imp 18936 89
imp 18937 89
imp 18933 18938
imp 18939 89
imp 18940 89
imp 18929 18941
imp 18942 89
imp 18943 89
all 18944
imp 18945 89
imp 2768 18946
imp 2417 18947
imp 18948 89
imp 2764 18949
imp 18950 89
imp 18951 89
imp 18905 18952
imp 18953 89
imp 2431 18802
imp 17006 18955
imp 18954 18956
imp 2417 18957
all 18958
imp 2412 268
imp 4969 268
imp 1588 2281
imp 18962 89
imp 18963 89
imp 466 18964
imp 18965 89
imp 18966 89
all 18967
imp 18968 89
imp 18969 89
all 18970
imp 18971 89
= 8 935
imp 18973 89
all 18974
imp 18975 89
= 2738 1395
imp 18977 89
all 18978
imp 18979 89
imp 18980 89
imp 18976 18981
imp 18982 89
imp 18983 89
imp 18972 18984
imp 18985 89
imp 18986 89
all 18987
imp 18988 89
imp 4974 18989
imp 2417 18990
imp 18991 89
imp 18961 18992
imp 18993 89
imp 18994 89
imp 18960 18995
imp 18996 89
= 1415 5
imp 18998 89
all 18999
imp 19000 89
imp 2431 19001
imp 2321 19002
imp 18997 19003
imp 2417 19004
all 19005
all 19006
= 1589 1395
imp 19008 89
all 19009
imp 19010 89
imp 19011 89
imp 2296 19012
imp 19013 89
imp 19014 89
imp 18972 19015
imp 19016 89
imp 19017 89
all 19018
imp 19019 89
imp 610 19020
imp 2417 19021
imp 19022 89
imp 1506 19023
imp 19024 89
imp 19025 89
imp 18960 19026
imp 19027 89
imp 2431 2325
imp 2321 19029
imp 19028 19030
imp 2417 19031
all 19032
all 19033
all 19034
spec 2349 450 3721
spec 19035 127 19036
spec 19007 112 19037
spec 18959 231 19038
spec 18904 12241 19039
mp 2417 19040 13220
mp 18660 19041 3721
spec 92 231 3721
mp 18844 19042 19043
s 12242
+ 19045 1
= 19046 13637
imp 19047 89
all 19048
imp 19049 89
+ 13642 12242
= 17 19051
imp 19052 89
all 19053
imp 19054 89
imp 19055 89
imp 19050 19056
imp 19057 89
imp 19058 89
imp 18889 19059
imp 19060 89
imp 19061 89
imp 466 19062
imp 19063 89
imp 19064 89
all 19065
imp 19066 89
imp 19067 89
all 19068
imp 19069 89
imp 17950 19070
imp 1005 1410
all 19072
all 19073
= 19046 1014
imp 19075 89
all 19076
imp 19077 89
+ 1019 12242
= 17 19079
imp 19080 89
all 19081
imp 19082 89
imp 19083 89
imp 19078 19084
imp 19085 89
imp 19086 89
imp 19074 19087
imp 19088 89
imp 19089 89
imp 466 19090
imp 19091 89
imp 19092 89
all 19093
imp 19094 89
imp 19095 89
all 19096
imp 19097 89
imp 2431 19098
all 19099
spec 1042 450 3721
spec 19100 112 19101
spec 19071 17 19102
mp 1616 19103 3721
mp 18840 19044 19104
subst 17010 12241 2720 12284 19105
subst 17010 2720 12241 18810 19106
mp 18782 18808 19107
imp 1906 18778
imp 18778 1906
imp 19110 89
imp 19109 19111
= 396 750
imp 19113 89
all 19114
imp 19115 89
imp 552 19116
imp 19116 552
imp 19118 89
imp 19117 19119
imp 19120 89
imp 18576 19121
imp 610 19122
* 359 5
+ 19124 1
= 19125 757
imp 19126 89
all 19127
imp 19128 89
imp 204 19129
imp 19129 204
imp 19131 89
imp 19130 19132
imp 19133 89
imp 18627 19134
imp 2230 19135
all 19136
all 17396
imp 19138 89
imp 204 19139
imp 19139 204
imp 19141 89
imp 19140 19142
imp 19143 89
imp 1838 19144
imp 274 19145
all 19146
all 19147
spec 2384 127 3721
spec 19148 17 19149
spec 19137 5 19150
spec 19123 450 19151
imp 17950 223
spec 11370 112 11372
spec 19153 17 19154
mp 1616 19155 3721
mp 274 19152 19156
mp 2463 19157 3721
mp 19109 3721 3721
intro 19159
intro 19160
mp 19112 19158 19161
intro 19162
dne 19163
mp 1906 19164 3721
mp 18778 19108 19165
mp 18772 18773 19166
intro 19167
mp 18764 18768 19168
mp 1899 18763 19169
+ 12251 1
= 19171 359
imp 19172 89
all 19173
imp 19174 89
imp 301 19175
imp 19175 301
imp 19177 89
imp 19176 19178
spec 19123 51 19151
mp 274 19180 19156
mp 2463 19181 3721
mp 19177 3721 3721
intro 19183
intro 19184
mp 19179 19182 19185
intro 19186
dne 19187
= 113 359
imp 19189 89
all 19190
imp 19191 89
= 19171 112
imp 19193 89
all 19194
imp 19195 89
* 127 51
+ 19197 1
= 19198 127
imp 19199 89
all 19200
imp 19201 89
= 19198 5
imp 19203 89
all 19204
imp 19205 89
imp 848 19206
imp 19202 19207
* 359 51
+ 19209 1
= 19210 17
imp 19211 89
all 19212
imp 19213 89
= 19210 5
imp 19215 89
all 19216
imp 19217 89
imp 108 19218
imp 19214 19219
all 19220
spec 125 12249 3721
spec 19221 17 19222
spec 19208 127 19223
= 12249 17
= 12251 1
imp 19226 19206
spec 110 12249 3721
spec 19227 17 19228
mp 19225 19229 12257
mp 19196 19224 19230
= 2244 359
imp 19232 89
all 19233
imp 19234 89
= 128 750
imp 19236 89
all 19237
imp 19238 89
= 7406 5
imp 19240 89
all 19241
imp 19242 89
imp 19243 848
imp 19239 19244
= 2244 17
imp 19246 89
all 19247
imp 19248 89
imp 108 12964
imp 19249 19250
all 19251
spec 125 17 3721
spec 19252 127 19253
spec 19245 127 19254
imp 17950 18639
imp 19235 19256
imp 18882 19257
imp 1451 19258
= 25 750
imp 19260 89
all 19261
imp 19262 89
imp 2431 18665
imp 19263 19264
imp 18954 19265
imp 2768 19266
all 19267
imp 2431 18933
imp 625 19269
imp 18997 19270
imp 4974 19271
all 19272
all 19273
imp 2431 614
imp 625 19275
imp 19028 19276
imp 610 19277
all 19278
all 19279
all 19280
spec 2406 450 3721
spec 19281 127 19282
spec 19274 112 19283
spec 19268 112 19284
spec 19259 17 19285
= 0 127
imp 19287 89
= 2 359
imp 19289 89
all 19290
imp 19291 89
spec 13921 127 13922
spec 97 127 3721
mp 19292 19293 19294
subst 191 0 127 3721 4790
mp 1446 3721 19296
intro 19297
mp 19288 19295 19298
mp 2230 19286 19299
mp 18660 19300 3721
mp 17088 19301 17121
mp 1616 19302 3721
mp 19192 19255 19303
= 127 127
imp 6203 19243
spec 110 127 3721
spec 19306 127 19307
refl 127
law 19309
mp 19305 19308 19310
mp 19235 19304 19311
mp 19192 19231 19312
mp 19175 19188 19313
mp 301 19170 19314
subst 14165 5 51 19315 3721
mp 2181 18759 19316
intro 19317
intro 19318
intro 19319
gen 19320
gen 19321
gen 19322
intro 19323
intro 19324
gen 19325
gen 19326
mp 2473 18758 19327
intro 19328
imp 2248 89
= 451 750
imp 19331 89
all 19332
imp 19333 89
imp 7410 1328
imp 17920 13705
all 19336
all 19337
imp 19338 17939
imp 19339 89
imp 19340 89
imp 466 19341
imp 19342 89
imp 19343 89
all 19344
imp 19345 89
imp 19346 89
all 19347
imp 19348 89
= 1477 970
imp 19350 89
all 19351
imp 19352 89
imp 19353 89
imp 18639 19354
imp 19355 89
imp 19356 89
imp 19349 19357
imp 19358 89
imp 19359 89
all 19360
imp 19361 89
imp 2230 19362
imp 19334 19363
imp 19364 89
imp 18025 19365
imp 19366 89
imp 19367 89
imp 19335 19368
imp 19369 89
= 113 127
imp 19371 89
all 19372
imp 19373 89
imp 1162 2265
all 19375
all 19376
imp 19377 1197
imp 19378 89
imp 19379 89
imp 466 19380
imp 19381 89
imp 19382 89
all 19383
imp 19384 89
imp 19385 89
all 19386
imp 19387 89
imp 19388 2296
imp 19374 19389
imp 19370 19390
imp 2230 19391
imp 19334 19392
= 451 757
imp 19394 89
all 19395
imp 19396 89
imp 7478 1446
* 5 1390
s 19399
+ 19400 1
= 19401 491
imp 19402 89
all 19403
imp 19404 89
+ 496 19399
= 127 19406
imp 19407 89
all 19408
imp 19409 89
imp 19410 89
imp 19405 19411
imp 19412 89
imp 485 19413
imp 18583 19414
all 19415
all 19416
imp 19417 18858
imp 19418 89
imp 19419 89
imp 466 19420
imp 19421 89
imp 19422 89
all 19423
imp 19424 89
imp 19425 89
all 19426
imp 19427 89
= 6130 1163
imp 19429 89
all 19430
imp 19431 89
imp 19432 89
imp 18665 19433
imp 19434 89
imp 19435 89
imp 19428 19436
imp 19437 89
imp 19438 89
all 19439
imp 19440 89
imp 1451 19441
imp 19397 19442
imp 19443 89
imp 1447 19444
imp 19445 89
imp 19446 89
imp 19398 19447
imp 19448 89
= 25 359
imp 19450 89
all 19451
imp 19452 89
imp 895 13705
all 19454
all 19455
imp 19456 989
imp 19457 89
imp 19458 89
imp 466 19459
imp 19460 89
imp 19461 89
all 19462
imp 19463 89
imp 19464 89
all 19465
imp 19466 89
imp 19467 18639
imp 19453 19468
imp 19449 19469
imp 1451 19470
imp 19397 19471
all 19472
= 451 902
imp 19474 89
all 19475
imp 19476 89
imp 12398 268
imp 2763 268
* 5 1648
s 19480
+ 19481 1
= 19482 491
imp 19483 89
all 19484
imp 19485 89
+ 496 19480
= 127 19487
imp 19488 89
all 19489
imp 19490 89
imp 19491 89
imp 19486 19492
imp 19493 89
imp 485 19494
imp 1585 19495
all 19496
all 19497
imp 19498 2281
imp 19499 89
imp 19500 89
imp 466 19501
imp 19502 89
imp 19503 89
all 19504
imp 19505 89
imp 19506 89
all 19507
imp 19508 89
= 1415 1251
imp 19510 89
all 19511
imp 19512 89
imp 19513 89
imp 18933 19514
imp 19515 89
imp 19516 89
imp 19509 19517
imp 19518 89
imp 19519 89
all 19520
imp 19521 89
imp 2768 19522
imp 19477 19523
imp 19524 89
imp 19479 19525
imp 19526 89
imp 19527 89
imp 19478 19528
imp 19529 89
imp 895 19414
all 19531
all 19532
imp 19533 989
imp 19534 89
imp 19535 89
imp 466 19536
imp 19537 89
imp 19538 89
all 19539
imp 19540 89
imp 19541 89
all 19542
imp 19543 89
imp 19544 18665
imp 625 19545
imp 19530 19546
imp 2768 19547
imp 19477 19548
all 19549
all 19550
= 451 935
imp 19552 89
all 19553
imp 19554 89
imp 12403 268
* 5 2789
s 19557
+ 19558 1
= 19559 491
imp 19560 89
all 19561
imp 19562 89
+ 496 19557
= 127 19564
imp 19565 89
all 19566
imp 19567 89
imp 19568 89
imp 19563 19569
imp 19570 89
imp 485 19571
imp 1585 19572
all 19573
all 19574
imp 19575 2281
imp 19576 89
imp 19577 89
imp 466 19578
imp 19579 89
imp 19580 89
all 19581
imp 19582 89
imp 19583 89
all 19584
imp 19585 89
= 1589 2250
imp 19587 89
all 19588
imp 19589 89
imp 19590 89
imp 2296 19591
imp 19592 89
imp 19593 89
imp 19586 19594
imp 19595 89
imp 19596 89
all 19597
imp 19598 89
imp 610 19599
imp 19555 19600
imp 19601 89
imp 1506 19602
imp 19603 89
imp 19604 89
imp 19556 19605
imp 19606 89
imp 895 19495
all 19608
all 19609
imp 19610 989
imp 19611 89
imp 19612 89
imp 466 19613
imp 19614 89
imp 19615 89
all 19616
imp 19617 89
imp 19618 89
all 19619
imp 19620 89
imp 19621 614
imp 625 19622
imp 19607 19623
imp 610 19624
imp 19555 19625
all 19626
all 19627
all 19628
spec 2394 127 3721
spec 19629 112 19630
spec 19551 17 19631
spec 19473 5 19632
spec 19393 1 19633
imp 19243 89
imp 19635 18029
spec 355 127 3721
spec 19636 51 19637
mp 19330 19638 3721
mp 2243 19634 19639
mp 610 19640 3721
mp 2317 19641 3721
mp 625 19642 3721
mp 1280 19643 3721
mp 614 3721 19644
intro 19645
imp 470 1266
all 19647
all 19648
imp 19649 1119
imp 19650 89
imp 19651 89
imp 466 19652
imp 19653 89
imp 19654 89
all 19655
imp 19656 89
imp 19657 89
all 19658
imp 19659 89
imp 470 2265
all 19661
all 19662
imp 19663 1119
imp 19664 89
imp 19665 89
imp 466 19666
imp 19667 89
imp 19668 89
all 19669
imp 19670 89
imp 19671 89
all 19672
imp 19673 89
imp 19674 1131
spec 1133 127 3721
spec 19675 1 19676
imp 749 2265
all 19678
all 19679
* 231 5
s 19681
= 358 19682
imp 19683 89
all 19684
imp 19685 89
* 1 19682
+ 19687 127
= 17 19688
imp 19689 89
all 19690
imp 19691 89
imp 19692 89
imp 19686 19693
imp 19694 89
imp 19695 89
imp 19680 19696
imp 19697 89
imp 19698 89
imp 466 19699
imp 19700 89
imp 19701 89
all 19702
imp 19703 89
imp 19704 89
all 19705
imp 19706 89
= 25 0
imp 19708 89
all 19709
imp 19710 89
spec 2396 5 3721
imp 7410 191
imp 1446 191
imp 19467 19357
imp 19715 89
imp 19716 89
all 19717
imp 19718 89
imp 2230 19719
imp 19334 19720
imp 19721 89
imp 19714 19722
imp 19723 89
imp 19724 89
imp 19713 19725
imp 19726 89
imp 19727 191
imp 7410 19728
imp 7478 191
= 380 1163
imp 19731 89
all 19732
imp 19733 89
imp 19734 89
imp 552 19735
imp 19736 89
imp 19737 89
imp 19544 19738
imp 19739 89
imp 19740 89
all 19741
imp 19742 89
imp 301 19743
imp 19397 19744
imp 19745 89
imp 297 19746
imp 19747 89
imp 19748 89
imp 19730 19749
imp 19750 89
imp 19751 191
imp 7478 19752
all 19753
spec 2401 127 3721
spec 19754 112 19755
spec 19729 17 19756
mp 2248 19757 3721
mp 2317 19758 3721
subst 121 17 0 19759 3721
mp 19711 19712 19760
subst 19707 5 0 19761 3721
mp 19660 19677 19762
subst 1748 1 51 19763 4068
subst 2296 51 1 19764 3721
mp 614 3721 19765
intro 19766
mp 19330 19646 19767
intro 19768
dne 19769
intro 19770
intro 19771
intro 19772
intro 19773
gen 19774
gen 19775
gen 19776
gen 19777
gen 19778
mp 2407 19329 19779
intro 19780
mp 1954 3721 3721
intro 19782
intro 19783
mp 1989 3721 19784
intro 19785
dne 19786
mp 1953 19787 3721
intro 19788
intro 19789
gen 19790
gen 19791
gen 19792
mp 2402 19781 19793
intro 19794
spec 214 1 3721
spec 213 0 19796
mp 2138 19797 3721
mp 97 19798 16845
intro 19799
gen 19800
mp 2397 19795 19801
intro 19802
imp 19727 19719
imp 2230 19804
imp 19334 19805
imp 19751 19743
imp 301 19807
imp 19397 19808
all 19809
spec 1995 127 3721
spec 19810 112 19811
spec 19806 17 19812
mp 2243 19813 3721
mp 610 19814 3721
mp 2317 19815 3721
= 128 17
imp 19817 89
all 19818
imp 19819 89
imp 108 848
imp 19820 19821
all 19822
spec 125 5 3721
spec 19823 1 19824
spec 123 127 19825
imp 19377 1233
imp 19827 89
imp 19828 89
imp 466 19829
imp 19830 89
imp 19831 89
all 19832
imp 19833 89
imp 19834 89
all 19835
imp 19836 89
= 128 359
imp 19838 89
all 19839
imp 19840 89
imp 1585 13705
all 19842
all 19843
imp 19844 1605
imp 19845 89
imp 19846 89
imp 466 19847
imp 19848 89
imp 19849 89
all 19850
imp 19851 89
imp 19852 89
all 19853
imp 19854 89
imp 19349 121
imp 19855 19856
imp 19841 19857
imp 2768 19858
= 2244 750
imp 19860 89
all 19861
imp 19862 89
imp 17920 19414
all 19864
all 19865
= 358 17925
imp 19867 89
all 19868
imp 19869 89
+ 17930 127
= 17 19871
imp 19872 89
all 19873
imp 19874 89
imp 19875 89
imp 19870 19876
imp 19877 89
imp 19878 89
imp 19866 19879
imp 19880 89
imp 19881 89
imp 466 19882
imp 19883 89
imp 19884 89
all 19885
imp 19886 89
imp 19887 89
all 19888
imp 19889 89
imp 19428 108
imp 19890 19891
imp 19863 19892
imp 4974 19893
all 19894
= 7406 112
imp 19896 89
all 19897
imp 19898 89
imp 18583 19495
all 19900
all 19901
= 358 18588
imp 19903 89
all 19904
imp 19905 89
+ 18593 127
= 17 19907
imp 19908 89
all 19909
imp 19910 89
imp 19911 89
imp 19906 19912
imp 19913 89
imp 19914 89
imp 19902 19915
imp 19916 89
imp 19917 89
imp 466 19918
imp 19919 89
imp 19920 89
all 19921
imp 19922 89
imp 19923 89
all 19924
imp 19925 89
imp 1162 19495
all 19927
all 19928
imp 19929 1197
imp 19930 89
imp 19931 89
imp 466 19932
imp 19933 89
imp 19934 89
all 19935
imp 19936 89
imp 19937 89
all 19938
imp 19939 89
imp 19940 108
imp 19926 19941
imp 19899 19942
imp 5084 19943
all 19944
all 19945
imp 19575 2207
imp 19947 89
imp 19948 89
imp 466 19949
imp 19950 89
imp 19951 89
all 19952
imp 19953 89
imp 19954 89
all 19955
imp 19956 89
imp 1162 19572
all 19958
all 19959
imp 19960 1197
imp 19961 89
imp 19962 89
imp 466 19963
imp 19964 89
imp 19965 89
all 19966
imp 19967 89
imp 19968 89
all 19969
imp 19970 89
imp 19971 108
imp 19957 19972
imp 132 19973
imp 5239 19974
all 19975
all 19976
all 19977
spec 2238 359 3721
spec 19978 17 19979
spec 19946 112 19980
spec 19895 5 19981
spec 19859 1 19982
imp 2085 223
imp 1695 19984
imp 108 223
imp 301 19986
all 19987
spec 125 51 3721
spec 19988 450 19989
spec 19985 359 19990
spec 102 51 3721
mp 1695 19991 19992
mp 19334 19993 3721
mp 1451 19983 19994
mp 19374 19995 3721
mp 19837 19996 3721
mp 2292 19997 3721
mp 108 19826 19998
mp 2296 19999 3721
intro 20000
mp 2300 3721 3721
intro 20002
intro 20003
mp 2302 3721 20004
intro 20005
dne 20006
mp 2300 20001 20007
intro 20008
mp 2296 3721 3721
intro 20010
intro 20011
mp 2302 3721 20012
intro 20013
dne 20014
mp 2296 20009 20015
intro 20016
mp 2303 3721 3721
intro 20018
intro 20019
mp 2305 3721 20020
intro 20021
dne 20022
mp 2303 20017 20023
intro 20024
mp 2292 3721 3721
intro 20026
intro 20027
mp 2305 3721 20028
intro 20029
dne 20030
mp 2292 20025 20031
intro 20032
mp 2306 20033 3721
mp 19453 3721 20034
intro 20035
gen 20036
mp 2308 19816 20037
intro 20038
dne 20039
intro 20040
intro 20041
intro 20042
intro 20043
intro 20044
gen 20045
gen 20046
gen 20047
gen 20048
gen 20049
mp 2395 19803 20050
intro 20051
all 282
imp 20053 89
= 1070 279
imp 20055 89
all 20056
imp 20057 89
= 147 385
imp 20059 89
all 20060
imp 20061 89
= 1507 5
imp 20063 89
all 20064
imp 20065 89
= 147 5
imp 20067 89
all 20068
imp 20069 89
imp 20066 20070
imp 20062 20071
+ 1289 1
= 20073 17
imp 20074 89
all 20075
imp 20076 89
= 20073 5
imp 20078 89
all 20079
imp 20080 89
imp 108 20081
imp 20077 20082
all 20083
spec 125 70 3721
spec 20084 69 20085
spec 20072 112 20086
= 113 112
imp 20088 89
all 20089
imp 20090 89
= 147 395
imp 20092 89
all 20093
imp 20094 89
imp 108 20095
imp 17088 20096
= 18616 19124
imp 20098 89
all 20099
imp 20100 89
imp 108 20101
imp 19235 20102
all 20103
= 12131 148
imp 20105 89
all 20106
imp 20107 89
imp 108 20108
imp 19899 20109
all 20110
all 20111
spec 157 17 3721
spec 20112 17 20113
spec 20104 1 20114
spec 20097 5 20115
spec 92 17 3721
mp 20091 20116 20117
mp 204 20118 3721
mp 20058 20087 20119
imp 400 89
all 20121
imp 20122 89
imp 610 20123
imp 20124 89
imp 8270 20125
imp 20126 89
all 398
imp 20128 89
imp 20127 20129
= 254 750
imp 20131 89
imp 253 20132
imp 20133 89
imp 20134 89
all 20135
imp 20136 89
imp 301 20137
imp 20138 89
imp 297 20139
imp 20140 89
all 20132
imp 20142 89
imp 20141 20143
all 20144
spec 448 112 3721
spec 20145 17 20146
spec 20130 5 20147
mp 291 20148 3721
mp 20054 20120 20149
intro 20150
mp 2375 3721 20151
= 358 127
imp 20153 89
all 20154
imp 20155 89
spec 181 112 3721
= 358 148
imp 20158 89
all 20159
imp 20160 89
= 1589 146
imp 20162 89
all 20163
imp 20164 89
imp 20070 12923
imp 20165 20166
spec 17013 70 17014
spec 20167 112 20168
* 112 168
+ 20170 1
= 20171 148
imp 20172 89
all 20173
imp 20174 89
= 358 20170
imp 20176 89
all 20177
imp 20178 89
* 127 231
= 1589 20180
imp 20181 89
all 20182
imp 20183 89
+ 20180 1
= 20185 5
imp 20186 89
all 20187
imp 20188 89
imp 20189 12923
imp 20184 20190
spec 17013 2363 17014
spec 20191 70 20192
* 127 6
= 1589 20194
imp 20195 89
all 20196
imp 20197 89
imp 20127 20198
imp 610 20199
= 1477 2363
imp 20201 89
all 20202
imp 20203 89
imp 20141 20204
imp 301 20205
all 20206
spec 2371 112 3721
spec 20207 17 20208
spec 20200 5 20209
mp 274 20210 3721
mp 291 20211 3721
mp 20179 20193 20212
= 20185 395
imp 20214 89
all 20215
imp 20216 89
imp 16837 20217
imp 17088 20218
spec 20104 6 20114
spec 20219 1 20220
mp 20091 20221 20117
imp 204 89
spec 355 1 3721
spec 354 5 20224
mp 20223 20225 3721
mp 186 20222 20226
mp 20175 20213 20227
mp 20161 20169 20228
mp 2374 20229 3721
mp 20156 20157 20230
intro 20231
dne 20232
intro 20233
mp 2376 20152 20234
intro 20235
intro 20236
intro 20237
gen 20238
gen 20239
gen 20240
gen 20241
mp 2385 20052 20242
intro 20243
mp 302 3721 3721
intro 20245
intro 20246
mp 304 3721 20247
intro 20248
dne 20249
mp 301 20250 3721
+ 5 279
s 20252
+ 20253 1
= 20254 20170
imp 20255 89
all 20256
imp 20257 89
= 358 20253
imp 20259 89
all 20260
imp 20261 89
+ 17 385
s 20263
= 1589 20264
imp 20265 89
all 20266
imp 20267 89
+ 20264 1
= 20269 5
imp 20270 89
all 20271
imp 20272 89
imp 20273 12923
imp 20268 20274
+ 1 69
s 20276
spec 17013 20277 17014
spec 20275 2363 20278
= 231 20277
spec 17043 20277 17044
= 357 193
= 1 20252
= 20252 8
refl 20276
law 20285
subst 20284 69 2139 13391 20286
subst 20283 20276 13306 20287 20286
subst 13382 13306 20276 20288 13395
= 1 687
subst 20290 254 112 3721 13393
subst 6398 254 20276 20289 20291
refl 231
law 20293
subst 20282 112 20276 20292 20294
mp 20280 20281 20295
mp 20262 20279 20296
+ 112 279
+ 20298 1
= 20299 20170
imp 20300 89
all 20301
imp 20302 89
= 20254 20298
imp 20304 89
all 20305
imp 20306 89
+ 127 385
= 20269 20308
imp 20309 89
all 20310
imp 20311 89
+ 20308 1
= 20313 5
imp 20314 89
all 20315
imp 20316 89
imp 20317 20273
imp 20312 20318
+ 112 1358
s 20320
+ 20321 1
= 20322 17
imp 20323 89
all 20324
imp 20325 89
= 20322 5
imp 20327 89
all 20328
imp 20329 89
imp 108 20330
imp 20326 20331
all 20332
+ 17 69
spec 125 20277 3721
spec 20333 20334 20335
spec 20319 2363 20336
= 280 279
imp 20338 89
all 20339
imp 20340 89
= 20269 3764
imp 20342 89
all 20343
imp 20344 89
imp 20066 20345
imp 18471 20346
+ 112 17
s 20348
+ 20349 1
= 20350 717
imp 20351 89
all 20352
imp 20353 89
imp 108 20354
imp 384 20355
all 20356
spec 2361 1 3721
spec 2360 17 20358
spec 20357 69 20359
spec 20347 69 20360
mp 253 20361 3721
spec 92 69 3721
mp 20341 20362 20363
mp 20307 20337 20364
= 20334 2363
= 20298 1
imp 20367 20317
spec 110 20334 3721
spec 20368 2363 20369
+ 2139 17
= 1 20170
= 20170 1
* 17 3821
* 112 3737
= 20375 1
+ 17 2139
spec 3755 2139 3756
+ 12249 69
+ 12251 279
= 20380 1
= 20298 113
refl 20334
law 20383
subst 20382 69 2139 13391 20384
= 20380 13474
refl 20379
law 20387
subst 20386 12249 17 12257 20388
subst 20381 20334 20377 20385 20389
spec 12269 5 12276
subst 20376 20379 20377 20390 20391
subst 20376 20377 20371 20378 20392
= 20170 313
= 168 1
= 25 42
spec 15 5 3721
spec 20396 51 20397
= 1 3749
= 3749 1
+ 17 0
s 20401
= 20402 193
refl 13102
law 20404
subst 20403 13101 5 16372 20405
addS 5 0
law 20407
subst 20400 13102 6 20406 20408
refl 13097
law 20410
subst 20399 13097 6 20409 20411
subst 20395 13097 3821 20398 20412
refl 2363
law 20414
subst 20394 6 3821 20413 20415
subst 20373 20374 20371 20393 20416
subst 20372 2363 20371 20417 20415
subst 20367 20377 20371 20378 20385
subst 20367 20371 2363 20418 20419
mp 20366 20370 20420
mp 20303 20365 20421
mp 20258 20297 20422
intro 20423
mp 255 3721 3721
intro 20425
intro 20426
mp 257 3721 20427
intro 20428
dne 20429
mp 255 20424 20430
intro 20431
mp 257 3721 13518
intro 20433
dne 20434
mp 253 20432 20435
intro 20436
mp 258 20437 3721
mp 20179 3721 20438
intro 20439
gen 20440
mp 260 20251 20441
intro 20442
dne 20443
intro 20444
intro 20445
gen 20446
gen 20447
gen 20448
mp 2372 20244 20449
intro 20450
+ 357 17
+ 20452 1
= 20453 135
imp 20454 89
all 20455
imp 20456 89
= 2352 20452
imp 20458 89
all 20459
imp 20460 89
+ 359 112
s 20462
+ 20463 1
+ 360 112
= 20464 20465
imp 20466 89
all 20467
imp 20468 89
+ 20465 1
= 20470 5
imp 20471 89
all 20472
imp 20473 89
= 20464 5
imp 20475 89
all 20476
imp 20477 89
imp 20474 20478
imp 20469 20479
+ 1293 1
= 20481 17
imp 20482 89
all 20483
imp 20484 89
= 20481 5
imp 20486 89
all 20487
imp 20488 89
imp 108 20489
imp 20485 20490
all 20491
+ 231 5
s 135
spec 125 20494 3721
spec 20492 20493 20495
spec 20480 25 20496
= 20494 20493
= 2351 1
imp 20499 20478
spec 110 20494 3721
spec 20500 20493 20501
= 1 20452
s 128
= 358 20504
spec 11 112 3721
spec 20505 5 20506
refl 20493
law 20508
subst 20503 20493 20494 20507 20509
mp 20498 20502 20510
mp 20461 20497 20511
= 1589 127
imp 20513 89
all 20514
imp 20515 89
= 20470 3764
imp 20517 89
all 20518
imp 20519 89
imp 121 20520
imp 20516 20521
= 1477 359
imp 20523 89
all 20524
imp 20525 89
+ 1001 17
+ 20527 1
= 20528 717
imp 20529 89
all 20530
imp 20531 89
imp 108 20532
imp 20526 20533
all 20534
= 6130 112
imp 20536 89
all 20537
imp 20538 89
+ 3167 17
+ 20540 1
= 20541 135
imp 20542 89
all 20543
imp 20544 89
imp 108 20545
imp 20539 20546
all 20547
all 20548
spec 144 231 3721
spec 20549 17 20550
spec 20535 5 20551
spec 20522 1 20552
mp 430 20553 3721
mp 108 20554 3721
mp 20457 20512 20555
intro 20556
intro 20557
gen 20558
gen 20559
gen 20560
gen 20561
mp 2362 20451 20562
intro 20563
imp 614 89
spec 354 112 20224
= 380 112
imp 20567 89
all 20568
imp 20569 89
spec 181 17 3721
imp 121 2325
imp 430 20572
= 1589 17
imp 20574 89
all 20575
imp 20576 89
imp 108 12923
imp 20577 20578
all 20579
spec 125 168 3721
spec 20580 5 20581
spec 20573 17 20582
mp 2321 20583 3721
imp 2296 19374
imp 19388 20585
imp 19370 20586
imp 19334 20587
imp 18639 19453
imp 19467 20589
imp 19449 20590
imp 19397 20591
all 20592
imp 18665 625
imp 19544 20594
imp 19530 20595
imp 19477 20596
all 20597
all 20598
imp 19621 2336
imp 19607 20600
imp 19555 20601
all 20602
all 20603
all 20604
spec 2343 127 3721
spec 20605 112 20606
spec 20599 17 20607
spec 20593 5 20608
spec 20588 1 20609
mp 2243 20610 3721
mp 2317 20611 3721
mp 1280 20612 3721
mp 614 20613 3721
mp 625 20584 20614
mp 20570 20571 20615
intro 20616
mp 20565 20566 20617
intro 20618
intro 20619
intro 20620
intro 20621
gen 20622
gen 20623
gen 20624
gen 20625
gen 20626
mp 2350 20564 20627
intro 20628
imp 2321 89
imp 2325 89
imp 20631 614
spec 1999 17 3721
spec 20632 5 20633
spec 17013 1 17014
spec 20579 112 20635
imp 19388 12923
imp 430 20637
imp 19370 20638
imp 2230 20639
imp 19334 20640
imp 19467 17010
imp 20577 20642
imp 19449 20643
imp 1451 20644
imp 19397 20645
all 20646
imp 19544 18802
imp 2321 20648
imp 19530 20649
imp 2768 20650
imp 19477 20651
all 20652
all 20653
imp 19621 2325
imp 2321 20655
imp 19607 20656
imp 610 20657
imp 19555 20658
all 20659
all 20660
all 20661
spec 2334 127 3721
spec 20662 112 20663
spec 20654 17 20664
spec 20647 5 20665
spec 20641 1 20666
mp 2243 20667 3721
spec 19988 1 19989
spec 19987 112 20669
imp 19388 223
imp 19467 223
all 20672
spec 1388 127 3721
spec 19985 127 19990
mp 1695 20675 19992
mp 2243 20676 3721
mp 2230 20674 20677
spec 20673 5 20678
spec 20671 1 20679
mp 1280 20680 3721
mp 223 20670 20681
mp 614 20682 3721
mp 610 20668 20683
mp 2317 20684 3721
mp 2321 20685 3721
mp 1280 20686 3721
mp 2325 20636 20687
mp 614 20688 3721
mp 20156 20157 20689
intro 20690
mp 20630 20634 20691
intro 20692
intro 20693
intro 20694
intro 20695
gen 20696
gen 20697
gen 20698
gen 20699
gen 20700
mp 2344 20629 20701
intro 20702
= 11381 17
imp 20704 89
all 20705
imp 20706 89
* 17 757
= 1477 20708
imp 20709 89
all 20710
imp 20711 89
+ 20708 1
= 20713 5
imp 20714 89
all 20715
imp 20716 89
imp 20717 17010
imp 20712 20718
* 1 359
spec 18805 20720 18806
spec 20719 5 20721
mp 2300 20722 3721
imp 13570 2265
all 20724
all 20725
= 13798 13576
imp 20727 89
all 20728
imp 20729 89
+ 13581 13796
= 17 20731
imp 20732 89
all 20733
imp 20734 89
imp 20735 89
imp 20730 20736
imp 20737 89
imp 20738 89
imp 20726 20739
imp 20740 89
imp 20741 89
imp 466 20742
imp 20743 89
imp 20744 89
all 20745
imp 20746 89
imp 20747 89
all 20748
imp 20749 89
imp 13631 13705
all 20751
all 20752
* 127 935
s 20754
+ 20755 1
= 20756 13637
imp 20757 89
all 20758
imp 20759 89
+ 13642 20754
= 17 20761
imp 20762 89
all 20763
imp 20764 89
imp 20765 89
imp 20760 20766
imp 20767 89
imp 20768 89
imp 20753 20769
imp 20770 89
imp 20771 89
imp 466 20772
imp 20773 89
imp 20774 89
all 20775
imp 20776 89
imp 20777 89
all 20778
imp 20779 89
imp 19844 2281
imp 20781 89
imp 20782 89
imp 466 20783
imp 20784 89
imp 20785 89
all 20786
imp 20787 89
imp 20788 89
all 20789
imp 20790 89
imp 20791 20717
imp 20780 20792
imp 20516 20793
imp 2768 20794
= 169 1417
imp 20796 89
all 20797
imp 20798 89
imp 20799 19414
all 20800
all 20801
s 1414
* 20803 5
s 20804
= 358 20805
imp 20806 89
all 20807
imp 20808 89
* 1 20805
+ 20810 127
= 17 20811
imp 20812 89
all 20813
imp 20814 89
imp 20815 89
imp 20809 20816
imp 20817 89
imp 20818 89
imp 20802 20819
imp 20820 89
imp 20821 89
imp 466 20822
imp 20823 89
imp 20824 89
all 20825
imp 20826 89
imp 20827 89
all 20828
imp 20829 89
imp 19866 17939
imp 20831 89
imp 20832 89
imp 466 20833
imp 20834 89
imp 20835 89
all 20836
imp 20837 89
imp 20838 89
all 20839
imp 20840 89
imp 20841 108
imp 20830 20842
imp 20526 20843
imp 4974 20844
all 20845
imp 3490 19495
all 20847
all 20848
= 358 3496
imp 20850 89
all 20851
imp 20852 89
+ 3501 127
= 17 20854
imp 20855 89
all 20856
imp 20857 89
imp 20858 89
imp 20853 20859
imp 20860 89
imp 20861 89
imp 20849 20862
imp 20863 89
imp 20864 89
imp 466 20865
imp 20866 89
imp 20867 89
all 20868
imp 20869 89
imp 20870 89
all 20871
imp 20872 89
imp 20873 19941
imp 20539 20874
imp 5084 20875
all 20876
all 20877
spec 19978 231 19979
spec 20878 17 20879
spec 20846 20720 20880
spec 20795 5 20881
mp 1451 20882 19994
mp 430 20883 3721
* 112 935
s 20885
+ 20886 1
= 20887 13637
imp 20888 89
all 20889
imp 20890 89
+ 13642 20885
= 17 20892
imp 20893 89
all 20894
imp 20895 89
imp 20896 89
imp 20891 20897
imp 20898 89
imp 20899 89
imp 20753 20900
imp 20901 89
imp 20902 89
imp 466 20903
imp 20904 89
imp 20905 89
all 20906
imp 20907 89
imp 20908 89
all 20909
imp 20910 89
imp 19349 20911
imp 1005 19414
all 20913
all 20914
* 112 1416
s 20916
+ 20917 1
= 20918 1014
imp 20919 89
all 20920
imp 20921 89
+ 1019 20916
= 17 20923
imp 20924 89
all 20925
imp 20926 89
imp 20927 89
imp 20922 20928
imp 20929 89
imp 20930 89
imp 20915 20931
imp 20932 89
imp 20933 89
imp 466 20934
imp 20935 89
imp 20936 89
all 20937
imp 20938 89
imp 20939 89
all 20940
imp 20941 89
imp 19544 20942
all 20943
spec 1042 359 3721
spec 20944 112 20945
spec 20912 1 20946
mp 2292 20947 3721
mp 20750 20884 20948
mp 19837 20949 3721
mp 20707 20723 20950
intro 20951
mp 2300 20952 20007
intro 20953
mp 2296 20954 20015
intro 20955
mp 2303 20956 20023
intro 20957
mp 2292 20958 20031
intro 20959
mp 2306 20960 3721
mp 20577 3721 20961
intro 20962
gen 20963
mp 2308 19816 20964
intro 20965
dne 20966
intro 20967
intro 20968
intro 20969
intro 20970
intro 20971
gen 20972
gen 20973
gen 20974
gen 20975
gen 20976
mp 2335 20703 20977
intro 20978
= 313 5
imp 20980 89
all 20981
imp 20982 89
imp 192 121
imp 20983 20984
spec 2190 5 3721
spec 20985 1 20986
= 2244 127
imp 20988 89
all 20989
imp 20990 89
imp 17920 2265
all 20992
all 20993
= 1589 17925
imp 20995 89
all 20996
imp 20997 89
+ 17930 359
= 17 20999
imp 21000 89
all 21001
imp 21002 89
imp 21003 89
imp 20998 21004
imp 21005 89
imp 21006 89
imp 20994 21007
imp 21008 89
imp 21009 89
imp 466 21010
imp 21011 89
imp 21012 89
all 21013
imp 21014 89
imp 21015 89
all 21016
imp 21017 89
imp 2292 20983
imp 21018 21019
imp 20991 21020
= 7406 359
imp 21022 89
all 21023
imp 21024 89
imp 18583 13705
all 21026
all 21027
imp 21028 19915
imp 21029 89
imp 21030 89
imp 466 21031
imp 21032 89
imp 21033 89
all 21034
imp 21035 89
imp 21036 89
all 21037
imp 21038 89
imp 19349 2187
imp 21039 21040
imp 21025 21041
all 21042
= 7474 112
imp 21044 89
all 21045
imp 21046 89
imp 1473 19414
all 21048
all 21049
= 358 1480
imp 21051 89
all 21052
imp 21053 89
+ 1485 127
= 17 21055
imp 21056 89
all 21057
imp 21058 89
imp 21059 89
imp 21054 21060
imp 21061 89
imp 21062 89
imp 21050 21063
imp 21064 89
imp 21065 89
imp 466 21066
imp 21067 89
imp 21068 89
all 21069
imp 21070 89
imp 21071 89
all 21072
imp 21073 89
imp 1162 19414
all 21075
all 21076
imp 21077 1197
imp 21078 89
imp 21079 89
imp 466 21080
imp 21081 89
imp 21082 89
all 21083
imp 21084 89
imp 21085 89
all 21086
imp 21087 89
imp 21088 2187
imp 21074 21089
imp 21047 21090
all 21091
all 21092
imp 19498 2207
imp 21094 89
imp 21095 89
imp 466 21096
imp 21097 89
imp 21098 89
all 21099
imp 21100 89
imp 21101 89
all 21102
imp 21103 89
imp 19940 2187
imp 21104 21105
imp 132 21106
all 21107
all 21108
all 21109
spec 2225 127 3721
spec 21110 112 21111
spec 21093 17 21112
spec 21043 5 21113
spec 21021 1 21114
mp 132 21115 3721
mp 2218 21116 3721
mp 2023 21117 3721
mp 2187 20987 21118
spec 4793 1 4794
imp 2292 223
mp 2230 20674 3721
spec 20673 17 21122
spec 21121 1 21123
mp 2023 21124 3721
mp 223 21120 21125
subst 1748 1 0 3721 4068
mp 2531 21126 21127
intro 21128
mp 192 21119 21129
intro 21130
intro 21131
intro 21132
intro 21133
gen 21134
gen 21135
gen 21136
gen 21137
gen 21138
mp 2239 20979 21139
intro 21140
imp 19467 89
all 21142
imp 19544 89
all 21144
imp 21145 89
spec 1047 359 3721
spec 21146 1 21147
= 12271 112
imp 21149 89
all 21150
imp 21151 89
* 359 1
= 21153 5
imp 21154 89
all 21155
imp 21156 89
imp 19338 21007
imp 21158 89
imp 21159 89
imp 466 21160
imp 21161 89
imp 21162 89
all 21163
imp 21164 89
imp 21165 89
all 21166
imp 21167 89
* 750 112
s 21169
+ 21170 1
= 21171 17925
imp 21172 89
all 21173
imp 21174 89
+ 17930 21169
= 17 21176
imp 21177 89
all 21178
imp 21179 89
imp 21180 89
imp 21175 21181
imp 21182 89
imp 21183 89
imp 19338 21184
imp 21185 89
imp 21186 89
imp 466 21187
imp 21188 89
imp 21189 89
all 21190
imp 21191 89
imp 21192 89
all 21193
imp 21194 89
s 2802
+ 21196 1
= 21197 18588
imp 21198 89
all 21199
imp 21200 89
+ 18593 2802
= 17 21202
imp 21203 89
all 21204
imp 21205 89
imp 21206 89
imp 21201 21207
imp 21208 89
imp 21209 89
imp 19417 21210
imp 21211 89
imp 21212 89
imp 466 21213
imp 21214 89
imp 21215 89
all 21216
imp 21217 89
imp 21218 89
all 21219
imp 21220 89
= 395 1
imp 19428 21222
imp 21221 21223
imp 1473 19495
all 21225
all 21226
imp 21227 21063
imp 21228 89
imp 21229 89
imp 466 21230
imp 21231 89
imp 21232 89
all 21233
imp 21234 89
imp 21235 89
all 21236
imp 21237 89
imp 21227 18918
imp 21239 89
imp 21240 89
imp 466 21241
imp 21242 89
imp 21243 89
all 21244
imp 21245 89
imp 21246 89
all 21247
imp 21248 89
imp 21249 104
imp 21238 21250
all 21251
imp 19960 1233
imp 21253 89
imp 21254 89
imp 466 21255
imp 21256 89
imp 21257 89
all 21258
imp 21259 89
imp 21260 89
all 21261
imp 21262 89
imp 19971 104
imp 21263 21264
all 21265
all 21266
spec 1249 750 3721
spec 21267 127 21268
spec 21252 313 21269
spec 21224 17 21270
imp 749 19414
all 21272
all 21273
= 21197 19682
imp 21275 89
all 21276
imp 21277 89
+ 19687 2802
= 17 21279
imp 21280 89
all 21281
imp 21282 89
imp 21283 89
imp 21278 21284
imp 21285 89
imp 21286 89
imp 21274 21287
imp 21288 89
imp 21289 89
imp 466 21290
imp 21291 89
imp 21292 89
all 21293
imp 21294 89
imp 21295 89
all 21296
imp 21297 89
= 169 15883
imp 21299 89
all 21300
imp 21301 89
imp 21302 19414
all 21303
all 21304
s 3086
+ 21306 1
+ 935 359
s 21308
* 21309 5
s 21310
= 21307 21311
imp 21312 89
all 21313
imp 21314 89
* 1 21311
+ 21316 3086
= 17 21317
imp 21318 89
all 21319
imp 21320 89
imp 21321 89
imp 21315 21322
imp 21323 89
imp 21324 89
imp 21305 21325
imp 21326 89
imp 21327 89
imp 466 21328
imp 21329 89
imp 21330 89
all 21331
imp 21332 89
imp 21333 89
all 21334
imp 21335 89
imp 21088 21336
+ 1390 750
= 169 21338
imp 21339 89
all 21340
imp 21341 89
imp 21342 19495
all 21343
all 21344
* 902 112
s 21346
+ 21347 1
+ 1416 127
s 21349
* 21350 5
s 21351
= 21348 21352
imp 21353 89
all 21354
imp 21355 89
* 1 21352
+ 21357 21346
= 17 21358
imp 21359 89
all 21360
imp 21361 89
imp 21362 89
imp 21356 21363
imp 21364 89
imp 21365 89
imp 21345 21366
imp 21367 89
imp 21368 89
imp 466 21369
imp 21370 89
imp 21371 89
all 21372
imp 21373 89
imp 21374 89
all 21375
imp 21376 89
imp 19621 21377
all 21378
= 1477 18588
imp 21380 89
all 21381
imp 21382 89
+ 18593 750
= 17 21384
imp 21385 89
all 21386
imp 21387 89
imp 21388 89
imp 21383 21389
imp 21390 89
imp 21391 89
imp 21028 21392
imp 21393 89
imp 21394 89
imp 466 21395
imp 21396 89
imp 21397 89
all 21398
imp 21399 89
imp 21400 89
all 21401
imp 21402 89
imp 21050 18918
imp 21404 89
imp 21405 89
imp 466 21406
imp 21407 89
imp 21408 89
all 21409
imp 21410 89
imp 21411 89
all 21412
imp 21413 89
imp 895 19572
all 21415
all 21416
imp 21417 989
imp 21418 89
imp 21419 89
imp 466 21420
imp 21421 89
imp 21422 89
all 21423
imp 21424 89
imp 21425 89
all 21426
imp 21427 89
+ 1648 750
= 169 21429
imp 21430 89
all 21431
imp 21432 89
imp 21433 19572
all 21434
all 21435
+ 1469 127
s 21437
* 21438 5
s 21439
= 1291 21440
imp 21441 89
all 21442
imp 21443 89
* 1 21440
+ 21445 1289
= 17 21446
imp 21447 89
all 21448
imp 21449 89
imp 21450 89
imp 21444 21451
imp 21452 89
imp 21453 89
imp 21436 21454
imp 21455 89
imp 21456 89
imp 466 21457
imp 21458 89
imp 21459 89
all 21460
imp 21461 89
imp 21462 89
all 21463
imp 21464 89
imp 21428 21465
all 21466
all 21467
imp 21414 21468
* 5 1639
s 21470
+ 21471 1
= 21472 491
imp 21473 89
all 21474
imp 21475 89
+ 496 21470
= 127 21477
imp 21478 89
all 21479
imp 21480 89
imp 21481 89
imp 21476 21482
imp 21483 89
imp 485 21484
imp 895 21485
all 21486
all 21487
imp 21488 989
imp 21489 89
imp 21490 89
imp 466 21491
imp 21492 89
imp 21493 89
all 21494
imp 21495 89
imp 21496 89
all 21497
imp 21498 89
imp 1285 21485
all 21500
all 21501
imp 21502 1309
imp 21503 89
imp 21504 89
imp 466 21505
imp 21506 89
imp 21507 89
all 21508
imp 21509 89
imp 21510 89
all 21511
imp 21512 89
imp 21499 21513
all 21514
all 21515
imp 19621 21516
all 21517
spec 1326 750 3721
spec 21518 359 21519
spec 21469 112 21520
mp 21403 21521 3721
spec 21379 5 21522
spec 21337 1 21523
mp 19467 21524 3721
subst 21298 717 127 3721 21525
mp 21195 21271 21526
mp 21168 21527 3721
= 313 313
= 12271 395
imp 21530 89
spec 21531 1 3721
refl 313
law 21533
mp 21529 21532 21534
intro 21535
subst 21157 313 17 21528 21536
mp 21152 3721 21537
intro 21538
gen 21539
mp 21143 21148 21540
intro 21541
dne 21542
mp 533 3721 21543
intro 21544
gen 21545
mp 131 3721 21546
intro 21547
dne 21548
intro 21549
intro 21550
intro 21551
gen 21552
gen 21553
gen 21554
gen 21555
gen 21556
mp 2226 21141 21557
intro 21558
all 1342
imp 21560 89
= 113 148
imp 21562 89
all 21563
imp 21564 89
= 128 146
imp 21566 89
all 21567
imp 21568 89
imp 20070 848
imp 21569 21570
spec 19252 70 19253
spec 21571 5 21572
= 128 395
imp 21574 89
all 21575
imp 21576 89
imp 223 21577
spec 547 17 3721
spec 21578 1 21579
spec 13921 1 13922
mp 97 21581 16845
subst 191 0 1 3721 4790
mp 191 3721 21583
intro 21584
mp 4792 21582 21585
mp 223 21580 21586
mp 21565 21573 21587
= 148 1
imp 21589 20070
spec 110 70 3721
spec 21590 5 21591
mp 2184 21592 3721
mp 21561 21588 21593
intro 21594
mul0 17
law 21596
= 148 313
refl 70
law 21599
subst 21598 1 0 3721 21600
subst 21589 18350 0 21597 21601
= 1 148
subst 21603 70 5 3721 21600
subst 402 70 0 21602 21604
mp 269 3721 21605
intro 21606
mp 192 21595 21607
mp 117 3721 21608
intro 21609
gen 21610
mp 2186 3721 21611
intro 21612
dne 21613
intro 21614
intro 21615
gen 21616
gen 21617
mp 2191 21559 21618
intro 21619
imp 1689 3870
= 3714 51
imp 21622 89
all 21623
imp 21624 89
imp 21625 89
imp 2417 21626
imp 21627 89
imp 1695 21628
imp 21629 89
imp 21621 21630
imp 21631 89
imp 1689 2642
= 2617 51
imp 21634 89
all 21635
imp 21636 89
imp 21637 89
imp 2616 21638
imp 21639 89
imp 1695 21640
imp 21641 89
imp 21633 21642
imp 21643 89
imp 2181 104
imp 21644 21645
all 21646
imp 268 2642
= 1051 51
imp 21649 89
all 21650
imp 21651 89
imp 21652 89
imp 952 21653
imp 21654 89
imp 274 21655
imp 21656 89
imp 21648 21657
imp 21658 89
imp 268 1131
= 314 51
imp 21661 89
all 21662
imp 21663 89
imp 21664 89
imp 253 21665
imp 21666 89
imp 274 21667
imp 21668 89
imp 21660 21669
imp 21670 89
imp 21671 104
imp 21659 21672
all 21673
all 21674
spec 1067 51 3721
spec 21675 450 21676
spec 21647 1 21677
spec 21646 51 21678
mp 2181 21679 3721
= 4103 51
imp 21681 89
imp 2417 21682
imp 21683 89
+ 4102 1
= 21685 51
imp 21686 89
imp 1753 21687
imp 21688 89
imp 21689 2181
= 4204 51
imp 21691 89
imp 1753 21692
imp 21693 89
imp 21694 2181
all 21695
= 254 51
imp 21697 89
imp 253 21698
imp 21699 89
imp 21700 21671
all 21701
all 21702
spec 329 51 3721
spec 21703 450 21704
spec 21696 0 21705
spec 21690 51 21706
= 451 6
imp 21708 89
all 21709
imp 21710 89
imp 223 21711
spec 175 51 3721
spec 21712 51 21713
mp 2697 21714 4707
mp 2417 3721 21715
mp 21681 21716 4751
intro 21717
mp 21684 21707 21718
mp 21632 21680 21719
intro 21720
gen 21721
mp 2183 21620 21722
intro 21723
imp 1899 89
spec 198 1 3721
mp 192 21726 3721
imp 2008 191
imp 1280 2031
imp 21729 89
imp 21730 89
all 21731
imp 21732 89
imp 274 21733
imp 2004 21734
imp 21735 89
imp 1069 21736
imp 21737 89
imp 21738 89
imp 21728 21739
imp 21740 89
imp 21741 89
all 21742
imp 21743 89
imp 2248 191
= 380 1088
imp 21746 89
all 21747
imp 21748 89
imp 21749 89
imp 552 21750
imp 21751 89
imp 21752 89
imp 13792 21753
imp 21754 89
imp 21755 89
all 21756
imp 21757 89
imp 301 21758
imp 2243 21759
imp 21760 89
imp 297 21761
imp 21762 89
imp 21763 89
imp 21745 21764
imp 21765 89
imp 21766 89
all 21767
imp 21768 89
subst 331 5 193 3721 16442
= 2097 1088
imp 21771 89
all 21772
imp 21773 89
imp 21774 89
imp 2095 21775
imp 21776 89
imp 21777 89
imp 13792 21778
imp 21779 89
imp 21780 89
all 21781
imp 21782 89
imp 2091 21783
imp 2243 21784
imp 21785 89
imp 2087 21786
imp 21787 89
imp 21788 89
imp 21745 21789
imp 21790 89
imp 21791 89
all 21792
imp 21793 89
spec 2123 17 3721
imp 1953 89
imp 848 89
imp 21797 278
spec 355 17 3721
spec 21798 51 21799
mp 21796 21800 3721
mp 1949 21795 21801
spec 21794 1 21802
subst 21769 193 5 21770 21803
mp 21744 3721 21804
intro 21805
gen 21806
mp 196 21727 21807
intro 21808
dne 21809
mp 2167 3721 21810
intro 21811
spec 2165 0 3721
imp 1953 1900
imp 470 1178
all 21815
all 21816
imp 21817 1119
imp 21818 89
imp 21819 89
imp 466 21820
imp 21821 89
imp 21822 89
all 21823
imp 21824 89
imp 21825 89
all 21826
imp 21827 89
imp 21828 2063
imp 21829 89
imp 21830 89
all 21831
imp 21832 89
imp 223 21833
imp 1949 21834
imp 21835 89
imp 1902 21836
imp 21837 89
imp 21838 89
imp 21814 21839
imp 21840 89
spec 2160 5 3721
subst 21841 0 1 21127 21842
mp 1942 21813 21843
intro 21844
mp 2167 3721 21845
intro 21846
mp 192 21812 21847
intro 21848
dne 21849
mp 2167 3721 21850
intro 21851
imp 1953 21841
spec 2163 5 3721
spec 21853 1 21854
mp 1899 21855 3721
mp 1942 21813 21856
intro 21857
mp 2167 3721 21858
intro 21859
mp 21725 21852 21860
intro 21861
dne 21862
gen 21863
gen 21864
mp 2169 21724 21865
intro 21866
mp 1901 3721 18397
mp 1902 3721 18397
spec 181 51 3721
imp 121 2085
imp 1949 21871
imp 108 2085
imp 1906 21873
all 21874
spec 125 450 3721
spec 21875 5 21876
spec 21872 51 21877
mp 1906 21878 3721
mp 1899 21879 3721
mp 2412 21870 21880
intro 21881
dne 21882
intro 21883
intro 21884
mp 1936 21869 21885
intro 21886
mp 1939 21868 21887
intro 21888
intro 21889
gen 21890
gen 21891
mp 2164 21867 21892
intro 21893
mp 2129 3721 18397
mp 2130 3721 18397
spec 181 0 3721
= 2 0
imp 21898 89
all 21899
imp 21900 89
imp 97 223
imp 2134 21902
spec 19988 0 19989
spec 21903 0 21904
mp 2134 21905 3721
spec 92 0 3721
mp 21901 21906 21907
mp 2134 21897 21908
intro 21909
dne 21910
intro 21911
intro 21912
mp 2154 21896 21913
intro 21914
mp 2157 21895 21915
intro 21916
gen 21917
mp 2161 21894 21918
intro 21919
s 6
= 21921 0
imp 21922 191
= 219 489
imp 21924 89
all 21925
imp 21926 89
= 8 2096
imp 21928 89
all 21929
imp 21930 89
s 2096
+ 21932 1
= 21933 1969
imp 21934 89
all 21935
imp 21936 89
imp 21937 89
imp 21931 21938
imp 21939 89
imp 21940 89
imp 1968 21941
imp 21942 89
imp 21943 89
all 21944
imp 21945 89
imp 21927 21946
imp 1949 21947
imp 21948 89
imp 21923 21949
imp 21950 89
imp 21951 89
imp 1954 21952
imp 21953 89
imp 21954 89
all 21955
imp 21956 89
imp 2121 21957
all 21958
imp 1899 191
= 451 1921
imp 21961 89
all 21962
imp 21963 89
imp 21964 89
imp 2128 21965
imp 21966 89
imp 21967 89
imp 1000 21968
imp 21969 89
imp 21970 89
all 21971
imp 21972 89
imp 2697 21973
imp 1906 21974
imp 21975 89
imp 2693 21976
imp 21977 89
imp 21978 89
imp 21960 21979
imp 21980 89
imp 21981 89
all 21982
imp 21983 89
ind 2121
imp 2692 1900
= 451 2139
imp 21987 89
all 21988
imp 21989 89
imp 21990 89
imp 2128 21991
imp 21992 89
imp 21993 89
imp 1130 21994
imp 21995 89
imp 21996 89
all 21997
imp 21998 89
imp 2697 21999
imp 2085 22000
imp 22001 89
imp 21986 22002
imp 22003 89
imp 22004 89
imp 2129 22005
imp 22006 89
spec 21982 0 3721
spec 1944 1 3721
spec 1943 51 22009
mp 2085 22010 3721
mp 22007 22008 22011
intro 22012
mp 21984 21985 22013
= 489 0
imp 22015 191
= 219 2096
imp 22017 89
all 22018
imp 22019 89
= 8 1012
imp 22021 89
all 22022
imp 22023 89
s 1012
+ 22025 1
= 22026 486
imp 22027 89
all 22028
imp 22029 89
imp 22030 89
imp 22024 22031
imp 22032 89
imp 22033 89
imp 1280 22034
imp 22035 89
imp 22036 89
all 22037
imp 22038 89
imp 22020 22039
imp 2004 22040
imp 22041 89
imp 22016 22042
imp 22043 89
imp 22044 89
imp 21728 22045
imp 22046 89
imp 22047 89
all 22048
imp 22049 89
= 219 231
imp 22051 89
all 22052
imp 22053 89
= 168 0
imp 22055 191
= 8 357
imp 22057 89
all 22058
imp 22059 89
+ 1012 1
= 22061 486
imp 22062 89
all 22063
imp 22064 89
imp 22065 89
imp 22060 22066
imp 22067 89
imp 22068 89
imp 1280 22069
imp 22070 89
imp 22071 89
all 22072
imp 22073 89
imp 22054 22074
imp 2004 22075
imp 22076 89
imp 22056 22077
imp 22078 89
imp 22079 89
imp 21728 22080
imp 22081 89
imp 22082 22074
imp 22054 22083
imp 2004 22084
imp 21766 21758
imp 301 22086
imp 2243 22087
all 22088
spec 1995 17 3721
spec 22089 6 22090
spec 22085 1 22091
mp 1949 22092 3721
spec 229 5 3721
mp 2091 22093 22094
mp 2118 22095 3721
= 2096 0
imp 22097 191
= 219 1012
imp 22099 89
all 22100
imp 22101 89
= 8 3175
imp 22103 89
all 22104
imp 22105 89
s 3175
+ 22107 1
= 22108 1088
imp 22109 89
all 22110
imp 22111 89
imp 22112 89
imp 22106 22113
imp 22114 89
imp 22115 89
imp 13792 22116
imp 22117 89
imp 22118 89
all 22119
imp 22120 89
imp 22102 22121
imp 2243 22122
imp 22123 89
imp 22098 22124
imp 22125 89
imp 22126 89
imp 21745 22127
imp 22128 89
imp 22129 89
all 22130
imp 22131 89
imp 2008 2086
imp 22015 2086
imp 3171 1266
all 22135
all 22136
imp 22137 3191
imp 22138 89
imp 22139 89
imp 466 22140
imp 22141 89
imp 22142 89
all 22143
imp 22144 89
imp 22145 89
all 22146
imp 22147 89
imp 22148 22034
imp 22149 89
imp 22150 89
all 22151
imp 22152 89
imp 22020 22153
imp 2004 22154
imp 22155 89
imp 22134 22156
imp 22157 89
imp 22158 89
imp 22133 22159
imp 22160 89
spec 22130 6 3721
imp 2248 22055
imp 191 22055
imp 20726 13614
imp 22165 89
imp 22166 89
imp 466 22167
imp 22168 89
imp 22169 89
all 22170
imp 22171 89
imp 22172 89
all 22173
imp 22174 89
= 169 1088
imp 22176 89
all 22177
imp 22178 89
imp 22179 89
imp 204 22180
imp 22181 89
imp 22182 89
imp 22175 22183
imp 22184 89
imp 22185 89
all 22186
imp 22187 89
imp 223 22188
imp 2243 22189
imp 22190 89
imp 22164 22191
imp 22192 89
imp 22193 89
imp 22163 22194
imp 22195 89
+ 1969 1
= 22197 2096
imp 22198 89
all 22199
imp 22200 89
* 17 359
+ 22202 1
= 22203 5
imp 22204 89
all 22205
imp 22206 89
= 8 22202
imp 22208 89
all 22209
imp 22210 89
= 1969 1
imp 22211 22212
imp 22207 22213
spec 214 1209 3721
spec 22214 489 22215
= 22026 5
imp 22217 89
all 22218
imp 22219 89
imp 22220 89
imp 22221 22024
spec 1999 489 3721
spec 22222 1209 22223
mp 21938 22224 3721
mp 22201 22216 22225
mp 2101 22226 3721
imp 1005 1178
all 22228
all 22229
* 112 750
s 22231
+ 22232 1
= 22233 1014
imp 22234 89
all 22235
imp 22236 89
+ 1019 22231
= 17 22238
imp 22239 89
all 22240
imp 22241 89
imp 22242 89
imp 22237 22243
imp 22244 89
imp 22245 89
imp 22230 22246
imp 22247 89
imp 22248 89
imp 466 22249
imp 22250 89
imp 22251 89
all 22252
imp 22253 89
imp 22254 89
all 22255
imp 22256 89
imp 22148 22196
imp 2243 22258
imp 7410 269
= 169 970
imp 22261 89
all 22262
imp 22263 89
imp 22264 89
imp 204 22265
imp 22266 89
imp 22267 89
imp 13730 22268
imp 22269 89
imp 22270 89
all 22271
imp 22272 89
imp 223 22273
imp 19334 22274
imp 22275 89
imp 2055 22276
imp 22277 89
imp 22278 89
imp 22260 22279
imp 22280 89
imp 13792 22281
imp 19334 22282
all 22283
spec 2080 112 3721
spec 22284 6 22285
spec 22259 1209 22286
mp 2004 22287 3721
= 13753 3177
imp 22289 89
all 22290
imp 22291 89
+ 3182 13751
= 17 22293
imp 22294 89
all 22295
imp 22296 89
imp 22297 89
imp 22292 22298
imp 22299 89
imp 22300 89
imp 22137 22301
imp 22302 89
imp 22303 89
imp 466 22304
imp 22305 89
imp 22306 89
all 22307
imp 22308 89
imp 22309 89
all 22310
imp 22311 89
imp 2023 22312
spec 13824 5 13825
spec 22313 1 22314
mp 1968 22315 3721
mp 22257 22288 22316
subst 22196 1209 489 22227 22317
mp 22161 22162 22318
intro 22319
mp 22132 3721 22320
intro 22321
imp 22015 269
imp 2023 22034
imp 22324 89
imp 22325 89
all 22326
imp 22327 89
imp 22020 22328
imp 2004 22329
imp 22330 89
imp 22323 22331
imp 22332 89
imp 22333 89
imp 2009 22334
imp 22335 89
spec 22130 5 3721
imp 22097 268
imp 2292 22116
imp 22339 89
imp 22340 89
all 22341
imp 22342 89
imp 22102 22343
imp 2243 22344
imp 22345 89
imp 22338 22346
imp 22347 89
imp 22348 89
imp 2249 22349
imp 22350 89
imp 22030 22351
imp 22024 22352
imp 2023 22353
imp 22102 22354
imp 2243 22355
= 219 3175
imp 22357 89
all 22358
imp 22359 89
= 1012 0
imp 22361 269
= 8 13574
imp 22363 89
all 22364
imp 22365 89
s 13574
+ 22367 1
= 22368 970
imp 22369 89
all 22370
imp 22371 89
imp 22372 89
imp 22366 22373
imp 22374 89
imp 22375 89
imp 13730 22376
imp 22377 89
imp 22378 89
all 22379
imp 22380 89
imp 22360 22381
imp 19334 22382
imp 22383 89
imp 22362 22384
imp 22385 89
imp 22386 89
imp 22260 22387
imp 22388 89
imp 22112 22389
imp 22106 22390
imp 13792 22391
imp 22360 22392
imp 19334 22393
all 22394
= 380 970
imp 22396 89
all 22397
imp 22398 89
imp 7478 269
= 358 1163
imp 22401 89
all 22402
imp 22403 89
imp 22404 89
imp 614 22405
imp 22406 89
imp 22407 89
imp 21088 22408
imp 22409 89
imp 22410 89
all 22411
imp 22412 89
imp 274 22413
imp 19397 22414
imp 22415 89
imp 270 22416
imp 22417 89
imp 22418 89
imp 22400 22419
imp 22420 89
imp 22399 22421
imp 552 22422
imp 19467 22423
imp 274 22424
imp 19397 22425
all 22426
all 22427
spec 2052 112 3721
spec 22428 489 22429
spec 22395 5 22430
spec 22356 1 22431
mp 2004 22432 3721
spec 229 168 3721
mp 22020 22433 22434
mp 1968 22435 3721
= 380 2096
imp 22437 89
all 22438
imp 22439 89
= 25 357
imp 22441 89
all 22442
imp 22443 89
imp 2325 108
imp 22444 22445
spec 125 1 3721
spec 124 168 22447
spec 22446 489 22448
mp 2095 22449 3721
spec 102 168 3721
mp 22440 22450 22451
mp 21931 22436 22452
mp 21937 22453 3721
mp 22336 22337 22454
intro 22455
mp 22132 3721 22456
intro 22457
mp 21938 22322 22458
intro 22459
dne 22460
intro 22461
mp 2101 3721 3721
intro 22463
intro 22464
mp 2103 3721 22465
intro 22466
dne 22467
mp 2101 22462 22468
intro 22469
mp 2095 3721 3721
intro 22471
intro 22472
mp 2103 3721 22473
intro 22474
dne 22475
mp 2095 22470 22476
intro 22477
mp 2104 3721 3721
intro 22479
intro 22480
mp 2106 3721 22481
intro 22482
dne 22483
mp 2104 22478 22484
intro 22485
mp 1968 3721 3721
intro 22487
intro 22488
mp 2106 3721 22489
intro 22490
dne 22491
mp 1968 22486 22492
intro 22493
mp 2107 22494 3721
mp 22132 3721 22495
intro 22496
gen 22497
mp 2109 22096 22498
intro 22499
dne 22500
mp 22050 3721 22501
intro 22502
gen 22503
mp 2120 3721 22504
intro 22505
dne 22506
intro 22507
gen 22508
mp 21959 22014 22509
intro 22510
gen 22511
mp 2124 21920 22512
intro 22513
= 7 1921
imp 22515 89
all 22516
imp 22517 89
imp 2008 268
imp 269 268
= 380 486
imp 22521 89
all 22522
imp 22523 89
imp 22524 89
imp 552 22525
imp 22526 89
imp 22527 89
imp 13750 22528
imp 22529 89
imp 22530 89
all 22531
imp 22532 89
imp 301 22533
imp 2004 22534
imp 22535 89
imp 22520 22536
imp 22537 89
imp 22538 89
imp 22519 22539
imp 22540 89
imp 2059 22541
imp 204 22542
imp 1208 22543
imp 301 22544
imp 2004 22545
imp 2248 269
= 358 1088
imp 22548 89
all 22549
imp 22550 89
imp 22551 89
imp 614 22552
imp 22553 89
imp 22554 89
imp 19388 22555
imp 22556 89
imp 22557 89
all 22558
imp 22559 89
imp 274 22560
imp 2243 22561
imp 22562 89
imp 270 22563
imp 22564 89
imp 22565 89
imp 22547 22566
imp 22567 89
imp 22524 22568
imp 552 22569
imp 1280 22570
imp 274 22571
imp 2243 22572
all 22573
= 358 970
imp 22575 89
all 22576
imp 22577 89
imp 22578 89
imp 614 22579
imp 22580 89
imp 22581 89
imp 13730 22582
imp 22583 89
imp 22584 89
all 22585
imp 22586 89
imp 274 22587
imp 19334 22588
imp 22589 89
imp 270 22590
imp 22591 89
imp 22592 89
imp 22260 22593
imp 22594 89
imp 21749 22595
imp 552 22596
imp 13792 22597
imp 274 22598
imp 19334 22599
all 22600
all 22601
spec 2052 17 3721
spec 22602 1 22603
spec 22574 5 22604
spec 22546 1 22605
mp 1949 22606 3721
imp 1208 223
imp 1280 223
all 22609
spec 1388 17 3721
spec 19985 17 19990
mp 1695 22612 19992
mp 1949 22613 3721
mp 274 22611 22614
spec 22610 5 22615
spec 22608 1 22616
mp 1000 22617 3721
mp 223 22607 22618
mp 1000 22619 3721
spec 92 1 3721
mp 92 22620 22621
+ 453 1
= 22623 1921
imp 22624 89
all 22625
imp 22626 89
= 7 453
imp 22628 89
all 22629
imp 22630 89
= 169 17096
imp 22632 89
all 22633
imp 22634 89
= 17097 5
imp 22636 89
all 22637
imp 22638 89
imp 22639 186
imp 22635 22640
s 55
spec 16840 22642 16841
spec 22641 13491 22643
= 193 22642
imp 13094 186
spec 110 193 3721
spec 22646 22642 22647
= 1 453
= 453 1
= 453 193
refl 22642
law 22652
subst 22651 55 1 12766 22653
subst 22650 193 3861 13114 22654
subst 22650 3861 219 13096 22655
subst 22649 22642 219 22656 22653
subst 13094 219 22642 22657 13115
mp 22645 22648 22658
mp 22631 22644 22659
= 1070 1921
imp 22661 89
all 22662
imp 22663 89
= 22623 148
imp 22665 89
all 22666
imp 22667 89
= 17097 146
imp 22669 89
all 22670
imp 22671 89
imp 20070 22639
imp 22672 22673
+ 17039 1
= 22675 17
imp 22676 89
all 22677
imp 22678 89
= 22675 5
imp 22680 89
all 22681
imp 22682 89
imp 108 22683
imp 22679 22684
all 22685
spec 125 22642 3721
spec 22686 70 22687
spec 22674 13491 22688
= 17097 395
imp 22690 89
all 22691
imp 22692 89
imp 108 22693
imp 301 22694
imp 2004 22695
= 17097 19124
imp 22697 89
all 22698
imp 22699 89
imp 108 22700
imp 301 22701
imp 2243 22702
all 22703
spec 17114 17 17115
spec 22704 1 22705
spec 22696 1 22706
mp 1949 22707 3721
mp 223 22708 22618
mp 92 22709 22621
mp 22668 22689 22710
= 70 13491
spec 21590 13491 21591
spec 13389 1 13390
mp 22712 22713 22714
mp 22664 22711 22715
mp 22627 22660 22716
mp 22518 22622 22717
intro 22718
intro 22719
gen 22720
gen 22721
gen 22722
mp 2081 22514 22723
intro 22724
imp 12964 2085
imp 2243 22726
spec 21875 112 21876
spec 22727 51 22728
mp 2004 22729 3721
mp 2008 22730 3721
mp 2412 21870 22731
intro 22732
dne 22733
intro 22734
mp 2009 3721 22735
= 113 0
imp 22737 89
all 22738
imp 22739 89
imp 848 223
imp 610 22741
spec 19988 17 19989
spec 22742 0 22743
mp 274 22744 3721
imp 1766 848
spec 110 17 3721
spec 22746 0 22747
mp 268 22748 3721
mp 22740 22745 22749
mp 2134 21897 22750
intro 22751
dne 22752
intro 22753
mp 270 3721 22754
spec 2034 1 3721
mp 552 3721 3721
mp 1973 22757 3721
intro 22758
mp 1976 22487 22759
intro 22760
mp 1979 22756 22761
intro 22762
intro 22763
intro 22764
mp 2038 22755 22765
intro 22766
mp 2041 22736 22767
intro 22768
intro 22769
intro 22770
intro 22771
intro 22772
intro 22773
gen 22774
gen 22775
gen 22776
gen 22777
mp 2053 22725 22778
intro 22779
mp 186 3721 20226
intro 22781
dne 22782
intro 22783
gen 22784
gen 22785
mp 2000 22780 22786
intro 22787
mp 1987 3721 3721
intro 22789
intro 22790
mp 1989 3721 22791
intro 22792
dne 22793
mp 1984 3721 3721
intro 22795
intro 22796
mp 1986 22794 22797
intro 22798
dne 22799
mp 1949 22800 3721
mp 301 22801 3721
intro 22802
intro 22803
intro 22804
gen 22805
gen 22806
gen 22807
mp 1996 22788 22808
intro 22809
imp 1106 509
imp 22811 89
imp 22812 89
imp 466 22813
imp 22814 89
imp 22815 89
all 22816
imp 22817 89
imp 22818 89
all 22819
imp 22820 89
= 7 3800
imp 22822 89
all 22823
imp 22824 89
imp 22825 89
imp 223 22826
imp 22827 89
imp 22828 89
imp 22821 22829
imp 22830 89
spec 1932 51 3721
spec 520 5 3721
mp 22821 3721 22833
mp 223 3721 3721
refl 452
law 22836
subst 3884 452 5 16374 22837
subst 186 5 452 22838 3721
mp 22825 22835 22839
intro 22840
mp 22828 22834 22841
intro 22842
mp 22831 22832 22843
intro 22844
intro 22845
intro 22846
mp 1936 21869 22847
intro 22848
mp 1939 21868 22849
intro 22850
intro 22851
gen 22852
gen 22853
mp 1945 22810 22854
intro 22855
imp 1864 1103
all 22857
all 22858
imp 22859 1883
imp 22860 89
imp 22861 89
imp 466 22862
imp 22863 89
imp 22864 89
all 22865
imp 22866 89
imp 22867 89
all 22868
imp 22869 89
s 13277
+ 22871 1
= 22872 1869
imp 22873 89
all 22874
imp 22875 89
+ 1874 13277
= 17 22877
imp 22878 89
all 22879
imp 22880 89
imp 22881 89
imp 22876 22882
imp 22883 89
imp 22884 89
imp 22859 22885
imp 22886 89
imp 22887 89
imp 466 22888
imp 22889 89
imp 22890 89
all 22891
imp 22892 89
imp 22893 89
all 22894
imp 22895 89
imp 1130 22896
spec 1042 1 3721
spec 1041 0 22898
spec 22897 51 22899
spec 520 1 3721
mp 520 22900 22901
subst 22870 55 1 12766 22902
gen 22903
mp 1895 22856 22904
intro 22905
+ 2856 1390
= 169 22907
imp 22908 89
all 22909
imp 22910 89
imp 22911 1410
all 22912
all 22913
+ 2789 1416
s 22915
* 22916 5
s 22917
= 380 22918
imp 22919 89
all 22920
imp 22921 89
* 1 22918
+ 22923 112
= 17 22924
imp 22925 89
all 22926
imp 22927 89
imp 22928 89
imp 22922 22929
imp 22930 89
imp 22931 89
imp 22914 22932
imp 22933 89
imp 22934 89
imp 466 22935
imp 22936 89
imp 22937 89
all 22938
imp 22939 89
imp 22940 89
all 22941
imp 22942 89
imp 22943 89
all 22944
+ 1416 750
spec 8223 22946 8224
= 254 1639
imp 22948 89
imp 253 22949
imp 22950 89
imp 22951 89
all 22952
imp 22953 89
imp 301 22954
imp 22955 89
imp 297 22956
imp 22957 89
imp 22958 89
all 22959
imp 8238 89
spec 309 1648 3721
spec 22961 1 22962
+ 3403 1639
= 169 22964
imp 22965 89
all 22966
imp 22967 89
imp 22968 1410
all 22969
all 22970
+ 2852 1648
s 22972
* 22973 5
s 22974
= 380 22975
imp 22976 89
all 22977
imp 22978 89
* 1 22975
+ 22980 112
= 17 22981
imp 22982 89
all 22983
imp 22984 89
imp 22985 89
imp 22979 22986
imp 22987 89
imp 22988 89
imp 22971 22989
imp 22990 89
imp 22991 89
imp 466 22992
imp 22993 89
imp 22994 89
all 22995
imp 22996 89
imp 22997 89
all 22998
imp 22999 89
imp 23000 89
all 23001
spec 8223 1649 8224
= 254 2861
imp 23004 89
imp 253 23005
imp 23006 89
imp 23007 89
all 23008
imp 23009 89
imp 301 23010
imp 23011 89
imp 297 23012
imp 23013 89
imp 23014 89
all 23015
imp 23016 89
spec 309 1639 3721
spec 23017 1 23018
= 750 5
imp 1689 23020
= 6130 450
imp 23022 89
all 23023
imp 23024 89
+ 1700 757
= 23026 17
imp 23027 89
all 23028
imp 23029 89
imp 23030 89
imp 23025 23031
imp 23032 89
imp 1695 23033
imp 23034 89
imp 23021 23035
imp 23036 89
= 757 17
imp 1689 23038
= 8339 112
imp 23040 89
all 23041
imp 23042 89
imp 23043 89
imp 8338 23044
imp 23045 89
imp 1695 23046
imp 23047 89
imp 23039 23048
imp 23049 89
= 757 1
imp 12080 23051
imp 23050 23052
spec 12085 750 12115
spec 23053 1 23054
imp 1689 23051
= 8339 5
imp 23057 89
all 23058
imp 23059 89
imp 23060 89
imp 8338 23061
imp 23062 89
imp 1695 23063
imp 23064 89
imp 23056 23065
imp 23066 89
= 280 2861
imp 23068 89
imp 278 23069
imp 23070 89
imp 23071 89
all 23072
imp 23073 89
imp 274 23074
imp 23075 89
imp 270 23076
imp 23077 89
+ 5991 2852
= 169 23079
imp 23080 89
all 23081
imp 23082 89
imp 23083 1410
all 23084
all 23085
s 22964
* 23087 5
s 23088
= 1589 23089
imp 23090 89
all 23091
imp 23092 89
* 1 23089
+ 23094 359
= 17 23095
imp 23096 89
all 23097
imp 23098 89
imp 23099 89
imp 23093 23100
imp 23101 89
imp 23102 89
imp 23086 23103
imp 23104 89
imp 23105 89
imp 466 23106
imp 23107 89
imp 23108 89
all 23109
imp 23110 89
imp 23111 89
all 23112
imp 23113 89
= 5118 2789
imp 23115 89
imp 5088 23116
imp 23117 89
imp 23118 89
all 23119
imp 23120 89
imp 5084 23121
imp 23122 89
imp 5116 23123
imp 23124 89
= 5051 5523
imp 23126 89
all 23127
imp 23128 89
+ 5528 1469
= 17 23130
imp 23131 89
all 23132
imp 23133 89
imp 23134 89
imp 23129 23135
imp 23136 89
imp 23137 89
imp 5519 23138
imp 23139 89
imp 23140 89
imp 466 23141
imp 23142 89
imp 23143 89
all 23144
imp 23145 89
imp 23146 89
all 23147
imp 23148 89
imp 6896 5829
* 2856 2789
+ 23151 1
= 23152 2861
imp 23153 89
imp 10357 23154
imp 23155 89
imp 23156 89
all 23157
imp 23158 89
imp 10353 23159
imp 23160 89
imp 23150 23161
imp 23162 89
= 10324 8712
imp 23164 89
all 23165
imp 23166 89
+ 8717 2861
= 17 23168
imp 23169 89
all 23170
imp 23171 89
imp 23172 89
imp 23167 23173
imp 23174 89
imp 23175 89
imp 8710 23176
imp 23177 89
imp 23178 89
imp 466 23179
imp 23180 89
imp 23181 89
all 23182
imp 23183 89
imp 23184 89
all 23185
imp 23186 89
= 10457 8830
imp 23188 89
all 23189
imp 23190 89
+ 8835 3403
= 17 23192
imp 23193 89
all 23194
imp 23195 89
imp 23196 89
imp 23191 23197
imp 23198 89
imp 23199 89
imp 8828 23200
imp 23201 89
imp 23202 89
imp 466 23203
imp 23204 89
imp 23205 89
all 23206
imp 23207 89
imp 23208 89
all 23209
imp 23210 89
imp 7009 6738
* 2852 1639
+ 23213 1
= 23214 3403
imp 23215 89
imp 10490 23216
imp 23217 89
imp 23218 89
all 23219
imp 23220 89
imp 10486 23221
imp 23222 89
imp 23212 23223
imp 23224 89
= 5206 5671
imp 23226 89
all 23227
imp 23228 89
+ 5676 1390
= 17 23230
imp 23231 89
all 23232
imp 23233 89
imp 23234 89
imp 23229 23235
imp 23236 89
imp 23237 89
imp 5667 23238
imp 23239 89
imp 23240 89
imp 466 23241
imp 23242 89
imp 23243 89
all 23244
imp 23245 89
imp 23246 89
all 23247
imp 23248 89
= 5273 1639
imp 23250 89
imp 5243 23251
imp 23252 89
imp 23253 89
all 23254
imp 23255 89
imp 5239 23256
imp 23257 89
imp 5271 23258
imp 23259 89
+ 6063 2861
= 169 23261
imp 23262 89
all 23263
imp 23264 89
imp 23265 1410
all 23266
all 23267
+ 5885 2856
s 23269
* 23270 5
s 23271
= 1477 23272
imp 23273 89
all 23274
imp 23275 89
* 1 23272
+ 23277 750
= 17 23278
imp 23279 89
all 23280
imp 23281 89
imp 23282 89
imp 23276 23283
imp 23284 89
imp 23285 89
imp 23268 23286
imp 23287 89
imp 23288 89
imp 466 23289
imp 23290 89
imp 23291 89
all 23292
imp 23293 89
imp 23294 89
all 23295
imp 23296 89
= 396 3403
imp 23298 89
imp 394 23299
imp 23300 89
imp 23301 89
all 23302
imp 23303 89
imp 610 23304
imp 23305 89
imp 8270 23306
imp 23307 89
imp 23308 8513
imp 23297 23309
imp 23260 23310
imp 23249 23311
imp 23225 23312
imp 23211 23313
= 10592 8944
imp 23315 89
all 23316
imp 23317 89
+ 8949 5885
= 17 23319
imp 23320 89
all 23321
imp 23322 89
imp 23323 89
imp 23318 23324
imp 23325 89
imp 23326 89
imp 8942 23327
imp 23328 89
imp 23329 89
imp 466 23330
imp 23331 89
imp 23332 89
all 23333
imp 23334 89
imp 23335 89
all 23336
imp 23337 89
imp 7099 6896
* 2861 2856
+ 23340 1
= 23341 5885
imp 23342 89
imp 10625 23343
imp 23344 89
imp 23345 89
all 23346
imp 23347 89
imp 10621 23348
imp 23349 89
imp 23339 23350
imp 23351 89
= 5366 5803
imp 23353 89
all 23354
imp 23355 89
+ 5808 1648
= 17 23357
imp 23358 89
all 23359
imp 23360 89
imp 23361 89
imp 23356 23362
imp 23363 89
imp 23364 89
imp 5799 23365
imp 23366 89
imp 23367 89
imp 466 23368
imp 23369 89
imp 23370 89
all 23371
imp 23372 89
imp 23373 89
all 23374
imp 23375 89
= 5433 2856
imp 23377 89
imp 5403 23378
imp 23379 89
imp 23380 89
all 23381
imp 23382 89
imp 5399 23383
imp 23384 89
imp 5431 23385
imp 23386 89
+ 6813 3403
= 169 23388
imp 23389 89
all 23390
imp 23391 89
imp 23392 1410
all 23393
all 23394
s 23079
* 23396 5
s 23397
= 358 23398
imp 23399 89
all 23400
imp 23401 89
* 1 23398
+ 23403 127
= 17 23404
imp 23405 89
all 23406
imp 23407 89
imp 23408 89
imp 23402 23409
imp 23410 89
imp 23411 89
imp 23395 23412
imp 23413 89
imp 23414 89
imp 466 23415
imp 23416 89
imp 23417 89
all 23418
imp 23419 89
imp 23420 89
all 23421
imp 23422 89
= 254 5885
imp 23424 89
imp 253 23425
imp 23426 89
imp 23427 89
all 23428
imp 23429 89
imp 301 23430
imp 23431 89
imp 297 23432
imp 23433 89
imp 23434 8627
imp 23423 23435
imp 23387 23436
imp 23376 23437
imp 23352 23438
imp 23338 23439
all 23440
= 10718 9047
imp 23442 89
all 23443
imp 23444 89
+ 9052 5991
= 17 23446
imp 23447 89
all 23448
imp 23449 89
imp 23450 89
imp 23445 23451
imp 23452 89
imp 23453 89
imp 9045 23454
imp 23455 89
imp 23456 89
imp 466 23457
imp 23458 89
imp 23459 89
all 23460
imp 23461 89
imp 23462 89
all 23463
imp 23464 89
imp 7182 7009
* 3403 2852
+ 23467 1
= 23468 5991
imp 23469 89
imp 10751 23470
imp 23471 89
imp 23472 89
all 23473
imp 23474 89
imp 10747 23475
imp 23476 89
imp 23466 23477
imp 23478 89
= 5520 5937
imp 23480 89
all 23481
imp 23482 89
+ 5942 2789
= 17 23484
imp 23485 89
all 23486
imp 23487 89
imp 23488 89
imp 23483 23489
imp 23490 89
imp 23491 89
imp 5934 23492
imp 23493 89
imp 23494 89
imp 466 23495
imp 23496 89
imp 23497 89
all 23498
imp 23499 89
imp 23500 89
all 23501
imp 23502 89
imp 5549 268
* 1390 112
+ 23505 1
= 23506 2852
imp 23507 89
imp 5558 23508
imp 23509 89
imp 23510 89
all 23511
imp 23512 89
imp 5554 23513
imp 23514 89
imp 23504 23515
imp 23516 89
+ 6938 5885
= 169 23518
imp 23519 89
all 23520
imp 23521 89
imp 23522 1410
all 23523
all 23524
s 23261
* 23526 5
s 23527
= 358 23528
imp 23529 89
all 23530
imp 23531 89
* 1 23528
+ 23533 127
= 17 23534
imp 23535 89
all 23536
imp 23537 89
imp 23538 89
imp 23532 23539
imp 23540 89
imp 23541 89
imp 23525 23542
imp 23543 89
imp 23544 89
imp 466 23545
imp 23546 89
imp 23547 89
all 23548
imp 23549 89
imp 23550 89
all 23551
imp 23552 89
= 254 5991
imp 23554 89
imp 253 23555
imp 23556 89
imp 23557 89
all 23558
imp 23559 89
imp 301 23560
imp 23561 89
imp 297 23562
imp 23563 89
imp 23564 402
imp 23553 23565
imp 23517 23566
imp 23503 23567
imp 23479 23568
imp 23465 23569
all 23570
all 23571
+ 8758 1
= 23573 9160
imp 23574 89
all 23575
imp 23576 89
+ 9165 6063
= 17 23578
imp 23579 89
all 23580
imp 23581 89
imp 23582 89
imp 23577 23583
imp 23584 89
imp 23585 89
imp 9158 23586
imp 23587 89
imp 23588 89
imp 466 23589
imp 23590 89
imp 23591 89
all 23592
imp 23593 89
imp 23594 89
all 23595
imp 23596 89
imp 7256 7099
= 219 5885
imp 23599 89
all 23600
imp 23601 89
= 7 5991
imp 23603 89
all 23604
imp 23605 89
* 5885 2861
+ 23607 1
= 23608 6063
imp 23609 89
imp 23606 23610
imp 23611 89
imp 23612 89
all 23613
imp 23614 89
imp 23602 23615
imp 23616 89
imp 23598 23617
imp 23618 89
= 1477 8712
imp 23620 89
all 23621
imp 23622 89
+ 8717 750
= 17 23624
imp 23625 89
all 23626
imp 23627 89
imp 23628 89
imp 23623 23629
imp 23630 89
imp 23631 89
imp 8710 23632
imp 23633 89
imp 23634 89
imp 466 23635
imp 23636 89
imp 23637 89
all 23638
imp 23639 89
imp 23640 89
all 23641
imp 23642 89
= 1507 2861
imp 23644 89
imp 394 23645
imp 23646 89
imp 23647 89
all 23648
imp 23649 89
imp 610 23650
imp 23651 89
imp 1506 23652
imp 23653 89
+ 7041 5991
= 169 23655
imp 23656 89
all 23657
imp 23658 89
imp 23659 1410
all 23660
all 23661
s 23388
* 23663 5
s 23664
= 358 23665
imp 23666 89
all 23667
imp 23668 89
* 1 23665
+ 23670 127
= 17 23671
imp 23672 89
all 23673
imp 23674 89
imp 23675 89
imp 23669 23676
imp 23677 89
imp 23678 89
imp 23662 23679
imp 23680 89
imp 23681 89
imp 466 23682
imp 23683 89
imp 23684 89
all 23685
imp 23686 89
imp 23687 89
all 23688
imp 23689 89
imp 11428 402
imp 23690 23691
imp 23654 23692
imp 23643 23693
imp 23619 23694
imp 23597 23695
all 23696
all 23697
all 23698
+ 8875 1
= 23700 9241
imp 23701 89
all 23702
imp 23703 89
+ 9246 6813
= 17 23705
imp 23706 89
all 23707
imp 23708 89
imp 23709 89
imp 23704 23710
imp 23711 89
imp 23712 89
imp 9239 23713
imp 23714 89
imp 23715 89
imp 466 23716
imp 23717 89
imp 23718 89
all 23719
imp 23720 89
imp 23721 89
all 23722
imp 23723 89
imp 7318 1446
= 219 5991
imp 23726 89
all 23727
imp 23728 89
= 7 6063
imp 23730 89
all 23731
imp 23732 89
* 5991 359
+ 23734 1
= 23735 6813
imp 23736 89
imp 23733 23737
imp 23738 89
imp 23739 89
all 23740
imp 23741 89
imp 23729 23742
imp 23743 89
imp 23725 23744
imp 23745 89
= 1477 8830
imp 23747 89
all 23748
imp 23749 89
+ 8835 750
= 17 23751
imp 23752 89
all 23753
imp 23754 89
imp 23755 89
imp 23750 23756
imp 23757 89
imp 23758 89
imp 8828 23759
imp 23760 89
imp 23761 89
imp 466 23762
imp 23763 89
imp 23764 89
all 23765
imp 23766 89
imp 23767 89
all 23768
imp 23769 89
+ 7128 6063
= 169 23771
imp 23772 89
all 23773
imp 23774 89
imp 23775 1410
all 23776
all 23777
s 23518
* 23779 5
s 23780
= 358 23781
imp 23782 89
all 23783
imp 23784 89
* 1 23781
+ 23786 127
= 17 23787
imp 23788 89
all 23789
imp 23790 89
imp 23791 89
imp 23785 23792
imp 23793 89
imp 23794 89
imp 23778 23795
imp 23796 89
imp 23797 89
imp 466 23798
imp 23799 89
imp 23800 89
all 23801
imp 23802 89
imp 23803 89
all 23804
imp 23805 89
imp 11295 402
imp 23806 23807
imp 1518 23808
imp 23770 23809
imp 23746 23810
imp 23724 23811
all 23812
all 23813
all 23814
all 23815
= 169 7208
imp 23817 89
all 23818
imp 23819 89
imp 23820 1410
all 23821
all 23822
* 9104 5
s 23824
= 1415 23825
imp 23826 89
all 23827
imp 23828 89
* 1 23825
+ 23830 902
= 17 23831
imp 23832 89
all 23833
imp 23834 89
imp 23835 89
imp 23829 23836
imp 23837 89
imp 23838 89
imp 23823 23839
imp 23840 89
imp 23841 89
imp 466 23842
imp 23843 89
imp 23844 89
all 23845
imp 23846 89
imp 23847 89
all 23848
imp 23849 89
= 1457 6938
imp 23851 89
imp 1455 23852
imp 23853 89
imp 23854 89
all 23855
imp 23856 89
imp 1451 23857
imp 23858 89
imp 1447 23859
imp 23860 89
= 1477 8944
imp 23862 89
all 23863
imp 23864 89
+ 8949 750
= 17 23866
imp 23867 89
all 23868
imp 23869 89
imp 23870 89
imp 23865 23871
imp 23872 89
imp 23873 89
imp 8942 23874
imp 23875 89
imp 23876 89
imp 466 23877
imp 23878 89
imp 23879 89
all 23880
imp 23881 89
imp 23882 89
all 23883
imp 23884 89
+ 7208 6813
= 169 23886
imp 23887 89
all 23888
imp 23889 89
imp 23890 1410
all 23891
all 23892
s 23655
* 23894 5
s 23895
= 358 23896
imp 23897 89
all 23898
imp 23899 89
* 1 23896
+ 23901 127
= 17 23902
imp 23903 89
all 23904
imp 23905 89
imp 23906 89
imp 23900 23907
imp 23908 89
imp 23909 89
imp 23893 23910
imp 23911 89
imp 23912 89
imp 466 23913
imp 23914 89
imp 23915 89
all 23916
imp 23917 89
imp 23918 89
all 23919
imp 23920 89
imp 11321 402
imp 23921 23922
imp 1518 23923
imp 23885 23924
imp 23861 23925
imp 23850 23926
all 23927
all 23928
all 23929
all 23930
all 23931
= 169 7277
imp 23933 89
all 23934
imp 23935 89
imp 23936 1410
all 23937
all 23938
* 9197 5
s 23940
= 1415 23941
imp 23942 89
all 23943
imp 23944 89
* 1 23941
+ 23946 902
= 17 23947
imp 23948 89
all 23949
imp 23950 89
imp 23951 89
imp 23945 23952
imp 23953 89
imp 23954 89
imp 23939 23955
imp 23956 89
imp 23957 89
imp 466 23958
imp 23959 89
imp 23960 89
all 23961
imp 23962 89
imp 23963 89
all 23964
imp 23965 89
= 1457 7041
imp 23967 89
imp 1455 23968
imp 23969 89
imp 23970 89
all 23971
imp 23972 89
imp 1451 23973
imp 23974 89
imp 1447 23975
imp 23976 89
+ 7277 1469
= 169 23978
imp 23979 89
all 23980
imp 23981 89
imp 23982 1410
all 23983
all 23984
+ 7128 935
s 23986
* 23987 5
s 23988
= 358 23989
imp 23990 89
all 23991
imp 23992 89
* 1 23989
+ 23994 127
= 17 23995
imp 23996 89
all 23997
imp 23998 89
imp 23999 89
imp 23993 24000
imp 24001 89
imp 24002 89
imp 23985 24003
imp 24004 89
imp 24005 89
imp 466 24006
imp 24007 89
imp 24008 89
all 24009
imp 24010 89
imp 24011 89
all 24012
imp 24013 89
= 254 7041
imp 24015 89
imp 253 24016
imp 24017 89
imp 24018 89
all 24019
imp 24020 89
imp 301 24021
imp 24022 89
imp 297 24023
imp 24024 89
imp 24025 402
imp 24014 24026
imp 1518 24027
imp 1505 24028
imp 23977 24029
imp 23966 24030
all 24031
all 24032
all 24033
all 24034
all 24035
all 24036
= 1457 7128
imp 24038 89
imp 1455 24039
imp 24040 89
imp 24041 89
all 24042
imp 24043 89
imp 1451 24044
imp 24045 89
imp 1447 24046
imp 24047 89
= 254 7128
imp 24049 89
imp 253 24050
imp 24051 89
imp 24052 89
all 24053
imp 24054 89
imp 301 24055
imp 24056 89
imp 297 24057
imp 24058 89
imp 24059 402
imp 1555 24060
imp 1518 24061
imp 1505 24062
imp 24048 24063
imp 1444 24064
all 24065
all 24066
all 24067
all 24068
all 24069
all 24070
all 24071
spec 1580 2852 3721
spec 24072 2856 24073
spec 24037 1390 24074
spec 23932 1639 24075
spec 23816 1648 24076
spec 23699 902 24077
spec 23572 757 24078
spec 23441 17 24079
spec 23314 5 24080
mp 23187 24081 3721
mp 23163 24082 3721
mp 23149 24083 3721
mp 23125 24084 3721
mp 23114 24085 3721
mp 23078 24086 3721
subst 23067 757 5 24087 3721
mp 23037 23055 24088
mp 1765 24089 3721
refl 750
law 24091
subst 2560 750 1 24090 24092
= 1457 3403
imp 24094 89
imp 1455 24095
imp 24096 89
imp 24097 89
all 24098
imp 24099 89
imp 1451 24100
imp 24101 89
imp 1447 24102
imp 24103 89
= 1415 23089
imp 24105 89
all 24106
imp 24107 89
+ 23094 902
= 17 24109
imp 24110 89
all 24111
imp 24112 89
imp 24113 89
imp 24108 24114
imp 24115 89
imp 24116 89
imp 23086 24117
imp 24118 89
imp 24119 89
imp 466 24120
imp 24121 89
imp 24122 89
all 24123
imp 24124 89
imp 24125 89
all 24126
imp 24127 89
= 2738 23272
imp 24129 89
all 24130
imp 24131 89
+ 23277 935
= 17 24133
imp 24134 89
all 24135
imp 24136 89
imp 24137 89
imp 24132 24138
imp 24139 89
imp 24140 89
imp 23268 24141
imp 24142 89
imp 24143 89
imp 466 24144
imp 24145 89
imp 24146 89
all 24147
imp 24148 89
imp 24149 89
all 24150
imp 24151 89
= 1507 3403
imp 24153 89
imp 394 24154
imp 24155 89
imp 24156 89
all 24157
imp 24158 89
imp 610 24159
imp 24160 89
imp 1506 24161
imp 24162 89
imp 24163 12081
imp 23297 24164
imp 5302 24165
imp 6795 24166
imp 24152 24167
= 5019 23398
imp 24169 89
all 24170
imp 24171 89
+ 23403 1416
= 17 24173
imp 24174 89
all 24175
imp 24176 89
imp 24177 89
imp 24172 24178
imp 24179 89
imp 24180 89
imp 23395 24181
imp 24182 89
imp 24183 89
imp 466 24184
imp 24185 89
imp 24186 89
all 24187
imp 24188 89
imp 24189 89
all 24190
imp 24191 89
= 4980 5991
imp 24193 89
imp 4978 24194
imp 24195 89
imp 24196 89
all 24197
imp 24198 89
imp 4974 24199
imp 24200 89
imp 4970 24201
imp 24202 89
= 6130 23398
imp 24204 89
all 24205
imp 24206 89
+ 23403 757
= 17 24208
imp 24209 89
all 24210
imp 24211 89
imp 24212 89
imp 24207 24213
imp 24214 89
imp 24215 89
imp 23395 24216
imp 24217 89
imp 24218 89
imp 466 24219
imp 24220 89
imp 24221 89
all 24222
imp 24223 89
imp 24224 89
all 24225
imp 24226 89
= 18616 5885
imp 24228 89
imp 18029 24229
imp 24230 89
imp 24231 89
all 24232
imp 24233 89
imp 2230 24234
imp 24235 89
imp 18614 24236
imp 24237 89
imp 1765 6203
imp 24238 24239
imp 24227 24240
imp 4955 24241
imp 24203 24242
imp 24192 24243
all 24244
= 5051 23528
imp 24246 89
all 24247
imp 24248 89
+ 23533 1469
= 17 24250
imp 24251 89
all 24252
imp 24253 89
imp 24254 89
imp 24249 24255
imp 24256 89
imp 24257 89
imp 23525 24258
imp 24259 89
imp 24260 89
imp 466 24261
imp 24262 89
imp 24263 89
all 24264
imp 24265 89
imp 24266 89
all 24267
imp 24268 89
= 5118 6063
imp 24270 89
imp 5088 24271
imp 24272 89
imp 24273 89
all 24274
imp 24275 89
imp 5084 24276
imp 24277 89
imp 5116 24278
imp 24279 89
= 750 757
imp 1689 24281
= 23026 902
imp 24283 89
all 24284
imp 24285 89
imp 24286 89
imp 23025 24287
imp 24288 89
imp 1695 24289
imp 24290 89
imp 24282 24291
imp 24292 89
= 1589 23528
imp 24294 89
all 24295
imp 24296 89
+ 23533 359
= 17 24298
imp 24299 89
all 24300
imp 24301 89
imp 24302 89
imp 24297 24303
imp 24304 89
imp 24305 89
imp 23525 24306
imp 24307 89
imp 24308 89
imp 466 24309
imp 24310 89
imp 24311 89
all 24312
imp 24313 89
imp 24314 89
all 24315
imp 24316 89
= 280 5991
imp 24318 89
imp 278 24319
imp 24320 89
imp 24321 89
all 24322
imp 24323 89
imp 274 24324
imp 24325 89
imp 270 24326
imp 24327 89
imp 1765 4892
imp 24328 24329
imp 24317 24330
imp 24293 24331
imp 24280 24332
imp 24269 24333
all 24334
all 24335
= 5206 23665
imp 24337 89
all 24338
imp 24339 89
+ 23670 1390
= 17 24341
imp 24342 89
all 24343
imp 24344 89
imp 24345 89
imp 24340 24346
imp 24347 89
imp 24348 89
imp 23662 24349
imp 24350 89
imp 24351 89
imp 466 24352
imp 24353 89
imp 24354 89
all 24355
imp 24356 89
imp 24357 89
all 24358
imp 24359 89
= 5273 6813
imp 24361 89
imp 5243 24362
imp 24363 89
imp 24364 89
all 24365
imp 24366 89
imp 5239 24367
imp 24368 89
imp 5271 24369
imp 24370 89
= 112 902
imp 1689 24372
= 1701 935
imp 24374 89
all 24375
imp 24376 89
imp 24377 89
imp 1699 24378
imp 24379 89
imp 1695 24380
imp 24381 89
imp 24373 24382
imp 24383 89
= 1589 23665
imp 24385 89
all 24386
imp 24387 89
+ 23670 359
= 17 24389
imp 24390 89
all 24391
imp 24392 89
imp 24393 89
imp 24388 24394
imp 24395 89
imp 24396 89
imp 23662 24397
imp 24398 89
imp 24399 89
imp 466 24400
imp 24401 89
imp 24402 89
all 24403
imp 24404 89
imp 24405 89
all 24406
imp 24407 89
imp 8748 1767
imp 24408 24409
imp 24384 24410
imp 24371 24411
imp 24360 24412
all 24413
all 24414
all 24415
= 5366 23781
imp 24417 89
all 24418
imp 24419 89
+ 23786 1648
= 17 24421
imp 24422 89
all 24423
imp 24424 89
imp 24425 89
imp 24420 24426
imp 24427 89
imp 24428 89
imp 23778 24429
imp 24430 89
imp 24431 89
imp 466 24432
imp 24433 89
imp 24434 89
all 24435
imp 24436 89
imp 24437 89
all 24438
imp 24439 89
= 5419 6938
imp 24441 89
imp 5403 24442
imp 24443 89
imp 24444 89
all 24445
imp 24446 89
imp 5399 24447
imp 24448 89
imp 5417 24449
imp 24450 89
= 1589 23781
imp 24452 89
all 24453
imp 24454 89
+ 23786 359
= 17 24456
imp 24457 89
all 24458
imp 24459 89
imp 24460 89
imp 24455 24461
imp 24462 89
imp 24463 89
imp 23778 24464
imp 24465 89
imp 24466 89
imp 466 24467
imp 24468 89
imp 24469 89
all 24470
imp 24471 89
imp 24472 89
all 24473
imp 24474 89
imp 24475 8867
imp 1712 24476
imp 24451 24477
imp 24440 24478
all 24479
all 24480
all 24481
all 24482
= 1415 23896
imp 24484 89
all 24485
imp 24486 89
+ 23901 902
= 17 24488
imp 24489 89
all 24490
imp 24491 89
imp 24492 89
imp 24487 24493
imp 24494 89
imp 24495 89
imp 23893 24496
imp 24497 89
imp 24498 89
imp 466 24499
imp 24500 89
imp 24501 89
all 24502
imp 24503 89
imp 24504 89
all 24505
imp 24506 89
= 1589 23896
imp 24508 89
all 24509
imp 24510 89
+ 23901 359
= 17 24512
imp 24513 89
all 24514
imp 24515 89
imp 24516 89
imp 24511 24517
imp 24518 89
imp 24519 89
imp 23893 24520
imp 24521 89
imp 24522 89
imp 466 24523
imp 24524 89
imp 24525 89
all 24526
imp 24527 89
imp 24528 89
all 24529
imp 24530 89
imp 24531 8981
imp 1712 24532
imp 23977 24533
imp 24507 24534
all 24535
all 24536
all 24537
all 24538
all 24539
= 1415 23989
imp 24541 89
all 24542
imp 24543 89
+ 23994 902
= 17 24545
imp 24546 89
all 24547
imp 24548 89
imp 24549 89
imp 24544 24550
imp 24551 89
imp 24552 89
imp 23985 24553
imp 24554 89
imp 24555 89
imp 466 24556
imp 24557 89
imp 24558 89
all 24559
imp 24560 89
imp 24561 89
all 24562
imp 24563 89
= 1589 23989
imp 24565 89
all 24566
imp 24567 89
+ 23994 359
= 17 24569
imp 24570 89
all 24571
imp 24572 89
imp 24573 89
imp 24568 24574
imp 24575 89
imp 24576 89
imp 23985 24577
imp 24578 89
imp 24579 89
imp 466 24580
imp 24581 89
imp 24582 89
all 24583
imp 24584 89
imp 24585 89
all 24586
imp 24587 89
imp 24588 9084
imp 1712 24589
imp 24048 24590
imp 24564 24591
all 24592
all 24593
all 24594
all 24595
all 24596
all 24597
spec 24598 1390 3721
spec 24540 359 24599
spec 24483 127 24600
spec 24416 112 24601
spec 24336 17 24602
spec 24245 5 24603
spec 24168 1 24604
mp 24128 24605 3721
mp 24104 24606 3721
mp 1712 24607 3721
mp 23114 24608 3721
mp 23078 24609 3721
mp 1765 24610 3721
subst 6398 1 750 24093 24611
= 935 127
imp 1689 24613
= 8577 359
imp 24615 89
all 24616
imp 24617 89
imp 24618 89
imp 8576 24619
imp 24620 89
imp 1695 24621
imp 24622 89
imp 24614 24623
imp 24624 89
= 1416 359
imp 1689 24626
= 8692 750
imp 24628 89
all 24629
imp 24630 89
imp 24631 89
imp 8691 24632
imp 24633 89
imp 1695 24634
imp 24635 89
imp 24627 24636
imp 24637 89
imp 11557 8749
imp 24638 24639
imp 11640 104
imp 10275 24641
all 24642
= 1051 902
imp 24644 89
all 24645
imp 24646 89
imp 24647 89
imp 952 24648
imp 24649 89
imp 274 24650
imp 24651 89
imp 2538 24652
imp 24653 89
imp 16944 104
imp 24654 24655
all 24656
all 24657
spec 1067 127 3721
spec 24658 450 24659
spec 24643 935 24660
spec 24640 112 24661
imp 1689 8749
= 8692 5
imp 24664 89
all 24665
imp 24666 89
imp 24667 89
imp 8691 24668
imp 24669 89
imp 1695 24670
imp 24671 89
imp 24663 24672
imp 24673 89
= 8558 1639
imp 24675 89
imp 5558 24676
imp 24677 89
imp 24678 89
all 24679
imp 24680 89
imp 5554 24681
imp 24682 89
imp 8556 24683
imp 24684 89
= 10387 3403
imp 24686 89
imp 10357 24687
imp 24688 89
imp 24689 89
all 24690
imp 24691 89
imp 10353 24692
imp 24693 89
imp 10385 24694
imp 24695 89
imp 7009 6896
* 2852 2856
+ 24698 1
= 24699 5885
imp 24700 89
imp 10490 24701
imp 24702 89
imp 24703 89
all 24704
imp 24705 89
imp 10486 24706
imp 24707 89
imp 24697 24708
imp 24709 89
= 8673 2856
imp 24711 89
imp 5706 24712
imp 24713 89
imp 24714 89
all 24715
imp 24716 89
imp 5702 24717
imp 24718 89
imp 8671 24719
imp 24720 89
= 4867 5885
imp 24722 89
imp 2772 24723
imp 24724 89
imp 24725 89
all 24726
imp 24727 89
imp 2768 24728
imp 24729 89
imp 4866 24730
imp 24731 89
imp 24732 8308
imp 24152 24733
imp 24721 24734
imp 5696 24735
imp 24710 24736
imp 23211 24737
imp 7099 7009
* 2861 2852
+ 24740 1
= 24741 5991
imp 24742 89
imp 10625 24743
imp 24744 89
imp 24745 89
all 24746
imp 24747 89
imp 10621 24748
imp 24749 89
imp 24739 24750
imp 24751 89
= 8796 2852
imp 24753 89
imp 5838 24754
imp 24755 89
imp 24756 89
all 24757
imp 24758 89
imp 5834 24759
imp 24760 89
imp 8794 24761
imp 24762 89
= 1390 1
imp 23564 24764
imp 23423 24765
imp 24763 24766
imp 5828 24767
imp 24752 24768
imp 23338 24769
all 24770
imp 7182 7099
* 3403 2861
+ 24773 1
= 24774 6063
imp 24775 89
imp 10751 24776
imp 24777 89
imp 24778 89
all 24779
imp 24780 89
imp 10747 24781
imp 24782 89
imp 24772 24783
imp 24784 89
= 8883 5937
imp 24786 89
all 24787
imp 24788 89
+ 5942 2852
= 17 24790
imp 24791 89
all 24792
imp 24793 89
imp 24794 89
imp 24789 24795
imp 24796 89
imp 24797 89
imp 5934 24798
imp 24799 89
imp 24800 89
imp 466 24801
imp 24802 89
imp 24803 89
all 24804
imp 24805 89
imp 24806 89
all 24807
imp 24808 89
imp 6738 268
* 1639 112
+ 24811 1
= 24812 2861
imp 24813 89
imp 8920 24814
imp 24815 89
imp 24816 89
all 24817
imp 24818 89
imp 8916 24819
imp 24820 89
imp 24810 24821
imp 24822 89
imp 23553 23691
imp 24823 24824
imp 24809 24825
imp 24785 24826
imp 23465 24827
all 24828
all 24829
imp 7256 7182
* 5885 3403
+ 24832 1
= 24833 6813
imp 24834 89
imp 23606 24835
imp 24836 89
imp 24837 89
all 24838
imp 24839 89
imp 23602 24840
imp 24841 89
imp 24831 24842
imp 24843 89
imp 23690 23807
imp 24163 24845
imp 23643 24846
imp 24844 24847
imp 23597 24848
all 24849
all 24850
all 24851
= 23735 6938
imp 24853 89
imp 23733 24854
imp 24855 89
imp 24856 89
all 24857
imp 24858 89
imp 23729 24859
imp 24860 89
imp 23725 24861
imp 24862 89
imp 23806 23922
imp 1518 24864
imp 23770 24865
imp 24863 24866
imp 23724 24867
all 24868
all 24869
all 24870
all 24871
imp 23921 24026
imp 1518 24873
imp 23885 24874
imp 23977 24875
imp 23850 24876
all 24877
all 24878
all 24879
all 24880
all 24881
imp 24014 24060
imp 1518 24883
imp 1505 24884
imp 24048 24885
imp 23966 24886
all 24887
all 24888
all 24889
all 24890
all 24891
all 24892
= 1457 7208
imp 24894 89
imp 1455 24895
imp 24896 89
imp 24897 89
all 24898
imp 24899 89
imp 1451 24900
imp 24901 89
imp 1447 24902
imp 24903 89
= 254 7208
imp 24905 89
imp 253 24906
imp 24907 89
imp 24908 89
all 24909
imp 24910 89
imp 301 24911
imp 24912 89
imp 297 24913
imp 24914 89
imp 24915 402
imp 1555 24916
imp 1518 24917
imp 1505 24918
imp 24904 24919
imp 1444 24920
all 24921
all 24922
all 24923
all 24924
all 24925
all 24926
all 24927
spec 1580 2861 3721
spec 24928 2856 24929
spec 24893 1390 24930
spec 24882 1639 24931
spec 24872 2789 24932
spec 24852 1469 24933
spec 24830 1416 24934
spec 24771 359 24935
spec 24738 127 24936
mp 23187 24937 3721
mp 24696 24938 3721
mp 5548 24939 3721
mp 24685 24940 3721
mp 24128 24941 3721
mp 24104 24942 3721
subst 24674 1416 127 24943 3721
mp 24625 24662 24944
mp 1712 24945 3721
subst 8749 112 750 24612 24946
mp 8306 3721 24947
intro 24948
gen 24949
mp 4888 4890 24950
intro 24951
dne 24952
mp 8305 3721 24953
intro 24954
gen 24955
mp 8251 23019 24956
intro 24957
dne 24958
mp 8285 3721 24959
intro 24960
gen 24961
mp 23002 23003 24962
intro 24963
dne 24964
mp 8269 3721 24965
intro 24966
gen 24967
mp 4888 4890 24968
intro 24969
dne 24970
mp 4891 3721 24971
intro 24972
gen 24973
mp 22960 22963 24974
intro 24975
dne 24976
mp 4886 3721 24977
intro 24978
gen 24979
mp 22945 22947 24980
intro 24981
dne 24982
intro 24983
intro 24984
intro 24985
intro 24986
intro 24987
intro 24988
gen 24989
gen 24990
gen 24991
gen 24992
gen 24993
gen 24994
gen 24995
intro 24996
intro 24997
intro 24998
intro 24999
gen 25000
gen 25001
gen 25002
gen 25003
gen 25004
gen 25005
mp 1860 22906 25006
intro 25007
= 13274 935
imp 25009 89
imp 253 25010
imp 25011 89
imp 25012 89
all 25013
imp 25014 89
imp 301 25015
imp 25016 89
imp 22520 25017
imp 25018 89
imp 268 1328
= 13322 1416
imp 25021 89
imp 278 25022
imp 25023 89
imp 25024 89
all 25025
imp 25026 89
imp 274 25027
imp 25028 89
imp 25020 25029
imp 25030 89
= 1070 1416
imp 25032 89
imp 278 25033
imp 25034 89
imp 25035 89
all 25036
imp 25037 89
imp 274 25038
imp 25039 89
imp 1069 25040
imp 25041 89
imp 25042 1766
imp 25031 25043
= 147 1469
imp 25045 89
imp 394 25046
imp 25047 89
imp 25048 89
all 25049
imp 25050 89
imp 610 25051
imp 25052 89
imp 1329 25053
imp 25054 89
= 396 1469
imp 25056 89
imp 394 25057
imp 25058 89
imp 25059 89
all 25060
imp 25061 89
imp 610 25062
imp 25063 89
imp 8270 25064
imp 25065 89
imp 25066 104
imp 25055 25067
all 25068
= 1070 1390
imp 25070 89
imp 278 25071
imp 25072 89
imp 25073 89
all 25074
imp 25075 89
imp 274 25076
imp 25077 89
imp 1069 25078
imp 25079 89
imp 25080 104
imp 1747 25081
all 25082
all 25083
spec 1086 902 3721
spec 25084 5 25085
spec 25069 17 25086
spec 25044 1 25087
imp 191 1328
= 22197 1416
imp 25090 89
imp 336 25091
imp 25092 89
imp 25093 89
all 25094
imp 25095 89
imp 223 25096
imp 25097 89
imp 25089 25098
imp 25099 89
s 11487
+ 25101 1
= 25102 1530
imp 25103 89
all 25104
imp 25105 89
+ 1535 11487
= 17 25107
imp 25108 89
all 25109
imp 25110 89
imp 25111 89
imp 25106 25112
imp 25113 89
imp 25114 89
imp 1526 25115
imp 25116 89
imp 25117 89
imp 466 25118
imp 25119 89
imp 25120 89
all 25121
imp 25122 89
imp 25123 89
all 25124
imp 25125 89
+ 1648 1390
= 169 25127
imp 25128 89
all 25129
imp 25130 89
imp 25131 1410
all 25132
all 25133
+ 1469 1416
s 25135
* 25136 5
s 25137
= 1589 25138
imp 25139 89
all 25140
imp 25141 89
* 1 25138
+ 25143 359
= 17 25144
imp 25145 89
all 25146
imp 25147 89
imp 25148 89
imp 25142 25149
imp 25150 89
imp 25151 89
imp 25134 25152
imp 25153 89
imp 25154 89
imp 466 25155
imp 25156 89
imp 25157 89
all 25158
imp 25159 89
imp 25160 89
all 25161
imp 25162 89
= 380 25138
imp 25164 89
all 25165
imp 25166 89
+ 25143 112
= 17 25168
imp 25169 89
all 25170
imp 25171 89
imp 25172 89
imp 25167 25173
imp 25174 89
imp 25175 89
imp 25134 25176
imp 25177 89
imp 25178 89
imp 466 25179
imp 25180 89
imp 25181 89
all 25182
imp 25183 89
imp 25184 89
all 25185
imp 25186 89
imp 25187 402
imp 25163 25188
+ 2789 1648
= 169 25190
imp 25191 89
all 25192
imp 25193 89
imp 25194 1410
all 25195
all 25196
s 1519
* 25198 5
s 25199
= 358 25200
imp 25201 89
all 25202
imp 25203 89
* 1 25200
+ 25205 127
= 17 25206
imp 25207 89
all 25208
imp 25209 89
imp 25210 89
imp 25204 25211
imp 25212 89
imp 25213 89
imp 25197 25214
imp 25215 89
imp 25216 89
imp 466 25217
imp 25218 89
imp 25219 89
all 25220
imp 25221 89
imp 25222 89
all 25223
imp 25224 89
= 380 25200
imp 25226 89
all 25227
imp 25228 89
+ 25205 112
= 17 25230
imp 25231 89
all 25232
imp 25233 89
imp 25234 89
imp 25229 25235
imp 25236 89
imp 25237 89
imp 25197 25238
imp 25239 89
imp 25240 89
imp 466 25241
imp 25242 89
imp 25243 89
all 25244
imp 25245 89
imp 25246 89
all 25247
imp 25248 89
imp 25249 104
imp 25225 25250
all 25251
+ 757 750
spec 6285 25253 6286
spec 25252 5 25254
spec 25189 1289 25255
mp 1555 25256 3721
s 5103
+ 25258 1
= 25259 25138
imp 25260 89
all 25261
imp 25262 89
+ 25143 5103
= 17 25264
imp 25265 89
all 25266
imp 25267 89
imp 25268 89
imp 25263 25269
imp 25270 89
imp 25271 89
imp 25134 25272
imp 25273 89
imp 25274 89
imp 466 25275
imp 25276 89
imp 25277 89
all 25278
imp 25279 89
imp 25280 89
all 25281
imp 25282 89
imp 8218 25283
+ 2789 750
= 169 25285
imp 25286 89
all 25287
imp 25288 89
imp 25289 1410
all 25290
all 25291
* 1416 112
s 25293
+ 25294 1
+ 1390 127
s 25296
* 25297 5
s 25298
= 25295 25299
imp 25300 89
all 25301
imp 25302 89
* 1 25299
+ 25304 25293
= 17 25305
imp 25306 89
all 25307
imp 25308 89
imp 25309 89
imp 25303 25310
imp 25311 89
imp 25312 89
imp 25292 25313
imp 25314 89
imp 25315 89
imp 466 25316
imp 25317 89
imp 25318 89
all 25319
imp 25320 89
imp 25321 89
all 25322
imp 25323 89
imp 2431 25324
all 25325
= 380 3312
imp 25327 89
all 25328
imp 25329 89
+ 3317 112
= 17 25331
imp 25332 89
all 25333
imp 25334 89
imp 25335 89
imp 25330 25336
imp 25337 89
imp 25338 89
imp 3310 25339
imp 25340 89
imp 25341 89
imp 466 25342
imp 25343 89
imp 25344 89
all 25345
imp 25346 89
imp 25347 89
all 25348
imp 25349 89
+ 1639 750
= 169 25351
imp 25352 89
all 25353
imp 25354 89
imp 25355 1410
all 25356
all 25357
+ 1648 127
s 25359
* 25360 5
s 25361
= 1291 25362
imp 25363 89
all 25364
imp 25365 89
* 1 25362
+ 25367 1289
= 17 25368
imp 25369 89
all 25370
imp 25371 89
imp 25372 89
imp 25366 25373
imp 25374 89
imp 25375 89
imp 25358 25376
imp 25377 89
imp 25378 89
imp 466 25379
imp 25380 89
imp 25381 89
all 25382
imp 25383 89
imp 25384 89
all 25385
imp 25386 89
imp 2431 25387
all 25388
all 25389
imp 25350 25390
imp 1285 1410
all 25392
all 25393
imp 25394 1309
imp 25395 89
imp 25396 89
imp 466 25397
imp 25398 89
imp 25399 89
all 25400
imp 25401 89
imp 25402 89
all 25403
imp 25404 89
imp 2431 25405
all 25406
all 25407
imp 2431 25408
all 25409
spec 1326 450 3721
spec 25410 757 25411
spec 25391 359 25412
mp 1444 25413 3721
spec 25326 750 25414
spec 25284 112 25415
mp 1505 25416 3721
mp 25126 25257 25417
subst 331 5 1289 25418 16442
= 19125 750
imp 25420 89
imp 18029 25421
imp 25422 89
imp 25423 89
all 25424
imp 25425 89
imp 2230 25426
imp 25427 89
imp 19714 25428
imp 25429 89
* 750 127
= 25431 0
imp 25432 191
= 219 2787
imp 25434 89
all 25435
imp 25436 89
= 7 11487
imp 25438 89
all 25439
imp 25440 89
* 2787 5
+ 25442 1
= 25443 1416
imp 25444 89
imp 25441 25445
imp 25446 89
imp 25447 89
all 25448
imp 25449 89
imp 25437 25450
imp 25451 89
imp 25433 25452
imp 25453 89
imp 25430 25454
imp 3628 25455
imp 2230 25456
imp 2768 25457
= 4993 1469
imp 25459 89
imp 4978 25460
imp 25461 89
imp 25462 89
all 25463
imp 25464 89
imp 4974 25465
imp 25466 89
imp 4992 25467
imp 25468 89
* 750 5
+ 25470 1
= 25471 17
imp 25472 89
imp 1455 25473
imp 25474 89
imp 25475 89
all 25476
imp 25477 89
imp 1451 25478
imp 25479 89
imp 18661 25480
imp 25481 89
= 2787 0
imp 25483 191
= 219 11487
imp 25485 89
all 25486
imp 25487 89
= 7 11519
imp 25489 89
all 25490
imp 25491 89
* 11487 5
+ 25493 1
= 25494 1469
imp 25495 89
imp 25492 25496
imp 25497 89
imp 25498 89
all 25499
imp 25500 89
imp 25488 25501
imp 25502 89
imp 25484 25503
imp 25504 89
imp 25482 25505
imp 25469 25506
imp 1451 25507
imp 4974 25508
all 25509
= 8615 1390
imp 25511 89
imp 5088 25512
imp 25513 89
imp 25514 89
all 25515
imp 25516 89
imp 5084 25517
imp 25518 89
imp 8613 25519
imp 25520 89
= 3083 0
imp 25522 191
= 219 5103
imp 25524 89
all 25525
imp 25526 89
= 7 5258
imp 25528 89
all 25529
imp 25530 89
* 5103 5
+ 25532 1
= 25533 1390
imp 25534 89
imp 25531 25535
imp 25536 89
imp 25537 89
all 25538
imp 25539 89
imp 25527 25540
imp 25541 89
imp 25523 25542
imp 25543 89
imp 1351 25544
imp 25521 25545
imp 274 25546
imp 5084 25547
all 25548
all 25549
= 147 1648
imp 25551 89
imp 394 25552
imp 25553 89
imp 25554 89
all 25555
imp 25556 89
imp 610 25557
imp 25558 89
imp 1329 25559
imp 25560 89
= 1364 1648
imp 25562 89
imp 1362 25563
imp 25564 89
imp 25565 89
all 25566
imp 25567 89
imp 1357 25568
imp 25569 89
imp 1353 25570
imp 25571 89
imp 1351 25572
imp 25561 25573
imp 274 25574
imp 610 25575
all 25576
all 25577
all 25578
spec 1383 902 3721
spec 25579 359 25580
spec 25550 112 25581
spec 25510 127 25582
spec 25458 17 25583
imp 25350 223
spec 11370 757 11372
spec 25585 359 25586
mp 1444 25587 3721
mp 1451 25584 25588
imp 8218 223
spec 11370 750 11372
spec 25590 112 25591
mp 1505 25592 3721
mp 610 25589 25593
mp 1468 25594 3721
mp 1518 25595 3721
subst 25100 1289 5 25419 25596
mp 25019 25088 25597
mp 1566 25598 3721
intro 25599
intro 25600
intro 25601
intro 25602
intro 25603
intro 25604
gen 25605
gen 25606
gen 25607
gen 25608
gen 25609
gen 25610
gen 25611
gen 25612
gen 25613
mp 1581 25008 25614
intro 25615
imp 1158 223
all 25617
imp 1386 25618
all 25619
imp 1130 223
all 25621
ind 1386
imp 1920 1131
spec 1133 5 3721
spec 25624 1 25625
mp 1130 25626 3721
subst 1748 1 51 25627 4068
subst 223 51 1 25628 4707
intro 25629
gen 25630
mp 25622 25623 25631
* 1 127
= 5 25633
imp 25634 89
imp 13750 25635
imp 25636 89
imp 25637 89
all 25638
imp 25639 89
imp 3202 25640
imp 1005 1266
all 25642
all 25643
imp 25644 1147
imp 25645 89
imp 25646 89
imp 466 25647
imp 25648 89
imp 25649 89
all 25650
imp 25651 89
imp 25652 89
all 25653
imp 25654 89
= 5 20720
imp 25656 89
imp 19388 25657
imp 25658 89
imp 25659 89
all 25660
imp 25661 89
imp 25655 25662
all 25663
spec 1219 17 3721
spec 25664 5 25665
spec 25641 1 25666
mp 1158 25667 3721
mp 1210 3721 3721
intro 25669
intro 25670
mp 1212 3721 25671
intro 25672
dne 25673
subst 331 5 1209 25674 16442
spec 528 1 3721
spec 527 112 25676
imp 13750 223
spec 25678 1 3721
mp 1208 3721 3721
intro 25680
intro 25681
mp 1212 3721 25682
intro 25683
dne 25684
mp 1208 25679 25685
mp 223 25677 25686
mp 610 25687 3721
subst 223 1209 5 25675 25688
mp 301 3721 25689
intro 25690
gen 25691
mp 1215 25668 25692
intro 25693
dne 25694
intro 25695
gen 25696
intro 25697
gen 25698
mp 25620 25632 25699
intro 25700
gen 25701
mp 1389 25616 25702
intro 25703
mp 1337 3721 3721
intro 25705
intro 25706
mp 1339 3721 25707
intro 25708
dne 25709
mp 610 25710 3721
= 385 0
imp 25712 269
= 219 1358
imp 25714 89
all 25715
imp 25716 89
= 7 1456
imp 25718 89
all 25719
imp 25720 89
* 1358 17
+ 25722 1
= 25723 750
imp 25724 89
imp 25721 25725
imp 25726 89
imp 25727 89
all 25728
imp 25729 89
imp 25717 25730
imp 25731 89
imp 25713 25732
imp 25733 89
= 147 112
imp 25735 89
imp 394 25736
imp 25737 89
imp 25738 89
all 25739
imp 25740 89
imp 610 25741
imp 25742 89
imp 1329 25743
mp 25742 3721 3721
intro 25745
intro 25746
mp 25744 3721 25747
intro 25748
dne 25749
mp 610 25750 3721
= 1358 0
imp 25752 268
= 219 1456
imp 25754 89
all 25755
imp 25756 89
= 7 2773
imp 25758 89
all 25759
imp 25760 89
* 1456 112
+ 25762 1
= 25763 757
imp 25764 89
imp 25761 25765
imp 25766 89
imp 25767 89
all 25768
imp 25769 89
imp 25757 25770
imp 25771 89
imp 25753 25772
imp 25773 89
+ 25470 17
s 25775
+ 25776 1
= 25777 1456
imp 25778 89
all 25779
imp 25780 89
+ 21153 5
+ 25722 25782
= 25783 750
imp 25784 89
imp 25781 25785
imp 25786 89
= 1456 0
imp 25788 1328
= 219 2773
imp 25790 89
all 25791
imp 25792 89
= 7 4979
imp 25794 89
all 25795
imp 25796 89
* 2773 127
+ 25798 1
= 25799 902
imp 25800 89
imp 25797 25801
imp 25802 89
imp 25803 89
all 25804
imp 25805 89
imp 25793 25806
imp 25807 89
imp 25789 25808
imp 25809 89
imp 25767 25810
* 2773 5
+ 25812 1
= 25813 902
imp 25814 89
imp 25797 25815
imp 25816 89
= 2773 0
imp 25818 269
= 219 4979
imp 25820 89
all 25821
imp 25822 89
= 7 5117
imp 25824 89
all 25825
imp 25826 89
* 4979 17
+ 25828 1
= 25829 935
imp 25830 89
imp 25827 25831
imp 25832 89
imp 25833 89
all 25834
imp 25835 89
imp 25823 25836
imp 25837 89
imp 25819 25838
imp 25839 89
imp 25817 25840
all 25841
imp 1559 16967
all 25843
all 25844
spec 295 750 3721
spec 25845 1358 25846
spec 25842 17 25847
spec 25811 25782 25848
* 750 6
+ 25850 1
= 25851 1456
imp 25852 89
all 25853
imp 25854 89
= 25777 25850
imp 25856 89
all 25857
imp 25858 89
* 757 17
+ 25860 112
s 25861
+ 25862 1
* 757 168
= 25863 25864
imp 25865 89
all 25866
imp 25867 89
+ 25864 1
= 25869 5
imp 25870 89
all 25871
imp 25872 89
= 25863 5
imp 25874 89
all 25875
imp 25876 89
imp 25873 25877
imp 25868 25878
+ 21346 127
s 25880
+ 25881 1
= 25882 17
imp 25883 89
all 25884
imp 25885 89
= 25882 5
imp 25887 89
all 25888
imp 25889 89
imp 108 25890
imp 25886 25891
all 25892
* 359 193
s 25782
spec 125 25895 3721
spec 25893 25894 25896
spec 25879 1358 25897
+ 25470 168
+ 25899 1
= 25900 25850
imp 25901 89
all 25902
imp 25903 89
= 25777 25899
imp 25905 89
all 25906
imp 25907 89
+ 25860 231
= 25863 25909
imp 25910 89
all 25911
imp 25912 89
+ 25909 1
= 25914 5
imp 25915 89
all 25916
imp 25917 89
imp 25918 25877
imp 25913 25919
+ 21153 6
spec 25893 25921 25896
spec 25920 25894 25922
= 25895 25921
= 25776 1
imp 25925 25877
spec 110 25895 3721
spec 25926 25921 25927
+ 20720 5
+ 51 25929
= 1 25899
= 25899 1
+ 20720 3821
+ 1088 219
+ 51 11381
= 25934 25935
+ 20708 8
+ 5 20713
= 25937 25938
all 25939
spec 34 20720 3721
spec 25940 51 25941
spec 25936 5 25942
+ 20720 6
+ 1088 168
= 25945 11381
refl 25944
law 25947
subst 25946 6 3821 20413 25948
+ 1 168
= 25899 25950
* 750 1
* 1 750
= 25952 25953
spec 66 359 3721
spec 25954 1 25955
refl 25921
law 25957
subst 25951 21153 20720 25956 25958
subst 25932 25944 25933 25949 25959
subst 25932 25933 25930 25943 25960
subst 25931 25921 25930 25961 25958
+ 25929 51
+ 1088 17
+ 25964 51
= 25965 1
+ 20720 13097
+ 1088 3749
= 25968 11381
refl 25967
law 25970
subst 25969 13097 3821 20398 25971
+ 25964 1
+ 1088 25
= 25973 25974
+ 20708 5
+ 25976 1
= 25977 25937
all 25978
spec 23 20720 3721
spec 25979 5 25980
spec 25975 51 25981
subst 25966 25967 25933 25972 25982
subst 25966 25933 25930 25943 25983
s 25929
= 1 25965
+ 25929 0
s 25987
+ 25964 0
s 25989
= 25990 193
add0 25929
law 25992
refl 25988
law 25994
subst 25991 25987 25929 25993 25995
addS 25929 0
law 25997
subst 25966 25988 25985 25996 25998
refl 25963
law 26000
subst 25986 25963 25985 25999 26001
= 25776 193
= 25775 42
refl 25782
law 26005
subst 26004 21153 20720 25956 26006
refl 25895
law 26008
subst 26003 25782 25929 26007 26009
subst 25925 25985 25963 26002 26010
subst 25925 25963 25930 25984 26011
subst 25925 25930 25921 25962 26012
mp 25924 25928 26013
mp 25908 25923 26014
+ 25470 750
+ 26016 1
= 26017 25850
imp 26018 89
all 26019
imp 26020 89
= 25900 26016
imp 26022 89
all 26023
imp 26024 89
+ 25860 757
= 25914 26026
imp 26027 89
all 26028
imp 26029 89
+ 26026 1
= 26031 5
imp 26032 89
all 26033
imp 26034 89
imp 26035 25918
imp 26030 26036
+ 21346 357
+ 26038 1
= 26039 17
imp 26040 89
all 26041
imp 26042 89
= 26039 5
imp 26044 89
all 26045
imp 26046 89
imp 108 26047
imp 26043 26048
all 26049
+ 21153 359
spec 125 25921 3721
spec 26050 26051 26052
spec 26037 25894 26053
= 25471 25470
imp 26055 89
all 26056
imp 26057 89
+ 25860 1
= 26059 25860
imp 26060 89
all 26061
imp 26062 89
+ 25860 5
= 25914 26064
imp 26065 89
all 26066
imp 26067 89
imp 16837 26068
imp 26063 26069
+ 21346 1
= 26071 21346
imp 26072 89
all 26073
imp 26074 89
+ 21346 17
+ 26076 1
+ 21346 5
= 26077 26078
imp 26079 89
all 26080
imp 26081 89
imp 108 26082
imp 26075 26083
all 26084
* 935 127
+ 26086 1
= 26087 112
imp 26088 89
all 26089
imp 26090 89
+ 26086 17
+ 26092 1
= 26093 135
imp 26094 89
all 26095
imp 26096 89
imp 108 26097
imp 26091 26098
all 26099
all 26100
spec 144 21153 3721
spec 26101 21153 26102
spec 26085 6 26103
spec 26070 359 26104
spec 92 21153 3721
mp 26058 26105 26106
mp 895 26107 3721
mp 26025 26054 26108
= 26051 25894
= 26016 1
imp 26111 26035
spec 110 26051 3721
spec 26112 25894 26113
+ 20720 359
= 1 25850
= 25850 1
* 359 219
* 750 3821
= 26119 1
+ 359 20720
+ 1 750
= 7406 26122
spec 15 359 3721
spec 26123 20720 26124
+ 19209 21153
+ 11086 25470
= 26127 1
+ 359 21153
+ 750 25470
= 26130 7406
refl 26129
law 26132
subst 26131 21153 20720 25956 26133
+ 1 25470
= 26127 26135
spec 53 359 3721
refl 26126
law 26138
subst 26136 19209 359 26137 26139
subst 26128 26129 26121 26134 26140
* 750 219
+ 11086 25952
= 26142 26143
* 757 8
+ 2629 11105
= 26145 26146
all 26147
spec 74 359 3721
spec 26148 51 26149
spec 26144 1 26150
subst 26120 26126 26121 26141 26151
subst 26120 26121 26115 26125 26152
= 25850 25952
refl 25894
law 26155
subst 26154 193 219 13115 26156
subst 26117 26118 26115 26153 26157
subst 26116 25894 26115 26158 26156
= 26016 26122
refl 26051
law 26161
subst 26160 21153 20720 25956 26162
subst 26111 26115 25894 26159 26163
mp 26110 26114 26164
mp 26021 26109 26165
mp 25904 26015 26166
mp 25859 25898 26167
= 7406 750
imp 26169 89
all 26170
imp 26171 89
= 7474 757
imp 26173 89
all 26174
imp 26175 89
= 25869 2629
imp 26177 89
all 26178
imp 26179 89
imp 186 26180
imp 26176 26181
= 12394 902
imp 26183 89
all 26184
imp 26185 89
= 4993 11109
imp 26187 89
all 26188
imp 26189 89
imp 108 26190
imp 26186 26191
all 26192
= 12399 112
imp 26194 89
all 26195
imp 26196 89
= 8615 148
imp 26198 89
all 26199
imp 26200 89
imp 108 26201
imp 26197 26202
all 26203
all 26204
spec 157 359 3721
spec 26205 359 26206
spec 26193 193 26207
spec 26182 127 26208
spec 92 359 3721
mp 26172 26209 26210
mp 394 26211 3721
mp 25855 26168 26212
mp 25781 3721 26213
+ 25762 25775
= 26215 1
* 359 147
+ 26217 5
+ 1289 5
* 750 26219
+ 26220 17
= 26221 1
+ 25952 17
= 26221 26223
refl 26218
law 26225
subst 26224 147 112 3721 26226
subst 26222 26219 750 3721 26227
* 127 359
* 17 26229
+ 5 26230
+ 20720 26231
= 1 26221
+ 20720 26230
+ 26234 5
* 359 750
* 112 26236
+ 1088 26237
+ 26238 17
= 26239 1
+ 26230 5
+ 20720 26241
+ 26237 17
+ 1088 26243
= 26244 11381
+ 26237 1
+ 1 26237
= 26246 26247
spec 15 26230 3721
spec 26248 5 26249
refl 26242
law 26251
subst 26245 26241 26231 26250 26252
+ 26238 1
+ 1088 26246
= 26254 26255
spec 25979 26230 25980
spec 26256 5 26257
subst 26240 26242 26232 26253 26258
= 26221 42
= 26220 1
* 17 127
+ 1 26262
* 359 26263
+ 5 1009
* 750 26265
= 26266 1
* 359 26262
+ 21153 26268
* 750 1009
+ 25470 26270
= 26271 1
+ 20720 26268
+ 1088 26270
= 26274 11381
= 26270 1
* 17 1358
* 112 1456
= 26278 313
spec 25954 127 25955
refl 26277
law 26281
subst 26279 1358 26229 26280 26282
* 22202 127
* 22231 1
* 112 25952
= 26285 26286
* 395 1
* 127 59
= 26288 26289
all 26290
spec 86 17 3721
spec 26291 359 26292
spec 26287 127 26293
* 18615 127
* 21169 359
= 26296 20720
spec 25954 17 25955
refl 26295
law 26299
subst 26297 18615 22202 26298 26300
= 1 26296
* 21169 1
* 750 313
= 26303 26304
* 2629 1
* 757 59
= 26306 26307
all 26308
spec 86 359 3721
spec 26309 17 26310
spec 26305 127 26311
subst 26302 26295 26268 26312 26300
subst 26276 26295 26284 26301 26313
subst 26276 26284 26277 26294 26314
subst 26276 26277 26230 26283 26315
refl 26273
law 26317
subst 26275 26268 26230 26316 26318
+ 1 26270
= 26271 26320
refl 26269
law 26322
subst 26321 21153 20720 25956 26323
subst 26272 26273 26234 26319 26324
* 750 8
+ 25470 25952
= 26326 26327
spec 26148 1 26149
spec 26328 26262 26329
subst 26267 26269 26234 26325 26330
= 26220 25952
= 26219 1
+ 26262 1
+ 1009 1
+ 1 1009
= 26335 26336
spec 15 26262 3721
spec 26337 1 26338
= 26219 13
= 21153 20720
spec 66 127 3721
spec 26341 17 26342
refl 147
law 26344
subst 26340 146 26262 26343 26345
subst 26333 26334 26263 26339 26346
refl 26217
law 26348
subst 26332 147 26263 26347 26349
subst 26261 26264 26234 26331 26350
subst 26260 26217 26234 26351 26226
subst 26222 26235 26232 26259 26352
subst 26233 26218 26232 26353 26226
+ 26230 25929
+ 26237 25964
= 26356 1
+ 26237 11381
= 26358 26255
* 750 757
* 127 26360
+ 26361 8
+ 26361 1
+ 5 26363
= 26362 26364
all 26365
spec 34 26230 3721
spec 26366 20720 26367
spec 26359 5 26368
subst 26357 26242 26232 26253 26369
+ 26230 25782
+ 26237 25775
= 26372 26246
refl 26371
law 26374
subst 26373 25782 25929 26007 26375
+ 1 25775
= 26215 26377
= 25762 1
* 26229 17
* 26236 112
= 26381 1
* 127 22202
* 359 22231
= 26384 1
* 26262 359
* 1009 1
* 112 21153
= 26387 26388
spec 26291 127 26292
spec 26389 359 26390
* 146 359
* 1289 750
= 26393 25953
refl 26392
law 26395
subst 26394 146 26262 26343 26396
= 1 26393
* 1289 1
* 359 313
= 26399 26400
* 25470 1
* 750 59
= 26402 26403
all 26404
spec 86 127 3721
spec 26405 17 26406
spec 26401 359 26407
subst 26398 26392 26383 26408 26396
subst 26385 26392 26386 26397 26409
subst 26385 26386 26230 26391 26410
* 127 18615
* 359 21169
= 26413 21153
refl 26412
law 26415
subst 26414 18615 22202 26298 26416
* 26236 1
* 359 25952
= 26418 26419
spec 26405 359 26406
spec 26420 17 26421
subst 26382 26412 26383 26417 26422
subst 26382 26383 26230 26411 26423
= 25762 1209
refl 25722
law 26426
subst 26425 1358 26229 26280 26427
subst 26379 26380 26230 26424 26428
refl 25783
law 26430
subst 26378 25722 26230 26429 26431
subst 26216 26371 26355 26376 26432
subst 26216 26355 26232 26370 26433
subst 26216 26232 26218 26354 26434
subst 26216 26218 750 26228 26435
mp 25784 26214 26436
intro 26437
mp 25787 25849 26438
intro 26439
mp 25735 3721 3721
intro 26441
intro 26442
mp 25737 3721 26443
intro 26444
dne 26445
mp 25735 26440 26446
intro 26447
mp 394 3721 3721
intro 26449
intro 26450
mp 25737 3721 26451
intro 26452
dne 26453
mp 394 26448 26454
intro 26455
mp 25738 26456 3721
mp 25774 3721 26457
intro 26458
gen 26459
mp 25740 25751 26460
intro 26461
dne 26462
intro 26463
mp 1330 3721 3721
intro 26465
intro 26466
mp 1332 3721 26467
intro 26468
dne 26469
mp 1330 26464 26470
intro 26471
mp 1332 3721 26451
intro 26473
dne 26474
mp 394 26472 26475
intro 26476
mp 1333 26477 3721
mp 25734 3721 26478
intro 26479
gen 26480
mp 1335 25711 26481
intro 26482
dne 26483
intro 26484
intro 26485
intro 26486
intro 26487
gen 26488
gen 26489
gen 26490
gen 26491
gen 26492
mp 1384 25704 26493
intro 26494
+ 902 1001
= 169 26496
imp 26497 89
all 26498
imp 26499 89
imp 26500 1266
all 26501
all 26502
+ 750 357
s 26504
* 26505 5
s 26506
= 1291 26507
imp 26508 89
all 26509
imp 26510 89
* 1 26507
+ 26512 1289
= 17 26513
imp 26514 89
all 26515
imp 26516 89
imp 26517 89
imp 26511 26518
imp 26519 89
imp 26520 89
imp 26503 26521
imp 26522 89
imp 26523 89
imp 466 26524
imp 26525 89
imp 26526 89
all 26527
imp 26528 89
imp 26529 89
all 26530
imp 26531 89
imp 25655 26532
all 26533
imp 1322 26534
all 26535
+ 757 0
= 169 26537
imp 26538 89
all 26539
imp 26540 89
imp 26541 1178
all 26542
all 26543
s 385
+ 26545 1
s 17767
* 26547 5
s 26548
= 26546 26549
imp 26550 89
all 26551
imp 26552 89
* 1 26549
+ 26554 385
= 17 26555
imp 26556 89
all 26557
imp 26558 89
imp 26559 89
imp 26553 26560
imp 26561 89
imp 26562 89
imp 26544 26563
imp 26564 89
imp 26565 89
imp 466 26566
imp 26567 89
imp 26568 89
all 26569
imp 26570 89
imp 26571 89
all 26572
imp 26573 89
imp 21828 26574
all 26575
ind 1322
+ 902 0
= 169 26578
imp 26579 89
all 26580
imp 26581 89
imp 26582 1266
all 26583
all 26584
+ 750 0
s 26586
* 26587 5
s 26588
= 380 26589
imp 26590 89
all 26591
imp 26592 89
* 1 26589
+ 26594 112
= 17 26595
imp 26596 89
all 26597
imp 26598 89
imp 26599 89
imp 26593 26600
imp 26601 89
imp 26602 89
imp 26585 26603
imp 26604 89
imp 26605 89
imp 466 26606
imp 26607 89
imp 26608 89
all 26609
imp 26610 89
imp 26611 89
all 26612
imp 26613 89
= 1 69
= 70 17
imp 19660 1131
spec 1133 112 3721
spec 26617 1 26618
mp 21828 26619 3721
subst 1748 1 51 26620 4068
spec 53 5 3721
subst 26616 51 1 26621 26622
refl 59
law 26624
subst 26615 59 5 26623 26625
imp 749 1266
all 26627
all 26628
= 1589 19682
imp 26630 89
all 26631
imp 26632 89
+ 19687 359
= 17 26634
imp 26635 89
all 26636
imp 26637 89
imp 26638 89
imp 26633 26639
imp 26640 89
imp 26641 89
imp 26629 26642
imp 26643 89
imp 26644 89
imp 466 26645
imp 26646 89
imp 26647 89
all 26648
imp 26649 89
imp 26650 89
all 26651
imp 26652 89
= 1 12736
add0 17
law 26655
refl 20401
law 26657
subst 26654 20401 17 26656 26658
subst 26653 17 20401 26659 3721
subst 26614 5 59 26626 26660
intro 26661
gen 26662
mp 26576 26577 26663
imp 3171 2265
all 26665
all 26666
imp 26667 3191
imp 26668 89
imp 26669 89
imp 466 26670
imp 26671 89
imp 26672 89
all 26673
imp 26674 89
imp 26675 89
all 26676
imp 26677 89
= 5 25953
imp 26679 89
imp 20791 26680
imp 26681 89
imp 26682 89
all 26683
imp 26684 89
imp 26678 26685
imp 1005 13705
all 26687
all 26688
imp 26689 1147
imp 26690 89
imp 26691 89
imp 466 26692
imp 26693 89
imp 26694 89
all 26695
imp 26696 89
imp 26697 89
all 26698
imp 26699 89
= 5 11076
imp 26701 89
imp 21088 26702
imp 26703 89
imp 26704 89
all 26705
imp 26706 89
imp 26700 26707
all 26708
spec 1219 127 3721
spec 26709 5 26710
spec 26686 1 26711
mp 25655 26712 3721
+ 935 3167
= 169 26714
imp 26715 89
all 26716
imp 26717 89
imp 26718 2265
all 26719
all 26720
s 25431
+ 26722 1
+ 757 360
s 26724
* 26725 5
s 26726
= 26723 26727
imp 26728 89
all 26729
imp 26730 89
* 1 26727
+ 26732 25431
= 17 26733
imp 26734 89
all 26735
imp 26736 89
imp 26737 89
imp 26731 26738
imp 26739 89
imp 26740 89
imp 26721 26741
imp 26742 89
imp 26743 89
imp 466 26744
imp 26745 89
imp 26746 89
all 26747
imp 26748 89
imp 26749 89
all 26750
imp 26751 89
+ 1416 1414
= 169 26753
imp 26754 89
all 26755
imp 26756 89
imp 26757 13705
all 26758
all 26759
s 26496
* 26761 5
s 26762
= 380 26763
imp 26764 89
all 26765
imp 26766 89
* 1 26763
+ 26768 112
= 17 26769
imp 26770 89
all 26771
imp 26772 89
imp 26773 89
imp 26767 26774
imp 26775 89
imp 26776 89
imp 26760 26777
imp 26778 89
imp 26779 89
imp 466 26780
imp 26781 89
imp 26782 89
all 26783
imp 26784 89
imp 26785 89
all 26786
imp 26787 89
* 313 359
* 395 750
= 26790 1
* 112 20720
* 127 1088
= 26793 12271
subst 331 5 20720 3721 16442
refl 26792
law 26796
subst 26794 20720 5 26795 26797
* 1 1009
= 1 26793
= 26793 1
* 1209 359
* 1969 1
* 5 12271
= 26803 26804
spec 86 1 3721
spec 85 112 26806
spec 26805 359 26807
= 26790 25953
= 12271 25633
spec 66 112 3721
spec 26810 1 26811
refl 26789
law 26813
subst 26809 313 1209 26812 26814
= 1 26790
* 19124 1
* 359 59
= 26817 26818
all 26819
spec 86 112 3721
spec 26820 1 26821
spec 26290 359 26822
subst 26816 26789 26792 26823 26814
subst 26801 26789 26802 26815 26824
subst 26801 26802 26799 26808 26825
subst 26800 26792 26799 26826 26797
subst 26791 26802 26799 26808 26815
subst 26791 26799 26792 26827 26828
subst 26791 26792 148 26798 26829
imp 749 13705
all 26831
all 26832
* 2802 935
s 26834
+ 26835 1
= 26836 19682
imp 26837 89
all 26838
imp 26839 89
+ 19687 26834
= 17 26841
imp 26842 89
all 26843
imp 26844 89
imp 26845 89
imp 26840 26846
imp 26847 89
imp 26848 89
imp 26833 26849
imp 26850 89
imp 26851 89
imp 466 26852
imp 26853 89
imp 26854 89
all 26855
imp 26856 89
imp 26857 89
all 26858
imp 26859 89
+ 127 168
= 20463 1
+ 17 127
+ 51 26863
+ 359 231
= 1 26865
= 26865 1
+ 127 3737
+ 359 12694
= 26869 1
+ 51 133
+ 51 20462
= 26872 219
+ 1 359
= 2244 26874
spec 15 127 3721
spec 26875 17 26876
refl 26871
law 26878
subst 26873 133 26863 26877 26879
+ 359 219
+ 51 2244
= 26881 26882
+ 750 8
+ 5 7406
= 26884 26885
all 26886
spec 34 127 3721
spec 26887 51 26888
spec 26883 17 26889
subst 26870 26871 26864 26880 26890
= 26865 2244
= 231 1
= 1 3751
= 3751 1
= 12737 193
refl 20402
law 26897
subst 26896 20401 17 26656 26898
addS 17 0
law 26900
subst 26895 20402 168 26899 26901
refl 3749
law 26903
subst 26894 3749 168 26902 26904
subst 26893 3749 3737 3757 26905
refl 26861
law 26907
subst 26892 168 3737 26906 26908
subst 26867 26868 26864 26891 26909
subst 26866 26861 26864 26910 26908
+ 26863 51
+ 112 359
+ 26913 51
= 26914 1
+ 17 12697
spec 3741 127 3747
+ 17 12733
+ 359 51
+ 112 26919
= 26920 113
spec 26875 51 26876
refl 26918
law 26923
subst 26921 12733 12697 26922 26924
+ 26913 1
+ 112 2244
= 26926 26927
spec 3767 127 3768
spec 26928 51 26929
subst 26915 26918 26916 26925 26930
subst 26915 26916 26864 26917 26931
s 26863
= 1 26914
+ 26863 0
s 26935
+ 26913 0
s 26937
= 26938 193
add0 26863
law 26940
refl 26936
law 26942
subst 26939 26935 26863 26941 26943
addS 26863 0
law 26945
subst 26915 26936 26933 26944 26946
refl 26912
law 26948
subst 26934 26912 26933 26947 26949
= 20463 193
refl 2351
law 26952
subst 26951 133 26863 26877 26953
subst 26862 26933 26912 26950 26954
subst 26862 26912 26864 26932 26955
subst 26862 26864 26861 26911 26956
+ 935 757
= 169 26958
imp 26959 89
all 26960
imp 26961 89
imp 26962 2265
all 26963
all 26964
+ 757 359
s 26966
* 26967 5
s 26968
= 21171 26969
imp 26970 89
all 26971
imp 26972 89
* 1 26969
+ 26974 21169
= 17 26975
imp 26976 89
all 26977
imp 26978 89
imp 26979 89
imp 26973 26980
imp 26981 89
imp 26982 89
imp 26965 26983
imp 26984 89
imp 26985 89
imp 466 26986
imp 26987 89
imp 26988 89
all 26989
imp 26990 89
imp 26991 89
all 26992
imp 26993 89
+ 1416 902
= 169 26995
imp 26996 89
all 26997
imp 26998 89
imp 26999 13705
all 27000
all 27001
s 1281
* 27003 5
s 27004
= 380 27005
imp 27006 89
all 27007
imp 27008 89
* 1 27005
+ 27010 112
= 17 27011
imp 27012 89
all 27013
imp 27014 89
imp 27015 89
imp 27009 27016
imp 27017 89
imp 27018 89
imp 27002 27019
imp 27020 89
imp 27021 89
imp 466 27022
imp 27023 89
imp 27024 89
all 27025
imp 27026 89
imp 27027 89
all 27028
imp 27029 89
s 26995
= 169 27031
imp 27032 89
all 27033
imp 27034 89
imp 27035 13705
all 27036
all 27037
s 27003
* 27039 5
s 27040
= 20887 27041
imp 27042 89
all 27043
imp 27044 89
* 1 27041
+ 27046 20885
= 17 27047
imp 27048 89
all 27049
imp 27050 89
imp 27051 89
imp 27045 27052
imp 27053 89
imp 27054 89
imp 27038 27055
imp 27056 89
imp 27057 89
imp 466 27058
imp 27059 89
imp 27060 89
all 27061
imp 27062 89
imp 27063 89
all 27064
imp 27065 89
imp 27030 27066
spec 20944 133 20945
spec 27067 313 27068
= 21307 27005
imp 27070 89
all 27071
imp 27072 89
+ 27010 3086
= 17 27074
imp 27075 89
all 27076
imp 27077 89
imp 27078 89
imp 27073 27079
imp 27080 89
imp 27081 89
imp 27002 27082
imp 27083 89
imp 27084 89
imp 466 27085
imp 27086 89
imp 27087 89
all 27088
imp 27089 89
imp 27090 89
all 27091
imp 27092 89
imp 20791 27093
spec 27094 1 3721
mp 19388 27095 3721
mp 26994 27069 27096
subst 26860 2351 26861 26957 27097
subst 26788 26789 148 26830 27098
intro 27099
mp 25656 3721 3721
intro 27101
intro 27102
mp 25658 3721 27103
intro 27104
dne 27105
mp 25656 27100 27106
intro 27107
mp 19388 3721 3721
intro 27109
intro 27110
mp 25658 3721 27111
intro 27112
dne 27113
mp 19388 27108 27114
intro 27115
mp 25659 27116 3721
mp 26752 3721 27117
intro 27118
gen 27119
mp 25661 26713 27120
intro 27121
dne 27122
intro 27123
gen 27124
intro 27125
gen 27126
mp 26536 26664 27127
intro 27128
gen 27129
gen 27130
gen 27131
mp 1327 26495 27132
intro 27133
= 358 3177
imp 27135 89
all 27136
imp 27137 89
+ 3182 127
= 17 27139
imp 27140 89
all 27141
imp 27142 89
imp 27143 89
imp 27138 27144
imp 27145 89
imp 27146 89
imp 3174 27147
imp 27148 89
imp 27149 89
imp 466 27150
imp 27151 89
imp 27152 89
all 27153
imp 27154 89
imp 27155 89
all 27156
imp 27157 89
imp 3202 104
imp 27158 27159
all 27160
all 27161
imp 1248 27162
all 27163
= 358 453
imp 27165 89
all 27166
imp 27167 89
+ 458 127
= 17 27169
imp 27170 89
all 27171
imp 27172 89
imp 27173 89
imp 27168 27174
imp 27175 89
imp 27176 89
imp 1909 27177
imp 27178 89
imp 27179 89
imp 466 27180
imp 27181 89
imp 27182 89
all 27183
imp 27184 89
imp 27185 89
all 27186
imp 27187 89
imp 1920 104
imp 27188 27189
all 27190
all 27191
ind 1248
imp 21828 1131
spec 1133 17 3721
spec 27194 1 27195
mp 1920 27196 3721
subst 1748 1 51 27197 4068
spec 27194 5 27195
mp 27188 27199 3721
subst 402 51 1 27198 27200
intro 27201
intro 27202
gen 27203
gen 27204
mp 27192 27193 27205
= 17 25633
imp 27207 89
imp 13750 27208
imp 27209 89
imp 27210 89
all 27211
imp 20994 17939
imp 27213 89
imp 27214 89
imp 466 27215
imp 27216 89
imp 27217 89
all 27218
imp 27219 89
imp 27220 89
all 27221
imp 27222 89
imp 27223 25657
imp 27224 89
imp 27225 89
all 27226
imp 27227 89
imp 13625 27228
imp 13795 1147
imp 27230 89
imp 27231 89
imp 466 27232
imp 27233 89
imp 27234 89
all 27235
imp 27236 89
imp 27237 89
all 27238
imp 27239 89
imp 13730 26680
imp 27241 89
imp 27242 89
all 27243
imp 27244 89
imp 27240 27245
all 27246
spec 1219 112 3721
spec 27247 17 27248
spec 27229 5 27249
mp 27158 27250 3721
= 17 20720
imp 27252 89
imp 27223 27253
imp 27254 89
imp 27255 89
all 27256
imp 21028 18858
imp 27258 89
imp 27259 89
imp 466 27260
imp 27261 89
imp 27262 89
all 27263
imp 27264 89
imp 27265 89
all 27266
imp 27267 89
imp 27268 26680
imp 27269 89
imp 27270 89
all 27271
imp 27272 89
imp 13686 27273
spec 26709 112 26710
spec 27274 5 27275
mp 13601 27276 3721
* 17 750
= 27278 1
mp 27252 3721 3721
intro 27280
intro 27281
mp 27254 3721 27282
intro 27283
dne 27284
subst 311 17 20720 27285 16414
= 27278 25953
imp 20994 19879
imp 27288 89
imp 27289 89
imp 466 27290
imp 27291 89
imp 27292 89
all 27293
imp 27294 89
imp 27295 89
all 27296
imp 27297 89
= 1589 18588
imp 27299 89
all 27300
imp 27301 89
+ 18593 359
= 17 27303
imp 27304 89
all 27305
imp 27306 89
imp 27307 89
imp 27302 27308
imp 27309 89
imp 27310 89
imp 21028 27311
imp 27312 89
imp 27313 89
imp 466 27314
imp 27315 89
imp 27316 89
all 27317
imp 27318 89
imp 27319 89
all 27320
imp 27321 89
imp 27268 402
imp 27322 27323
imp 21414 104
imp 21074 27325
all 27326
spec 27327 5 3721
spec 27324 1 27328
= 112 486
imp 27330 89
imp 27298 27331
mp 27298 3721 3721
intro 27333
intro 27334
mp 27332 3721 27335
intro 27336
dne 27337
mp 27298 27329 27338
mp 27223 3721 3721
intro 27340
intro 27341
mp 27254 3721 27342
intro 27343
dne 27344
mp 27223 27339 27345
refl 486
law 27347
subst 27287 5 1 27346 27348
subst 27279 20720 17 27286 27349
mp 27330 3721 3721
intro 27351
intro 27352
mp 27332 3721 27353
intro 27354
dne 27355
subst 6398 486 17 27350 27356
mp 16871 3721 27357
intro 27358
gen 27359
mp 27257 27277 27360
intro 27361
dne 27362
mp 37 3721 27363
intro 27364
gen 27365
mp 27212 27251 27366
intro 27367
dne 27368
intro 27369
intro 27370
gen 27371
gen 27372
intro 27373
gen 27374
mp 27164 27206 27375
gen 27376
mp 1250 27134 27377
intro 27378
imp 27212 89
= 112 20720
imp 27381 89
imp 27223 27382
imp 27383 89
imp 27384 89
all 27385
imp 27386 89
* 360 17
s 27388
= 7 27389
imp 27390 89
all 27391
imp 27392 89
* 1 27389
+ 27394 5
= 112 27395
imp 27396 89
all 27397
imp 27398 89
imp 27399 89
imp 27393 27400
imp 27401 89
imp 27402 89
all 27403
= 359 478
imp 27405 89
all 27406
imp 27407 89
imp 27408 89
imp 476 27409
imp 27410 89
imp 27411 89
all 27412
imp 27413 89
all 27414
spec 589 5 3721
spec 27415 1 27416
spec 587 112 27417
= 127 25953
imp 27419 89
imp 27268 27420
imp 27421 89
imp 27422 89
all 27423
imp 27424 89
spec 27423 1 3721
= 127 459
imp 27427 89
all 27428
imp 27429 89
imp 27430 89
imp 457 27431
imp 27432 89
= 750 478
imp 27434 89
all 27435
imp 27436 89
imp 27437 89
imp 476 27438
imp 27439 89
= 750 1258
imp 27441 89
all 27442
imp 27443 89
imp 27444 89
imp 1257 27445
imp 27446 89
imp 27440 27447
imp 1585 27448
all 27449
all 27450
= 169 1591
imp 27452 89
all 27453
imp 27454 89
+ 1596 17
= 127 27456
imp 27457 89
all 27458
imp 27459 89
imp 27460 89
imp 27455 27461
imp 27462 89
imp 27463 89
imp 27451 27464
imp 27465 89
imp 27466 89
imp 27433 27467
imp 27468 89
imp 27469 89
all 27470
imp 27471 89
spec 27221 17 3721
= 451 17096
imp 27474 89
all 27475
imp 27476 89
* 1 17096
+ 27478 51
= 112 27479
imp 27480 89
all 27481
imp 27482 89
imp 27483 89
imp 27477 27484
imp 27485 89
* 489 127
s 27487
= 1165 27488
imp 27489 89
all 27490
imp 27491 89
* 1 27488
+ 27493 1163
= 359 27494
imp 27495 89
all 27496
imp 27497 89
imp 27498 89
imp 27492 27499
imp 27500 89
imp 959 27501
imp 1162 27502
all 27503
all 27504
imp 27505 27403
imp 27506 89
imp 27507 89
imp 27486 27508
imp 27509 89
spec 27470 5 3721
mp 27486 3721 3721
= 380 1414
imp 27513 89
all 27514
imp 27515 89
= 7 630
imp 27517 89
all 27518
imp 27519 89
* 1 630
+ 27521 5
= 750 27522
imp 27523 89
all 27524
imp 27525 89
imp 27526 89
imp 27520 27527
imp 27528 89
* 2096 359
s 27530
= 1253 27531
imp 27532 89
all 27533
imp 27534 89
* 1 27531
+ 27536 1251
= 750 27537
imp 27538 89
all 27539
imp 27540 89
imp 27541 89
imp 27535 27542
imp 27543 89
imp 27529 27544
imp 27516 27545
* 489 750
s 27547
= 2252 27548
imp 27549 89
all 27550
imp 27551 89
* 1 27548
+ 27553 2250
= 757 27554
imp 27555 89
all 27556
imp 27557 89
imp 27558 89
imp 27552 27559
imp 27560 89
imp 766 27561
imp 13631 27562
all 27563
spec 27564 5 3721
spec 27546 1 27565
= 7474 3167
imp 27567 89
all 27568
imp 27569 89
= 380 902
imp 27571 89
all 27572
imp 27573 89
= 12394 5
imp 27575 89
all 27576
imp 27577 89
imp 27578 16837
imp 27574 27579
= 358 17
imp 27581 89
all 27582
imp 27583 89
imp 108 2325
imp 27584 27585
all 27586
spec 125 6 3721
spec 27587 750 27588
spec 27580 1001 27589
mp 1162 27590 3721
spec 102 750 3721
mp 27570 27591 27592
mp 3171 27566 27593
mp 959 27594 3721
intro 27595
intro 27596
gen 27597
gen 27598
mp 27505 3721 27599
mp 27402 27600 3721
intro 27601
mp 27507 27512 27602
intro 27603
mp 27510 27511 27604
intro 27605
mp 27472 27473 27606
intro 27607
mp 27223 3721 27608
* 3175 17
s 27610
= 1090 27611
imp 27612 89
all 27613
imp 27614 89
* 1 27611
+ 27616 1088
= 112 27617
imp 27618 89
all 27619
imp 27620 89
imp 27621 89
imp 27615 27622
imp 27623 89
= 358 27611
imp 27625 89
all 27626
imp 27627 89
+ 27616 127
= 112 27629
imp 27630 89
all 27631
imp 27632 89
imp 27633 89
imp 27628 27634
imp 27635 89
* 13574 112
s 27637
= 1589 27638
imp 27639 89
all 27640
imp 27641 89
* 1 27638
+ 27643 359
= 127 27644
imp 27645 89
all 27646
imp 27647 89
imp 27648 89
imp 27642 27649
imp 27650 89
= 7 27638
imp 27652 89
all 27653
imp 27654 89
+ 27643 5
= 127 27656
imp 27657 89
all 27658
imp 27659 89
imp 27660 89
imp 27655 27661
imp 27662 89
imp 27663 6398
imp 27651 27664
* 13635 127
s 27666
= 169 27667
imp 27668 89
all 27669
imp 27670 89
* 1 27667
+ 27672 17
= 359 27673
imp 27674 89
all 27675
imp 27676 89
imp 27677 89
imp 27671 27678
imp 27679 89
= 7 27667
imp 27681 89
all 27682
imp 27683 89
+ 27672 5
= 359 27685
imp 27686 89
all 27687
imp 27688 89
imp 27689 89
imp 27684 27690
imp 27691 89
imp 27692 104
imp 27680 27693
all 27694
= 169 630
imp 27696 89
all 27697
imp 27698 89
+ 27521 17
= 750 27700
imp 27701 89
all 27702
imp 27703 89
imp 27704 89
imp 27699 27705
imp 27706 89
imp 27529 104
imp 27707 27708
all 27709
all 27710
= 757 704
imp 27712 89
all 27713
imp 27714 89
imp 27715 89
imp 702 27716
imp 27717 89
= 757 830
imp 27719 89
all 27720
imp 27721 89
imp 27722 89
imp 829 27723
imp 27724 89
imp 27725 104
imp 27718 27726
all 27727
all 27728
all 27729
spec 843 17 3721
spec 27730 5 27731
spec 27711 357 27732
spec 27695 112 27733
spec 27665 20720 27734
mp 27636 27735 3721
= 1477 1001
imp 27737 89
all 27738
imp 27739 89
* 1001 112
s 27741
= 7 27742
imp 27743 89
all 27744
imp 27745 89
* 1 27742
+ 27747 5
= 127 27748
imp 27749 89
all 27750
imp 27751 89
imp 27752 89
imp 27746 27753
imp 27754 89
= 972 27638
imp 27756 89
all 27757
imp 27758 89
+ 27643 970
= 127 27760
imp 27761 89
all 27762
imp 27763 89
imp 27764 89
imp 27759 27765
imp 27766 89
imp 27755 27767
imp 27740 27768
imp 3171 27502
all 27770
spec 27771 127 3721
spec 27769 1 27772
spec 92 357 3721
mp 18886 27773 27774
mp 27402 27775 3721
mp 27624 27736 27776
mp 27381 27609 27777
intro 27778
mp 27384 27426 27779
intro 27780
mp 27425 3721 27781
intro 27782
gen 27783
mp 27404 27418 27784
intro 27785
dne 27786
intro 27787
mp 1146 3721 3721
intro 27789
intro 27790
mp 1148 3721 27791
intro 27792
dne 27793
mp 1146 27788 27794
intro 27795
mp 1008 3721 3721
intro 27797
intro 27798
mp 1148 3721 27799
intro 27800
dne 27801
mp 1008 27796 27802
intro 27803
mp 1149 3721 3721
intro 27805
intro 27806
mp 1151 3721 27807
intro 27808
dne 27809
mp 1149 27804 27810
intro 27811
mp 466 3721 3721
intro 27813
intro 27814
mp 1151 3721 27815
intro 27816
dne 27817
mp 466 27812 27818
intro 27819
mp 1152 27820 3721
mp 27387 3721 27821
intro 27822
gen 27823
mp 1154 3721 27824
intro 27825
dne 27826
mp 27380 3721 27827
intro 27828
gen 27829
mp 1157 3721 27830
intro 27831
dne 27832
intro 27833
gen 27834
gen 27835
gen 27836
mp 1220 27379 27837
intro 27838
= 358 17096
imp 27840 89
all 27841
imp 27842 89
+ 27478 127
= 112 27844
imp 27845 89
all 27846
imp 27847 89
imp 27848 89
imp 27843 27849
imp 27850 89
= 7 17096
imp 27852 89
all 27853
imp 27854 89
+ 27478 5
= 112 27856
imp 27857 89
all 27858
imp 27859 89
imp 27860 89
imp 27855 27861
imp 27862 89
imp 27863 1766
imp 27851 27864
= 169 17039
imp 27866 89
all 27867
imp 27868 89
* 1 17039
+ 27870 17
= 127 27871
imp 27872 89
all 27873
imp 27874 89
imp 27875 89
imp 27869 27876
imp 27877 89
= 7 17039
imp 27879 89
all 27880
imp 27881 89
+ 27870 5
= 127 27883
imp 27884 89
all 27885
imp 27886 89
imp 27887 89
imp 27882 27888
imp 27889 89
imp 27890 104
imp 27878 27891
all 27892
= 750 704
imp 27894 89
all 27895
imp 27896 89
imp 27897 89
imp 702 27898
imp 27899 89
= 750 830
imp 27901 89
all 27902
imp 27903 89
imp 27904 89
imp 829 27905
imp 27906 89
imp 27907 104
imp 27900 27908
all 27909
all 27910
all 27911
spec 843 5 3721
spec 27912 1 27913
spec 841 0 27914
spec 27893 17 27915
spec 27865 51 27916
mp 1118 27917 3721
mp 466 27918 3721
intro 27919
mp 1118 3721 3721
intro 27921
intro 27922
mp 1120 3721 27923
intro 27924
dne 27925
mp 1118 27920 27926
intro 27927
mp 1106 3721 3721
intro 27929
intro 27930
mp 1120 3721 27931
intro 27932
dne 27933
mp 1106 27928 27934
intro 27935
mp 1121 3721 3721
intro 27937
intro 27938
mp 1123 3721 27939
intro 27940
dne 27941
mp 1121 27936 27942
intro 27943
mp 1123 3721 27815
intro 27945
dne 27946
mp 466 27944 27947
intro 27948
mp 1124 27949 3721
mp 2540 3721 27950
intro 27951
gen 27952
mp 1126 3721 27953
intro 27954
dne 27955
mp 2642 3721 27956
intro 27957
gen 27958
mp 1129 3721 27959
intro 27960
dne 27961
intro 27962
gen 27963
gen 27964
mp 1134 27839 27965
intro 27966
mp 288 3721 3721
intro 27968
intro 27969
mp 290 3721 27970
intro 27971
dne 27972
mp 274 27973 13929
mp 610 25710 13979
imp 16871 187
+ 385 5
= 27977 359
imp 27978 89
imp 749 27979
imp 27980 89
= 380 750
imp 27982 89
all 27983
imp 27984 89
+ 1358 17
= 27986 750
imp 27987 89
imp 27985 27988
imp 27989 89
= 20073 750
imp 27991 89
imp 18029 27992
imp 27993 89
imp 16891 403
imp 27995 89
imp 27994 27996
imp 27990 27997
= 358 757
imp 27999 89
all 28000
imp 28001 89
+ 1456 112
= 28003 757
imp 28004 89
imp 28002 28005
imp 28006 89
= 25471 757
imp 28008 89
imp 1455 28009
imp 28010 89
= 359 5
imp 1766 89
imp 28012 28013
imp 28014 89
imp 28011 28015
imp 28007 28016
all 28017
+ 2773 17
= 28019 902
imp 28020 89
imp 27574 28021
imp 28022 89
= 4867 902
imp 28024 89
imp 2772 28025
imp 28026 89
imp 23020 403
imp 28028 89
imp 28027 28029
imp 28023 28030
all 28031
all 28032
= 380 935
imp 28034 89
all 28035
imp 28036 89
= 26076 935
imp 28038 89
imp 28037 28039
imp 28040 89
= 11240 935
imp 28042 89
imp 4978 28043
imp 28044 89
imp 28045 405
imp 28041 28046
all 28047
all 28048
all 28049
= 386 1416
imp 28051 89
imp 384 28052
imp 28053 89
= 396 1416
imp 28055 89
imp 394 28056
imp 28057 89
imp 28058 405
imp 28054 28059
all 28060
all 28061
all 28062
all 28063
spec 412 359 3721
spec 28064 127 28065
spec 28050 112 28066
spec 28033 5 28067
spec 28018 17 28068
spec 27998 1 28069
mp 27981 28070 3721
mp 1333 28071 3721
mp 16871 3721 3721
intro 28073
intro 28074
mp 27976 28072 28075
intro 28076
dne 28077
intro 28078
mp 1330 28079 26470
intro 28080
mp 394 28081 26475
intro 28082
mp 1333 28083 3721
mp 16871 3721 28084
intro 28085
gen 28086
mp 1335 27975 28087
intro 28088
dne 28089
intro 28090
mp 281 3721 3721
intro 28092
intro 28093
mp 283 3721 28094
intro 28095
dne 28096
mp 281 28091 28097
intro 28098
mp 278 3721 3721
intro 28100
intro 28101
mp 283 3721 28102
intro 28103
dne 28104
mp 278 28099 28105
intro 28106
mp 284 28107 3721
mp 37 3721 28108
intro 28109
gen 28110
mp 286 27974 28111
intro 28112
dne 28113
mp 104 3721 28114
intro 28115
mp 1069 3721 3721
intro 28117
intro 28118
mp 1080 3721 28119
intro 28120
dne 28121
mp 268 28122 3721
subst 1748 1 0 28123 4068
mp 270 3721 3721
intro 28125
intro 28126
mp 290 3721 28127
intro 28128
dne 28129
mp 268 28130 3721
subst 402 0 1 28124 28131
mp 104 3721 28132
intro 28133
mp 5161 28116 28134
intro 28135
dne 28136
intro 28137
intro 28138
gen 28139
gen 28140
gen 28141
gen 28142
mp 1087 27967 28143
intro 28144
= 380 127
imp 28146 89
all 28147
imp 28148 89
imp 28149 1053
imp 28150 89
= 18472 359
imp 28152 89
all 28153
imp 28154 89
imp 28155 89
imp 18471 28156
imp 28157 89
imp 384 28153
imp 28159 89
imp 16871 89
imp 104 28161
= 358 359
imp 28163 89
all 28164
imp 28165 89
+ 395 112
= 28167 359
imp 28168 89
imp 28166 28169
imp 28170 89
= 1589 750
imp 28172 89
all 28173
imp 28174 89
+ 18615 127
= 28176 750
imp 28177 89
imp 28175 28178
imp 28179 89
imp 6398 89
imp 37 28181
imp 28182 89
imp 25423 28183
imp 28180 28184
= 1477 757
imp 28186 89
all 28187
imp 28188 89
+ 21169 359
= 28190 757
imp 28191 89
imp 28189 28192
imp 28193 89
imp 6203 89
imp 401 28195
imp 28196 89
imp 28011 28197
imp 28194 28198
all 28199
+ 2802 17
= 28201 902
imp 28202 89
imp 27574 28203
imp 28204 89
imp 4886 403
imp 28206 89
imp 28027 28207
imp 28205 28208
all 28209
all 28210
spec 28050 5 28066
spec 28211 112 28212
spec 28200 1 28213
spec 28185 17 28214
mp 28171 28215 3721
mp 28160 28216 3721
mp 28162 28217 28075
intro 28218
dne 28219
intro 28220
mp 384 3721 3721
mp 28152 28222 3721
intro 28223
mp 28160 28221 28224
mp 16871 3721 28225
intro 28226
gen 28227
mp 28154 3721 28228
intro 28229
dne 28230
intro 28231
mp 28155 3721 3721
intro 28233
intro 28234
mp 28157 3721 28235
intro 28236
dne 28237
mp 28155 28232 28238
intro 28239
mp 18471 3721 3721
intro 28241
intro 28242
mp 28157 3721 28243
intro 28244
dne 28245
mp 18471 28240 28246
intro 28247
imp 1328 2548
imp 610 28158
imp 28250 89
imp 28249 28251
mp 28250 3721 3721
intro 28253
intro 28254
mp 28252 3721 28255
intro 28256
dne 28257
mp 610 28258 13979
mp 28158 28248 28259
intro 28260
mp 28149 3721 3721
mp 1052 28262 3721
intro 28263
mp 28151 28261 28264
mp 37 3721 28265
intro 28266
gen 28267
mp 1054 3721 28268
intro 28269
dne 28270
intro 28271
mp 1055 3721 3721
intro 28273
intro 28274
mp 1057 3721 28275
intro 28276
dne 28277
mp 1055 28272 28278
intro 28279
mp 952 3721 3721
intro 28281
intro 28282
mp 1057 3721 28283
intro 28284
dne 28285
mp 952 28280 28286
intro 28287
mp 1059 3721 3721
intro 28289
intro 28290
mp 1061 3721 28291
intro 28292
dne 28293
mp 274 28294 13929
mp 1058 28288 28295
mp 104 3721 28296
intro 28297
mp 312 3721 3721
intro 28299
intro 28300
mp 324 3721 28301
intro 28302
dne 28303
mp 268 28304 3721
subst 1748 1 112 28305 4068
mp 1050 3721 3721
intro 28307
intro 28308
mp 1061 3721 28309
intro 28310
dne 28311
mp 268 28312 3721
subst 402 112 1 28306 28313
mp 104 3721 28314
intro 28315
mp 5161 28298 28316
intro 28317
dne 28318
intro 28319
intro 28320
gen 28321
gen 28322
gen 28323
gen 28324
mp 1068 28145 28325
intro 28326
imp 1158 89
all 28328
imp 28329 89
imp 1046 28330
all 28331
imp 1130 89
all 28333
imp 28334 89
ind 1046
spec 28333 51 3721
mp 520 28337 22901
intro 28338
mp 28335 28336 28339
imp 3202 89
all 28341
imp 28342 89
spec 28341 13491 3721
= 22233 3177
imp 28345 89
all 28346
imp 28347 89
+ 3182 22231
= 17 28349
imp 28350 89
all 28351
imp 28352 89
imp 28353 89
imp 28348 28354
imp 28355 89
imp 28356 89
imp 3174 28357
imp 28358 89
imp 28359 89
imp 466 28360
imp 28361 89
imp 28362 89
all 28363
imp 28364 89
imp 28365 89
all 28366
imp 28367 89
imp 1208 28368
= 13753 1014
imp 28370 89
all 28371
imp 28372 89
+ 1019 13751
= 17 28374
imp 28375 89
all 28376
imp 28377 89
imp 28378 89
imp 28373 28379
imp 28380 89
imp 28381 89
imp 25644 28382
imp 28383 89
imp 28384 89
imp 466 28385
imp 28386 89
imp 28387 89
all 28388
imp 28389 89
imp 28390 89
all 28391
imp 28392 89
imp 1280 28393
all 28394
spec 1042 17 3721
spec 28395 5 28396
spec 28369 1 28397
mp 1000 28398 3721
mp 1039 28344 28399
intro 28400
mp 28343 3721 28401
intro 28402
gen 28403
mp 1045 3721 28404
intro 28405
dne 28406
intro 28407
gen 28408
mp 28332 28340 28409
gen 28410
mp 1048 28327 28411
intro 28412
* 359 757
s 28414
+ 28415 1
= 28416 13576
imp 28417 89
all 28418
imp 28419 89
+ 13581 28414
= 17 28421
imp 28422 89
all 28423
imp 28424 89
imp 28425 89
imp 28420 28426
imp 28427 89
imp 28428 89
imp 13573 28429
imp 28430 89
imp 28431 89
imp 466 28432
imp 28433 89
imp 28434 89
all 28435
imp 28436 89
imp 28437 89
all 28438
imp 28439 89
= 7 627
imp 28441 89
all 28442
imp 28443 89
* 1 627
+ 28445 5
= 750 28446
imp 28447 89
all 28448
imp 28449 89
imp 28450 89
imp 28444 28451
imp 28452 89
imp 28453 485
imp 13570 28454
all 28455
all 28456
imp 28457 89
imp 28428 28458
imp 28459 89
imp 28460 89
all 28461
imp 28462 89
imp 28463 89
all 28464
imp 766 485
imp 13631 28466
all 28467
all 28468
imp 28469 89
imp 13674 28470
imp 28471 89
imp 28472 89
all 28473
imp 28474 89
imp 28475 89
all 28476
imp 28477 89
= 935 904
imp 28479 89
all 28480
imp 28481 89
imp 28482 89
imp 901 28483
imp 28484 89
imp 28485 485
imp 895 28486
all 28487
all 28488
imp 28489 89
imp 891 28490
imp 28491 89
imp 28492 89
all 28493
imp 28494 89
imp 28495 89
all 28496
imp 28497 89
all 28498
all 28499
spec 927 5 3721
spec 28500 1 28501
spec 925 231 28502
spec 28478 26262 28503
* 750 902
s 28505
+ 28506 1
= 28507 13637
imp 28508 89
all 28509
imp 28510 89
+ 13642 28505
= 17 28512
imp 28513 89
all 28514
imp 28515 89
imp 28516 89
imp 28511 28517
imp 28518 89
imp 28519 89
imp 13634 28520
imp 28521 89
imp 28522 89
imp 466 28523
imp 28524 89
imp 28525 89
all 28526
imp 28527 89
imp 28528 89
all 28529
imp 28530 89
imp 20799 13705
all 28532
all 28533
* 757 935
s 28535
+ 28536 1
= 28537 20805
imp 28538 89
all 28539
imp 28540 89
+ 20810 28535
= 17 28542
imp 28543 89
all 28544
imp 28545 89
imp 28546 89
imp 28541 28547
imp 28548 89
imp 28549 89
imp 28534 28550
imp 28551 89
imp 28552 89
imp 466 28553
imp 28554 89
imp 28555 89
all 28556
imp 28557 89
imp 28558 89
all 28559
imp 28560 89
= 112 459
imp 28562 89
all 28563
imp 28564 89
imp 28565 89
imp 457 28566
imp 28567 89
= 359 2257
imp 28569 89
all 28570
imp 28571 89
imp 28572 89
imp 2256 28573
imp 28574 89
imp 27411 28575
imp 13631 28576
all 28577
all 28578
= 112 28512
imp 28580 89
all 28581
imp 28582 89
imp 28583 89
imp 28511 28584
imp 28585 89
imp 28586 89
imp 28579 28587
imp 28588 89
imp 28589 89
imp 28568 28590
imp 28591 89
imp 28592 89
all 28593
imp 28594 89
spec 28559 5 3721
spec 28593 1 3721
= 451 17039
imp 28598 89
all 28599
imp 28600 89
+ 27870 51
= 127 28602
imp 28603 89
all 28604
imp 28605 89
imp 28606 89
imp 28601 28607
imp 28608 89
= 219 1001
imp 28610 89
all 28611
imp 28612 89
= 219 3167
imp 28614 89
all 28615
imp 28616 89
= 7 17017
imp 28618 89
all 28619
imp 28620 89
* 1 17017
+ 28622 5
= 359 28623
imp 28624 89
all 28625
imp 28626 89
imp 28627 89
imp 28621 28628
imp 28629 89
imp 28630 27863
imp 28617 28631
spec 28456 0 3721
spec 28632 51 28633
spec 229 359 3721
mp 28613 28634 28635
mp 28609 28636 3721
mp 466 3721 28637
imp 2537 89
* 489 359
s 28640
= 1253 28641
imp 28642 89
all 28643
imp 28644 89
* 1 28641
+ 28646 1251
= 750 28647
imp 28648 89
all 28649
imp 28650 89
imp 28651 89
imp 28645 28652
imp 28653 89
+ 489 1
= 28655 1414
imp 28656 89
all 28657
imp 28658 89
= 2097 1478
imp 28660 89
all 28661
imp 28662 89
* 2096 750
s 28664
= 7 28665
imp 28666 89
all 28667
imp 28668 89
* 1 28665
+ 28670 5
= 757 28671
imp 28672 89
all 28673
imp 28674 89
imp 28675 89
imp 28669 28676
imp 28677 89
* 2096 127
s 28679
= 7 28680
imp 28681 89
all 28682
imp 28683 89
* 1 28680
+ 28685 5
= 359 28686
imp 28687 89
all 28688
imp 28689 89
imp 28690 89
imp 28684 28691
imp 28692 89
imp 28678 28693
imp 28663 28694
* 1 902
imp 911 28453
imp 20799 28697
all 28698
spec 28699 6 3721
spec 28695 28696 28700
= 2097 6
imp 28702 89
all 28703
imp 28704 89
imp 16837 28705
spec 175 6 3721
spec 28706 757 28707
mp 1585 28708 3721
mp 28659 28701 28709
* 231 750
s 28711
= 7 28712
imp 28713 89
all 28714
imp 28715 89
* 1 28712
+ 28717 5
= 757 28718
imp 28719 89
all 28720
imp 28721 89
imp 28722 89
imp 28716 28723
imp 28724 89
= 2252 28665
imp 28726 89
all 28727
imp 28728 89
+ 28670 2250
= 757 28730
imp 28731 89
all 28732
imp 28733 89
imp 28734 89
imp 28729 28735
imp 28736 89
imp 28725 28737
imp 28037 28738
* 489 757
s 28740
= 13692 28741
imp 28742 89
all 28743
imp 28744 89
* 1 28741
+ 28746 13690
= 902 28747
imp 28748 89
all 28749
imp 28750 89
imp 28751 89
imp 28745 28752
imp 28753 89
imp 911 28754
imp 18583 28755
all 28756
spec 28757 5 3721
spec 28739 1 28758
mp 1585 28759 3721
all 28699
imp 3490 945
all 28762
all 28763
= 380 1478
imp 28765 89
all 28766
imp 28767 89
imp 837 28725
imp 28768 28769
imp 28764 28770
= 169 5052
imp 28772 89
all 28773
imp 28774 89
* 168 935
s 28776
= 7 28777
imp 28778 89
all 28779
imp 28780 89
* 1 28777
+ 28782 5
= 1416 28783
imp 28784 89
all 28785
imp 28786 89
imp 28787 89
imp 28781 28788
imp 28789 89
imp 28790 911
imp 28775 28791
all 28792
all 28793
imp 28453 911
imp 20799 28795
imp 28794 28796
all 28797
* 168 1416
s 28799
= 7 28800
imp 28801 89
all 28802
imp 28803 89
* 1 28800
+ 28805 5
= 1469 28806
imp 28807 89
all 28808
imp 28809 89
imp 28810 89
imp 28804 28811
imp 28812 89
imp 28813 944
imp 749 28814
all 28815
all 28816
imp 766 944
imp 952 28818
imp 28817 28819
all 28820
all 28821
* 168 1469
s 28823
= 7 28824
imp 28825 89
all 28826
imp 28827 89
* 1 28824
+ 28829 5
= 1390 28830
imp 28831 89
all 28832
imp 28833 89
imp 28834 89
imp 28828 28835
imp 28836 89
= 1416 759
imp 28838 89
all 28839
imp 28840 89
imp 28841 89
imp 756 28842
imp 28843 89
imp 28837 28844
imp 749 28845
all 28846
all 28847
= 902 856
imp 28849 89
all 28850
imp 28851 89
imp 28852 89
imp 854 28853
imp 28854 89
imp 28855 28790
imp 952 28856
imp 28848 28857
all 28858
all 28859
all 28860
* 168 1390
s 28862
= 7 28863
imp 28864 89
all 28865
imp 28866 89
* 1 28863
+ 28868 5
= 1648 28869
imp 28870 89
all 28871
imp 28872 89
imp 28873 89
imp 28867 28874
imp 28875 89
imp 28876 766
imp 749 28877
all 28878
all 28879
imp 959 28813
imp 952 28881
imp 28880 28882
all 28883
all 28884
all 28885
all 28886
= 2789 937
imp 28888 89
all 28889
imp 28890 89
imp 28891 89
imp 934 28892
imp 28893 89
imp 28894 766
imp 749 28895
all 28896
all 28897
= 1390 759
imp 28899 89
all 28900
imp 28901 89
imp 28902 89
imp 756 28903
imp 28904 89
imp 959 28905
imp 952 28906
imp 28898 28907
all 28908
all 28909
all 28910
all 28911
all 28912
spec 968 359 3721
spec 28913 127 28914
spec 28887 112 28915
spec 28861 17 28916
spec 28822 3167 28917
spec 28798 5 28918
spec 28771 1 28919
mp 28761 28920 3721
mp 13570 28921 3721
mp 485 28922 3721
mp 28453 28760 28923
mp 28654 28710 28924
intro 28925
= 25 902
imp 28927 89
all 28928
imp 28929 89
imp 403 16837
imp 121 28931
spec 210 5 3721
spec 28932 757 28933
spec 10015 757 10016
mp 13570 28935 3721
mp 28930 28934 28936
mp 28639 28937 3721
mp 1585 28926 28938
mp 1265 3721 28939
intro 28940
* 17 1416
s 28942
+ 28943 1
* 21921 127
s 28945
= 28944 28946
imp 28947 89
all 28948
imp 28949 89
* 1 28946
+ 28951 28942
= 359 28952
imp 28953 89
all 28954
imp 28955 89
imp 28956 89
imp 28950 28957
imp 28958 89
subst 331 5 757 3721 16442
* 3494 127
s 28961
= 2252 28962
imp 28963 89
all 28964
imp 28965 89
* 1 28962
+ 28967 2250
= 359 28968
imp 28969 89
all 28970
imp 28971 89
imp 28972 89
imp 28966 28973
imp 28974 89
* 1414 112
s 28976
= 7 28977
imp 28978 89
all 28979
imp 28980 89
* 1 28977
+ 28982 5
= 127 28983
imp 28984 89
all 28985
imp 28986 89
imp 28987 89
imp 28981 28988
imp 28989 89
= 6130 28977
imp 28991 89
all 28992
imp 28993 89
+ 28982 757
= 127 28995
imp 28996 89
all 28997
imp 28998 89
imp 28999 89
imp 28994 29000
imp 29001 89
* 1478 127
s 29003
= 1415 29004
imp 29005 89
all 29006
imp 29007 89
* 1 29004
+ 29009 902
= 359 29010
imp 29011 89
all 29012
imp 29013 89
imp 29014 89
imp 29008 29015
imp 29016 89
= 7 29004
imp 29018 89
all 29019
imp 29020 89
+ 29009 5
= 359 29022
imp 29023 89
all 29024
imp 29025 89
imp 29026 89
imp 29021 29027
imp 29028 89
imp 29029 23051
imp 29017 29030
* 1417 359
s 29032
= 169 29033
imp 29034 89
all 29035
imp 29036 89
* 1 29033
+ 29038 17
= 750 29039
imp 29040 89
all 29041
imp 29042 89
imp 29043 89
imp 29037 29044
imp 29045 89
= 7 29033
imp 29047 89
all 29048
imp 29049 89
+ 29038 5
= 750 29051
imp 29052 89
all 29053
imp 29054 89
imp 29055 89
imp 29050 29056
imp 29057 89
imp 29058 104
imp 29046 29059
all 29060
= 169 28712
imp 29062 89
all 29063
imp 29064 89
+ 28717 17
= 757 29066
imp 29067 89
all 29068
imp 29069 89
imp 29070 89
imp 29065 29071
imp 29072 89
imp 28725 104
imp 29073 29074
all 29075
all 29076
= 902 704
imp 29078 89
all 29079
imp 29080 89
imp 29081 89
imp 702 29082
imp 29083 89
= 902 830
imp 29085 89
all 29086
imp 29087 89
imp 29088 89
imp 829 29089
imp 29090 89
imp 29091 104
imp 29084 29092
all 29093
all 29094
all 29095
spec 843 112 3721
spec 29096 17 29097
spec 29077 757 29098
spec 29061 750 29099
spec 29031 1 29100
* 1414 359
s 29102
= 6130 29103
imp 29104 89
all 29105
imp 29106 89
* 1 29103
+ 29108 757
= 750 29109
imp 29110 89
all 29111
imp 29112 89
imp 29113 89
imp 29107 29114
imp 29115 89
= 1415 1414
imp 29117 89
all 29118
imp 29119 89
= 2738 1478
imp 29121 89
all 29122
imp 29123 89
* 1478 750
s 29125
= 7 29126
imp 29127 89
all 29128
imp 29129 89
* 1 29126
+ 29131 5
= 757 29132
imp 29133 89
all 29134
imp 29135 89
imp 29136 89
imp 29130 29137
imp 29138 89
imp 29139 29029
imp 29124 29140
spec 28699 757 3721
spec 29141 750 29142
spec 92 3167 3721
mp 29120 29143 29144
mp 29116 29145 3721
mp 29002 29101 29146
= 169 667
imp 29148 89
all 29149
imp 29150 89
* 1 667
+ 29152 17
= 359 29153
imp 29154 89
all 29155
imp 29156 89
imp 29157 89
imp 29151 29158
imp 29159 89
subst 29160 5 757 3721 3721
mp 28990 29147 29161
subst 28975 750 1 29162 3721
subst 28959 757 5 28960 29163
mp 1265 3721 29164
intro 29165
mp 28639 28941 29166
intro 29167
dne 29168
intro 29169
intro 29170
gen 29171
gen 29172
mp 13573 3721 29173
mp 28428 29174 3721
intro 29175
mp 28431 28638 29176
intro 29177
mp 28434 28597 29178
intro 29179
mp 28595 28596 29180
intro 29181
intro 29182
mp 28457 3721 3721
intro 29184
intro 29185
mp 28459 3721 29186
intro 29187
dne 29188
mp 28457 29183 29189
intro 29190
mp 28428 3721 3721
intro 29192
intro 29193
mp 28459 3721 29194
intro 29195
dne 29196
mp 28428 29191 29197
intro 29198
mp 28460 29199 3721
mp 28561 3721 29200
intro 29201
gen 29202
mp 28462 3721 29203
intro 29204
dne 29205
mp 28531 3721 29206
intro 29207
gen 29208
mp 28465 28504 29209
intro 29210
dne 29211
intro 29212
mp 891 3721 3721
intro 29214
intro 29215
mp 990 3721 29216
intro 29217
dne 29218
mp 891 29213 29219
intro 29220
mp 988 3721 3721
intro 29222
intro 29223
mp 990 3721 29224
intro 29225
dne 29226
mp 988 29221 29227
intro 29228
mp 991 3721 3721
intro 29230
intro 29231
mp 993 3721 29232
intro 29233
dne 29234
mp 991 29229 29235
intro 29236
mp 993 3721 27815
intro 29238
dne 29239
mp 466 29237 29240
intro 29241
mp 994 29242 3721
mp 28440 3721 29243
intro 29244
gen 29245
mp 996 3721 29246
intro 29247
dne 29248
mp 13566 3721 29249
intro 29250
gen 29251
mp 999 3721 29252
intro 29253
dne 29254
intro 29255
gen 29256
gen 29257
gen 29258
mp 1043 28413 29259
intro 29260
* 231 757
s 29262
= 7 29263
imp 29264 89
all 29265
imp 29266 89
* 1 29263
+ 29268 5
= 902 29269
imp 29270 89
all 29271
imp 29272 89
imp 29273 89
imp 29267 29274
imp 29275 89
imp 29276 89
all 29277
imp 944 89
all 29279
imp 29280 89
= 1416 478
imp 29282 89
all 29283
imp 29284 89
imp 29285 89
imp 476 29286
imp 29287 89
imp 29288 89
all 29289
imp 29290 89
all 29291
spec 589 750 3721
spec 29292 359 29293
spec 29281 5 29294
= 169 29263
imp 29296 89
all 29297
imp 29298 89
+ 29268 17
= 902 29300
imp 29301 89
all 29302
imp 29303 89
imp 29304 89
imp 29299 29305
imp 29306 89
* 357 902
s 29308
= 7 29309
imp 29310 89
all 29311
imp 29312 89
* 1 29309
+ 29314 5
= 935 29315
imp 29316 89
all 29317
imp 29318 89
imp 29319 89
imp 29313 29320
imp 29321 89
* 357 750
s 29323
= 169 29324
imp 29325 89
all 29326
imp 29327 89
* 1 29324
+ 29329 17
= 757 29330
imp 29331 89
all 29332
imp 29333 89
imp 29334 89
imp 29328 29335
imp 29336 89
= 7 29324
imp 29338 89
all 29339
imp 29340 89
+ 29329 5
= 757 29342
imp 29343 89
all 29344
imp 29345 89
imp 29346 89
imp 29341 29347
imp 29348 89
imp 29349 104
imp 29337 29350
* 360 757
s 29352
= 169 29353
imp 29354 89
all 29355
imp 29356 89
* 1 29353
+ 29358 17
= 902 29359
imp 29360 89
all 29361
imp 29362 89
imp 29363 89
imp 29357 29364
imp 29365 89
= 7 29353
imp 29367 89
all 29368
imp 29369 89
+ 29358 5
= 902 29371
imp 29372 89
all 29373
imp 29374 89
imp 29375 89
imp 29370 29376
imp 29377 89
imp 29378 104
imp 29366 29379
all 29380
* 231 902
s 29382
= 169 29383
imp 29384 89
all 29385
imp 29386 89
* 1 29383
+ 29388 17
= 935 29389
imp 29390 89
all 29391
imp 29392 89
imp 29393 89
imp 29387 29394
imp 29395 89
= 7 29383
imp 29397 89
all 29398
imp 29399 89
+ 29388 5
= 935 29401
imp 29402 89
all 29403
imp 29404 89
imp 29405 89
imp 29400 29406
imp 29407 89
imp 29408 104
imp 29396 29409
all 29410
all 29411
= 1416 704
imp 29413 89
all 29414
imp 29415 89
imp 29416 89
imp 702 29417
imp 29418 89
= 1416 830
imp 29420 89
all 29421
imp 29422 89
imp 29423 89
imp 829 29424
imp 29425 89
imp 29426 104
imp 29419 29427
all 29428
all 29429
all 29430
spec 843 359 3721
spec 29431 127 29432
spec 29412 17 29433
spec 29381 1 29434
spec 29351 5 29435
imp 29322 29349
imp 28166 29437
imp 895 28791
all 29439
spec 29440 17 3721
spec 29438 1 29441
mp 28149 29442 3721
mp 29276 29443 3721
mp 27529 29436 29444
mp 27707 29445 3721
subst 29322 1 5 29446 3721
mp 29307 3721 29447
intro 29448
gen 29449
mp 29278 29295 29450
intro 29451
dne 29452
intro 29453
intro 29454
intro 29455
gen 29456
gen 29457
gen 29458
gen 29459
gen 29460
gen 29461
gen 29462
mp 969 29261 29463
intro 29464
imp 614 556
imp 223 29466
all 29467
+ 359 17
+ 29469 1
= 29470 5
imp 29471 89
all 29472
imp 29473 89
imp 29474 89
imp 29468 29475
imp 29476 89
imp 29477 89
imp 223 29478
imp 29479 89
imp 29480 89
all 29481
+ 750 112
+ 29483 1
= 29484 5
imp 29485 89
all 29486
imp 29487 89
imp 29488 89
imp 559 29489
imp 29490 89
imp 29491 89
imp 223 29492
imp 29493 89
imp 29494 89
all 29495
imp 29496 89
spec 569 113 3721
spec 29497 5 29498
imp 944 485
imp 1162 29500
all 29501
all 29502
imp 29503 89
imp 1232 29504
imp 29505 89
imp 29506 89
all 29507
imp 29508 89
imp 29509 89
all 29510
imp 29511 89
imp 911 863
imp 895 29513
all 29514
all 29515
imp 29516 89
all 29517
imp 2296 556
imp 223 29519
all 29520
imp 944 863
imp 1162 29522
all 29523
all 29524
imp 29525 89
all 29526
imp 29527 89
imp 19243 29528
imp 29521 29529
imp 223 29530
= 7474 5
imp 29532 89
all 29533
imp 29534 89
imp 28790 863
imp 749 29536
all 29537
all 29538
imp 29539 89
all 29540
imp 29541 89
imp 29535 29542
imp 559 29543
imp 223 29544
all 29545
= 1469 759
imp 29547 89
all 29548
imp 29549 89
imp 29550 89
imp 756 29551
imp 29552 89
imp 29553 863
imp 749 29554
all 29555
all 29556
imp 29557 89
all 29558
imp 29559 89
imp 27578 29560
imp 559 29561
imp 223 29562
all 29563
all 29564
spec 876 127 3721
spec 29565 112 29566
spec 29546 17 29567
spec 29531 1 29568
mp 223 29569 3721
mp 29468 29570 3721
= 2244 29469
imp 29572 89
all 29573
imp 29574 89
= 7406 29483
imp 29576 89
all 29577
imp 29578 89
imp 29488 19243
imp 29579 29580
= 7474 17
imp 29582 89
all 29583
imp 29584 89
imp 108 29535
imp 29585 29586
all 29587
spec 125 127 3721
spec 29588 3764 29589
spec 29581 1 29590
= 3764 3764
spec 29573 5 3721
refl 3764
law 29594
mp 29592 29593 29595
intro 29596
mp 29575 29591 29597
mp 29474 29598 3721
mp 12964 29571 29599
imp 28790 485
imp 1585 29601
all 29602
all 29603
imp 29604 89
imp 1604 29605
imp 29606 89
imp 29607 89
all 29608
imp 29609 89
imp 29610 89
all 29611
imp 29612 89
* 360 112
s 29614
= 358 29615
imp 29616 89
all 29617
imp 29618 89
* 1 29615
+ 29620 127
= 5 29621
imp 29622 89
all 29623
imp 29624 89
imp 29625 89
imp 29619 29626
imp 29627 89
= 127 28446
imp 29629 89
all 29630
imp 29631 89
imp 29632 89
imp 28444 29633
imp 29634 89
= 112 28446
imp 29636 89
all 29637
imp 29638 89
imp 29639 89
imp 28444 29640
imp 29641 89
imp 29635 29642
imp 1162 29643
all 29644
all 29645
imp 29646 89
imp 29628 29647
imp 29648 89
imp 29649 89
all 29650
imp 2296 662
imp 223 29652
all 29653
imp 18639 735
imp 223 29655
all 29656
* 1001 127
s 29658
= 169 29659
imp 29660 89
all 29661
imp 29662 89
* 1 29659
+ 29664 17
= 5 29665
imp 29666 89
all 29667
imp 29668 89
imp 29669 89
imp 29663 29670
imp 29671 89
= 359 759
imp 29673 89
all 29674
imp 29675 89
imp 29676 89
imp 756 29677
imp 29678 89
imp 29679 773
imp 1585 29680
all 29681
all 29682
imp 29683 89
imp 29672 29684
imp 29685 89
imp 29686 89
all 29687
imp 29688 89
imp 552 29689
imp 29657 29690
imp 274 29691
imp 552 618
imp 223 29693
all 29694
= 5 27700
imp 29696 89
all 29697
imp 29698 89
imp 29699 89
imp 27699 29700
imp 29701 89
= 750 904
imp 29703 89
all 29704
imp 29705 89
imp 29706 89
imp 901 29707
imp 29708 89
= 112 904
imp 29710 89
all 29711
imp 29712 89
imp 29713 89
imp 901 29714
imp 29715 89
imp 29709 29716
imp 749 29717
all 29718
all 29719
imp 29720 89
imp 29702 29721
imp 29722 89
imp 29723 89
all 29724
imp 29725 89
imp 614 29726
imp 29695 29727
imp 610 29728
all 29729
spec 789 1 3721
spec 788 5 29731
spec 29730 112 29732
spec 29692 17 29733
mp 301 29734 3721
mp 29654 29735 3721
= 29484 17
imp 29737 89
all 29738
imp 29739 89
= 113 29483
imp 29741 89
all 29742
imp 29743 89
+ 757 127
= 128 29745
imp 29746 89
all 29747
imp 29748 89
+ 29745 1
= 29750 5
imp 29751 89
all 29752
imp 29753 89
imp 29754 848
imp 29749 29755
spec 19252 29469 19253
spec 29756 5 29757
+ 17 359
= 29759 29469
spec 29742 359 3721
spec 3755 359 3756
mp 29760 29761 29762
intro 29763
mp 29744 29758 29764
mp 29740 29765 3721
mp 117 29736 29766
imp 28813 485
imp 17920 29768
all 29769
all 29770
imp 29771 89
imp 18553 29772
imp 29773 89
imp 29774 89
all 29775
imp 29776 89
imp 29777 89
all 29778
imp 29779 89
spec 29778 1 3721
imp 944 29642
imp 1162 29782
all 29783
all 29784
imp 29785 89
imp 29628 29786
imp 29787 89
spec 29608 17 3721
mp 29628 3721 3721
= 359 28718
imp 29791 89
all 29792
imp 29793 89
imp 29794 89
imp 28716 29795
imp 29796 89
= 127 28718
imp 29798 89
all 29799
imp 29800 89
imp 29801 89
imp 28716 29802
imp 29803 89
imp 29797 29804
imp 27574 29805
= 359 904
imp 29807 89
all 29808
imp 29809 89
imp 29810 89
imp 901 29811
imp 29812 89
imp 29709 29813
imp 17920 29814
all 29815
spec 29816 5 3721
spec 29806 1 29817
mp 1162 29818 3721
* 231 935
s 29820
= 7 29821
imp 29822 89
all 29823
imp 29824 89
* 1 29821
+ 29826 5
= 1416 29827
imp 29828 89
all 29829
imp 29830 89
imp 29831 89
imp 29825 29832
imp 29833 89
imp 29834 29797
imp 27574 29835
imp 28813 29709
imp 17920 29837
all 29838
spec 29839 5 3721
spec 29836 1 29840
mp 1162 29841 3721
mp 944 29842 3721
mp 29635 29819 29843
intro 29844
intro 29845
gen 29846
gen 29847
mp 29785 29790 29848
intro 29849
mp 29788 29789 29850
intro 29851
mp 29610 29781 29852
intro 29853
intro 29854
mp 29646 3721 3721
intro 29856
intro 29857
mp 29648 3721 29858
intro 29859
dne 29860
mp 29646 29855 29861
intro 29862
intro 29790
intro 29864
mp 29648 3721 29865
intro 29866
dne 29867
mp 29628 29863 29868
intro 29869
mp 29649 29870 3721
mp 29780 3721 29871
intro 29872
gen 29873
mp 29651 29767 29874
intro 29875
dne 29876
mp 29613 3721 29877
intro 29878
gen 29879
mp 29518 29600 29880
intro 29881
dne 29882
intro 29883
mp 29474 3721 3721
intro 29885
intro 29886
mp 29476 3721 29887
intro 29888
dne 29889
mp 29474 29884 29890
intro 29891
mp 29468 3721 3721
intro 29893
intro 29894
mp 29476 3721 29895
intro 29896
dne 29897
mp 29468 29892 29898
intro 29899
mp 29477 3721 3721
intro 29901
intro 29902
mp 29479 3721 29903
intro 29904
dne 29905
mp 29477 29900 29906
intro 29907
intro 22835
intro 29909
mp 29479 3721 29910
intro 29911
dne 29912
mp 223 29908 29913
intro 29914
mp 29480 29915 3721
mp 29512 3721 29916
intro 29917
gen 29918
mp 29482 29499 29919
intro 29920
dne 29921
gen 29922
gen 29923
gen 29924
gen 29925
mp 928 29465 29926
intro 29927
imp 911 29642
imp 18471 29929
all 29930
all 29931
imp 29932 89
all 29933
imp 29934 89
imp 552 29935
all 29936
= 25 17
imp 29938 89
all 29939
imp 29940 89
spec 29936 5 3721
spec 92 5 3721
mp 29941 29942 29943
intro 29944
= 169 357
imp 29946 89
all 29947
imp 29948 89
imp 29949 29929
all 29950
all 29951
imp 29952 89
all 29953
imp 29954 89
imp 253 29955
imp 29936 29956
all 29957
= 2 17
imp 29959 89
all 29960
imp 29961 89
imp 470 864
all 29963
all 29964
imp 29965 89
all 29966
imp 29967 89
imp 29962 29968
ind 29936
= 0 478
imp 29971 89
all 29972
imp 29973 89
imp 29974 89
imp 476 29975
imp 29976 89
imp 28453 29977
imp 470 29978
all 29979
all 29980
spec 29966 0 3721
= 169 17
imp 29983 89
all 29984
imp 29985 89
spec 181 5 3721
= 380 0
imp 29988 89
all 29989
imp 29990 89
imp 97 16837
imp 29991 29992
spec 27587 0 27588
spec 29993 5 29994
mp 470 29995 3721
spec 97 5 3721
mp 29962 29996 29997
mp 29986 29987 29998
intro 29999
dne 30000
intro 30001
intro 30002
gen 30003
gen 30004
mp 29981 29982 30005
intro 30006
intro 30007
mp 29969 29970 30008
= 169 360
imp 30010 89
all 30011
imp 30012 89
imp 944 773
imp 30013 30014
all 30015
all 30016
imp 30017 89
all 30018
imp 30019 89
imp 28725 89
all 30021
imp 911 89
all 30023
imp 30024 89
= 935 478
imp 30026 89
all 30027
imp 30028 89
imp 30029 89
imp 476 30030
imp 30031 89
imp 30032 89
all 30033
imp 30034 89
all 30035
spec 589 359 3721
spec 30036 127 30037
spec 30025 5 30038
imp 28790 29716
imp 1005 30040
all 30041
all 30042
imp 30043 89
all 30044
imp 30045 89
* 357 359
s 30047
= 169 30048
imp 30049 89
all 30050
imp 30051 89
* 1 30048
+ 30053 17
= 5 30054
imp 30055 89
all 30056
imp 30057 89
imp 30058 89
imp 30052 30059
imp 30060 89
imp 29813 29716
imp 895 30062
all 30063
all 30064
imp 30065 89
imp 30061 30066
imp 30067 89
imp 30068 89
all 30069
= 59 750
imp 30071 89
all 30072
imp 30073 89
imp 2296 30074
imp 223 30075
all 30076
* 360 750
s 30078
= 169 30079
imp 30080 89
all 30081
imp 30082 89
* 1 30079
+ 30084 17
= 5 30085
imp 30086 89
all 30087
imp 30088 89
imp 30089 89
imp 30083 30090
imp 30091 89
= 750 937
imp 30093 89
all 30094
imp 30095 89
imp 30096 89
imp 934 30097
imp 30098 89
= 112 937
imp 30100 89
all 30101
imp 30102 89
imp 30103 89
imp 934 30104
imp 30105 89
imp 30099 30106
imp 1162 30107
all 30108
all 30109
imp 30110 89
imp 30092 30111
imp 30112 89
imp 30113 89
all 30114
imp 30115 89
imp 2296 30116
imp 30077 30117
imp 2230 30118
= 59 757
imp 30120 89
all 30121
imp 30122 89
imp 552 30123
imp 223 30124
all 30125
= 5 29300
imp 30127 89
all 30128
imp 30129 89
imp 30130 89
imp 29299 30131
imp 30132 89
= 757 28783
imp 30134 89
all 30135
imp 30136 89
imp 30137 89
imp 28781 30138
imp 30139 89
= 112 28783
imp 30141 89
all 30142
imp 30143 89
imp 30144 89
imp 28781 30145
imp 30146 89
imp 30140 30147
imp 749 30148
all 30149
all 30150
imp 30151 89
imp 30133 30152
imp 30153 89
imp 30154 89
all 30155
imp 30156 89
imp 18639 30157
imp 30126 30158
imp 1451 30159
all 30160
= 902 759
imp 30162 89
all 30163
imp 30164 89
imp 30165 89
imp 756 30166
imp 30167 89
imp 30168 773
imp 749 30169
all 30170
all 30171
imp 30172 89
imp 745 30173
imp 30174 89
imp 30175 89
all 30176
imp 30177 89
imp 552 30178
imp 738 30179
imp 274 30180
all 30181
all 30182
spec 789 5 3721
spec 30183 112 30184
spec 30161 17 30185
spec 30119 1 30186
mp 610 30187 3721
imp 18665 30074
imp 223 30189
spec 30190 1 3721
mp 223 30191 3721
imp 12964 108
imp 19453 30193
spec 124 112 22447
spec 30194 359 30195
mp 614 30196 3721
mp 19239 30197 3721
mp 18639 30192 30198
intro 30199
intro 30200
gen 30201
mp 621 30188 30202
= 7474 127
imp 30204 89
all 30205
imp 30206 89
imp 27578 108
imp 28930 30208
spec 124 750 22447
spec 30209 112 30210
* 357 757
s 30212
= 7 30213
imp 30214 89
all 30215
imp 30216 89
* 1 30213
+ 30218 5
= 902 30219
imp 30220 89
all 30221
imp 30222 89
imp 30223 89
imp 30217 30224
imp 30225 89
imp 30226 18933
imp 944 18976
all 30228
= 8 1416
imp 30230 89
all 30231
imp 30232 89
imp 29288 30233
all 30234
all 30235
spec 794 750 3721
spec 30236 359 30237
spec 30229 17 30238
spec 30227 1 30239
mp 28725 30240 3721
mp 18665 30211 30241
mp 30207 30242 3721
mp 614 30203 30243
imp 28813 30106
imp 3171 30245
all 30246
all 30247
imp 30248 89
all 30249
imp 30250 89
spec 30249 1 3721
imp 2545 89
= 380 757
imp 30254 89
all 30255
imp 30256 89
= 750 29401
imp 30258 89
all 30259
imp 30260 89
imp 30261 89
imp 29400 30262
imp 30263 89
= 127 29401
imp 30265 89
all 30266
imp 30267 89
imp 30268 89
imp 29400 30269
imp 30270 89
imp 30264 30271
imp 30257 30272
= 359 28783
imp 30274 89
all 30275
imp 30276 89
imp 30277 89
imp 28781 30278
imp 30279 89
imp 30140 30280
imp 1585 30281
all 30282
spec 30283 5 3721
spec 30273 1 30284
mp 895 30285 3721
* 231 1416
s 30287
= 7 30288
imp 30289 89
all 30290
imp 30291 89
* 1 30288
+ 30293 5
= 1469 30294
imp 30295 89
all 30296
imp 30297 89
imp 30298 89
imp 30292 30299
imp 30300 89
imp 30301 30264
imp 30257 30302
imp 28837 30140
imp 1585 30304
all 30305
spec 30306 5 3721
spec 30303 1 30307
mp 895 30308 3721
mp 28790 30309 3721
mp 29813 30286 30310
intro 30311
spec 28932 359 28933
spec 10015 359 10016
mp 1005 30314 3721
mp 19263 30313 30315
mp 30253 30316 3721
mp 895 30312 30317
mp 29716 3721 30318
intro 30319
* 6 902
s 30321
= 169 30322
imp 30323 89
all 30324
imp 30325 89
* 1 30322
+ 30327 17
= 127 30328
imp 30329 89
all 30330
imp 30331 89
imp 30332 89
imp 30326 30333
imp 30334 89
subst 331 5 359 3721 16442
* 1001 935
s 30337
= 7 30338
imp 30339 89
all 30340
imp 30341 89
* 1 30338
+ 30343 5
= 1416 30344
imp 30345 89
all 30346
imp 30347 89
imp 30348 89
imp 30342 30349
imp 30350 89
* 3167 902
s 30352
= 7 30353
imp 30354 89
all 30355
imp 30356 89
* 1 30353
+ 30358 5
= 127 30359
imp 30360 89
all 30361
imp 30362 89
imp 30363 89
imp 30357 30364
imp 30365 89
= 358 30338
imp 30367 89
all 30368
imp 30369 89
+ 30343 127
= 1416 30371
imp 30372 89
all 30373
imp 30374 89
imp 30375 89
imp 30370 30376
imp 30377 89
* 3167 1416
s 30379
= 1589 30380
imp 30381 89
all 30382
imp 30383 89
* 1 30380
+ 30385 359
= 1469 30386
imp 30387 89
all 30388
imp 30389 89
imp 30390 89
imp 30384 30391
imp 30392 89
= 7 30380
imp 30394 89
all 30395
imp 30396 89
+ 30385 5
= 1469 30398
imp 30399 89
all 30400
imp 30401 89
imp 30402 89
imp 30397 30403
imp 30404 89
imp 30405 6398
imp 30393 30406
* 1414 1469
s 30408
= 169 30409
imp 30410 89
all 30411
imp 30412 89
* 1 30409
+ 30414 17
= 1390 30415
imp 30416 89
all 30417
imp 30418 89
imp 30419 89
imp 30413 30420
imp 30421 89
= 7 30409
imp 30423 89
all 30424
imp 30425 89
+ 30414 5
= 1390 30427
imp 30428 89
all 30429
imp 30430 89
imp 30431 89
imp 30426 30432
imp 30433 89
imp 30434 104
imp 30422 30435
all 30436
* 231 1390
s 30438
= 169 30439
imp 30440 89
all 30441
imp 30442 89
* 1 30439
+ 30444 17
= 1648 30445
imp 30446 89
all 30447
imp 30448 89
imp 30449 89
imp 30443 30450
imp 30451 89
= 7 30439
imp 30453 89
all 30454
imp 30455 89
+ 30444 5
= 1648 30457
imp 30458 89
all 30459
imp 30460 89
imp 30461 89
imp 30456 30462
imp 30463 89
imp 30464 104
imp 30452 30465
all 30466
all 30467
= 2789 704
imp 30469 89
all 30470
imp 30471 89
imp 30472 89
imp 702 30473
imp 30474 89
= 2789 830
imp 30476 89
all 30477
imp 30478 89
imp 30479 89
imp 829 30480
imp 30481 89
imp 30482 104
imp 30475 30483
all 30484
all 30485
all 30486
spec 843 935 3721
spec 30487 902 30488
spec 30468 359 30489
spec 30437 112 30490
spec 30407 1 30491
mp 30378 30492 3721
mp 30351 30493 3721
subst 30366 112 1 30494 3721
intro 30495
* 6 1416
s 30497
= 169 30498
imp 30499 89
all 30500
imp 30501 89
* 1 30498
+ 30503 17
= 1469 30504
imp 30505 89
all 30506
imp 30507 89
imp 30508 89
imp 30502 30509
imp 30510 89
subst 2563 359 5 30336 12392
subst 30511 5 359 30512 3721
mp 30351 30496 30513
subst 30335 359 5 30336 30514
mp 29716 3721 30515
intro 30516
mp 30253 30320 30517
intro 30518
dne 30519
intro 30520
intro 30521
gen 30522
gen 30523
mp 30043 30252 30524
intro 30525
intro 30526
mp 30065 3721 3721
intro 30528
intro 30529
mp 30067 3721 30530
intro 30531
dne 30532
mp 30065 30527 30533
intro 30534
mp 30061 3721 3721
intro 30536
intro 30537
mp 30067 3721 30538
intro 30539
dne 30540
mp 30061 30535 30541
intro 30542
mp 30068 30543 3721
mp 30251 3721 30544
intro 30545
gen 30546
mp 30070 30244 30547
intro 30548
dne 30549
mp 30046 3721 30550
intro 30551
gen 30552
mp 30022 30039 30553
intro 30554
dne 30555
mp 30020 3721 30556
intro 30557
gen 30558
mp 29934 22757 30559
intro 30560
dne 30561
intro 30562
= 25 168
imp 30564 89
all 30565
imp 30566 89
imp 186 108
imp 30567 30568
spec 124 193 22447
spec 30569 17 30570
spec 102 1 3721
mp 102 30571 30572
mp 253 30573 3721
mp 552 30563 30574
intro 30575
intro 30576
gen 30577
mp 29958 30009 30578
mp 29937 29945 30579
intro 30580
intro 30581
intro 30582
gen 30583
gen 30584
gen 30585
gen 30586
mp 877 29928 30587
intro 30588
+ 712 5
= 30590 359
imp 30591 89
all 30592
imp 30593 89
imp 30594 89
imp 829 30595
imp 30596 89
+ 712 17
= 30598 359
imp 30599 89
all 30600
imp 30601 89
imp 30602 89
imp 702 30603
imp 30604 89
= 380 30048
imp 30606 89
all 30607
imp 30608 89
* 30048 1
+ 30610 112
= 30611 750
imp 30612 89
all 30613
imp 30614 89
imp 30615 89
imp 30609 30616
imp 30617 89
= 7 30048
imp 30619 89
all 30620
imp 30621 89
+ 30610 5
= 30623 750
imp 30624 89
all 30625
imp 30626 89
imp 30627 89
imp 30622 30628
imp 30629 89
imp 30630 402
imp 30618 30631
* 30079 1
+ 30633 17
= 30634 757
imp 30635 89
all 30636
imp 30637 89
imp 30638 89
imp 30083 30639
imp 30640 89
= 7 30079
imp 30642 89
all 30643
imp 30644 89
+ 30633 5
= 30646 757
imp 30647 89
all 30648
imp 30649 89
imp 30650 89
imp 30645 30651
imp 30652 89
imp 30653 104
imp 30641 30654
all 30655
= 800 902
imp 30657 89
all 30658
imp 30659 89
imp 30660 89
imp 799 30661
imp 30662 89
= 237 902
imp 30664 89
all 30665
imp 30666 89
imp 30667 89
imp 235 30668
imp 30669 89
imp 30670 104
imp 30663 30671
all 30672
all 30673
spec 819 127 3721
spec 30674 471 30675
spec 30656 5 30676
spec 30632 1 30677
+ 30053 5
= 750 30679
imp 30680 89
all 30681
imp 30682 89
imp 30683 89
imp 30622 30684
imp 30685 89
imp 30686 30630
* 752 1
+ 30688 5
= 30689 757
imp 30690 89
all 30691
imp 30692 89
imp 30693 89
imp 756 30694
imp 30695 89
imp 766 30696
all 30697
= 902 478
imp 30699 89
all 30700
imp 30701 89
imp 30702 89
imp 476 30703
imp 30704 89
= 572 902
imp 30706 89
all 30707
imp 30708 89
imp 30709 89
imp 476 30710
imp 30711 89
imp 30705 30712
all 30713
all 30714
spec 824 127 3721
spec 30715 112 30716
spec 30698 17 30717
spec 30687 5 30718
mp 711 30719 3721
mp 30605 30678 30720
spec 30687 1 30718
mp 837 30722 3721
mp 30597 30721 30723
intro 30724
intro 30725
gen 30726
gen 30727
gen 30728
gen 30729
gen 30730
mp 844 30589 30731
intro 30732
mp 476 3721 3721
intro 30734
intro 30735
mp 484 3721 30736
intro 30737
dne 30738
mp 476 3721 30739
mp 482 3721 3721
intro 30741
intro 30742
mp 484 3721 30743
intro 30744
dne 30745
spec 30600 1 3721
* 670 5
+ 30748 17
= 30749 1
subst 2566 127 478 3721 19310
= 30749 42
= 712 703
spec 66 472 3721
spec 30753 1 30754
refl 572
law 30756
subst 30752 571 477 30755 30757
subst 30750 478 127 30751 30758
mp 573 30747 30759
intro 30760
mp 30602 3721 30761
intro 30762
gen 30763
mp 481 30746 30764
intro 30765
dne 30766
mp 576 30740 30767
intro 30768
intro 30769
gen 30770
gen 30771
gen 30772
gen 30773
mp 825 30733 30774
intro 30775
imp 370 89
all 30777
+ 365 17
= 366 30779
= 12729 3754
imp 30781 16891
= 26874 13
imp 30783 28012
all 30784
spec 46 112 3721
spec 30785 17 30786
spec 30782 365 30787
+ 27388 127
= 30789 1
* 360 1
+ 30791 112
+ 27388 112
= 30792 30793
spec 18761 1 18762
= 380 360
imp 30796 89
all 30797
imp 30798 89
= 358 1001
imp 30800 89
all 30801
imp 30802 89
+ 1182 112
= 30804 750
+ 30791 127
= 30806 750
imp 30807 204
imp 30805 30808
imp 30803 30809
= 1589 3167
imp 30811 89
all 30812
imp 30813 89
+ 1590 127
= 30815 757
* 1001 1
+ 30817 359
= 30818 757
imp 30819 204
imp 30816 30820
imp 30814 30821
all 30822
= 1477 1414
imp 30824 89
all 30825
imp 30826 89
+ 17924 359
= 30828 902
* 3167 1
+ 30830 17
= 30831 902
imp 30832 204
imp 30829 30833
imp 30827 30834
all 30835
all 30836
= 358 1478
imp 30838 89
all 30839
imp 30840 89
+ 18587 112
= 30842 935
* 1414 1
+ 30844 17
= 30845 935
imp 30846 204
imp 30843 30847
imp 30841 30848
all 30849
all 30850
all 30851
= 366 1416
= 369 1416
imp 30854 204
imp 30853 30855
imp 364 30856
all 30857
all 30858
all 30859
all 30860
spec 378 359 3721
spec 30861 127 30862
spec 30852 17 30863
spec 30837 112 30864
spec 30823 1 30865
spec 30810 5 30866
mp 30799 30867 3721
mp 370 30868 3721
mp 367 30869 3721
mp 108 30795 30870
= 1589 1001
imp 30872 89
all 30873
imp 30874 89
= 30789 750
= 30792 750
imp 30877 552
imp 30876 30878
imp 30875 30879
= 1477 3167
imp 30881 89
all 30882
imp 30883 89
+ 1590 359
= 30885 757
+ 30817 127
= 30887 757
imp 30888 204
imp 30886 30889
imp 30884 30890
all 30891
= 6130 1414
imp 30893 89
all 30894
imp 30895 89
+ 17924 750
= 30897 902
imp 30898 30833
imp 30896 30899
all 30900
all 30901
spec 30852 112 30863
spec 30902 17 30903
spec 30892 5 30904
spec 30880 1 30905
mp 364 30906 3721
mp 367 30907 3721
mp 370 30908 3721
mp 204 30871 30909
subst 331 5 1 30910 16442
subst 1748 1 5 30911 4068
refl 30779
law 30913
subst 30794 5 1 30912 30914
= 1 30804
refl 369
law 30917
subst 30916 369 359 3721 30918
subst 4892 369 30779 30915 30919
subst 30790 359 30779 30920 3721
mp 30780 30788 30921
mp 16871 3721 30922
intro 30923
gen 30924
mp 30778 3721 30925
intro 30926
dne 30927
mp 37 3721 30928
intro 30929
gen 30930
mp 803 3721 30931
intro 30932
dne 30933
intro 30934
mp 811 3721 3721
intro 30936
intro 30937
mp 813 3721 30938
intro 30939
dne 30940
mp 811 30935 30941
intro 30942
mp 235 3721 3721
intro 30944
intro 30945
mp 813 3721 30946
intro 30947
dne 30948
mp 235 30943 30949
intro 30950
mp 814 30951 3721
intro 30952
mp 804 3721 3721
intro 30954
intro 30955
mp 806 3721 30956
intro 30957
dne 30958
mp 804 30953 30959
intro 30960
mp 799 3721 3721
intro 30962
intro 30963
mp 806 3721 30964
intro 30965
dne 30966
mp 799 30961 30967
intro 30968
mp 807 30969 3721
intro 30970
intro 30971
gen 30972
gen 30973
gen 30974
gen 30975
mp 820 30776 30976
intro 30977
+ 5 477
= 30979 127
spec 19451 477 3721
* 5 670
+ 17 30982
= 30983 1
spec 20396 477 20397
subst 30984 478 127 30751 30985
mp 30980 30981 30986
intro 30987
mp 19453 3721 30988
intro 30989
gen 30990
mp 481 30746 30991
intro 30992
dne 30993
intro 30994
gen 30995
gen 30996
gen 30997
gen 30998
mp 795 30978 30999
intro 31000
* 6 359
s 31002
* 31003 1
* 30048 17
s 31005
= 31004 31006
imp 31007 89
all 31008
imp 31009 89
imp 278 31010
all 31011
imp 31012 89
all 31013
imp 204 618
imp 223 31015
all 31016
* 6 750
s 31018
* 31019 1
* 28712 17
s 31021
= 31020 31022
imp 31023 89
all 31024
imp 31025 89
imp 253 31026
all 31027
imp 31028 89
all 31029
imp 31030 89
imp 31017 31031
imp 610 31032
spec 684 17 3721
spec 31033 5 31034
mp 274 31035 3721
mp 738 31036 3721
+ 30053 112
= 5 31038
imp 31039 89
all 31040
imp 31041 89
imp 31042 89
imp 30609 31043
imp 31044 89
imp 911 29716
imp 895 31046
all 31047
all 31048
imp 31049 89
imp 31045 31050
imp 31051 89
imp 31052 89
all 31053
imp 31054 89
s 30748
* 669 359
+ 31057 17
* 31056 31058
+ 359 31059
= 31060 704
imp 31061 89
all 31062
imp 31063 89
imp 31064 89
imp 702 31065
imp 31066 89
* 30079 112
s 31068
* 30078 757
+ 31070 127
* 31069 31071
+ 757 31072
= 31073 759
imp 31074 89
all 31075
imp 31076 89
imp 31077 89
imp 756 31078
imp 31079 89
imp 766 31080
imp 749 31081
all 31082
all 31083
imp 31084 89
imp 31067 31085
imp 31086 89
s 571
* 471 127
+ 31089 5
* 31088 31090
+ 127 31091
spec 31053 31092 3721
= 25 669
imp 31094 89
all 31095
imp 31096 89
imp 121 10014
spec 175 5 3721
spec 31098 471 31099
= 128 669
imp 31101 89
all 31102
imp 31103 89
= 25 127
imp 31105 89
all 31106
imp 31107 89
imp 12964 121
imp 19192 31109
spec 19823 112 19824
spec 31110 471 31111
mp 31108 31112 3721
= 15360 669
imp 31114 89
all 31115
imp 31116 89
= 128 15359
imp 31118 89
all 31119
imp 31120 89
= 2244 15435
imp 31122 89
all 31123
imp 31124 89
= 15436 5
imp 31126 89
all 31127
imp 31128 89
imp 31129 12964
imp 31125 31130
= 7406 17
imp 31132 89
all 31133
imp 31134 89
imp 108 19243
imp 31135 31136
all 31137
spec 125 112 3721
spec 31138 3802 31139
spec 31131 471 31140
= 112 3802
imp 6398 12964
spec 110 112 3721
spec 31143 3802 31144
= 1 15359
refl 3802
law 31147
subst 31146 3802 112 17049 31148
mp 31142 31145 31149
mp 31121 31141 31150
= 219 357
imp 31152 89
all 31153
imp 31154 89
= 15436 365
imp 31156 89
all 31157
imp 31158 89
imp 12964 31159
imp 31155 31160
= 219 360
imp 31162 89
all 31163
imp 31164 89
= 14167 1182
imp 31166 89
all 31167
imp 31168 89
imp 108 31169
imp 31165 31170
all 31171
= 14167 148
imp 31173 89
all 31174
imp 31175 89
imp 108 31176
imp 274 31177
all 31178
all 31179
spec 157 51 3721
spec 31180 168 31181
spec 31172 112 31182
spec 31161 112 31183
spec 229 17 3721
mp 22054 31184 31185
mp 17088 31186 17121
mp 31117 31151 31187
mp 31104 31113 31188
mp 31097 31100 31189
mp 702 3721 31190
* 1 31090
+ 31192 127
* 31193 472
+ 31194 5
= 31092 31195
spec 31062 31193 3721
s 712
* 31198 31058
+ 359 31199
* 1 31058
+ 31201 359
* 31202 670
+ 31203 17
= 31200 31204
s 30610
* 30047 750
+ 31207 5
* 31206 31208
+ 750 31209
* 1 31208
+ 31211 750
* 31212 30048
+ 31213 5
= 31210 31214
all 31215
s 30633
* 30078 17
+ 31218 5
* 31217 31219
+ 17 31220
* 1 31219
+ 31222 17
* 31223 30079
+ 31224 5
= 31221 31225
all 31226
all 31227
spec 697 471 3721
spec 31228 127 31229
spec 31216 5 31230
spec 31205 1 31231
mp 31196 31197 31232
intro 31233
mp 31064 31191 31234
intro 31235
mp 31067 3721 31236
= 30688 31072
imp 31238 89
all 31239
imp 31240 89
* 29263 1
= 31242 5
imp 31243 89
all 31244
imp 31245 89
+ 902 5
= 31247 29300
imp 31248 89
all 31249
imp 31250 89
imp 31251 89
imp 29299 31252
imp 31253 89
imp 31246 31254
imp 29307 31255
+ 31207 112
* 31006 31257
= 169 29309
imp 31259 89
all 31260
imp 31261 89
+ 29314 17
= 935 31263
imp 31264 89
all 31265
imp 31266 89
imp 31267 89
imp 31262 31268
imp 31269 89
* 29309 1
= 31271 5
imp 31272 89
all 31273
imp 31274 89
+ 935 5
= 31276 31263
imp 31277 89
all 31278
imp 31279 89
imp 31280 89
imp 31262 31281
imp 31282 89
imp 31275 31283
imp 31270 31284
all 31285
= 169 29821
imp 31287 89
all 31288
imp 31289 89
+ 29826 17
= 1416 31291
imp 31292 89
all 31293
imp 31294 89
imp 31295 89
imp 31290 31296
imp 31297 89
* 29821 1
= 31299 5
imp 31300 89
all 31301
imp 31302 89
+ 1416 5
= 31304 31291
imp 31305 89
all 31306
imp 31307 89
imp 31308 89
imp 31290 31309
imp 31310 89
imp 31303 31311
imp 31298 31312
all 31313
all 31314
= 1469 704
imp 31316 89
all 31317
imp 31318 89
imp 31319 89
imp 702 31320
imp 31321 89
+ 1469 5
= 31323 704
imp 31324 89
all 31325
imp 31326 89
imp 31327 89
imp 702 31328
imp 31329 89
imp 716 31330
imp 31322 31331
all 31332
all 31333
all 31334
spec 730 750 3721
spec 31335 359 31336
spec 31315 5 31337
spec 31286 1 31338
spec 31256 31258 31339
mp 766 31340 3721
= 30688 31069
imp 31342 89
all 31343
imp 31344 89
* 1001 757
s 31346
* 31347 127
s 31348
= 31242 31349
imp 31350 89
all 31351
imp 31352 89
* 31349 5
= 31242 31354
imp 31355 89
all 31356
imp 31357 89
imp 31353 31358
= 31271 17
imp 31360 89
all 31361
imp 31362 89
= 31271 69
imp 31364 89
all 31365
imp 31366 89
imp 31363 31367
all 31368
spec 540 31003 3721
spec 31369 31006 31370
spec 31359 31257 31371
* 6 757
s 31373
* 31374 1
= 31375 31349
imp 31376 89
all 31377
imp 31378 89
imp 18029 31379
spec 31380 5 3721
mp 749 31381 3721
mp 31345 31372 31382
mp 31241 31341 31383
intro 31384
intro 31385
gen 31386
gen 31387
mp 31084 31237 31388
intro 31389
mp 31087 31093 31390
intro 31391
mp 31055 3721 31392
intro 31393
gen 31394
mp 31014 31037 31395
intro 31396
dne 31397
intro 31398
intro 31399
intro 31400
gen 31401
gen 31402
gen 31403
gen 31404
mp 790 31001 31405
intro 31406
mp 702 3721 3721
intro 31408
intro 31409
mp 710 3721 31410
intro 31411
dne 31412
mp 702 3721 31413
mp 708 3721 3721
intro 31415
intro 31416
mp 710 3721 31417
intro 31418
dne 31419
+ 750 17
= 31421 31038
imp 31422 89
all 31423
imp 31424 89
= 30610 17
imp 31426 89
all 31427
+ 757 112
+ 30084 127
= 31429 31430
imp 31431 89
all 31432
imp 31433 89
* 8 30048
+ 31435 112
= 31421 31436
spec 31432 8 3721
* 18 30079
+ 31439 127
= 3754 31440
* 5 30048
+ 31442 112
subst 2560 750 31443 3721 24092
* 17 30079
+ 31445 127
+ 31446 1
= 31447 31440
* 30079 5
= 1 31449
refl 30610
law 31451
subst 31450 30610 17 3721 31452
subst 311 17 30610 31453 16414
+ 31446 31449
= 31455 1
* 1 26229
* 5 26229
+ 486 112
+ 31458 31459
+ 5 31460
+ 20720 31461
+ 31457 31462
+ 1 31463
= 1 31440
= 31440 1
+ 31458 486
+ 5 31467
+ 20720 31468
+ 31457 31469
+ 1 31470
+ 31471 112
* 5 26236
* 17 26236
+ 31474 27278
+ 17 31475
+ 1088 31476
+ 31473 31477
+ 5 31478
+ 31479 127
= 31480 1
+ 31470 112
+ 1 31482
+ 31478 127
+ 5 31484
= 31485 8
= 31484 1
+ 31469 112
+ 31457 31488
+ 31477 127
+ 31473 31490
+ 31473 1
= 31491 31492
= 31490 1
+ 31468 112
+ 20720 31495
+ 31476 127
+ 1088 31497
= 31498 11381
= 31497 1
+ 31467 112
+ 5 31501
+ 31475 127
+ 17 31503
= 31504 25
+ 31475 1
+ 27278 1
+ 31474 31507
= 31506 31508
* 112 26360
+ 31510 5
+ 31511 1
+ 31510 8
= 31512 31513
all 31514
spec 23 31458 3721
spec 31515 486 31516
spec 31509 112 31517
refl 31502
law 31519
subst 31505 31501 31460 31518 31520
+ 31476 1
+ 17 31506
= 31522 31523
+ 112 8
= 159 31525
all 31526
spec 23 5 3721
spec 31527 31467 31528
spec 31524 112 31529
subst 31500 31502 31461 31521 31530
refl 31496
law 31532
subst 31499 31495 31461 31531 31533
+ 31477 1
+ 1088 31522
= 31535 31536
spec 25979 31468 25980
spec 31537 112 31538
subst 31494 31496 31462 31534 31539
refl 31489
law 31541
subst 31493 31488 31462 31540 31542
+ 31478 1
+ 31473 31535
= 31544 31545
* 17 26360
+ 31547 5
+ 31548 1
+ 31547 8
= 31549 31550
all 31551
spec 23 31457 3721
spec 31552 31469 31553
spec 31546 112 31554
subst 31487 31489 31463 31543 31555
refl 31483
law 31557
subst 31486 31482 31463 31556 31558
+ 31479 1
+ 5 31544
= 31560 31561
spec 22 31470 12720
spec 31562 112 31563
subst 31481 31483 31464 31559 31564
= 31440 12729
= 31439 1
+ 26229 359
+ 51 31568
* 13 31569
+ 5 17
+ 26236 750
+ 51 31572
* 31571 31573
= 31574 1
+ 31457 20720
+ 1 31576
+ 31577 31468
+ 31473 1088
+ 5 31579
+ 31580 31476
= 31581 1
+ 31576 31468
+ 1 31583
+ 31579 31476
+ 5 31585
= 31586 8
+ 31579 1
+ 31473 11381
= 31588 31589
spec 31552 20720 31553
spec 31590 31468 31591
refl 31584
law 31593
subst 31587 31583 31470 31592 31594
+ 31580 1
+ 5 31588
= 31596 31597
spec 22 31576 12720
spec 31598 31468 31599
subst 31582 31584 31471 31595 31600
* 1 31569
* 5 31569
+ 31602 31603
* 5 31573
* 17 31573
+ 31605 31606
= 31607 1
+ 31577 31603
+ 31580 31606
= 31610 31596
= 31606 1
* 5 51
* 5 31568
+ 31613 31614
* 17 31572
+ 12249 31616
= 31617 1
+ 5 31614
+ 17 31616
= 31620 25
+ 26236 1
* 17 31622
+ 31474 70
= 31623 31624
* 112 8
+ 148 313
= 31626 31627
all 31628
spec 74 5 3721
spec 31629 26229 31630
spec 31625 359 31631
refl 31619
law 31633
subst 31621 31614 31467 31632 31634
+ 1 31616
= 31617 31636
refl 31615
law 31638
subst 31637 31613 5 26622 31639
subst 31618 31619 31468 31635 31640
* 17 219
+ 12249 70
= 31642 31643
spec 31629 51 31630
spec 31644 31568 31645
subst 31612 31615 31468 31641 31646
refl 31609
law 31648
subst 31611 31603 31468 31647 31649
+ 1 31606
= 31607 31651
= 31605 1
* 1 31568
+ 52 31654
* 5 31572
+ 31613 31656
= 31657 1
+ 1 31654
+ 5 31656
= 31660 8
* 5 31622
+ 31473 59
= 31662 31663
spec 74 1 3721
spec 73 26229 31665
spec 31664 359 31666
refl 31659
law 31668
subst 31661 31654 31576 31667 31669
+ 1 31656
= 31657 31671
spec 53 1 3721
refl 31655
law 31674
subst 31672 52 1 31673 31675
subst 31658 31659 31577 31670 31676
* 5 219
+ 31613 59
= 31678 31679
spec 73 51 31665
spec 31680 31568 31681
subst 31653 31655 31577 31677 31682
refl 31604
law 31684
subst 31652 31602 31577 31683 31685
subst 31608 31609 31578 31650 31686
* 31571 1
+ 59 70
= 31688 31689
spec 80 1 3721
spec 79 5 31691
spec 31690 31569 31692
subst 31575 31604 31578 31687 31693
subst 31575 31578 31471 31601 31694
* 13 30048
* 31571 30079
= 31697 31688
= 30079 1
+ 31568 51
+ 31572 51
= 31701 1
+ 51 359
+ 26229 31703
+ 26236 219
+ 51 31622
= 31705 31706
+ 26360 8
+ 26360 1
+ 5 31709
= 31708 31710
all 31711
spec 34 26229 3721
spec 31712 51 31713
spec 31707 359 31714
+ 26229 26919
+ 750 51
+ 26236 31717
= 31718 31622
spec 26123 51 26124
refl 31716
law 31721
subst 31719 26919 31703 31720 31722
+ 31572 1
+ 26236 7406
= 31724 31725
+ 26360 5
+ 31727 1
= 31728 31708
all 31729
spec 23 26229 3721
spec 31730 359 31731
spec 31726 51 31732
subst 31702 31716 31704 31723 31733
subst 31702 31704 31569 31715 31734
s 31568
= 1 31701
+ 31568 0
s 31738
+ 31572 0
s 31740
= 31741 193
add0 31568
law 31743
refl 31739
law 31745
subst 31742 31738 31568 31744 31746
addS 31568 0
law 31748
subst 31702 31739 31736 31747 31749
refl 31700
law 31751
subst 31737 31700 31736 31750 31752
= 30079 193
= 30078 1
* 12697 359
* 31703 750
= 31757 1
+ 359 26229
spec 26123 26229 26124
+ 15435 26229
+ 11056 26236
+ 1 26236
= 31762 31763
refl 31761
law 31765
subst 31764 15435 359 17771 31766
* 31703 1
+ 55 21153
= 31768 31769
spec 3825 127 3826
spec 31770 359 31771
subst 31758 31761 31759 31767 31772
subst 31758 31759 31568 31760 31773
= 30078 25953
= 360 1
= 1 26919
= 26919 1
= 26547 193
refl 12739
law 31780
subst 31779 12738 127 17806 31781
addS 127 0
law 31783
subst 31778 12739 357 31782 31784
refl 12733
law 31786
subst 31777 12733 357 31785 31787
subst 31776 12733 12697 26922 31788
refl 30047
law 31790
subst 31775 357 12697 31789 31791
subst 31755 31756 31568 31774 31792
refl 30048
law 31794
subst 31754 30047 31568 31793 31795
subst 31699 31736 31700 31753 31796
subst 31699 31700 31569 31735 31797
refl 31696
law 31799
subst 31698 30048 31569 31798 31800
= 31439 30084
spec 20396 1 20397
refl 31435
law 31804
subst 31802 8 13 31803 31805
subst 31567 31696 31570 31801 31806
subst 31567 31570 31471 31695 31807
refl 31436
law 31809
subst 31566 31435 31471 31808 31810
subst 31466 31472 31464 31565 31811
subst 31465 31436 31464 31812 31810
+ 31461 31577
+ 27278 127
+ 31474 31815
+ 17 31816
+ 31817 31580
= 31818 1
+ 20720 31460
+ 31457 31820
+ 1 31821
+ 5 31822
+ 1088 31816
+ 31473 31824
+ 5 31825
+ 17 31826
= 31827 1
+ 5 31821
+ 1 31829
+ 17 31825
+ 5 31831
= 31832 8
= 31831 1
+ 5 31820
+ 31457 31835
+ 17 31824
+ 31473 31837
= 31838 31492
+ 17 11381
= 31840 25974
+ 5 113
= 31525 31842
all 31843
spec 34 5 3721
spec 31844 20720 31845
spec 31841 31460 31846
refl 31836
law 31848
subst 31839 31835 31462 31847 31849
+ 17 31492
+ 31473 25
= 31851 31852
spec 31844 31457 31845
spec 31853 31820 31854
subst 31834 31836 31463 31850 31855
refl 31830
law 31857
subst 31833 31829 31463 31856 31858
spec 31844 1 31845
spec 32 31821 31860
subst 31828 31830 31464 31859 31861
+ 31460 31577
+ 5 31863
+ 31816 31580
+ 17 31865
= 31866 25
= 31865 1
+ 20720 31459
+ 31457 31869
+ 1 31870
+ 31458 31871
+ 1088 31815
+ 31473 31873
+ 5 31874
+ 31474 31875
= 31876 1
+ 31458 31870
+ 1 31878
+ 31474 31874
+ 5 31880
= 31881 8
= 31880 1
+ 31458 31869
+ 31457 31884
+ 31474 31873
+ 31473 31886
= 31887 31492
+ 31474 11381
+ 31474 1
+ 1088 31890
= 31889 31891
+ 31510 1
+ 5 31893
= 31513 31894
all 31895
spec 34 31458 3721
spec 31896 20720 31897
spec 31892 31459 31898
refl 31885
law 31900
subst 31888 31884 31820 31899 31901
+ 31474 31492
+ 31473 31890
= 31903 31904
spec 31896 31457 31897
spec 31905 31869 31906
subst 31883 31885 31821 31902 31907
refl 31879
law 31909
subst 31882 31878 31821 31908 31910
+ 31474 8
+ 5 31890
= 31912 31913
spec 31896 1 31897
spec 31914 31870 31915
subst 31877 31879 31822 31911 31916
+ 31459 31577
+ 31458 31918
+ 31815 31580
+ 31474 31920
= 31921 31890
= 31920 1
+ 20720 112
+ 31457 31924
+ 1 31925
+ 486 31926
+ 1088 127
+ 31473 31928
+ 5 31929
+ 27278 31930
= 31931 1
+ 486 31925
+ 1 31933
+ 27278 31929
+ 5 31935
= 31936 8
= 31935 1
+ 486 31924
+ 31457 31939
+ 27278 31928
+ 31473 31941
= 31942 31492
+ 27278 11381
+ 1088 31507
= 31944 31945
+ 13751 8
+ 13751 1
+ 5 31948
= 31947 31949
all 31950
spec 34 486 3721
spec 31951 20720 31952
spec 31946 112 31953
refl 31940
law 31955
subst 31943 31939 31869 31954 31956
+ 27278 31492
+ 31473 31507
= 31958 31959
spec 31951 31457 31952
spec 31960 31924 31961
subst 31938 31940 31870 31957 31962
refl 31934
law 31964
subst 31937 31933 31870 31963 31965
+ 27278 8
+ 5 31507
= 31967 31968
spec 31951 1 31952
spec 31969 31925 31970
subst 31932 31934 31871 31966 31971
+ 112 31577
+ 486 31973
+ 127 31580
+ 27278 31975
= 31976 31507
= 31975 1
+ 112 31576
+ 1 31979
+ 127 31579
+ 5 31981
= 31982 8
= 31981 1
+ 112 20720
+ 31457 31985
+ 127 1088
+ 31473 31987
= 31988 31492
spec 12730 20720 12731
refl 31986
law 31991
subst 31989 31985 31924 31990 31992
+ 127 31492
+ 31473 128
= 31994 31995
+ 359 8
+ 5 2244
= 31997 31998
all 31999
spec 34 112 3721
spec 32000 31457 32001
spec 31996 20720 32002
subst 31984 31986 31925 31993 32003
refl 31980
law 32005
subst 31983 31979 31925 32004 32006
spec 32000 1 32001
spec 3744 31576 32008
subst 31978 31980 31926 32007 32009
refl 31974
law 32011
subst 31977 31973 31926 32010 32012
+ 31815 1
+ 27278 128
= 32014 32015
+ 13751 5
+ 32017 1
= 32018 31947
all 32019
spec 23 486 3721
spec 32020 112 32021
spec 32016 31577 32022
subst 31923 31974 31927 32013 32023
subst 31923 31927 31871 31972 32024
refl 31919
law 32026
subst 31922 31918 31871 32025 32027
+ 31816 1
+ 31474 32014
= 32029 32030
spec 31515 31459 31516
spec 32031 31577 32032
subst 31868 31919 31872 32028 32033
subst 31868 31872 31822 31917 32034
refl 31864
law 32036
subst 31867 31863 31822 32035 32037
+ 31817 1
+ 17 32029
= 32039 32040
spec 31527 31460 31528
spec 32041 31577 32042
subst 31819 31864 31823 32038 32043
subst 31819 31823 31464 31862 32044
+ 31461 30610
+ 31817 31449
= 32047 32039
= 31449 1
* 31569 1
* 31573 5
= 32051 1
* 31568 1
+ 55 32053
* 31572 5
+ 452 32055
= 32056 1
+ 1 32053
+ 5 32055
= 32059 8
= 32055 1
* 26229 1
+ 32062 21153
* 26236 5
+ 32064 25470
= 32065 1
+ 31457 21153
+ 31473 25470
= 32068 31492
refl 32067
law 32070
subst 32069 21153 20720 25956 32071
= 32065 26135
= 32064 1
* 127 20720
* 359 1088
= 32076 1
* 25633 359
* 486 1
* 5 21153
= 32079 32080
spec 85 127 26806
spec 32081 359 32082
* 12271 359
* 19124 750
= 32085 25953
spec 26341 1 26342
refl 32084
law 32088
subst 32086 12271 25633 32087 32089
= 1 32085
spec 26405 1 26406
spec 26819 359 32092
subst 32091 32084 32075 32093 32089
subst 32077 32084 32078 32090 32094
subst 32077 32078 31457 32083 32095
* 127 21153
* 359 25470
= 32098 21153
refl 32097
law 32100
subst 32099 21153 20720 25956 32101
spec 26420 1 26421
subst 32074 32097 32075 32102 32103
subst 32074 32075 31457 32096 32104
refl 32063
law 32106
subst 32073 32062 31457 32105 32107
subst 32066 32067 31576 32072 32108
* 31572 1
+ 26418 25952
= 32110 32111
* 31727 1
* 26360 1
+ 32114 59
= 32113 32115
all 32116
spec 80 26229 3721
spec 32117 359 32118
spec 32112 1 32119
subst 32061 32063 31576 32109 32120
refl 32058
law 32122
subst 32060 32053 31576 32121 32123
+ 1 32055
= 32056 32125
refl 32054
law 32127
subst 32126 55 1 12766 32128
subst 32057 32058 31577 32124 32129
* 31573 1
+ 55 32110
= 32131 32132
spec 3825 31568 3826
spec 32133 1 32134
subst 32052 32054 31577 32130 32135
= 31449 64
subst 32137 30048 31569 31798 31452
subst 32049 32050 31577 32136 32138
refl 32046
law 32140
subst 32048 30610 31577 32139 32141
+ 1 31449
= 31455 32143
= 31446 1
= 31446 12729
= 31445 1
= 31445 70
refl 31442
law 32149
subst 32148 30048 31569 31798 32150
subst 32147 31603 31468 31647 32151
refl 31443
law 32153
subst 32146 31442 31468 32152 32154
subst 32145 31495 31461 31531 32155
+ 31443 30610
refl 32157
law 32158
subst 32144 31443 31461 32156 32159
subst 31456 32046 31814 32142 32160
subst 31456 31814 31464 32045 32161
subst 31456 31464 31436 31813 32162
subst 31448 30610 17 31454 32163
subst 31441 31443 750 31444 32164
mp 31437 31438 32165
intro 32166
mp 31434 3721 32167
intro 32168
gen 32169
mp 31428 3721 32170
intro 32171
dne 32172
mp 31425 3721 32173
intro 32174
gen 32175
mp 707 31420 32176
intro 32177
dne 32178
mp 721 31414 32179
intro 32180
intro 32181
intro 32182
gen 32183
gen 32184
gen 32185
gen 32186
gen 32187
mp 731 31407 32188
intro 32189
* 878 386
+ 112 32191
= 32192 1
* 1 1921
* 1 13256
* 112 112
* 17 32196
* 1 32197
+ 17 13256
+ 5 32199
+ 32198 32200
+ 32195 32201
+ 32194 32202
+ 64 32203
* 5 386
+ 32205 112
* 32206 357
+ 32207 17
= 1 32208
= 32208 1
+ 32198 32199
+ 32195 32211
+ 32194 32212
+ 64 32213
+ 32214 5
* 5 26262
* 5 13277
* 127 127
* 112 32218
* 5 32219
+ 112 13277
+ 32220 32221
+ 32217 32222
+ 32216 32223
+ 2139 32224
+ 32225 17
= 32226 1
+ 32213 5
+ 64 32228
+ 32224 17
+ 2139 32230
= 32231 13383
= 32230 1
+ 32212 5
+ 32194 32234
+ 32223 17
+ 32216 32236
+ 32216 1
= 32237 32238
= 32236 1
+ 32211 5
+ 32195 32241
+ 32222 17
+ 32217 32243
+ 32217 1
= 32244 32245
= 32243 1
+ 32199 5
+ 32198 32248
+ 32221 17
+ 32220 32250
+ 32220 1
= 32251 32252
= 32250 1
+ 17 13308
+ 112 25
+ 17 113
= 32256 32257
spec 3745 5 3746
spec 32258 13256 32259
+ 13256 5
+ 17 32261
+ 13277 17
+ 112 32263
= 32264 113
+ 1 13277
= 13322 32266
spec 15 13256 3721
spec 32267 5 32268
refl 32262
law 32270
subst 32265 32261 13308 32269 32271
+ 32221 1
+ 112 13322
= 32273 32274
spec 3767 13256 3768
spec 32275 5 32276
subst 32254 32262 32255 32272 32277
subst 32254 32255 32200 32260 32278
refl 32249
law 32280
subst 32253 32248 32200 32279 32281
+ 32222 1
+ 32220 32273
= 32283 32284
* 359 359
* 127 32286
* 17 32287
+ 32288 5
+ 32289 1
+ 32288 8
= 32290 32291
all 32292
spec 23 32198 3721
spec 32293 32199 32294
spec 32285 5 32295
subst 32247 32249 32201 32282 32296
refl 32242
law 32298
subst 32246 32241 32201 32297 32299
+ 32223 1
+ 32217 32283
= 32301 32302
+ 26241 1
+ 26230 8
= 32304 32305
all 32306
spec 23 32195 3721
spec 32307 32211 32308
spec 32303 5 32309
subst 32240 32242 32202 32300 32310
refl 32235
law 32312
subst 32239 32234 32202 32311 32313
+ 32224 1
+ 32216 32301
= 32315 32316
* 17 1009
+ 32318 5
+ 32319 1
+ 32318 8
= 32320 32321
all 32322
spec 23 32194 3721
spec 32323 32212 32324
spec 32317 5 32325
subst 32233 32235 32203 32314 32326
refl 32229
law 32328
subst 32232 32228 32203 32327 32329
+ 32225 1
+ 2139 32315
= 32331 32332
+ 32261 1
= 32334 13319
all 32335
spec 23 64 3721
spec 32336 32213 32337
spec 32333 5 32338
subst 32227 32229 32204 32330 32339
= 32208 42
= 32207 1
+ 32195 17
+ 64 32343
* 32344 12694
+ 32217 112
+ 2139 32346
* 32347 12697
= 32348 1
+ 64 32194
+ 32350 32212
+ 2139 32216
+ 32352 1
+ 2139 32238
= 32353 32354
spec 32336 32194 32337
spec 32355 32212 32356
* 64 12694
* 32343 12694
+ 32358 32359
* 2139 12697
* 32346 12697
+ 32361 32362
= 32363 1
+ 32350 32359
+ 32352 32362
= 32366 32353
= 32362 1
+ 32195 32198
+ 32369 32199
+ 32217 32220
+ 32371 1
+ 32217 32252
= 32372 32373
spec 32307 32198 32308
spec 32374 32199 32375
* 32195 12694
* 17 12694
+ 32377 32378
* 32217 12697
* 112 12697
+ 32380 32381
= 32382 1
+ 32369 32378
+ 32371 32381
= 32385 32372
= 32381 1
+ 12249 13256
+ 12251 13277
= 32389 32266
refl 32388
law 32391
subst 32390 12249 17 12257 32392
spec 12269 112 12276
subst 32387 32388 32199 32393 32394
refl 32384
law 32396
subst 32386 32378 32199 32395 32397
+ 1 32381
= 32382 32399
= 32380 1
* 32195 51
* 32195 112
+ 32402 32403
* 32217 51
* 32217 127
+ 32405 32406
= 32407 1
+ 32195 32403
+ 32217 32406
= 32410 32245
= 32406 1
* 13256 112
* 1 32413
* 13277 127
* 5 32415
= 32416 59
* 13277 1
* 112 12271
= 32418 32419
spec 26291 112 26292
spec 32420 112 32421
refl 32414
law 32423
subst 32417 32413 32197 32422 32424
* 32217 1
* 5 32418
= 32426 32427
spec 85 13256 26806
spec 32428 112 32429
subst 32412 32414 32198 32425 32430
refl 32409
law 32432
subst 32411 32403 32198 32431 32433
+ 1 32406
= 32407 32435
spec 53 32195 3721
refl 32404
law 32438
subst 32436 32402 32195 32437 32439
subst 32408 32409 32369 32434 32440
* 32217 219
+ 32405 32426
= 32442 32443
* 26230 8
* 26230 5
* 26230 1
+ 32446 32447
= 32445 32448
all 32449
spec 74 32195 3721
spec 32450 51 32451
spec 32444 112 32452
subst 32401 32404 32369 32441 32453
refl 32379
law 32455
subst 32400 32377 32369 32454 32456
subst 32383 32384 32370 32398 32457
* 32346 1
+ 32426 313
= 32459 32460
* 26241 1
+ 32447 59
= 32462 32463
all 32464
spec 80 32195 3721
spec 32465 17 32466
spec 32461 12694 32467
subst 32368 32379 32370 32458 32468
subst 32368 32370 32212 32376 32469
refl 32365
law 32471
subst 32367 32359 32212 32470 32472
+ 1 32362
= 32363 32474
= 32361 1
* 64 51
* 64 112
+ 32477 32478
* 2139 51
* 2139 127
+ 32480 32481
= 32482 1
+ 64 32478
+ 2139 32481
= 32485 13383
* 2139 1
* 5 70
= 32487 32488
spec 85 5 26806
spec 32489 112 32490
refl 32484
law 32492
subst 32486 32478 32194 32491 32493
+ 1 32481
= 32482 32495
spec 53 64 3721
refl 32479
law 32498
subst 32496 32477 64 32497 32499
subst 32483 32484 32350 32494 32500
* 2139 219
+ 32480 32487
= 32502 32503
* 13256 8
* 13256 5
* 13256 1
+ 32506 32507
= 32505 32508
all 32509
spec 74 64 3721
spec 32510 51 32511
spec 32504 112 32512
subst 32476 32479 32350 32501 32513
refl 32360
law 32515
subst 32475 32358 32350 32514 32516
subst 32364 32365 32351 32473 32517
* 32347 1
+ 32487 32459
= 32519 32520
* 32261 1
+ 32507 59
= 32522 32523
all 32524
spec 80 64 3721
spec 32525 32343 32526
spec 32521 12694 32527
subst 32349 32360 32351 32518 32528
subst 32349 32351 32214 32357 32529
* 32344 231
* 32347 357
= 32532 32519
refl 32531
law 32534
subst 32533 231 12694 12752 32535
* 1 357
= 32207 32537
= 32206 1
+ 64 32195
+ 32540 17
+ 2139 32217
+ 32542 1
+ 2139 32245
= 32543 32544
spec 32336 32195 32337
spec 32545 17 32546
= 32206 3754
= 32205 1
* 1 13308
* 5 25
+ 2139 59
= 32551 32552
spec 73 5 31665
spec 32553 13256 32554
= 32205 59
= 386 1
= 386 42
spec 26810 17 26811
refl 687
law 32560
subst 32558 279 13256 32559 32561
subst 32557 32261 13308 32269 32562
refl 690
law 32564
subst 32556 687 13308 32563 32565
subst 32549 32550 32540 32555 32566
refl 691
law 32568
subst 32548 690 32540 32567 32569
subst 32539 32541 32344 32547 32570
refl 692
law 32572
subst 32538 691 32344 32571 32573
subst 32342 32531 32345 32536 32574
subst 32342 32345 32214 32530 32575
refl 693
law 32577
subst 32341 692 32214 32576 32578
subst 32210 32215 32204 32340 32579
subst 32209 693 32204 32580 32578
+ 32198 13308
+ 32195 32582
+ 32194 32583
+ 64 32584
+ 17 32585
+ 17 13277
+ 32220 32587
+ 32217 32588
+ 32216 32589
+ 2139 32590
+ 112 32591
= 32592 1
+ 17 32584
+ 64 32594
+ 112 32590
+ 2139 32596
= 32597 13383
= 32596 1
+ 17 32583
+ 32194 32600
+ 112 32589
+ 32216 32602
= 32603 32238
= 32602 1
+ 17 32582
+ 32195 32606
+ 112 32588
+ 32217 32608
= 32609 32245
= 32608 1
+ 32198 32255
+ 112 32587
+ 32220 32613
= 32614 32252
refl 32612
law 32616
subst 32615 32255 32200 32260 32617
+ 112 32252
+ 32220 113
= 32619 32620
spec 3745 32198 3746
spec 32621 13308 32622
subst 32611 32612 32201 32618 32623
refl 32607
law 32625
subst 32610 32606 32201 32624 32626
+ 112 32245
+ 32217 113
= 32628 32629
spec 3745 32195 3746
spec 32630 32582 32631
subst 32605 32607 32202 32627 32632
refl 32601
law 32634
subst 32604 32600 32202 32633 32635
+ 112 32238
+ 32216 113
= 32637 32638
spec 3745 32194 3746
spec 32639 32583 32640
subst 32599 32601 32203 32636 32641
refl 32595
law 32643
subst 32598 32594 32203 32642 32644
+ 112 13383
+ 2139 113
= 32646 32647
spec 3745 64 3746
spec 32648 32584 32649
subst 32593 32595 32204 32645 32650
= 32192 113
= 32191 1
+ 1 1209
+ 51 32654
* 32655 13308
+ 5 1969
+ 51 32657
* 32658 32587
= 32659 1
+ 32194 32369
+ 64 32661
+ 13308 32662
+ 32216 32371
+ 2139 32664
+ 32587 32665
= 32666 1
+ 32198 13256
+ 32195 32668
+ 32194 32669
+ 64 32670
+ 5 32671
+ 32220 13277
+ 32217 32673
+ 32216 32674
+ 2139 32675
+ 17 32676
= 32677 1
+ 5 32670
+ 64 32679
+ 17 32675
+ 2139 32681
= 32682 13383
= 32681 1
+ 5 32669
+ 32194 32685
+ 17 32674
+ 32216 32687
= 32688 32238
= 32687 1
+ 5 32668
+ 32195 32691
+ 17 32673
+ 32217 32693
= 32694 32245
+ 17 32252
+ 32220 25
= 32696 32697
spec 31844 32198 31845
spec 32698 13256 32699
refl 32692
law 32701
subst 32695 32691 32582 32700 32702
+ 17 32245
+ 32217 25
= 32704 32705
spec 31844 32195 31845
spec 32706 32668 32707
subst 32690 32692 32583 32703 32708
refl 32686
law 32710
subst 32689 32685 32583 32709 32711
+ 17 32238
+ 32216 25
= 32713 32714
spec 31844 32194 31845
spec 32715 32669 32716
subst 32684 32686 32584 32712 32717
refl 32680
law 32719
subst 32683 32679 32584 32718 32720
+ 17 13383
+ 2139 25
= 32722 32723
spec 31844 64 31845
spec 32724 32670 32725
subst 32678 32680 32585 32721 32726
+ 13256 32662
+ 5 32728
+ 13277 32665
+ 17 32730
= 32731 25
= 32730 1
+ 13256 32661
+ 64 32734
+ 13277 32664
+ 2139 32736
= 32737 13383
= 32736 1
+ 13256 32369
+ 32194 32740
+ 13277 32371
+ 32216 32742
= 32743 32238
= 32742 1
+ 13256 32198
+ 32195 32746
+ 13277 32220
+ 32217 32748
= 32749 32245
spec 32267 32198 32268
refl 32747
law 32752
subst 32750 32746 32668 32751 32753
+ 13277 32245
+ 32217 13322
= 32755 32756
+ 26229 8
+ 26229 1
+ 5 32759
= 32758 32760
all 32761
spec 34 13256 3721
spec 32762 32195 32763
spec 32757 32198 32764
subst 32745 32747 32669 32754 32765
refl 32741
law 32767
subst 32744 32740 32669 32766 32768
+ 13277 32238
+ 32216 13322
= 32770 32771
spec 32762 32194 32763
spec 32772 32369 32773
subst 32739 32741 32670 32769 32774
refl 32735
law 32776
subst 32738 32734 32670 32775 32777
+ 13277 13383
+ 2139 13322
= 32779 32780
spec 32762 64 32763
spec 32781 32661 32782
subst 32733 32735 32671 32778 32783
refl 32729
law 32785
subst 32732 32728 32671 32784 32786
+ 32587 1
+ 17 13322
= 32788 32789
spec 31527 13256 31528
spec 32790 32662 32791
subst 32667 32729 32672 32787 32792
subst 32667 32672 32585 32727 32793
* 32654 13308
+ 13339 32795
* 51 32587
* 32657 32587
+ 32797 32798
= 32799 1
+ 13308 32795
+ 32587 32798
= 32802 32788
= 32798 1
+ 32194 32198
+ 32540 32805
+ 32216 32220
+ 32542 32807
= 32808 1
+ 32195 32805
+ 64 32810
+ 32217 32807
+ 2139 32812
= 32813 13383
+ 32217 32238
+ 32216 32245
= 32815 32816
+ 26230 1
+ 5 32818
= 32305 32819
all 32820
spec 34 32195 3721
spec 32821 32194 32822
spec 32817 32198 32823
refl 32811
law 32825
subst 32814 32810 32661 32824 32826
spec 32545 32805 32546
subst 32809 32811 32662 32827 32828
* 1209 13308
+ 32550 32830
* 5 32587
* 1969 32587
+ 32832 32833
= 32834 1
+ 32540 32830
+ 32542 32833
= 32837 32543
= 32833 1
* 1209 5
* 1209 13256
+ 32840 32841
* 1969 17
* 1969 13277
+ 32843 32844
= 32845 1
+ 32194 32841
+ 32216 32844
= 32848 32238
= 32844 1
* 112 13256
* 1 32851
* 127 13277
* 5 32853
= 32854 59
= 32853 1
* 279 112
* 385 127
= 32858 25633
refl 32857
law 32860
subst 32859 279 13256 32559 32861
= 1 32858
* 385 1
* 127 313
= 32864 32865
spec 26820 17 26821
spec 32866 112 32867
subst 32863 32857 32851 32868 32861
subst 32856 32857 32413 32862 32869
subst 32856 32413 32197 32422 32870
refl 32852
law 32872
subst 32855 32851 32197 32871 32873
spec 26805 13256 26807
subst 32850 32852 32198 32874 32875
refl 32847
law 32877
subst 32849 32841 32198 32876 32878
+ 1 32844
= 32845 32880
= 32843 1
* 1 148
* 5 146
= 32884 59
spec 26810 5 26811
refl 32883
law 32887
subst 32885 148 1921 32886 32888
spec 26805 5 26807
subst 32882 32883 32194 32889 32890
refl 32842
law 32892
subst 32881 32840 32194 32891 32893
subst 32846 32847 32805 32879 32894
* 1969 25
+ 32843 26803
= 32896 32897
* 22202 8
* 22202 5
* 22202 1
+ 32900 32901
= 32899 32902
all 32903
spec 74 1209 3721
spec 32904 5 32905
spec 32898 13256 32906
subst 32839 32842 32805 32895 32907
refl 32836
law 32909
subst 32838 32830 32805 32908 32910
+ 1 32833
= 32834 32912
refl 32831
law 32914
subst 32913 32550 32540 32555 32915
subst 32835 32836 32806 32911 32916
* 32657 1
+ 59 26803
= 32918 32919
spec 79 1209 31691
spec 32920 13308 32921
subst 32804 32831 32806 32917 32922
subst 32804 32806 32662 32829 32923
refl 32801
law 32925
subst 32803 32795 32662 32924 32926
+ 1 32798
= 32799 32928
= 32797 1
* 51 13277
+ 3800 32931
= 32932 1
+ 17 32931
= 32934 25
spec 56 13256 3721
refl 13352
law 32937
subst 32935 13348 13256 32936 32938
+ 1 32931
= 32932 32940
refl 13349
law 32942
subst 32941 452 5 16374 32943
subst 32933 13352 13308 32939 32944
* 51 25
+ 3800 55
= 32946 32947
spec 13074 5 13075
spec 32948 13256 32949
subst 32930 13349 13308 32945 32950
refl 32796
law 32952
subst 32929 13339 13308 32951 32953
subst 32800 32801 32663 32927 32954
* 32658 1
+ 55 32918
= 32956 32957
spec 3825 32654 3826
spec 32958 13308 32959
subst 32660 32796 32663 32955 32960
subst 32660 32663 32585 32794 32961
* 32655 687
* 32658 386
= 32964 32956
refl 32963
law 32966
subst 32965 687 13308 32563 32967
* 1 386
= 32191 32969
= 878 1
+ 32654 51
+ 32657 51
= 32973 1
+ 51 1209
+ 1 32975
spec 12704 1209 12706
+ 1209 51
+ 1 32978
+ 1969 51
+ 5 32980
= 32981 8
+ 1 1969
= 22197 32983
spec 15 1209 3721
spec 32984 51 32985
refl 32979
law 32987
subst 32982 32978 32975 32986 32988
+ 32657 1
+ 5 22197
= 32990 32991
spec 22 1209 12720
spec 32992 51 32993
subst 32974 32979 32976 32989 32994
subst 32974 32976 32655 32977 32995
s 32654
= 1 32973
+ 32654 0
s 32999
+ 32657 0
s 33001
= 33002 193
add0 32654
law 33004
refl 33000
law 33006
subst 33003 32999 32654 33005 33007
addS 32654 0
law 33009
subst 32974 33000 32997 33008 33010
refl 32972
law 33012
subst 32998 32972 32997 33011 33013
= 878 193
= 365 1
* 12694 1
* 12697 5
= 33018 1
+ 55 313
+ 452 395
= 33021 1
+ 1 313
+ 5 395
= 33024 8
refl 33023
law 33026
subst 33025 313 1209 26812 33027
+ 1 395
= 33021 33029
refl 33020
law 33031
subst 33030 55 1 12766 33032
subst 33022 33023 32654 33028 33033
* 12697 1
+ 55 12271
= 33035 33036
spec 3825 112 3826
spec 33037 1 33038
subst 33019 33020 32654 33034 33039
= 365 64
refl 236
law 33042
subst 33041 231 12694 12752 33043
subst 33016 33017 32654 33040 33044
refl 686
law 33046
subst 33015 236 32654 33045 33047
subst 32971 32997 32972 33014 33048
subst 32971 32972 32655 32996 33049
refl 688
law 33051
subst 32970 686 32655 33050 33052
subst 32653 32963 32656 32968 33053
subst 32653 32656 32585 32962 33054
refl 689
law 33056
subst 32652 688 32585 33055 33057
subst 32193 32586 32204 32651 33058
subst 32193 32204 693 32581 33059
gen 33060
gen 33061
gen 33062
gen 33063
mp 698 32190 33064
intro 33065
imp 253 31010
all 33067
imp 33068 89
all 33069
imp 33070 89
imp 204 33071
all 33072
spec 33072 1 3721
mp 92 33074 22621
intro 33075
imp 235 31010
all 33077
imp 33078 89
all 33079
imp 33080 89
imp 336 33081
imp 33072 33082
all 33083
imp 16827 676
all 33085
imp 33086 89
all 33087
imp 33088 89
imp 97 33089
ind 33072
* 6 112
s 33092
* 33093 1
* 472 0
s 33095
= 33094 33096
imp 33097 89
all 33098
imp 33099 89
imp 16827 33100
all 33101
spec 33087 0 3721
mp 33102 33103 16851
intro 33104
intro 33105
mp 33090 33091 33106
spec 30569 5 30570
mp 102 33108 30572
mp 336 33109 3721
mp 204 3721 33110
= 7 357
imp 33112 89
all 33113
imp 33114 89
* 30079 17
s 33116
= 31020 33117
imp 33118 89
all 33119
imp 33120 89
imp 33115 33121
all 33122
imp 33123 89
all 33124
imp 33125 89
* 630 5
= 33127 31206
imp 33128 89
all 33129
imp 33130 89
imp 33131 89
all 33132
* 752 5
= 33134 31217
imp 33135 89
all 33136
imp 33137 89
imp 33138 89
all 33139
imp 33140 89
imp 278 33141
imp 17088 33142
imp 30077 33143
imp 2230 33144
imp 18639 30123
imp 223 33146
all 33147
* 897 5
s 31242
= 33149 33150
imp 33151 89
all 33152
imp 33153 89
imp 33154 89
all 33155
imp 33156 89
imp 336 33157
imp 19453 33158
imp 33148 33159
imp 1451 33160
all 33161
= 59 902
imp 33163 89
all 33164
imp 33165 89
imp 614 33166
imp 223 33167
all 33168
* 930 5
* 29383 1
s 33171
= 33170 33172
imp 33173 89
all 33174
imp 33175 89
imp 33176 89
all 33177
imp 33178 89
imp 336 33179
imp 625 33180
imp 33169 33181
imp 2768 33182
all 33183
all 33184
spec 646 112 3721
spec 33185 17 33186
spec 33162 17 33187
spec 33145 5 33188
mp 610 33189 3721
mp 621 33190 3721
mp 20091 33191 20117
mp 952 33192 3721
= 7 360
imp 33194 89
all 33195
imp 33196 89
* 31347 17
s 33198
= 31375 33199
imp 33200 89
all 33201
imp 33202 89
imp 33197 33203
all 33204
imp 33205 89
all 33206
imp 33207 89
= 7 1001
imp 33209 89
all 33210
imp 33211 89
* 30322 1
* 30353 17
s 33214
= 33213 33215
imp 33216 89
all 33217
imp 33218 89
imp 33212 33219
all 33220
imp 33221 89
all 33222
imp 33223 89
* 127 33199
+ 33225 17
* 31347 33226
s 33227
= 31375 33228
imp 33229 89
all 33230
imp 33231 89
imp 33197 33232
all 33233
* 17 31206
+ 33235 1
spec 33222 33236 3721
* 930 1
= 33238 5
imp 33239 89
all 33240
imp 33241 89
s 31449
* 31069 33243
* 112 33243
+ 33245 5
* 30079 33246
s 33247
= 1 33228
* 31347 1
s 33250
* 127 33251
+ 33252 1
* 31347 33253
s 33254
* 31349 33251
= 33255 33256
* 30353 1
s 33258
* 5 33259
+ 33260 1
* 30353 33261
s 33262
* 30353 5
s 33264
* 33265 33259
= 33263 33266
all 33267
spec 657 30079 3721
spec 33268 112 33269
spec 33257 5 33270
refl 33248
law 33272
subst 33249 33248 33244 33271 33273
imp 2569 89
* 31349 33199
= 31375 33276
imp 33277 89
all 33278
imp 33279 89
* 30353 359
s 33281
= 33238 33282
imp 33283 89
all 33284
imp 33285 89
* 33282 5
= 33238 33287
imp 33288 89
all 33289
imp 33290 89
imp 33286 33291
= 31299 17
imp 33293 89
all 33294
imp 33295 89
= 31299 69
imp 33297 89
all 33298
imp 33299 89
imp 33296 33300
all 33301
* 193 750
s 33303
spec 540 33304 3721
spec 33302 31069 33305
spec 33292 33243 33306
= 33213 33282
imp 33308 89
all 33309
imp 33310 89
imp 18029 33311
spec 33312 1 3721
spec 210 1 3721
spec 209 127 33314
spec 217 1 3721
spec 216 127 33316
mp 33197 33317 3721
mp 2296 33315 33318
mp 33275 33319 3721
mp 394 33313 33320
mp 31379 33307 33321
mp 33280 3721 33322
intro 33323
* 30353 112
s 33325
* 33282 33326
= 33213 33327
imp 33328 89
all 33329
imp 33330 89
subst 1748 1 127 3721 4068
* 1001 902
s 33333
* 33334 1
= 33335 5
imp 33336 89
all 33337
imp 33338 89
* 33243 31069
= 1 33276
* 31349 1
* 1 31349
= 33342 33343
spec 66 31069 3721
spec 33344 33243 33345
refl 33244
law 33347
subst 33341 33244 33340 33346 33348
* 29353 1
= 33350 33199
imp 33351 89
all 33352
imp 33353 89
= 33335 33326
imp 33355 89
all 33356
imp 33357 89
* 33326 5
= 33335 33359
imp 33360 89
all 33361
imp 33362 89
imp 33358 33363
* 3167 935
s 33365
* 33366 1
= 33367 17
imp 33368 89
all 33369
imp 33370 89
= 33367 69
imp 33372 89
all 33373
imp 33374 89
imp 33371 33375
all 33376
spec 540 29324 3721
spec 33377 33243 33378
spec 33364 31069 33379
* 29324 17
= 33381 33243
spec 33352 17 3721
mp 33382 33383 3721
intro 33384
mp 33354 33380 33385
subst 33339 33340 33244 33349 33386
subst 33331 127 1 33332 33387
mp 33280 3721 33388
intro 33389
mp 33275 33324 33390
intro 33391
dne 33392
subst 33242 33244 33248 33274 33393
intro 33394
gen 33395
mp 33234 33237 33396
intro 33397
mp 33224 3721 33398
intro 33399
gen 33400
mp 33130 3721 33401
intro 33402
dne 33403
mp 33208 3721 33404
intro 33405
gen 33406
mp 33133 33193 33407
intro 33408
dne 33409
mp 33126 3721 33410
intro 33411
gen 33412
mp 33070 33111 33413
intro 33414
dne 33415
intro 33416
intro 33417
gen 33418
mp 33084 33107 33419
mp 33073 33076 33420
intro 33421
intro 33422
gen 33423
gen 33424
mp 685 33066 33425
intro 33426
s 148
* 17 33428
+ 33429 5
* 112 33430
s 33431
= 33432 1
* 17 17
* 5 33434
* 1 33435
+ 13491 2139
+ 33436 33437
+ 51 33438
s 279
* 33440 33428
= 1 33441
= 33441 1
+ 51 2139
+ 51 13491
* 33444 33445
+ 51 13256
+ 51 1921
* 33447 33448
= 33449 1
+ 33436 2139
+ 33445 33451
* 5 32197
+ 33453 13256
+ 33448 33454
= 33455 1
+ 13491 33451
+ 51 33457
+ 1921 33454
+ 51 33459
= 33460 219
+ 33453 1
+ 1921 33462
+ 33453 12229
= 33463 33464
+ 26262 8
+ 5 26334
= 33466 33467
all 33468
spec 34 13491 3721
spec 33469 33436 33470
spec 33465 2139 33471
refl 33458
law 33473
subst 33461 33457 33438 33472 33474
+ 33448 1
+ 51 12229
= 33476 33477
spec 13040 13491 13041
spec 33478 33451 33479
subst 33456 33458 33439 33475 33480
* 51 33445
* 2139 33445
+ 33482 33483
* 51 33448
* 13256 33448
+ 33485 33486
= 33487 1
+ 33445 33483
+ 33448 33486
= 33490 33476
= 33486 1
+ 2139 33436
spec 13385 33436 13386
* 2139 13491
+ 32480 33495
* 13256 51
* 13256 1921
+ 33497 33498
= 33499 1
+ 2139 33495
+ 13256 33498
= 33502 13274
= 33498 1
* 1 33434
* 5 33505
* 5 32196
* 17 33507
= 33508 1
* 64 33434
spec 32489 33434 32490
* 59 33434
* 69 32196
* 1 32196
= 33513 33514
spec 66 5 3721
spec 22712 1 33516
refl 33512
law 33518
subst 33515 59 64 33517 33519
= 1 33513
* 148 1
* 112 59
= 33522 33523
all 33524
spec 86 5 3721
spec 33525 1 33526
spec 84 33434 33527
subst 33521 33512 33506 33528 33519
subst 33509 33512 33510 33520 33529
subst 33509 33510 33436 33511 33530
* 17 13491
* 5 33532
* 112 1921
* 17 33534
= 33535 70
= 33534 1
* 13491 17
* 1921 1
* 5 313
= 33539 33540
spec 85 17 26806
spec 33541 17 33542
* 70 17
* 148 112
= 33545 1209
refl 33544
law 33547
subst 33546 70 13491 22714 33548
= 1 33545
spec 26291 1 26292
spec 33524 17 33551
subst 33550 33544 33532 33552 33548
subst 33537 33544 33538 33549 33553
subst 33537 33538 33505 33543 33554
refl 33533
law 33556
subst 33536 33532 33505 33555 33557
* 17 313
= 32507 33559
spec 33525 17 33526
spec 33560 13491 33561
subst 33504 33533 33506 33558 33562
subst 33504 33506 33436 33531 33563
refl 33501
law 33565
subst 33503 33495 33436 33564 33566
+ 1 33498
= 33499 33568
spec 53 2139 3721
refl 33496
law 33571
subst 33569 32480 2139 33570 33572
subst 33500 33501 33493 33567 33573
* 13256 219
+ 33497 32507
= 33575 33576
* 13277 8
* 13277 5
+ 33579 32418
= 33578 33580
all 33581
spec 74 2139 3721
spec 33582 51 33583
spec 33577 13491 33584
subst 33492 33496 33493 33574 33585
subst 33492 33493 33451 33494 33586
refl 33489
law 33588
subst 33491 33483 33451 33587 33589
+ 1 33486
= 33487 33591
= 33485 1
* 51 13491
+ 13054 33594
* 51 1921
+ 13054 33596
= 33597 1
+ 51 33594
+ 51 33596
= 33600 219
spec 56 13491 3721
refl 33599
law 33603
subst 33601 33594 13491 33602 33604
+ 1 33596
= 33597 33606
refl 33595
law 33608
subst 33607 13054 51 13065 33609
subst 33598 33599 33445 33605 33610
spec 13070 13491 13076
subst 33593 33595 33445 33611 33612
refl 33484
law 33614
subst 33592 33482 33445 33613 33615
subst 33488 33489 33452 33590 33616
* 33447 1
+ 55 32507
= 33618 33619
spec 3825 2139 3826
spec 33620 33445 33621
subst 33450 33484 33452 33617 33622
subst 33450 33452 33439 33481 33623
* 33444 648
* 33447 33428
= 33626 33618
= 33428 1
+ 13491 51
+ 1 1921
= 12229 33630
spec 15 13491 3721
spec 33631 51 33632
s 13491
+ 1921 51
= 1 33635
= 33635 1
+ 13491 0
s 33638
+ 1921 0
s 33640
= 33641 193
add0 13491
law 33643
refl 33639
law 33645
subst 33642 33638 13491 33644 33646
addS 13491 0
law 33648
subst 33637 33639 33634 33647 33649
refl 33629
law 33651
subst 33636 33629 33634 33650 33652
= 33428 193
refl 648
law 33655
subst 33654 70 13491 22714 33656
subst 33628 33634 33629 33653 33657
subst 33628 33629 33445 33633 33658
refl 33625
law 33660
subst 33627 648 33445 33659 33661
* 1 33428
= 33441 33663
= 33440 1
+ 2139 51
spec 13385 51 13386
s 2139
+ 13256 51
= 1 33669
= 33669 1
+ 2139 0
s 33672
+ 13256 0
s 33674
= 33675 193
add0 2139
law 33677
refl 33673
law 33679
subst 33676 33672 2139 33678 33680
addS 2139 0
law 33682
subst 33671 33673 33668 33681 33683
refl 33666
law 33685
subst 33670 33666 33668 33684 33686
= 33440 193
refl 653
law 33689
subst 33688 69 2139 13391 33690
subst 33665 33668 33666 33687 33691
subst 33665 33666 33444 33667 33692
refl 654
law 33694
subst 33664 653 33444 33693 33695
subst 33443 33625 33446 33662 33696
subst 33443 33446 33439 33624 33697
subst 33442 654 33439 33698 33695
+ 33438 51
+ 1921 13256
+ 33453 33701
+ 33702 51
= 33703 1
+ 51 33437
+ 33436 33705
+ 33453 219
+ 51 33462
= 33707 33708
* 17 32219
+ 33710 8
+ 33710 1
+ 5 33712
= 33711 33713
all 33714
spec 34 33436 3721
spec 33715 51 33716
spec 33709 33437 33717
+ 33437 51
+ 33436 33719
+ 33701 51
+ 33453 33721
= 33722 33462
= 33721 1
+ 13491 33444
+ 1921 219
= 33726 33477
spec 33469 51 33470
spec 33727 2139 33728
+ 13491 33666
+ 1921 33669
= 33731 12229
refl 33730
law 33733
subst 33732 33666 33444 33667 33734
+ 33701 1
+ 1921 13274
= 33736 33737
+ 26262 5
+ 33739 1
= 33740 33466
all 33741
spec 23 13491 3721
spec 33742 2139 33743
spec 33738 51 33744
subst 33724 33730 33725 33735 33745
subst 33724 33725 33705 33729 33746
refl 33720
law 33748
subst 33723 33719 33705 33747 33749
+ 33702 1
+ 33453 33736
= 33751 33752
+ 33710 5
+ 33754 1
= 33755 33711
all 33756
spec 23 33436 3721
spec 33757 33437 33758
spec 33753 51 33759
subst 33704 33720 33706 33750 33760
subst 33704 33706 33439 33718 33761
s 33438
= 1 33703
+ 33438 0
s 33765
+ 33702 0
s 33767
= 33768 193
add0 33438
law 33770
refl 33766
law 33772
subst 33769 33765 33438 33771 33773
addS 33438 0
law 33775
subst 33704 33766 33763 33774 33776
refl 33700
law 33778
subst 33764 33700 33763 33777 33779
= 33432 193
= 33431 1
* 1 2139
+ 33783 5
+ 1 33784
* 17 33785
* 5 13256
+ 33787 17
+ 5 33788
* 112 33789
= 33790 1
* 17 33784
+ 70 33792
* 112 33788
+ 148 33794
= 33795 1
+ 13491 33792
+ 1921 33794
= 33798 12229
= 33794 1
* 17 33783
+ 33801 69
* 112 33787
+ 33803 279
= 33804 1
+ 33436 69
+ 33453 279
= 33807 33462
refl 33806
law 33809
subst 33808 69 2139 13391 33810
= 33804 13474
= 33803 1
* 17 2139
* 1 33814
* 5 32851
= 33816 59
= 32851 1
* 2139 17
spec 33560 17 33561
* 69 17
= 32857 1209
refl 33821
law 33823
subst 33822 69 2139 13391 33824
= 1 32857
* 279 1
* 112 70
= 33827 33828
spec 26291 5 26292
spec 33829 17 33830
subst 33826 33821 33814 33831 33824
subst 33818 33821 33819 33825 33832
subst 33818 33819 33435 33820 33833
refl 33815
law 33835
subst 33817 33814 33435 33834 33836
* 13491 2139
spec 33541 2139 33542
* 70 2139
* 148 13256
= 33841 32195
refl 33840
law 33843
subst 33842 70 13491 22714 33844
= 1 33841
spec 33524 2139 33551
subst 33846 33840 33801 33847 33844
subst 33813 33840 33838 33845 33848
subst 33813 33838 33815 33839 33849
subst 33813 33815 33436 33837 33850
refl 33802
law 33852
subst 33812 33801 33436 33851 33853
subst 33805 33806 33451 33811 33854
+ 33787 1
* 112 33856
+ 33803 313
= 33857 33858
spec 12274 33783 12275
spec 33859 5 33860
subst 33800 33802 33451 33855 33861
refl 33797
law 33863
subst 33799 33792 33451 33862 33864
+ 1 33794
= 33795 33866
refl 33793
law 33868
subst 33867 70 13491 22714 33869
subst 33796 33797 33457 33865 33870
spec 12274 1 12275
spec 31628 33784 33872
subst 33791 33793 33457 33871 33873
subst 33791 33457 33438 33472 33874
= 33431 313
= 33430 1
+ 33784 1
+ 33788 5
= 33879 1
+ 33783 13
+ 33787 8
+ 5 33856
= 33882 33883
* 17 13277
+ 33885 8
+ 33885 1
+ 5 33887
= 33886 33888
all 33889
spec 34 33783 3721
spec 33890 1 33891
spec 33884 5 33892
+ 33783 8
+ 33787 18
= 33895 33856
refl 33894
law 33897
subst 33896 8 13 31803 33898
+ 33788 1
+ 33787 25
= 33900 33901
+ 33885 5
+ 33903 1
= 33904 33886
all 33905
spec 23 33783 3721
spec 33906 5 33907
spec 33902 1 33908
subst 33880 33894 33881 33899 33909
subst 33880 33881 33785 33893 33910
= 33430 13
= 33429 1
* 5 33445
* 17 33448
= 33915 1
+ 5 33783
spec 20396 33783 20397
* 5 13491
+ 31613 33919
* 17 1921
+ 12249 33921
= 33922 1
+ 5 33919
+ 17 33921
= 33925 25
= 33921 1
* 64 17
spec 32489 17 32490
* 59 17
* 69 112
= 33931 1209
refl 33930
law 33933
subst 33932 59 64 33517 33934
= 1 33931
spec 84 17 33527
subst 33936 33930 33919 33937 33934
subst 33927 33930 33928 33935 33938
subst 33927 33928 33783 33929 33939
refl 33924
law 33941
subst 33926 33919 33783 33940 33942
+ 1 33921
= 33922 33944
refl 33920
law 33946
subst 33945 31613 5 26622 33947
subst 33923 33924 33917 33943 33948
spec 31644 13491 31645
subst 33916 33920 33917 33949 33950
subst 33916 33917 33784 33918 33951
= 33429 70
refl 649
law 33954
subst 33953 648 33445 33659 33955
subst 33913 33914 33784 33952 33956
refl 650
law 33958
subst 33912 649 33784 33957 33959
subst 33877 33878 33785 33911 33960
refl 651
law 33962
subst 33876 650 33785 33961 33963
subst 33782 33786 33438 33875 33964
refl 652
law 33966
subst 33781 651 33438 33965 33967
subst 33433 33763 33700 33780 33968
subst 33433 33700 33439 33762 33969
subst 33433 33439 654 33699 33970
gen 33971
gen 33972
gen 33973
mp 658 33427 33974
intro 33975
* 28712 5
* 29324 1
s 33978
= 33977 33979
imp 33980 89
all 33981
imp 33982 89
imp 33983 89
all 33984
imp 33985 89
= 58 359
imp 33987 89
all 33988
spec 30076 193 3721
spec 229 1 3721
mp 229 33990 33991
imp 848 186
imp 18471 33993
spec 16840 17 16841
spec 33994 112 33995
+ 193 5
= 33997 17
spec 251 5 3721
+ 6 17
= 34000 1
+ 51 13
+ 168 5
= 1 34003
= 34003 1
+ 3737 5
= 34006 1
+ 51 18
= 34008 219
refl 12703
law 34010
subst 34009 8 13 31803 34011
+ 3737 1
+ 51 25
= 34013 34014
spec 13040 5 13041
spec 34015 1 34016
subst 34007 12703 34002 34012 34017
= 34003 13
refl 7
law 34020
subst 34019 6 3821 20413 34021
subst 34005 13038 34002 34018 34022
subst 34004 7 34002 34023 34021
+ 219 5
spec 13039 5 13042
= 34000 42
refl 33997
law 34028
subst 34027 193 219 13115 34029
subst 34001 34025 34002 34026 34030
subst 34001 34002 7 34024 34031
subst 34001 7 17 3721 34032
mp 33998 33999 34033
intro 34034
mp 253 33996 34035
mp 19374 34036 3721
mp 278 33992 34037
* 30213 5
s 33350
= 34039 34040
imp 34041 89
all 34042
imp 34043 89
imp 34044 89
all 34045
imp 34046 89
* 28712 1
* 28711 28711
* 28711 34049
s 34050
= 34048 34051
imp 34052 89
all 34053
= 219 28711
imp 34055 89
all 34056
imp 34057 89
spec 598 626 3721
= 219 365
imp 34060 89
all 34061
imp 34062 89
imp 223 34063
imp 31155 34064
spec 528 168 3721
spec 34065 359 34066
mp 22054 34067 31185
mp 1451 34068 3721
mp 34058 34059 34069
* 360 902
s 34071
* 34072 5
s 33335
= 34073 34074
imp 34075 89
all 34076
imp 34077 89
imp 34078 89
all 34079
imp 34080 89
* 357 17
* 357 30212
* 34082 34083
+ 34084 5
* 30213 34085
= 34086 34040
imp 34087 89
all 34088
imp 34089 89
* 231 28711
* 19681 34091
+ 34092 1
spec 34079 34093 3721
* 28712 34093
* 29324 34092
s 34096
= 34095 34097
spec 34088 34092 3721
= 34086 1
* 28712 34092
+ 34101 34048
* 30213 34084
+ 34103 34039
= 34104 1
+ 34101 34051
* 30212 30212
* 30212 34107
s 34108
+ 34103 34109
= 34110 1
* 751 34092
s 34112
+ 34101 34113
* 29262 34084
s 34115
+ 34103 34116
= 34117 1
+ 28712 751
* 34119 34092
s 34120
+ 30213 29262
* 34122 34084
s 34123
* 1 34084
s 34125
= 34124 34126
= 1 29353
= 29353 1
+ 231 168
* 34130 750
s 34131
+ 357 231
* 34133 757
s 34134
= 34135 1
+ 28711 751
s 34137
= 1 34122
+ 30213 1
+ 30212 1
s 34141
= 34140 34142
spec 11 28711 3721
spec 34143 751 34144
refl 34119
law 34146
subst 34139 34119 34138 34145 34147
= 34135 193
* 34133 1
+ 368 236
= 34150 34151
+ 360 5
* 34153 1
+ 30791 59
= 34154 34155
all 34156
spec 80 231 3721
spec 34157 168 34158
spec 34152 750 34159
refl 34132
law 34161
subst 34149 34131 34137 34160 34162
subst 34136 34138 34119 34148 34163
s 11076
= 29353 34165
+ 231 17
s 34167
= 1 34133
addS 231 17
law 34170
refl 34130
law 34172
subst 34169 34130 34168 34171 34173
= 360 193
+ 357 112
= 1 34176
refl 34167
law 34178
subst 34177 34167 127 3721 34179
refl 357
law 34181
subst 34175 127 34167 34180 34182
subst 31776 34168 34130 34174 34183
refl 29324
law 34185
subst 34166 357 34130 34184 34186
subst 34129 34132 34119 34164 34187
subst 34128 29324 34119 34188 34186
refl 34121
law 34190
subst 34127 34119 29324 34189 34191
+ 34101 34112
s 34193
+ 34103 34115
s 34195
= 34196 193
= 1 34123
* 34122 1
* 30213 1
* 29262 1
+ 34200 34201
= 34199 34202
+ 34072 5
* 34204 1
* 34072 1
+ 34206 59
= 34205 34207
all 34208
spec 80 28712 3721
spec 34209 751 34210
spec 34203 34092 34211
refl 34120
law 34213
subst 34198 34120 34193 34212 34214
refl 34194
law 34216
subst 34197 34193 34120 34215 34217
addS 34101 34112
law 34219
subst 34118 34194 34121 34218 34220
subst 34118 34121 34097 34192 34221
+ 34103 193
= 34110 34223
= 1 34115
= 34115 1
* 168 19681
* 750 34091
* 34227 34228
* 757 34083
* 1 34230
= 34231 34108
* 231 34082
= 1 34233
= 34233 1
* 168 5
* 231 34236
* 231 17
* 357 34238
= 34239 368
refl 34237
law 34241
subst 34240 34236 750 3721 34242
+ 33787 1921
+ 2139 34244
+ 5 34245
= 1 34239
= 34239 1
+ 5 2139
* 12694 34249
* 12697 32199
= 34251 1
+ 34249 34244
+ 32199 1
+ 17 13274
= 34254 34255
spec 31527 2139 31528
spec 34256 34244 34257
* 51 34249
* 112 34249
+ 34259 34260
* 51 32199
* 127 32199
+ 34262 34263
= 34264 1
+ 34249 34260
+ 32199 34263
= 34267 34254
= 34263 1
+ 1921 33787
= 26334 26263
spec 15 1921 3721
spec 34271 33787 34272
* 112 2139
+ 148 34274
* 127 13256
+ 146 34276
= 34277 1
+ 1921 34274
+ 26262 34276
= 34280 26334
= 34276 1
* 5 279
* 17 385
= 34284 70
refl 34283
law 34286
subst 34285 279 13256 32559 34287
* 1921 17
* 26262 1
* 17 12271
= 34290 34291
spec 33525 112 33526
spec 34292 17 34293
* 148 17
* 146 112
= 34296 1209
refl 34295
law 34298
subst 34297 148 1921 32886 34299
= 1 34296
* 146 1
* 127 70
= 34302 34303
spec 26820 5 26821
spec 34304 17 34305
subst 34301 34295 34274 34306 34299
subst 34282 34295 34289 34300 34307
subst 34282 34289 34283 34294 34308
subst 34282 34283 33787 34288 34309
refl 34279
law 34311
subst 34281 34274 33787 34310 34312
+ 1 34276
= 34277 34314
refl 34275
law 34316
subst 34315 148 1921 32886 34317
subst 34278 34279 34270 34313 34318
* 127 25
+ 146 12271
= 34320 34321
* 359 8
+ 19124 21153
= 34323 34324
all 34325
spec 74 112 3721
spec 34326 5 34327
spec 34322 2139 34328
subst 34269 34275 34270 34319 34329
subst 34269 34270 34244 34273 34330
refl 34266
law 34332
subst 34268 34260 34244 34331 34333
+ 1 34263
= 34264 34335
= 34262 1
+ 452 13346
+ 3800 13348
= 34339 1
+ 5 13346
+ 17 13348
= 34342 25
refl 34341
law 34344
subst 34343 13346 2139 13354 34345
= 34339 13358
refl 34338
law 34348
subst 34347 452 5 16374 34349
subst 34340 34341 34249 34346 34350
spec 32948 2139 32949
subst 34337 34338 34249 34351 34352
refl 34261
law 34354
subst 34336 34259 34249 34353 34355
subst 34265 34266 34253 34334 34356
spec 33037 34249 33038
subst 34252 34261 34253 34357 34358
subst 34252 34253 34246 34258 34359
* 12694 34236
* 12697 34238
= 34362 33035
= 34238 1
* 3737 5
* 12694 17
= 34366 1
+ 452 69
+ 3800 279
= 34369 1
+ 5 69
+ 17 279
= 34372 25
refl 34371
law 34374
subst 34373 69 2139 13391 34375
= 34369 13474
refl 34368
law 34378
subst 34377 452 5 16374 34379
subst 34370 34371 34249 34376 34380
= 33017 33020
spec 3825 17 3826
spec 34382 5 34383
subst 34367 34368 34249 34381 34384
= 34238 13491
refl 34236
law 34387
subst 34386 168 3737 26906 34388
subst 34364 34365 34249 34385 34389
refl 34361
law 34391
subst 34363 34236 34249 34390 34392
* 1 34238
= 34239 34394
subst 34395 231 12694 12752 34242
subst 34248 34361 34250 34393 34396
subst 34248 34250 34246 34360 34397
subst 34247 34237 34246 34398 34242
+ 5 1921
* 3737 34400
+ 17 26262
* 12694 34402
= 34403 1
+ 2139 33787
+ 34400 34405
+ 13256 33885
+ 34402 34407
= 34408 1
+ 1921 34405
+ 5 34410
+ 26262 34407
+ 17 34412
= 34413 25
= 34412 1
+ 2139 34270
+ 26262 33885
+ 13256 34417
= 34418 13274
refl 34416
law 34420
subst 34419 34270 34244 34273 34421
+ 26262 13274
+ 13256 26334
= 34423 34424
+ 1009 8
+ 5 26335
= 34426 34427
all 34428
spec 34 1921 3721
spec 34429 2139 34430
spec 34425 33787 34431
subst 34415 34416 34245 34422 34432
refl 34411
law 34434
subst 34414 34410 34245 34433 34435
+ 34402 1
+ 17 26334
= 34437 34438
spec 31527 1921 31528
spec 34439 34405 34440
subst 34409 34411 34246 34436 34441
* 51 34400
* 17 34400
+ 34443 34444
* 51 34402
* 112 34402
+ 34446 34447
= 34448 1
+ 34400 34444
+ 34402 34447
= 34451 34437
= 34447 1
+ 69 33921
* 112 26262
+ 279 34455
= 34456 1
+ 2139 33921
+ 13256 34455
= 34459 13274
= 34455 1
* 2139 112
spec 33560 112 33561
* 279 127
= 34464 25633
refl 33931
law 34466
subst 34465 69 2139 13391 34467
= 1 34464
spec 33829 112 33830
subst 34469 33931 33921 34470 34467
subst 34461 33931 34462 34468 34471
subst 34461 34462 33787 34463 34472
refl 34458
law 34474
subst 34460 33921 33787 34473 34475
+ 1 34455
= 34456 34477
refl 34454
law 34479
subst 34478 69 2139 13391 34480
subst 34457 34458 34405 34476 34481
* 112 25
+ 279 313
= 34483 34484
spec 12274 5 12275
spec 34485 1921 34486
subst 34453 34454 34405 34482 34487
refl 34450
law 34489
subst 34452 34444 34405 34488 34490
+ 1 34447
= 34448 34492
= 34446 1
+ 452 33596
* 51 26262
+ 3800 34496
= 34497 1
+ 5 33596
+ 17 34496
= 34500 25
spec 56 1921 3721
refl 34499
law 34503
subst 34501 33596 1921 34502 34504
+ 1 34496
= 34497 34506
refl 34495
law 34508
subst 34507 452 5 16374 34509
subst 34498 34499 34400 34505 34510
spec 32948 1921 32949
subst 34494 34495 34400 34511 34512
refl 34445
law 34514
subst 34493 34443 34400 34513 34515
subst 34449 34450 34406 34491 34516
spec 34382 34400 34383
subst 34404 34445 34406 34517 34518
subst 34404 34406 34246 34442 34519
* 3737 19681
* 12694 34082
= 34522 33017
= 34082 1
* 12694 5
* 12697 17
= 34526 1
+ 452 148
+ 3800 146
= 34529 1
+ 5 148
+ 17 146
= 34532 25
refl 34531
law 34534
subst 34533 148 1921 32886 34535
+ 1 146
= 34529 34537
refl 34528
law 34539
subst 34538 452 5 16374 34540
subst 34530 34531 34400 34536 34541
spec 33037 5 33038
subst 34527 34528 34400 34542 34543
= 34082 13491
refl 19681
law 34546
subst 34545 231 12694 12752 34547
subst 34524 34525 34400 34544 34548
refl 34521
law 34550
subst 34523 19681 34400 34549 34551
* 1 34082
= 34233 34553
refl 34227
law 34555
subst 34554 168 3737 26906 34556
subst 34235 34521 34401 34552 34557
subst 34235 34401 34246 34520 34558
subst 34235 34246 34237 34399 34559
subst 34235 34237 28711 34243 34560
subst 34234 34227 28711 34561 34556
* 30212 1
= 34563 34108
= 1 34230
= 34230 1
* 750 231
* 34567 28711
* 757 357
* 34569 30212
* 1 30212
= 34570 34571
= 11105 11076
spec 66 750 3721
spec 34573 231 34574
refl 34568
law 34576
subst 34572 34567 28711 34575 34577
= 1 34570
* 34569 1
* 757 368
= 34580 34581
* 11109 1
* 902 59
= 34583 34584
all 34585
spec 86 750 3721
spec 34586 231 34587
spec 34582 28711 34588
subst 34579 34568 34228 34589 34577
subst 34566 34568 34049 34578 34590
refl 34228
law 34592
subst 34565 34228 34049 34591 34593
refl 34050
law 34595
subst 34564 34049 34228 34594 34596
subst 34232 28711 34227 34562 34597
* 34082 1
* 29262 34599
* 34233 11105
= 34600 34601
* 29308 59
* 365 11110
= 34603 34604
all 34605
* 27388 59
* 1182 70
= 34607 34608
all 34609
all 34610
spec 605 168 3721
spec 34611 750 34612
spec 34606 19681 34613
spec 34602 34091 34614
subst 34226 34229 34050 34598 34615
refl 34112
law 34617
subst 34225 34112 34050 34616 34618
refl 34106
law 34620
subst 34224 34050 34112 34619 34621
subst 34111 34114 34097 34222 34622
+ 34103 1
= 34104 34624
refl 34102
law 34626
subst 34625 34048 34051 3721 34627
subst 34105 34106 34097 34623 34628
+ 34084 1
* 30213 34630
+ 34103 34200
= 34631 34632
* 34072 8
+ 34073 34206
= 34634 34635
all 34636
spec 74 28712 3721
spec 34637 34092 34638
spec 34633 1 34639
subst 34100 34102 34097 34629 34640
mp 34098 34099 34641
intro 34642
mp 34090 34094 34643
intro 34644
mp 34081 3721 34645
intro 34646
gen 34647
mp 34054 34070 34648
intro 34649
dne 34650
mp 34047 3721 34651
intro 34652
gen 34653
mp 33989 34038 34654
intro 34655
dne 34656
mp 33986 3721 34657
intro 34658
gen 34659
mp 335 3721 34660
intro 34661
dne 34662
intro 34663
intro 34664
intro 34665
intro 34666
gen 34667
gen 34668
gen 34669
gen 34670
mp 647 33976 34671
intro 34672
* 385 69
= 34674 1
* 112 83
* 112 69
* 127 34677
= 34678 1
* 112 32488
* 146 148
= 1 34681
spec 34304 70 34305
refl 601
law 34684
subst 34682 601 34680 34683 34685
= 34678 12271
= 34677 1
* 17 148
= 1 34689
= 34689 1
= 34689 70
refl 32488
law 34693
subst 34692 70 13491 22714 34694
subst 34691 33919 33783 33940 34695
subst 34690 32488 33783 34696 34694
* 17 64
= 34274 1
* 1 69
= 34283 59
refl 34700
law 34702
subst 34701 69 2139 13391 34703
* 13491 5
spec 33541 5 33542
* 70 5
= 34295 13491
refl 34707
law 34709
subst 34708 70 13491 22714 34710
= 1 34295
spec 33524 5 33551
subst 34712 34707 34698 34713 34710
subst 34699 34707 34705 34711 34714
subst 34699 34705 34700 34706 34715
subst 34699 34700 33783 34704 34716
= 34677 313
refl 83
law 34719
subst 34718 59 64 33517 34720
subst 34688 34698 33783 34717 34721
subst 34688 33783 32488 34697 34722
refl 34676
law 34724
subst 34687 83 32488 34723 34725
subst 34679 34680 601 34686 34726
spec 32866 59 32867
subst 34675 34676 601 34727 34728
gen 34729
gen 34730
gen 34731
gen 34732
mp 606 34673 34733
intro 34734
spec 224 1 3721
mp 223 34736 3721
* 168 1
* 17 33434
s 34739
= 34738 34740
imp 34741 89
all 34742
imp 34743 89
s 59
* 6 34745
= 34746 593
spec 34742 34745 3721
s 64
* 193 34749
* 1 1
* 1 34751
s 34752
= 34750 34753
* 6 5
s 34755
* 21921 34756
= 34757 1
+ 34751 34752
+ 34751 34759
+ 34751 34760
+ 1 34761
+ 1 34762
+ 1 34763
+ 51 34764
+ 51 34765
* 193 193
* 193 34767
s 34768
* 6 6
* 6 34770
s 34771
= 1 34772
= 34772 1
+ 34765 51
+ 591 592
+ 591 34776
+ 591 34777
+ 5 34778
+ 5 34779
+ 5 34780
+ 51 34781
+ 34782 51
= 34783 1
+ 34764 51
+ 51 34785
+ 34781 51
+ 51 34787
= 34788 219
= 34787 1
+ 51 34763
+ 1 34791
spec 12704 34763 12706
+ 34763 51
+ 1 34794
+ 34780 51
+ 5 34796
= 34797 8
= 34796 1
+ 51 34762
+ 1 34800
spec 12704 34762 12706
+ 34762 51
+ 1 34803
+ 34779 51
+ 5 34805
= 34806 8
= 34805 1
+ 51 34761
+ 1 34809
spec 12704 34761 12706
+ 34761 51
+ 1 34812
+ 34778 51
+ 5 34814
= 34815 8
= 34814 1
+ 51 34760
+ 34751 34818
+ 591 219
+ 591 1
+ 51 34821
= 34820 34822
+ 33434 8
+ 33434 1
+ 5 34825
= 34824 34826
all 34827
spec 34 34751 3721
spec 34828 51 34829
spec 34823 34760 34830
+ 34760 51
+ 34751 34832
+ 34777 51
+ 591 34834
= 34835 34821
= 34834 1
+ 51 34759
+ 34751 34838
spec 34823 34759 34830
+ 34759 51
+ 34751 34841
+ 34776 51
+ 591 34843
= 34844 34821
= 34843 1
+ 51 34752
+ 34751 34847
spec 34823 34752 34830
+ 34752 51
+ 34751 34850
+ 592 51
+ 591 34852
= 34853 34821
+ 592 1
+ 1 592
= 34855 34856
spec 15 34752 3721
spec 34857 51 34858
refl 34851
law 34860
subst 34854 34850 34847 34859 34861
+ 34776 1
+ 591 34855
= 34863 34864
+ 33434 5
+ 34866 1
= 34867 34824
all 34868
spec 23 34751 3721
spec 34869 34752 34870
spec 34865 51 34871
subst 34846 34851 34848 34862 34872
subst 34846 34848 34838 34849 34873
refl 34842
law 34875
subst 34845 34841 34838 34874 34876
+ 34777 1
+ 591 34863
= 34878 34879
spec 34869 34759 34870
spec 34880 51 34881
subst 34837 34842 34839 34877 34882
subst 34837 34839 34818 34840 34883
refl 34833
law 34885
subst 34836 34832 34818 34884 34886
+ 34778 1
+ 591 34878
= 34888 34889
spec 34869 34760 34870
spec 34890 51 34891
subst 34817 34833 34819 34887 34892
subst 34817 34819 34809 34831 34893
refl 34813
law 34895
subst 34816 34812 34809 34894 34896
+ 34779 1
+ 5 34888
= 34898 34899
spec 22 34761 12720
spec 34900 51 34901
subst 34808 34813 34810 34897 34902
subst 34808 34810 34800 34811 34903
refl 34804
law 34905
subst 34807 34803 34800 34904 34906
+ 34780 1
+ 5 34898
= 34908 34909
spec 22 34762 12720
spec 34910 51 34911
subst 34799 34804 34801 34907 34912
subst 34799 34801 34791 34802 34913
refl 34795
law 34915
subst 34798 34794 34791 34914 34916
+ 34781 1
+ 5 34908
= 34918 34919
spec 22 34763 12720
spec 34920 51 34921
subst 34790 34795 34792 34917 34922
subst 34790 34792 34765 34793 34923
refl 34786
law 34925
subst 34789 34785 34765 34924 34926
+ 34782 1
+ 51 34918
= 34928 34929
spec 13040 34764 13041
spec 34930 51 34931
subst 34784 34786 34766 34927 34932
s 34765
= 1 34783
+ 34765 0
s 34936
+ 34782 0
s 34938
= 34939 193
add0 34765
law 34941
refl 34937
law 34943
subst 34940 34936 34765 34942 34944
addS 34765 0
law 34946
subst 34784 34937 34934 34945 34947
refl 34775
law 34949
subst 34935 34775 34934 34948 34950
= 34772 193
= 34771 1
+ 1 34751
+ 1 34954
+ 51 34955
* 219 34956
+ 5 591
+ 5 34958
+ 51 34959
* 3821 34960
= 34961 1
+ 1 34760
+ 34956 34963
+ 5 34777
+ 34960 34965
= 34966 1
+ 34955 34963
+ 51 34968
+ 34959 34965
+ 51 34970
= 34971 219
= 34970 1
+ 34954 34963
+ 1 34974
+ 34958 34965
+ 5 34976
= 34977 8
= 34976 1
+ 34751 34963
+ 1 34980
+ 591 34965
+ 5 34982
= 34983 8
+ 591 8
+ 5 34821
= 34985 34986
spec 34828 1 34829
spec 34987 34760 34988
refl 34981
law 34990
subst 34984 34980 34762 34989 34991
+ 34958 1
= 34993 34986
spec 22 34751 12720
spec 34994 34963 34995
subst 34979 34981 34763 34992 34996
refl 34975
law 34998
subst 34978 34974 34763 34997 34999
+ 34959 1
+ 5 34993
= 35001 35002
spec 22 34954 12720
spec 35003 34963 35004
subst 34973 34975 34764 35000 35005
refl 34969
law 35007
subst 34972 34968 34764 35006 35008
+ 34960 1
+ 51 35001
= 35010 35011
spec 13040 34955 13041
spec 35012 34963 35013
subst 34967 34969 34765 35009 35014
* 51 34956
* 1 34956
+ 35016 35017
* 51 34960
* 5 34960
+ 35019 35020
= 35021 1
+ 34956 35017
+ 34960 35020
= 35024 35010
= 35020 1
* 1 34955
+ 52 35027
* 5 34959
+ 31613 35029
= 35030 1
+ 1 35027
+ 5 35029
= 35033 8
= 35029 1
* 1 34954
+ 34751 35036
* 5 34958
+ 591 35038
= 35039 34821
* 5 8
+ 591 59
= 35041 35042
spec 73 1 31665
spec 35043 34751 35044
refl 35037
law 35046
subst 35040 35036 34759 35045 35047
spec 35043 34954 35044
subst 35035 35037 34760 35048 35049
refl 35032
law 35051
subst 35034 35027 34760 35050 35052
+ 1 35029
= 35030 35054
refl 35028
law 35056
subst 35055 52 1 31673 35057
subst 35031 35032 34963 35053 35058
spec 31680 34955 31681
subst 35026 35028 34963 35059 35060
refl 35023
law 35062
subst 35025 35017 34963 35061 35063
+ 1 35020
= 35021 35065
= 35019 1
* 51 34955
+ 13054 35068
* 51 34959
+ 13054 35070
= 35071 1
+ 51 35068
+ 51 35070
= 35074 219
= 35070 1
* 51 34954
+ 55 35077
* 51 34958
+ 452 35079
= 35080 1
+ 1 35077
+ 5 35079
= 35083 8
= 35079 1
* 51 34751
+ 55 35086
* 51 591
+ 452 35088
= 35089 1
+ 1 35086
+ 5 35088
= 35092 8
spec 56 34751 3721
refl 35091
law 35095
subst 35093 35086 34751 35094 35096
+ 1 35088
= 35089 35098
refl 35087
law 35100
subst 35099 55 1 12766 35101
subst 35090 35091 34954 35097 35102
spec 13073 34751 13364
subst 35085 35087 34954 35103 35104
refl 35082
law 35106
subst 35084 35077 34954 35105 35107
+ 1 35079
= 35080 35109
refl 35078
law 35111
subst 35110 55 1 12766 35112
subst 35081 35082 34955 35108 35113
spec 13073 34954 13364
subst 35076 35078 34955 35114 35115
refl 35073
law 35117
subst 35075 35068 34955 35116 35118
+ 1 35070
= 35071 35120
refl 35069
law 35122
subst 35121 13054 51 13065 35123
subst 35072 35073 34956 35119 35124
spec 13070 34955 13076
subst 35067 35069 34956 35125 35126
refl 35018
law 35128
subst 35066 35016 34956 35127 35129
subst 35022 35023 34964 35064 35130
spec 3825 1 3826
spec 3824 34956 35132
subst 34962 35018 34964 35131 35133
subst 34962 34964 34765 35015 35134
* 219 34767
* 3821 34770
= 35137 3822
= 34770 1
* 219 219
* 3821 3821
= 35141 1
+ 219 34954
spec 13039 34954 13042
* 1 219
+ 13045 35145
* 5 3821
+ 13047 35147
= 35148 1
+ 219 35145
+ 3821 35147
= 35151 13038
= 35147 1
+ 52 34751
+ 31613 591
+ 1 591
= 35155 35156
refl 35154
law 35158
subst 35157 52 1 31673 35159
spec 31680 1 31681
subst 35153 35154 34954 35160 35161
refl 35150
law 35163
subst 35152 35145 34954 35162 35164
+ 1 35147
= 35148 35166
refl 35146
law 35168
subst 35167 13045 219 13078 35169
subst 35149 35150 35143 35165 35170
spec 3824 219 35132
subst 35142 35146 35143 35171 35172
subst 35142 35143 34956 35144 35173
* 219 193
* 3821 6
= 35176 3822
refl 35175
law 35178
subst 35177 193 219 13115 35179
= 34770 13119
refl 34767
law 35182
subst 35181 193 219 13115 35183
subst 35139 35175 35140 35180 35184
subst 35139 35140 34956 35174 35185
refl 35136
law 35187
subst 35138 34767 34956 35186 35188
* 1 34770
= 34771 35190
refl 34768
law 35192
subst 35191 193 219 13115 35193
subst 34953 35136 34957 35189 35194
subst 34953 34957 34765 35135 35195
refl 34769
law 35197
subst 34952 34768 34765 35196 35198
subst 34774 34934 34775 34951 35199
subst 34774 34775 34766 34933 35200
subst 34773 34769 34766 35201 35198
+ 51 34954
* 13130 35203
+ 51 34958
* 13132 35205
= 35206 1
+ 1 34963
+ 51 35208
+ 35203 35209
+ 5 34965
+ 51 35211
+ 35205 35212
= 35213 1
+ 34954 35209
+ 51 35215
+ 34958 35212
+ 51 35217
= 35218 219
= 35217 1
+ 34751 35209
+ 1 35221
+ 591 35212
+ 5 35223
= 35224 8
= 35223 1
+ 34751 35208
+ 51 35227
+ 591 35211
+ 51 35229
= 35230 219
= 35229 1
spec 34987 34963 34988
subst 35232 34981 34763 34992 35233
refl 35228
law 35235
subst 35231 35227 34763 35234 35236
spec 34823 35208 34830
subst 35226 35228 34791 35237 35238
refl 35222
law 35240
subst 35225 35221 34791 35239 35241
spec 34994 35209 34995
subst 35220 35222 34792 35242 35243
subst 35220 34792 34765 34793 35244
refl 35216
law 35246
subst 35219 35215 34765 35245 35247
+ 35205 1
+ 51 34993
= 35249 35250
spec 13040 34954 13041
spec 35251 35209 35252
subst 35214 35216 34766 35248 35253
* 51 35203
* 219 35203
+ 35255 35256
* 51 35205
* 3821 35205
+ 35258 35259
= 35260 1
+ 35203 35256
+ 35205 35259
= 35263 35249
= 35259 1
+ 1 34759
+ 35203 35266
+ 5 34776
+ 35205 35268
= 35269 1
+ 34954 35266
+ 51 35271
+ 34958 35268
+ 51 35273
= 35274 219
= 35273 1
+ 34751 35266
+ 1 35277
+ 591 35268
+ 5 35279
= 35280 8
spec 34987 34759 34988
refl 35278
law 35283
subst 35281 35277 34963 35282 35284
spec 34994 35266 34995
subst 35276 35278 35208 35285 35286
refl 35272
law 35288
subst 35275 35271 35208 35287 35289
spec 35251 35266 35252
subst 35270 35272 35209 35290 35291
* 1 35203
+ 35255 35293
* 5 35205
+ 35258 35295
= 35296 1
+ 35203 35293
+ 35205 35295
= 35299 35249
= 35295 1
+ 52 35036
+ 31613 35038
= 35303 1
+ 1 35036
+ 5 35038
= 35306 8
refl 35305
law 35308
subst 35307 35036 34759 35045 35309
+ 1 35038
= 35303 35311
refl 35302
law 35313
subst 35312 52 1 31673 35314
subst 35304 35305 35266 35310 35315
spec 31680 34954 31681
subst 35301 35302 35266 35316 35317
refl 35298
law 35319
subst 35300 35293 35266 35318 35320
+ 1 35295
= 35296 35322
= 35258 1
+ 13054 35077
+ 13054 35079
= 35326 1
+ 51 35077
+ 51 35079
= 35329 219
refl 35328
law 35331
subst 35330 35077 34954 35105 35332
= 35326 35109
refl 35325
law 35335
subst 35334 13054 51 13065 35336
subst 35327 35328 35203 35333 35337
spec 13070 34954 13076
subst 35324 35325 35203 35338 35339
refl 35294
law 35341
subst 35323 35255 35203 35340 35342
subst 35297 35298 35267 35321 35343
spec 3824 35203 35132
subst 35265 35294 35267 35344 35345
subst 35265 35267 35209 35292 35346
refl 35262
law 35348
subst 35264 35256 35209 35347 35349
+ 1 35259
= 35260 35351
refl 35257
law 35353
subst 35352 35255 35203 35340 35354
subst 35261 35262 35210 35350 35355
* 13132 1
+ 55 3822
= 35357 35358
spec 3825 219 3826
spec 35359 35203 35360
subst 35207 35257 35210 35356 35361
subst 35207 35210 34766 35254 35362
* 193 1
s 35364
* 13130 35365
* 13132 34756
= 35367 35357
= 34756 1
+ 34954 51
+ 34958 51
= 35371 1
+ 51 34751
+ 1 35373
spec 12704 34751 12706
+ 34751 51
+ 1 35376
+ 591 51
+ 5 35378
= 35379 8
= 34821 35156
spec 15 34751 3721
spec 35381 51 35382
refl 35377
law 35384
subst 35380 35376 35373 35383 35385
spec 34994 51 34995
subst 35372 35377 35374 35386 35387
subst 35372 35374 35203 35375 35388
s 34954
= 1 35371
+ 34954 0
s 35392
+ 34958 0
s 35394
= 35395 193
add0 34954
law 35397
refl 35393
law 35399
subst 35396 35392 34954 35398 35400
addS 34954 0
law 35402
subst 35372 35393 35390 35401 35403
refl 35370
law 35405
subst 35391 35370 35390 35404 35406
= 34756 193
= 34755 1
* 219 1
* 3821 5
= 35411 1
+ 55 34751
+ 452 591
= 35414 35156
refl 35413
law 35416
subst 35415 55 1 12766 35417
spec 3824 1 35132
subst 35412 35413 34954 35418 35419
= 34755 64
refl 35364
law 35422
subst 35421 193 219 13115 35423
subst 35409 35410 34954 35420 35424
refl 35365
law 35426
subst 35408 35364 34954 35425 35427
subst 35369 35390 35370 35407 35428
subst 35369 35370 35203 35389 35429
refl 35366
law 35431
subst 35368 35365 35203 35430 35432
* 1 34756
= 34757 35434
s 193
= 21921 1
+ 219 51
+ 3821 51
= 35439 1
spec 13039 51 13042
subst 35440 13143 13130 13148 35441
s 219
= 1 35439
+ 219 0
s 35445
+ 3821 0
s 35447
= 35448 193
add0 219
law 35450
refl 35446
law 35452
subst 35449 35445 219 35451 35453
addS 219 0
law 35455
subst 35440 35446 35443 35454 35456
refl 35438
law 35458
subst 35444 35438 35443 35457 35459
= 21921 193
refl 35436
law 35462
subst 35461 193 219 13115 35463
subst 35437 35443 35438 35460 35464
subst 35437 35438 13130 35442 35465
* 35436 35365
refl 35467
law 35468
subst 35435 35436 13130 35466 35469
subst 34758 35366 35204 35433 35470
subst 34758 35204 34766 35363 35471
subst 34758 34766 34769 35202 35472
subst 34754 193 5 21770 35473
mp 34747 34748 35474
intro 35475
mp 34744 3721 35476
intro 35477
gen 35478
mp 196 34737 35479
intro 35480
dne 35481
intro 35482
gen 35483
mp 599 34735 35484
intro 35485
imp 579 89
all 35487
= 30590 17
imp 35489 89
all 35490
imp 35491 89
imp 35492 89
imp 829 35493
imp 35494 89
imp 35495 89
all 35496
imp 35497 89
* 193 5
spec 248 35499 3721
spec 35498 17 35500
imp 837 89
all 35502
imp 35503 89
spec 35502 1 3721
imp 30597 837
* 627 1
+ 35507 5
= 35508 750
imp 35509 89
all 35510
imp 35511 89
imp 35512 89
imp 28444 35513
imp 35514 89
imp 35515 28453
all 35516
= 572 757
imp 35518 89
all 35519
imp 35520 89
imp 35521 89
imp 476 35522
imp 35523 89
= 757 478
imp 35525 89
all 35526
imp 35527 89
imp 35528 89
imp 476 35529
imp 35530 89
imp 35524 35531
all 35532
all 35533
spec 583 112 3721
spec 35534 17 35535
spec 35517 5 35536
spec 35506 1 35537
mp 579 35538 3721
mp 485 35505 35539
intro 35540
mp 35504 3721 35541
intro 35542
gen 35543
mp 35488 35501 35544
intro 35545
dne 35546
gen 35547
gen 35548
gen 35549
mp 590 35486 35550
intro 35551
mp 578 3721 30736
intro 35553
dne 35554
mp 476 3721 35555
mp 576 3721 3721
intro 35557
intro 35558
mp 578 3721 35559
intro 35560
dne 35561
spec 706 1 3721
= 1 30749
subst 35564 572 127 3721 30757
subst 6203 572 478 30758 35565
mp 479 35563 35566
intro 35567
mp 708 3721 35568
intro 35569
gen 35570
mp 575 35562 35571
intro 35572
dne 35573
mp 482 35556 35574
intro 35575
intro 35576
gen 35577
gen 35578
gen 35579
gen 35580
mp 584 35552 35581
intro 35582
imp 2095 556
imp 223 35584
all 35585
imp 35586 560
imp 35587 89
imp 35588 89
imp 223 35589
imp 35590 89
imp 35591 89
all 35592
imp 35593 89
imp 568 35594
all 35595
imp 2138 556
imp 223 35597
all 35598
imp 35599 200
imp 35600 89
imp 35601 89
imp 223 35602
imp 35603 89
imp 35604 89
all 35605
imp 35606 89
ind 568
= 59 168
imp 35609 89
all 35610
imp 35611 89
imp 2138 35612
imp 223 35613
all 35614
imp 102 89
imp 35615 35616
imp 35617 89
imp 35618 89
imp 229 35619
imp 35620 89
spec 35605 193 3721
mp 229 3721 33991
spec 19987 0 20669
mp 223 35624 3721
mp 2138 35625 3721
mp 2134 21897 35626
intro 35627
dne 35628
intro 35629
intro 35630
gen 35631
mp 35615 3721 35632
mp 102 35633 30572
intro 35634
mp 35618 35623 35635
intro 35636
mp 35621 35622 35637
intro 35638
mp 35607 35608 35639
imp 22060 556
imp 223 35641
all 35642
imp 35643 21797
imp 35644 89
imp 35645 89
imp 223 35646
imp 35647 89
imp 35648 89
all 35649
imp 35650 89
* 5 168
= 219 35652
imp 35653 89
all 35654
imp 35655 89
* 17 231
= 59 35657
imp 35658 89
all 35659
imp 35660 89
imp 2095 35661
imp 223 35662
all 35663
= 113 35652
imp 35665 89
all 35666
imp 35667 89
imp 35668 89
imp 35664 35669
imp 35670 89
imp 35671 89
imp 35656 35672
imp 35673 89
spec 35649 13119 3721
spec 527 6 25676
mp 223 35676 3721
mp 2091 35677 22094
mp 35656 3721 35678
= 1 168
imp 35680 89
= 70 112
imp 35682 89
all 35683
imp 35684 89
= 70 148
imp 35686 89
all 35687
imp 35688 89
imp 35685 35689
spec 540 1 3721
spec 539 5 35691
spec 35690 168 35692
imp 614 662
imp 223 35694
spec 35695 1 3721
mp 223 35696 3721
spec 216 17 33316
spec 209 168 33314
mp 2095 35699 3721
mp 35681 35700 3721
mp 235 35698 35701
mp 552 35697 35702
mp 556 35693 35703
mp 35661 3721 35704
intro 35705
= 64 35652
spec 35659 5 3721
= 13491 35657
subst 1748 1 168 3721 4068
* 1 231
= 236 35711
spec 66 168 3721
spec 35712 5 35713
subst 35709 168 1 35710 35714
mp 35707 35708 35715
intro 35716
mp 35661 3721 35717
intro 35718
mp 35681 35706 35719
intro 35720
dne 35721
intro 35722
intro 35723
gen 35724
mp 35664 3721 35725
= 8 35652
imp 35727 89
all 35728
imp 35729 89
spec 19252 1 19253
spec 19822 13119 35731
mp 121 35732 3721
spec 547 1 3721
spec 546 6 35734
mp 2091 35735 22094
mp 35730 35733 35736
mp 35668 35726 35737
intro 35738
mp 35671 35679 35739
intro 35740
mp 35674 35675 35741
intro 35742
intro 35743
mp 121 3721 3721
intro 35745
intro 35746
mp 561 3721 35747
intro 35748
dne 35749
mp 121 35744 35750
intro 35751
mp 559 3721 3721
intro 35753
intro 35754
mp 561 3721 35755
intro 35756
dne 35757
mp 559 35752 35758
intro 35759
mp 562 3721 3721
intro 35761
intro 35762
mp 564 3721 35763
intro 35764
dne 35765
mp 562 35760 35766
intro 35767
mp 564 3721 29910
intro 35769
dne 35770
mp 223 35768 35771
intro 35772
mp 565 35773 3721
mp 35651 3721 35774
intro 35775
gen 35776
mp 567 3721 35777
intro 35778
dne 35779
intro 35780
gen 35781
mp 35596 35640 35782
gen 35783
mp 570 35583 35784
intro 35785
+ 12249 1
= 35787 69
imp 35788 89
all 35789
imp 35790 89
= 25 12249
imp 35792 89
all 35793
imp 35794 89
= 113 12251
imp 35796 89
all 35797
imp 35798 89
= 19171 5
imp 35800 89
all 35801
imp 35802 89
imp 35803 121
imp 35799 35804
spec 19823 31613 19824
spec 35805 59 35806
= 5 31613
imp 402 121
spec 110 5 3721
spec 35809 31613 35810
= 1 12249
refl 31613
law 35813
subst 35812 31613 5 26622 35814
mp 35808 35811 35815
mp 35795 35807 35816
= 19171 148
imp 35818 89
all 35819
imp 35820 89
imp 223 35821
imp 20091 35822
all 20097
= 2244 112
imp 35825 89
all 35826
imp 35827 89
= 18616 148
imp 35829 89
all 35830
imp 35831 89
imp 108 35832
imp 35828 35833
all 35834
all 35835
spec 157 5 3721
spec 35836 5 35837
spec 35824 51 35838
spec 35823 1 35839
mp 29941 35840 29943
mp 223 35841 3721
mp 35791 35817 35842
intro 35843
gen 35844
gen 35845
mp 548 35786 35846
intro 35847
= 12271 279
imp 35849 89
all 35850
imp 35851 89
* 112 64
= 35853 69
spec 35850 64 3721
* 127 2139
= 35856 1
* 313 5
* 395 17
= 35859 13491
refl 35858
law 35861
subst 35860 313 17 3721 35862
= 1 35859
spec 26290 5 26822
subst 35864 35858 35853 35865 35862
subst 35857 35858 69 35863 35866
mp 35854 35855 35867
intro 35868
mp 35852 3721 35869
intro 35870
gen 35871
mp 532 3721 35872
intro 35873
dne 35874
intro 35875
gen 35876
gen 35877
gen 35878
mp 541 35848 35879
intro 35880
+ 13054 1
= 35882 69
imp 35883 89
all 35884
imp 35885 89
= 219 13054
imp 35887 89
all 35888
imp 35889 89
= 35882 5
imp 35891 89
all 35892
imp 35893 89
imp 35894 223
imp 35890 35895
spec 19988 13054 19989
spec 35896 59 35897
= 51 13054
= 51 1
imp 35900 223
spec 110 51 3721
spec 35901 13054 35902
= 1 13054
refl 13054
law 35905
subst 35904 13054 51 13065 35906
mp 35899 35903 35907
mp 35890 35898 35908
= 35882 148
imp 35910 89
all 35911
imp 35912 89
imp 223 35913
imp 274 35914
= 14167 395
imp 35916 89
all 35917
imp 35918 89
imp 108 35919
imp 610 35920
all 35921
spec 31180 5 31181
spec 35922 51 35923
spec 35915 1 35924
mp 301 35925 3721
mp 223 35926 3721
mp 35886 35909 35927
intro 35928
intro 35929
gen 35930
gen 35931
mp 529 35881 35932
intro 35933
= 51 459
imp 35935 89
all 35936
imp 35937 89
imp 35938 89
imp 457 35939
imp 35940 89
= 51 478
imp 35942 89
all 35943
imp 35944 89
imp 35945 89
imp 476 35946
imp 35947 89
s 1969
+ 35949 1
= 35950 491
imp 35951 89
all 35952
imp 35953 89
+ 496 1969
= 51 35955
imp 35956 89
all 35957
imp 35958 89
imp 35959 89
imp 35954 35960
imp 35961 89
imp 35948 35962
imp 470 35963
all 35964
all 35965
imp 35941 89
imp 35966 35967
imp 35968 89
imp 35969 89
imp 35941 35970
imp 35971 89
imp 35972 89
all 35973
imp 35974 89
spec 518 51 3721
s 13054
= 451 35977
imp 35978 89
all 35979
imp 35980 89
* 1 35977
+ 35982 51
= 51 35983
imp 35984 89
all 35985
imp 35986 89
imp 35987 89
imp 35981 35988
imp 35989 89
* 168 51
s 35991
= 7 35992
imp 35993 89
all 35994
imp 35995 89
* 1 35992
+ 35997 5
= 51 35998
imp 35999 89
all 36000
imp 36001 89
imp 36002 89
imp 35996 36003
imp 36004 89
s 1921
+ 36006 1
* 489 51
s 36008
= 36007 36009
imp 36010 89
all 36011
imp 36012 89
* 1 36009
+ 36014 1921
= 51 36015
imp 36016 89
all 36017
imp 36018 89
imp 36019 89
imp 36013 36020
imp 36021 89
imp 36005 36022
imp 470 36023
all 36024
all 36025
imp 35990 89
imp 36026 36027
imp 36028 89
imp 36029 89
imp 35990 36030
imp 36031 89
spec 35973 51 3721
+ 450 0
= 36034 35977
spec 35979 0 3721
= 36034 1
= 1 35977
= 35977 1
= 35977 193
refl 35977
law 36041
subst 36040 13054 51 13065 36042
subst 36039 450 3796 3846 36043
subst 36038 35977 3796 36044 36042
+ 3796 0
add0 3796
law 36047
= 36034 3793
refl 36034
law 36050
subst 36049 450 3796 3846 36051
subst 36037 36046 3796 36048 36052
subst 36037 3796 35977 36045 36053
mp 36035 36036 36054
intro 36055
mp 35981 3721 36056
* 0 35977
+ 36058 51
= 51 36059
spec 35985 0 3721
= 1 36059
= 36059 1
= 36059 3861
= 36058 1
* 0 3796
spec 49 3796 3721
= 36058 48
refl 36058
law 36069
subst 36068 35977 3796 36044 36070
subst 36065 36066 0 36067 36071
refl 36059
law 36073
subst 36064 36058 0 36072 36074
subst 36063 4735 51 4736 36075
subst 36062 36059 51 36076 36074
mp 36060 36061 36077
intro 36078
mp 35987 36057 36079
intro 36080
mp 35990 3721 36081
mp 36026 3721 30005
mp 35990 36083 36081
intro 36084
mp 36029 36082 36085
intro 36086
mp 36032 36033 36087
intro 36088
mp 35975 35976 36089
intro 36090
gen 36091
mp 521 35934 36092
intro 36093
imp 325 89
all 36095
spec 8302 5 8303
spec 282 1 3721
imp 1328 2569
= 18484 359
imp 36100 89
all 36101
imp 36102 89
imp 36103 89
imp 278 36104
imp 36105 89
imp 610 36106
imp 36107 89
imp 36099 36108
imp 36109 89
imp 36110 281
imp 1518 36111
= 18616 750
imp 36113 89
imp 18029 36114
imp 36115 89
imp 36116 89
all 36117
imp 36118 89
imp 2230 36119
imp 36120 89
imp 18614 36121
imp 36122 89
imp 1446 2566
= 25782 750
imp 36125 89
all 36126
imp 36127 89
imp 36128 89
imp 394 36129
imp 36130 89
imp 2230 36131
imp 36132 89
imp 36124 36133
imp 36134 89
imp 36135 397
imp 36123 36136
all 36137
imp 268 2563
= 314 757
imp 36140 89
all 36141
imp 36142 89
imp 36143 89
imp 253 36144
imp 36145 89
imp 274 36146
imp 36147 89
imp 36139 36148
imp 36149 89
imp 36150 20131
imp 3348 36151
all 36152
all 36153
spec 425 112 3721
spec 36154 17 36155
spec 36138 5 36156
spec 36112 1 36157
mp 291 36158 3721
mp 325 36159 3721
mp 255 36098 36160
intro 36161
mp 20054 3721 36162
intro 36163
gen 36164
mp 36096 36097 36165
intro 36166
dne 36167
intro 36168
gen 36169
gen 36170
gen 36171
mp 449 36094 36172
intro 36173
+ 34082 1
= 36175 148
imp 36176 89
all 36177
imp 36178 89
= 432 34082
imp 36180 89
all 36181
imp 36182 89
= 1291 29614
imp 36184 89
all 36185
imp 36186 89
+ 29614 1
= 36188 5
imp 36189 89
all 36190
imp 36191 89
= 1291 5
imp 36193 89
all 36194
imp 36195 89
imp 36192 36196
imp 36187 36197
= 26723 17
imp 36199 89
all 36200
imp 36201 89
= 26723 5
imp 36203 89
all 36204
imp 36205 89
imp 108 36206
imp 36202 36207
all 36208
spec 125 33428 3721
spec 36209 19681 36210
spec 36198 70 36211
+ 146 51
+ 36213 1
= 36214 34082
imp 36215 89
all 36216
imp 36217 89
= 432 36213
imp 36219 89
all 36220
imp 36221 89
+ 1289 51
= 1291 36223
imp 36224 89
all 36225
imp 36226 89
+ 36223 1
= 36228 5
imp 36229 89
all 36230
imp 36231 89
imp 36232 36196
imp 36227 36233
+ 148 51
spec 36209 36235 36210
spec 36234 19681 36236
= 33428 36235
= 431 1
imp 36239 36196
spec 110 33428 3721
spec 36240 36235 36241
= 1 36213
= 36213 1
spec 34271 51 34272
= 36213 3861
refl 36235
law 36247
subst 36246 148 1921 32886 36248
subst 36244 33635 33448 36245 36249
subst 36243 36235 33448 36250 36248
+ 26262 51
= 1 36252
= 36252 1
+ 26262 0
s 36255
= 36256 193
add0 1921
law 36258
refl 33641
law 36260
subst 36257 33640 1921 36259 36261
addS 1921 0
law 36263
subst 36254 33641 36006 36262 36264
refl 33635
law 36266
subst 36253 33635 36006 36265 36267
= 431 193
refl 33428
law 36270
subst 36269 148 1921 32886 36271
subst 36239 36006 33635 36268 36272
subst 36239 33635 33448 36245 36273
subst 36239 33448 36235 36251 36274
mp 36238 36242 36275
mp 36222 36237 36276
+ 146 17
+ 36278 1
= 36279 34082
imp 36280 89
all 36281
imp 36282 89
= 36214 36278
imp 36284 89
all 36285
imp 36286 89
+ 1289 112
= 36228 36288
imp 36289 89
all 36290
imp 36291 89
+ 36288 1
= 36293 5
imp 36294 89
all 36295
imp 36296 89
imp 36297 36232
imp 36292 36298
+ 25431 51
+ 36300 1
= 36301 17
imp 36302 89
all 36303
imp 36304 89
= 36301 5
imp 36306 89
all 36307
imp 36308 89
imp 108 36309
imp 36305 36310
all 36311
+ 148 5
spec 125 36235 3721
spec 36312 36313 36314
spec 36299 19681 36315
= 147 146
imp 36317 89
all 36318
imp 36319 89
= 20073 1289
imp 36321 89
all 36322
imp 36323 89
= 36228 26219
imp 36325 89
all 36326
imp 36327 89
imp 223 36328
imp 36324 36329
+ 25431 1
= 36331 25431
imp 36332 89
all 36333
imp 36334 89
+ 25431 17
+ 36336 1
+ 25431 5
= 36337 36338
imp 36339 89
all 36340
imp 36341 89
imp 108 36342
imp 36335 36343
all 36344
= 2788 112
imp 36346 89
all 36347
imp 36348 89
+ 2787 17
+ 36350 1
= 36351 135
imp 36352 89
all 36353
imp 36354 89
imp 108 36355
imp 36349 36356
all 36357
all 36358
spec 144 148 3721
spec 36359 148 36360
spec 36345 51 36361
spec 36330 5 36362
spec 92 148 3721
mp 36320 36363 36364
mp 301 36365 3721
mp 36287 36316 36366
= 36313 19681
= 36278 1
imp 36369 36297
spec 110 36313 3721
spec 36370 19681 36371
= 1 34082
subst 36373 19681 34400 34549 34547
+ 1921 5
spec 34271 5 34272
= 36278 42
refl 36313
law 36378
subst 36377 148 1921 32886 36379
subst 36369 36375 34400 36376 36380
subst 36369 34400 19681 36374 36381
mp 36368 36372 36382
mp 36283 36367 36383
mp 36218 36277 36384
mp 36183 36212 36385
= 36188 395
imp 36387 89
all 36388
imp 36389 89
imp 121 36390
imp 20516 36391
* 1001 17
+ 36393 1
= 36394 19124
imp 36395 89
all 36396
imp 36397 89
imp 108 36398
imp 20526 36399
all 36400
* 3167 17
+ 36402 1
= 36403 148
imp 36404 89
all 36405
imp 36406 89
imp 108 36407
imp 20539 36408
all 36409
all 36410
spec 157 231 3721
spec 36411 17 36412
spec 36401 5 36413
spec 36392 1 36414
mp 430 36415 3721
mp 108 36416 3721
mp 36179 36386 36417
intro 36418
intro 36419
intro 36420
gen 36421
gen 36422
gen 36423
gen 36424
mp 443 36174 36425
intro 36426
imp 36110 284
imp 1518 36428
imp 610 36429
imp 36135 400
imp 36123 36431
imp 2230 36432
all 36433
imp 36150 20134
imp 3348 36435
imp 274 36436
all 36437
all 36438
spec 419 112 3721
spec 36439 17 36440
spec 36434 5 36441
spec 36430 1 36442
mp 274 36443 13929
mp 291 36444 3721
mp 325 36445 3721
mp 257 36446 20427
intro 36447
dne 36448
mp 255 3721 36449
intro 36450
spec 3 1 3721
= 279 1
* 0 5
spec 49 5 3721
= 279 13491
refl 69
law 36457
subst 36456 17 0 3721 36458
subst 36453 36454 0 36455 36459
subst 13388 69 0 36460 13393
subst 13382 2 1 36452 36461
subst 13382 1 112 28305 36462
mp 255 3721 36463
intro 36464
mp 5161 36451 36465
intro 36466
dne 36467
intro 36468
intro 36469
gen 36470
gen 36471
gen 36472
gen 36473
mp 426 36427 36474
intro 36475
mp 274 27973 3721
= 687 127
imp 36478 89
imp 18471 36479
imp 36480 89
= 18030 750
imp 36482 89
imp 18029 36483
imp 36484 89
imp 5130 89
imp 1766 36486
imp 25423 28207
imp 27990 36488
spec 28018 1 28068
spec 36489 17 36490
mp 27981 36491 3721
mp 28160 36492 3721
mp 5130 3721 3721
intro 36494
intro 36495
mp 36487 36493 36496
intro 36497
dne 36498
subst 36485 5 17 36499 3721
intro 36500
mp 28160 36501 28224
mp 390 3721 36502
intro 36503
gen 36504
mp 28154 3721 36505
intro 36506
dne 36507
intro 36508
mp 28155 36509 28238
intro 36510
mp 18471 36511 28246
intro 36512
mp 610 28258 3721
mp 28158 36513 36514
intro 36515
mp 281 36516 28097
intro 36517
mp 278 36518 28105
intro 36519
mp 284 36520 3721
mp 36481 3721 36521
intro 36522
gen 36523
mp 286 36477 36524
intro 36525
dne 36526
intro 36527
intro 36528
intro 36529
gen 36530
gen 36531
gen 36532
gen 36533
mp 420 36476 36534
intro 36535
= 359 193
imp 36537 89
all 36538
spec 224 127 3721
imp 2325 223
imp 31155 36541
spec 19988 168 19989
spec 36542 127 36543
imp 97 229
spec 175 0 3721
spec 36545 17 36546
mp 13919 36547 13924
mp 22054 36544 36548
intro 28222
intro 36550
mp 389 3721 36551
intro 36552
dne 36553
mp 384 36549 36554
mp 2230 36540 36555
imp 401 89
imp 12056 36557
imp 36558 89
* 193 127
+ 36560 112
= 36561 750
imp 36562 89
imp 9991 36563
imp 36564 89
* 193 17
+ 36566 5
= 36567 750
imp 36568 89
imp 173 36569
imp 36570 89
imp 18639 6203
imp 19243 36572
spec 214 127 3721
spec 36573 17 36574
= 380 168
imp 36576 89
all 36577
imp 36578 89
+ 33092 17
= 36580 757
+ 58 127
= 36582 757
imp 36583 614
imp 36581 36584
imp 36579 36585
= 358 231
imp 36587 89
all 36588
imp 36589 89
+ 34236 112
= 36591 902
+ 34738 359
= 36593 902
imp 36594 204
imp 36592 36595
imp 36590 36596
all 36597
= 1589 357
imp 36599 89
all 36600
imp 36601 89
+ 19681 127
= 36603 935
= 800 935
imp 36605 204
imp 36604 36606
imp 36602 36607
all 36608
all 36609
= 366 1469
= 369 1469
imp 36612 204
imp 36611 36613
imp 364 36614
all 36615
all 36616
all 36617
all 36618
spec 378 750 3721
spec 36619 1 36620
spec 30860 5 36621
spec 36610 112 36622
spec 36598 17 36623
spec 36586 127 36624
mp 173 36625 3721
mp 36568 36626 3721
mp 36562 36627 3721
mp 35828 36575 36628
= 1589 168
imp 36630 89
all 36631
imp 36632 89
+ 31002 127
= 36634 757
+ 58 17
= 36636 757
imp 36637 18639
imp 36635 36638
imp 36633 36639
= 1477 231
imp 36641 89
all 36642
imp 36643 89
+ 34236 359
= 36645 902
+ 34738 112
= 36647 902
imp 36648 204
imp 36646 36649
imp 36644 36650
all 36651
= 6130 357
imp 36653 89
all 36654
imp 36655 89
+ 19681 750
= 36657 935
imp 36658 36606
imp 36656 36659
all 36660
all 36661
spec 30860 112 36621
spec 36662 5 36663
spec 36652 127 36664
spec 36640 17 36665
mp 9991 36666 3721
mp 36562 36667 3721
mp 36568 36668 3721
mp 19192 36629 36669
mp 12056 3721 36670
+ 36560 5
= 36561 36672
= 12729 42
imp 36674 12056
spec 30785 5 30786
spec 36675 36560 36676
= 36634 1
= 36580 36636
subst 2566 127 17 36670 19310
refl 36567
law 36681
subst 36679 17 127 36680 36682
= 1 36580
subst 36684 36567 750 3721 36682
subst 23051 36567 36672 36683 36685
subst 36678 750 36672 36686 3721
mp 36673 36677 36687
mp 401 36671 36688
intro 36689
intro 36690
mp 36568 3721 3721
intro 36692
intro 36693
mp 36570 3721 36694
intro 36695
dne 36696
mp 36568 36691 36697
intro 36698
mp 173 3721 3721
intro 36700
intro 36701
mp 36570 3721 36702
intro 36703
dne 36704
mp 173 36699 36705
intro 36706
+ 1209 17
= 36708 757
imp 36709 89
imp 16837 36710
imp 36711 89
subst 36712 359 193 3721 3721
mp 36571 36707 36713
intro 36714
mp 36562 3721 3721
intro 36716
intro 36717
mp 36564 3721 36718
intro 36719
dne 36720
mp 36562 36715 36721
intro 36722
mp 9991 3721 3721
intro 36724
intro 36725
mp 36564 3721 36726
intro 36727
dne 36728
mp 9991 36723 36729
intro 36730
+ 20720 127
= 36732 757
imp 36733 89
imp 12923 36734
imp 36735 89
subst 36736 359 193 3721 3721
mp 36565 36731 36737
mp 36559 3721 36738
intro 36739
gen 36740
mp 36539 36556 36741
intro 36742
dne 36743
intro 36744
intro 36745
gen 36746
gen 36747
gen 36748
gen 36749
gen 36750
gen 36751
mp 413 36536 36752
intro 36753
s 30789
+ 36755 1
= 36756 30789
imp 36757 89
all 36758
imp 36759 89
spec 181 366 3721
+ 30804 1
= 36762 30789
imp 36763 89
all 36764
imp 36765 89
= 36756 30804
imp 36767 89
all 36768
imp 36769 89
+ 27741 359
s 36771
+ 36772 1
+ 36393 127
= 36773 36774
imp 36775 89
all 36776
imp 36777 89
+ 36774 1
= 36779 5
imp 36780 89
all 36781
imp 36782 89
= 36773 5
imp 36784 89
all 36785
imp 36786 89
imp 36783 36787
imp 36778 36788
* 3167 127
+ 36790 750
s 36791
+ 36792 1
= 36793 17
imp 36794 89
all 36795
imp 36796 89
= 36793 5
imp 36798 89
all 36799
imp 36800 89
imp 108 36801
imp 36797 36802
all 36803
s 366
spec 125 36805 3721
spec 36804 369 36806
spec 36789 366 36807
+ 27388 360
+ 36809 1
= 36810 30804
imp 36811 89
all 36812
imp 36813 89
= 36756 36809
imp 36815 89
all 36816
imp 36817 89
+ 27741 1001
= 36773 36819
imp 36820 89
all 36821
imp 36822 89
+ 36819 1
= 36824 5
imp 36825 89
all 36826
imp 36827 89
imp 36828 36787
imp 36823 36829
+ 365 357
spec 36804 36831 36806
spec 36830 369 36832
+ 27388 357
+ 36834 1
= 36835 36809
imp 36836 89
all 36837
imp 36838 89
= 36756 36834
imp 36840 89
all 36841
imp 36842 89
+ 27741 360
= 36773 36844
imp 36845 89
all 36846
imp 36847 89
+ 36844 1
= 36849 5
imp 36850 89
all 36851
imp 36852 89
imp 36853 36787
imp 36848 36854
+ 365 231
spec 36804 36856 36806
spec 36855 36831 36857
= 36805 36856
= 36755 1
imp 36860 36787
spec 110 36805 3721
spec 36861 36856 36862
= 1 36834
addS 365 112
law 36865
refl 36856
law 36867
subst 36864 36856 36805 36866 36868
mp 36859 36863 36869
mp 36843 36858 36870
+ 27388 1
= 36872 27388
imp 36873 89
all 36874
imp 36875 89
+ 27741 1
= 36877 27741
imp 36878 89
all 36879
imp 36880 89
+ 27741 5
= 36849 36882
imp 36883 89
all 36884
imp 36885 89
imp 12923 36886
imp 36881 36887
+ 36790 1
= 36889 36790
imp 36890 89
all 36891
imp 36892 89
+ 36790 17
+ 36894 1
+ 36790 5
= 36895 36896
imp 36897 89
all 36898
imp 36899 89
imp 108 36900
imp 36893 36901
all 36902
+ 29102 1
= 36904 112
imp 36905 89
all 36906
imp 36907 89
+ 29102 17
+ 36909 1
= 36910 135
imp 36911 89
all 36912
imp 36913 89
imp 108 36914
imp 36908 36915
all 36916
all 36917
spec 144 365 3721
spec 36918 365 36919
spec 36903 231 36920
spec 36888 357 36921
spec 92 365 3721
mp 36876 36922 36923
mp 364 36924 3721
mp 36839 36871 36925
mp 36818 36833 36926
+ 1182 1
= 36928 30804
imp 36929 89
all 36930
imp 36931 89
= 36810 1182
imp 36933 89
all 36934
imp 36935 89
= 36824 36393
imp 36937 89
all 36938
imp 36939 89
= 36394 5
imp 36941 89
all 36942
imp 36943 89
imp 36944 36828
imp 36940 36945
+ 36790 3167
+ 36947 1
= 36948 17
imp 36949 89
all 36950
imp 36951 89
= 36948 5
imp 36953 89
all 36954
imp 36955 89
imp 108 36956
imp 36952 36957
all 36958
spec 125 36831 3721
spec 36959 368 36960
spec 36946 369 36961
* 360 168
+ 36963 1
= 36964 1182
imp 36965 89
all 36966
imp 36967 89
= 36810 36963
imp 36969 89
all 36970
imp 36971 89
* 1001 231
= 36824 36973
imp 36974 89
all 36975
imp 36976 89
+ 36973 1
= 36978 5
imp 36979 89
all 36980
imp 36981 89
imp 36982 36828
imp 36977 36983
* 357 6
spec 36959 36985 36960
spec 36984 368 36986
= 36831 36985
= 36809 1
imp 36989 36828
spec 110 36831 3721
spec 36990 36985 36991
= 1 36963
mulS 357 5
law 36994
refl 36985
law 36996
subst 36993 36985 36831 36995 36997
mp 36988 36992 36998
mp 36972 36987 36999
= 36978 1590
imp 37001 89
all 37002
imp 37003 89
imp 16837 37004
imp 27740 37005
= 6130 3167
imp 37007 89
all 37008
imp 37009 89
= 36403 17924
imp 37011 89
all 37012
imp 37013 89
imp 108 37014
imp 37010 37015
all 37016
= 1415 112
imp 37018 89
all 37019
imp 37020 89
* 1414 17
+ 37022 1
= 37023 148
imp 37024 89
all 37025
imp 37026 89
imp 108 37027
imp 37021 37028
all 37029
all 37030
spec 157 357 3721
spec 37031 357 37032
spec 37017 6 37033
spec 37006 1 37034
mp 18886 37035 27774
mp 186 37036 3721
mp 36968 37000 37037
mp 36936 36962 37038
= 369 369
spec 36930 17 3721
mp 37040 37041 30918
intro 37042
mp 36932 37039 37043
mp 36814 36927 37044
mp 36770 36808 37045
= 369 366
= 30804 1
imp 37048 36783
spec 110 369 3721
spec 37049 366 37050
= 1 30789
refl 366
law 37053
subst 37052 366 359 3721 37054
subst 37048 359 366 37055 3721
mp 37047 37051 37056
mp 36766 37046 37057
mp 36760 36761 37058
intro 37059
mp 186 37060 20226
intro 37061
dne 37062
intro 37063
intro 37064
intro 37065
gen 37066
gen 37067
gen 37068
gen 37069
gen 37070
gen 37071
mp 379 36754 37072
intro 37073
imp 1748 89
spec 209 5 33314
imp 560 552
spec 206 5 3721
spec 37077 1 37078
mp 200 37079 3721
mp 204 37076 37080
spec 35809 1 35810
subst 1748 1 5 3721 4068
mp 104 37082 37083
mp 108 3721 37084
intro 37085
mp 37075 37081 37086
intro 37087
gen 37088
gen 37089
mp 356 37074 37090
intro 37091
imp 3216 89
all 37093
imp 37094 89
imp 223 37095
spec 266 5 3721
spec 37096 1 37097
mp 223 37098 21586
imp 36096 89
imp 36110 89
all 37101
imp 37102 89
spec 37101 1 3721
imp 284 36110
imp 400 36135
all 37106
imp 20134 36150
all 37108
all 37109
spec 329 112 3721
spec 37110 17 37111
spec 37107 5 37112
spec 37105 1 37113
mp 258 37114 3721
mp 325 37104 37115
intro 37116
mp 37103 3721 37117
intro 37118
gen 37119
mp 260 3721 37120
intro 37121
dne 37122
mp 37100 3721 37123
intro 37124
gen 37125
mp 263 37099 37126
intro 37127
dne 37128
mp 351 3721 37129
intro 37130
= 5 5
imp 191 37132
+ 59 17
= 37134 17
imp 37135 89
all 37136
imp 37137 89
imp 37138 89
imp 186 37139
imp 37140 89
imp 223 37141
imp 37142 89
imp 37133 37143
imp 37144 89
spec 349 5 3721
intro 16442
mp 37133 3721 37147
mp 223 21120 3721
mp 2531 37149 21127
intro 37150
dne 37151
intro 37152
mp 37142 37148 37153
intro 37154
mp 37145 37146 37155
intro 37156
mp 351 3721 37157
intro 37158
mp 192 37131 37159
intro 37160
dne 37161
gen 37162
gen 37163
mp 353 37092 37164
intro 37165
spec 4793 17 4794
imp 186 223
imp 2091 37168
spec 19988 193 19989
spec 37169 17 37170
spec 36545 1 36546
mp 97 37172 16845
mp 229 37171 37173
mp 253 37174 20435
mp 274 37167 37175
mp 13914 37176 16415
intro 37177
dne 37178
intro 37179
mp 312 3721 37180
mp 253 3721 20435
spec 316 5 3721
mp 255 37183 20430
intro 37184
mp 318 37182 37185
intro 37186
intro 37187
mp 322 37181 37188
intro 37189
intro 37190
gen 37191
gen 37192
gen 37193
gen 37194
mp 330 37166 37195
intro 37196
imp 1081 89
all 37198
imp 37199 89
imp 20127 89
all 37201
imp 37202 89
spec 37201 5 3721
imp 284 1518
imp 400 36123
all 37206
imp 20134 3348
all 37208
all 37209
spec 295 112 3721
spec 37210 17 37211
spec 37207 5 37212
spec 37205 1 37213
mp 258 37214 3721
mp 291 37204 37215
intro 37216
mp 37203 3721 37217
intro 37218
gen 37219
mp 260 3721 37220
intro 37221
dne 37222
mp 37200 3721 37223
intro 37224
gen 37225
mp 263 37099 37226
intro 37227
dne 37228
mp 308 3721 37229
intro 37230
+ 18399 1
= 37232 17
imp 37233 89
imp 336 37234
imp 37235 89
imp 37236 89
all 37237
imp 37238 89
imp 223 37239
imp 37240 89
imp 1902 37241
imp 37242 89
spec 306 0 3721
mp 37240 21869 37153
intro 37245
mp 37243 37244 37246
intro 37247
mp 308 3721 37248
intro 37249
mp 192 37231 37250
intro 37251
dne 37252
gen 37253
gen 37254
mp 310 37197 37255
intro 37256
mp 270 3721 37180
spec 285 1 3721
mp 258 37259 3721
intro 37260
intro 37261
mp 288 37258 37262
intro 37263
intro 37264
gen 37265
gen 37266
gen 37267
gen 37268
mp 296 37257 37269
intro 37270
imp 1077 89
all 37272
imp 37273 89
imp 18532 89
all 37275
imp 37276 89
+ 34738 5
= 37278 127
imp 37279 89
all 37280
imp 37281 89
imp 37282 89
imp 16813 37283
imp 37284 89
imp 37285 89
all 37286
spec 248 1 3721
spec 247 17 37288
+ 19681 1
= 37290 359
imp 37291 89
imp 33115 37292
imp 37293 89
imp 37294 89
all 37295
imp 37296 89
imp 37297 89
all 37298
imp 37299 89
+ 365 1
= 37301 750
imp 37302 89
imp 33197 37303
imp 37304 89
imp 37305 89
all 37306
imp 37307 89
imp 37308 89
all 37309
imp 37310 89
spec 37309 1 3721
imp 799 37280
imp 37313 89
spec 37295 5 3721
mp 37279 30962 3721
intro 37316
mp 37314 37315 37317
intro 37318
mp 37297 37312 37319
intro 37320
mp 37311 3721 37321
intro 37322
gen 37323
mp 37281 3721 37324
intro 37325
dne 37326
intro 37327
mp 37282 3721 3721
intro 37329
intro 37330
mp 37284 3721 37331
intro 37332
dne 37333
mp 37282 37328 37334
intro 37335
mp 16813 3721 3721
intro 37337
intro 37338
mp 37284 3721 37339
intro 37340
dne 37341
mp 16813 37336 37342
intro 37343
mp 37285 37344 3721
mp 37300 3721 37345
intro 37346
gen 37347
mp 37287 37289 37348
intro 37349
dne 37350
subst 37277 193 5 21770 37351
mp 37274 3721 37352
intro 37353
gen 37354
mp 196 34737 37355
intro 37356
dne 37357
intro 37358
gen 37359
gen 37360
mp 267 37271 37361
intro 37362
= 237 168
imp 37364 89
all 37365
imp 37366 89
imp 37367 89
imp 235 37368
imp 37369 89
imp 37370 89
all 37371
imp 37372 89
imp 247 37373
all 37374
= 37278 0
imp 37376 89
all 37377
imp 37378 89
imp 37379 89
imp 16813 37380
imp 37381 89
imp 37382 89
all 37383
imp 37384 89
ind 247
+ 58 0
= 37387 0
imp 37388 89
all 37389
imp 37390 89
imp 37391 89
imp 229 37392
imp 37393 89
spec 37383 0 3721
* 193 0
+ 37396 0
= 37397 0
spec 37389 0 3721
* 6 0
+ 37400 0
= 37401 1
mul0 193
law 37403
add0 37396
law 37405
subst 37402 37396 0 37404 37406
mp 37398 37399 37407
intro 37408
mp 37391 35623 37409
intro 37410
mp 37394 37395 37411
intro 37412
mp 37385 37386 37413
+ 368 5
= 37415 231
imp 37416 89
all 37417
imp 37418 89
imp 37419 89
imp 33115 37420
imp 37421 89
imp 37422 89
all 37423
imp 37424 89
mp 241 3721 3721
intro 37426
intro 37427
mp 243 3721 37428
intro 37429
dne 37430
+ 30791 5
= 37432 357
imp 37433 89
all 37434
imp 37435 89
imp 37436 89
imp 33197 37437
imp 37438 89
imp 37439 89
all 37440
imp 37441 89
= 6 231
imp 37443 89
= 28655 357
imp 37445 89
all 37446
imp 37447 89
+ 368 168
= 37449 231
imp 37450 89
all 37451
imp 37452 89
imp 37453 89
imp 37448 37454
imp 37455 89
spec 37440 6 3721
imp 20395 89
= 2097 5
imp 37459 89
all 37460
imp 37461 89
imp 37458 37462
imp 16837 37463
spec 210 6 3721
spec 37464 231 37465
mp 29949 37466 3721
mp 37444 37467 3721
mp 37448 3721 37468
+ 236 6
= 37470 168
spec 37451 1 3721
+ 365 168
= 37473 1
s 237
s 30779
= 37476 193
refl 37475
law 37478
subst 37477 237 17 3721 37479
addS 236 5
law 37481
subst 37474 37475 168 37480 37482
mp 37471 37472 37483
intro 37484
mp 37453 37469 37485
intro 37486
mp 37456 37457 37487
intro 37488
mp 37442 3721 37489
intro 37490
+ 368 0
= 37492 231
imp 37493 89
all 37494
imp 37495 89
imp 37496 89
imp 31155 37497
imp 37498 89
spec 37440 0 3721
spec 229 112 3721
mp 31155 3721 37501
* 231 193
+ 37503 0
= 37504 168
spec 37494 193 3721
+ 36985 0
= 37507 1
+ 236 231
= 36831 1
+ 64 1
+ 64 168
= 37511 37512
= 1 357
refl 6
law 37515
subst 35680 6 231 3721 37516
subst 37514 231 6 37517 20294
+ 58 6
refl 37519
law 37520
subst 37513 6 231 37518 37521
subst 37510 37470 168 37483 37522
mulS 231 1
law 37524
add0 37503
law 37526
subst 37508 37503 37509 37525 37527
subst 37508 37509 168 37523 37528
mp 37505 37506 37529
intro 37530
mp 37496 37502 37531
intro 37532
mp 37499 37500 37533
intro 37534
mp 37442 3721 37535
intro 37536
mp 37444 37491 37537
intro 37538
dne 37539
mp 37442 3721 37540
intro 37541
gen 37542
mp 240 37431 37543
intro 37544
dne 37545
intro 37546
mp 243 3721 30946
intro 37548
dne 37549
mp 235 37547 37550
mp 37425 3721 37551
intro 37552
gen 37553
mp 246 3721 37554
intro 37555
dne 37556
intro 37557
gen 37558
mp 37375 37414 37559
gen 37560
mp 249 37363 37561
intro 37562
gen 37173
mp 230 37563 37564
intro 37565
mp 192 21726 37151
intro 37567
gen 37568
mp 225 37566 37569
intro 37570
+ 3749 1
= 37572 13097
imp 37573 89
all 37574
imp 37575 89
= 3765 18
imp 37577 89
all 37578
imp 37579 89
imp 37580 19820
all 37581
spec 166 5 3721
spec 37582 1 37583
spec 164 51 37584
= 169 13097
imp 37586 89
all 37587
imp 37588 89
= 37572 168
imp 37590 89
all 37591
imp 37592 89
+ 3751 1
= 37594 231
imp 37595 89
all 37596
imp 37597 89
= 37594 5
imp 37599 89
all 37600
imp 37601 89
imp 16837 37602
imp 37598 37603
+ 12733 1
= 37605 17
imp 37606 89
all 37607
imp 37608 89
= 37605 5
imp 37610 89
all 37611
imp 37612 89
imp 108 37613
imp 37609 37614
all 37615
spec 125 13097 3721
spec 37616 6 37617
spec 37604 3861 37618
= 13097 6
imp 20400 37602
spec 110 13097 3721
spec 37621 6 37622
subst 35680 6 3821 20413 37516
subst 20400 3821 6 37624 20398
mp 37620 37623 37625
mp 37593 37619 37626
= 7 13097
imp 37628 89
all 37629
imp 37630 89
imp 186 16837
imp 36579 37632
spec 27587 193 27588
spec 37633 3861 37634
mp 173 37635 3721
= 193 3861
spec 22646 3861 22647
subst 13098 3861 219 13096 13113
subst 13094 219 3861 37639 13115
mp 37637 37638 37640
mp 37631 37636 37641
mp 37589 37627 37642
mp 37576 37585 37643
intro 37644
gen 37645
gen 37646
mp 218 37571 37647
intro 37648
spec 27587 1 27588
spec 16839 5 37650
spec 28932 1 28933
mp 108 37652 3721
mp 187 37653 3721
mp 186 37651 37654
mp 204 37655 3721
mp 29986 29987 37656
intro 37657
dne 37658
intro 37659
intro 37660
gen 37661
gen 37662
mp 215 37649 37663
intro 37664
spec 428 1 3721
+ 357 5
= 37667 1
= 1 133
refl 135
law 37670
subst 37669 135 17 3721 37671
subst 311 17 135 37672 16414
= 37667 128
+ 112 193
+ 127 6
= 1 37676
= 37676 1
+ 127 3821
= 37679 1
+ 51 3764
= 37681 219
spec 12730 1 12731
refl 3740
law 37684
subst 37682 113 3754 37683 37685
+ 127 219
+ 51 128
= 37687 37688
spec 32000 51 32001
spec 37689 1 37690
subst 37680 3740 12700 37686 37691
= 37676 128
refl 37675
law 37694
subst 37693 193 219 13115 37695
subst 37678 3739 12700 37692 37696
subst 37677 37675 12700 37697 37695
+ 12694 1
+ 12697 5
= 37700 1
+ 12697 1
= 37702 37688
spec 13040 112 13041
spec 37703 1 37704
subst 37701 3740 12700 37686 37705
= 37667 13
refl 380
law 37708
subst 37707 231 12694 12752 37709
subst 37668 37699 12700 37706 37710
subst 37668 12700 37675 37698 37711
subst 37674 193 5 21770 37712
subst 37668 135 17 37673 37713
mp 2318 37666 37714
intro 37715
mp 430 3721 37716
intro 37717
gen 37718
mp 196 21727 37719
intro 37720
dne 37721
mp 2321 3721 37722
intro 37723
= 112 113
subst 37725 0 1 21127 26659
subst 1766 25 5 3721 37726
mp 37 3721 37727
intro 37728
dne 37729
mp 2321 3721 37730
intro 37731
mp 192 37724 37732
intro 37733
dne 37734
mp 2321 3721 37735
intro 37736
gen 37737
mp 107 3721 37738
intro 37739
dne 37740
intro 37741
intro 37742
gen 37743
gen 37744
mp 211 37665 37745
intro 37746
= 8 168
imp 37748 89
all 37749
imp 37750 89
imp 1997 37751
all 37752
imp 206 37753
all 37754
imp 97 89
imp 37756 2138
all 37757
ind 206
mp 97 3721 16845
intro 37760
dne 37761
intro 37762
gen 37763
mp 37758 37759 37764
= 25 231
imp 37766 89
all 37767
imp 37768 89
spec 175 1 3721
spec 174 17 37770
imp 21797 614
spec 37772 1 3721
spec 16254 1 16255
mp 121 37774 3721
subst 2325 193 5 21770 37775
mp 2321 3721 37776
intro 37777
mp 560 37773 37778
mp 552 37771 37779
subst 22060 193 5 21770 37780
mp 37769 3721 37781
intro 37782
gen 37783
mp 196 21727 37784
intro 37785
dne 37786
mp 37751 3721 37787
intro 37788
spec 97 6 3721
subst 2095 0 1 21127 37790
mp 37751 3721 37791
intro 37792
mp 192 37789 37793
intro 37794
dne 37795
intro 37796
gen 37797
intro 37798
gen 37799
mp 37755 37765 37800
mp 207 37747 37801
intro 37802
= 193 0
imp 37804 89
= 6 193
imp 37806 89
all 37807
imp 37808 89
imp 37805 37809
imp 198 37810
all 37811
imp 1900 89
= 0 193
imp 37814 89
all 37815
imp 37816 89
imp 37813 37817
ind 198
mp 1900 3721 4790
intro 37820
dne 37821
intro 37822
mp 37818 37819 37823
= 193 193
spec 37807 1 3721
refl 193
law 37827
mp 37825 37826 37828
intro 37829
intro 37830
intro 37831
gen 37832
mp 37812 37824 37833
mp 199 37803 37834
intro 37835
mp 186 37651 3721
spec 110 1 3721
spec 109 5 37838
subst 331 5 1 3721 16442
mp 1748 37839 37840
mp 204 37837 37841
mp 29986 29987 37842
intro 37843
intro 37844
gen 37845
gen 37846
mp 190 37836 37847
intro 37848
nz 1
law 37850
+ 5 193
= 37852 13101
+ 1 6
= 37854 3793
imp 37855 2086
= 25950 13
= 168 5
imp 37857 37858
all 37859
spec 46 193 3721
spec 37860 0 37861
spec 37856 5 37862
+ 17 6
= 37864 1
= 1 20401
refl 13101
law 37867
subst 37866 13101 5 16372 37868
subst 34005 5 13101 37869 3721
+ 17 3821
= 37871 1
+ 17 219
= 37873 34014
spec 31844 51 31845
spec 37874 1 37875
subst 37872 12703 34002 34012 37876
= 37864 25
refl 37852
law 37879
subst 37878 193 219 13115 37880
subst 37865 12702 34002 37877 37881
subst 37865 34002 7 34024 37882
subst 37865 7 13101 37870 37883
mp 37853 37863 37884
mp 37804 37851 37885
mp 89 3721 37886
intro 37887
gen 37888
mp 179 3721 37889
intro 37890
dne 37891
intro 37892
gen 37893
mp 182 37849 37894
intro 37895
spec 36577 1 3721
= 20493 193
= 1 135
refl 25
law 37900
subst 37899 25 5 3721 37901
subst 331 5 25 37902 16442
= 20493 1
+ 51 42
s 25
= 1 20494
= 20494 1
+ 42 51
+ 5 112
+ 37910 51
= 37911 1
+ 1 3737
spec 12704 17 12706
+ 1 3749
+ 5 3751
= 37916 8
refl 37915
law 37918
subst 37917 3749 3737 3757 37919
+ 37910 1
= 37921 31842
spec 22 17 12720
spec 37922 51 37923
subst 37912 37915 37913 37920 37924
subst 37912 37913 37905 37914 37925
s 42
= 1 37911
+ 42 0
s 37929
+ 37910 0
s 37931
= 37932 193
add0 42
law 37934
refl 37930
law 37936
subst 37933 37929 42 37935 37937
addS 42 0
law 37939
subst 37912 37930 37927 37938 37940
refl 37909
law 37942
subst 37928 37909 37927 37941 37943
= 20494 193
spec 3755 1 3756
refl 37906
law 37947
subst 37945 25 42 37946 37948
subst 37908 37927 37909 37944 37949
subst 37908 37909 37905 37926 37950
subst 37907 37906 37905 37951 37948
+ 12694 5
= 37953 1
+ 51 135
= 37955 219
refl 34014
law 37957
subst 37956 25 42 37946 37958
= 37699 3740
spec 13040 17 13041
spec 37960 1 37961
subst 37954 34014 37905 37959 37962
= 20493 13
refl 169
law 37965
subst 37964 168 3737 26906 37966
subst 37904 34013 37905 37963 37967
subst 37904 37905 37906 37952 37968
subst 37898 25 5 37903 37969
mp 170 37897 37970
intro 37971
mp 36579 3721 37972
intro 37973
gen 37974
mp 107 3721 37975
intro 37976
dne 37977
intro 37978
gen 37979
gen 37980
mp 176 37896 37981
intro 37982
spec 130 1 3721
+ 113 5
= 37985 18
= 3765 113
= 3764 112
imp 37987 37988
= 29470 8
= 29469 5
imp 37990 37991
all 37992
spec 40 113 3721
spec 37993 17 37994
spec 37989 5 37995
+ 3764 17
= 37997 1
+ 1 37910
+ 133 5
= 1 38000
= 38000 1
+ 26863 5
= 38003 1
+ 5 3754
spec 32 112 31860
+ 17 3764
= 38007 25
refl 31842
law 38009
subst 38008 113 3754 37683 38010
+ 26863 1
+ 17 128
= 38012 38013
spec 31527 112 31528
spec 38014 1 38015
subst 38004 31842 38005 38011 38016
subst 38004 38005 37999 38006 38017
= 38000 13
spec 12730 5 12731
refl 159
law 38021
subst 38019 135 37910 38020 38022
subst 38002 37921 37999 38018 38023
subst 38001 159 37999 38024 38022
+ 3754 5
+ 12790 17
= 38027 1
+ 1 135
+ 5 133
= 38030 8
refl 38029
law 38032
subst 38031 135 37910 38020 38033
spec 12807 5 12808
subst 38028 38029 37999 38034 38035
= 37997 42
refl 37985
law 38038
subst 38037 113 3754 37683 38039
subst 37998 38026 37999 38036 38040
subst 37998 37999 159 38025 38041
subst 37998 159 18 3721 38042
mp 37986 37996 38043
mp 114 37984 38044
intro 38045
mp 132 3721 38046
intro 38047
gen 38048
mp 162 3721 38049
intro 38050
dne 38051
intro 38052
gen 38053
gen 38054
gen 38055
mp 167 37983 38056
intro 38057
= 20073 146
imp 38059 89
all 38060
imp 38061 89
= 36331 1289
imp 38063 89
all 38064
imp 38065 89
+ 1921 12271
+ 1289 38067
= 38068 146
spec 38064 38067 3721
+ 26262 64
+ 25431 38071
= 38072 1209
= 1 31421
refl 717
law 38075
subst 38074 717 127 3721 38076
subst 2566 127 717 38077 19310
* 31421 5
+ 26262 38079
+ 25431 38080
* 31421 1
= 38081 38082
= 1 3764
refl 113
law 38085
subst 38084 113 17 3721 38086
subst 311 17 113 38087 16414
= 38081 1
+ 1921 1009
+ 20720 38090
+ 64 38091
* 717 113
* 31421 3764
= 1 38094
= 38094 1
+ 5 359
* 38097 3754
+ 17 750
* 38099 12790
= 38100 1
+ 64 1921
+ 20720 1009
+ 38102 38103
+ 2139 26262
+ 1088 13540
+ 38105 38106
= 38107 1
+ 1921 38103
+ 64 38109
+ 26262 38106
+ 2139 38111
= 38112 13383
+ 26262 11381
+ 1088 26334
= 38114 38115
spec 34429 20720 34430
spec 38116 1009 38117
refl 38110
law 38119
subst 38113 38109 38091 38118 38120
+ 38105 1
+ 2139 26334
= 38122 38123
spec 32336 1921 32337
spec 38124 38103 38125
subst 38108 38110 38092 38121 38126
* 5 3754
* 359 3754
+ 38128 38129
* 17 12790
* 750 12790
+ 38131 38132
= 38133 1
+ 38102 38129
+ 38105 38132
= 38136 38122
= 38132 1
+ 21153 1289
+ 25470 25431
= 38140 1
+ 20720 1289
+ 1088 25431
= 38143 11381
spec 25954 112 25955
refl 38142
law 38146
subst 38144 1289 1009 38145 38147
+ 1 25431
= 38140 38149
refl 38139
law 38151
subst 38150 21153 20720 25956 38152
subst 38141 38142 38103 38148 38153
spec 26328 112 26329
subst 38138 38139 38103 38154 38155
refl 38135
law 38157
subst 38137 38129 38103 38156 38158
+ 1 38132
= 38133 38160
= 38131 1
+ 59 1921
+ 69 26262
= 38164 26263
refl 38163
law 38166
subst 38165 59 64 33517 38167
spec 31629 1 31630
spec 72 112 38169
subst 38162 38163 38102 38168 38170
refl 38130
law 38172
subst 38161 38128 38102 38171 38173
subst 38134 38135 38104 38159 38174
* 38099 1
+ 70 25952
= 38176 38177
* 135 1
+ 313 59
= 38179 38180
all 38181
spec 80 5 3721
spec 38182 359 38183
spec 38178 3754 38184
subst 38101 38130 38104 38175 38185
subst 38101 38104 38092 38127 38186
* 38097 113
* 38099 3764
= 38189 38176
refl 38188
law 38191
subst 38190 113 3754 37683 38192
* 1 3764
= 38094 38194
spec 26123 5 26124
refl 38093
law 38197
subst 38195 717 38097 38196 38198
subst 38096 38188 38098 38193 38199
subst 38096 38098 38092 38187 38200
subst 38095 38093 38092 38201 38198
+ 20720 1921
+ 64 38203
+ 1009 38204
+ 1088 26262
+ 2139 38206
+ 13540 38207
= 38208 1
+ 1009 38203
+ 64 38210
+ 13540 38206
+ 2139 38212
= 38213 13383
= 38212 1
+ 1009 1921
+ 20720 38216
+ 13540 26262
+ 1088 38218
= 38219 11381
+ 13540 1
+ 1 13540
= 38221 38222
spec 15 1009 3721
spec 38223 1921 38224
refl 38217
law 38226
subst 38220 38216 38090 38225 38227
+ 13540 11381
+ 1088 38221
= 38229 38230
+ 28414 8
+ 28414 1
+ 5 38233
= 38232 38234
all 38235
spec 34 1009 3721
spec 38236 20720 38237
spec 38231 1921 38238
subst 38215 38217 38091 38228 38239
refl 38211
law 38241
subst 38214 38210 38091 38240 38242
+ 13540 13383
+ 2139 38221
= 38244 38245
spec 38236 64 38237
spec 38246 38203 38247
subst 38209 38211 38092 38243 38248
* 717 1
+ 1921 38250
+ 1009 38251
+ 13540 38080
= 38253 38221
= 38080 1
+ 64 20720
+ 1921 38256
+ 2139 1088
+ 26262 38258
= 38259 1
+ 1921 20720
+ 64 38261
+ 26262 1088
+ 2139 38263
= 38264 13383
spec 34271 20720 34272
refl 38262
law 38267
subst 38265 38261 38203 38266 38268
+ 26262 13383
= 38270 38123
spec 34429 64 34430
spec 38271 20720 38272
subst 38260 38262 38204 38269 38273
= 38080 26334
= 38079 1
* 38097 1
* 38099 5
= 38278 1
+ 59 21153
+ 69 25470
= 38281 1
+ 64 21153
+ 2139 25470
= 38284 13383
refl 38283
law 38286
subst 38285 21153 20720 25956 38287
= 38281 26135
refl 38280
law 38290
subst 38289 59 64 33517 38291
subst 38282 38283 38256 38288 38292
spec 38178 1 38184
subst 38279 38280 38256 38293 38294
= 38079 64
refl 38250
law 38297
subst 38296 717 38097 38196 38298
subst 38276 38277 38256 38295 38299
refl 38251
law 38301
subst 38275 38250 38256 38300 38302
subst 38255 38257 38204 38274 38303
refl 38252
law 38305
subst 38254 38251 38204 38304 38306
+ 1 38080
= 38081 38308
+ 1289 38251
refl 38310
law 38311
subst 38309 1289 1009 38145 38312
subst 38089 38252 38205 38307 38313
subst 38089 38205 38092 38249 38314
subst 38089 38092 38093 38202 38315
subst 38083 113 17 38088 38316
subst 38073 717 127 38078 38317
mp 38069 38070 38318
intro 38319
mp 38066 3721 38320
intro 38321
gen 38322
mp 116 3721 38323
intro 38324
dne 38325
mp 38062 3721 38326
intro 38327
gen 38328
mp 131 3721 38329
intro 38330
dne 38331
intro 38332
intro 38333
gen 38334
gen 38335
gen 38336
gen 38337
mp 158 38058 38338
intro 38339
+ 20462 1
= 38341 133
imp 38342 89
all 38343
imp 38344 89
+ 1292 1
= 38346 20462
imp 38347 89
all 38348
imp 38349 89
+ 20462 8
= 38351 133
spec 38348 8 3721
+ 1292 18
= 38354 3754
+ 31421 1
= 38354 38356
= 38354 1
+ 5 26913
+ 1 38359
+ 717 113
+ 31421 3764
= 1 38362
= 38362 1
+ 38097 3754
+ 38099 12790
= 38366 1
+ 1 26913
+ 5 38368
spec 32 26913 31860
+ 359 3754
+ 5 38371
+ 750 12790
+ 17 38373
= 38374 25
= 38373 1
+ 1 20462
+ 5 1292
= 38378 8
spec 26123 112 26124
refl 38377
law 38381
subst 38379 20462 26913 38380 38382
+ 757 8
+ 5 7474
= 38384 38385
all 38386
spec 34 359 3721
spec 38387 1 38388
spec 26886 112 38389
subst 38376 38377 38368 38383 38390
refl 38372
law 38392
subst 38375 38371 38368 38391 38393
+ 38099 1
+ 17 7406
= 38395 38396
spec 31527 359 31528
spec 38397 3754 38398
subst 38367 38372 38369 38394 38399
subst 38367 38369 38360 38370 38400
+ 38097 113
+ 38099 3764
= 38403 38395
refl 38402
law 38405
subst 38404 113 3754 37683 38406
+ 1 3764
= 38362 38408
refl 38361
law 38410
subst 38409 717 38097 38196 38411
subst 38364 38402 38365 38407 38412
subst 38364 38365 38360 38401 38413
subst 38363 38361 38360 38414 38411
+ 26913 13
+ 127 750
+ 38417 31571
= 38418 1
+ 1 38097
+ 112 38420
+ 5 38099
+ 127 38422
= 38423 1
+ 112 38097
+ 1 38425
+ 127 38099
+ 5 38427
= 38428 8
+ 127 25
= 38430 38013
spec 32000 5 32001
spec 38431 359 38432
refl 38426
law 38434
subst 38429 38425 38359 38433 38435
spec 3744 38097 32008
subst 38424 38426 38360 38436 38437
+ 359 13
+ 112 38439
+ 750 31571
+ 127 38441
= 38442 128
= 38441 1
+ 1 717
+ 5 31421
= 38446 8
refl 38445
law 38448
subst 38447 717 38097 38196 38449
spec 26886 5 38389
subst 38444 38445 38420 38450 38451
refl 38440
law 38453
subst 38443 38439 38420 38452 38454
+ 38417 1
+ 127 7406
= 38456 38457
+ 717 1
= 38459 31997
all 38460
spec 23 112 3721
spec 38461 359 38462
spec 38458 13 38463
subst 38419 38440 38421 38455 38464
subst 38419 38421 38360 38438 38465
+ 26913 8
+ 38417 18
= 38468 38456
refl 38467
law 38470
subst 38469 8 13 31803 38471
+ 1 18
= 38354 38473
refl 38351
law 38475
subst 38474 20462 26913 38380 38476
subst 38358 38467 38416 38472 38477
subst 38358 38416 38360 38466 38478
subst 38358 38360 38361 38415 38479
subst 38357 113 17 38088 38480
subst 38355 717 127 38078 38481
mp 38352 38353 38482
intro 38483
mp 38350 3721 38484
intro 38485
gen 38486
mp 116 3721 38487
intro 38488
dne 38489
mp 38345 3721 38490
intro 38491
gen 38492
mp 131 3721 38493
intro 38494
dne 38495
intro 38496
intro 38497
gen 38498
gen 38499
gen 38500
gen 38501
mp 145 38340 38502
intro 38503
= 3742 17
spec 35826 8 3721
+ 359 18
= 38507 1
= 38507 13
= 1 29469
subst 38510 3764 112 3721 29595
subst 2569 112 3764 38511 3723
+ 1 12790
+ 29469 5
= 1 38514
= 38514 1
+ 29759 5
= 38517 1
+ 5 12729
spec 32 127 31860
+ 17 717
= 38521 25
spec 26875 1 26876
refl 3743
law 38524
subst 38522 128 12729 38523 38525
+ 29759 1
+ 17 2244
= 38527 38528
spec 31527 127 31528
spec 38529 1 38530
subst 38518 3743 38519 38526 38531
subst 38518 38519 38513 38520 38532
= 38514 13
spec 26875 5 26876
refl 3765
law 38536
subst 38534 3764 12790 38535 38537
subst 38516 12806 38513 38533 38538
subst 38515 3765 38513 38539 38537
+ 127 13
+ 359 31571
= 38542 1
+ 5 29469
= 38544 8
refl 38408
law 38546
subst 38545 3764 12790 38535 38547
spec 26887 1 26888
spec 31999 5 38549
subst 38543 38408 38513 38548 38550
= 38507 2244
refl 3742
law 38553
subst 38552 8 13 31803 38554
subst 38508 38541 38513 38551 38555
subst 38508 38513 3765 38540 38556
subst 38509 3764 112 38512 38557
subst 38508 113 17 38088 38558
mp 38505 38506 38559
intro 38560
mp 35828 3721 38561
intro 38562
gen 38563
mp 116 3721 38564
intro 38565
dne 38566
mp 19820 3721 38567
intro 38568
gen 38569
mp 116 3721 38570
intro 38571
dne 38572
intro 38573
intro 38574
gen 38575
gen 38576
gen 38577
mp 126 38504 38578
intro 38579
= 13101 1
spec 106 0 3721
= 20401 1
subst 38583 5 1 3721 16372
mp 38581 38582 38584
intro 38585
intro 38586
gen 38587
gen 38588
mp 111 38580 38589
intro 38590
= 3861 193
spec 100 51 3721
= 1 6
subst 38594 193 219 13115 37828
subst 13099 219 193 38595 13096
mp 38592 38593 38596
intro 38597
gen 38598
mp 103 38591 38599
intro 38600
spec 95 1 3721
mp 3 38602 36452
intro 38603
gen 38604
mp 98 38601 38605
intro 38606
= 3793 1
spec 90 0 3721
mp 38608 38609 13105
intro 38610
gen 38611
mp 93 38607 38612
intro 38613
* 69 193
* 5 193
* 17 38616
= 38615 38617
imp 84 38618
all 38619
* 59 0
* 5 4742
= 38621 38622
ind 84
* 69 0
= 38625 1
= 18350 70
= 1 18399
mul0 1
law 38629
refl 4742
law 38631
subst 38628 4742 0 38630 38632
refl 18399
law 38634
subst 38627 0 4742 38633 38635
= 1 18350
subst 38637 18399 0 18414 38635
subst 2531 18399 38622 38636 38638
mul0 59
law 38640
subst 38626 0 38622 38639 38641
mp 38623 38624 38642
* 279 6
= 38644 1
+ 82 69
* 279 5
+ 38647 279
= 38648 1
+ 83 69
+ 34677 279
= 38651 1
+ 59 5
* 17 38653
+ 69 17
* 112 38655
= 38656 313
= 1 2363
mulS 5 1
law 38659
refl 38616
law 38661
subst 38658 38616 38653 38660 38662
refl 38654
law 38664
subst 38657 38653 38616 38663 38665
= 1 38656
* 112 254
+ 34677 313
= 38668 38669
spec 12274 59 12275
spec 38670 5 38671
subst 38667 38654 38650 38672 38665
subst 38652 38654 38617 38666 38673
= 38648 13474
refl 38646
law 38676
subst 38675 82 83 3721 38677
subst 38649 38650 38617 38674 38678
mulS 69 1
law 38680
subst 38645 38646 38617 38679 38681
intro 38682
gen 38683
mp 38620 38643 38684
gen 38685
gen 38686
mp 87 38614 38687
intro 38688
* 20348 5
= 38690 1
* 1 18
* 5 20348
= 38693 1
+ 13491 64
+ 1921 2139
= 38696 1
+ 70 64
+ 148 2139
= 38699 1070
spec 66 1 3721
spec 65 5 38701
refl 38698
law 38703
subst 38700 64 59 38702 38704
= 38696 13306
spec 65 17 38701
refl 38695
law 38708
subst 38706 13491 70 38707 38709
subst 38697 38698 77 38705 38710
* 5 113
+ 1921 59
= 38712 38713
spec 73 17 31665
spec 38714 5 38715
subst 38694 38695 77 38711 38716
* 20348 1
* 1 20348
= 38718 38719
spec 66 18 3721
spec 38720 1 38721
subst 38691 38692 77 38717 38722
gen 38723
gen 38724
gen 38725
mp 81 38689 38726
intro 38727
* 17 37852
* 17 193
+ 69 38730
= 38729 38731
imp 72 38732
all 38733
* 5 3793
+ 59 18399
= 38735 38736
ind 72
* 17 13101
= 38739 1
= 69 1
+ 59 0
+ 69 0
= 38743 254
refl 38742
law 38745
subst 38744 0 18399 38638 38746
= 1 38743
add0 59
law 38749
subst 38748 38742 59 38750 38746
subst 38741 38742 38736 38747 38751
= 38739 70
refl 38735
law 38754
subst 38753 3793 1 13105 38755
subst 38740 59 38736 38752 38756
mp 38737 38738 38757
* 112 37864
= 38759 1
* 17 9
s 18
* 112 38762
= 38763 1
+ 68 17
* 112 18
+ 38766 112
= 38767 1
+ 71 17
+ 279 148
+ 38770 112
= 38771 1
+ 70 17
+ 69 38773
+ 148 112
+ 279 38775
= 38776 280
* 112 6
= 1 38778
mulS 17 1
law 38780
refl 38730
law 38782
subst 38779 38730 38773 38781 38783
refl 38774
law 38785
subst 38777 38773 38730 38784 38786
+ 38770 1
+ 279 1070
= 38788 38789
+ 27977 1
+ 385 8
= 38791 38792
all 38793
spec 23 69 3721
spec 38794 70 38795
spec 38790 17 38796
subst 38772 38774 38731 38787 38797
= 38767 3754
refl 38765
law 38800
subst 38799 68 71 3721 38801
subst 38768 38769 38731 38798 38802
mulS 17 8
law 38804
subst 38764 38765 38731 38803 38805
= 38759 313
addS 5 1
law 38808
refl 38729
law 38810
subst 38807 37852 9 38809 38811
subst 38760 38761 38731 38806 38812
intro 38813
gen 38814
mp 38734 38758 38815
gen 38816
gen 38817
mp 75 38728 38818
intro 38819
= 38616 35499
imp 65 38821
all 38822
= 4742 48
ind 65
= 18399 1
= 1 36454
spec 49 1 3721
refl 48
law 38829
subst 38827 48 0 38828 38830
subst 38826 0 48 38831 38630
mp 38824 38825 38832
= 2363 1
= 38655 1
+ 64 5
* 6 17
= 1 38837
spec 62 1 3721
spec 61 5 38839
refl 35499
law 38841
subst 38838 35499 38836 38840 38842
= 38655 42
refl 38653
law 38845
subst 38844 59 64 3721 38846
subst 38835 38836 35499 38843 38847
subst 38834 38653 35499 38848 38660
intro 38849
gen 38850
mp 38823 38833 38851
gen 38852
mp 67 38820 38853
intro 38854
* 6 193
+ 38616 193
= 38856 38857
imp 61 38858
all 38859
+ 4742 0
= 37396 38861
ind 61
= 37400 1
= 1 18400
add0 4742
law 38866
refl 38861
law 38868
subst 38865 38861 4742 38867 38869
subst 2531 4742 38861 38870 38633
subst 38864 0 38861 38871 37404
mp 38862 38863 38872
* 168 6
= 38874 1
+ 34236 168
= 38876 1
+ 60 6
+ 69 5
+ 38879 168
= 38880 1
+ 60 5
s 38882
+ 38879 17
s 38884
= 38885 1
+ 38653 1
s 38887
+ 38655 5
s 38889
= 38890 1
+ 38653 193
+ 38655 6
= 38893 37854
refl 38892
law 38895
subst 38894 38653 38616 38663 38896
= 1 38893
addS 38653 1
law 38899
subst 38898 38892 38888 38900 38896
subst 38891 38892 38857 38897 38901
= 38885 193
+ 38879 1
+ 254 5
= 38904 38905
+ 687 1
+ 280 5
= 38907 38908
all 38909
spec 29 59 3721
spec 38910 1 38911
spec 38906 5 38912
refl 38883
law 38914
subst 38903 38882 38887 38913 38915
subst 38886 38888 38857 38902 38916
addS 60 5
law 38918
subst 38881 38883 38857 38917 38919
= 38876 25950
subst 38921 58 60 3721 37521
subst 38877 38878 38857 38920 38922
mulS 6 1
law 38924
subst 38875 37519 38857 38923 38925
intro 38926
gen 38927
mp 38860 38873 38928
gen 38929
mp 63 38855 38930
intro 38931
* 51 193
= 38933 193
imp 56 38934
all 38935
* 51 0
= 38937 0
ind 56
mul0 51
law 38940
mp 38938 38939 38941
* 51 6
= 38943 1
+ 55 51
+ 452 51
= 38946 1
+ 55 0
s 38948
s 16341
= 38950 1
subst 22651 55 1 3721 22653
= 38950 193
add0 55
law 38954
refl 38949
law 38956
subst 38953 38948 55 38955 38957
subst 38951 22642 193 38952 38958
addS 55 0
law 38960
subst 38947 38949 193 38959 38961
mulS 51 1
law 38963
subst 38944 38945 193 38962 38964
intro 38965
gen 38966
mp 38936 38942 38967
mp 57 38932 38968
intro 38969
= 31613 1
+ 4742 1
+ 18399 5
= 38973 1
= 38973 13
refl 38972
law 38976
subst 38975 4742 0 38630 38977
subst 38974 2 1 36452 38978
mulS 1 0
law 38980
subst 38971 38972 1 38979 38981
gen 38982
mp 54 38970 38983
intro 38984
* 0 193
= 38986 0
imp 49 38987
all 38988
* 0 0
= 38990 0
ind 49
mul0 0
law 38993
mp 38991 38992 38994
* 0 6
= 38996 1
+ 48 0
+ 36454 0
= 38999 1
add0 48
law 39001
subst 39000 48 0 3721 39002
mulS 0 1
law 39004
subst 38997 38998 0 39003 39005
intro 39006
gen 39007
mp 38989 38995 39008
mp 50 38985 39009
intro 39010
= 113 25
imp 39012 16871
= 128 8
imp 39014 4886
all 39015
spec 40 17 3721
spec 39016 5 39017
spec 39013 1 39018
= 135 1
= 37910 1
spec 14 5 13095
subst 39021 13 8 39022 3721
subst 39020 42 8 39023 37946
mp 36 39019 39024
intro 39025
gen 39026
gen 39027
gen 39028
mp 47 39011 39029
intro 39030
+ 17 193
= 39032 37852
imp 39033 37
imp 38 39034
all 39035
= 13101 3793
imp 39037 104
ind 38
subst 38583 3793 1 13105 3721
subst 402 13101 1 39040 37869
intro 39041
mp 39038 39039 39042
= 37906 9
inj 25 8
law 39045
+ 112 6
= 39047 1
subst 39048 37852 9 38809 3721
= 1 39047
addS 17 1
law 39051
refl 39032
law 39053
subst 39050 39032 37906 39052 39054
subst 37908 39032 9 39049 39055
mp 39044 39046 39056
mp 36 3721 39057
intro 39058
intro 39059
gen 39060
mp 39036 39043 39061
gen 39062
gen 39063
mp 41 39031 39064
intro 39065
+ 112 18
= 39067 1
+ 20348 5
= 39069 1
+ 31571 1
+ 17 112
+ 39072 1
= 39073 32257
spec 31527 17 31528
spec 39074 1 39075
= 39069 13
spec 3755 5 3756
refl 19
law 39079
subst 39077 18 31571 39078 39080
subst 39070 39071 31 39076 39081
= 1 39069
+ 20348 1
= 39084 32256
spec 3767 5 3768
spec 39085 1 39086
subst 39083 19 20 39087 39080
subst 39068 19 31 39082 39088
gen 39089
gen 39090
gen 39091
mp 35 39066 39092
intro 39093
+ 17 13
+ 135 17
= 1 39096
spec 3767 1 3768
spec 31526 5 39098
refl 26
law 39100
subst 39097 26 39095 39099 39101
= 39067 113
refl 20
law 39104
subst 39103 8 13 31803 39105
subst 39068 39095 26 39102 39106
subst 39070 20 26 39107 39087
gen 39108
gen 39109
gen 39110
mp 30 39094 39111
intro 39112
+ 18 193
+ 17 37852
= 39114 39115
imp 21 39116
all 39117
+ 8 0
+ 5 3793
= 39119 39120
ind 21
+ 18 0
= 39123 1
= 18 25
= 1 13101
refl 3793
law 39127
subst 39126 3793 1 13105 39128
refl 8
law 39130
subst 39125 1 3793 39129 39131
add0 8
law 39133
subst 39124 8 39120 39132 39134
mp 39121 39122 39135
+ 20348 6
= 39137 1
s 19
s 39069
= 39140 1
s 20
s 39067
= 39143 1
+ 17 9
+ 112 38762
= 39146 113
= 1 37864
subst 39148 37852 9 38809 37880
refl 39145
law 39150
subst 39147 9 37852 39149 39151
= 1 39146
addS 17 8
law 39154
subst 39153 39145 39142 39155 39151
subst 39144 39145 39115 39152 39156
= 39140 193
refl 39139
law 39159
subst 39158 19 20 3721 39160
subst 39141 39142 39115 39157 39161
addS 18 1
law 39163
subst 39138 39139 39115 39162 39164
intro 39165
gen 39166
mp 39118 39136 39167
gen 39168
gen 39169
mp 24 39113 39170
intro 39171
= 37852 33997
imp 14 39173
all 39174
= 3793 2
ind 14
+ 0 5
= 1 39178
refl 2
law 39180
subst 39179 2 1 36452 39181
subst 38581 1 2 39182 13105
mp 39176 39177 39183
= 38762 1
s 13
= 1 34000
spec 11 1 3721
spec 10 5 39188
subst 39187 33997 39186 39189 34029
= 38762 193
refl 9
law 39192
subst 39191 8 13 3721 39193
subst 39185 39186 33997 39190 39194
subst 37865 9 33997 39195 38809
intro 39196
gen 39197
mp 39175 39184 39198
gen 39199
mp 16 39172 39200
intro 39201
+ 6 193
s 37852
= 39203 39204
imp 10 39205
all 39206
+ 193 0
= 39208 13100
ind 10
+ 6 0
= 39211 1
subst 37806 1 3793 39129 37828
add0 193
law 39214
subst 39212 193 13100 39213 39215
mp 39209 39210 39216
+ 168 6
= 39218 1
s 7
s 34003
= 39221 1
s 9
s 38762
= 39224 193
refl 39223
law 39226
subst 39225 9 37852 39149 39227
= 39221 193
refl 39220
law 39230
subst 39229 7 9 3721 39231
subst 39222 39223 39204 39228 39232
addS 6 1
law 39234
subst 39219 39220 39204 39233 39235
intro 39236
gen 39237
mp 39207 39217 39238
gen 39239
mp 12 39202 39240
intro 39241
+ 0 193
= 39243 193
imp 3 39244
all 39245
= 18409 0
ind 3
mp 39247 39248 18411
+ 0 6
= 39250 1
s 2
s 39178
= 39253 193
refl 39252
law 39255
subst 39254 2 1 3721 39256
addS 0 1
law 39258
subst 39251 39252 193 39257 39259
intro 39260
gen 39261
mp 39246 39249 39262
mp 4 39242 39263"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 12
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 13
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 2
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 3
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 1
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 2
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 2
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 3
theorem result19 : part19.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part19.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 4 result10
    (link Peanis.Theory.pa target part10.rest 12 result11
    (link Peanis.Theory.pa target part11.rest 13 result12
    (link Peanis.Theory.pa target part12.rest 5 result13
    (link Peanis.Theory.pa target part13.rest 2 result14
    (link Peanis.Theory.pa target part14.rest 3 result15
    (link Peanis.Theory.pa target part15.rest 1 result16
    (link Peanis.Theory.pa target part16.rest 2 result17
    (link Peanis.Theory.pa target part17.rest 2 result18
    (link Peanis.Theory.pa target part18.rest 3 result19 bodyOk))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + 0)) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n4) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n5 = 0) → (n6 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n6) + n12) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n7 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n7) + n12) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n8 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n8) + n12) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((n6 = 0) → (n11 = ((Nat.succ 0) * n10))) → (((((n7 = 0) → (n11 = ((Nat.succ 0) * n9))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = (Nat.succ 0)))))) → ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n4) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n5 = 0) → (n6 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n6) + n12) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n7 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n7) + n12) = 0) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n8 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n8) + n12) = n3) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((n6 = 0) → (n11 = ((Nat.succ 0) * n10))) → (((((n7 = 0) → (n11 = ((Nat.succ 0) * n9))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = (Nat.succ 0)))))) → ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (n2 = (Nat.succ n0))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + 0)) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n4)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)))))))) → ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n6) + n12) = n0))))) → ((((n5 = 0) → (n7 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n7) + n12) = (Nat.succ 0)))))) → ((((n5 = 0) → (n8 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n8) + n12) = n2))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8))))) → (((n6 = 0) → (n11 = ((Nat.succ 0) * n10))) ∧ (((n7 = 0) → (n11 = ((Nat.succ 0) * n9))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = (Nat.succ 0)))))) ∧ (((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = 0))))))))))))))))))))))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n4)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)))))))) → ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n6) + n12) = n1))))) → ((((n5 = 0) → (n7 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n7) + n12) = 0))))) → ((((n5 = 0) → (n8 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n8) + n12) = n3))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8))))) → (((n6 = 0) → (n11 = ((Nat.succ 0) * n10))) ∧ (((n7 = 0) → (n11 = ((Nat.succ 0) * n9))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = (Nat.succ 0)))))) ∧ (((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = 0))))))))))))))))))))))))) → (n2 = (Nat.succ n0))))))))) :=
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
