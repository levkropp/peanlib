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
+ 5 2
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
= 34 0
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
= 168 1
+ 1700 0
s 3715
+ 1868 0
s 3717
= 3718 1
+ 2720 0
s 3720
+ 3227 0
s 3722
= 3723 1
+ 2720 51
hyp
refl 112
law 3727
subst 2569 112 3725 3726 3728
+ 17 17
+ 51 3730
+ 3227 51
= 1 3732
= 3732 1
+ 3730 51
+ 112 112
+ 3736 51
= 3737 1
+ 51 17
+ 17 3739
+ 112 219
+ 51 113
= 3741 3742
+ 127 8
+ 5 128
= 3744 3745
all 3746
spec 34 17 3726
spec 3747 51 3748
spec 3743 17 3749
+ 17 51
+ 17 3751
+ 112 51
+ 112 3753
= 3754 113
+ 1 112
= 113 3756
spec 15 17 3726
spec 3757 51 3758
refl 3752
law 3760
subst 3755 3751 3739 3759 3761
+ 3736 1
+ 112 113
= 3763 3764
+ 127 5
+ 3766 1
= 3767 3744
all 3768
spec 23 17 3726
spec 3769 17 3770
spec 3765 51 3771
subst 3738 3752 3740 3762 3772
subst 3738 3740 3731 3750 3773
+ 1 51
= 3732 3775
= 3227 1
+ 51 51
* 3778 17
* 3778 112
= 3780 1
* 51 17
+ 3782 3782
* 51 112
+ 3784 3784
= 3785 1
+ 17 3782
+ 112 3784
= 3788 113
spec 56 17 3726
refl 3787
law 3791
subst 3789 3782 17 3790 3792
+ 1 3784
= 3785 3794
refl 3783
law 3796
subst 3795 3782 17 3790 3797
subst 3786 3787 3730 3793 3798
* 3778 1
+ 55 55
= 3800 3801
+ 51 5
* 3803 1
+ 55 59
= 3804 3805
all 3806
spec 80 51 3726
spec 3807 51 3808
spec 3802 17 3809
subst 3781 3783 3730 3799 3810
= 3227 1209
= 1 3778
= 3778 1
+ 51 0
s 3815
= 3816 193
add0 51
law 3818
refl 3816
law 3820
subst 3817 3815 51 3819 3821
addS 51 0
law 3823
subst 3814 3816 450 3822 3824
refl 3778
law 3826
subst 3813 3778 450 3825 3827
refl 2720
law 3829
subst 3812 450 3778 3828 3830
subst 3777 3779 3730 3811 3831
refl 3725
law 3833
subst 3776 2720 3730 3832 3834
subst 3734 3735 3731 3774 3835
subst 3733 3725 3731 3836 3834
s 3730
= 1 3737
+ 3730 0
s 3840
+ 3736 0
s 3842
= 3843 193
add0 3730
law 3845
refl 3841
law 3847
subst 3844 3840 3730 3846 3848
addS 3730 0
law 3850
subst 3738 3841 3838 3849 3851
refl 3735
law 3853
subst 3839 3735 3838 3852 3854
= 3723 193
= 3722 1
+ 1 0
= 3722 3858
refl 3720
law 3860
subst 3859 2720 3730 3832 3861
subst 3857 3840 3730 3846 3862
refl 3721
law 3864
subst 3856 3720 3730 3863 3865
subst 3724 3838 3735 3855 3866
subst 3724 3735 3731 3774 3867
subst 3724 3731 3725 3837 3868
subst 3724 3725 112 3729 3869
= 3716 3723
= 51 51
= 2774 1469
imp 3873 89
imp 2772 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 2768 3879
imp 3880 89
imp 2764 3881
imp 3882 89
= 1 452
imp 1445 3884
= 1 3782
imp 1446 3886
imp 268 297
imp 2635 3888
imp 2860 3889
imp 2642 1131
imp 268 3891
imp 2635 3892
imp 2860 3893
imp 269 1131
imp 2540 3895
imp 2635 3896
imp 2860 3897
imp 2642 191
imp 2540 3899
imp 2635 3900
imp 2860 3901
imp 3902 89
imp 3898 3903
imp 3904 89
imp 3905 89
imp 3894 3906
imp 3907 89
imp 3908 89
imp 3890 3909
imp 3910 89
imp 3911 89
imp 3887 3912
imp 3913 89
imp 3914 89
imp 3885 3915
imp 3916 89
imp 2851 3917
imp 2839 3918
imp 2827 3919
imp 3650 3920
imp 3639 3921
imp 3883 3922
imp 2762 3923
all 3924
all 3925
all 3926
all 3927
all 3928
all 3929
all 3930
all 3931
= 2774 1390
imp 3933 89
imp 2772 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 2768 3939
imp 3940 89
imp 2764 3941
imp 3942 89
imp 3943 3922
imp 2762 3944
all 3945
all 3946
all 3947
all 3948
all 3949
all 3950
all 3951
all 3952
imp 3872 311
imp 3953 3954
imp 3628 3922
imp 2762 3956
all 3957
all 3958
all 3959
all 3960
all 3961
all 3962
all 3963
all 3964
imp 3872 1748
imp 3965 3966
all 3967
imp 3898 3676
imp 3969 89
imp 3970 89
imp 3894 3971
imp 3972 89
imp 3973 89
imp 3890 3974
imp 3975 89
imp 3976 89
imp 3887 3977
imp 3978 89
imp 3979 89
imp 3885 3980
imp 3981 89
imp 2851 3982
imp 2839 3983
imp 2827 3984
imp 3650 3985
imp 3639 3986
imp 3628 3987
imp 2762 3988
all 3989
all 3990
all 3991
all 3992
all 3993
all 3994
all 3995
all 3996
imp 3997 3966
all 3998
all 3999
imp 3894 3679
imp 4001 89
imp 4002 89
imp 3890 4003
imp 4004 89
imp 4005 89
imp 3656 4006
imp 4007 89
imp 4008 89
imp 3885 4009
imp 4010 89
imp 2851 4011
imp 2839 4012
imp 2827 4013
imp 3650 4014
imp 3639 4015
imp 3628 4016
imp 2762 4017
all 4018
all 4019
all 4020
all 4021
all 4022
all 4023
all 4024
all 4025
imp 4026 3706
all 4027
all 4028
all 4029
imp 3890 3682
imp 4031 89
imp 4032 89
imp 3656 4033
imp 4034 89
imp 4035 89
imp 3653 4036
imp 4037 89
imp 2851 4038
imp 2839 4039
imp 2827 4040
imp 3650 4041
imp 3639 4042
imp 3628 4043
imp 2762 4044
all 4045
all 4046
all 4047
all 4048
all 4049
all 4050
all 4051
all 4052
imp 4053 3706
all 4054
all 4055
all 4056
all 4057
spec 3712 0 3726
spec 4058 51 4059
spec 4030 51 4060
spec 4000 0 4061
spec 3968 17 4062
spec 3955 1 4063
mp 3932 4064 3726
refl 51
law 4066
mp 3872 4065 4067
refl 1
law 4069
subst 1748 1 17 4068 4070
subst 3871 17 1 4071 3865
subst 3719 3721 112 3870 4072
= 168 193
imp 2692 1900
imp 2692 4075
= 0 51
imp 3872 4077
imp 2692 4078
imp 2692 4077
imp 3872 4080
imp 3872 1900
imp 3872 4082
imp 4083 89
imp 4081 4084
imp 4085 89
imp 4086 89
imp 4079 4087
imp 4088 89
imp 4089 89
imp 4076 4090
imp 4091 89
+ 3041 51
= 2774 4093
imp 4094 89
imp 2772 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 2768 4100
imp 4101 89
imp 2764 4102
imp 4103 89
* 450 0
+ 4105 51
= 2788 4106
imp 4107 89
imp 2772 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 2768 4113
imp 4114 89
imp 2786 4115
imp 4116 89
= 2803 1416
imp 4118 89
imp 2772 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 2768 4124
imp 4125 89
imp 2801 4126
imp 4127 89
imp 4128 3920
imp 4117 4129
imp 4104 4130
imp 2762 4131
all 4132
all 4133
all 4134
all 4135
all 4136
all 4137
all 4138
all 4139
= 2 51
imp 4141 89
all 4142
imp 4143 89
imp 3639 4129
imp 3943 4145
imp 2762 4146
all 4147
all 4148
all 4149
all 4150
all 4151
all 4152
all 4153
all 4154
+ 3557 51
= 2774 4156
imp 4157 89
imp 2772 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 2768 4163
imp 4164 89
imp 2764 4165
imp 4166 89
= 2803 1469
imp 4168 89
imp 2772 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 2768 4174
imp 4175 89
imp 2801 4176
imp 4177 89
imp 4178 3920
imp 4117 4179
imp 4167 4180
imp 2762 4181
all 4182
all 4183
all 4184
all 4185
all 4186
all 4187
all 4188
all 4189
imp 2692 2693
imp 3872 1131
imp 2692 4192
imp 2692 1131
imp 3872 4194
imp 3872 191
imp 3872 4196
imp 4197 89
imp 4195 4198
imp 4199 89
imp 4200 89
imp 4193 4201
imp 4202 89
imp 4203 89
imp 4191 4204
imp 4205 89
+ 1868 1
= 17 4207
imp 4206 4208
imp 1900 4209
imp 4190 4210
imp 4155 4211
imp 2128 4212
imp 2697 4213
imp 2697 4214
= 2774 1648
imp 4216 89
imp 2772 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 2768 4222
imp 4223 89
imp 2764 4224
imp 4225 89
imp 3639 4179
imp 4226 4227
imp 2762 4228
all 4229
all 4230
all 4231
all 4232
all 4233
all 4234
all 4235
all 4236
* 450 1648
+ 4238 51
= 2774 4239
imp 4240 89
imp 2772 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 2768 4246
imp 4247 89
imp 2764 4248
imp 4249 89
+ 4105 1416
= 2788 4251
imp 4252 89
imp 2772 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 2768 4258
imp 4259 89
imp 2786 4260
imp 4261 89
imp 2948 3920
imp 4262 4263
imp 4250 4264
imp 2762 4265
all 4266
all 4267
all 4268
all 4269
all 4270
all 4271
all 4272
all 4273
imp 2692 297
imp 2692 3891
imp 3872 3895
imp 3872 3899
imp 4278 89
imp 4277 4279
imp 4280 89
imp 4281 89
imp 4276 4282
imp 4283 89
imp 4284 89
imp 4275 4285
imp 4286 89
+ 2720 1
= 112 4288
imp 4287 4289
imp 1900 4290
imp 4274 4291
imp 4237 4292
imp 2128 4293
imp 1899 4294
imp 2697 4295
all 4296
= 2774 2789
imp 4298 89
imp 2772 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 2768 4304
imp 4305 89
imp 2764 4306
imp 4307 89
imp 3639 4263
imp 4308 4309
imp 2762 4310
all 4311
all 4312
all 4313
all 4314
all 4315
all 4316
all 4317
all 4318
+ 2925 1469
= 2774 4320
imp 4321 89
imp 2772 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 2768 4327
imp 4328 89
imp 2764 4329
imp 4330 89
imp 2814 3920
imp 4262 4332
imp 4331 4333
imp 2762 4334
all 4335
all 4336
all 4337
all 4338
all 4339
all 4340
all 4341
all 4342
imp 3900 89
imp 3896 4344
imp 4345 89
imp 4346 89
imp 3892 4347
imp 4348 89
imp 4349 89
imp 3888 4350
imp 4351 89
+ 3227 1
= 127 4353
imp 4352 4354
imp 1900 4355
imp 4343 4356
imp 4319 4357
imp 2128 4358
imp 1899 4359
imp 1953 4360
all 4361
all 4362
imp 3639 4332
imp 2785 4364
imp 2762 4365
all 4366
all 4367
all 4368
all 4369
all 4370
all 4371
all 4372
all 4373
imp 2924 4264
imp 2762 4375
all 4376
all 4377
all 4378
all 4379
all 4380
all 4381
all 4382
all 4383
imp 4352 3599
imp 1900 4385
imp 4384 4386
imp 4374 4387
imp 2128 4388
imp 1899 4389
imp 1953 4390
all 4391
all 4392
all 4393
imp 3374 4364
imp 2762 4395
all 4396
all 4397
all 4398
all 4399
all 4400
all 4401
all 4402
all 4403
+ 3451 1469
= 2774 4405
imp 4406 89
imp 2772 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 2768 4412
imp 4413 89
imp 2764 4414
imp 4415 89
imp 4416 4264
imp 2762 4417
all 4418
all 4419
all 4420
all 4421
all 4422
all 4423
all 4424
all 4425
imp 4426 4386
imp 4404 4427
imp 2128 4428
imp 1899 4429
imp 1953 4430
all 4431
all 4432
all 4433
all 4434
= 2774 2852
imp 4436 89
imp 2772 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 2768 4442
imp 4443 89
imp 2764 4444
imp 4445 89
imp 2800 4332
imp 4446 4447
imp 2762 4448
all 4449
all 4450
all 4451
all 4452
all 4453
all 4454
all 4455
all 4456
* 450 2852
+ 4458 1469
= 2774 4459
imp 4460 89
imp 2772 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 2768 4466
imp 4467 89
imp 2764 4468
imp 4469 89
imp 2937 4263
imp 4470 4471
imp 2762 4472
all 4473
all 4474
all 4475
all 4476
all 4477
all 4478
all 4479
all 4480
imp 4481 4386
imp 4457 4482
imp 2128 4483
imp 1899 4484
imp 1953 4485
all 4486
all 4487
all 4488
all 4489
all 4490
imp 2785 4447
imp 2762 4492
all 4493
all 4494
all 4495
all 4496
all 4497
all 4498
all 4499
all 4500
imp 2924 4471
imp 2762 4502
all 4503
all 4504
all 4505
all 4506
all 4507
all 4508
all 4509
all 4510
imp 4511 4386
imp 4501 4512
imp 2128 4513
imp 1899 4514
imp 1953 4515
all 4516
all 4517
all 4518
all 4519
all 4520
all 4521
imp 3898 2882
imp 4523 89
imp 4524 89
imp 3894 4525
imp 4526 89
imp 4527 89
imp 3890 4528
imp 4529 89
imp 4530 89
imp 3887 4531
imp 4532 89
imp 4533 89
imp 3885 4534
imp 4535 89
imp 2851 4536
imp 2839 4537
imp 2827 4538
imp 2814 4539
imp 2800 4540
imp 2785 4541
imp 2762 4542
all 4543
all 4544
all 4545
all 4546
all 4547
all 4548
all 4549
all 4550
imp 2948 4539
imp 2937 4552
imp 2924 4553
imp 2762 4554
all 4555
all 4556
all 4557
all 4558
all 4559
all 4560
all 4561
all 4562
imp 3896 2970
imp 4564 89
imp 4565 89
imp 3892 4566
imp 4567 89
imp 4568 89
imp 3888 4569
imp 4570 89
imp 4571 3599
imp 1900 4572
imp 4563 4573
imp 4551 4574
imp 2128 4575
imp 1899 4576
imp 1953 4577
all 4578
all 4579
all 4580
all 4581
all 4582
all 4583
all 4584
imp 3894 2885
imp 4586 89
imp 4587 89
imp 3890 4588
imp 4589 89
imp 4590 89
imp 2859 4591
imp 4592 89
imp 4593 89
imp 3885 4594
imp 4595 89
imp 2851 4596
imp 2839 4597
imp 2827 4598
imp 2814 4599
imp 2800 4600
imp 2785 4601
imp 2762 4602
all 4603
all 4604
all 4605
all 4606
all 4607
all 4608
all 4609
all 4610
imp 2948 4599
imp 2937 4612
imp 2924 4613
imp 2762 4614
all 4615
all 4616
all 4617
all 4618
all 4619
all 4620
all 4621
all 4622
imp 3892 2973
imp 4624 89
imp 4625 89
imp 3888 4626
imp 4627 89
imp 4628 3599
imp 1900 4629
imp 4623 4630
imp 4611 4631
imp 2128 4632
imp 1899 4633
imp 1953 4634
all 4635
all 4636
all 4637
all 4638
all 4639
all 4640
all 4641
all 4642
imp 3890 2888
imp 4644 89
imp 4645 89
imp 2859 4646
imp 4647 89
imp 4648 89
imp 2855 4649
imp 4650 89
imp 2851 4651
imp 2839 4652
imp 2827 4653
imp 2814 4654
imp 2800 4655
imp 2785 4656
imp 2762 4657
all 4658
all 4659
all 4660
all 4661
all 4662
all 4663
all 4664
all 4665
imp 2948 4654
imp 2937 4667
imp 2924 4668
imp 2762 4669
all 4670
all 4671
all 4672
all 4673
all 4674
all 4675
all 4676
all 4677
imp 3888 2976
imp 4679 89
imp 4680 3599
imp 1900 4681
imp 4678 4682
imp 4666 4683
imp 2128 4684
imp 1899 4685
imp 1953 4686
all 4687
all 4688
all 4689
all 4690
all 4691
all 4692
all 4693
all 4694
all 4695
spec 3616 0 3726
spec 4696 51 4697
spec 4643 51 4698
spec 4585 0 4699
spec 4522 17 4700
spec 4491 0 4701
spec 4435 1 4702
spec 4394 5 4703
spec 4363 51 4704
spec 4297 51 4705
spec 4215 0 4706
spec 92 51 3726
mp 2697 4707 4708
mp 2697 4709 4708
spec 97 51 3726
mp 4144 4710 4711
mp 3932 4712 3726
= 2788 935
imp 4714 89
imp 2772 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 2768 4720
imp 4721 89
imp 2786 4722
imp 4723 89
imp 4724 4179
imp 4167 4725
imp 2762 4726
all 4727
all 4728
all 4729
all 4730
all 4731
all 4732
all 4733
all 4734
= 1 4106
= 4106 1
+ 0 51
spec 3 51 3726
= 4106 3775
= 4105 1
* 3778 0
mul0 3778
law 4743
* 1 0
= 4105 4745
refl 4105
law 4747
subst 4746 450 3778 3828 4748
subst 4741 4742 0 4744 4749
refl 4106
law 4751
subst 4740 4105 0 4750 4752
subst 4737 4738 51 4739 4753
subst 4736 4106 51 4754 4752
= 2774 935
imp 4756 89
imp 2772 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 2768 4762
imp 4763 89
imp 2764 4764
imp 4765 89
= 2788 51
imp 4767 89
imp 2772 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 2768 4773
imp 4774 89
imp 2786 4775
imp 4776 89
imp 4777 4179
imp 4766 4778
imp 2762 4779
all 4780
all 4781
all 4782
all 4783
all 4784
all 4785
all 4786
all 4787
subst 4788 112 3725 3726 3726
subst 4735 51 4106 4755 4789
mp 4140 4713 4790
refl 0
law 4792
mp 1900 4791 4793
intro 4793
intro 4795
mp 4076 3726 4796
imp 2531 89
imp 223 4798
spec 189 0 3726
spec 4799 51 4800
spec 229 0 3726
mp 2697 4801 4802
subst 1131 51 0 3726 4067
mp 4077 4803 4804
intro 4805
dne 4806
intro 4807
intro 4808
mp 4079 3726 4809
mp 4081 3726 4809
mp 4083 4811 4796
intro 4812
mp 4086 4810 4813
intro 4814
mp 4089 4797 4815
intro 4816
mp 4092 4794 4817
refl 6
law 4819
subst 4074 5 3715 4818 4820
subst 3714 3716 112 4073 4821
intro 4822
intro 4823
intro 4824
gen 4825
gen 4826
gen 4827
gen 4828
intro 4829
= 1457 902
imp 4831 89
imp 1455 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 1451 4837
imp 4838 89
imp 1447 4839
imp 4840 89
= 280 935
imp 4842 89
imp 278 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 274 4848
imp 4849 89
imp 270 4850
imp 4851 89
imp 4852 1767
imp 1827 4853
imp 1712 4854
imp 4841 4855
imp 1803 4856
all 4857
all 4858
all 4859
all 4860
all 4861
all 4862
all 4863
spec 2535 1 3726
spec 2534 5 4865
imp 2763 191
+ 2629 1
= 4868 0
imp 4869 89
imp 2772 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 2768 4875
imp 4876 89
imp 4867 4877
imp 4878 89
imp 4879 89
all 4880
imp 2507 89
all 4882
imp 4883 89
spec 309 0 3726
spec 4884 359 4885
= 127 5
imp 1765 89
all 4888
spec 352 1 3726
spec 351 450 4890
= 359 17
= 750 1
* 1390 17
= 1209 112
refl 1390
law 4896
subst 3657 1390 51 3726 4897
subst 4895 51 1390 4898 3790
= 359 4894
imp 269 4900
= 359 2789
imp 191 4902
imp 268 4903
imp 2408 4904
imp 2636 4905
= 359 1648
imp 1131 4907
imp 268 4908
imp 2408 4909
imp 2636 4910
= 359 1390
imp 191 4912
imp 2540 4913
imp 2408 4914
imp 2636 4915
= 359 1469
imp 1131 4917
imp 2540 4918
imp 2408 4919
imp 2636 4920
imp 4921 89
imp 4916 4922
imp 4923 89
imp 4924 89
imp 4911 4925
imp 4926 89
imp 4927 89
imp 4906 4928
imp 4929 89
imp 4930 89
imp 4901 4931
* 1648 1
= 359 4933
imp 1328 4934
imp 4932 89
imp 4936 89
imp 4935 4937
= 359 750
imp 1689 4939
= 1477 450
imp 4941 89
all 4942
imp 4943 89
+ 1700 750
= 4945 757
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 4944 4950
imp 4951 89
imp 1695 4952
imp 4953 89
imp 4940 4954
imp 4955 89
= 17 112
imp 1689 4957
= 2600 127
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
imp 2599 4963
imp 4964 89
imp 1695 4965
imp 4966 89
imp 4958 4967
imp 4968 89
= 757 0
imp 4970 2763
= 219 902
imp 4972 89
all 4973
imp 4974 89
= 7 935
imp 4976 89
all 4977
imp 4978 89
* 902 757
+ 4980 1
= 4981 1416
imp 4982 89
imp 4979 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4975 4988
imp 4989 89
imp 4971 4990
imp 4991 89
imp 4970 269
+ 3083 1
= 4994 0
imp 4995 89
imp 4979 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 4975 5001
imp 5002 89
imp 4993 5003
imp 5004 89
imp 4970 1328
* 902 127
+ 5007 1
= 5008 1469
imp 5009 89
imp 4979 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 4975 5015
imp 5016 89
imp 5006 5017
imp 5018 89
+ 1417 1
= 5020 3312
imp 5021 89
all 5022
imp 5023 89
+ 3317 1416
= 17 5025
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
imp 5024 5030
imp 5031 89
imp 5032 89
imp 3310 5033
imp 5034 89
imp 5035 89
imp 466 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
= 169 2789
imp 5045 89
all 5046
imp 5047 89
imp 5048 1410
all 5049
all 5050
+ 3262 1
s 1390
* 5053 5
s 5054
= 5052 5055
imp 5056 89
all 5057
imp 5058 89
* 1 5055
+ 5060 1469
= 17 5061
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
imp 5059 5066
imp 5067 89
imp 5068 89
imp 5051 5069
imp 5070 89
imp 5071 89
imp 466 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 2593 1446
= 219 935
imp 5082 89
all 5083
imp 5084 89
= 7 1416
imp 5086 89
all 5087
imp 5088 89
* 935 359
+ 5090 1
= 5091 1390
imp 5092 89
imp 5089 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5085 5098
imp 5099 89
imp 5081 5100
imp 5101 89
imp 2593 268
* 935 112
+ 5104 1
= 5105 0
imp 5106 89
imp 5089 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5085 5112
imp 5113 89
imp 5103 5114
imp 5115 89
imp 2593 4970
* 935 902
+ 5118 1
= 5119 1469
imp 5120 89
imp 5089 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 5085 5126
imp 5127 89
imp 5117 5128
imp 5129 89
= 5 17
imp 1689 5131
= 2617 112
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 2616 5137
imp 5138 89
imp 1695 5139
imp 5140 89
imp 5132 5141
imp 5142 89
imp 1689 2560
= 1754 902
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
imp 1753 5149
imp 5150 89
imp 1695 5151
imp 5152 89
imp 5144 5153
imp 5154 89
* 2789 5
= 1 5156
imp 1446 5157
* 1648 112
= 1 5159
imp 268 5160
imp 268 89
imp 269 2877
imp 1328 5163
imp 5162 5164
imp 2635 5165
= 1 2789
imp 2642 5167
imp 1328 5168
imp 5162 5169
imp 2635 5170
imp 2544 3658
imp 5162 5172
imp 2635 5173
imp 2544 3663
imp 5162 5175
imp 2635 5176
imp 5177 89
imp 5174 5178
imp 5179 89
imp 5180 89
imp 5171 5181
imp 5182 89
imp 5183 89
imp 5166 5184
imp 5185 89
imp 5186 89
imp 5161 5187
imp 5188 89
imp 5189 89
imp 5158 5190
imp 5191 89
imp 5155 5192
imp 5143 5193
imp 1712 5194
imp 5130 5195
imp 5116 5196
imp 5102 5197
imp 5080 5198
= 169 1639
imp 5200 89
all 5201
imp 5202 89
imp 5203 1410
all 5204
all 5205
+ 5053 1
* 3254 5
s 5208
= 5207 5209
imp 5210 89
all 5211
imp 5212 89
* 1 5209
+ 5214 1390
= 17 5215
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
imp 5213 5220
imp 5221 89
imp 5222 89
imp 5206 5223
imp 5224 89
imp 5225 89
imp 466 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
= 935 0
imp 5235 1445
= 219 1416
imp 5237 89
all 5238
imp 5239 89
= 7 1469
imp 5241 89
all 5242
imp 5243 89
* 1416 750
+ 5245 1
= 5246 1648
imp 5247 89
imp 5244 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5240 5253
imp 5254 89
imp 5236 5255
imp 5256 89
imp 5235 1328
* 1416 127
+ 5259 1
= 5260 0
imp 5261 89
imp 5244 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 5240 5267
imp 5268 89
imp 5258 5269
imp 5270 89
imp 5235 2593
* 1416 935
+ 5273 1
= 5274 1390
imp 5275 89
imp 5244 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5240 5281
imp 5282 89
imp 5272 5283
imp 5284 89
= 127 359
imp 1689 5286
= 1589 450
imp 5288 89
all 5289
imp 5290 89
+ 1700 359
= 5292 750
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
imp 5291 5297
imp 5298 89
imp 1695 5299
imp 5300 89
imp 5287 5301
imp 5302 89
imp 1689 2637
= 1754 935
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 1753 5309
imp 5310 89
imp 1695 5311
imp 5312 89
imp 5304 5313
imp 5314 89
* 1639 5
= 1 5316
imp 1445 5317
* 2789 127
= 1 5319
imp 1328 5320
imp 1446 2873
imp 2636 5322
imp 2860 5323
imp 1446 2878
imp 2636 5325
imp 2860 5326
= 127 51
imp 269 5167
imp 5328 5329
imp 2636 5330
imp 2860 5331
imp 2642 3657
imp 5328 5333
imp 2636 5334
imp 2860 5335
imp 5336 89
imp 5332 5337
imp 5338 89
imp 5339 89
imp 5327 5340
imp 5341 89
imp 5342 89
imp 5324 5343
imp 5344 89
imp 5345 89
imp 5321 5346
imp 5347 89
imp 5348 89
imp 5318 5349
imp 5350 89
imp 5315 5351
imp 2628 5352
imp 5303 5353
imp 5285 5354
imp 5271 5355
imp 5257 5356
imp 5234 5357
all 5358
= 169 2856
imp 5360 89
all 5361
imp 5362 89
imp 5363 1410
all 5364
all 5365
+ 3254 1
s 2789
* 5368 5
s 5369
= 5367 5370
imp 5371 89
all 5372
imp 5373 89
* 1 5370
+ 5375 1648
= 17 5376
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
imp 5374 5381
imp 5382 89
imp 5383 89
imp 5366 5384
imp 5385 89
imp 5386 89
imp 466 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 2961 2763
= 219 1469
imp 5397 89
all 5398
imp 5399 89
= 7 1390
imp 5401 89
all 5402
imp 5403 89
* 1469 757
+ 5405 1
= 5406 2789
imp 5407 89
imp 5404 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5400 5413
imp 5414 89
imp 5396 5415
imp 5416 89
imp 2961 1446
* 1469 359
+ 5419 1
= 5420 0
imp 5421 89
imp 5404 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5400 5427
imp 5428 89
imp 5418 5429
imp 5430 89
imp 2961 5235
* 1469 1416
+ 5433 1
= 5434 1648
imp 5435 89
imp 5404 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5400 5441
imp 5442 89
imp 5432 5443
imp 5444 89
= 17 750
imp 1689 5446
= 2600 757
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 2599 5452
imp 5453 89
imp 1695 5454
imp 5455 89
imp 5447 5456
imp 5457 89
imp 1689 2965
= 1754 1416
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
imp 1753 5464
imp 5465 89
imp 1695 5466
imp 5467 89
imp 5459 5468
imp 5469 89
* 2856 5
= 1 5471
imp 2763 5472
* 1639 17
= 1 5474
imp 1446 5475
imp 2763 89
imp 268 3413
imp 2635 5478
imp 5477 5479
imp 268 3417
imp 2635 5481
imp 5477 5482
imp 2540 5163
imp 2635 5484
imp 5477 5485
imp 2540 5168
imp 2635 5487
imp 5477 5488
imp 5489 89
imp 5486 5490
imp 5491 89
imp 5492 89
imp 5483 5493
imp 5494 89
imp 5495 89
imp 5480 5496
imp 5497 89
imp 5498 89
imp 5476 5499
imp 5500 89
imp 5501 89
imp 5473 5502
imp 5503 89
imp 5470 5504
imp 2839 5505
imp 5458 5506
imp 5445 5507
imp 5431 5508
imp 5417 5509
imp 5395 5510
all 5511
all 5512
= 169 2852
imp 5514 89
all 5515
imp 5516 89
imp 5517 1410
all 5518
all 5519
+ 5368 1
s 1639
* 5522 5
s 5523
= 5521 5524
imp 5525 89
all 5526
imp 5527 89
* 1 5524
+ 5529 2789
= 17 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 5528 5535
imp 5536 89
imp 5537 89
imp 5520 5538
imp 5539 89
imp 5540 89
imp 466 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
= 1469 0
imp 5550 4970
= 219 1390
imp 5552 89
all 5553
imp 5554 89
= 7 1648
imp 5556 89
all 5557
imp 5558 89
* 1390 902
+ 5560 1
= 5561 1639
imp 5562 89
imp 5559 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5555 5568
imp 5569 89
imp 5551 5570
imp 5571 89
imp 5550 1445
* 1390 750
+ 5574 1
= 5575 0
imp 5576 89
imp 5559 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5555 5582
imp 5583 89
imp 5573 5584
imp 5585 89
imp 5550 1328
* 1390 127
+ 5588 1
= 5589 2789
imp 5590 89
imp 5559 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5555 5596
imp 5597 89
imp 5587 5598
imp 5599 89
= 17 757
imp 1689 5601
= 2600 902
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 2599 5607
imp 5608 89
imp 1695 5609
imp 5610 89
imp 5602 5611
imp 5612 89
imp 1689 2545
= 2617 750
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 2616 5619
imp 5620 89
imp 1695 5621
imp 5622 89
imp 5614 5623
imp 5624 89
imp 4970 2854
imp 1445 2858
imp 4970 89
imp 2860 2864
imp 5628 5629
imp 2860 2869
imp 5628 5631
imp 2860 2874
imp 5628 5633
imp 2860 2879
imp 5628 5635
imp 5636 89
imp 5634 5637
imp 5638 89
imp 5639 89
imp 5632 5640
imp 5641 89
imp 5642 89
imp 5630 5643
imp 5644 89
imp 5645 89
imp 5627 5646
imp 5647 89
imp 5648 89
imp 5626 5649
imp 5650 89
imp 2851 5651
imp 5625 5652
imp 5613 5653
imp 5600 5654
imp 5586 5655
imp 5572 5656
imp 5549 5657
all 5658
all 5659
all 5660
= 169 2861
imp 5662 89
all 5663
imp 5664 89
imp 5665 1410
all 5666
all 5667
+ 5522 1
s 2856
* 5670 5
s 5671
= 5669 5672
imp 5673 89
all 5674
imp 5675 89
* 1 5672
+ 5677 1639
= 17 5678
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 5676 5683
imp 5684 89
imp 5685 89
imp 5668 5686
imp 5687 89
imp 5688 89
imp 466 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
= 1390 0
imp 5698 2593
= 219 1648
imp 5700 89
all 5701
imp 5702 89
= 7 2789
imp 5704 89
all 5705
imp 5706 89
* 1648 935
+ 5708 1
= 5709 2856
imp 5710 89
imp 5707 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5703 5716
imp 5717 89
imp 5699 5718
imp 5719 89
imp 5698 1446
* 1648 359
+ 5722 1
= 5723 0
imp 5724 89
imp 5707 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5703 5730
imp 5731 89
imp 5721 5732
imp 5733 89
imp 5698 1328
* 1648 127
+ 5736 1
= 5737 1639
imp 5738 89
imp 5707 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5703 5744
imp 5745 89
imp 5735 5746
imp 5747 89
= 17 902
imp 1689 5749
= 2600 935
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
imp 2599 5755
imp 5756 89
imp 1695 5757
imp 5758 89
imp 5750 5759
imp 5760 89
imp 2593 3398
imp 2593 89
imp 5763 3407
imp 5763 3411
imp 5763 3415
imp 5763 3419
imp 5767 89
imp 5766 5768
imp 5769 89
imp 5770 89
imp 5765 5771
imp 5772 89
imp 5773 89
imp 5764 5774
imp 5775 89
imp 5776 89
imp 3402 5777
imp 5778 89
imp 5779 89
imp 5762 5780
imp 5781 89
imp 2851 5782
imp 2839 5783
imp 5761 5784
imp 5748 5785
imp 5734 5786
imp 5720 5787
imp 5697 5788
all 5789
all 5790
all 5791
all 5792
= 169 3403
imp 5794 89
all 5795
imp 5796 89
imp 5797 1410
all 5798
all 5799
+ 5670 1
s 2852
* 5802 5
s 5803
= 5801 5804
imp 5805 89
all 5806
imp 5807 89
* 1 5804
+ 5809 2856
= 17 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 5808 5815
imp 5816 89
imp 5817 89
imp 5800 5818
imp 5819 89
imp 5820 89
imp 466 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
= 1648 0
imp 5830 1445
= 219 2789
imp 5832 89
all 5833
imp 5834 89
= 7 1639
imp 5836 89
all 5837
imp 5838 89
* 2789 750
+ 5840 1
= 5841 2852
imp 5842 89
imp 5839 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5835 5848
imp 5849 89
imp 5831 5850
imp 5851 89
imp 5830 1446
* 2789 359
+ 5854 1
= 5855 0
imp 5856 89
imp 5839 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 5835 5862
imp 5863 89
imp 5853 5864
imp 5865 89
imp 5830 1328
+ 5319 1
= 5868 2856
imp 5869 89
imp 5839 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 5835 5875
imp 5876 89
imp 5867 5877
imp 5878 89
* 3403 5
= 1 5880
imp 1445 5881
* 2861 17
= 1 5883
imp 1446 5884
v n20
= 1 5886
imp 269 5887
imp 268 5888
imp 2635 5889
imp 2860 5890
imp 2642 3404
imp 268 5892
imp 2635 5893
imp 2860 5894
imp 2540 2863
imp 2635 5896
imp 2860 5897
imp 2540 2868
imp 2635 5899
imp 2860 5900
imp 5901 89
imp 5898 5902
imp 5903 89
imp 5904 89
imp 5895 5905
imp 5906 89
imp 5907 89
imp 5891 5908
imp 5909 89
imp 5910 89
imp 5885 5911
imp 5912 89
imp 5913 89
imp 5882 5914
imp 5915 89
imp 2851 5916
imp 2839 5917
imp 2827 5918
imp 5879 5919
imp 5866 5920
imp 5852 5921
imp 5829 5922
all 5923
all 5924
all 5925
all 5926
all 5927
= 169 5886
imp 5929 89
all 5930
imp 5931 89
imp 5932 1410
all 5933
all 5934
s 2861
* 5936 5
s 5937
= 2738 5938
imp 5939 89
all 5940
imp 5941 89
* 1 5938
+ 5943 935
= 17 5944
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 5942 5949
imp 5950 89
imp 5951 89
imp 5935 5952
imp 5953 89
imp 5954 89
imp 466 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
= 2774 2861
imp 5964 89
imp 2772 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 2768 5970
imp 5971 89
imp 2764 5972
imp 5973 89
= 2803 2852
imp 5975 89
imp 2772 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 2768 5981
imp 5982 89
imp 2801 5983
imp 5984 89
* 5886 5
= 1 5986
imp 1445 5987
* 3403 17
= 1 5989
imp 1446 5990
v n21
= 1 5992
imp 269 5993
imp 268 5994
imp 2635 5995
imp 2860 5996
imp 2642 5887
imp 268 5998
imp 2635 5999
imp 2860 6000
imp 2540 3405
imp 2635 6002
imp 2860 6003
imp 2540 3409
imp 2635 6005
imp 2860 6006
imp 6007 89
imp 6004 6008
imp 6009 89
imp 6010 89
imp 6001 6011
imp 6012 89
imp 6013 89
imp 5997 6014
imp 6015 89
imp 6016 89
imp 5991 6017
imp 6018 89
imp 6019 89
imp 5988 6020
imp 6021 89
imp 2851 6022
imp 2839 6023
imp 2827 6024
imp 5985 6025
imp 3639 6026
imp 5974 6027
imp 5963 6028
all 6029
all 6030
all 6031
all 6032
all 6033
all 6034
= 2774 3403
imp 6036 89
imp 2772 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 2768 6042
imp 6043 89
imp 2764 6044
imp 6045 89
= 2803 2861
imp 6047 89
imp 2772 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
imp 2768 6053
imp 6054 89
imp 2801 6055
imp 6056 89
* 5992 5
= 1 6058
imp 1445 6059
* 5886 17
= 1 6061
imp 1446 6062
v n22
= 1 6064
imp 269 6065
imp 268 6066
imp 2635 6067
imp 2860 6068
imp 2642 5993
imp 268 6070
imp 2635 6071
imp 2860 6072
imp 2540 5888
imp 2635 6074
imp 2860 6075
imp 2540 5892
imp 2635 6077
imp 2860 6078
imp 6079 89
imp 6076 6080
imp 6081 89
imp 6082 89
imp 6073 6083
imp 6084 89
imp 6085 89
imp 6069 6086
imp 6087 89
imp 6088 89
imp 6063 6089
imp 6090 89
imp 6091 89
imp 6060 6092
imp 6093 89
imp 2851 6094
imp 2839 6095
imp 2827 6096
imp 6057 6097
imp 3639 6098
imp 6046 6099
imp 2762 6100
all 6101
all 6102
all 6103
all 6104
all 6105
all 6106
all 6107
spec 6108 902 3726
spec 6035 757 6109
spec 5928 112 6110
spec 5793 5 6111
spec 5661 750 6112
spec 5513 17 6113
spec 5359 1 6114
spec 5199 359 6115
mp 5044 6116 3726
imp 191 1446
+ 486 1
= 6119 1390
imp 6120 89
imp 336 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 223 6126
imp 6127 89
imp 6118 6128
imp 6129 89
+ 3167 1
= 6131 3312
imp 6132 89
all 6133
imp 6134 89
+ 3317 757
= 17 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6135 6141
imp 6142 89
imp 6143 89
imp 3310 6144
imp 6145 89
imp 6146 89
imp 466 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
= 1415 5055
imp 6156 89
all 6157
imp 6158 89
+ 5060 902
= 17 6160
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
imp 6159 6165
imp 6166 89
imp 6167 89
imp 5051 6168
imp 6169 89
imp 6170 89
imp 466 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
= 380 5055
imp 6180 89
all 6181
imp 6182 89
+ 5060 112
= 17 6184
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
imp 6183 6189
imp 6190 89
imp 6191 89
imp 5051 6192
imp 6193 89
imp 6194 89
imp 466 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
= 359 1
imp 6203 6204
imp 6179 6205
= 358 5209
imp 6207 89
all 6208
imp 6209 89
+ 5214 127
= 17 6211
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
imp 6210 6216
imp 6217 89
imp 6218 89
imp 5206 6219
imp 6220 89
imp 6221 89
imp 466 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
= 380 5209
imp 6231 89
all 6232
imp 6233 89
+ 5214 112
= 17 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6234 6240
imp 6241 89
imp 6242 89
imp 5206 6243
imp 6244 89
imp 6245 89
imp 466 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6254 104
imp 6230 6255
all 6256
imp 1162 1410
all 6258
all 6259
imp 6260 1233
imp 6261 89
imp 6262 89
imp 466 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6260 1197
imp 6272 89
imp 6273 89
imp 466 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 6282 104
imp 6271 6283
all 6284
all 6285
spec 1249 450 3726
spec 6286 902 6287
spec 6257 127 6288
spec 6206 757 6289
mp 6155 6290 3726
mp 5044 6291 3726
subst 6130 127 757 6292 3726
mp 5019 6117 6293
mp 5005 6294 3726
mp 4992 6295 3726
mp 4969 6296 3726
mp 1765 6297 3726
mp 4956 6298 3726
mp 4936 3726 3726
intro 6300
intro 6301
mp 4938 6299 6302
intro 6303
dne 6304
mp 4901 3726 3726
intro 6306
intro 6307
mp 4932 6305 6308
intro 6309
dne 6310
imp 2593 191
* 935 5
+ 6313 1
= 6314 0
imp 6315 89
imp 5089 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 5085 6321
imp 6322 89
imp 6312 6323
imp 6324 89
imp 6325 191
spec 2509 757 3726
spec 6326 5 6327
mp 5005 6328 3726
mp 269 6311 6329
subst 4893 4894 17 4899 6330
mp 4892 3726 6331
intro 6332
gen 6333
mp 4889 4891 6334
intro 6335
dne 6336
mp 4887 3726 6337
intro 6338
gen 6339
mp 4881 4886 6340
intro 6341
dne 6342
intro 6343
intro 6344
intro 6345
intro 6346
intro 6347
intro 6348
gen 6349
gen 6350
gen 6351
gen 6352
gen 6353
gen 6354
gen 6355
mp 4864 4866 6356
intro 6357
intro 6358
gen 6359
gen 6360
gen 6361
gen 6362
gen 6363
gen 6364
mp 3713 4830 6365
intro 6366
imp 1827 3570
imp 1712 6368
imp 3532 6369
imp 1803 6370
all 6371
all 6372
all 6373
all 6374
all 6375
all 6376
all 6377
= 1457 1390
imp 6379 89
imp 1455 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 1451 6385
imp 6386 89
imp 1447 6387
imp 6388 89
imp 6389 1841
imp 1803 6390
all 6391
all 6392
all 6393
all 6394
all 6395
all 6396
all 6397
= 127 1
imp 6398 6399
spec 2535 112 3726
spec 6400 3598 6401
imp 6377 3580
all 6403
ind 6377
imp 268 3667
imp 1328 6406
imp 2540 2962
imp 1328 6408
imp 2544 3124
imp 2544 3128
imp 6411 89
imp 6410 6412
imp 6413 89
imp 6414 89
imp 6409 6415
imp 6416 89
imp 6417 89
imp 6407 6418
imp 6419 89
+ 3557 757
= 280 6421
imp 6422 89
imp 278 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 274 6428
imp 6429 89
imp 270 6430
imp 6431 89
imp 6432 1767
imp 3040 6433
imp 1712 6434
imp 3532 6435
imp 3005 6436
all 6437
all 6438
all 6439
all 6440
all 6441
all 6442
imp 6420 6443
imp 5550 6444
imp 3486 6445
imp 3450 6446
imp 2128 6447
imp 1953 6448
imp 2008 6449
= 2788 2856
imp 6451 89
imp 2772 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 2768 6457
imp 6458 89
imp 2786 6459
imp 6460 89
= 2803 1639
imp 6462 89
imp 2772 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 2768 6468
imp 6469 89
imp 2801 6470
imp 6471 89
imp 6472 5919
imp 6461 6473
imp 4446 6474
imp 2762 6475
all 6476
all 6477
all 6478
all 6479
all 6480
all 6481
all 6482
all 6483
+ 4458 1648
= 2774 6485
imp 6486 89
imp 2772 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 2768 6492
imp 6493 89
imp 2764 6494
imp 6495 89
+ 3451 1416
= 2788 6497
imp 6498 89
imp 2772 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 2768 6504
imp 6505 89
imp 2786 6506
imp 6507 89
imp 3396 5919
imp 6508 6509
imp 6496 6510
imp 2762 6511
all 6512
all 6513
all 6514
all 6515
all 6516
all 6517
all 6518
all 6519
imp 269 3662
imp 1446 6521
imp 2642 3667
imp 1446 6523
imp 5328 2963
imp 5328 2966
imp 6526 89
imp 6525 6527
imp 6528 89
imp 6529 89
imp 6524 6530
imp 6531 89
imp 6532 89
imp 6522 6533
imp 6534 89
+ 4238 757
= 280 6536
imp 6537 89
imp 278 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 274 6543
imp 6544 89
imp 270 6545
imp 6546 89
imp 6547 1767
imp 3040 6548
imp 1712 6549
imp 6389 6550
imp 3005 6551
all 6552
all 6553
all 6554
all 6555
all 6556
all 6557
imp 6535 6558
imp 5698 6559
imp 6520 6560
imp 6484 6561
imp 2128 6562
imp 1899 6563
imp 2248 6564
all 6565
= 2788 2852
imp 6567 89
imp 2772 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 2768 6573
imp 6574 89
imp 2786 6575
imp 6576 89
= 2803 2856
imp 6578 89
imp 2772 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 2768 6584
imp 6585 89
imp 2801 6586
imp 6587 89
imp 6588 6025
imp 6577 6589
imp 5974 6590
imp 2762 6591
all 6592
all 6593
all 6594
all 6595
all 6596
all 6597
all 6598
all 6599
* 450 2861
+ 6601 1469
= 2774 6602
imp 6603 89
imp 2772 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 2768 6609
imp 6610 89
imp 2764 6611
imp 6612 89
+ 4458 1416
= 2788 6614
imp 6615 89
imp 2772 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 2768 6621
imp 6622 89
imp 2786 6623
imp 6624 89
imp 6472 6025
imp 6625 6626
imp 6613 6627
imp 2762 6628
all 6629
all 6630
all 6631
all 6632
all 6633
all 6634
all 6635
all 6636
imp 3673 89
imp 3669 6638
imp 6639 89
imp 6640 89
imp 3664 6641
imp 6642 89
imp 6643 89
imp 3659 6644
imp 6645 89
+ 2925 757
= 280 6647
imp 6648 89
imp 278 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 274 6654
imp 6655 89
imp 270 6656
imp 6657 89
imp 6658 1767
imp 3040 6659
imp 1712 6660
imp 1688 6661
imp 3005 6662
all 6663
all 6664
all 6665
all 6666
all 6667
all 6668
imp 6646 6669
imp 5830 6670
imp 6637 6671
imp 6600 6672
imp 2128 6673
imp 1899 6674
imp 1953 6675
all 6676
all 6677
= 2788 2861
imp 6679 89
imp 2772 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 2768 6685
imp 6686 89
imp 2786 6687
imp 6688 89
imp 5985 6097
imp 6689 6690
imp 6046 6691
imp 2762 6692
all 6693
all 6694
all 6695
all 6696
all 6697
all 6698
all 6699
all 6700
* 450 3403
+ 6702 1469
= 2774 6703
imp 6704 89
imp 2772 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 2768 6710
imp 6711 89
imp 2764 6712
imp 6713 89
+ 6601 1416
= 2788 6715
imp 6716 89
imp 2772 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 2768 6722
imp 6723 89
imp 2786 6724
imp 6725 89
imp 2948 6097
imp 6726 6727
imp 6714 6728
imp 2762 6729
all 6730
all 6731
all 6732
all 6733
all 6734
all 6735
all 6736
all 6737
= 2789 0
imp 268 5329
imp 268 5333
imp 2540 6521
imp 2540 6523
imp 6743 89
imp 6742 6744
imp 6745 89
imp 6746 89
imp 6741 6747
imp 6748 89
imp 6749 89
imp 6740 6750
imp 6751 89
+ 2912 757
= 280 6753
imp 6754 89
imp 278 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 274 6760
imp 6761 89
imp 270 6762
imp 6763 89
imp 6764 1767
imp 3040 6765
imp 1712 6766
imp 3016 6767
imp 3005 6768
all 6769
all 6770
all 6771
all 6772
all 6773
all 6774
imp 6752 6775
imp 6739 6776
imp 6738 6777
imp 6701 6778
imp 2128 6779
imp 1899 6780
imp 1953 6781
all 6782
all 6783
all 6784
= 2774 5886
imp 6786 89
imp 2772 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 2768 6792
imp 6793 89
imp 2764 6794
imp 6795 89
= 2788 3403
imp 6797 89
imp 2772 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 2768 6803
imp 6804 89
imp 2786 6805
imp 6806 89
* 6064 5
= 1 6808
imp 1445 6809
* 5992 17
= 1 6811
imp 1446 6812
v n23
= 1 6814
imp 269 6815
imp 268 6816
imp 2635 6817
imp 2860 6818
imp 2642 6065
imp 268 6820
imp 2635 6821
imp 2860 6822
imp 2540 5994
imp 2635 6824
imp 2860 6825
imp 2540 5998
imp 2635 6827
imp 2860 6828
imp 6829 89
imp 6826 6830
imp 6831 89
imp 6832 89
imp 6823 6833
imp 6834 89
imp 6835 89
imp 6819 6836
imp 6837 89
imp 6838 89
imp 6813 6839
imp 6840 89
imp 6841 89
imp 6810 6842
imp 6843 89
imp 2851 6844
imp 2839 6845
imp 2827 6846
imp 2814 6847
imp 6807 6848
imp 6796 6849
imp 2762 6850
all 6851
all 6852
all 6853
all 6854
all 6855
all 6856
all 6857
all 6858
* 450 5886
+ 6860 1469
= 2774 6861
imp 6862 89
imp 2772 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
imp 2768 6868
imp 6869 89
imp 2764 6870
imp 6871 89
+ 6702 1416
= 2788 6873
imp 6874 89
imp 2772 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 2768 6880
imp 6881 89
imp 2786 6882
imp 6883 89
imp 2948 6847
imp 6884 6885
imp 6872 6886
imp 2762 6887
all 6888
all 6889
all 6890
all 6891
all 6892
all 6893
all 6894
all 6895
= 1639 0
imp 268 5163
imp 268 5168
imp 2540 3658
imp 2540 3663
imp 6901 89
imp 6900 6902
imp 6903 89
imp 6904 89
imp 6899 6905
imp 6906 89
imp 6907 89
imp 6898 6908
imp 6909 89
imp 6910 3064
imp 6897 6911
imp 6896 6912
imp 6859 6913
imp 2128 6914
imp 1899 6915
imp 1953 6916
all 6917
all 6918
all 6919
all 6920
= 2774 5992
imp 6922 89
imp 2772 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 2768 6928
imp 6929 89
imp 2764 6930
imp 6931 89
* 6814 5
= 1 6933
imp 1445 6934
* 6064 17
= 1 6936
imp 1446 6937
v n24
= 1 6939
imp 269 6940
imp 268 6941
imp 2635 6942
imp 2860 6943
imp 2642 6815
imp 268 6945
imp 2635 6946
imp 2860 6947
imp 2540 6066
imp 2635 6949
imp 2860 6950
imp 2540 6070
imp 2635 6952
imp 2860 6953
imp 6954 89
imp 6951 6955
imp 6956 89
imp 6957 89
imp 6948 6958
imp 6959 89
imp 6960 89
imp 6944 6961
imp 6962 89
imp 6963 89
imp 6938 6964
imp 6965 89
imp 6966 89
imp 6935 6967
imp 6968 89
imp 2851 6969
imp 2839 6970
imp 2827 6971
imp 2814 6972
imp 2800 6973
imp 6932 6974
imp 2762 6975
all 6976
all 6977
all 6978
all 6979
all 6980
all 6981
all 6982
all 6983
* 450 5992
+ 6985 1469
= 2774 6986
imp 6987 89
imp 2772 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
imp 2768 6993
imp 6994 89
imp 2764 6995
imp 6996 89
imp 2948 6972
imp 2937 6998
imp 6997 6999
imp 2762 7000
all 7001
all 7002
all 7003
all 7004
all 7005
all 7006
all 7007
all 7008
= 2856 0
imp 268 2873
imp 268 2878
imp 2540 5329
imp 2540 5333
imp 7014 89
imp 7013 7015
imp 7016 89
imp 7017 89
imp 7012 7018
imp 7019 89
imp 7020 89
imp 7011 7021
imp 7022 89
imp 7023 3064
imp 7010 7024
imp 7009 7025
imp 6984 7026
imp 2128 7027
imp 1899 7028
imp 1953 7029
all 7030
all 7031
all 7032
all 7033
all 7034
* 6939 5
= 1 7036
imp 1445 7037
* 6814 17
= 1 7039
imp 1446 7040
v n25
= 1 7042
imp 269 7043
imp 268 7044
imp 2635 7045
imp 2860 7046
imp 2642 6940
imp 268 7048
imp 2635 7049
imp 2860 7050
imp 2540 6816
imp 2635 7052
imp 2860 7053
imp 2540 6820
imp 2635 7055
imp 2860 7056
imp 7057 89
imp 7054 7058
imp 7059 89
imp 7060 89
imp 7051 7061
imp 7062 89
imp 7063 89
imp 7047 7064
imp 7065 89
imp 7066 89
imp 7041 7067
imp 7068 89
imp 7069 89
imp 7038 7070
imp 7071 89
imp 2851 7072
imp 2839 7073
imp 2827 7074
imp 2814 7075
imp 2800 7076
imp 2785 7077
imp 2762 7078
all 7079
all 7080
all 7081
all 7082
all 7083
all 7084
all 7085
all 7086
imp 2948 7075
imp 2937 7088
imp 2924 7089
imp 2762 7090
all 7091
all 7092
all 7093
all 7094
all 7095
all 7096
all 7097
all 7098
= 2852 0
imp 5487 89
imp 5484 7101
imp 7102 89
imp 7103 89
imp 5481 7104
imp 7105 89
imp 7106 89
imp 5478 7107
imp 7108 89
imp 7109 3064
imp 7100 7110
imp 7099 7111
imp 7087 7112
imp 2128 7113
imp 1899 7114
imp 1953 7115
all 7116
all 7117
all 7118
all 7119
all 7120
all 7121
* 7042 5
= 1 7123
imp 1445 7124
* 6939 17
= 1 7126
imp 1446 7127
v n26
= 1 7129
imp 269 7130
imp 268 7131
imp 2635 7132
imp 2860 7133
imp 2642 7043
imp 268 7135
imp 2635 7136
imp 2860 7137
imp 2540 6941
imp 2635 7139
imp 2860 7140
imp 7141 2882
imp 7142 89
imp 7143 89
imp 7138 7144
imp 7145 89
imp 7146 89
imp 7134 7147
imp 7148 89
imp 7149 89
imp 7128 7150
imp 7151 89
imp 7152 89
imp 7125 7153
imp 7154 89
imp 2851 7155
imp 2839 7156
imp 2827 7157
imp 2814 7158
imp 2800 7159
imp 2785 7160
imp 2762 7161
all 7162
all 7163
all 7164
all 7165
all 7166
all 7167
all 7168
all 7169
imp 2948 7158
imp 2937 7171
imp 2924 7172
imp 2762 7173
all 7174
all 7175
all 7176
all 7177
all 7178
all 7179
all 7180
all 7181
= 2861 0
imp 2874 2970
imp 7184 89
imp 7185 89
imp 2869 7186
imp 7187 89
imp 7188 89
imp 2864 7189
imp 7190 89
imp 7191 3064
imp 7183 7192
imp 7182 7193
imp 7170 7194
imp 2128 7195
imp 1899 7196
imp 1953 7197
all 7198
all 7199
all 7200
all 7201
all 7202
all 7203
all 7204
* 7129 5
= 1 7206
imp 1445 7207
v n27
= 1 7209
imp 269 7210
imp 268 7211
imp 2635 7212
imp 2860 7213
imp 2642 7130
imp 268 7215
imp 2635 7216
imp 2860 7217
imp 7218 2885
imp 7219 89
imp 7220 89
imp 7214 7221
imp 7222 89
imp 7223 89
imp 2859 7224
imp 7225 89
imp 7226 89
imp 7208 7227
imp 7228 89
imp 2851 7229
imp 2839 7230
imp 2827 7231
imp 2814 7232
imp 2800 7233
imp 2785 7234
imp 2762 7235
all 7236
all 7237
all 7238
all 7239
all 7240
all 7241
all 7242
all 7243
imp 2948 7232
imp 2937 7245
imp 2924 7246
imp 2762 7247
all 7248
all 7249
all 7250
all 7251
all 7252
all 7253
all 7254
all 7255
= 3403 0
imp 3410 2973
imp 7258 89
imp 7259 89
imp 3406 7260
imp 7261 89
imp 7262 3064
imp 7257 7263
imp 7256 7264
imp 7244 7265
imp 2128 7266
imp 1899 7267
imp 1953 7268
all 7269
all 7270
all 7271
all 7272
all 7273
all 7274
all 7275
all 7276
v n28
= 1 7278
imp 269 7279
imp 268 7280
imp 2635 7281
imp 2860 7282
imp 7283 2888
imp 7284 89
imp 7285 89
imp 2859 7286
imp 7287 89
imp 7288 89
imp 2855 7289
imp 7290 89
imp 2851 7291
imp 2839 7292
imp 2827 7293
imp 2814 7294
imp 2800 7295
imp 2785 7296
imp 2762 7297
all 7298
all 7299
all 7300
all 7301
all 7302
all 7303
all 7304
all 7305
imp 2948 7294
imp 2937 7307
imp 2924 7308
imp 2762 7309
all 7310
all 7311
all 7312
all 7313
all 7314
all 7315
all 7316
all 7317
= 5886 0
imp 5889 2976
imp 7320 89
imp 7321 3064
imp 7319 7322
imp 7318 7323
imp 7306 7324
imp 2128 7325
imp 1899 7326
imp 1953 7327
all 7328
all 7329
all 7330
all 7331
all 7332
all 7333
all 7334
all 7335
all 7336
spec 3081 1416 3726
spec 7337 935 7338
spec 7277 902 7339
spec 7205 757 7340
spec 7122 750 7341
spec 7035 359 7342
spec 6921 127 7343
spec 6785 112 7344
spec 6678 17 7345
spec 6566 5 7346
spec 6450 1 7347
mp 1953 7348 3726
mp 1899 7349 3726
mp 2128 7350 3726
mp 2911 7351 3726
mp 2960 7352 3726
mp 2961 7353 3726
mp 2978 7354 3726
mp 3064 6405 7355
= 2788 3452
imp 7357 89
imp 2772 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 2768 7363
imp 7364 89
imp 2786 7365
imp 7366 89
imp 7367 6509
imp 6496 7368
imp 2762 7369
all 7370
all 7371
all 7372
all 7373
all 7374
all 7375
all 7376
all 7377
+ 4238 935
= 280 7379
imp 7380 89
imp 278 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 274 7386
imp 7387 89
imp 270 7388
imp 7389 89
imp 7390 1767
imp 3556 7391
imp 1712 7392
imp 6389 7393
imp 3521 7394
all 7395
all 7396
all 7397
all 7398
all 7399
all 7400
imp 7378 7401
imp 6484 7402
imp 1953 7403
imp 2008 7404
imp 2248 7405
+ 750 1
= 7407 51
imp 7408 89
all 7409
imp 7410 89
+ 6601 2789
= 2774 7412
imp 7413 89
imp 2772 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 2768 7419
imp 7420 89
imp 2764 7421
imp 7422 89
= 2788 6485
imp 7424 89
imp 2772 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 2768 7430
imp 7431 89
imp 2786 7432
imp 7433 89
imp 7434 6626
imp 7423 7435
imp 2762 7436
all 7437
all 7438
all 7439
all 7440
all 7441
all 7442
all 7443
all 7444
+ 2925 902
= 280 7446
imp 7447 89
imp 278 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 274 7453
imp 7454 89
imp 270 7455
imp 7456 89
imp 7457 1767
imp 3556 7458
imp 1712 7459
imp 1688 7460
imp 3521 7461
all 7462
all 7463
all 7464
all 7465
all 7466
all 7467
imp 7445 7468
imp 6600 7469
imp 1899 7470
imp 2248 7471
imp 7411 7472
all 7473
+ 757 1
= 7475 51
imp 7476 89
all 7477
imp 7478 89
+ 6702 1639
= 2774 7480
imp 7481 89
imp 2772 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 2768 7487
imp 7488 89
imp 2764 7489
imp 7490 89
= 2788 6602
imp 7492 89
imp 2772 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
imp 2768 7498
imp 7499 89
imp 2786 7500
imp 7501 89
imp 6588 6097
imp 7502 7503
imp 7491 7504
imp 2762 7505
all 7506
all 7507
all 7508
all 7509
all 7510
all 7511
all 7512
all 7513
= 1457 2789
imp 7515 89
imp 1455 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
imp 1451 7521
imp 7522 89
imp 1447 7523
imp 7524 89
+ 2912 902
= 280 7526
imp 7527 89
imp 278 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 274 7533
imp 7534 89
imp 270 7535
imp 7536 89
imp 7537 1767
imp 3556 7538
imp 1712 7539
imp 7525 7540
imp 3521 7541
all 7542
all 7543
all 7544
all 7545
all 7546
all 7547
imp 7514 7548
imp 6701 7549
imp 1899 7550
imp 1953 7551
imp 7479 7552
all 7553
all 7554
imp 6057 6847
imp 6807 7556
imp 6796 7557
imp 2762 7558
all 7559
all 7560
all 7561
all 7562
all 7563
all 7564
all 7565
all 7566
+ 6860 1390
= 2774 7568
imp 7569 89
imp 2772 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 2768 7575
imp 7576 89
imp 2764 7577
imp 7578 89
= 2788 6703
imp 7580 89
imp 2772 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 2768 7586
imp 7587 89
imp 2786 7588
imp 7589 89
imp 5985 6847
imp 7590 7591
imp 7579 7592
imp 2762 7593
all 7594
all 7595
all 7596
all 7597
all 7598
all 7599
all 7600
all 7601
= 1457 1639
imp 7603 89
imp 1455 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
imp 1451 7609
imp 7610 89
imp 1447 7611
imp 7612 89
+ 3451 902
= 280 7614
imp 7615 89
imp 278 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 274 7621
imp 7622 89
imp 270 7623
imp 7624 89
imp 7625 1767
imp 3556 7626
imp 1712 7627
imp 7613 7628
imp 3521 7629
all 7630
all 7631
all 7632
all 7633
all 7634
all 7635
imp 7602 7636
imp 7567 7637
imp 1899 7638
imp 1953 7639
imp 2008 7640
all 7641
all 7642
all 7643
= 2788 5886
imp 7645 89
imp 2772 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 2768 7651
imp 7652 89
imp 2786 7653
imp 7654 89
= 2803 3403
imp 7656 89
imp 2772 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 2768 7662
imp 7663 89
imp 2801 7664
imp 7665 89
imp 7666 6972
imp 7655 7667
imp 6932 7668
imp 2762 7669
all 7670
all 7671
all 7672
all 7673
all 7674
all 7675
all 7676
all 7677
+ 6985 1390
= 2774 7679
imp 7680 89
imp 2772 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 2768 7686
imp 7687 89
imp 2764 7688
imp 7689 89
= 2788 6861
imp 7691 89
imp 2772 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
imp 2768 7697
imp 7698 89
imp 2786 7699
imp 7700 89
imp 7701 6973
imp 7690 7702
imp 2762 7703
all 7704
all 7705
all 7706
all 7707
all 7708
all 7709
all 7710
all 7711
+ 4458 902
= 280 7713
imp 7714 89
imp 278 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 274 7720
imp 7721 89
imp 270 7722
imp 7723 89
imp 7724 1767
imp 3556 7725
imp 1712 7726
imp 3532 7727
imp 3521 7728
all 7729
all 7730
all 7731
all 7732
all 7733
all 7734
imp 7712 7735
imp 7678 7736
imp 1899 7737
imp 1953 7738
imp 2008 7739
all 7740
all 7741
all 7742
all 7743
= 2774 6064
imp 7745 89
imp 2772 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 2768 7751
imp 7752 89
imp 2764 7753
imp 7754 89
= 2788 5992
imp 7756 89
imp 2772 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
imp 2768 7762
imp 7763 89
imp 2786 7764
imp 7765 89
imp 3396 7075
imp 7766 7767
imp 7755 7768
imp 2762 7769
all 7770
all 7771
all 7772
all 7773
all 7774
all 7775
all 7776
all 7777
* 450 6064
+ 7779 1390
= 2774 7780
imp 7781 89
imp 2772 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
imp 2768 7787
imp 7788 89
imp 2764 7789
imp 7790 89
= 2788 6986
imp 7792 89
imp 2772 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 2768 7798
imp 7799 89
imp 2786 7800
imp 7801 89
imp 7802 7076
imp 7791 7803
imp 2762 7804
all 7805
all 7806
all 7807
all 7808
all 7809
all 7810
all 7811
all 7812
imp 7813 3580
imp 7778 7814
imp 1899 7815
imp 1953 7816
imp 2008 7817
all 7818
all 7819
all 7820
all 7821
all 7822
= 2774 6814
imp 7824 89
imp 2772 7825
imp 7826 89
imp 7827 89
all 7828
imp 7829 89
imp 2768 7830
imp 7831 89
imp 2764 7832
imp 7833 89
imp 2540 6945
imp 2635 7835
imp 2860 7836
imp 7837 89
imp 7141 7838
imp 7839 89
imp 7840 89
imp 7138 7841
imp 7842 89
imp 7843 89
imp 7134 7844
imp 7845 89
imp 7846 89
imp 7128 7847
imp 7848 89
imp 7849 89
imp 7125 7850
imp 7851 89
imp 2851 7852
imp 2839 7853
imp 2827 7854
imp 3396 7855
imp 3385 7856
imp 7834 7857
imp 2762 7858
all 7859
all 7860
all 7861
all 7862
all 7863
all 7864
all 7865
all 7866
* 450 6814
+ 7868 1390
= 2774 7869
imp 7870 89
imp 2772 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
imp 2768 7876
imp 7877 89
imp 2764 7878
imp 7879 89
imp 2814 7855
imp 3474 7881
imp 7880 7882
imp 2762 7883
all 7884
all 7885
all 7886
all 7887
all 7888
all 7889
all 7890
all 7891
imp 7892 3580
imp 7867 7893
imp 1899 7894
imp 1953 7895
imp 2008 7896
all 7897
all 7898
all 7899
all 7900
all 7901
all 7902
* 7042 17
= 1 7904
imp 1446 7905
imp 2540 7044
imp 2635 7907
imp 2860 7908
imp 2540 7048
imp 2635 7910
imp 2860 7911
imp 7912 89
imp 7909 7913
imp 7914 89
imp 7915 89
imp 7218 7916
imp 7917 89
imp 7918 89
imp 7214 7919
imp 7920 89
imp 7921 89
imp 7906 7922
imp 7923 89
imp 7924 89
imp 7208 7925
imp 7926 89
imp 2851 7927
imp 2839 7928
imp 2827 7929
imp 3396 7930
imp 3385 7931
imp 3374 7932
imp 2762 7933
all 7934
all 7935
all 7936
all 7937
all 7938
all 7939
all 7940
all 7941
imp 2814 7930
imp 3474 7943
imp 3463 7944
imp 2762 7945
all 7946
all 7947
all 7948
all 7949
all 7950
all 7951
all 7952
all 7953
imp 7954 3580
imp 7942 7955
imp 1899 7956
imp 1953 7957
imp 2008 7958
all 7959
all 7960
all 7961
all 7962
all 7963
all 7964
all 7965
* 7209 5
= 1 7967
imp 1445 7968
* 7129 17
= 1 7970
imp 1446 7971
imp 2642 7210
imp 268 7973
imp 2635 7974
imp 2860 7975
imp 2540 7131
imp 2635 7977
imp 2860 7978
imp 7979 3421
imp 7980 89
imp 7981 89
imp 7976 7982
imp 7983 89
imp 7984 89
imp 7283 7985
imp 7986 89
imp 7987 89
imp 7972 7988
imp 7989 89
imp 7990 89
imp 7969 7991
imp 7992 89
imp 2851 7993
imp 2839 7994
imp 2827 7995
imp 3396 7996
imp 3385 7997
imp 3374 7998
imp 2762 7999
all 8000
all 8001
all 8002
all 8003
all 8004
all 8005
all 8006
all 8007
imp 2814 7996
imp 3474 8009
imp 3463 8010
imp 2762 8011
all 8012
all 8013
all 8014
all 8015
all 8016
all 8017
all 8018
all 8019
imp 8020 3580
imp 8008 8021
imp 1899 8022
imp 1953 8023
imp 2008 8024
all 8025
all 8026
all 8027
all 8028
all 8029
all 8030
all 8031
all 8032
* 7278 5
= 1 8034
imp 1445 8035
v n29
= 1 8037
imp 269 8038
imp 268 8039
imp 2635 8040
imp 2860 8041
imp 2642 7279
imp 268 8043
imp 2635 8044
imp 2860 8045
imp 8046 3424
imp 8047 89
imp 8048 89
imp 8042 8049
imp 8050 89
imp 8051 89
imp 3402 8052
imp 8053 89
imp 8054 89
imp 8036 8055
imp 8056 89
imp 2851 8057
imp 2839 8058
imp 2827 8059
imp 3396 8060
imp 3385 8061
imp 3374 8062
imp 2762 8063
all 8064
all 8065
all 8066
all 8067
all 8068
all 8069
all 8070
all 8071
imp 2814 8060
imp 3474 8073
imp 3463 8074
imp 2762 8075
all 8076
all 8077
all 8078
all 8079
all 8080
all 8081
all 8082
all 8083
imp 8084 3580
imp 8072 8085
imp 1899 8086
imp 1953 8087
imp 2008 8088
all 8089
all 8090
all 8091
all 8092
all 8093
all 8094
all 8095
all 8096
all 8097
v n30
= 1 8099
imp 269 8100
imp 268 8101
imp 2635 8102
imp 2860 8103
imp 8104 3427
imp 8105 89
imp 8106 89
imp 3402 8107
imp 8108 89
imp 8109 89
imp 3399 8110
imp 8111 89
imp 2851 8112
imp 2839 8113
imp 2827 8114
imp 3396 8115
imp 3385 8116
imp 3374 8117
imp 2762 8118
all 8119
all 8120
all 8121
all 8122
all 8123
all 8124
all 8125
all 8126
imp 2814 8115
imp 3474 8128
imp 3463 8129
imp 2762 8130
all 8131
all 8132
all 8133
all 8134
all 8135
all 8136
all 8137
all 8138
imp 8139 3580
imp 8127 8140
imp 1899 8141
imp 1953 8142
imp 2008 8143
all 8144
all 8145
all 8146
all 8147
all 8148
all 8149
all 8150
all 8151
all 8152
all 8153
spec 3596 1469 3726
spec 8154 1416 8155
spec 8098 935 8156
spec 8033 902 8157
spec 7966 757 8158
spec 7903 750 8159
spec 7823 359 8160
spec 7744 127 8161
spec 7644 112 8162
spec 7555 17 8163
spec 7474 5 8164
spec 7406 1 8165
mp 2008 8166 3726
mp 1953 8167 3726
mp 1899 8168 3726
mp 3450 8169 3726
mp 3486 8170 3726
intro 8171
gen 8172
mp 6404 7356 8173
mp 6378 6402 8174
intro 8175
intro 8176
intro 8177
intro 8178
intro 8179
intro 8180
intro 8181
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
gen 8192
mp 3617 6367 8193
intro 8194
= 380 1419
imp 8196 89
all 8197
imp 8198 89
+ 1424 112
= 17 8200
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
imp 8199 8205
imp 8206 89
imp 8207 89
imp 1413 8208
imp 8209 89
imp 8210 89
imp 466 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
all 8220
imp 2431 89
all 8222
imp 8223 89
spec 1047 450 3726
spec 8224 750 8225
= 254 2856
imp 8227 89
imp 253 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
imp 301 8233
imp 8234 89
imp 297 8235
imp 8236 89
imp 8237 89
all 8238
= 254 2852
imp 8240 89
imp 253 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
imp 301 8246
imp 8247 89
imp 297 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
spec 309 2789 3726
spec 8253 1 8254
= 1070 2856
imp 8256 89
imp 278 8257
imp 8258 89
imp 8259 89
all 8260
imp 8261 89
imp 274 8262
imp 8263 89
imp 1069 8264
imp 8265 89
imp 8266 89
all 8267
spec 8253 5 8254
= 750 112
imp 1328 191
= 396 2856
imp 8272 89
imp 394 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 610 8278
imp 8279 89
imp 8271 8280
imp 8281 89
imp 8282 89
all 8283
spec 8253 17 8254
= 757 127
imp 2851 89
all 8287
imp 269 2569
= 337 359
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
imp 336 8294
imp 8295 89
imp 301 8296
imp 8297 89
imp 8289 8298
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
spec 352 17 3726
spec 8303 450 8304
= 902 359
= 935 750
= 1416 757
= 1469 1
= 2738 5672
imp 8310 89
all 8311
imp 8312 89
+ 5677 935
= 17 8314
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
imp 8313 8319
imp 8320 89
imp 8321 89
imp 5668 8322
imp 8323 89
imp 8324 89
imp 466 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
= 757 902
imp 1689 8334
= 1415 450
imp 8336 89
all 8337
imp 8338 89
+ 1700 902
= 8340 935
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
imp 8339 8345
imp 8346 89
imp 1695 8347
imp 8348 89
imp 8335 8349
imp 8350 89
= 5274 7480
imp 8352 89
imp 5244 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
imp 5240 8358
imp 8359 89
imp 5272 8360
imp 8361 89
= 169 5936
imp 8363 89
all 8364
imp 8365 89
imp 8366 1410
all 8367
all 8368
s 5670
* 8370 5
s 8371
= 5207 8372
imp 8373 89
all 8374
imp 8375 89
* 1 8372
+ 8377 1390
= 17 8378
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
imp 8376 8383
imp 8384 89
imp 8385 89
imp 8369 8386
imp 8387 89
imp 8388 89
imp 466 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
s 3403
= 169 8398
imp 8399 89
all 8400
imp 8401 89
imp 8402 1410
all 8403
all 8404
s 5802
* 8406 5
s 8407
= 5367 8408
imp 8409 89
all 8410
imp 8411 89
* 1 8408
+ 8413 1648
= 17 8414
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
imp 8412 8419
imp 8420 89
imp 8421 89
imp 8405 8422
imp 8423 89
imp 8424 89
imp 466 8425
imp 8426 89
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
all 8431
imp 8432 89
+ 6860 2856
= 5434 8434
imp 8435 89
imp 5404 8436
imp 8437 89
imp 8438 89
all 8439
imp 8440 89
imp 5400 8441
imp 8442 89
imp 5432 8443
imp 8444 89
= 902 935
imp 1689 8446
= 2738 450
imp 8448 89
all 8449
imp 8450 89
+ 1700 935
= 8452 1416
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
imp 8451 8457
imp 8458 89
imp 1695 8459
imp 8460 89
imp 8447 8461
imp 8462 89
= 5020 5804
imp 8464 89
all 8465
imp 8466 89
+ 5809 1416
= 17 8468
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
imp 8467 8473
imp 8474 89
imp 8475 89
imp 5800 8476
imp 8477 89
imp 8478 89
imp 466 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 4970 1446
* 902 359
+ 8489 1
= 8490 5886
imp 8491 89
imp 4979 8492
imp 8493 89
imp 8494 89
all 8495
imp 8496 89
imp 4975 8497
imp 8498 89
imp 8488 8499
imp 8500 89
imp 1689 2569
= 1754 359
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
imp 1753 8507
imp 8508 89
imp 1695 8509
imp 8510 89
imp 8502 8511
imp 8512 89
= 902 1
imp 8513 8514
imp 8501 8515
imp 8487 8516
imp 8463 8517
imp 8445 8518
imp 8433 8519
s 5886
= 169 8521
imp 8522 89
all 8523
imp 8524 89
imp 8525 1410
all 8526
all 8527
s 5936
* 8529 5
s 8530
= 5521 8531
imp 8532 89
all 8533
imp 8534 89
* 1 8531
+ 8536 2789
= 17 8537
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
imp 8535 8542
imp 8543 89
imp 8544 89
imp 8528 8545
imp 8546 89
imp 8547 89
imp 466 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
imp 5550 2961
* 1390 1469
+ 8558 1
+ 6985 2852
= 8559 8560
imp 8561 89
imp 5559 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
imp 5555 8567
imp 8568 89
imp 8557 8569
imp 8570 89
= 935 1416
imp 1689 8572
= 5020 450
imp 8574 89
all 8575
imp 8576 89
+ 1700 1416
= 8578 1469
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
imp 8577 8583
imp 8584 89
imp 1695 8585
imp 8586 89
imp 8573 8587
imp 8588 89
= 5052 5938
imp 8590 89
all 8591
imp 8592 89
+ 5943 1469
= 17 8594
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
imp 8593 8599
imp 8600 89
imp 8601 89
imp 5935 8602
imp 8603 89
imp 8604 89
imp 466 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
imp 2593 269
* 935 17
+ 8615 1
= 8616 5992
imp 8617 89
imp 5089 8618
imp 8619 89
imp 8620 89
all 8621
imp 8622 89
imp 5085 8623
imp 8624 89
imp 8614 8625
imp 8626 89
= 935 1
imp 1765 8628
imp 8627 8629
imp 8613 8630
imp 8589 8631
imp 8571 8632
imp 8556 8633
all 8634
s 5992
= 169 8636
imp 8637 89
all 8638
imp 8639 89
imp 8640 1410
all 8641
all 8642
s 8398
* 8644 5
s 8645
= 5669 8646
imp 8647 89
all 8648
imp 8649 89
* 1 8646
+ 8651 1639
= 17 8652
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 8650 8657
imp 8658 89
imp 8659 89
imp 8643 8660
imp 8661 89
imp 8662 89
imp 466 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 5698 5550
* 1648 1390
+ 8673 1
+ 7779 2861
= 8674 8675
imp 8676 89
imp 5707 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 5703 8682
imp 8683 89
imp 8672 8684
imp 8685 89
= 1416 1469
imp 1689 8687
= 5052 450
imp 8689 89
all 8690
imp 8691 89
+ 1700 1469
= 8693 1390
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
imp 8692 8698
imp 8699 89
imp 1695 8700
imp 8701 89
imp 8688 8702
imp 8703 89
= 169 5992
imp 8705 89
all 8706
imp 8707 89
imp 8708 1410
all 8709
all 8710
* 8398 5
s 8712
= 1589 8713
imp 8714 89
all 8715
imp 8716 89
* 1 8713
+ 8718 359
= 17 8719
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
imp 8717 8724
imp 8725 89
imp 8726 89
imp 8711 8727
imp 8728 89
imp 8729 89
imp 466 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
= 280 6064
imp 8739 89
imp 278 8740
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
imp 274 8745
imp 8746 89
imp 270 8747
imp 8748 89
= 1416 1
imp 1765 8750
imp 8749 8751
imp 8738 8752
imp 8704 8753
imp 8686 8754
imp 8671 8755
all 8756
all 8757
s 6064
= 169 8759
imp 8760 89
all 8761
imp 8762 89
imp 8763 1410
all 8764
all 8765
s 8521
* 8767 5
s 8768
= 5801 8769
imp 8770 89
all 8771
imp 8772 89
* 1 8769
+ 8774 2856
= 17 8775
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
imp 8773 8780
imp 8781 89
imp 8782 89
imp 8766 8783
imp 8784 89
imp 8785 89
imp 466 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 5830 5698
* 2789 1648
+ 8796 1
+ 7868 3403
= 8797 8798
imp 8799 89
imp 5839 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
imp 5835 8805
imp 8806 89
imp 8795 8807
imp 8808 89
= 112 1390
imp 1689 8810
= 1701 1648
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
imp 1699 8816
imp 8817 89
imp 1695 8818
imp 8819 89
imp 8811 8820
imp 8821 89
= 169 6064
imp 8823 89
all 8824
imp 8825 89
imp 8826 1410
all 8827
all 8828
* 8521 5
s 8830
= 1589 8831
imp 8832 89
all 8833
imp 8834 89
* 1 8831
+ 8836 359
= 17 8837
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
imp 8835 8842
imp 8843 89
imp 8844 89
imp 8829 8845
imp 8846 89
imp 8847 89
imp 466 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
imp 8853 89
all 8854
imp 8855 89
= 280 6814
imp 8857 89
imp 278 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
imp 274 8863
imp 8864 89
imp 270 8865
imp 8866 89
imp 8867 1767
imp 8856 8868
imp 8822 8869
imp 8809 8870
imp 8794 8871
all 8872
all 8873
all 8874
s 6814
= 169 8876
imp 8877 89
all 8878
imp 8879 89
imp 8880 1410
all 8881
all 8882
+ 5802 1
s 8636
* 8885 5
s 8886
= 8884 8887
imp 8888 89
all 8889
imp 8890 89
* 1 8887
+ 8892 2852
= 17 8893
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
imp 8891 8898
imp 8899 89
imp 8900 89
imp 8883 8901
imp 8902 89
imp 8903 89
imp 466 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 6739 1446
= 219 1639
imp 8914 89
all 8915
imp 8916 89
= 7 2856
imp 8918 89
all 8919
imp 8920 89
* 1639 359
+ 8922 1
* 450 6939
+ 8924 5886
= 8923 8925
imp 8926 89
imp 8921 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
imp 8917 8932
imp 8933 89
imp 8913 8934
imp 8935 89
= 169 6814
imp 8937 89
all 8938
imp 8939 89
imp 8940 1410
all 8941
all 8942
* 8636 5
s 8944
= 1589 8945
imp 8946 89
all 8947
imp 8948 89
* 1 8945
+ 8950 359
= 17 8951
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
imp 8949 8956
imp 8957 89
imp 8958 89
imp 8943 8959
imp 8960 89
imp 8961 89
imp 466 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
= 280 6939
imp 8971 89
imp 278 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
imp 274 8977
imp 8978 89
imp 270 8979
imp 8980 89
imp 8981 1767
imp 8970 8982
imp 1712 8983
imp 8936 8984
imp 8912 8985
all 8986
all 8987
all 8988
all 8989
s 6939
= 169 8991
imp 8992 89
all 8993
imp 8994 89
imp 8995 1410
all 8996
all 8997
s 8759
* 8999 5
s 9000
= 1415 9001
imp 9002 89
all 9003
imp 9004 89
* 1 9001
+ 9006 902
= 17 9007
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
imp 9005 9012
imp 9013 89
imp 9014 89
imp 8998 9015
imp 9016 89
imp 9017 89
imp 466 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
* 450 7042
+ 9027 5992
= 1457 9028
imp 9029 89
imp 1455 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 1451 9035
imp 9036 89
imp 1447 9037
imp 9038 89
= 169 6939
imp 9040 89
all 9041
imp 9042 89
imp 9043 1410
all 9044
all 9045
* 8759 5
s 9047
= 1589 9048
imp 9049 89
all 9050
imp 9051 89
* 1 9048
+ 9053 359
= 17 9054
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
imp 9052 9059
imp 9060 89
imp 9061 89
imp 9046 9062
imp 9063 89
imp 9064 89
imp 466 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
= 280 7042
imp 9074 89
imp 278 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
imp 274 9080
imp 9081 89
imp 270 9082
imp 9083 89
imp 9084 1767
imp 9073 9085
imp 1712 9086
imp 9039 9087
imp 9026 9088
all 9089
all 9090
all 9091
all 9092
all 9093
+ 1639 1
= 9095 51
imp 9096 89
all 9097
imp 9098 89
+ 2856 1
= 9100 51
imp 9101 89
all 9102
imp 9103 89
s 7042
= 169 9105
imp 9106 89
all 9107
imp 9108 89
imp 9109 1410
all 9110
all 9111
s 8876
* 9113 5
s 9114
= 1415 9115
imp 9116 89
all 9117
imp 9118 89
* 1 9115
+ 9120 902
= 17 9121
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
imp 9119 9126
imp 9127 89
imp 9128 89
imp 9112 9129
imp 9130 89
imp 9131 89
imp 466 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
all 9138
imp 9139 89
+ 3291 6064
= 1457 9141
imp 9142 89
imp 1455 9143
imp 9144 89
imp 9145 89
all 9146
imp 9147 89
imp 1451 9148
imp 9149 89
imp 1447 9150
imp 9151 89
= 169 7042
imp 9153 89
all 9154
imp 9155 89
imp 9156 1410
all 9157
all 9158
* 8876 5
s 9160
= 1589 9161
imp 9162 89
all 9163
imp 9164 89
* 1 9161
+ 9166 359
= 17 9167
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
imp 9165 9172
imp 9173 89
imp 9174 89
imp 9159 9175
imp 9176 89
imp 9177 89
imp 466 9178
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
imp 9186 3349
imp 1712 9187
imp 9152 9188
imp 9140 9189
all 9190
all 9191
all 9192
all 9193
all 9194
all 9195
imp 9104 9196
s 7129
= 169 9198
imp 9199 89
all 9200
imp 9201 89
imp 9202 1410
all 9203
all 9204
s 8991
* 9206 5
s 9207
= 1415 9208
imp 9209 89
all 9210
imp 9211 89
* 1 9208
+ 9213 902
= 17 9214
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
imp 9212 9219
imp 9220 89
imp 9221 89
imp 9205 9222
imp 9223 89
imp 9224 89
imp 466 9225
imp 9226 89
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
all 9231
imp 9232 89
= 169 7129
imp 9234 89
all 9235
imp 9236 89
imp 9237 1410
all 9238
all 9239
* 8991 5
s 9241
= 1589 9242
imp 9243 89
all 9244
imp 9245 89
* 1 9242
+ 9247 359
= 17 9248
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
imp 9246 9253
imp 9254 89
imp 9255 89
imp 9240 9256
imp 9257 89
imp 9258 89
imp 466 9259
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
all 9265
imp 9266 89
imp 9267 3349
imp 1712 9268
imp 3303 9269
imp 9233 9270
all 9271
all 9272
all 9273
all 9274
all 9275
all 9276
imp 1899 9277
all 9278
spec 3362 1648 3726
spec 9279 2789 9280
spec 9197 2861 9281
mp 9099 9282 3726
spec 9094 935 9283
spec 8990 902 9284
spec 8875 757 9285
spec 8758 750 9286
spec 8635 112 9287
spec 8520 1 9288
mp 8397 9289 3726
mp 8362 9290 3726
mp 8351 9291 3726
mp 8333 9292 3726
mp 7666 9293 3726
mp 2851 9294 3726
refl 757
law 9296
subst 2637 757 1 9295 9297
= 1416 6933
imp 1445 9299
= 1416 6936
imp 1446 9301
= 1416 6939
imp 269 9303
imp 268 9304
imp 2635 9305
imp 2860 9306
= 1416 6814
imp 2642 9308
imp 268 9309
imp 2635 9310
imp 2860 9311
= 1416 6064
imp 269 9313
imp 2540 9314
imp 2635 9315
imp 2860 9316
= 1416 5992
imp 2642 9318
imp 2540 9319
imp 2635 9320
imp 2860 9321
imp 9322 89
imp 9317 9323
imp 9324 89
imp 9325 89
imp 9312 9326
imp 9327 89
imp 9328 89
imp 9307 9329
imp 9330 89
imp 9331 89
imp 9302 9332
imp 9333 89
imp 9334 89
imp 9300 9335
imp 9336 89
= 1469 7126
imp 2763 9338
* 6814 112
= 1469 9340
imp 1445 9341
= 1469 7042
imp 268 9343
imp 1328 9344
imp 2860 9345
imp 5477 9346
= 1469 6939
imp 2540 9348
imp 1328 9349
imp 2860 9350
imp 5477 9351
= 1469 6814
imp 268 9353
imp 2544 9354
imp 2860 9355
imp 5477 9356
= 1469 6064
imp 2540 9358
imp 2544 9359
imp 2860 9360
imp 5477 9361
imp 9362 89
imp 9357 9363
imp 9364 89
imp 9365 89
imp 9352 9366
imp 9367 89
imp 9368 89
imp 9347 9369
imp 9370 89
imp 9371 89
imp 9342 9372
imp 9373 89
imp 9374 89
imp 9339 9375
imp 9376 89
imp 2763 7127
= 1 9340
imp 1445 9379
imp 268 7043
imp 1328 9381
imp 2860 9382
imp 5477 9383
imp 2540 6940
imp 1328 9385
imp 2860 9386
imp 5477 9387
imp 268 6815
imp 2544 9389
imp 2860 9390
imp 5477 9391
imp 2540 6065
imp 2544 9393
imp 2860 9394
imp 5477 9395
imp 9396 89
imp 9392 9397
imp 9398 89
imp 9399 89
imp 9388 9400
imp 9401 89
imp 9402 89
imp 9384 9403
imp 9404 89
imp 9405 89
imp 9380 9406
imp 9407 89
imp 9408 89
imp 9378 9409
imp 9410 89
imp 9411 8309
imp 9377 9412
imp 1953 9413
imp 2008 9414
* 7042 112
= 5 9416
imp 4970 9417
* 6939 127
= 5 9419
imp 2763 9420
= 5 7129
imp 1328 9422
imp 1446 9423
imp 5477 9424
imp 5628 9425
= 5 7042
imp 2544 9427
imp 1446 9428
imp 5477 9429
imp 5628 9430
= 5 6939
imp 1328 9432
imp 5328 9433
imp 5477 9434
imp 5628 9435
= 5 6814
imp 2544 9437
imp 5328 9438
imp 5477 9439
imp 5628 9440
imp 9441 89
imp 9436 9442
imp 9443 89
imp 9444 89
imp 9431 9445
imp 9446 89
imp 9447 89
imp 9426 9448
imp 9449 89
imp 9450 89
imp 9421 9451
imp 9452 89
imp 9453 89
imp 9418 9454
imp 9455 89
= 1 9416
imp 4970 9457
= 1 9419
imp 2763 9459
imp 1328 7130
imp 1446 9461
imp 5477 9462
imp 5628 9463
imp 2544 7043
imp 1446 9465
imp 5477 9466
imp 5628 9467
imp 1328 6940
imp 5328 9469
imp 5477 9470
imp 5628 9471
imp 2544 6815
imp 5328 9473
imp 5477 9474
imp 5628 9475
imp 9476 89
imp 9472 9477
imp 9478 89
imp 9479 89
imp 9468 9480
imp 9481 89
imp 9482 89
imp 9464 9483
imp 9484 89
imp 9485 89
imp 9460 9486
imp 9487 89
imp 9488 89
imp 9458 9489
imp 9490 89
imp 9491 104
imp 9456 9492
imp 2008 9493
imp 2248 9494
all 9495
= 5 7970
imp 2593 9497
* 7042 359
= 5 9499
imp 4970 9500
= 5 7209
imp 268 9502
imp 1445 9503
imp 5628 9504
imp 5763 9505
imp 2540 9422
imp 1445 9507
imp 5628 9508
imp 5763 9509
= 359 51
imp 268 9427
imp 9511 9512
imp 5628 9513
imp 5763 9514
imp 2540 9432
imp 9511 9516
imp 5628 9517
imp 5763 9518
imp 9519 89
imp 9515 9520
imp 9521 89
imp 9522 89
imp 9510 9523
imp 9524 89
imp 9525 89
imp 9506 9526
imp 9527 89
imp 9528 89
imp 9501 9529
imp 9530 89
imp 9531 89
imp 9498 9532
imp 9533 89
imp 2593 7971
= 1 9499
imp 4970 9536
imp 268 7210
imp 1445 9538
imp 5628 9539
imp 5763 9540
imp 2540 7130
imp 1445 9542
imp 5628 9543
imp 5763 9544
imp 9511 9381
imp 5628 9546
imp 5763 9547
imp 9511 9385
imp 5628 9549
imp 5763 9550
imp 9551 89
imp 9548 9552
imp 9553 89
imp 9554 89
imp 9545 9555
imp 9556 89
imp 9557 89
imp 9541 9558
imp 9559 89
imp 9560 89
imp 9537 9561
imp 9562 89
imp 9563 89
imp 9535 9564
imp 9565 89
imp 9566 104
imp 9534 9567
imp 1953 9568
imp 7411 9569
all 9570
all 9571
* 7209 17
= 5 9573
imp 5235 9574
* 7129 112
= 5 9576
imp 2593 9577
imp 5235 89
= 5 7278
imp 268 9580
imp 1328 9581
imp 5763 9582
imp 9579 9583
imp 2540 9502
imp 1328 9585
imp 5763 9586
imp 9579 9587
imp 268 9422
imp 2544 9589
imp 5763 9590
imp 9579 9591
imp 2540 9427
imp 2544 9593
imp 5763 9594
imp 9579 9595
imp 9596 89
imp 9592 9597
imp 9598 89
imp 9599 89
imp 9588 9600
imp 9601 89
imp 9602 89
imp 9584 9603
imp 9604 89
imp 9605 89
imp 9578 9606
imp 9607 89
imp 9608 89
imp 9575 9609
imp 9610 89
= 1 9573
imp 5235 9612
= 1 9576
imp 2593 9614
imp 268 7279
imp 1328 9616
imp 5763 9617
imp 9579 9618
imp 2540 7210
imp 1328 9620
imp 5763 9621
imp 9579 9622
imp 268 7130
imp 2544 9624
imp 5763 9625
imp 9579 9626
imp 2540 7043
imp 2544 9628
imp 5763 9629
imp 9579 9630
imp 9631 89
imp 9627 9632
imp 9633 89
imp 9634 89
imp 9623 9635
imp 9636 89
imp 9637 89
imp 9619 9638
imp 9639 89
imp 9640 89
imp 9615 9641
imp 9642 89
imp 9643 89
imp 9613 9644
imp 9645 89
imp 9646 104
imp 9611 9647
imp 1953 9648
imp 2008 9649
all 9650
all 9651
all 9652
* 7278 17
= 5 9654
imp 2961 9655
* 7209 112
= 5 9657
imp 1446 9658
imp 2961 89
= 5 8037
imp 268 9661
imp 1328 9662
imp 2635 9663
imp 9660 9664
imp 2540 9580
imp 1328 9666
imp 2635 9667
imp 9660 9668
imp 2544 9503
imp 2635 9670
imp 9660 9671
imp 2544 9507
imp 2635 9673
imp 9660 9674
imp 9675 89
imp 9672 9676
imp 9677 89
imp 9678 89
imp 9669 9679
imp 9680 89
imp 9681 89
imp 9665 9682
imp 9683 89
imp 9684 89
imp 9659 9685
imp 9686 89
imp 9687 89
imp 9656 9688
imp 9689 89
= 1 9654
imp 2961 9691
= 1 9657
imp 1446 9693
imp 268 8038
imp 1328 9695
imp 2635 9696
imp 9660 9697
imp 2540 7279
imp 1328 9699
imp 2635 9700
imp 9660 9701
imp 2544 9538
imp 2635 9703
imp 9660 9704
imp 2544 9542
imp 2635 9706
imp 9660 9707
imp 9708 89
imp 9705 9709
imp 9710 89
imp 9711 89
imp 9702 9712
imp 9713 89
imp 9714 89
imp 9698 9715
imp 9716 89
imp 9717 89
imp 9694 9718
imp 9719 89
imp 9720 89
imp 9692 9721
imp 9722 89
imp 9723 104
imp 9690 9724
imp 1953 9725
imp 2008 9726
all 9727
all 9728
all 9729
all 9730
* 8037 17
= 5 9732
imp 1445 9733
* 7278 112
= 5 9735
imp 1446 9736
= 5 8099
imp 268 9738
imp 1328 9739
imp 2635 9740
imp 2860 9741
imp 2540 9661
imp 1328 9743
imp 2635 9744
imp 2860 9745
imp 2544 9581
imp 2635 9747
imp 2860 9748
imp 2544 9585
imp 2635 9750
imp 2860 9751
imp 9752 89
imp 9749 9753
imp 9754 89
imp 9755 89
imp 9746 9756
imp 9757 89
imp 9758 89
imp 9742 9759
imp 9760 89
imp 9761 89
imp 9737 9762
imp 9763 89
imp 9764 89
imp 9734 9765
imp 9766 89
= 1 9732
imp 1445 9768
= 1 9735
imp 1446 9770
imp 268 8100
imp 1328 9772
imp 2635 9773
imp 2860 9774
imp 2540 8038
imp 1328 9776
imp 2635 9777
imp 2860 9778
imp 2544 9616
imp 2635 9780
imp 2860 9781
imp 2544 9620
imp 2635 9783
imp 2860 9784
imp 9785 89
imp 9782 9786
imp 9787 89
imp 9788 89
imp 9779 9789
imp 9790 89
imp 9791 89
imp 9775 9792
imp 9793 89
imp 9794 89
imp 9771 9795
imp 9796 89
imp 9797 89
imp 9769 9798
imp 9799 89
imp 9800 104
imp 9767 9801
imp 1953 9802
imp 2008 9803
all 9804
all 9805
all 9806
all 9807
all 9808
* 8099 17
= 5 9810
imp 1445 9811
* 8037 112
= 5 9813
imp 1446 9814
v n31
= 5 9816
imp 268 9817
imp 1328 9818
imp 2635 9819
imp 2860 9820
imp 2540 9738
imp 1328 9822
imp 2635 9823
imp 2860 9824
imp 2544 9662
imp 2635 9826
imp 2860 9827
imp 9828 3105
imp 9829 89
imp 9830 89
imp 9825 9831
imp 9832 89
imp 9833 89
imp 9821 9834
imp 9835 89
imp 9836 89
imp 9815 9837
imp 9838 89
imp 9839 89
imp 9812 9840
imp 9841 89
= 1 9810
imp 1445 9843
= 1 9813
imp 1446 9845
= 1 9816
imp 268 9847
imp 1328 9848
imp 2635 9849
imp 2860 9850
imp 2540 8100
imp 1328 9852
imp 2635 9853
imp 2860 9854
imp 2544 9695
imp 2635 9856
imp 2860 9857
imp 9858 3138
imp 9859 89
imp 9860 89
imp 9855 9861
imp 9862 89
imp 9863 89
imp 9851 9864
imp 9865 89
imp 9866 89
imp 9846 9867
imp 9868 89
imp 9869 89
imp 9844 9870
imp 9871 89
imp 9872 104
imp 9842 9873
imp 1953 9874
imp 2008 9875
all 9876
all 9877
all 9878
all 9879
all 9880
all 9881
* 9816 17
= 5 9883
imp 1445 9884
v n32
= 5 9886
imp 268 9887
imp 1328 9888
imp 2635 9889
imp 2860 9890
imp 2540 9817
imp 1328 9892
imp 2635 9893
imp 2860 9894
imp 9895 3108
imp 9896 89
imp 9897 89
imp 9891 9898
imp 9899 89
imp 9900 89
imp 3088 9901
imp 9902 89
imp 9903 89
imp 9885 9904
imp 9905 89
= 1 9883
imp 1445 9907
= 1 9886
imp 268 9909
imp 1328 9910
imp 2635 9911
imp 2860 9912
imp 2540 9847
imp 1328 9914
imp 2635 9915
imp 2860 9916
imp 9917 3141
imp 9918 89
imp 9919 89
imp 9913 9920
imp 9921 89
imp 9922 89
imp 3123 9923
imp 9924 89
imp 9925 89
imp 9908 9926
imp 9927 89
imp 9928 104
imp 9906 9929
imp 1953 9930
imp 2008 9931
all 9932
all 9933
all 9934
all 9935
all 9936
all 9937
all 9938
v n33
= 5 9940
imp 268 9941
imp 1328 9942
imp 2635 9943
imp 2860 9944
imp 9945 3111
imp 9946 89
imp 9947 89
imp 3088 9948
imp 9949 89
imp 9950 89
imp 3085 9951
imp 9952 89
= 1 9940
imp 268 9954
imp 1328 9955
imp 2635 9956
imp 2860 9957
imp 9958 3144
imp 9959 89
imp 9960 89
imp 3123 9961
imp 9962 89
imp 9963 89
imp 3121 9964
imp 9965 89
imp 9966 104
imp 9953 9967
imp 1953 9968
imp 2008 9969
all 9970
all 9971
all 9972
all 9973
all 9974
all 9975
all 9976
all 9977
spec 3165 6939 3726
spec 9978 6814 9979
spec 9939 6064 9980
spec 9882 5992 9981
spec 9809 359 9982
spec 9731 127 9983
spec 9653 17 9984
spec 9572 5 9985
spec 9496 1416 9986
spec 9415 1 9987
= 358 6
imp 9989 89
all 9990
imp 9991 89
imp 9992 848
spec 217 17 3726
spec 9993 51 9994
mp 2824 3726 3726
intro 9996
intro 9997
mp 2826 3726 9998
intro 9999
dne 10000
spec 229 51 3726
mp 1695 10001 10002
mp 2599 3726 3726
intro 10004
intro 10005
mp 2822 10003 10006
intro 10007
dne 10008
mp 2599 9995 10009
mp 1953 9988 10010
= 380 6
imp 10012 89
all 10013
imp 10014 89
imp 10015 121
spec 217 5 3726
spec 10016 51 10017
mp 2836 3726 3726
intro 10019
intro 10020
mp 2838 3726 10021
intro 10022
dne 10023
mp 1695 10024 10002
mp 2616 3726 3726
intro 10026
intro 10027
mp 2834 10025 10028
intro 10029
dne 10030
mp 2616 10018 10031
mp 1899 10011 10032
= 8674 2861
imp 10034 89
imp 5707 10035
imp 10036 89
imp 10037 89
all 10038
imp 10039 89
imp 5703 10040
imp 10041 89
imp 8672 10042
imp 10043 89
= 5723 8434
imp 10045 89
imp 5707 10046
imp 10047 89
imp 10048 89
all 10049
imp 10050 89
imp 5703 10051
imp 10052 89
imp 5721 10053
imp 10054 89
imp 5698 1445
* 1648 750
+ 10057 1
= 10058 8560
imp 10059 89
imp 5707 10060
imp 10061 89
imp 10062 89
all 10063
imp 10064 89
imp 5703 10065
imp 10066 89
imp 10056 10067
imp 10068 89
= 5669 8372
imp 10070 89
all 10071
imp 10072 89
+ 8377 1639
= 17 10074
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
imp 10073 10079
imp 10080 89
imp 10081 89
imp 8369 10082
imp 10083 89
imp 10084 89
imp 466 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
= 5801 8408
imp 10094 89
all 10095
imp 10096 89
+ 8413 2856
= 17 10098
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
imp 10097 10103
imp 10104 89
imp 10105 89
imp 8405 10106
imp 10107 89
imp 10108 89
imp 466 10109
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
all 10115
imp 10116 89
imp 5830 2763
* 2789 757
+ 10119 1
= 10120 8675
imp 10121 89
imp 5839 10122
imp 10123 89
imp 10124 89
all 10125
imp 10126 89
imp 5835 10127
imp 10128 89
imp 10118 10129
imp 10130 89
= 5841 8560
imp 10132 89
imp 5839 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
imp 5835 10138
imp 10139 89
imp 5831 10140
imp 10141 89
= 8797 3403
imp 10143 89
imp 5839 10144
imp 10145 89
imp 10146 89
all 10147
imp 10148 89
imp 5835 10149
imp 10150 89
imp 8795 10151
imp 10152 89
= 112 750
imp 1689 10154
= 1701 757
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
imp 1699 10160
imp 10161 89
imp 1695 10162
imp 10163 89
imp 10155 10164
imp 10165 89
imp 1689 3662
= 1754 1648
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
imp 1753 10172
imp 10173 89
imp 1695 10174
imp 10175 89
imp 10167 10176
imp 10177 89
imp 10178 9411
imp 2827 10179
imp 10166 10180
imp 10153 10181
imp 10142 10182
imp 10131 10183
imp 10117 10184
= 8884 8531
imp 10186 89
all 10187
imp 10188 89
+ 8536 2852
= 17 10190
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
imp 10189 10195
imp 10196 89
imp 10197 89
imp 8528 10198
imp 10199 89
imp 10200 89
imp 466 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
imp 6739 4970
* 1639 902
+ 10211 1
= 10212 8798
imp 10213 89
imp 8921 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 8917 10219
imp 10220 89
imp 10210 10221
imp 10222 89
imp 6739 2763
* 1639 757
+ 10225 1
= 10226 8675
imp 10227 89
imp 8921 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
imp 8917 10233
imp 10234 89
imp 10224 10235
imp 10236 89
imp 6739 5830
* 1639 2789
+ 10239 1
= 10240 5886
imp 10241 89
imp 8921 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
imp 8917 10247
imp 10248 89
imp 10238 10249
imp 10250 89
= 127 757
imp 1689 10252
= 5292 902
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
imp 5291 10258
imp 10259 89
imp 1695 10260
imp 10261 89
imp 10253 10262
imp 10263 89
imp 1689 2541
= 2617 757
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
imp 2616 10270
imp 10271 89
imp 1695 10272
imp 10273 89
imp 10265 10274
imp 10275 89
imp 1689 3657
= 1754 2789
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
imp 1753 10282
imp 10283 89
imp 1695 10284
imp 10285 89
imp 10277 10286
imp 10287 89
imp 4970 7124
imp 1446 7131
imp 5477 10290
imp 5628 10291
imp 1446 7135
imp 5477 10293
imp 5628 10294
imp 5328 6941
imp 5477 10296
imp 5628 10297
imp 5328 6945
imp 5477 10299
imp 5628 10300
imp 10301 89
imp 10298 10302
imp 10303 89
imp 10304 89
imp 10295 10305
imp 10306 89
imp 10307 89
imp 10292 10308
imp 10309 89
imp 10310 89
imp 9460 10311
imp 10312 89
imp 10313 89
imp 10289 10314
imp 10315 89
imp 10288 10316
imp 10276 10317
imp 10264 10318
imp 10251 10319
imp 10237 10320
imp 10223 10321
imp 10209 10322
all 10323
+ 5936 1
= 10325 8646
imp 10326 89
all 10327
imp 10328 89
+ 8651 2861
= 17 10330
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
imp 10329 10335
imp 10336 89
imp 10337 89
imp 8643 10338
imp 10339 89
imp 10340 89
imp 466 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
imp 10346 89
all 10347
imp 10348 89
imp 6897 2593
= 219 2856
imp 10351 89
all 10352
imp 10353 89
= 7 2852
imp 10355 89
all 10356
imp 10357 89
* 2856 935
+ 10359 1
= 10360 8925
imp 10361 89
imp 10358 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
imp 10354 10367
imp 10368 89
imp 10350 10369
imp 10370 89
imp 6897 4970
* 2856 902
+ 10373 1
= 10374 8798
imp 10375 89
imp 10358 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 10354 10381
imp 10382 89
imp 10372 10383
imp 10384 89
imp 6897 6739
* 2856 1639
+ 10387 1
= 10388 5992
imp 10389 89
imp 10358 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
imp 10354 10395
imp 10396 89
imp 10386 10397
imp 10398 89
imp 1689 2537
= 2617 902
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
imp 2616 10405
imp 10406 89
imp 1695 10407
imp 10408 89
imp 10400 10409
imp 10410 89
imp 1689 5167
= 1754 1639
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
imp 1753 10417
imp 10418 89
imp 1695 10419
imp 10420 89
imp 10412 10421
imp 10422 89
imp 2593 7207
imp 4970 7905
imp 5628 7212
imp 5763 10426
imp 5628 7216
imp 5763 10428
imp 5628 7907
imp 5763 10430
imp 5628 7910
imp 5763 10432
imp 10433 89
imp 10431 10434
imp 10435 89
imp 10436 89
imp 10429 10437
imp 10438 89
imp 10439 89
imp 10427 10440
imp 10441 89
imp 10442 89
imp 10425 10443
imp 10444 89
imp 10445 89
imp 10424 10446
imp 10447 89
imp 10423 10448
imp 10411 10449
imp 5761 10450
imp 10399 10451
imp 10385 10452
imp 10371 10453
imp 10349 10454
all 10455
all 10456
+ 8398 1
= 10458 8769
imp 10459 89
all 10460
imp 10461 89
+ 8774 3403
= 17 10463
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
imp 10462 10468
imp 10469 89
imp 10470 89
imp 8766 10471
imp 10472 89
imp 10473 89
imp 466 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 7010 5235
= 219 2852
imp 10484 89
all 10485
imp 10486 89
= 7 2861
imp 10488 89
all 10489
imp 10490 89
* 2852 1416
+ 10492 1
= 10493 9028
imp 10494 89
imp 10491 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
imp 10487 10500
imp 10501 89
imp 10483 10502
imp 10503 89
imp 7010 2593
* 2852 935
+ 10506 1
= 10507 8925
imp 10508 89
imp 10491 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
imp 10487 10514
imp 10515 89
imp 10505 10516
imp 10517 89
imp 7010 1328
* 2852 127
+ 10520 1
= 10521 6064
imp 10522 89
imp 10491 10523
imp 10524 89
imp 10525 89
all 10526
imp 10527 89
imp 10487 10528
imp 10529 89
imp 10519 10530
imp 10531 89
= 17 935
imp 1689 10533
= 2600 1416
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
imp 2599 10539
imp 10540 89
imp 1695 10541
imp 10542 89
imp 10534 10543
imp 10544 89
imp 1689 3094
= 2617 935
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
imp 2616 10551
imp 10552 89
imp 1695 10553
imp 10554 89
imp 10546 10555
imp 10556 89
imp 5235 7968
imp 5763 7281
imp 9579 10559
imp 5763 7974
imp 9579 10561
imp 5763 7977
imp 9579 10563
imp 2540 7135
imp 5763 10565
imp 9579 10566
imp 10567 89
imp 10564 10568
imp 10569 89
imp 10570 89
imp 10562 10571
imp 10572 89
imp 10573 89
imp 10560 10574
imp 10575 89
imp 10576 89
imp 9535 10577
imp 10578 89
imp 10579 89
imp 10558 10580
imp 10581 89
imp 2851 10582
imp 10557 10583
imp 10545 10584
imp 10532 10585
imp 10518 10586
imp 10504 10587
imp 10482 10588
all 10589
all 10590
all 10591
+ 8521 1
= 10593 8887
imp 10594 89
all 10595
imp 10596 89
+ 8892 5886
= 17 10598
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
imp 10597 10603
imp 10604 89
imp 10605 89
imp 8883 10606
imp 10607 89
imp 10608 89
imp 466 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
all 10615
imp 10616 89
imp 7100 2961
= 219 2861
imp 10619 89
all 10620
imp 10621 89
= 7 3403
imp 10623 89
all 10624
imp 10625 89
* 2861 1469
+ 10627 1
* 450 7129
+ 10629 6064
= 10628 10630
imp 10631 89
imp 10626 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
imp 10622 10637
imp 10638 89
imp 10618 10639
imp 10640 89
imp 7100 1446
* 2861 359
+ 10643 1
= 10644 9028
imp 10645 89
imp 10626 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
imp 10622 10651
imp 10652 89
imp 10642 10653
imp 10654 89
imp 7100 1328
* 2861 127
+ 10657 1
= 10658 6814
imp 10659 89
imp 10626 10660
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
imp 10622 10665
imp 10666 89
imp 10656 10667
imp 10668 89
= 17 1416
imp 1689 10670
= 2600 1469
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
imp 2599 10676
imp 10677 89
imp 1695 10678
imp 10679 89
imp 10671 10680
imp 10681 89
imp 2961 8035
imp 1446 9612
imp 9660 8041
imp 9660 8045
imp 2540 7211
imp 2635 10687
imp 9660 10688
imp 2540 7215
imp 2635 10690
imp 9660 10691
imp 10692 89
imp 10689 10693
imp 10694 89
imp 10695 89
imp 10686 10696
imp 10697 89
imp 10698 89
imp 10685 10699
imp 10700 89
imp 10701 89
imp 10684 10702
imp 10703 89
imp 10704 89
imp 10683 10705
imp 10706 89
imp 2851 10707
imp 2839 10708
imp 10682 10709
imp 10669 10710
imp 10655 10711
imp 10641 10712
imp 10617 10713
all 10714
all 10715
all 10716
all 10717
+ 8636 1
= 10719 9001
imp 10720 89
all 10721
imp 10722 89
+ 9006 5992
= 17 10724
imp 10725 89
all 10726
imp 10727 89
imp 10728 89
imp 10723 10729
imp 10730 89
imp 10731 89
imp 8998 10732
imp 10733 89
imp 10734 89
imp 466 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
imp 10740 89
all 10741
imp 10742 89
imp 7183 1445
= 219 3403
imp 10745 89
all 10746
imp 10747 89
= 7 5886
imp 10749 89
all 10750
imp 10751 89
* 3403 750
+ 10753 1
* 450 7209
+ 10755 6814
= 10754 10756
imp 10757 89
imp 10752 10758
imp 10759 89
imp 10760 89
all 10761
imp 10762 89
imp 10748 10763
imp 10764 89
imp 10744 10765
imp 10766 89
imp 7183 1446
* 3403 359
+ 10769 1
= 10770 10630
imp 10771 89
imp 10752 10772
imp 10773 89
imp 10774 89
all 10775
imp 10776 89
imp 10748 10777
imp 10778 89
imp 10768 10779
imp 10780 89
imp 7183 1328
* 3403 127
+ 10783 1
= 10784 6939
imp 10785 89
imp 10752 10786
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
imp 10748 10791
imp 10792 89
imp 10782 10793
imp 10794 89
* 8037 5
= 1 10796
imp 1445 10797
imp 1446 9691
imp 2642 8038
imp 268 10800
imp 2635 10801
imp 2860 10802
imp 2540 7280
imp 2635 10804
imp 2860 10805
imp 2540 7973
imp 2635 10807
imp 2860 10808
imp 10809 89
imp 10806 10810
imp 10811 89
imp 10812 89
imp 10803 10813
imp 10814 89
imp 10815 89
imp 8104 10816
imp 10817 89
imp 10818 89
imp 10799 10819
imp 10820 89
imp 10821 89
imp 10798 10822
imp 10823 89
imp 2851 10824
imp 2839 10825
imp 2827 10826
imp 10795 10827
imp 10781 10828
imp 10767 10829
imp 10743 10830
all 10831
all 10832
all 10833
all 10834
all 10835
= 2738 9115
imp 10837 89
all 10838
imp 10839 89
+ 9120 935
= 17 10841
imp 10842 89
all 10843
imp 10844 89
imp 10845 89
imp 10840 10846
imp 10847 89
imp 10848 89
imp 9112 10849
imp 10850 89
imp 10851 89
imp 466 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 10857 89
all 10858
imp 10859 89
* 450 7278
+ 10861 6939
= 2774 10862
imp 10863 89
imp 2772 10864
imp 10865 89
imp 10866 89
all 10867
imp 10868 89
imp 2768 10869
imp 10870 89
imp 2764 10871
imp 10872 89
= 2788 10756
imp 10874 89
imp 2772 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 2768 10880
imp 10881 89
imp 2786 10882
imp 10883 89
= 2803 7042
imp 10885 89
imp 2772 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 2768 10891
imp 10892 89
imp 2801 10893
imp 10894 89
* 8099 5
= 1 10896
imp 1445 10897
imp 1446 9768
imp 269 9847
imp 268 10900
imp 2635 10901
imp 2860 10902
imp 2642 8100
imp 268 10904
imp 2635 10905
imp 2860 10906
imp 2540 8039
imp 2635 10908
imp 2860 10909
imp 2540 8043
imp 2635 10911
imp 2860 10912
imp 10913 89
imp 10910 10914
imp 10915 89
imp 10916 89
imp 10907 10917
imp 10918 89
imp 10919 89
imp 10903 10920
imp 10921 89
imp 10922 89
imp 10899 10923
imp 10924 89
imp 10925 89
imp 10898 10926
imp 10927 89
imp 2851 10928
imp 2839 10929
imp 2827 10930
imp 10895 10931
imp 10884 10932
imp 10873 10933
imp 10860 10934
all 10935
all 10936
all 10937
all 10938
all 10939
all 10940
* 450 8037
+ 10942 7042
= 2774 10943
imp 10944 89
imp 2772 10945
imp 10946 89
imp 10947 89
all 10948
imp 10949 89
imp 2768 10950
imp 10951 89
imp 2764 10952
imp 10953 89
= 2788 10862
imp 10955 89
imp 2772 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
imp 2768 10961
imp 10962 89
imp 2786 10963
imp 10964 89
= 2803 7129
imp 10966 89
imp 2772 10967
imp 10968 89
imp 10969 89
all 10970
imp 10971 89
imp 2768 10972
imp 10973 89
imp 2801 10974
imp 10975 89
* 9816 5
= 1 10977
imp 1445 10978
imp 1446 9843
imp 269 9909
imp 268 10981
imp 2635 10982
imp 2860 10983
imp 2642 9847
imp 268 10985
imp 2635 10986
imp 2860 10987
imp 2540 8101
imp 2635 10989
imp 2860 10990
imp 2540 10800
imp 2635 10992
imp 2860 10993
imp 10994 89
imp 10991 10995
imp 10996 89
imp 10997 89
imp 10988 10998
imp 10999 89
imp 11000 89
imp 10984 11001
imp 11002 89
imp 11003 89
imp 10980 11004
imp 11005 89
imp 11006 89
imp 10979 11007
imp 11008 89
imp 2851 11009
imp 2839 11010
imp 2827 11011
imp 10976 11012
imp 10965 11013
imp 10954 11014
imp 2762 11015
all 11016
all 11017
all 11018
all 11019
all 11020
all 11021
all 11022
spec 11023 3254 3726
spec 10941 1390 11024
spec 10836 359 11025
spec 10718 127 11026
spec 10592 1469 11027
spec 10457 17 11028
spec 10324 5 11029
spec 10185 1416 11030
mp 10093 11031 3726
imp 191 2763
+ 970 1
= 11034 8675
imp 11035 89
imp 336 11036
imp 11037 89
imp 11038 89
all 11039
imp 11040 89
imp 223 11041
imp 11042 89
imp 11033 11043
imp 11044 89
* 450 750
= 1648 1
* 750 450
* 757 450
= 11049 1
+ 750 750
= 1 3291
= 3291 1
* 3778 750
* 3778 757
= 11055 1
* 51 750
+ 11057 11057
* 51 757
+ 11059 11059
= 11060 1
+ 750 11057
+ 757 11059
= 11063 7475
spec 56 750 3726
refl 11062
law 11066
subst 11064 11057 750 11065 11067
+ 1 11059
= 11060 11069
refl 11058
law 11071
subst 11070 11057 750 11065 11072
subst 11061 11062 11051 11068 11073
spec 3802 750 3809
subst 11056 11058 11051 11074 11075
* 1 757
= 3291 11077
refl 11046
law 11079
subst 11078 450 3778 3828 11080
subst 11053 11054 11051 11076 11081
subst 11052 11046 11051 11082 11080
* 750 3778
* 757 3778
= 11085 1
* 750 51
+ 11087 11087
* 757 51
+ 11089 11089
= 11090 1
+ 750 11087
+ 757 11089
= 11093 7475
spec 53 750 3726
refl 11092
law 11096
subst 11094 11087 750 11095 11097
+ 1 11089
= 11090 11099
refl 11088
law 11101
subst 11100 11087 750 11095 11102
subst 11091 11092 11051 11098 11103
* 757 219
* 757 1
+ 11089 11106
= 11105 11107
* 902 8
* 902 5
* 902 1
+ 11110 11111
= 11109 11112
all 11113
spec 74 750 3726
spec 11114 51 11115
spec 11108 51 11116
subst 11086 11088 11051 11104 11117
= 11049 11106
refl 11048
law 11120
subst 11119 450 3778 3828 11121
subst 11050 11084 11051 11118 11122
subst 11050 11051 11046 11083 11123
= 380 8408
imp 11125 89
all 11126
imp 11127 89
+ 8413 112
= 17 11129
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
imp 11128 11134
imp 11135 89
imp 11136 89
imp 8405 11137
imp 11138 89
imp 11139 89
imp 466 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
= 1 11049
imp 11148 11149
imp 8487 11150
= 358 5938
imp 11152 89
all 11153
imp 11154 89
+ 5943 127
= 17 11156
imp 11157 89
all 11158
imp 11159 89
imp 11160 89
imp 11155 11161
imp 11162 89
imp 11163 89
imp 5935 11164
imp 11165 89
imp 11166 89
imp 466 11167
imp 11168 89
imp 11169 89
all 11170
imp 11171 89
imp 11172 89
all 11173
imp 11174 89
= 380 8531
imp 11176 89
all 11177
imp 11178 89
+ 8536 112
= 17 11180
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
imp 11179 11185
imp 11186 89
imp 11187 89
imp 8528 11188
imp 11189 89
imp 11190 89
imp 466 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
= 1 1395
imp 11199 11200
imp 11175 11201
all 11202
imp 3171 1410
all 11204
all 11205
imp 11206 3191
imp 11207 89
imp 11208 89
imp 466 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 11217 11200
imp 6271 11218
all 11219
all 11220
spec 3208 450 3726
spec 11221 1648 11222
spec 11203 750 11223
spec 11151 1390 11224
mp 8333 11225 3726
mp 10093 11226 3726
subst 11047 11048 11046 11124 11227
subst 3657 1390 11046 11228 4897
+ 2852 1
= 11230 51
imp 11231 89
all 11232
imp 11233 89
+ 2861 1
= 11235 51
imp 11236 89
all 11237
imp 11238 89
imp 4970 191
+ 11110 1
= 11241 6064
imp 11242 89
imp 4979 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 4975 11248
imp 11249 89
imp 11240 11250
imp 11251 89
= 3291 0
imp 11253 191
* 450 902
= 219 11255
imp 11256 89
all 11257
imp 11258 89
* 450 935
= 7 11260
imp 11261 89
all 11262
imp 11263 89
* 11255 5
+ 11265 1
= 11266 8675
imp 11267 89
imp 11264 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
imp 11259 11273
imp 11274 89
imp 11254 11275
imp 11276 89
imp 11252 11277
imp 4975 11278
imp 11239 11279
+ 3403 1
= 11281 51
imp 11282 89
all 11283
imp 11284 89
= 254 6814
imp 11286 89
imp 253 11287
imp 11288 89
imp 11289 89
all 11290
imp 11291 89
imp 301 11292
imp 11293 89
imp 297 11294
imp 11295 89
= 3233 8798
imp 11297 89
imp 3231 11298
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
imp 3226 11303
imp 11304 89
imp 3222 11305
imp 11306 89
imp 11296 11307
imp 301 11308
imp 11285 11309
all 11310
= 254 6939
imp 11312 89
imp 253 11313
imp 11314 89
imp 11315 89
all 11316
imp 11317 89
imp 301 11318
imp 11319 89
imp 297 11320
imp 11321 89
+ 8924 112
= 3233 11323
imp 11324 89
imp 3231 11325
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
imp 3226 11330
imp 11331 89
imp 3222 11332
imp 11333 89
imp 11322 11334
imp 301 11335
imp 1953 11336
all 11337
all 11338
spec 3252 5886 3726
spec 11339 2856 11340
spec 11311 750 11341
spec 11280 359 11342
mp 11234 11343 3726
= 380 5804
imp 11345 89
all 11346
imp 11347 89
+ 5809 112
= 17 11349
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
imp 11348 11354
imp 11355 89
imp 11356 89
imp 5800 11357
imp 11358 89
imp 11359 89
imp 466 11360
imp 11361 89
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 11368 223
imp 2431 223
all 11370
spec 1388 450 3726
mp 1695 11372 10002
spec 11371 1648 11373
spec 11369 750 11374
mp 8333 11375 3726
mp 2768 11344 11376
mp 6932 11377 3726
subst 11045 11046 1390 11229 11378
mp 10069 11032 11379
imp 191 1445
+ 1088 1
= 11382 8560
imp 11383 89
imp 336 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
imp 223 11389
imp 11390 89
imp 11381 11391
imp 11392 89
= 11241 5992
imp 11394 89
imp 4979 11395
imp 11396 89
imp 11397 89
all 11398
imp 11399 89
imp 4975 11400
imp 11401 89
imp 11240 11402
imp 11403 89
= 11266 8560
imp 11405 89
imp 11264 11406
imp 11407 89
imp 11408 89
all 11409
imp 11410 89
imp 11259 11411
imp 11412 89
imp 11254 11413
imp 11414 89
imp 11404 11415
imp 4975 11416
imp 11234 11417
= 254 6064
imp 11419 89
imp 253 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
imp 301 11425
imp 11426 89
imp 297 11427
imp 11428 89
= 3233 8675
imp 11430 89
imp 3231 11431
imp 11432 89
imp 11433 89
all 11434
imp 11435 89
imp 3226 11436
imp 11437 89
imp 3222 11438
imp 11439 89
imp 11429 11440
imp 301 11441
imp 11239 11442
all 11443
+ 7868 112
= 3233 11445
imp 11446 89
imp 3231 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 3226 11452
imp 11453 89
imp 3222 11454
imp 11455 89
imp 11296 11456
imp 301 11457
imp 1953 11458
all 11459
all 11460
spec 3252 3403 3726
spec 11461 1639 11462
spec 11444 750 11463
spec 11418 127 11464
mp 9104 11465 3726
mp 2768 11466 11376
mp 7655 11467 3726
subst 11393 11046 1390 11229 11468
mp 10055 11380 11469
mp 10044 11470 3726
mp 2827 11471 3726
mp 2839 11472 3726
mp 8704 11473 3726
mp 9337 10033 11474
= 4981 6064
imp 11476 89
imp 4979 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
imp 4975 11482
imp 11483 89
imp 4971 11484
imp 11485 89
imp 4970 1445
* 902 750
+ 11488 1
= 11489 5992
imp 11490 89
imp 4979 11491
imp 11492 89
imp 11493 89
all 11494
imp 11495 89
imp 4975 11496
imp 11497 89
imp 11487 11498
imp 11499 89
imp 8513 9411
imp 2827 11501
imp 10166 11502
imp 8501 11503
imp 11500 11504
imp 11486 11505
imp 8487 11506
= 5119 6814
imp 11508 89
imp 5089 11509
imp 11510 89
imp 11511 89
all 11512
imp 11513 89
imp 5085 11514
imp 11515 89
imp 5117 11516
imp 11517 89
imp 2593 2763
* 935 757
+ 11520 1
= 11521 6064
imp 11522 89
imp 5089 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 5085 11528
imp 11529 89
imp 11519 11530
imp 11531 89
imp 2593 1445
* 935 750
+ 11534 1
= 11535 5992
imp 11536 89
imp 5089 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 5085 11542
imp 11543 89
imp 11533 11544
imp 11545 89
imp 1689 2566
= 1754 750
imp 11548 89
all 11549
imp 11550 89
imp 11551 89
imp 1753 11552
imp 11553 89
imp 1695 11554
imp 11555 89
imp 11547 11556
imp 11557 89
imp 11558 10316
imp 10276 11559
imp 10264 11560
imp 11546 11561
imp 11532 11562
imp 11518 11563
imp 8613 11564
all 11565
= 5207 8713
imp 11567 89
all 11568
imp 11569 89
+ 8718 1390
= 17 11571
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
imp 11570 11576
imp 11577 89
imp 11578 89
imp 8711 11579
imp 11580 89
imp 11581 89
imp 466 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
= 5274 6939
imp 11591 89
imp 5244 11592
imp 11593 89
imp 11594 89
all 11595
imp 11596 89
imp 5240 11597
imp 11598 89
imp 5272 11599
imp 11600 89
imp 5235 4970
* 1416 902
+ 11603 1
= 11604 6814
imp 11605 89
imp 5244 11606
imp 11607 89
imp 11608 89
all 11609
imp 11610 89
imp 5240 11611
imp 11612 89
imp 11602 11613
imp 11614 89
imp 5235 2763
* 1416 757
+ 11617 1
= 11618 6064
imp 11619 89
imp 5244 11620
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
imp 5240 11625
imp 11626 89
imp 11616 11627
imp 11628 89
imp 1689 2563
= 1754 757
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
imp 1753 11635
imp 11636 89
imp 1695 11637
imp 11638 89
imp 11630 11639
imp 11640 89
imp 11641 10448
imp 10411 11642
imp 5761 11643
imp 11629 11644
imp 11615 11645
imp 11601 11646
imp 11590 11647
all 11648
all 11649
= 5367 8831
imp 11651 89
all 11652
imp 11653 89
+ 8836 1648
= 17 11655
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
imp 11654 11660
imp 11661 89
imp 11662 89
imp 8829 11663
imp 11664 89
imp 11665 89
imp 466 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
= 5434 7042
imp 11675 89
imp 5404 11676
imp 11677 89
imp 11678 89
all 11679
imp 11680 89
imp 5400 11681
imp 11682 89
imp 5432 11683
imp 11684 89
imp 2961 2593
* 1469 935
+ 11687 1
= 11688 6939
imp 11689 89
imp 5404 11690
imp 11691 89
imp 11692 89
all 11693
imp 11694 89
imp 5400 11695
imp 11696 89
imp 11686 11697
imp 11698 89
imp 2961 1328
* 1469 127
+ 11701 1
= 11702 6814
imp 11703 89
imp 5404 11704
imp 11705 89
imp 11706 89
all 11707
imp 11708 89
imp 5400 11709
imp 11710 89
imp 11700 11711
imp 11712 89
imp 11713 10585
imp 11699 11714
imp 11685 11715
imp 11674 11716
all 11717
all 11718
all 11719
= 5521 8945
imp 11721 89
all 11722
imp 11723 89
+ 8950 2789
= 17 11725
imp 11726 89
all 11727
imp 11728 89
imp 11729 89
imp 11724 11730
imp 11731 89
imp 11732 89
imp 8943 11733
imp 11734 89
imp 11735 89
imp 466 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
imp 11741 89
all 11742
imp 11743 89
= 8559 7129
imp 11745 89
imp 5559 11746
imp 11747 89
imp 11748 89
all 11749
imp 11750 89
imp 5555 11751
imp 11752 89
imp 8557 11753
imp 11754 89
imp 5550 1446
* 1390 359
+ 11757 1
= 11758 7042
imp 11759 89
imp 5559 11760
imp 11761 89
imp 11762 89
all 11763
imp 11764 89
imp 5555 11765
imp 11766 89
imp 11756 11767
imp 11768 89
= 5589 6939
imp 11770 89
imp 5559 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
imp 5555 11776
imp 11777 89
imp 5587 11778
imp 11779 89
imp 11780 10710
imp 11769 11781
imp 11755 11782
imp 11744 11783
all 11784
all 11785
all 11786
all 11787
= 5669 9048
imp 11789 89
all 11790
imp 11791 89
+ 9053 1639
= 17 11793
imp 11794 89
all 11795
imp 11796 89
imp 11797 89
imp 11792 11798
imp 11799 89
imp 11800 89
imp 9046 11801
imp 11802 89
imp 11803 89
imp 466 11804
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
all 11810
imp 11811 89
= 10058 7209
imp 11813 89
imp 5707 11814
imp 11815 89
imp 11816 89
all 11817
imp 11818 89
imp 5703 11819
imp 11820 89
imp 10056 11821
imp 11822 89
= 5723 7129
imp 11824 89
imp 5707 11825
imp 11826 89
imp 11827 89
all 11828
imp 11829 89
imp 5703 11830
imp 11831 89
imp 5721 11832
imp 11833 89
= 5737 7042
imp 11835 89
imp 5707 11836
imp 11837 89
imp 11838 89
all 11839
imp 11840 89
imp 5703 11841
imp 11842 89
imp 5735 11843
imp 11844 89
imp 11845 10827
imp 11834 11846
imp 11823 11847
imp 11812 11848
all 11849
all 11850
all 11851
all 11852
all 11853
= 2738 9161
imp 11855 89
all 11856
imp 11857 89
+ 9166 935
= 17 11859
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
imp 11858 11864
imp 11865 89
imp 11866 89
imp 9159 11867
imp 11868 89
imp 11869 89
imp 466 11870
imp 11871 89
imp 11872 89
all 11873
imp 11874 89
imp 11875 89
all 11876
imp 11877 89
= 2774 7278
imp 11879 89
imp 2772 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
imp 2768 11885
imp 11886 89
imp 2764 11887
imp 11888 89
= 2788 7209
imp 11890 89
imp 2772 11891
imp 11892 89
imp 11893 89
all 11894
imp 11895 89
imp 2768 11896
imp 11897 89
imp 2786 11898
imp 11899 89
imp 10976 10931
imp 11900 11901
imp 11889 11902
imp 11878 11903
all 11904
all 11905
all 11906
all 11907
all 11908
all 11909
= 2774 8037
imp 11911 89
imp 2772 11912
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
imp 2768 11917
imp 11918 89
imp 2764 11919
imp 11920 89
= 2788 7278
imp 11922 89
imp 2772 11923
imp 11924 89
imp 11925 89
all 11926
imp 11927 89
imp 2768 11928
imp 11929 89
imp 2786 11930
imp 11931 89
= 2803 7209
imp 11933 89
imp 2772 11934
imp 11935 89
imp 11936 89
all 11937
imp 11938 89
imp 2768 11939
imp 11940 89
imp 2801 11941
imp 11942 89
imp 11943 11012
imp 11932 11944
imp 11921 11945
imp 2762 11946
all 11947
all 11948
all 11949
all 11950
all 11951
all 11952
all 11953
spec 11954 1648 3726
spec 11910 750 11955
spec 11854 359 11956
spec 11788 127 11957
spec 11720 112 11958
spec 11650 17 11959
spec 11566 5 11960
spec 11507 1 11961
mp 8333 11962 3726
mp 6932 11963 3726
mp 7655 11964 3726
mp 7666 11965 3726
mp 2827 11966 3726
mp 2839 11967 3726
mp 2851 11968 3726
mp 6969 11475 11969
subst 8309 1 757 9298 11970
mp 8308 3726 11971
intro 11972
gen 11973
mp 8288 8305 11974
intro 11975
dne 11976
mp 8307 3726 11977
intro 11978
gen 11979
mp 8288 8305 11980
intro 11981
dne 11982
mp 8306 3726 11983
intro 11984
gen 11985
mp 8288 8305 11986
intro 11987
dne 11988
mp 8286 3726 11989
intro 11990
gen 11991
mp 8284 8285 11992
intro 11993
dne 11994
mp 8270 3726 11995
intro 11996
gen 11997
mp 8268 8269 11998
intro 11999
dne 12000
mp 4892 3726 12001
intro 12002
gen 12003
mp 8239 8255 12004
intro 12005
dne 12006
mp 4887 3726 12007
intro 12008
gen 12009
mp 8221 8226 12010
intro 12011
dne 12012
intro 12013
intro 12014
intro 12015
intro 12016
intro 12017
intro 12018
gen 12019
gen 12020
gen 12021
gen 12022
gen 12023
gen 12024
intro 12025
intro 12026
intro 12027
intro 12028
intro 12029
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
gen 12041
mp 3597 8195 12042
intro 12043
imp 1689 401
= 1701 17
imp 12046 89
all 12047
imp 12048 89
imp 12049 89
imp 1699 12050
imp 12051 89
imp 1695 12052
imp 12053 89
imp 12045 12054
imp 12055 89
= 127 17
imp 1689 12057
= 5292 112
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
imp 5291 12063
imp 12064 89
imp 1695 12065
imp 12066 89
imp 12058 12067
imp 12068 89
imp 1689 331
= 1754 112
imp 12071 89
all 12072
imp 12073 89
imp 12074 89
imp 1753 12075
imp 12076 89
imp 1695 12077
imp 12078 89
imp 12070 12079
imp 12080 89
imp 12081 6399
imp 12069 12082
imp 2851 104
imp 2628 12084
all 12085
imp 268 2548
= 1051 359
imp 12088 89
all 12089
imp 12090 89
imp 12091 89
imp 952 12092
imp 12093 89
imp 274 12094
imp 12095 89
imp 12087 12096
imp 12097 89
imp 268 2569
= 314 359
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
imp 253 12104
imp 12105 89
imp 274 12106
imp 12107 89
imp 12099 12108
imp 12109 89
imp 12110 104
imp 12098 12111
all 12112
all 12113
spec 1067 5 3726
spec 12114 450 12115
spec 12086 112 12116
spec 12083 1 12117
imp 1689 6399
= 5292 5
imp 12120 89
all 12121
imp 12122 89
imp 12123 89
imp 5291 12124
imp 12125 89
imp 1695 12126
imp 12127 89
imp 12119 12128
imp 12129 89
imp 1445 269
+ 2632 1
= 12132 3292
imp 12133 89
imp 1455 12134
imp 12135 89
imp 12136 89
all 12137
imp 12138 89
imp 1451 12139
imp 12140 89
imp 12131 12141
imp 12142 89
+ 11255 935
= 2774 12144
imp 12145 89
imp 2772 12146
imp 12147 89
imp 12148 89
all 12149
imp 12150 89
imp 2768 12151
imp 12152 89
imp 2764 12153
imp 12154 89
= 4868 12144
imp 12156 89
imp 2772 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
imp 2768 12162
imp 12163 89
imp 4867 12164
imp 12165 89
imp 12166 6204
imp 12155 12167
+ 11260 1416
= 4994 12169
imp 12170 89
imp 4979 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
imp 4975 12176
imp 12177 89
imp 4993 12178
imp 12179 89
= 11241 12169
imp 12181 89
imp 4979 12182
imp 12183 89
imp 12184 89
all 12185
imp 12186 89
imp 4975 12187
imp 12188 89
imp 11240 12189
imp 12190 89
imp 12191 104
imp 12180 12192
all 12193
* 450 1416
+ 12195 1469
= 280 12196
imp 12197 89
imp 278 12198
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
imp 274 12203
imp 12204 89
imp 270 12205
imp 12206 89
= 1070 12196
imp 12208 89
imp 278 12209
imp 12210 89
imp 12211 89
all 12212
imp 12213 89
imp 274 12214
imp 12215 89
imp 1069 12216
imp 12217 89
imp 12218 104
imp 12207 12219
all 12220
all 12221
+ 11046 757
spec 1086 12223 3726
spec 12222 359 12224
spec 12194 127 12225
spec 12168 5 12226
mp 3303 12227 3726
imp 191 268
+ 1921 1
= 12230 12144
imp 12231 89
imp 336 12232
imp 12233 89
imp 12234 89
all 12235
imp 12236 89
imp 223 12237
imp 12238 89
imp 12229 12239
imp 12240 89
* 17 450
* 112 450
= 12243 1
= 1 3227
subst 12245 2720 3730 3832 3830
* 17 3778
* 112 3778
= 12248 1
* 17 51
+ 12250 12250
* 112 51
+ 12252 12252
= 12253 1
+ 17 12250
+ 112 12252
= 12256 113
spec 53 17 3726
refl 12255
law 12259
subst 12257 12250 17 12258 12260
+ 1 12252
= 12253 12262
refl 12251
law 12264
subst 12263 12250 17 12258 12265
subst 12254 12255 3730 12261 12266
* 112 219
+ 12252 313
= 12268 12269
* 127 8
* 127 1
+ 395 12272
= 12271 12273
all 12274
spec 74 17 3726
spec 12275 51 12276
spec 12270 51 12277
subst 12249 12251 3730 12267 12278
= 12243 313
refl 12242
law 12281
subst 12280 450 3778 3828 12282
subst 12244 12247 3730 12279 12283
subst 12244 3730 2720 12246 12284
= 1477 5055
imp 12286 89
all 12287
imp 12288 89
+ 5060 750
= 17 12290
imp 12291 89
all 12292
imp 12293 89
imp 12294 89
imp 12289 12295
imp 12296 89
imp 12297 89
imp 5051 12298
imp 12299 89
imp 12300 89
imp 466 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 12306 89
all 12307
imp 12308 89
= 169 5368
imp 12310 89
all 12311
imp 12312 89
imp 12313 1410
all 12314
all 12315
s 5053
* 12317 5
s 12318
= 380 12319
imp 12320 89
all 12321
imp 12322 89
* 1 12319
+ 12324 112
= 17 12325
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
imp 12323 12330
imp 12331 89
imp 12332 89
imp 12316 12333
imp 12334 89
imp 12335 89
imp 466 12336
imp 12337 89
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
all 12342
imp 12343 89
= 1 12243
imp 12344 12345
imp 12309 12346
= 169 5522
imp 12348 89
all 12349
imp 12350 89
imp 12351 1410
all 12352
all 12353
s 3254
* 12355 5
s 12356
= 380 12357
imp 12358 89
all 12359
imp 12360 89
* 1 12357
+ 12362 112
= 17 12363
imp 12364 89
all 12365
imp 12366 89
imp 12367 89
imp 12361 12368
imp 12369 89
imp 12370 89
imp 12354 12371
imp 12372 89
imp 12373 89
imp 466 12374
imp 12375 89
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
imp 12382 11200
imp 6230 12383
all 12384
spec 11221 902 11222
spec 12385 17 12386
spec 12347 359 12387
mp 3337 12388 3726
mp 3290 12389 3726
subst 4893 12242 2720 12285 12390
refl 359
law 12392
subst 2563 359 2720 12391 12393
+ 902 1
= 12395 51
imp 12396 89
all 12397
imp 12398 89
+ 935 1
= 12400 51
imp 12401 89
all 12402
imp 12403 89
= 396 902
imp 12405 89
imp 394 12406
imp 12407 89
imp 12408 89
all 12409
imp 12410 89
imp 610 12411
imp 12412 89
imp 8271 12413
imp 12414 89
= 3227 0
imp 12416 191
= 219 3234
imp 12418 89
all 12419
imp 12420 89
* 450 359
= 7 12422
imp 12423 89
all 12424
imp 12425 89
* 3234 5
+ 12427 1
= 12428 12144
imp 12429 89
imp 12426 12430
imp 12431 89
imp 12432 89
all 12433
imp 12434 89
imp 12421 12435
imp 12436 89
imp 12417 12437
imp 12438 89
imp 12415 12439
imp 610 12440
imp 12404 12441
+ 1416 1
= 12443 51
imp 12444 89
all 12445
imp 12446 89
= 3233 12169
imp 12448 89
imp 3231 12449
imp 12450 89
imp 12451 89
all 12452
imp 12453 89
imp 3226 12454
imp 12455 89
imp 3222 12456
imp 12457 89
imp 1566 12458
imp 301 12459
imp 12447 12460
all 12461
= 254 1416
imp 12463 89
imp 253 12464
imp 12465 89
imp 12466 89
all 12467
imp 12468 89
imp 301 12469
imp 12470 89
imp 297 12471
imp 12472 89
+ 12195 112
= 3233 12474
imp 12475 89
imp 3231 12476
imp 12477 89
imp 12478 89
all 12479
imp 12480 89
imp 3226 12481
imp 12482 89
imp 3222 12483
imp 12484 89
imp 12473 12485
imp 301 12486
imp 1953 12487
all 12488
all 12489
spec 3252 750 3726
spec 12490 757 12491
spec 12462 17 12492
spec 12442 5 12493
mp 12399 12494 3726
imp 6203 223
spec 11371 902 11373
spec 12496 17 12497
mp 3337 12498 3726
mp 274 12495 12499
mp 3348 12500 3726
subst 12241 2720 359 12394 12501
mp 12143 12228 12502
subst 12130 127 5 12503 3726
mp 12056 12118 12504
mp 1765 12505 3726
intro 12506
intro 12507
intro 12508
intro 12509
intro 12510
intro 12511
gen 12512
gen 12513
gen 12514
gen 12515
gen 12516
gen 12517
intro 12518
gen 12519
gen 12520
gen 12521
mp 3363 12044 12522
intro 12523
mp 3217 3726 3726
intro 12525
intro 12526
mp 3219 3726 12527
intro 12528
dne 12529
mp 301 12530 3726
= 2720 0
imp 12532 269
= 219 3227
imp 12534 89
all 12535
imp 12536 89
= 7 3234
imp 12538 89
all 12539
imp 12540 89
* 3227 17
+ 12542 1
+ 12422 127
= 12543 12544
imp 12545 89
imp 12541 12546
imp 12547 89
imp 12548 89
all 12549
imp 12550 89
imp 12537 12551
imp 12552 89
imp 12533 12553
imp 12554 89
+ 1868 127
s 12556
+ 12557 1
= 12558 3227
imp 12559 89
all 12560
imp 12561 89
+ 3232 2600
= 12563 3235
imp 12564 89
imp 12562 12565
imp 12566 89
imp 12416 268
* 3234 112
+ 12569 1
+ 11046 359
= 12570 12571
imp 12572 89
imp 12426 12573
imp 12574 89
imp 12575 89
all 12576
imp 12577 89
imp 12421 12578
imp 12579 89
imp 12568 12580
imp 12581 89
imp 12548 12582
= 12428 12571
imp 12584 89
imp 12426 12585
imp 12586 89
= 3234 0
imp 12588 269
= 219 12422
imp 12590 89
all 12591
imp 12592 89
= 7 11046
imp 12594 89
all 12595
imp 12596 89
* 12422 17
+ 12598 1
+ 3291 750
= 12599 12600
imp 12601 89
imp 12597 12602
imp 12603 89
imp 12604 89
all 12605
imp 12606 89
imp 12593 12607
imp 12608 89
imp 12589 12609
imp 12610 89
imp 12587 12611
all 12612
= 254 12600
imp 12614 89
imp 253 12615
imp 12616 89
+ 11255 757
= 280 12618
imp 12619 89
imp 278 12620
imp 12621 89
imp 12622 89
all 12623
imp 12624 89
imp 274 12625
imp 12626 89
imp 270 12627
imp 12628 89
imp 12617 12629
all 12630
all 12631
spec 295 3235 3726
spec 12632 2720 12633
spec 12613 5 12634
spec 12583 2600 12635
+ 1868 357
+ 12637 1
= 12638 3227
imp 12639 89
all 12640
imp 12641 89
= 12558 12637
imp 12643 89
all 12644
imp 12645 89
+ 2720 359
s 12647
+ 12648 1
+ 2720 360
= 12649 12650
imp 12651 89
all 12652
imp 12653 89
+ 12650 1
= 12655 5
imp 12656 89
all 12657
imp 12658 89
= 12649 5
imp 12660 89
all 12661
imp 12662 89
imp 12659 12663
imp 12654 12664
+ 3227 750
s 12666
+ 12667 1
= 12668 17
imp 12669 89
all 12670
imp 12671 89
= 12668 5
imp 12673 89
all 12674
imp 12675 89
imp 108 12676
imp 12672 12677
all 12678
+ 1700 231
s 2600
spec 125 12681 3726
spec 12679 12680 12682
spec 12665 2720 12683
= 12681 12680
= 12557 1
imp 12686 12663
spec 110 12681 3726
spec 12687 12680 12688
+ 1 3756
+ 51 12690
= 1 12637
= 12637 1
+ 1 1
+ 51 112
+ 12694 12695
+ 5 5
+ 51 127
+ 12697 12698
= 12699 1
+ 51 3756
+ 1 12701
+ 5 219
+ 51 8
= 12703 12704
spec 34 1 3726
spec 33 51 12706
spec 12705 3756 12707
+ 1 12695
+ 1 12709
+ 5 12698
+ 5 12711
= 12712 8
spec 12705 112 12707
refl 12710
law 12715
subst 12713 12709 12701 12714 12716
+ 12697 1
+ 5 8
= 12718 12719
spec 23 1 3726
spec 22 1 12721
spec 12720 12695 12722
subst 12700 12710 12702 12717 12723
subst 12700 12702 12691 12708 12724
+ 12694 231
+ 12697 357
= 12727 12718
= 357 1
+ 1 127
= 128 12730
spec 15 112 3726
spec 12731 51 12732
+ 127 51
= 1 12734
= 12734 1
+ 112 0
s 12737
+ 127 0
s 12739
= 12740 193
add0 112
law 12742
refl 12738
law 12744
subst 12741 12737 112 12743 12745
addS 112 0
law 12747
subst 12736 12738 231 12746 12748
refl 3753
law 12750
subst 12735 3753 231 12749 12751
subst 12729 3753 12695 12733 12752
refl 12726
law 12754
subst 12728 231 12695 12753 12755
+ 1 357
= 12637 12757
= 1868 1
* 3778 5
= 12760 1
+ 452 452
= 12762 1
+ 1 55
+ 5 452
= 12765 8
spec 56 1 3726
refl 12764
law 12768
subst 12766 55 1 12767 12769
+ 1 452
= 12762 12771
refl 3801
law 12773
subst 12772 55 1 12767 12774
subst 12763 12764 12694 12770 12775
spec 3802 1 3809
subst 12761 3801 12694 12776 12777
= 1868 64
refl 1700
law 12780
subst 12779 450 3778 3828 12781
subst 12759 3800 12694 12778 12782
refl 12680
law 12784
subst 12758 1700 12694 12783 12785
subst 12693 12726 12696 12756 12786
subst 12693 12696 12691 12725 12787
subst 12692 12680 12691 12788 12785
+ 12690 51
+ 5 127
+ 5 12791
+ 12792 51
= 12793 1
+ 3756 51
+ 1 12795
+ 12791 51
+ 5 12797
= 12798 8
= 12797 1
+ 1 3753
+ 5 12734
= 12802 8
refl 12801
law 12804
subst 12803 3753 12695 12733 12805
+ 12791 1
= 12807 3745
spec 22 112 12721
spec 12808 51 12809
subst 12800 12801 12709 12806 12810
subst 12800 12709 12701 12714 12811
refl 12796
law 12813
subst 12799 12795 12701 12812 12814
+ 12792 1
+ 5 12807
= 12816 12817
spec 22 3756 12721
spec 12818 51 12819
subst 12794 12796 12702 12815 12820
subst 12794 12702 12691 12708 12821
s 12690
= 1 12793
+ 12690 0
s 12825
+ 12792 0
s 12827
= 12828 193
add0 12690
law 12830
refl 12826
law 12832
subst 12829 12825 12690 12831 12833
addS 12690 0
law 12835
subst 12794 12826 12823 12834 12836
refl 12790
law 12838
subst 12824 12790 12823 12837 12839
= 12557 193
= 12556 1
+ 12694 112
spec 12720 112 12722
= 12556 12730
refl 2600
law 12846
subst 12845 1700 12694 12783 12847
subst 12842 12843 12690 12844 12848
refl 12681
law 12850
subst 12841 2600 12690 12849 12851
subst 12686 12823 12790 12840 12852
subst 12686 12790 12691 12822 12853
subst 12686 12691 12680 12789 12854
mp 12685 12689 12855
mp 12646 12684 12856
= 4353 3227
imp 12858 89
all 12859
imp 12860 89
= 12655 3234
imp 12862 89
all 12863
imp 12864 89
= 3598 5
imp 12866 89
all 12867
imp 12868 89
imp 12869 12659
imp 12865 12870
+ 3227 1001
+ 12872 1
= 12873 17
imp 12874 89
all 12875
imp 12876 89
= 12873 5
imp 12878 89
all 12879
imp 12880 89
imp 108 12881
imp 12877 12882
all 12883
spec 125 12680 3726
spec 12884 2720 12885
spec 12871 2720 12886
+ 1868 450
+ 12888 1
= 12889 3227
imp 12890 89
all 12891
imp 12892 89
= 12638 12888
imp 12894 89
all 12895
imp 12896 89
+ 2720 450
= 12655 12898
imp 12899 89
all 12900
imp 12901 89
+ 12898 1
= 12903 5
imp 12904 89
all 12905
imp 12906 89
imp 12907 12659
imp 12902 12908
+ 1700 450
spec 12884 12910 12885
spec 12909 2720 12911
= 4207 1868
imp 12913 89
all 12914
imp 12915 89
= 4288 2720
imp 12917 89
all 12918
imp 12919 89
= 1589 5
imp 12921 89
all 12922
imp 12923 89
+ 2720 5
= 12655 12925
imp 12926 89
all 12927
imp 12928 89
imp 12924 12929
imp 12920 12930
+ 3227 17
+ 12932 1
+ 3227 5
= 12933 12934
imp 12935 89
all 12936
imp 12937 89
imp 108 12938
imp 12861 12939
all 12940
= 3598 112
imp 12942 89
all 12943
imp 12944 89
+ 3234 17
+ 12946 1
= 12947 135
imp 12948 89
all 12949
imp 12950 89
imp 108 12951
imp 12945 12952
all 12953
all 12954
spec 144 1700 3726
spec 12955 1700 12956
spec 12941 231 12957
spec 12931 450 12958
spec 92 1700 3726
mp 12916 12959 12960
= 2244 5
imp 12962 89
all 12963
imp 12964 89
= 1589 6
imp 12966 89
all 12967
imp 12968 89
imp 12965 12969
spec 175 112 3726
spec 12970 51 12971
mp 2008 12972 3726
mp 1699 12961 12973
mp 12897 12912 12974
* 450 6
+ 12976 1
= 12977 3227
imp 12978 89
all 12979
imp 12980 89
= 12889 12976
imp 12982 89
all 12983
imp 12984 89
* 450 168
= 12903 12986
imp 12987 89
all 12988
imp 12989 89
+ 12986 1
= 12991 5
imp 12992 89
all 12993
imp 12994 89
imp 12995 12907
imp 12990 12996
+ 3227 450
+ 12998 1
= 12999 17
imp 13000 89
all 13001
imp 13002 89
= 12999 5
imp 13004 89
all 13005
imp 13006 89
imp 108 13007
imp 13003 13008
all 13009
* 450 193
spec 125 12910 3726
spec 13010 13011 13012
spec 12997 2720 13013
= 12910 13011
= 12888 1
imp 13016 12907
spec 110 12910 3726
spec 13017 13011 13018
+ 51 12694
+ 51 13020
= 1 12976
= 12976 1
* 3778 219
* 3778 3803
= 13025 1
+ 219 219
+ 3803 3803
= 13028 1
+ 1 219
+ 51 13030
+ 5 3803
+ 51 13032
= 13033 219
spec 12705 1 12707
refl 13031
law 13036
subst 13034 13030 13020 13035 13037
+ 3803 1
= 13039 12704
all 13040
spec 23 51 3726
spec 13041 1 13042
spec 13040 219 13043
subst 13029 13031 13021 13038 13044
* 51 219
+ 13046 13046
* 51 3803
+ 13048 13048
= 13049 1
+ 219 13046
+ 3803 13048
= 13052 13039
= 13048 1
* 51 51
+ 13055 55
+ 13055 452
= 13057 1
+ 51 55
+ 51 452
= 13060 219
refl 13059
law 13062
subst 13061 55 1 12767 13063
= 13057 12771
spec 56 51 3726
refl 13056
law 13067
subst 13065 13055 51 13066 13068
subst 13058 13059 219 13064 13069
= 13046 13056
* 51 8
+ 452 55
= 13072 13073
all 13074
spec 74 51 3726
spec 13075 51 13076
spec 13071 1 13077
subst 13054 13056 219 13070 13078
refl 13051
law 13080
subst 13053 13046 219 13079 13081
+ 1 13048
= 13049 13083
refl 13047
law 13085
subst 13084 13046 219 13079 13086
subst 13050 13051 13027 13082 13087
spec 3802 219 3809
subst 13026 13047 13027 13088 13089
subst 13026 13027 13021 13045 13090
* 3778 193
* 3778 6
= 13093 3800
= 6 1
spec 15 1 3726
spec 14 51 13096
+ 5 51
= 1 13098
= 13098 1
s 3858
+ 5 0
s 13102
= 13103 193
add0 1
law 13105
refl 13101
law 13107
subst 13104 3858 1 13106 13108
addS 1 0
law 13110
subst 13100 13101 193 13109 13111
refl 3775
law 13113
subst 13099 3775 193 13112 13114
subst 13095 3775 219 13097 13115
refl 13092
law 13117
subst 13094 193 219 13116 13118
* 1 6
= 12976 13120
refl 13011
law 13122
subst 13121 450 3778 3828 13123
subst 13023 13092 13024 13119 13124
subst 13023 13024 13021 13091 13125
subst 13022 13011 13021 13126 13123
+ 12694 3778
+ 12697 3778
= 13129 1
+ 51 219
+ 1 13131
+ 51 3803
+ 5 13133
= 13134 1
spec 12705 219 12707
subst 13135 13031 13021 13038 13136
+ 1 3778
+ 1 13138
+ 5 3778
+ 5 13140
= 13141 8
= 13140 1
+ 51 3775
+ 51 13098
= 13145 219
refl 13144
law 13147
subst 13146 3775 219 13097 13148
spec 12705 51 12707
subst 13143 13144 13131 13149 13150
refl 13139
law 13152
subst 13142 13138 13131 13151 13153
spec 12720 3778 12722
subst 13130 13139 13132 13154 13155
subst 13130 13132 13021 13137 13156
+ 12694 450
+ 12697 450
= 13159 12718
refl 13158
law 13161
subst 13160 450 3778 3828 13162
+ 1 450
= 12888 13164
refl 12910
law 13166
subst 13165 1700 12694 12783 13167
subst 13016 13158 13128 13163 13168
subst 13016 13128 13021 13157 13169
subst 13016 13021 13011 13127 13170
mp 13015 13019 13171
mp 12985 13014 13172
= 12991 3234
imp 13174 89
all 13175
imp 13176 89
imp 12869 12995
imp 13177 13178
* 450 231
+ 13180 1
= 13181 17
imp 13182 89
all 13183
imp 13184 89
= 13181 5
imp 13186 89
all 13187
imp 13188 89
imp 108 13189
imp 13185 13190
all 13191
spec 125 13011 3726
spec 13192 2720 13193
spec 13179 2720 13194
= 12991 1868
imp 13196 89
all 13197
imp 13198 89
imp 186 13199
imp 2417 13200
= 4288 1868
imp 13202 89
all 13203
imp 13204 89
imp 108 13205
imp 2417 13206
all 13207
= 4288 148
imp 13209 89
all 13210
imp 13211 89
imp 108 13212
imp 1949 13213
all 13214
all 13215
spec 157 450 3726
spec 13216 450 13217
spec 13208 193 13218
spec 13201 17 13219
spec 92 450 3726
mp 2417 13220 13221
mp 253 13222 3726
mp 12981 13195 13223
= 2720 2720
imp 3777 12869
spec 110 2720 3726
spec 13226 2720 13227
mp 13225 13228 3830
mp 12861 13224 13229
mp 12981 13173 13230
mp 12893 12975 13231
mp 12642 12887 13232
mp 12861 13233 13229
mp 12642 12857 13234
mp 12562 3726 13235
+ 12542 12556
= 13237 1
* 450 254
+ 13239 112
* 450 687
+ 13241 127
= 13242 1701
refl 13240
law 13244
subst 13243 254 127 3726 13245
+ 2139 112
+ 2139 13247
+ 1 13248
+ 1 13249
= 1 13242
= 13242 1
+ 2139 2139
+ 1 13253
+ 1 13254
+ 13255 112
* 17 112
+ 13257 13257
+ 5 13258
+ 5 13259
+ 13260 127
= 13261 1
+ 13254 112
+ 1 13263
+ 13259 127
+ 5 13265
= 13266 8
= 13265 1
+ 13253 112
+ 1 13269
+ 13258 127
+ 5 13271
= 13272 8
+ 13258 1
+ 13257 1
+ 13257 13275
= 13274 13276
* 112 127
+ 13278 5
+ 13279 1
+ 13278 8
= 13280 13281
all 13282
spec 23 2139 3726
spec 13283 2139 13284
spec 13277 112 13285
refl 13270
law 13287
subst 13273 13269 13248 13286 13288
+ 13259 1
+ 5 13274
= 13290 13291
spec 22 13253 12721
spec 13292 112 13293
subst 13268 13270 13249 13289 13294
refl 13264
law 13296
subst 13267 13263 13249 13295 13297
+ 13260 1
+ 5 13290
= 13299 13300
spec 22 13254 12721
spec 13301 112 13302
subst 13262 13264 13250 13298 13303
= 13242 12730
= 13241 1
+ 1 2139
* 3778 13307
+ 5 13257
* 3778 13309
= 13310 1
+ 13307 13307
+ 13309 13309
= 13313 1
+ 2139 13307
+ 1 13315
+ 13257 13309
+ 5 13317
= 13318 8
+ 13257 8
+ 5 13275
= 13320 13321
+ 13278 1
+ 5 13323
= 13281 13324
all 13325
spec 34 2139 3726
spec 13326 1 13327
spec 13322 2139 13328
refl 13316
law 13330
subst 13319 13315 13254 13329 13331
+ 13309 1
= 13333 13321
spec 22 2139 12721
spec 13334 13307 13335
subst 13314 13316 13255 13332 13336
* 51 13307
+ 13338 13338
* 51 13309
+ 13340 13340
= 13341 1
+ 13307 13338
+ 13309 13340
= 13344 13333
= 13340 1
* 51 2139
+ 55 13347
* 51 13257
+ 452 13349
= 13350 1
+ 1 13347
+ 5 13349
= 13353 8
spec 56 2139 3726
refl 13352
law 13356
subst 13354 13347 2139 13355 13357
+ 1 13349
= 13350 13359
refl 13348
law 13361
subst 13360 55 1 12767 13362
subst 13351 13352 13307 13358 13363
spec 13075 1 13076
spec 13074 2139 13365
subst 13346 13348 13307 13364 13366
refl 13343
law 13368
subst 13345 13338 13307 13367 13369
+ 1 13340
= 13341 13371
refl 13339
law 13373
subst 13372 13338 13307 13367 13374
subst 13342 13343 13312 13370 13375
spec 3802 13307 3809
subst 13311 13339 13312 13376 13377
subst 13311 13312 13255 13337 13378
* 3778 254
* 3778 687
= 13381 3800
= 687 1
+ 2139 1
+ 1 13257
= 13275 13385
spec 15 2139 3726
spec 13386 1 13387
= 687 13
= 313 1209
spec 66 17 3726
spec 13390 5 13391
refl 254
law 13393
subst 13389 69 2139 13392 13394
subst 13383 13384 13307 13388 13395
refl 13380
law 13397
subst 13382 254 13307 13396 13398
= 13241 690
refl 13239
law 13401
subst 13400 450 3778 3828 13402
subst 13306 13380 13308 13399 13403
subst 13306 13308 13255 13379 13404
subst 13305 13239 13255 13405 13245
subst 13252 13256 13250 13304 13406
subst 13251 13240 13250 13407 13245
+ 13253 12690
+ 13258 12792
= 13410 1
+ 1 13247
+ 1 13412
+ 2139 13413
+ 13257 127
+ 5 13415
+ 5 13416
+ 13257 13417
= 13418 1
+ 2139 13412
+ 1 13420
+ 13257 13416
+ 5 13422
= 13423 8
spec 13322 13247 13328
refl 13421
law 13426
subst 13424 13420 13249 13425 13427
spec 13322 13412 13328
subst 13419 13421 13250 13428 13429
+ 2139 12690
+ 2139 13431
+ 13257 12792
+ 13257 13433
= 13434 13275
= 13433 1
+ 2139 3756
+ 1 13437
+ 13257 12791
+ 5 13439
= 13440 8
spec 13322 112 13328
refl 13438
law 13443
subst 13441 13437 13412 13442 13444
spec 13322 3756 13328
subst 13436 13438 13413 13445 13446
refl 13432
law 13448
subst 13435 13431 13413 13447 13449
spec 13277 12690 13285
subst 13411 13432 13414 13450 13451
subst 13411 13414 13250 13430 13452
+ 13253 2600
+ 13258 12556
= 13455 13274
refl 13454
law 13457
subst 13456 2600 12690 12849 13458
+ 1 12556
= 13237 13460
= 12542 1
* 3730 5
* 3736 17
= 13464 1
+ 69 69
+ 279 279
= 13467 1
+ 2139 69
+ 13257 279
= 13470 13275
refl 13469
law 13472
subst 13471 69 2139 13392 13473
+ 1 279
= 13467 13475
refl 13466
law 13477
subst 13476 69 2139 13392 13478
subst 13468 13469 13253 13474 13479
* 3736 1
+ 313 313
= 13481 13482
* 3766 1
+ 12272 59
= 13484 13485
all 13486
spec 80 17 3726
spec 13487 17 13488
spec 13483 5 13489
subst 13465 13466 13253 13480 13490
* 1 17
= 12542 13492
refl 3232
law 13494
subst 13493 2720 3730 3832 13495
subst 13462 13463 13253 13491 13496
refl 12563
law 13498
subst 13461 3232 13253 13497 13499
subst 13238 13454 13409 13459 13500
subst 13238 13409 13250 13453 13501
subst 13238 13250 13240 13408 13502
subst 13238 13240 3235 13246 13503
mp 12564 13236 13504
intro 13505
mp 12567 12636 13506
intro 13507
mp 3210 3726 3726
intro 13509
intro 13510
mp 3212 3726 13511
intro 13512
dne 13513
mp 3210 13508 13514
intro 13515
mp 253 3726 3726
intro 13517
intro 13518
mp 3212 3726 13519
intro 13520
dne 13521
mp 253 13516 13522
intro 13523
mp 3213 13524 3726
mp 12555 3726 13525
intro 13526
gen 13527
mp 3215 12531 13528
intro 13529
dne 13530
intro 13531
intro 13532
intro 13533
gen 13534
gen 13535
gen 13536
gen 13537
mp 3253 12524 13538
intro 13539
* 127 750
s 13541
+ 13542 1
= 13543 3177
imp 13544 89
all 13545
imp 13546 89
+ 3182 13541
= 17 13548
imp 13549 89
all 13550
imp 13551 89
imp 13552 89
imp 13547 13553
imp 13554 89
imp 13555 89
imp 3174 13556
imp 13557 89
imp 13558 89
imp 466 13559
imp 13560 89
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
all 13565
imp 13566 89
= 169 1414
imp 13568 89
all 13569
imp 13570 89
imp 13571 1266
all 13572
all 13573
s 1001
* 13575 5
s 13576
= 358 13577
imp 13578 89
all 13579
imp 13580 89
* 1 13577
+ 13582 127
= 17 13583
imp 13584 89
all 13585
imp 13586 89
imp 13587 89
imp 13581 13588
imp 13589 89
imp 13590 89
imp 13574 13591
imp 13592 89
imp 13593 89
imp 466 13594
imp 13595 89
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
all 13600
imp 13601 89
= 380 13577
imp 13603 89
all 13604
imp 13605 89
+ 13582 112
= 17 13607
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
imp 13606 13612
imp 13613 89
imp 13614 89
imp 13574 13615
imp 13616 89
imp 13617 89
imp 466 13618
imp 13619 89
imp 13620 89
all 13621
imp 13622 89
imp 13623 89
all 13624
imp 13625 89
imp 13626 104
imp 13602 13627
= 169 1478
imp 13629 89
all 13630
imp 13631 89
imp 13632 2265
all 13633
all 13634
s 3167
* 13636 5
s 13637
= 358 13638
imp 13639 89
all 13640
imp 13641 89
* 1 13638
+ 13643 127
= 17 13644
imp 13645 89
all 13646
imp 13647 89
imp 13648 89
imp 13642 13649
imp 13650 89
imp 13651 89
imp 13635 13652
imp 13653 89
imp 13654 89
imp 466 13655
imp 13656 89
imp 13657 89
all 13658
imp 13659 89
imp 13660 89
all 13661
imp 13662 89
= 380 13638
imp 13664 89
all 13665
imp 13666 89
+ 13643 112
= 17 13668
imp 13669 89
all 13670
imp 13671 89
imp 13672 89
imp 13667 13673
imp 13674 89
imp 13675 89
imp 13635 13676
imp 13677 89
imp 13678 89
imp 466 13679
imp 13680 89
imp 13681 89
all 13682
imp 13683 89
imp 13684 89
all 13685
imp 13686 89
imp 13687 104
imp 13663 13688
all 13689
* 5 1469
s 13691
+ 13692 1
= 13693 491
imp 13694 89
all 13695
imp 13696 89
+ 496 13691
= 127 13698
imp 13699 89
all 13700
imp 13701 89
imp 13702 89
imp 13697 13703
imp 13704 89
imp 485 13705
imp 1162 13706
all 13707
all 13708
imp 13709 1233
imp 13710 89
imp 13711 89
imp 466 13712
imp 13713 89
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
all 13718
imp 13719 89
imp 13709 1197
imp 13721 89
imp 13722 89
imp 466 13723
imp 13724 89
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
all 13729
imp 13730 89
imp 13731 104
imp 13720 13732
all 13733
all 13734
spec 1249 112 3726
spec 13735 168 13736
spec 13690 1 13737
spec 13628 1921 13738
mp 3202 13739 3726
imp 2194 2281
imp 13741 89
imp 13742 89
imp 466 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
* 112 757
s 13752
+ 13753 1
= 13754 13577
imp 13755 89
all 13756
imp 13757 89
+ 13582 13752
= 17 13759
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
imp 13758 13764
imp 13765 89
imp 13766 89
imp 13574 13767
imp 13768 89
imp 13769 89
imp 466 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
imp 13775 89
all 13776
imp 13777 89
imp 13751 13778
imp 895 2265
all 13780
all 13781
imp 13782 989
imp 13783 89
imp 13784 89
imp 466 13785
imp 13786 89
imp 13787 89
all 13788
imp 13789 89
imp 13790 89
all 13791
imp 13792 89
imp 1005 2265
all 13794
all 13795
* 112 902
s 13797
+ 13798 1
= 13799 1014
imp 13800 89
all 13801
imp 13802 89
+ 1019 13797
= 17 13804
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
imp 13803 13809
imp 13810 89
imp 13811 89
imp 13796 13812
imp 13813 89
imp 13814 89
imp 466 13815
imp 13816 89
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
all 13821
imp 13822 89
imp 13793 13823
all 13824
spec 1042 112 3726
spec 13825 17 13826
spec 13779 5 13827
mp 1244 13828 3726
mp 13567 13740 13829
intro 13830
intro 13831
gen 13832
gen 13833
gen 13834
gen 13835
mp 3209 13540 13836
intro 13837
mp 3149 3726 3726
intro 13839
intro 13840
mp 3151 3726 13841
intro 13842
dne 13843
mp 3146 3726 3726
intro 13845
intro 13846
mp 3148 13844 13847
intro 13848
dne 13849
mp 3143 3726 3726
intro 13851
intro 13852
mp 3145 13850 13853
intro 13854
dne 13855
mp 3140 3726 3726
intro 13857
intro 13858
mp 3142 13856 13859
intro 13860
dne 13861
mp 3137 3726 3726
intro 13863
intro 13864
mp 3139 13862 13865
intro 13866
dne 13867
mp 2860 13868 3726
mp 2635 13869 3726
mp 2544 13870 3726
mp 2540 13871 3726
subst 1748 1 750 13872 4070
mp 3116 3726 3726
intro 13874
intro 13875
mp 3118 3726 13876
intro 13877
dne 13878
mp 3113 3726 3726
intro 13880
intro 13881
mp 3115 13879 13882
intro 13883
dne 13884
mp 3110 3726 3726
intro 13886
intro 13887
mp 3112 13885 13888
intro 13889
dne 13890
mp 3107 3726 3726
intro 13892
intro 13893
mp 3109 13891 13894
intro 13895
dne 13896
mp 3104 3726 3726
intro 13898
intro 13899
mp 3106 13897 13900
intro 13901
dne 13902
mp 2860 13903 3726
mp 2635 13904 3726
mp 2544 13905 3726
mp 2540 13906 3726
subst 402 750 1 13873 13907
intro 13908
imp 614 1766
imp 848 13910
spec 214 17 3726
spec 13911 51 13912
mp 1953 13913 3726
= 0 17
imp 13915 89
= 2 112
imp 13917 89
all 13918
imp 13919 89
imp 4798 223
imp 97 13921
spec 210 0 3726
spec 13922 17 13923
spec 97 17 3726
mp 13920 13924 13925
subst 191 0 17 3726 4793
mp 268 3726 13927
intro 13928
mp 13916 13926 13929
mp 274 13914 13930
mp 2540 13909 13931
mp 104 3726 13932
intro 13933
mp 3134 3726 3726
intro 13935
intro 13936
mp 3139 13862 13937
intro 13938
dne 13939
mp 2860 13940 3726
mp 2635 13941 3726
mp 2544 13942 3726
mp 268 13943 3726
subst 1748 1 757 13944 4070
mp 3101 3726 3726
intro 13946
intro 13947
mp 3106 13897 13948
intro 13949
dne 13950
mp 2860 13951 3726
mp 2635 13952 3726
mp 2544 13953 3726
mp 268 13954 3726
subst 402 757 1 13945 13955
mp 104 3726 13956
intro 13957
mp 5162 13934 13958
intro 13959
dne 13960
intro 13961
imp 2296 6399
imp 12965 13963
spec 214 112 3726
spec 13964 51 13965
mp 2008 13966 3726
= 0 112
imp 13968 89
= 2 127
imp 13970 89
all 13971
imp 13972 89
spec 13922 112 13923
spec 97 112 3726
mp 13973 13974 13975
subst 191 0 112 3726 4793
mp 1328 3726 13977
intro 13978
mp 13969 13976 13979
mp 610 13967 13980
mp 2544 13962 13981
mp 104 3726 13982
intro 13983
mp 3131 3726 3726
intro 13985
intro 13986
mp 3142 13856 13987
intro 13988
dne 13989
mp 2860 13990 3726
mp 2635 13991 3726
mp 1328 13992 3726
mp 2540 13993 3726
subst 1748 1 902 13994 4070
mp 3098 3726 3726
intro 13996
intro 13997
mp 3109 13891 13998
intro 13999
dne 14000
mp 2860 14001 3726
mp 2635 14002 3726
mp 1328 14003 3726
mp 2540 14004 3726
subst 402 902 1 13995 14005
intro 14006
mp 2540 14007 13931
mp 104 3726 14008
intro 14009
mp 3127 3726 3726
intro 14011
intro 14012
mp 3145 13850 14013
intro 14014
dne 14015
mp 2860 14016 3726
mp 2635 14017 3726
mp 1328 14018 3726
mp 268 14019 3726
subst 1748 1 935 14020 4070
mp 3093 3726 3726
intro 14022
intro 14023
mp 3112 13885 14024
intro 14025
dne 14026
mp 2860 14027 3726
mp 2635 14028 3726
mp 1328 14029 3726
mp 268 14030 3726
subst 402 935 1 14021 14031
mp 104 3726 14032
intro 14033
mp 5162 14010 14034
intro 14035
dne 14036
mp 104 3726 14037
intro 14038
mp 2636 13984 14039
intro 14040
dne 14041
mp 104 3726 14042
intro 14043
mp 3123 3726 3726
intro 14045
intro 14046
mp 3148 13844 14047
intro 14048
dne 14049
mp 1446 14050 3726
subst 1748 1 3086 14051 4070
mp 3088 3726 3726
intro 14053
intro 14054
mp 3115 13879 14055
intro 14056
dne 14057
mp 1446 14058 3726
subst 402 3086 1 14052 14059
mp 104 3726 14060
intro 14061
mp 2635 14044 14062
intro 14063
dne 14064
mp 104 3726 14065
intro 14066
mp 3121 3726 3726
intro 14068
intro 14069
mp 3151 3726 14070
intro 14071
dne 14072
mp 1445 14073 3726
subst 1748 1 3083 14074 4070
mp 3085 3726 3726
intro 14076
intro 14077
mp 3118 3726 14078
intro 14079
dne 14080
mp 1445 14081 3726
subst 402 3083 1 14075 14082
mp 104 3726 14083
intro 14084
mp 2860 14067 14085
intro 14086
dne 14087
intro 14088
intro 14089
intro 14090
intro 14091
gen 14092
gen 14093
gen 14094
gen 14095
gen 14096
gen 14097
gen 14098
gen 14099
gen 14100
gen 14101
mp 3166 13838 14102
intro 14103
+ 12195 750
= 1 14105
imp 1689 14106
= 1754 3042
imp 14108 89
all 14109
imp 14110 89
imp 14111 89
imp 1753 14112
imp 14113 89
imp 1695 14114
imp 14115 89
imp 14107 14116
imp 14117 89
= 1 3042
imp 1689 14119
= 1754 3558
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
imp 1753 14125
imp 14126 89
imp 1695 14127
imp 14128 89
imp 14120 14129
imp 14130 89
imp 14131 2560
+ 1868 902
= 1 14133
imp 1689 14134
+ 2720 935
= 1754 14136
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
imp 1753 14141
imp 14142 89
imp 1695 14143
imp 14144 89
imp 14135 14145
imp 14146 89
imp 14147 2637
all 14148
imp 12399 14149
spec 2736 750 3726
spec 14150 1416 14151
mp 7479 14152 3726
spec 14132 1 14153
imp 1689 104
= 2617 5
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
imp 2616 14160
imp 14161 89
imp 1695 14162
imp 14163 89
imp 14155 14164
imp 14165 89
imp 2692 269
+ 3782 1
= 14168 3042
imp 14169 89
imp 2701 14170
imp 14171 89
imp 14172 89
all 14173
imp 14174 89
imp 2697 14175
imp 14176 89
imp 14167 14177
imp 14178 89
= 2702 3558
imp 14180 89
imp 2701 14181
imp 14182 89
imp 14183 89
all 14184
imp 14185 89
imp 2697 14186
imp 14187 89
imp 2693 14188
imp 14189 89
imp 14190 14119
spec 2715 14105 3726
spec 14191 5 14192
= 12230 3558
imp 14194 89
imp 336 14195
imp 14196 89
imp 14197 89
all 14198
imp 14199 89
imp 223 14200
imp 14201 89
imp 12229 14202
imp 14203 89
imp 2981 1119
imp 14205 89
imp 14206 89
imp 466 14207
imp 14208 89
imp 14209 89
all 14210
imp 14211 89
imp 14212 89
all 14213
imp 14214 89
imp 14215 1131
spec 1133 450 3726
spec 14216 17 14217
mp 3040 14218 3726
subst 14204 17 51 14219 3726
mp 14179 14193 14220
subst 14166 5 14105 14221 3726
mp 14118 14154 14222
subst 1748 1 750 14223 4070
= 750 2856
imp 4970 14225
imp 2593 14226
= 757 51
= 750 1639
imp 14228 14229
imp 2593 14230
= 902 51
= 750 2789
imp 4970 14233
imp 14232 14234
= 750 1648
imp 14228 14236
imp 14232 14237
imp 14238 89
imp 14235 14239
imp 14240 89
imp 14241 89
imp 14231 14242
imp 14243 89
imp 14244 89
imp 14227 14245
imp 14246 89
= 112 2856
imp 4970 14248
imp 2593 14249
= 112 1639
imp 14228 14251
imp 2593 14252
= 112 2789
imp 4970 14254
imp 14232 14255
= 112 1648
imp 14228 14257
imp 14232 14258
imp 14259 89
imp 14256 14260
imp 14261 89
imp 14262 89
imp 14253 14263
imp 14264 89
imp 14265 89
imp 14250 14266
imp 14267 89
= 127 2852
imp 2593 14269
imp 5235 14270
= 127 2856
imp 14232 14272
imp 5235 14273
= 935 51
= 127 1639
imp 2593 14276
imp 14275 14277
= 127 2789
imp 14232 14279
imp 14275 14280
imp 14281 89
imp 14278 14282
imp 14283 89
imp 14284 89
imp 14274 14285
imp 14286 89
imp 14287 89
imp 14271 14288
imp 14289 89
imp 2593 2867
imp 5235 14291
imp 14232 2872
imp 5235 14293
imp 2593 2877
imp 14275 14295
imp 14232 5167
imp 14275 14297
imp 14298 89
imp 14296 14299
imp 14300 89
imp 14301 89
imp 14294 14302
imp 14303 89
imp 14304 89
imp 14292 14305
imp 14306 89
imp 14307 6399
imp 14290 14308
imp 12404 14309
imp 12447 14310
+ 1469 1
= 14312 51
imp 14313 89
all 14314
imp 14315 89
= 5 2861
imp 5235 14317
imp 2961 14318
= 5 2852
imp 14275 14320
imp 2961 14321
= 1416 51
= 5 2856
imp 5235 14324
imp 14323 14325
= 5 1639
imp 14275 14327
imp 14323 14328
imp 14329 89
imp 14326 14330
imp 14331 89
imp 14332 89
imp 14322 14333
imp 14334 89
imp 14335 89
imp 14319 14336
imp 14337 89
imp 5235 2862
imp 2961 14339
imp 14275 2867
imp 2961 14341
imp 5235 2872
imp 14323 14343
imp 14275 2877
imp 14323 14345
imp 14346 89
imp 14344 14347
imp 14348 89
imp 14349 89
imp 14342 14350
imp 14351 89
imp 14352 89
imp 14340 14353
imp 14354 89
imp 14355 104
imp 14338 14356
imp 12447 14357
imp 14316 14358
all 14359
+ 1390 1
= 14361 51
imp 14362 89
all 14363
imp 14364 89
= 5 3403
imp 268 14366
imp 5550 14367
imp 2540 14317
imp 5550 14369
= 1469 51
imp 268 14320
imp 14371 14372
imp 2540 14324
imp 14371 14374
imp 14375 89
imp 14373 14376
imp 14377 89
imp 14378 89
imp 14370 14379
imp 14380 89
imp 14381 89
imp 14368 14382
imp 14383 89
imp 268 3404
imp 5550 14385
imp 2540 2862
imp 5550 14387
imp 268 2867
imp 14371 14389
imp 2540 2872
imp 14371 14391
imp 14392 89
imp 14390 14393
imp 14394 89
imp 14395 89
imp 14388 14396
imp 14397 89
imp 14398 89
imp 14386 14399
imp 14400 89
imp 14401 104
imp 14384 14402
imp 1953 14403
imp 14365 14404
all 14405
all 14406
= 5 5886
imp 268 14408
imp 1328 14409
imp 2540 14366
imp 1328 14411
imp 268 14317
imp 2544 14413
imp 2540 14320
imp 2544 14415
imp 14416 89
imp 14414 14417
imp 14418 89
imp 14419 89
imp 14412 14420
imp 14421 89
imp 14422 89
imp 14410 14423
imp 14424 89
imp 268 5887
imp 1328 14426
imp 2540 3404
imp 1328 14428
imp 268 2862
imp 2544 14430
imp 2540 2867
imp 2544 14432
imp 14433 89
imp 14431 14434
imp 14435 89
imp 14436 89
imp 14429 14437
imp 14438 89
imp 14439 89
imp 14427 14440
imp 14441 89
imp 14442 104
imp 14425 14443
imp 1953 14444
imp 2008 14445
all 14446
all 14447
all 14448
= 5 5992
imp 268 14450
imp 1328 14451
imp 2540 14408
imp 1328 14453
imp 2544 14367
imp 14455 2551
imp 14456 89
imp 14457 89
imp 14454 14458
imp 14459 89
imp 14460 89
imp 14452 14461
imp 14462 89
imp 268 5993
imp 1328 14464
imp 2540 5887
imp 1328 14466
imp 2544 14385
imp 14468 2572
imp 14469 89
imp 14470 89
imp 14467 14471
imp 14472 89
imp 14473 89
imp 14465 14474
imp 14475 89
imp 14476 104
imp 14463 14477
imp 1953 14478
imp 2008 14479
all 14480
all 14481
all 14482
all 14483
= 5 6064
imp 268 14485
imp 1328 14486
imp 2540 14450
imp 1328 14488
imp 14489 2554
imp 14490 89
imp 14491 89
imp 14487 14492
imp 14493 89
imp 268 6065
imp 1328 14495
imp 2540 5993
imp 1328 14497
imp 14498 2575
imp 14499 89
imp 14500 89
imp 14496 14501
imp 14502 89
imp 14503 104
imp 14494 14504
imp 1953 14505
imp 2008 14506
all 14507
all 14508
all 14509
all 14510
all 14511
imp 268 9437
imp 1328 14513
imp 14514 2557
imp 14515 89
imp 1328 9389
imp 14517 2578
imp 14518 89
imp 14519 104
imp 14516 14520
imp 1953 14521
imp 2008 14522
all 14523
all 14524
all 14525
all 14526
all 14527
all 14528
spec 2591 2856 3726
spec 14529 1639 14530
spec 14512 2789 14531
spec 14484 1648 14532
spec 14449 902 14533
spec 14407 757 14534
spec 14360 112 14535
spec 14311 750 14536
mp 12404 14537 3726
mp 12399 14538 3726
= 3558 0
= 112 10225
imp 14540 14541
= 3042 0
* 2789 902
= 112 14544
imp 14543 14545
imp 14540 89
imp 14543 89
imp 14548 14250
imp 14547 14549
imp 14548 14253
imp 14547 14551
imp 14548 14256
imp 14547 14553
imp 14548 14259
imp 14547 14555
imp 14556 89
imp 14554 14557
imp 14558 89
imp 14559 89
imp 14552 14560
imp 14561 89
imp 14562 89
imp 14550 14563
imp 14564 89
imp 14565 89
imp 14546 14566
imp 14567 89
imp 14568 89
imp 14542 14569
imp 14570 89
= 757 3042
imp 1689 14572
= 8340 3558
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
imp 8339 14578
imp 14579 89
imp 1695 14580
imp 14581 89
imp 14573 14582
imp 14583 89
= 902 3558
imp 1689 14585
= 8452 7379
imp 14587 89
all 14588
imp 14589 89
imp 14590 89
imp 8451 14591
imp 14592 89
imp 1695 14593
imp 14594 89
imp 14586 14595
imp 14596 89
= 935 7379
imp 1689 14598
= 8578 2926
imp 14600 89
all 14601
imp 14602 89
imp 14603 89
imp 8577 14604
imp 14605 89
imp 1695 14606
imp 14607 89
imp 14599 14608
imp 14609 89
= 7379 0
= 1 10373
imp 14611 14612
* 1639 935
= 1 14614
imp 14540 14615
imp 14611 89
imp 14547 14292
imp 14617 14618
imp 14547 14294
imp 14617 14620
imp 14547 14296
imp 14617 14622
imp 14547 14298
imp 14617 14624
imp 14625 89
imp 14623 14626
imp 14627 89
imp 14628 89
imp 14621 14629
imp 14630 89
imp 14631 89
imp 14619 14632
imp 14633 89
imp 14634 89
imp 14616 14635
imp 14636 89
imp 14637 89
imp 14613 14638
imp 14639 89
imp 14640 14307
imp 14597 14641
imp 14610 14642
imp 7100 14643
= 1416 2926
imp 1689 14645
= 8693 2913
imp 14647 89
all 14648
imp 14649 89
imp 14650 89
imp 8692 14651
imp 14652 89
imp 1695 14653
imp 14654 89
imp 14646 14655
imp 14656 89
= 5 7379
imp 1689 14658
= 2617 2926
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
imp 2616 14664
imp 14665 89
imp 1695 14666
imp 14667 89
imp 14659 14668
imp 14669 89
= 2926 0
imp 14671 2854
* 2856 1416
= 1 14673
imp 14611 14674
imp 14671 89
imp 2961 2863
imp 14617 14677
imp 14676 14678
imp 2961 2868
imp 14617 14680
imp 14676 14681
imp 14323 2873
imp 14617 14683
imp 14676 14684
imp 14323 2878
imp 14617 14686
imp 14676 14687
imp 14688 89
imp 14685 14689
imp 14690 89
imp 14691 89
imp 14682 14692
imp 14693 89
imp 14694 89
imp 14679 14695
imp 14696 89
imp 14697 89
imp 14675 14698
imp 14699 89
imp 14700 89
imp 14672 14701
imp 14702 89
imp 14686 89
imp 14683 14704
imp 14705 89
imp 14706 89
imp 14680 14707
imp 14708 89
imp 14709 89
imp 14677 14710
imp 14711 89
imp 14703 14712
imp 14670 14713
imp 14657 14714
imp 7183 14715
all 14716
= 17 2913
imp 1689 14718
= 2600 3452
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
imp 2599 14724
imp 14725 89
imp 1695 14726
imp 14727 89
imp 14719 14728
imp 14729 89
= 5 2926
imp 1689 14731
= 2617 2913
imp 14733 89
all 14734
imp 14735 89
imp 14736 89
imp 2616 14737
imp 14738 89
imp 1695 14739
imp 14740 89
imp 14732 14741
imp 14742 89
= 2913 0
imp 14744 3398
imp 14671 3401
imp 14744 89
imp 14676 3406
imp 14747 14748
imp 14676 3410
imp 14747 14750
imp 14676 3414
imp 14747 14752
imp 14676 3418
imp 14747 14754
imp 14755 89
imp 14753 14756
imp 14757 89
imp 14758 89
imp 14751 14759
imp 14760 89
imp 14761 89
imp 14749 14762
imp 14763 89
imp 14764 89
imp 14746 14765
imp 14766 89
imp 14767 89
imp 14745 14768
imp 14769 89
imp 3418 89
imp 3414 14771
imp 14772 89
imp 14773 89
imp 3410 14774
imp 14775 89
imp 14776 89
imp 3406 14777
imp 14778 89
imp 14770 14779
imp 14743 14780
imp 14730 14781
imp 7257 14782
all 14783
all 14784
= 17 3452
imp 1689 14786
= 2600 6485
imp 14788 89
all 14789
imp 14790 89
imp 14791 89
imp 2599 14792
imp 14793 89
imp 1695 14794
imp 14795 89
imp 14787 14796
imp 14797 89
= 3452 0
imp 14799 5881
imp 1328 5884
imp 14799 89
imp 2636 5889
imp 14802 14803
imp 2636 5893
imp 14802 14805
imp 2636 5896
imp 14802 14807
imp 2636 5899
imp 14802 14809
imp 14810 89
imp 14808 14811
imp 14812 89
imp 14813 89
imp 14806 14814
imp 14815 89
imp 14816 89
imp 14804 14817
imp 14818 89
imp 14819 89
imp 14801 14820
imp 14821 89
imp 14822 89
imp 14800 14823
imp 14824 89
imp 5899 89
imp 5896 14826
imp 14827 89
imp 14828 89
imp 5893 14829
imp 14830 89
imp 14831 89
imp 5889 14832
imp 14833 89
imp 14825 14834
imp 2628 14835
imp 14798 14836
imp 7319 14837
all 14838
all 14839
all 14840
= 5992 0
imp 1446 5987
imp 1328 5990
imp 2636 5995
imp 2635 14845
imp 2636 5999
imp 2635 14847
imp 2636 6002
imp 2635 14849
imp 2636 6005
imp 2635 14851
imp 14852 89
imp 14850 14853
imp 14854 89
imp 14855 89
imp 14848 14856
imp 14857 89
imp 14858 89
imp 14846 14859
imp 14860 89
imp 14861 89
imp 14844 14862
imp 14863 89
imp 14864 89
imp 14843 14865
imp 14866 89
imp 6005 89
imp 6002 14868
imp 14869 89
imp 14870 89
imp 5999 14871
imp 14872 89
imp 14873 89
imp 5995 14874
imp 14875 89
imp 14867 14876
imp 2628 14877
imp 2611 14878
imp 14842 14879
all 14880
all 14881
all 14882
all 14883
= 6064 0
imp 1446 6059
imp 1328 6062
imp 2636 6067
imp 2635 14888
imp 2636 6071
imp 2635 14890
imp 2636 6074
imp 2635 14892
imp 14893 2655
imp 14894 89
imp 14895 89
imp 14891 14896
imp 14897 89
imp 14898 89
imp 14889 14899
imp 14900 89
imp 14901 89
imp 14887 14902
imp 14903 89
imp 14904 89
imp 14886 14905
imp 14906 89
imp 6074 2670
imp 14908 89
imp 14909 89
imp 6071 14910
imp 14911 89
imp 14912 89
imp 6067 14913
imp 14914 89
imp 14907 14915
imp 2628 14916
imp 2611 14917
imp 14885 14918
all 14919
all 14920
all 14921
all 14922
all 14923
= 6814 0
imp 1446 6809
imp 2636 6817
imp 2635 14927
imp 2636 6821
imp 2635 14929
imp 14930 2658
imp 14931 89
imp 14932 89
imp 14928 14933
imp 14934 89
imp 14935 89
imp 2634 14936
imp 14937 89
imp 14938 89
imp 14926 14939
imp 14940 89
imp 6821 2673
imp 14942 89
imp 14943 89
imp 6817 14944
imp 14945 89
imp 14941 14946
imp 2628 14947
imp 2611 14948
imp 14925 14949
all 14950
all 14951
all 14952
all 14953
all 14954
all 14955
= 6939 0
imp 2636 6942
imp 2635 14958
imp 14959 2661
imp 14960 89
imp 14961 89
imp 2634 14962
imp 14963 89
imp 14964 89
imp 2631 14965
imp 14966 89
imp 6942 2676
imp 14968 89
imp 14967 14969
imp 2628 14970
imp 2611 14971
imp 14957 14972
all 14973
all 14974
all 14975
all 14976
all 14977
all 14978
all 14979
spec 2690 2856 3726
spec 14980 1639 14981
spec 14956 2789 14982
spec 14924 1648 14983
spec 14884 3558 14984
spec 14841 3042 14985
spec 14785 902 14986
spec 14717 757 14987
spec 14644 112 14988
mp 7010 14989 3726
= 3558 3558
imp 14991 89
imp 8451 14992
imp 14993 89
+ 4238 1
= 14995 7379
imp 14996 89
imp 1753 14997
imp 14998 89
= 1 7379
imp 1689 15000
= 1754 2926
imp 15002 89
all 15003
imp 15004 89
imp 15005 89
imp 1753 15006
imp 15007 89
imp 1695 15008
imp 15009 89
imp 15001 15010
imp 15011 89
imp 14999 15012
= 4207 2926
imp 15014 89
imp 1753 15015
imp 15016 89
= 1 2926
imp 1689 15018
= 1754 2913
imp 15020 89
all 15021
imp 15022 89
imp 15023 89
imp 1753 15024
imp 15025 89
imp 1695 15026
imp 15027 89
imp 15019 15028
imp 15029 89
imp 15017 15030
all 15031
= 254 2913
imp 15033 89
imp 253 15034
imp 15035 89
= 1 2913
imp 268 15037
= 314 3452
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
imp 253 15043
imp 15044 89
imp 274 15045
imp 15046 89
imp 15038 15047
imp 15048 89
imp 15036 15049
all 15050
all 15051
spec 329 3558 3726
spec 15052 450 15053
spec 15032 1390 15054
spec 15013 902 15055
= 12443 5
imp 15057 89
all 15058
imp 15059 89
= 5020 6
imp 15061 89
all 15062
imp 15063 89
imp 15060 15064
spec 175 902 3726
spec 15065 51 15066
mp 12404 15067 3726
mp 8451 3726 15068
refl 3558
law 15070
mp 14991 15069 15071
intro 15072
mp 14994 15056 15073
mp 14597 14990 15074
= 3042 3042
imp 15076 89
imp 8339 15077
imp 15078 89
+ 3557 1
= 15080 3558
imp 15081 89
imp 1753 15082
imp 15083 89
= 1 3558
imp 1689 15085
= 1754 7379
imp 15087 89
all 15088
imp 15089 89
imp 15090 89
imp 1753 15091
imp 15092 89
imp 1695 15093
imp 15094 89
imp 15086 15095
imp 15096 89
imp 15084 15097
= 4207 7379
imp 15099 89
imp 1753 15100
imp 15101 89
imp 15102 15012
all 15103
= 254 2926
imp 15105 89
imp 253 15106
imp 15107 89
imp 268 15018
= 314 2913
imp 15110 89
all 15111
imp 15112 89
imp 15113 89
imp 253 15114
imp 15115 89
imp 274 15116
imp 15117 89
imp 15109 15118
imp 15119 89
imp 15108 15120
all 15121
all 15122
spec 329 3042 3726
spec 15123 450 15124
spec 15104 1469 15125
spec 15098 757 15126
= 12400 5
imp 15128 89
all 15129
imp 15130 89
= 2738 6
imp 15132 89
all 15133
imp 15134 89
imp 15131 15135
spec 175 757 3726
spec 15136 51 15137
mp 12399 15138 3726
mp 8339 3726 15139
refl 3042
law 15141
mp 15076 15140 15142
intro 15143
mp 15079 15127 15144
mp 14584 15075 15145
= 112 935
imp 1689 15147
= 1701 1416
imp 15149 89
all 15150
imp 15151 89
imp 15152 89
imp 1699 15153
imp 15154 89
imp 1695 15155
imp 15156 89
imp 15148 15157
imp 15158 89
imp 2692 5235
* 51 1416
+ 15161 1
= 15162 1416
imp 15163 89
imp 2701 15164
imp 15165 89
imp 15166 89
all 15167
imp 15168 89
imp 2697 15169
imp 15170 89
imp 15160 15171
imp 15172 89
imp 2692 14543
* 51 3558
+ 15175 1
= 15176 3558
imp 15177 89
imp 2701 15178
imp 15179 89
imp 15180 89
all 15181
imp 15182 89
imp 2697 15183
imp 15184 89
imp 15174 15185
imp 15186 89
imp 2692 14540
* 51 7379
+ 15189 1
= 15190 7379
imp 15191 89
imp 2701 15192
imp 15193 89
imp 15194 89
all 15195
imp 15196 89
imp 2697 15197
imp 15198 89
imp 15188 15199
imp 15200 89
imp 2981 509
imp 15202 89
imp 15203 89
imp 466 15204
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
imp 15209 89
all 15210
imp 15211 89
imp 2692 14611
* 51 2926
+ 15214 1
= 15215 2926
imp 15216 89
imp 2701 15217
imp 15218 89
imp 15219 89
all 15220
imp 15221 89
imp 2697 15222
imp 15223 89
imp 15213 15224
imp 15225 89
imp 2692 2961
* 51 1469
+ 15228 1
= 15229 1469
imp 15230 89
imp 2701 15231
imp 15232 89
imp 15233 89
all 15234
imp 15235 89
imp 2697 15236
imp 15237 89
imp 15227 15238
imp 15239 89
imp 1689 2962
= 1754 1469
imp 15242 89
all 15243
imp 15244 89
imp 15245 89
imp 1753 15246
imp 15247 89
imp 1695 15248
imp 15249 89
imp 15241 15250
imp 15251 89
imp 15252 14640
imp 14597 15253
imp 14610 15254
imp 15240 15255
imp 15201 15256
imp 15226 15257
imp 15212 15258
imp 2692 14671
* 51 2913
+ 15261 1
= 15262 2913
imp 15263 89
imp 2701 15264
imp 15265 89
imp 15266 89
all 15267
imp 15268 89
imp 2697 15269
imp 15270 89
imp 15260 15271
imp 15272 89
imp 2692 5550
* 51 1390
+ 15275 1
= 15276 1390
imp 15277 89
imp 2701 15278
imp 15279 89
imp 15280 89
all 15281
imp 15282 89
imp 2697 15283
imp 15284 89
imp 15274 15285
imp 15286 89
imp 1689 3667
= 1754 1390
imp 15289 89
all 15290
imp 15291 89
imp 15292 89
imp 1753 15293
imp 15294 89
imp 1695 15295
imp 15296 89
imp 15288 15297
imp 15298 89
imp 15299 14703
imp 14670 15300
imp 14657 15301
imp 15287 15302
imp 15226 15303
imp 15273 15304
imp 15212 15305
all 15306
imp 2692 14744
* 51 3452
+ 15309 1
= 15310 3452
imp 15311 89
imp 2701 15312
imp 15313 89
imp 15314 89
all 15315
imp 15316 89
imp 2697 15317
imp 15318 89
imp 15308 15319
imp 15320 89
imp 2692 5698
* 51 1648
+ 15323 1
= 15324 1648
imp 15325 89
imp 2701 15326
imp 15327 89
imp 15328 89
all 15329
imp 15330 89
imp 2697 15331
imp 15332 89
imp 15322 15333
imp 15334 89
imp 10178 14770
imp 14743 15336
imp 14730 15337
imp 15335 15338
imp 15273 15339
imp 15321 15340
imp 15212 15341
all 15342
all 15343
imp 2692 14799
* 51 6485
+ 15346 1
= 15347 6485
imp 15348 89
imp 2701 15349
imp 15350 89
imp 15351 89
all 15352
imp 15353 89
imp 2697 15354
imp 15355 89
imp 15345 15356
imp 15357 89
imp 2692 1328
* 51 127
+ 15360 1
= 15361 2789
imp 15362 89
imp 2701 15363
imp 15364 89
imp 15365 89
all 15366
imp 15367 89
imp 2697 15368
imp 15369 89
imp 15359 15370
imp 15371 89
= 5 2913
imp 1689 15373
= 2617 3452
imp 15375 89
all 15376
imp 15377 89
imp 15378 89
imp 2616 15379
imp 15380 89
imp 1695 15381
imp 15382 89
imp 15374 15383
imp 15384 89
imp 14744 5884
imp 14747 5889
imp 14802 15387
imp 14747 5893
imp 14802 15389
imp 14747 5896
imp 14802 15391
imp 14747 5899
imp 14802 15393
imp 15394 89
imp 15392 15395
imp 15396 89
imp 15397 89
imp 15390 15398
imp 15399 89
imp 15400 89
imp 15388 15401
imp 15402 89
imp 15403 89
imp 15386 15404
imp 15405 89
imp 15406 89
imp 14800 15407
imp 15408 89
imp 2851 15409
imp 15385 15410
imp 14798 15411
imp 15372 15412
imp 15321 15413
imp 15358 15414
imp 15212 15415
all 15416
all 15417
all 15418
= 6485 0
imp 2692 15420
* 51 7412
+ 15422 1
= 15423 7412
imp 15424 89
imp 2701 15425
imp 15426 89
imp 15427 89
all 15428
imp 15429 89
imp 2697 15430
imp 15431 89
imp 15421 15432
imp 15433 89
imp 2692 1446
* 51 359
+ 15436 1
= 15437 6485
imp 15438 89
imp 2701 15439
imp 15440 89
imp 15441 89
all 15442
imp 15443 89
imp 2697 15444
imp 15445 89
imp 15435 15446
imp 15447 89
= 15361 1639
imp 15449 89
imp 2701 15450
imp 15451 89
imp 15452 89
all 15453
imp 15454 89
imp 2697 15455
imp 15456 89
imp 15359 15457
imp 15458 89
= 17 6485
imp 1689 15460
= 2600 7412
imp 15462 89
all 15463
imp 15464 89
imp 15465 89
imp 2599 15466
imp 15467 89
imp 1695 15468
imp 15469 89
imp 15461 15470
imp 15471 89
imp 15420 5987
imp 15420 89
imp 15474 5996
imp 15474 6000
imp 15474 6003
imp 15474 6006
imp 15478 89
imp 15477 15479
imp 15480 89
imp 15481 89
imp 15476 15482
imp 15483 89
imp 15484 89
imp 15475 15485
imp 15486 89
imp 15487 89
imp 5991 15488
imp 15489 89
imp 15490 89
imp 15473 15491
imp 15492 89
imp 2851 15493
imp 2839 15494
imp 15472 15495
imp 15459 15496
imp 15448 15497
imp 15434 15498
imp 15212 15499
all 15500
all 15501
all 15502
all 15503
imp 2692 1445
+ 11057 1
= 15506 7480
imp 15507 89
imp 2701 15508
imp 15509 89
imp 15510 89
all 15511
imp 15512 89
imp 2697 15513
imp 15514 89
imp 15505 15515
imp 15516 89
= 15437 7412
imp 15518 89
imp 2701 15519
imp 15520 89
imp 15521 89
all 15522
imp 15523 89
imp 2697 15524
imp 15525 89
imp 15435 15526
imp 15527 89
= 15361 2856
imp 15529 89
imp 2701 15530
imp 15531 89
imp 15532 89
all 15533
imp 15534 89
imp 2697 15535
imp 15536 89
imp 15359 15537
imp 15538 89
imp 15539 6097
imp 15528 15540
imp 15517 15541
imp 15212 15542
all 15543
all 15544
all 15545
all 15546
all 15547
= 2738 453
imp 15549 89
all 15550
imp 15551 89
+ 458 935
= 17 15553
imp 15554 89
all 15555
imp 15556 89
imp 15557 89
imp 15552 15558
imp 15559 89
imp 15560 89
imp 2981 15561
imp 15562 89
imp 15563 89
imp 466 15564
imp 15565 89
imp 15566 89
all 15567
imp 15568 89
imp 15569 89
all 15570
imp 15571 89
= 2774 8434
imp 15573 89
imp 2772 15574
imp 15575 89
imp 15576 89
all 15577
imp 15578 89
imp 2768 15579
imp 15580 89
imp 2764 15581
imp 15582 89
= 2788 7480
imp 15584 89
imp 2772 15585
imp 15586 89
imp 15587 89
all 15588
imp 15589 89
imp 2768 15590
imp 15591 89
imp 2786 15592
imp 15593 89
imp 15594 7591
imp 15583 15595
imp 15572 15596
all 15597
all 15598
all 15599
all 15600
all 15601
all 15602
= 2774 8560
imp 15604 89
imp 2772 15605
imp 15606 89
imp 15607 89
all 15608
imp 15609 89
imp 2768 15610
imp 15611 89
imp 2764 15612
imp 15613 89
= 2788 8434
imp 15615 89
imp 2772 15616
imp 15617 89
imp 15618 89
all 15619
imp 15620 89
imp 2768 15621
imp 15622 89
imp 2786 15623
imp 15624 89
imp 6057 6972
imp 15625 15626
imp 15614 15627
imp 2762 15628
all 15629
all 15630
all 15631
all 15632
all 15633
all 15634
all 15635
spec 15636 0 3726
spec 15603 51 15637
spec 15548 3558 15638
spec 15504 3042 15639
spec 15419 935 15640
spec 15344 902 15641
spec 15307 757 15642
spec 15259 112 15643
spec 520 450 3726
mp 15212 15644 15645
+ 15175 0
= 15647 3558
imp 15648 89
imp 2697 15649
imp 15650 89
imp 15194 15226
= 2702 2926
imp 15653 89
imp 2701 15654
imp 15655 89
= 14168 2913
imp 15657 89
imp 2701 15658
imp 15659 89
imp 15660 89
all 15661
imp 15662 89
imp 2697 15663
imp 15664 89
imp 14167 15665
imp 15666 89
imp 15656 15667
all 15668
= 280 3452
imp 15670 89
imp 278 15671
imp 15672 89
imp 15673 89
all 15674
imp 15675 89
imp 274 15676
imp 15677 89
imp 270 15678
imp 15679 89
imp 15036 15680
all 15681
all 15682
spec 295 3558 3726
spec 15683 51 15684
spec 15669 3558 15685
spec 15652 0 15686
mp 2697 3726 4802
+ 15189 0
= 15689 1
+ 1390 1390
+ 902 15691
= 7379 1
+ 15691 902
+ 1648 1648
+ 15695 935
= 15696 1
+ 902 1390
+ 1390 15698
+ 1648 12400
+ 1648 1
+ 935 15701
= 15700 15702
+ 2789 8
+ 2789 1
+ 5 15705
= 15704 15706
all 15707
spec 34 1390 3726
spec 15708 902 15709
spec 15703 1390 15710
+ 1390 902
+ 1390 15712
+ 1648 1649
= 15714 15701
+ 1 1648
= 15701 15716
spec 15 1390 3726
spec 15717 902 15718
refl 15713
law 15720
subst 15715 15712 15698 15719 15721
+ 15695 1
+ 1648 15701
= 15723 15724
+ 2789 5
+ 15726 1
= 15727 15704
all 15728
spec 23 1390 3726
spec 15729 1390 15730
spec 15725 902 15731
subst 15697 15713 15699 15722 15732
subst 15697 15699 15692 15711 15733
+ 1 935
= 7379 15735
= 4238 1
* 3778 1390
* 3778 1648
= 15739 1
+ 15275 15275
+ 15323 15323
= 15742 1
+ 1390 15275
+ 1648 15323
= 15745 15701
spec 56 1390 3726
refl 15744
law 15748
subst 15746 15275 1390 15747 15749
+ 1 15323
= 15742 15751
refl 15741
law 15753
subst 15752 15275 1390 15747 15754
subst 15743 15744 15691 15750 15755
spec 3802 1390 3809
subst 15740 15741 15691 15756 15757
* 1 1648
= 4238 15759
refl 3557
law 15761
subst 15760 450 3778 3828 15762
subst 15737 15738 15691 15758 15763
subst 15736 3557 15691 15764 15071
subst 15693 15694 15692 15734 15765
subst 15000 3558 15692 15766 15071
+ 15692 0
add0 15692
law 15769
= 15689 3858
= 15189 1
* 51 15692
+ 935 15695
* 51 15774
= 15775 1
* 51 902
* 51 15691
+ 15777 15778
* 51 935
* 51 15695
+ 15780 15781
= 15782 1
+ 902 15778
+ 935 15781
= 15785 12400
= 15781 1
* 51 15701
+ 15323 55
= 15788 15789
spec 13075 1390 13076
spec 15790 1390 15791
subst 15787 15741 15691 15756 15792
refl 15784
law 15794
subst 15786 15778 15691 15793 15795
+ 1 15781
= 15782 15797
spec 56 902 3726
refl 15779
law 15800
subst 15798 15777 902 15799 15801
subst 15783 15784 15692 15796 15802
* 51 12400
+ 15780 55
= 15804 15805
spec 13075 902 13076
spec 15806 15691 15807
subst 15776 15779 15692 15803 15808
= 15189 55
refl 15175
law 15811
subst 15810 3558 15692 15766 15812
subst 15772 15773 15692 15809 15813
refl 15647
law 15815
subst 15771 15175 15692 15814 15816
subst 15690 15768 15692 15770 15817
subst 15690 15692 3558 15767 15818
mp 15648 15688 15819
intro 15820
mp 15651 15687 15821
mp 15201 15646 15822
* 51 3042
+ 15824 0
= 15825 3042
imp 15826 89
imp 2697 15827
imp 15828 89
imp 15180 15201
= 2702 7379
imp 15831 89
imp 2701 15832
imp 15833 89
= 14168 2926
imp 15835 89
imp 2701 15836
imp 15837 89
imp 15838 89
all 15839
imp 15840 89
imp 2697 15841
imp 15842 89
imp 14167 15843
imp 15844 89
imp 15834 15845
all 15846
= 280 2913
imp 15848 89
imp 278 15849
imp 15850 89
imp 15851 89
all 15852
imp 15853 89
imp 274 15854
imp 15855 89
imp 270 15856
imp 15857 89
imp 15108 15858
all 15859
all 15860
spec 295 3042 3726
spec 15861 51 15862
spec 15847 3042 15863
spec 15830 0 15864
= 15647 1
+ 1469 1469
+ 757 15867
= 3558 1
+ 15867 757
= 15694 1
+ 757 1469
+ 1469 15872
+ 1390 12395
+ 902 14361
= 15874 15875
+ 1648 8
+ 5 15701
= 15877 15878
all 15879
spec 34 1469 3726
spec 15880 757 15881
spec 15876 1469 15882
+ 1469 757
+ 1469 15884
= 15713 14361
+ 1 1390
= 14361 15887
spec 15 1469 3726
spec 15888 757 15889
refl 15885
law 15891
subst 15886 15884 15872 15890 15892
+ 15691 1
+ 1390 14361
= 15894 15895
+ 1648 5
+ 15897 1
= 15898 15877
all 15899
spec 23 1469 3726
spec 15900 1469 15901
spec 15896 757 15902
subst 15871 15885 15873 15893 15903
subst 15871 15873 15868 15883 15904
+ 1 902
= 3558 15906
= 3557 1
* 3778 1469
= 15738 1
+ 15228 15228
= 15741 1
+ 1469 15228
= 15744 14361
spec 56 1469 3726
refl 15913
law 15916
subst 15914 15228 1469 15915 15917
+ 1 15275
= 15741 15919
refl 15911
law 15921
subst 15920 15228 1469 15915 15922
subst 15912 15913 15867 15918 15923
spec 3802 1469 3809
subst 15910 15911 15867 15924 15925
* 1 1390
= 3557 15927
refl 3041
law 15929
subst 15928 450 3778 3828 15930
subst 15908 15909 15867 15926 15931
subst 15907 3041 15867 15932 15142
subst 15869 15870 15868 15905 15933
subst 15085 3042 15868 15934 15142
+ 15868 0
add0 15868
law 15937
= 15647 3858
= 15175 1
* 51 15868
= 15773 1
* 51 15867
+ 11059 15943
= 15779 1
+ 757 15943
= 15784 12395
= 15778 1
* 51 14361
+ 15275 55
= 15949 15950
spec 13075 1469 13076
spec 15951 1469 15952
subst 15948 15911 15867 15924 15953
refl 15946
law 15955
subst 15947 15943 15867 15954 15956
+ 1 15778
= 15779 15958
spec 56 757 3726
refl 15944
law 15961
subst 15959 11059 757 15960 15962
subst 15945 15946 15868 15957 15963
* 51 12395
+ 15777 55
= 15965 15966
spec 13075 757 13076
spec 15967 15867 15968
subst 15942 15944 15868 15964 15969
= 15175 55
refl 15824
law 15972
subst 15971 3042 15868 15934 15973
subst 15940 15941 15868 15970 15974
refl 15825
law 15976
subst 15939 15824 15868 15975 15977
subst 15866 15936 15868 15938 15978
subst 15866 15868 3042 15935 15979
mp 15826 15688 15980
intro 15981
mp 15829 15865 15982
mp 15187 15823 15983
+ 15780 0
= 15985 935
imp 15986 89
imp 2697 15987
imp 15988 89
imp 15166 15240
= 2702 1469
imp 15991 89
imp 2701 15992
imp 15993 89
= 14168 1390
imp 15995 89
imp 2701 15996
imp 15997 89
imp 15998 89
all 15999
imp 16000 89
imp 2697 16001
imp 16002 89
imp 14167 16003
imp 16004 89
imp 15994 16005
all 16006
= 254 1390
imp 16008 89
imp 253 16009
imp 16010 89
= 280 1648
imp 16012 89
imp 278 16013
imp 16014 89
imp 16015 89
all 16016
imp 16017 89
imp 274 16018
imp 16019 89
imp 270 16020
imp 16021 89
imp 16011 16022
all 16023
all 16024
spec 295 935 3726
spec 16025 51 16026
spec 16007 935 16027
spec 15990 0 16028
+ 15161 0
= 16030 1
+ 935 0
add0 935
law 16033
= 16030 3858
spec 56 935 3726
refl 15985
law 16037
subst 16035 15780 935 16036 16038
subst 16031 16032 935 16034 16039
mp 15986 15688 16040
intro 16041
mp 15989 16029 16042
mp 15173 15984 16043
mp 14597 16044 15074
mp 14584 16045 15145
= 15437 1416
imp 16047 89
imp 2701 16048
imp 16049 89
imp 16050 89
all 16051
imp 16052 89
imp 2697 16053
imp 16054 89
imp 15435 16055
imp 16056 89
imp 15994 89
all 16058
imp 16059 89
imp 2697 16060
imp 16061 89
imp 2693 16062
imp 16063 89
imp 16064 2962
spec 2715 935 3726
spec 16065 127 16066
= 11382 1469
imp 16068 89
imp 336 16069
imp 16070 89
imp 16071 89
all 16072
imp 16073 89
imp 223 16074
imp 16075 89
imp 11381 16076
imp 16077 89
spec 14216 359 14217
mp 3005 16079 3726
subst 16078 359 51 16080 3726
mp 16057 16067 16081
subst 12130 127 935 16082 3726
mp 15159 16046 16083
mp 14571 15146 16084
mp 14268 14539 16085
mp 14247 16086 3726
subst 6399 750 1 14224 16087
intro 16088
intro 16089
intro 16090
intro 16091
intro 16092
intro 16093
gen 16094
gen 16095
gen 16096
gen 16097
gen 16098
gen 16099
intro 16100
intro 16101
intro 16102
intro 16103
intro 16104
intro 16105
intro 16106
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
gen 16117
mp 3082 14104 16118
intro 16119
= 17 2717
imp 1689 16121
= 2600 2721
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
imp 2599 16127
imp 16128 89
imp 1695 16129
imp 16130 89
imp 16122 16131
imp 16132 89
= 5 2721
imp 1689 16134
+ 3227 127
= 2617 16136
imp 16137 89
all 16138
imp 16139 89
imp 16140 89
imp 2616 16141
imp 16142 89
imp 1695 16143
imp 16144 89
imp 16135 16145
imp 16146 89
= 1 2721
imp 1689 16148
= 1754 16136
imp 16150 89
all 16151
imp 16152 89
imp 16153 89
imp 1753 16154
imp 16155 89
imp 1695 16156
imp 16157 89
imp 16149 16158
imp 16159 89
imp 16160 104
imp 16147 16161
= 5 16136
imp 1689 16163
+ 3234 359
= 2617 16165
imp 16166 89
all 16167
imp 16168 89
imp 16169 89
imp 2616 16170
imp 16171 89
imp 1695 16172
imp 16173 89
imp 16164 16174
imp 16175 89
= 1 16136
imp 1689 16177
= 1754 16165
imp 16179 89
all 16180
imp 16181 89
imp 16182 89
imp 1753 16183
imp 16184 89
imp 1695 16185
imp 16186 89
imp 16178 16187
imp 16188 89
imp 16189 104
imp 16176 16190
all 16191
= 5 16165
imp 268 16193
+ 12422 750
= 1051 16195
imp 16196 89
all 16197
imp 16198 89
imp 16199 89
imp 952 16200
imp 16201 89
imp 274 16202
imp 16203 89
imp 16194 16204
imp 16205 89
= 1 16165
imp 268 16207
= 314 16195
imp 16209 89
all 16210
imp 16211 89
imp 16212 89
imp 253 16213
imp 16214 89
imp 274 16215
imp 16216 89
imp 16208 16217
imp 16218 89
imp 16219 104
imp 16206 16220
all 16221
all 16222
spec 1067 2717 3726
spec 16223 450 16224
spec 16192 1 16225
spec 16162 17 16226
mp 2732 16227 3726
= 2717 2717
imp 16229 89
imp 2599 16230
imp 16231 89
= 4288 2721
imp 16233 89
imp 1753 16234
imp 16235 89
imp 16236 16160
= 4207 16136
imp 16238 89
imp 1753 16239
imp 16240 89
imp 16241 16189
all 16242
= 254 16165
imp 16244 89
imp 253 16245
imp 16246 89
imp 16247 16219
all 16248
all 16249
spec 329 2717 3726
spec 16250 450 16251
spec 16243 5 16252
spec 16237 17 16253
imp 848 9992
spec 175 17 3726
spec 16255 51 16256
mp 1953 16257 3726
mp 2599 3726 16258
refl 2717
law 16260
mp 16229 16259 16261
intro 16262
mp 16232 16254 16263
mp 16133 16228 16264
intro 16265
gen 16266
intro 16267
gen 16268
gen 16269
mp 2737 16120 16270
intro 16271
= 14168 17
imp 16273 89
imp 2701 16274
imp 16275 89
imp 16276 89
all 16277
imp 16278 89
imp 2697 16279
imp 16280 89
imp 14167 16281
imp 16282 89
= 14168 112
imp 16284 89
imp 2701 16285
imp 16286 89
imp 16287 89
all 16288
imp 16289 89
imp 2697 16290
imp 16291 89
imp 14167 16292
imp 16293 89
= 2702 112
imp 16295 89
imp 2701 16296
imp 16297 89
imp 16298 89
all 16299
imp 16300 89
imp 2697 16301
imp 16302 89
imp 2693 16303
imp 16304 89
imp 16305 104
imp 16294 16306
= 14168 127
imp 16308 89
imp 2701 16309
imp 16310 89
imp 16311 89
all 16312
imp 16313 89
imp 2697 16314
imp 16315 89
imp 14167 16316
imp 16317 89
= 2702 127
imp 16319 89
imp 2701 16320
imp 16321 89
imp 16322 89
all 16323
imp 16324 89
imp 2697 16325
imp 16326 89
imp 2693 16327
imp 16328 89
imp 16329 104
imp 16318 16330
all 16331
imp 1638 104
imp 2463 16333
all 16334
all 16335
spec 1086 5 3726
spec 16336 51 16337
spec 16332 1 16338
spec 16307 5 16339
mp 2713 16340 3726
+ 452 0
= 16342 5
imp 16343 89
imp 2697 16344
imp 16345 89
imp 2692 268
+ 3784 1
= 16348 112
imp 16349 89
imp 2701 16350
imp 16351 89
imp 16352 89
all 16353
imp 16354 89
imp 2697 16355
imp 16356 89
imp 16347 16357
imp 16358 89
imp 16276 16359
imp 16298 16318
all 16361
imp 3213 2463
all 16363
all 16364
spec 295 5 3726
spec 16365 51 16366
spec 16362 5 16367
spec 16360 0 16368
+ 3782 0
= 16370 1
add0 5
law 16372
= 16370 3858
spec 56 5 3726
refl 16342
law 16376
subst 16374 452 5 16375 16377
subst 16371 13102 5 16373 16378
mp 16343 15688 16379
intro 16380
mp 16346 16369 16381
mp 16283 16341 16382
intro 16383
gen 16384
gen 16385
mp 2716 16272 16386
intro 16387
mp 2666 3726 3726
intro 16389
intro 16390
mp 2668 3726 16391
intro 16392
dne 16393
mp 2663 3726 3726
intro 16395
intro 16396
mp 2665 16394 16397
intro 16398
dne 16399
mp 2641 3726 3726
intro 16401
intro 16402
mp 2662 16400 16403
intro 16404
dne 16405
mp 2635 16406 3726
mp 2636 16407 3726
mp 268 16408 3726
mp 269 16409 3726
mp 2637 3726 16410
intro 16411
= 11106 935
refl 17
law 16414
subst 311 17 0 3726 16415
* 757 0
= 16417 1
refl 902
law 16419
subst 2965 902 0 3726 16420
mul0 750
law 16422
subst 16418 0 902 16421 16423
subst 16413 0 17 16416 16424
mp 2634 3726 3726
intro 16426
intro 16427
mp 2665 16394 16428
intro 16429
dne 16430
mp 1328 16431 3726
subst 104 2632 902 16425 16432
mp 2637 3726 16433
intro 16434
mp 2636 16412 16435
intro 16436
dne 16437
mp 2637 3726 16438
intro 16439
= 11111 935
refl 5
law 16442
subst 331 5 0 3726 16443
* 902 0
= 16445 1
mul0 757
law 16447
subst 16446 0 902 16421 16448
subst 16441 0 5 16444 16449
mp 2631 3726 3726
intro 16451
intro 16452
mp 2668 3726 16453
intro 16454
dne 16455
mp 1446 16456 3726
subst 104 2629 902 16450 16457
mp 2637 3726 16458
intro 16459
mp 2635 16440 16460
intro 16461
dne 16462
intro 16463
intro 16464
mp 2639 3726 16465
mp 2660 3726 3726
intro 16467
intro 16468
mp 2662 16400 16469
intro 16470
dne 16471
mp 2646 3726 3726
intro 16473
intro 16474
mp 2659 16472 16475
intro 16476
dne 16477
mp 2635 16478 3726
mp 2636 16479 3726
mp 268 16480 3726
mp 2642 16481 3726
mp 2560 3726 16482
intro 16483
imp 1689 269
= 2617 0
imp 16486 89
all 16487
imp 16488 89
imp 16489 89
imp 2616 16490
imp 16491 89
imp 1695 16492
imp 16493 89
imp 16485 16494
imp 16495 89
imp 1689 191
= 1754 0
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
imp 1753 16502
imp 16503 89
imp 1695 16504
imp 16505 89
imp 16497 16506
imp 16507 89
imp 16508 191
spec 2495 450 3726
spec 16509 5 16510
imp 1689 402
= 2600 5
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
imp 2599 16517
imp 16518 89
imp 1695 16519
imp 16520 89
imp 16512 16521
imp 16522 89
subst 16523 112 0 3726 3726
mp 16496 16511 16524
subst 331 5 0 16525 16443
subst 2531 5 51 3726 16526
mp 4077 4803 16527
intro 16528
dne 16529
mp 2560 3726 16530
intro 16531
mp 2636 16484 16532
intro 16533
dne 16534
mp 2560 3726 16535
intro 16536
= 11111 902
subst 331 5 51 3726 16443
spec 53 757 3726
subst 16538 51 5 16539 16540
subst 104 2629 757 16541 16457
mp 2560 3726 16542
intro 16543
mp 2635 16537 16544
intro 16545
dne 16546
intro 16547
intro 16548
mp 2644 3726 16549
mp 2657 3726 3726
intro 16551
intro 16552
mp 2659 16472 16553
intro 16554
dne 16555
mp 2650 3726 3726
intro 16557
intro 16558
mp 2656 16556 16559
intro 16560
dne 16561
mp 2635 16562 3726
mp 2636 16563 3726
mp 2540 16564 3726
mp 269 16565 3726
mp 2563 3726 16566
intro 16567
= 11106 757
subst 311 17 51 3726 16415
subst 16569 51 17 16570 11095
subst 104 2632 750 16571 16432
mp 2563 3726 16572
intro 16573
mp 2636 16568 16574
intro 16575
dne 16576
mp 2563 3726 16577
intro 16578
imp 1689 268
= 2600 0
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
imp 2599 16585
imp 16586 89
imp 1695 16587
imp 16588 89
imp 16580 16589
imp 16590 89
spec 16509 17 16510
imp 1689 1766
= 1701 5
imp 16594 89
all 16595
imp 16596 89
imp 16597 89
imp 1699 16598
imp 16599 89
imp 1695 16600
imp 16601 89
imp 16593 16602
imp 16603 89
subst 16604 127 0 3726 3726
mp 16591 16592 16605
subst 311 17 0 16606 16415
subst 2531 17 51 3726 16607
mp 4077 4803 16608
intro 16609
dne 16610
mp 2563 3726 16611
intro 16612
mp 2635 16579 16613
intro 16614
dne 16615
intro 16616
intro 16617
mp 2648 3726 16618
mp 2654 3726 3726
intro 16620
intro 16621
mp 2656 16556 16622
intro 16623
dne 16624
mp 2635 16625 3726
mp 2636 16626 3726
mp 2540 16627 3726
mp 2642 16628 3726
mp 2566 3726 16629
intro 16630
mp 2566 3726 16530
intro 16632
mp 2636 16631 16633
intro 16634
dne 16635
mp 2566 3726 16636
intro 16637
mp 2566 3726 16611
intro 16639
mp 2635 16638 16640
intro 16641
dne 16642
intro 16643
intro 16644
mp 2652 16619 16645
intro 16646
mp 2672 16550 16647
intro 16648
mp 2675 16466 16649
intro 16650
intro 16651
intro 16652
intro 16653
intro 16654
gen 16655
gen 16656
gen 16657
gen 16658
gen 16659
gen 16660
gen 16661
gen 16662
gen 16663
mp 2691 16388 16664
intro 16665
mp 2577 3726 3726
intro 16667
intro 16668
mp 2579 3726 16669
intro 16670
dne 16671
mp 2574 3726 3726
intro 16673
intro 16674
mp 2576 16672 16675
intro 16676
dne 16677
mp 2571 3726 3726
intro 16679
intro 16680
mp 2573 16678 16681
intro 16682
dne 16683
mp 2544 16684 3726
mp 2540 16685 3726
subst 1748 1 127 16686 4070
mp 2556 3726 3726
intro 16688
intro 16689
mp 2558 3726 16690
intro 16691
dne 16692
mp 2553 3726 3726
intro 16694
intro 16695
mp 2555 16693 16696
intro 16697
dne 16698
mp 2550 3726 3726
intro 16700
intro 16701
mp 2552 16699 16702
intro 16703
dne 16704
mp 2544 16705 3726
mp 2540 16706 3726
subst 402 127 1 16687 16707
intro 16708
mp 2540 16709 13931
mp 104 3726 16710
intro 16711
mp 2568 3726 3726
intro 16713
intro 16714
mp 2573 16678 16715
intro 16716
dne 16717
mp 2544 16718 3726
mp 268 16719 3726
subst 1748 1 359 16720 4070
mp 2547 3726 3726
intro 16722
intro 16723
mp 2552 16699 16724
intro 16725
dne 16726
mp 2544 16727 3726
mp 268 16728 3726
subst 402 359 1 16721 16729
mp 104 3726 16730
intro 16731
mp 5162 16712 16732
intro 16733
dne 16734
intro 16735
mp 2544 16736 13981
mp 104 3726 16737
intro 16738
mp 2565 3726 3726
intro 16740
intro 16741
mp 2576 16672 16742
intro 16743
dne 16744
mp 1328 16745 3726
mp 2540 16746 3726
subst 1748 1 750 16747 4070
mp 2543 3726 3726
intro 16749
intro 16750
mp 2555 16693 16751
intro 16752
dne 16753
mp 1328 16754 3726
mp 2540 16755 3726
subst 402 750 1 16748 16756
intro 16757
mp 2540 16758 13931
mp 104 3726 16759
intro 16760
mp 2562 3726 3726
intro 16762
intro 16763
mp 2579 3726 16764
intro 16765
dne 16766
mp 1328 16767 3726
mp 268 16768 3726
subst 1748 1 757 16769 4070
mp 2539 3726 3726
intro 16771
intro 16772
mp 2558 3726 16773
intro 16774
dne 16775
mp 1328 16776 3726
mp 268 16777 3726
subst 402 757 1 16770 16778
mp 104 3726 16779
intro 16780
mp 5162 16761 16781
intro 16782
dne 16783
mp 104 3726 16784
intro 16785
mp 2636 16739 16786
intro 16787
dne 16788
intro 16789
intro 16790
intro 16791
intro 16792
gen 16793
gen 16794
gen 16795
gen 16796
gen 16797
gen 16798
gen 16799
gen 16800
mp 2592 16666 16801
intro 16802
imp 336 2535
all 16804
all 16805
= 7 6
imp 16807 89
all 16808
imp 16809 89
= 7 168
imp 16811 89
all 16812
imp 16813 89
imp 16814 2535
spec 16805 193 3726
spec 16815 1 16816
spec 92 193 3726
mp 16810 16817 16818
gen 16819
intro 16820
all 16815
imp 16805 16822
all 16823
= 7 0
imp 16825 89
all 16826
imp 16827 89
imp 16828 2535
all 16829
ind 16805
spec 181 1 3726
imp 97 186
imp 470 16833
= 380 5
imp 16835 89
all 16836
imp 16837 89
imp 108 16838
imp 2321 16839
all 16840
spec 125 193 3726
spec 16841 0 16842
spec 16834 1 16843
mp 16828 16844 3726
spec 97 1 3726
mp 97 16845 16846
mp 180 16832 16847
intro 16848
dne 16849
intro 16850
gen 16851
mp 16830 16831 16852
= 4207 112
imp 16854 89
imp 1753 16855
imp 16856 89
imp 16857 89
all 16858
imp 16859 89
imp 1695 16860
imp 16861 89
imp 16497 16862
imp 16863 89
imp 16864 89
all 16865
imp 3220 89
all 16867
imp 16868 89
spec 309 5 3726
spec 16869 450 16870
= 112 17
imp 8513 89
all 16873
imp 269 2566
= 337 750
imp 16876 89
all 16877
imp 16878 89
imp 16879 89
imp 336 16880
imp 16881 89
imp 301 16882
imp 16883 89
imp 16875 16884
imp 16885 89
imp 16886 89
all 16887
imp 16888 89
spec 352 112 3726
spec 16889 450 16890
= 127 112
= 359 127
= 12946 1
= 4353 359
imp 16895 89
imp 1753 16896
imp 16897 89
imp 16898 89
all 16899
imp 16900 89
imp 1695 16901
imp 16902 89
imp 16580 16903
imp 16904 89
imp 1689 1328
= 3598 750
imp 16907 89
imp 1753 16908
imp 16909 89
imp 16910 89
all 16911
imp 16912 89
imp 1695 16913
imp 16914 89
imp 16906 16915
imp 16916 89
imp 11558 16895
imp 16917 16918
= 4288 757
imp 16920 89
imp 1753 16921
imp 16922 89
imp 16923 89
all 16924
imp 16925 89
imp 1695 16926
imp 16927 89
imp 16485 16928
imp 16929 89
= 4207 750
imp 11641 16931
imp 16930 16932
all 16933
= 314 902
imp 16935 89
all 16936
imp 16937 89
imp 16938 89
imp 253 16939
imp 16940 89
imp 274 16941
imp 16942 89
imp 2561 16943
imp 16944 89
= 254 757
imp 16945 16946
imp 1838 16947
all 16948
all 16949
spec 425 127 3726
spec 16950 450 16951
spec 16934 17 16952
spec 16919 1 16953
mp 16905 16954 3726
mp 8513 16955 3726
= 2617 12934
= 280 1416
imp 16958 89
imp 278 16959
imp 16960 89
imp 16961 89
all 16962
imp 16963 89
imp 274 16964
imp 16965 89
imp 270 16966
imp 16967 89
imp 16968 1767
imp 1827 16969
imp 1712 16970
imp 3532 16971
imp 1803 16972
all 16973
all 16974
all 16975
all 16976
all 16977
all 16978
all 16979
= 358 750
imp 16981 89
all 16982
imp 16983 89
imp 1455 2535
spec 16985 112 3726
all 16908
imp 16987 89
= 358 3234
imp 16989 89
all 16990
imp 16991 89
= 1589 12422
imp 16993 89
all 16994
imp 16995 89
+ 12422 1
= 16997 5
imp 16998 89
all 16999
imp 17000 89
imp 17001 12924
imp 16996 17002
= 1477 17
imp 17004 89
all 17005
imp 17006 89
= 1477 5
imp 17008 89
all 17009
imp 17010 89
imp 108 17011
imp 17007 17012
all 17013
spec 125 231 3726
spec 17014 3227 17015
spec 17003 359 17016
s 15360
+ 17018 1
= 17019 3234
imp 17020 89
all 17021
imp 17022 89
= 358 17018
imp 17024 89
all 17025
imp 17026 89
s 15436
= 1589 17028
imp 17029 89
all 17030
imp 17031 89
+ 17028 1
= 17033 5
imp 17034 89
all 17035
imp 17036 89
imp 17037 12924
imp 17032 17038
s 3784
spec 17014 17040 17015
spec 17039 3227 17041
= 231 17040
imp 12729 12924
spec 110 231 3726
spec 17044 17040 17045
= 1 17018
= 17018 1
= 17018 193
spec 56 112 3726
refl 17040
law 17051
subst 17049 3784 112 17050 17052
subst 17048 231 3753 12752 17053
subst 17048 3753 12695 12733 17054
subst 17047 17040 12695 17055 17052
subst 12729 12695 17040 17056 12753
mp 17043 17046 17057
mp 17027 17042 17058
= 3598 3234
imp 17060 89
all 17061
imp 17062 89
= 17033 12422
imp 17064 89
all 17065
imp 17066 89
imp 17001 17037
imp 17067 17068
s 11057
+ 17070 1
= 17071 17
imp 17072 89
all 17073
imp 17074 89
= 17071 5
imp 17076 89
all 17077
imp 17078 89
imp 108 17079
imp 17075 17080
all 17081
spec 125 17040 3726
spec 17082 3227 17083
spec 17069 3227 17084
= 128 127
imp 17086 89
all 17087
imp 17088 89
= 17033 1868
imp 17090 89
all 17091
imp 17092 89
imp 12965 17093
imp 2230 17094
imp 2417 17095
s 3782
+ 17097 1
= 17098 1868
imp 17099 89
all 17100
imp 17101 89
imp 108 17102
imp 301 17103
imp 2417 17104
all 17105
= 17098 148
imp 17107 89
all 17108
imp 17109 89
imp 108 17110
imp 301 17111
imp 1949 17112
all 17113
all 17114
spec 442 51 3726
spec 17115 450 17116
spec 17106 112 17117
spec 17096 112 17118
mp 2417 17119 13221
mp 610 17120 13980
spec 92 112 3726
mp 17089 17121 17122
mp 17023 17085 17123
= 3227 3227
= 3234 1
imp 17126 17001
spec 110 3227 3726
spec 17127 3227 17128
refl 3227
law 17130
mp 17125 17129 17131
mp 17063 17124 17132
mp 17023 17059 17133
mp 16992 17017 17134
= 4207 757
imp 17136 89
imp 1753 17137
imp 17138 89
imp 17139 89
all 17140
imp 17141 89
imp 1695 17142
imp 17143 89
imp 16497 17144
imp 17145 89
all 17137
imp 17147 89
imp 17146 17148
= 254 902
imp 17150 89
imp 253 17151
imp 17152 89
imp 17153 89
all 17154
imp 17155 89
imp 301 17156
imp 17157 89
imp 297 17158
imp 17159 89
all 17151
imp 17161 89
imp 17160 17162
all 17163
spec 448 359 3726
spec 17164 450 17165
spec 17149 112 17166
mp 16917 17167 3726
mp 16988 17135 17168
mp 16984 3726 17169
intro 17170
subst 2569 112 0 3726 3728
= 0 359
imp 17173 89
= 2 750
imp 17175 89
all 17176
imp 17177 89
spec 13922 359 13923
spec 97 359 3726
mp 17178 17179 17180
subst 191 0 359 3726 4793
mp 1445 3726 17182
intro 17183
mp 17174 17181 17184
subst 1455 0 112 17172 17185
mp 16984 3726 17186
intro 17187
mp 2636 17171 17188
intro 17189
dne 17190
mp 16984 16986 17191
spec 6400 17 17192
+ 51 1469
= 169 17194
imp 17195 89
all 17196
imp 17197 89
imp 17198 1410
all 17199
all 17200
+ 51 935
s 17202
* 17203 5
s 17204
= 1415 17205
imp 17206 89
all 17207
imp 17208 89
* 1 17205
+ 17210 902
= 17 17211
imp 17212 89
all 17213
imp 17214 89
imp 17215 89
imp 17209 17216
imp 17217 89
imp 17218 89
imp 17201 17219
imp 17220 89
imp 17221 89
imp 466 17222
imp 17223 89
imp 17224 89
all 17225
imp 17226 89
imp 17227 89
all 17228
imp 17229 89
= 1589 17205
imp 17231 89
all 17232
imp 17233 89
+ 17210 359
= 17 17235
imp 17236 89
all 17237
imp 17238 89
imp 17239 89
imp 17234 17240
imp 17241 89
imp 17242 89
imp 17201 17243
imp 17244 89
imp 17245 89
imp 466 17246
imp 17247 89
imp 17248 89
all 17249
imp 17250 89
imp 17251 89
all 17252
imp 17253 89
imp 17254 1768
imp 1712 17255
imp 1688 17256
imp 17230 17257
all 17258
all 17259
all 17260
all 17261
all 17262
all 17263
all 17264
imp 1864 1410
all 17266
all 17267
s 450
+ 17269 1
= 17270 1869
imp 17271 89
all 17272
imp 17273 89
+ 1874 450
= 17 17275
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
imp 17274 17280
imp 17281 89
imp 17282 89
imp 17268 17283
imp 17284 89
imp 17285 89
imp 466 17286
imp 17287 89
imp 17288 89
all 17289
imp 17290 89
imp 17291 89
all 17292
imp 17293 89
imp 1689 1446
= 16997 757
imp 17296 89
imp 1753 17297
imp 17298 89
imp 17299 89
all 17300
imp 17301 89
imp 1695 17302
imp 17303 89
imp 17295 17304
imp 17305 89
imp 16931 89
imp 1753 17307
imp 17308 89
imp 17309 89
all 17310
imp 17311 89
imp 1695 17312
imp 17313 89
imp 16497 17314
imp 17315 89
imp 16022 1767
imp 17254 17317
imp 1712 17318
imp 7525 17319
imp 17230 17320
all 17321
all 17322
all 17323
all 17324
all 17325
all 17326
all 17327
imp 17328 6398
imp 17316 17329
imp 17306 17330
imp 17294 17331
= 4288 902
imp 17333 89
imp 1753 17334
imp 17335 89
imp 17336 89
all 17337
imp 17338 89
imp 1695 17339
imp 17340 89
imp 16485 17341
imp 17342 89
= 280 2789
imp 17344 89
imp 278 17345
imp 17346 89
imp 17347 89
all 17348
imp 17349 89
imp 274 17350
imp 17351 89
imp 270 17352
imp 17353 89
imp 17354 1767
imp 17254 17355
imp 1712 17356
imp 7613 17357
imp 17230 17358
all 17359
all 17360
all 17361
all 17362
all 17363
all 17364
all 17365
imp 17366 1850
imp 17146 17367
imp 17343 17368
imp 17294 17369
all 17370
= 1589 1869
imp 17372 89
all 17373
imp 17374 89
+ 1874 359
= 17 17376
imp 17377 89
all 17378
imp 17379 89
imp 17380 89
imp 17375 17381
imp 17382 89
imp 17383 89
imp 17268 17384
imp 17385 89
imp 17386 89
imp 466 17387
imp 17388 89
imp 17389 89
all 17390
imp 17391 89
imp 17392 89
all 17393
imp 17394 89
= 1070 902
imp 17396 89
imp 278 17397
imp 17398 89
imp 17399 89
all 17400
imp 17401 89
imp 274 17402
imp 17403 89
imp 1069 17404
imp 17405 89
= 1457 2856
imp 17407 89
imp 1455 17408
imp 17409 89
imp 17410 89
all 17411
imp 17412 89
imp 1451 17413
imp 17414 89
imp 1447 17415
imp 17416 89
= 280 1639
imp 17418 89
imp 278 17419
imp 17420 89
imp 17421 89
all 17422
imp 17423 89
imp 274 17424
imp 17425 89
imp 270 17426
imp 17427 89
imp 17428 1767
imp 17254 17429
imp 1712 17430
imp 17417 17431
imp 17230 17432
all 17433
all 17434
all 17435
all 17436
all 17437
all 17438
all 17439
imp 17440 1850
imp 17406 17441
imp 4852 17442
imp 17395 17443
all 17444
all 17445
= 1070 935
imp 17447 89
imp 278 17448
imp 17449 89
imp 17450 89
all 17451
imp 17452 89
imp 274 17453
imp 17454 89
imp 1069 17455
imp 17456 89
= 1457 2852
imp 17458 89
imp 1455 17459
imp 17460 89
imp 17461 89
all 17462
imp 17463 89
imp 1451 17464
imp 17465 89
imp 1447 17466
imp 17467 89
= 280 2856
imp 17469 89
imp 278 17470
imp 17471 89
imp 17472 89
all 17473
imp 17474 89
imp 274 17475
imp 17476 89
imp 270 17477
imp 17478 89
imp 17479 1767
imp 1736 17480
imp 1712 17481
imp 17468 17482
imp 1677 17483
all 17484
all 17485
all 17486
all 17487
all 17488
all 17489
all 17490
imp 17491 1850
imp 17457 17492
imp 16968 17493
imp 1616 17494
all 17495
all 17496
all 17497
= 280 1469
imp 17499 89
imp 278 17500
imp 17501 89
imp 17502 89
all 17503
imp 17504 89
imp 274 17505
imp 17506 89
imp 270 17507
imp 17508 89
= 1457 2861
imp 17510 89
imp 1455 17511
imp 17512 89
imp 17513 89
all 17514
imp 17515 89
imp 1451 17516
imp 17517 89
imp 1447 17518
imp 17519 89
imp 17520 1770
imp 1677 17521
all 17522
all 17523
all 17524
all 17525
all 17526
all 17527
all 17528
imp 17529 1850
imp 1638 17530
imp 17509 17531
imp 1616 17532
all 17533
all 17534
all 17535
all 17536
spec 1859 359 3726
spec 17537 127 17538
spec 17498 51 17539
spec 17446 450 17540
spec 17371 112 17541
spec 17332 17 17542
spec 1894 450 3726
mp 17294 17543 17544
mp 16917 17545 3726
mp 16905 17546 3726
imp 1827 17317
imp 1712 17548
imp 7525 17549
imp 1803 17550
all 17551
all 17552
all 17553
all 17554
all 17555
all 17556
spec 17557 219 3726
gen 17558
mp 17265 17547 17559
mp 16980 17193 17560
subst 2569 112 17 17561 3728
= 4353 12934
= 15437 359
imp 17564 89
imp 2701 17565
imp 17566 89
imp 17567 89
all 17568
imp 17569 89
imp 2697 17570
imp 17571 89
imp 15435 17572
imp 17573 89
= 15506 750
imp 17575 89
imp 2701 17576
imp 17577 89
imp 17578 89
all 17579
imp 17580 89
imp 2697 17581
imp 17582 89
imp 15505 17583
imp 17584 89
imp 2692 2763
+ 11059 1
= 17587 757
imp 17588 89
imp 2701 17589
imp 17590 89
imp 17591 89
all 17592
imp 17593 89
imp 2697 17594
imp 17595 89
imp 17586 17596
imp 17597 89
imp 11558 402
imp 17585 17599
imp 15212 17600
imp 5458 17601
imp 17598 17602
imp 15212 17603
imp 2692 4970
+ 15777 1
= 17606 902
imp 17607 89
imp 2701 17608
imp 17609 89
imp 17610 89
all 17611
imp 17612 89
imp 2697 17613
imp 17614 89
imp 17605 17615
imp 17616 89
= 112 757
imp 1689 17618
= 1701 902
imp 17620 89
all 17621
imp 17622 89
imp 17623 89
imp 1699 17624
imp 17625 89
imp 1695 17626
imp 17627 89
imp 17619 17628
imp 17629 89
= 14168 757
imp 17631 89
imp 2701 17632
imp 17633 89
imp 17634 89
all 17635
imp 17636 89
imp 2697 17637
imp 17638 89
imp 14167 17639
imp 17640 89
imp 17641 1767
imp 15212 17642
imp 17630 17643
imp 17617 17644
imp 15212 17645
all 17646
imp 2692 2593
+ 15780 1
= 17649 935
imp 17650 89
imp 2701 17651
imp 17652 89
imp 17653 89
all 17654
imp 17655 89
imp 2697 17656
imp 17657 89
imp 17648 17658
imp 17659 89
= 127 902
imp 1689 17661
= 5292 935
imp 17663 89
all 17664
imp 17665 89
imp 17666 89
imp 5291 17667
imp 17668 89
imp 1695 17669
imp 17670 89
imp 17662 17671
imp 17672 89
imp 1765 6399
imp 1838 17674
imp 3040 17675
imp 17673 17676
imp 17660 17677
imp 15212 17678
all 17679
all 17680
imp 3040 4853
imp 15159 17682
imp 15173 17683
imp 15212 17684
all 17685
all 17686
all 17687
= 15437 1469
imp 17689 89
imp 2701 17690
imp 17691 89
imp 17692 89
all 17693
imp 17694 89
imp 2697 17695
imp 17696 89
imp 15435 17697
imp 17698 89
imp 3040 16969
imp 1712 17700
imp 17699 17701
imp 15212 17702
all 17703
all 17704
all 17705
all 17706
imp 17509 1767
imp 3040 17708
imp 1712 17709
imp 6389 17710
imp 3005 17711
all 17712
all 17713
all 17714
all 17715
all 17716
imp 1827 1768
imp 1712 17718
imp 1688 17719
imp 1803 17720
all 17721
all 17722
all 17723
all 17724
all 17725
all 17726
spec 17727 0 3726
spec 17717 51 17728
spec 17707 359 17729
spec 17688 5 17730
spec 17681 51 17731
spec 17647 127 17732
spec 17604 1 17733
mp 15212 17734 15645
+ 15436 0
= 17736 359
imp 17737 89
imp 2697 17738
imp 17739 89
imp 17578 17598
= 2702 757
imp 17742 89
imp 2701 17743
imp 17744 89
= 14168 902
imp 17746 89
imp 2701 17747
imp 17748 89
imp 17749 89
all 17750
imp 17751 89
imp 2697 17752
imp 17753 89
imp 14167 17754
imp 17755 89
imp 17745 17756
all 17757
imp 17153 4852
all 17759
all 17760
spec 295 359 3726
spec 17761 51 17762
spec 17758 359 17763
spec 17741 0 17764
+ 11057 0
= 17766 1
+ 359 0
add0 359
law 17769
= 17766 3858
spec 56 359 3726
refl 17736
law 17773
subst 17771 15436 359 17772 17774
subst 17767 17768 359 17770 17775
mp 17737 15688 17776
intro 17777
mp 17740 17765 17778
mp 17585 17735 17779
mp 5625 17780 3726
mp 15212 17781 15645
+ 15360 0
= 17783 127
imp 17784 89
imp 2697 17785
imp 17786 89
imp 17567 17585
= 2702 750
imp 17789 89
imp 2701 17790
imp 17791 89
imp 17792 17641
all 17793
imp 16946 89
imp 253 17795
imp 17796 89
imp 17797 1838
all 17798
all 17799
spec 295 127 3726
spec 17800 51 17801
spec 17794 127 17802
spec 17788 0 17803
= 17736 1
add0 127
law 17806
= 17736 3858
spec 56 127 3726
refl 17783
law 17810
subst 17808 15360 127 17809 17811
subst 17805 12739 127 17807 17812
mp 17784 15688 17813
intro 17814
mp 17787 17804 17815
mp 17574 17782 17816
mp 8513 17817 3726
subst 331 5 1 17818 16443
refl 4288
law 17820
subst 17563 1 5 17819 17821
subst 16957 17 112 17562 17822
subst 16894 4288 127 16956 17823
= 1 12946
imp 11641 16907
imp 17306 17826
imp 5155 17136
imp 17343 17828
all 17829
imp 268 2637
= 314 935
imp 17832 89
all 17833
imp 17834 89
imp 17835 89
imp 253 17836
imp 17837 89
imp 274 17838
imp 17839 89
imp 17831 17840
imp 17841 89
imp 17842 17150
imp 4852 17843
all 17844
all 17845
spec 425 359 3726
spec 17846 450 17847
spec 17830 112 17848
spec 17827 5 17849
mp 16917 17850 3726
mp 5625 17851 3726
refl 12934
law 17853
subst 17825 12934 359 17852 17854
subst 4893 12934 127 17824 17855
mp 16893 3726 17856
intro 17857
gen 17858
mp 16874 16891 17859
intro 17860
dne 17861
mp 16892 3726 17862
intro 17863
gen 17864
mp 16874 16891 17865
intro 17866
dne 17867
mp 16872 3726 17868
intro 17869
gen 17870
mp 16866 16871 17871
intro 17872
dne 17873
mp 37 3726 17874
intro 17875
gen 17876
mp 16866 16871 17877
intro 17878
dne 17879
mp 104 3726 17880
intro 17881
spec 2532 1 3726
subst 4864 5 0 3726 3726
mp 2530 17883 17884
subst 402 0 1 17885 3726
mp 104 3726 17886
intro 17887
mp 2408 17882 17888
intro 17889
dne 17890
intro 17891
gen 17892
intro 17893
imp 278 2535
spec 17895 1 3726
imp 121 186
imp 952 17897
spec 16841 5 16842
spec 17898 17 17899
mp 336 17900 3726
spec 10016 17 10017
mp 799 17902 3726
mp 625 17901 17903
mp 253 17896 17904
intro 17905
gen 17906
mp 16805 17894 17907
intro 17908
gen 17909
intro 17910
gen 17911
mp 16824 16853 17912
mp 16806 16821 17913
mp 2536 16803 17914
intro 17915
spec 2481 1 3726
= 169 935
imp 17918 89
all 17919
imp 17920 89
imp 17921 1410
all 17922
all 17923
* 3167 5
s 17925
= 380 17926
imp 17927 89
all 17928
imp 17929 89
* 1 17926
+ 17931 112
= 17 17932
imp 17933 89
all 17934
imp 17935 89
imp 17936 89
imp 17930 17937
imp 17938 89
imp 17939 89
imp 17924 17940
imp 17941 89
imp 17942 89
imp 466 17943
imp 17944 89
imp 17945 89
all 17946
imp 17947 89
imp 17948 89
all 17949
imp 17950 89
imp 17951 89
all 17952
spec 8224 112 8225
spec 4884 1 4885
spec 16509 1 16510
= 280 0
imp 17957 89
imp 278 17958
imp 17959 89
imp 17960 89
all 17961
imp 17962 89
imp 274 17963
imp 17964 89
imp 270 17965
imp 17966 89
= 396 0
imp 17968 89
imp 394 17969
imp 17970 89
imp 17971 89
all 17972
imp 17973 89
imp 610 17974
imp 17975 89
imp 8271 17976
imp 17977 89
imp 17978 191
spec 2509 17 3726
spec 17979 5 17980
mp 17967 17981 3726
subst 14166 5 0 17982 3726
mp 16508 17956 17983
= 1477 1419
imp 17985 89
all 17986
imp 17987 89
+ 1424 750
= 17 17989
imp 17990 89
all 17991
imp 17992 89
imp 17993 89
imp 17988 17994
imp 17995 89
imp 17996 89
imp 1413 17997
imp 17998 89
imp 17999 89
imp 466 18000
imp 18001 89
imp 18002 89
all 18003
imp 18004 89
imp 18005 89
all 18006
imp 18007 89
= 1507 0
imp 18009 89
imp 394 18010
imp 18011 89
imp 18012 89
all 18013
imp 18014 89
imp 610 18015
imp 18016 89
imp 1506 18017
imp 18018 89
imp 11558 104
imp 4766 18020
imp 2762 18021
imp 5143 18022
imp 18019 18023
imp 18008 18024
imp 1446 1328
= 7 750
imp 18027 89
all 18028
imp 18029 89
+ 1358 1
= 18031 0
imp 18032 89
imp 18030 18033
imp 18034 89
imp 18035 89
all 18036
imp 18037 89
imp 2230 18038
imp 18039 89
imp 18026 18040
imp 18041 89
= 4994 1416
imp 18043 89
imp 4979 18044
imp 18045 89
imp 18046 89
all 18047
imp 18048 89
imp 4975 18049
imp 18050 89
imp 4993 18051
imp 18052 89
imp 1765 402
imp 18053 18054
imp 5044 18055
imp 4969 18056
imp 18042 18057
imp 6155 18058
all 18059
= 1589 5055
imp 18061 89
all 18062
imp 18063 89
+ 5060 359
= 17 18065
imp 18066 89
all 18067
imp 18068 89
imp 18069 89
imp 18064 18070
imp 18071 89
imp 18072 89
imp 5051 18073
imp 18074 89
imp 18075 89
imp 466 18076
imp 18077 89
imp 18078 89
all 18079
imp 18080 89
imp 18081 89
all 18082
imp 18083 89
imp 18084 17708
imp 1712 18085
imp 2521 18086
imp 6179 18087
all 18088
all 18089
= 2738 5209
imp 18091 89
all 18092
imp 18093 89
+ 5214 935
= 17 18095
imp 18096 89
all 18097
imp 18098 89
imp 18099 89
imp 18094 18100
imp 18101 89
imp 18102 89
imp 5206 18103
imp 18104 89
imp 18105 89
imp 466 18106
imp 18107 89
imp 18108 89
all 18109
imp 18110 89
imp 18111 89
all 18112
imp 18113 89
= 2774 0
imp 18115 89
imp 2772 18116
imp 18117 89
imp 18118 89
all 18119
imp 18120 89
imp 2768 18121
imp 18122 89
imp 2764 18123
imp 18124 89
= 112 359
imp 1689 18126
= 1701 750
imp 18128 89
all 18129
imp 18130 89
imp 18131 89
imp 1699 18132
imp 18133 89
imp 1695 18134
imp 18135 89
imp 18127 18136
imp 18137 89
= 1589 5209
imp 18139 89
all 18140
imp 18141 89
+ 5214 359
= 17 18143
imp 18144 89
all 18145
imp 18146 89
imp 18147 89
imp 18142 18148
imp 18149 89
imp 18150 89
imp 5206 18151
imp 18152 89
imp 18153 89
imp 466 18154
imp 18155 89
imp 18156 89
all 18157
imp 18158 89
imp 18159 89
all 18160
imp 18161 89
imp 18162 1768
imp 18138 18163
imp 18125 18164
imp 18114 18165
all 18166
all 18167
all 18168
= 5020 5370
imp 18170 89
all 18171
imp 18172 89
+ 5375 1416
= 17 18174
imp 18175 89
all 18176
imp 18177 89
imp 18178 89
imp 18173 18179
imp 18180 89
imp 18181 89
imp 5366 18182
imp 18183 89
imp 18184 89
imp 466 18185
imp 18186 89
imp 18187 89
all 18188
imp 18189 89
imp 18190 89
all 18191
imp 18192 89
= 8490 0
imp 18194 89
imp 4979 18195
imp 18196 89
imp 18197 89
all 18198
imp 18199 89
imp 4975 18200
imp 18201 89
imp 8488 18202
imp 18203 89
= 1589 5370
imp 18205 89
all 18206
imp 18207 89
+ 5375 359
= 17 18209
imp 18210 89
all 18211
imp 18212 89
imp 18213 89
imp 18208 18214
imp 18215 89
imp 18216 89
imp 5366 18217
imp 18218 89
imp 18219 89
imp 466 18220
imp 18221 89
imp 18222 89
all 18223
imp 18224 89
imp 18225 89
all 18226
imp 18227 89
imp 18228 17317
imp 1712 18229
imp 18204 18230
imp 18193 18231
all 18232
all 18233
all 18234
all 18235
= 1415 5524
imp 18237 89
all 18238
imp 18239 89
+ 5529 902
= 17 18241
imp 18242 89
all 18243
imp 18244 89
imp 18245 89
imp 18240 18246
imp 18247 89
imp 18248 89
imp 5520 18249
imp 18250 89
imp 18251 89
imp 466 18252
imp 18253 89
imp 18254 89
all 18255
imp 18256 89
imp 18257 89
all 18258
imp 18259 89
= 1589 5524
imp 18261 89
all 18262
imp 18263 89
+ 5529 359
= 17 18265
imp 18266 89
all 18267
imp 18268 89
imp 18269 89
imp 18264 18270
imp 18271 89
imp 18272 89
imp 5520 18273
imp 18274 89
imp 18275 89
imp 466 18276
imp 18277 89
imp 18278 89
all 18279
imp 18280 89
imp 18281 89
all 18282
imp 18283 89
imp 18284 17355
imp 1712 18285
imp 2521 18286
imp 18260 18287
all 18288
all 18289
all 18290
all 18291
all 18292
imp 1827 17429
imp 1712 18294
imp 2521 18295
imp 1803 18296
all 18297
all 18298
all 18299
all 18300
all 18301
all 18302
spec 18303 750 3726
spec 18293 17 18304
spec 18236 5 18305
spec 18169 1 18306
spec 18090 359 18307
spec 18060 127 18308
spec 18025 112 18309
mp 1827 18310 3726
mp 17967 18311 3726
mp 1765 18312 3726
mp 1803 18313 3726
mp 4841 18314 3726
mp 1712 18315 3726
subst 1748 1 112 18316 4070
subst 6399 1 0 17984 18317
mp 1328 3726 18318
intro 18319
gen 18320
mp 4889 4891 18321
intro 18322
dne 18323
mp 268 3726 18324
intro 18325
gen 18326
mp 4883 17955 18327
intro 18328
dne 18329
mp 269 3726 18330
intro 18331
gen 18332
mp 17953 17954 18333
intro 18334
dne 18335
intro 18336
intro 18337
intro 18338
gen 18339
gen 18340
gen 18341
gen 18342
mp 2480 17917 18343
subst 1748 1 0 18344 4070
intro 18345
gen 18346
mp 2533 17916 18347
intro 18348
imp 269 1900
* 17 0
+ 18351 1
= 18352 0
imp 18353 89
imp 253 18354
imp 18355 89
imp 18356 89
all 18357
imp 18358 89
imp 301 18359
imp 18360 89
imp 18350 18361
imp 18362 89
= 1070 0
imp 18364 89
imp 278 18365
imp 18366 89
imp 18367 89
all 18368
imp 18369 89
imp 274 18370
imp 18371 89
imp 1069 18372
imp 18373 89
imp 18374 104
imp 17967 18375
= 147 0
imp 18377 89
imp 394 18378
imp 18379 89
imp 18380 89
all 18381
imp 18382 89
imp 610 18383
imp 18384 89
imp 1329 18385
imp 18386 89
imp 17978 104
imp 18387 18388
all 18389
all 18376
all 18391
spec 1086 0 3726
spec 18392 5 18393
spec 18390 1 18394
spec 18376 0 18395
mp 2507 18396 3726
mp 18350 3726 4795
* 5 0
+ 18399 0
= 18400 0
imp 18401 89
imp 301 18402
imp 18403 89
spec 18357 0 3726
mp 301 3726 3726
+ 18351 0
= 18407 1
+ 0 0
add0 0
law 18410
= 18407 3858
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
mp 18360 18398 18423
intro 18424
mp 18363 18397 18425
intro 18426
gen 18427
gen 18428
mp 2510 18349 18429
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
imp 18350 18441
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
+ 12272 17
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
+ 12272 5
= 18484 0
imp 18485 89
all 18486
imp 18487 89
imp 18488 89
imp 278 18489
imp 18490 89
imp 610 18491
imp 18492 89
imp 8271 18493
imp 18494 89
imp 18495 104
imp 18483 18496
all 18497
all 18467
all 18499
spec 1067 0 3726
spec 18500 5 18501
spec 18498 1 18502
spec 18467 0 18503
mp 2493 18504 3726
spec 18434 0 3726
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
spec 2168 450 3726
spec 18522 1 18523
spec 8224 1 8225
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
spec 309 17 3726
spec 18539 1 18540
= 1477 17926
imp 18542 89
all 18543
imp 18544 89
+ 17931 750
= 17 18546
imp 18547 89
all 18548
imp 18549 89
imp 18550 89
imp 18545 18551
imp 18552 89
imp 18553 89
imp 17924 18554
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
imp 12081 1131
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
= 6131 18588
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
imp 18030 18618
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
imp 17951 18647
imp 18648 89
imp 18649 89
all 18650
imp 18651 89
imp 2230 18652
imp 2417 18653
imp 18654 89
imp 18026 18655
imp 18656 89
imp 18657 89
imp 18635 18658
imp 18659 89
imp 1445 191
= 8 757
imp 18662 89
all 18663
imp 18664 89
= 6131 1395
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
imp 4852 2464
imp 1616 18687
all 18688
all 18689
all 18690
imp 18686 18691
imp 2860 18692
spec 2472 127 3726
spec 18693 112 18694
mp 2635 18695 3726
mp 18660 18696 3726
spec 18634 17 18697
spec 18630 5 18698
spec 18579 1 18699
mp 1616 18700 3726
mp 2463 18701 3726
mp 1765 18702 3726
imp 12081 191
imp 18576 18704
imp 18565 18705
imp 18627 2474
imp 18613 18707
all 18708
imp 1838 2474
imp 1827 18710
all 18711
all 18712
imp 4852 2474
imp 1616 18714
all 18715
all 18716
all 18717
spec 18718 112 3726
spec 18713 17 18719
spec 18709 5 18720
spec 18706 1 18721
mp 1616 18722 3726
mp 2463 18723 3726
mp 1765 18724 3726
subst 1748 1 0 18725 4070
subst 2531 1 51 18703 18726
mp 4077 4803 18727
mp 89 3726 18728
intro 18729
gen 18730
mp 4889 4891 18731
intro 18732
dne 18733
mp 89 3726 18734
intro 18735
gen 18736
mp 16868 18541 18737
intro 18738
dne 18739
mp 89 3726 18740
intro 18741
gen 18742
mp 8223 18525 18743
intro 18744
dne 18745
mp 89 3726 18746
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
spec 2182 1 3726
imp 552 402
imp 121 18760
spec 214 5 3726
spec 18761 51 18762
imp 1906 89
imp 2085 89
imp 18765 2128
spec 1999 51 3726
spec 18766 5 18767
= 1589 359
imp 18769 89
all 18770
imp 18771 89
spec 181 127 3726
+ 12243 1
= 18774 359
imp 18775 89
all 18776
imp 18777 89
= 1589 12243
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
imp 18792 17011
imp 18787 18793
= 6131 17
imp 18795 89
all 18796
imp 18797 89
= 6131 5
imp 18799 89
all 18800
imp 18801 89
imp 108 18802
imp 18798 18803
all 18804
spec 125 357 3726
spec 18805 12242 18806
spec 18794 127 18807
subst 12345 12242 3730 12284 12282
subst 3777 3730 12242 18809 3832
imp 13571 1410
all 18811
all 18812
* 359 450
s 18814
+ 18815 1
= 18816 13577
imp 18817 89
all 18818
imp 18819 89
+ 13582 18814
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
imp 13632 1410
all 18887
all 18888
imp 18889 13676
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
imp 18900 17011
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
imp 17007 18955
imp 18954 18956
imp 2417 18957
all 18958
imp 2412 268
imp 4970 268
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
imp 4975 18989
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
spec 2349 450 3726
spec 19035 127 19036
spec 19007 112 19037
spec 18959 231 19038
spec 18904 12242 19039
mp 2417 19040 13221
mp 18660 19041 3726
spec 92 231 3726
mp 18844 19042 19043
s 12243
+ 19045 1
= 19046 13638
imp 19047 89
all 19048
imp 19049 89
+ 13643 12243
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
imp 17951 19070
imp 1005 1410
all 19072
all 19073
= 19046 1014
imp 19075 89
all 19076
imp 19077 89
+ 1019 12243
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
spec 1042 450 3726
spec 19100 112 19101
spec 19071 17 19102
mp 1616 19103 3726
mp 18840 19044 19104
subst 17011 12242 2720 12285 19105
subst 17011 2720 12242 18810 19106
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
all 17397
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
spec 2384 127 3726
spec 19148 17 19149
spec 19137 5 19150
spec 19123 450 19151
imp 17951 223
spec 11371 112 11373
spec 19153 17 19154
mp 1616 19155 3726
mp 274 19152 19156
mp 2463 19157 3726
mp 19109 3726 3726
intro 19159
intro 19160
mp 19112 19158 19161
intro 19162
dne 19163
mp 1906 19164 3726
mp 18778 19108 19165
mp 18772 18773 19166
intro 19167
mp 18764 18768 19168
mp 1899 18763 19169
+ 12252 1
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
mp 2463 19181 3726
mp 19177 3726 3726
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
spec 125 12250 3726
spec 19221 17 19222
spec 19208 127 19223
= 12250 17
= 12252 1
imp 19226 19206
spec 110 12250 3726
spec 19227 17 19228
mp 19225 19229 12258
mp 19196 19224 19230
= 2244 359
imp 19232 89
all 19233
imp 19234 89
= 128 750
imp 19236 89
all 19237
imp 19238 89
= 7407 5
imp 19240 89
all 19241
imp 19242 89
imp 19243 848
imp 19239 19244
= 2244 17
imp 19246 89
all 19247
imp 19248 89
imp 108 12965
imp 19249 19250
all 19251
spec 125 17 3726
spec 19252 127 19253
spec 19245 127 19254
imp 17951 18639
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
imp 4975 19271
all 19272
all 19273
imp 2431 614
imp 625 19275
imp 19028 19276
imp 610 19277
all 19278
all 19279
all 19280
spec 2406 450 3726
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
spec 13922 127 13923
spec 97 127 3726
mp 19292 19293 19294
subst 191 0 127 3726 4793
mp 1446 3726 19296
intro 19297
mp 19288 19295 19298
mp 2230 19286 19299
mp 18660 19300 3726
mp 17089 19301 17122
mp 1616 19302 3726
mp 19192 19255 19303
= 127 127
imp 6204 19243
spec 110 127 3726
spec 19306 127 19307
refl 127
law 19309
mp 19305 19308 19310
mp 19235 19304 19311
mp 19192 19231 19312
mp 19175 19188 19313
mp 301 19170 19314
subst 14166 5 51 19315 3726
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
imp 7411 1328
imp 17921 13706
all 19336
all 19337
imp 19338 17940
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
imp 18026 19365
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
imp 7479 1446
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
= 6131 1163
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
imp 895 13706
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
imp 12399 268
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
imp 12404 268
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
spec 2394 127 3726
spec 19629 112 19630
spec 19551 17 19631
spec 19473 5 19632
spec 19393 1 19633
imp 19243 89
imp 19635 18030
spec 355 127 3726
spec 19636 51 19637
mp 19330 19638 3726
mp 2243 19634 19639
mp 610 19640 3726
mp 2317 19641 3726
mp 625 19642 3726
mp 1280 19643 3726
mp 614 3726 19644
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
spec 1133 127 3726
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
spec 2396 5 3726
imp 7411 191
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
imp 7411 19728
imp 7479 191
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
imp 7479 19752
all 19753
spec 2401 127 3726
spec 19754 112 19755
spec 19729 17 19756
mp 2248 19757 3726
mp 2317 19758 3726
subst 121 17 0 19759 3726
mp 19711 19712 19760
subst 19707 5 0 19761 3726
mp 19660 19677 19762
subst 1748 1 51 19763 4070
subst 2296 51 1 19764 3726
mp 614 3726 19765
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
mp 1954 3726 3726
intro 19782
intro 19783
mp 1989 3726 19784
intro 19785
dne 19786
mp 1953 19787 3726
intro 19788
intro 19789
gen 19790
gen 19791
gen 19792
mp 2402 19781 19793
intro 19794
spec 214 1 3726
spec 213 0 19796
mp 2138 19797 3726
mp 97 19798 16846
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
spec 1995 127 3726
spec 19810 112 19811
spec 19806 17 19812
mp 2243 19813 3726
mp 610 19814 3726
mp 2317 19815 3726
= 128 17
imp 19817 89
all 19818
imp 19819 89
imp 108 848
imp 19820 19821
all 19822
spec 125 5 3726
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
imp 1585 13706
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
imp 17921 19414
all 19864
all 19865
= 358 17926
imp 19867 89
all 19868
imp 19869 89
+ 17931 127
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
imp 4975 19893
all 19894
= 7407 112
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
imp 5085 19943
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
imp 5240 19974
all 19975
all 19976
all 19977
spec 2238 359 3726
spec 19978 17 19979
spec 19946 112 19980
spec 19895 5 19981
spec 19859 1 19982
imp 2085 223
imp 1695 19984
imp 108 223
imp 301 19986
all 19987
spec 125 51 3726
spec 19988 450 19989
spec 19985 359 19990
spec 102 51 3726
mp 1695 19991 19992
mp 19334 19993 3726
mp 1451 19983 19994
mp 19374 19995 3726
mp 19837 19996 3726
mp 2292 19997 3726
mp 108 19826 19998
mp 2296 19999 3726
intro 20000
mp 2300 3726 3726
intro 20002
intro 20003
mp 2302 3726 20004
intro 20005
dne 20006
mp 2300 20001 20007
intro 20008
mp 2296 3726 3726
intro 20010
intro 20011
mp 2302 3726 20012
intro 20013
dne 20014
mp 2296 20009 20015
intro 20016
mp 2303 3726 3726
intro 20018
intro 20019
mp 2305 3726 20020
intro 20021
dne 20022
mp 2303 20017 20023
intro 20024
mp 2292 3726 3726
intro 20026
intro 20027
mp 2305 3726 20028
intro 20029
dne 20030
mp 2292 20025 20031
intro 20032
mp 2306 20033 3726
mp 19453 3726 20034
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
spec 125 70 3726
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
imp 17089 20096
= 18616 19124
imp 20098 89
all 20099
imp 20100 89
imp 108 20101
imp 19235 20102
all 20103
= 12132 148
imp 20105 89
all 20106
imp 20107 89
imp 108 20108
imp 19899 20109
all 20110
all 20111
spec 157 17 3726
spec 20112 17 20113
spec 20104 1 20114
spec 20097 5 20115
spec 92 17 3726
mp 20091 20116 20117
mp 204 20118 3726
mp 20058 20087 20119
imp 400 89
all 20121
imp 20122 89
imp 610 20123
imp 20124 89
imp 8271 20125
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
spec 448 112 3726
spec 20145 17 20146
spec 20130 5 20147
mp 291 20148 3726
mp 20054 20120 20149
intro 20150
mp 2375 3726 20151
= 358 127
imp 20153 89
all 20154
imp 20155 89
spec 181 112 3726
= 358 148
imp 20158 89
all 20159
imp 20160 89
= 1589 146
imp 20162 89
all 20163
imp 20164 89
imp 20070 12924
imp 20165 20166
spec 17014 70 17015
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
imp 20189 12924
imp 20184 20190
spec 17014 2363 17015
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
spec 2371 112 3726
spec 20207 17 20208
spec 20200 5 20209
mp 274 20210 3726
mp 291 20211 3726
mp 20179 20193 20212
= 20185 395
imp 20214 89
all 20215
imp 20216 89
imp 16838 20217
imp 17089 20218
spec 20104 6 20114
spec 20219 1 20220
mp 20091 20221 20117
imp 204 89
spec 355 1 3726
spec 354 5 20224
mp 20223 20225 3726
mp 186 20222 20226
mp 20175 20213 20227
mp 20161 20169 20228
mp 2374 20229 3726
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
mp 302 3726 3726
intro 20245
intro 20246
mp 304 3726 20247
intro 20248
dne 20249
mp 301 20250 3726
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
imp 20273 12924
imp 20268 20274
+ 1 69
s 20276
spec 17014 20277 17015
spec 20275 2363 20278
= 231 20277
spec 17044 20277 17045
= 357 193
= 1 20252
= 20252 8
refl 20276
law 20285
subst 20284 69 2139 13392 20286
subst 20283 20276 13307 20287 20286
subst 13383 13307 20276 20288 13396
= 1 687
subst 20290 254 112 3726 13394
subst 6399 254 20276 20289 20291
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
spec 125 20277 3726
spec 20333 20334 20335
spec 20319 2363 20336
= 280 279
imp 20338 89
all 20339
imp 20340 89
= 20269 3766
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
spec 2361 1 3726
spec 2360 17 20358
spec 20357 69 20359
spec 20347 69 20360
mp 253 20361 3726
spec 92 69 3726
mp 20341 20362 20363
mp 20307 20337 20364
= 20334 2363
= 20298 1
imp 20367 20317
spec 110 20334 3726
spec 20368 2363 20369
+ 2139 17
= 1 20170
= 20170 1
* 17 3803
* 112 3739
= 20375 1
+ 17 2139
spec 3757 2139 3758
+ 12250 69
+ 12252 279
= 20380 1
= 20298 113
refl 20334
law 20383
subst 20382 69 2139 13392 20384
= 20380 13475
refl 20379
law 20387
subst 20386 12250 17 12258 20388
subst 20381 20334 20377 20385 20389
spec 12270 5 12277
subst 20376 20379 20377 20390 20391
subst 20376 20377 20371 20378 20392
= 20170 313
= 25 42
spec 15 5 3726
spec 20395 51 20396
= 1 3751
= 3751 1
+ 17 0
s 20400
= 20401 193
refl 13103
law 20403
subst 20402 13102 5 16373 20404
addS 5 0
law 20406
subst 20399 13103 6 20405 20407
refl 13098
law 20409
subst 20398 13098 6 20408 20410
subst 3714 13098 3803 20397 20411
refl 2363
law 20413
subst 20394 6 3803 20412 20414
subst 20373 20374 20371 20393 20415
subst 20372 2363 20371 20416 20414
subst 20367 20377 20371 20378 20385
subst 20367 20371 2363 20417 20418
mp 20366 20370 20419
mp 20303 20365 20420
mp 20258 20297 20421
intro 20422
mp 255 3726 3726
intro 20424
intro 20425
mp 257 3726 20426
intro 20427
dne 20428
mp 255 20423 20429
intro 20430
mp 257 3726 13519
intro 20432
dne 20433
mp 253 20431 20434
intro 20435
mp 258 20436 3726
mp 20179 3726 20437
intro 20438
gen 20439
mp 260 20251 20440
intro 20441
dne 20442
intro 20443
intro 20444
gen 20445
gen 20446
gen 20447
mp 2372 20244 20448
intro 20449
+ 357 17
+ 20451 1
= 20452 135
imp 20453 89
all 20454
imp 20455 89
= 2352 20451
imp 20457 89
all 20458
imp 20459 89
+ 359 112
s 20461
+ 20462 1
+ 360 112
= 20463 20464
imp 20465 89
all 20466
imp 20467 89
+ 20464 1
= 20469 5
imp 20470 89
all 20471
imp 20472 89
= 20463 5
imp 20474 89
all 20475
imp 20476 89
imp 20473 20477
imp 20468 20478
+ 1293 1
= 20480 17
imp 20481 89
all 20482
imp 20483 89
= 20480 5
imp 20485 89
all 20486
imp 20487 89
imp 108 20488
imp 20484 20489
all 20490
+ 231 5
s 135
spec 125 20493 3726
spec 20491 20492 20494
spec 20479 25 20495
= 20493 20492
= 2351 1
imp 20498 20477
spec 110 20493 3726
spec 20499 20492 20500
= 1 20451
s 128
= 358 20503
spec 11 112 3726
spec 20504 5 20505
refl 20492
law 20507
subst 20502 20492 20493 20506 20508
mp 20497 20501 20509
mp 20460 20496 20510
= 1589 127
imp 20512 89
all 20513
imp 20514 89
= 20469 3766
imp 20516 89
all 20517
imp 20518 89
imp 121 20519
imp 20515 20520
= 1477 359
imp 20522 89
all 20523
imp 20524 89
+ 1001 17
+ 20526 1
= 20527 717
imp 20528 89
all 20529
imp 20530 89
imp 108 20531
imp 20525 20532
all 20533
= 6131 112
imp 20535 89
all 20536
imp 20537 89
+ 3167 17
+ 20539 1
= 20540 135
imp 20541 89
all 20542
imp 20543 89
imp 108 20544
imp 20538 20545
all 20546
all 20547
spec 144 231 3726
spec 20548 17 20549
spec 20534 5 20550
spec 20521 1 20551
mp 430 20552 3726
mp 108 20553 3726
mp 20456 20511 20554
intro 20555
intro 20556
gen 20557
gen 20558
gen 20559
gen 20560
mp 2362 20450 20561
intro 20562
imp 614 89
spec 354 112 20224
= 380 112
imp 20566 89
all 20567
imp 20568 89
spec 181 17 3726
imp 121 2325
imp 430 20571
= 1589 17
imp 20573 89
all 20574
imp 20575 89
imp 108 12924
imp 20576 20577
all 20578
spec 125 168 3726
spec 20579 5 20580
spec 20572 17 20581
mp 2321 20582 3726
imp 2296 19374
imp 19388 20584
imp 19370 20585
imp 19334 20586
imp 18639 19453
imp 19467 20588
imp 19449 20589
imp 19397 20590
all 20591
imp 18665 625
imp 19544 20593
imp 19530 20594
imp 19477 20595
all 20596
all 20597
imp 19621 2336
imp 19607 20599
imp 19555 20600
all 20601
all 20602
all 20603
spec 2343 127 3726
spec 20604 112 20605
spec 20598 17 20606
spec 20592 5 20607
spec 20587 1 20608
mp 2243 20609 3726
mp 2317 20610 3726
mp 1280 20611 3726
mp 614 20612 3726
mp 625 20583 20613
mp 20569 20570 20614
intro 20615
mp 20564 20565 20616
intro 20617
intro 20618
intro 20619
intro 20620
gen 20621
gen 20622
gen 20623
gen 20624
gen 20625
mp 2350 20563 20626
intro 20627
imp 2321 89
imp 2325 89
imp 20630 614
spec 1999 17 3726
spec 20631 5 20632
spec 17014 1 17015
spec 20578 112 20634
imp 19388 12924
imp 430 20636
imp 19370 20637
imp 2230 20638
imp 19334 20639
imp 19467 17011
imp 20576 20641
imp 19449 20642
imp 1451 20643
imp 19397 20644
all 20645
imp 19544 18802
imp 2321 20647
imp 19530 20648
imp 2768 20649
imp 19477 20650
all 20651
all 20652
imp 19621 2325
imp 2321 20654
imp 19607 20655
imp 610 20656
imp 19555 20657
all 20658
all 20659
all 20660
spec 2334 127 3726
spec 20661 112 20662
spec 20653 17 20663
spec 20646 5 20664
spec 20640 1 20665
mp 2243 20666 3726
spec 19988 1 19989
spec 19987 112 20668
imp 19388 223
imp 19467 223
all 20671
spec 1388 127 3726
spec 19985 127 19990
mp 1695 20674 19992
mp 2243 20675 3726
mp 2230 20673 20676
spec 20672 5 20677
spec 20670 1 20678
mp 1280 20679 3726
mp 223 20669 20680
mp 614 20681 3726
mp 610 20667 20682
mp 2317 20683 3726
mp 2321 20684 3726
mp 1280 20685 3726
mp 2325 20635 20686
mp 614 20687 3726
mp 20156 20157 20688
intro 20689
mp 20629 20633 20690
intro 20691
intro 20692
intro 20693
intro 20694
gen 20695
gen 20696
gen 20697
gen 20698
gen 20699
mp 2344 20628 20700
intro 20701
= 11382 17
imp 20703 89
all 20704
imp 20705 89
* 17 757
= 1477 20707
imp 20708 89
all 20709
imp 20710 89
+ 20707 1
= 20712 5
imp 20713 89
all 20714
imp 20715 89
imp 20716 17011
imp 20711 20717
* 1 359
spec 18805 20719 18806
spec 20718 5 20720
mp 2300 20721 3726
imp 13571 2265
all 20723
all 20724
= 13799 13577
imp 20726 89
all 20727
imp 20728 89
+ 13582 13797
= 17 20730
imp 20731 89
all 20732
imp 20733 89
imp 20734 89
imp 20729 20735
imp 20736 89
imp 20737 89
imp 20725 20738
imp 20739 89
imp 20740 89
imp 466 20741
imp 20742 89
imp 20743 89
all 20744
imp 20745 89
imp 20746 89
all 20747
imp 20748 89
imp 13632 13706
all 20750
all 20751
* 127 935
s 20753
+ 20754 1
= 20755 13638
imp 20756 89
all 20757
imp 20758 89
+ 13643 20753
= 17 20760
imp 20761 89
all 20762
imp 20763 89
imp 20764 89
imp 20759 20765
imp 20766 89
imp 20767 89
imp 20752 20768
imp 20769 89
imp 20770 89
imp 466 20771
imp 20772 89
imp 20773 89
all 20774
imp 20775 89
imp 20776 89
all 20777
imp 20778 89
imp 19844 2281
imp 20780 89
imp 20781 89
imp 466 20782
imp 20783 89
imp 20784 89
all 20785
imp 20786 89
imp 20787 89
all 20788
imp 20789 89
imp 20790 20716
imp 20779 20791
imp 20515 20792
imp 2768 20793
= 169 1417
imp 20795 89
all 20796
imp 20797 89
imp 20798 19414
all 20799
all 20800
s 1414
* 20802 5
s 20803
= 358 20804
imp 20805 89
all 20806
imp 20807 89
* 1 20804
+ 20809 127
= 17 20810
imp 20811 89
all 20812
imp 20813 89
imp 20814 89
imp 20808 20815
imp 20816 89
imp 20817 89
imp 20801 20818
imp 20819 89
imp 20820 89
imp 466 20821
imp 20822 89
imp 20823 89
all 20824
imp 20825 89
imp 20826 89
all 20827
imp 20828 89
imp 19866 17940
imp 20830 89
imp 20831 89
imp 466 20832
imp 20833 89
imp 20834 89
all 20835
imp 20836 89
imp 20837 89
all 20838
imp 20839 89
imp 20840 108
imp 20829 20841
imp 20525 20842
imp 4975 20843
all 20844
imp 3490 19495
all 20846
all 20847
= 358 3496
imp 20849 89
all 20850
imp 20851 89
+ 3501 127
= 17 20853
imp 20854 89
all 20855
imp 20856 89
imp 20857 89
imp 20852 20858
imp 20859 89
imp 20860 89
imp 20848 20861
imp 20862 89
imp 20863 89
imp 466 20864
imp 20865 89
imp 20866 89
all 20867
imp 20868 89
imp 20869 89
all 20870
imp 20871 89
imp 20872 19941
imp 20538 20873
imp 5085 20874
all 20875
all 20876
spec 19978 231 19979
spec 20877 17 20878
spec 20845 20719 20879
spec 20794 5 20880
mp 1451 20881 19994
mp 430 20882 3726
* 112 935
s 20884
+ 20885 1
= 20886 13638
imp 20887 89
all 20888
imp 20889 89
+ 13643 20884
= 17 20891
imp 20892 89
all 20893
imp 20894 89
imp 20895 89
imp 20890 20896
imp 20897 89
imp 20898 89
imp 20752 20899
imp 20900 89
imp 20901 89
imp 466 20902
imp 20903 89
imp 20904 89
all 20905
imp 20906 89
imp 20907 89
all 20908
imp 20909 89
imp 19349 20910
imp 1005 19414
all 20912
all 20913
* 112 1416
s 20915
+ 20916 1
= 20917 1014
imp 20918 89
all 20919
imp 20920 89
+ 1019 20915
= 17 20922
imp 20923 89
all 20924
imp 20925 89
imp 20926 89
imp 20921 20927
imp 20928 89
imp 20929 89
imp 20914 20930
imp 20931 89
imp 20932 89
imp 466 20933
imp 20934 89
imp 20935 89
all 20936
imp 20937 89
imp 20938 89
all 20939
imp 20940 89
imp 19544 20941
all 20942
spec 1042 359 3726
spec 20943 112 20944
spec 20911 1 20945
mp 2292 20946 3726
mp 20749 20883 20947
mp 19837 20948 3726
mp 20706 20722 20949
intro 20950
mp 2300 20951 20007
intro 20952
mp 2296 20953 20015
intro 20954
mp 2303 20955 20023
intro 20956
mp 2292 20957 20031
intro 20958
mp 2306 20959 3726
mp 20576 3726 20960
intro 20961
gen 20962
mp 2308 19816 20963
intro 20964
dne 20965
intro 20966
intro 20967
intro 20968
intro 20969
intro 20970
gen 20971
gen 20972
gen 20973
gen 20974
gen 20975
mp 2335 20702 20976
intro 20977
= 313 5
imp 20979 89
all 20980
imp 20981 89
imp 192 121
imp 20982 20983
spec 2190 5 3726
spec 20984 1 20985
= 2244 127
imp 20987 89
all 20988
imp 20989 89
imp 17921 2265
all 20991
all 20992
= 1589 17926
imp 20994 89
all 20995
imp 20996 89
+ 17931 359
= 17 20998
imp 20999 89
all 21000
imp 21001 89
imp 21002 89
imp 20997 21003
imp 21004 89
imp 21005 89
imp 20993 21006
imp 21007 89
imp 21008 89
imp 466 21009
imp 21010 89
imp 21011 89
all 21012
imp 21013 89
imp 21014 89
all 21015
imp 21016 89
imp 2292 20982
imp 21017 21018
imp 20990 21019
= 7407 359
imp 21021 89
all 21022
imp 21023 89
imp 18583 13706
all 21025
all 21026
imp 21027 19915
imp 21028 89
imp 21029 89
imp 466 21030
imp 21031 89
imp 21032 89
all 21033
imp 21034 89
imp 21035 89
all 21036
imp 21037 89
imp 19349 2187
imp 21038 21039
imp 21024 21040
all 21041
= 7475 112
imp 21043 89
all 21044
imp 21045 89
imp 1473 19414
all 21047
all 21048
= 358 1480
imp 21050 89
all 21051
imp 21052 89
+ 1485 127
= 17 21054
imp 21055 89
all 21056
imp 21057 89
imp 21058 89
imp 21053 21059
imp 21060 89
imp 21061 89
imp 21049 21062
imp 21063 89
imp 21064 89
imp 466 21065
imp 21066 89
imp 21067 89
all 21068
imp 21069 89
imp 21070 89
all 21071
imp 21072 89
imp 1162 19414
all 21074
all 21075
imp 21076 1197
imp 21077 89
imp 21078 89
imp 466 21079
imp 21080 89
imp 21081 89
all 21082
imp 21083 89
imp 21084 89
all 21085
imp 21086 89
imp 21087 2187
imp 21073 21088
imp 21046 21089
all 21090
all 21091
imp 19498 2207
imp 21093 89
imp 21094 89
imp 466 21095
imp 21096 89
imp 21097 89
all 21098
imp 21099 89
imp 21100 89
all 21101
imp 21102 89
imp 19940 2187
imp 21103 21104
imp 132 21105
all 21106
all 21107
all 21108
spec 2225 127 3726
spec 21109 112 21110
spec 21092 17 21111
spec 21042 5 21112
spec 21020 1 21113
mp 132 21114 3726
mp 2218 21115 3726
mp 2023 21116 3726
mp 2187 20986 21117
spec 4799 1 4800
imp 2292 223
mp 2230 20673 3726
spec 20672 17 21121
spec 21120 1 21122
mp 2023 21123 3726
mp 223 21119 21124
subst 1748 1 0 3726 4070
mp 2531 21125 21126
intro 21127
mp 192 21118 21128
intro 21129
intro 21130
intro 21131
intro 21132
gen 21133
gen 21134
gen 21135
gen 21136
gen 21137
mp 2239 20978 21138
intro 21139
imp 19467 89
all 21141
imp 19544 89
all 21143
imp 21144 89
spec 1047 359 3726
spec 21145 1 21146
= 12272 112
imp 21148 89
all 21149
imp 21150 89
* 359 1
= 21152 5
imp 21153 89
all 21154
imp 21155 89
imp 19338 21006
imp 21157 89
imp 21158 89
imp 466 21159
imp 21160 89
imp 21161 89
all 21162
imp 21163 89
imp 21164 89
all 21165
imp 21166 89
* 750 112
s 21168
+ 21169 1
= 21170 17926
imp 21171 89
all 21172
imp 21173 89
+ 17931 21168
= 17 21175
imp 21176 89
all 21177
imp 21178 89
imp 21179 89
imp 21174 21180
imp 21181 89
imp 21182 89
imp 19338 21183
imp 21184 89
imp 21185 89
imp 466 21186
imp 21187 89
imp 21188 89
all 21189
imp 21190 89
imp 21191 89
all 21192
imp 21193 89
s 2802
+ 21195 1
= 21196 18588
imp 21197 89
all 21198
imp 21199 89
+ 18593 2802
= 17 21201
imp 21202 89
all 21203
imp 21204 89
imp 21205 89
imp 21200 21206
imp 21207 89
imp 21208 89
imp 19417 21209
imp 21210 89
imp 21211 89
imp 466 21212
imp 21213 89
imp 21214 89
all 21215
imp 21216 89
imp 21217 89
all 21218
imp 21219 89
= 395 1
imp 19428 21221
imp 21220 21222
imp 1473 19495
all 21224
all 21225
imp 21226 21062
imp 21227 89
imp 21228 89
imp 466 21229
imp 21230 89
imp 21231 89
all 21232
imp 21233 89
imp 21234 89
all 21235
imp 21236 89
imp 21226 18918
imp 21238 89
imp 21239 89
imp 466 21240
imp 21241 89
imp 21242 89
all 21243
imp 21244 89
imp 21245 89
all 21246
imp 21247 89
imp 21248 104
imp 21237 21249
all 21250
imp 19960 1233
imp 21252 89
imp 21253 89
imp 466 21254
imp 21255 89
imp 21256 89
all 21257
imp 21258 89
imp 21259 89
all 21260
imp 21261 89
imp 19971 104
imp 21262 21263
all 21264
all 21265
spec 1249 750 3726
spec 21266 127 21267
spec 21251 313 21268
spec 21223 17 21269
imp 749 19414
all 21271
all 21272
= 21196 19682
imp 21274 89
all 21275
imp 21276 89
+ 19687 2802
= 17 21278
imp 21279 89
all 21280
imp 21281 89
imp 21282 89
imp 21277 21283
imp 21284 89
imp 21285 89
imp 21273 21286
imp 21287 89
imp 21288 89
imp 466 21289
imp 21290 89
imp 21291 89
all 21292
imp 21293 89
imp 21294 89
all 21295
imp 21296 89
= 169 15884
imp 21298 89
all 21299
imp 21300 89
imp 21301 19414
all 21302
all 21303
s 3086
+ 21305 1
+ 935 359
s 21307
* 21308 5
s 21309
= 21306 21310
imp 21311 89
all 21312
imp 21313 89
* 1 21310
+ 21315 3086
= 17 21316
imp 21317 89
all 21318
imp 21319 89
imp 21320 89
imp 21314 21321
imp 21322 89
imp 21323 89
imp 21304 21324
imp 21325 89
imp 21326 89
imp 466 21327
imp 21328 89
imp 21329 89
all 21330
imp 21331 89
imp 21332 89
all 21333
imp 21334 89
imp 21087 21335
+ 1390 750
= 169 21337
imp 21338 89
all 21339
imp 21340 89
imp 21341 19495
all 21342
all 21343
* 902 112
s 21345
+ 21346 1
+ 1416 127
s 21348
* 21349 5
s 21350
= 21347 21351
imp 21352 89
all 21353
imp 21354 89
* 1 21351
+ 21356 21345
= 17 21357
imp 21358 89
all 21359
imp 21360 89
imp 21361 89
imp 21355 21362
imp 21363 89
imp 21364 89
imp 21344 21365
imp 21366 89
imp 21367 89
imp 466 21368
imp 21369 89
imp 21370 89
all 21371
imp 21372 89
imp 21373 89
all 21374
imp 21375 89
imp 19621 21376
all 21377
= 1477 18588
imp 21379 89
all 21380
imp 21381 89
+ 18593 750
= 17 21383
imp 21384 89
all 21385
imp 21386 89
imp 21387 89
imp 21382 21388
imp 21389 89
imp 21390 89
imp 21027 21391
imp 21392 89
imp 21393 89
imp 466 21394
imp 21395 89
imp 21396 89
all 21397
imp 21398 89
imp 21399 89
all 21400
imp 21401 89
imp 21049 18918
imp 21403 89
imp 21404 89
imp 466 21405
imp 21406 89
imp 21407 89
all 21408
imp 21409 89
imp 21410 89
all 21411
imp 21412 89
imp 895 19572
all 21414
all 21415
imp 21416 989
imp 21417 89
imp 21418 89
imp 466 21419
imp 21420 89
imp 21421 89
all 21422
imp 21423 89
imp 21424 89
all 21425
imp 21426 89
+ 1648 750
= 169 21428
imp 21429 89
all 21430
imp 21431 89
imp 21432 19572
all 21433
all 21434
+ 1469 127
s 21436
* 21437 5
s 21438
= 1291 21439
imp 21440 89
all 21441
imp 21442 89
* 1 21439
+ 21444 1289
= 17 21445
imp 21446 89
all 21447
imp 21448 89
imp 21449 89
imp 21443 21450
imp 21451 89
imp 21452 89
imp 21435 21453
imp 21454 89
imp 21455 89
imp 466 21456
imp 21457 89
imp 21458 89
all 21459
imp 21460 89
imp 21461 89
all 21462
imp 21463 89
imp 21427 21464
all 21465
all 21466
imp 21413 21467
* 5 1639
s 21469
+ 21470 1
= 21471 491
imp 21472 89
all 21473
imp 21474 89
+ 496 21469
= 127 21476
imp 21477 89
all 21478
imp 21479 89
imp 21480 89
imp 21475 21481
imp 21482 89
imp 485 21483
imp 895 21484
all 21485
all 21486
imp 21487 989
imp 21488 89
imp 21489 89
imp 466 21490
imp 21491 89
imp 21492 89
all 21493
imp 21494 89
imp 21495 89
all 21496
imp 21497 89
imp 1285 21484
all 21499
all 21500
imp 21501 1309
imp 21502 89
imp 21503 89
imp 466 21504
imp 21505 89
imp 21506 89
all 21507
imp 21508 89
imp 21509 89
all 21510
imp 21511 89
imp 21498 21512
all 21513
all 21514
imp 19621 21515
all 21516
spec 1326 750 3726
spec 21517 359 21518
spec 21468 112 21519
mp 21402 21520 3726
spec 21378 5 21521
spec 21336 1 21522
mp 19467 21523 3726
subst 21297 717 127 3726 21524
mp 21194 21270 21525
mp 21167 21526 3726
= 313 313
= 12272 395
imp 21529 89
spec 21530 1 3726
refl 313
law 21532
mp 21528 21531 21533
intro 21534
subst 21156 313 17 21527 21535
mp 21151 3726 21536
intro 21537
gen 21538
mp 21142 21147 21539
intro 21540
dne 21541
mp 533 3726 21542
intro 21543
gen 21544
mp 131 3726 21545
intro 21546
dne 21547
intro 21548
intro 21549
intro 21550
gen 21551
gen 21552
gen 21553
gen 21554
gen 21555
mp 2226 21140 21556
intro 21557
all 1342
imp 21559 89
= 113 148
imp 21561 89
all 21562
imp 21563 89
= 128 146
imp 21565 89
all 21566
imp 21567 89
imp 20070 848
imp 21568 21569
spec 19252 70 19253
spec 21570 5 21571
= 128 395
imp 21573 89
all 21574
imp 21575 89
imp 223 21576
spec 547 17 3726
spec 21577 1 21578
spec 13922 1 13923
mp 97 21580 16846
subst 191 0 1 3726 4793
mp 191 3726 21582
intro 21583
mp 4798 21581 21584
mp 223 21579 21585
mp 21564 21572 21586
= 148 1
imp 21588 20070
spec 110 70 3726
spec 21589 5 21590
mp 2184 21591 3726
mp 21560 21587 21592
intro 21593
mul0 17
law 21595
= 148 313
refl 70
law 21598
subst 21597 1 0 3726 21599
subst 21588 18351 0 21596 21600
= 1 148
subst 21602 70 5 3726 21599
subst 402 70 0 21601 21603
mp 269 3726 21604
intro 21605
mp 192 21594 21606
mp 117 3726 21607
intro 21608
gen 21609
mp 2186 3726 21610
intro 21611
dne 21612
intro 21613
intro 21614
gen 21615
gen 21616
mp 2191 21558 21617
intro 21618
imp 1689 3872
+ 1700 51
= 21621 51
imp 21622 89
all 21623
imp 21624 89
imp 21625 89
imp 2417 21626
imp 21627 89
imp 1695 21628
imp 21629 89
imp 21620 21630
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
spec 1067 51 3726
spec 21675 450 21676
spec 21647 1 21677
spec 21646 51 21678
mp 2181 21679 3726
= 4106 51
imp 21681 89
imp 2417 21682
imp 21683 89
+ 4105 1
= 21685 51
imp 21686 89
imp 1753 21687
imp 21688 89
imp 21689 2181
= 4207 51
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
spec 329 51 3726
spec 21703 450 21704
spec 21696 0 21705
spec 21690 51 21706
= 451 6
imp 21708 89
all 21709
imp 21710 89
imp 223 21711
spec 175 51 3726
spec 21712 51 21713
mp 2697 21714 4708
mp 2417 3726 21715
mp 21681 21716 4754
intro 21717
mp 21684 21707 21718
mp 21632 21680 21719
intro 21720
gen 21721
mp 2183 21619 21722
intro 21723
imp 1899 89
spec 198 1 3726
mp 192 21726 3726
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
imp 13793 21753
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
subst 331 5 193 3726 16443
= 2097 1088
imp 21771 89
all 21772
imp 21773 89
imp 21774 89
imp 2095 21775
imp 21776 89
imp 21777 89
imp 13793 21778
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
spec 2123 17 3726
imp 1953 89
imp 848 89
imp 21797 278
spec 355 17 3726
spec 21798 51 21799
mp 21796 21800 3726
mp 1949 21795 21801
spec 21794 1 21802
subst 21769 193 5 21770 21803
mp 21744 3726 21804
intro 21805
gen 21806
mp 196 21727 21807
intro 21808
dne 21809
mp 2167 3726 21810
intro 21811
spec 2165 0 3726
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
spec 2160 5 3726
subst 21841 0 1 21126 21842
mp 1942 21813 21843
intro 21844
mp 2167 3726 21845
intro 21846
mp 192 21812 21847
intro 21848
dne 21849
mp 2167 3726 21850
intro 21851
imp 1953 21841
spec 2163 5 3726
spec 21853 1 21854
mp 1899 21855 3726
mp 1942 21813 21856
intro 21857
mp 2167 3726 21858
intro 21859
mp 21725 21852 21860
intro 21861
dne 21862
gen 21863
gen 21864
mp 2169 21724 21865
intro 21866
mp 1901 3726 4795
mp 1902 3726 4795
spec 181 51 3726
imp 121 2085
imp 1949 21871
imp 108 2085
imp 1906 21873
all 21874
spec 125 450 3726
spec 21875 5 21876
spec 21872 51 21877
mp 1906 21878 3726
mp 1899 21879 3726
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
mp 2129 3726 4795
mp 2130 3726 4795
spec 181 0 3726
= 2 0
imp 21898 89
all 21899
imp 21900 89
imp 97 223
imp 2134 21902
spec 19988 0 19989
spec 21903 0 21904
mp 2134 21905 3726
spec 92 0 3726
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
= 451 2139
imp 21986 89
all 21987
imp 21988 89
imp 21989 89
imp 2128 21990
imp 21991 89
imp 21992 89
imp 1130 21993
imp 21994 89
imp 21995 89
all 21996
imp 21997 89
imp 2697 21998
imp 2085 21999
imp 22000 89
imp 4075 22001
imp 22002 89
imp 22003 89
imp 2129 22004
imp 22005 89
spec 21982 0 3726
spec 1944 1 3726
spec 1943 51 22008
mp 2085 22009 3726
mp 22006 22007 22010
intro 22011
mp 21984 21985 22012
= 489 0
imp 22014 191
= 219 2096
imp 22016 89
all 22017
imp 22018 89
= 8 1012
imp 22020 89
all 22021
imp 22022 89
s 1012
+ 22024 1
= 22025 486
imp 22026 89
all 22027
imp 22028 89
imp 22029 89
imp 22023 22030
imp 22031 89
imp 22032 89
imp 1280 22033
imp 22034 89
imp 22035 89
all 22036
imp 22037 89
imp 22019 22038
imp 2004 22039
imp 22040 89
imp 22015 22041
imp 22042 89
imp 22043 89
imp 21728 22044
imp 22045 89
imp 22046 89
all 22047
imp 22048 89
= 219 231
imp 22050 89
all 22051
imp 22052 89
= 168 0
imp 22054 191
= 8 357
imp 22056 89
all 22057
imp 22058 89
+ 1012 1
= 22060 486
imp 22061 89
all 22062
imp 22063 89
imp 22064 89
imp 22059 22065
imp 22066 89
imp 22067 89
imp 1280 22068
imp 22069 89
imp 22070 89
all 22071
imp 22072 89
imp 22053 22073
imp 2004 22074
imp 22075 89
imp 22055 22076
imp 22077 89
imp 22078 89
imp 21728 22079
imp 22080 89
imp 22081 22073
imp 22053 22082
imp 2004 22083
imp 21766 21758
imp 301 22085
imp 2243 22086
all 22087
spec 1995 17 3726
spec 22088 6 22089
spec 22084 1 22090
mp 1949 22091 3726
spec 229 5 3726
mp 2091 22092 22093
mp 2118 22094 3726
= 2096 0
imp 22096 191
= 219 1012
imp 22098 89
all 22099
imp 22100 89
= 8 3175
imp 22102 89
all 22103
imp 22104 89
s 3175
+ 22106 1
= 22107 1088
imp 22108 89
all 22109
imp 22110 89
imp 22111 89
imp 22105 22112
imp 22113 89
imp 22114 89
imp 13793 22115
imp 22116 89
imp 22117 89
all 22118
imp 22119 89
imp 22101 22120
imp 2243 22121
imp 22122 89
imp 22097 22123
imp 22124 89
imp 22125 89
imp 21745 22126
imp 22127 89
imp 22128 89
all 22129
imp 22130 89
imp 2008 2086
imp 22014 2086
imp 3171 1266
all 22134
all 22135
imp 22136 3191
imp 22137 89
imp 22138 89
imp 466 22139
imp 22140 89
imp 22141 89
all 22142
imp 22143 89
imp 22144 89
all 22145
imp 22146 89
imp 22147 22033
imp 22148 89
imp 22149 89
all 22150
imp 22151 89
imp 22019 22152
imp 2004 22153
imp 22154 89
imp 22133 22155
imp 22156 89
imp 22157 89
imp 22132 22158
imp 22159 89
spec 22129 6 3726
imp 2248 22054
imp 191 22054
imp 20725 13615
imp 22164 89
imp 22165 89
imp 466 22166
imp 22167 89
imp 22168 89
all 22169
imp 22170 89
imp 22171 89
all 22172
imp 22173 89
= 169 1088
imp 22175 89
all 22176
imp 22177 89
imp 22178 89
imp 204 22179
imp 22180 89
imp 22181 89
imp 22174 22182
imp 22183 89
imp 22184 89
all 22185
imp 22186 89
imp 223 22187
imp 2243 22188
imp 22189 89
imp 22163 22190
imp 22191 89
imp 22192 89
imp 22162 22193
imp 22194 89
+ 1969 1
= 22196 2096
imp 22197 89
all 22198
imp 22199 89
* 17 359
+ 22201 1
= 22202 5
imp 22203 89
all 22204
imp 22205 89
= 8 22201
imp 22207 89
all 22208
imp 22209 89
= 1969 1
imp 22210 22211
imp 22206 22212
spec 214 1209 3726
spec 22213 489 22214
= 22025 5
imp 22216 89
all 22217
imp 22218 89
imp 22219 89
imp 22220 22023
spec 1999 489 3726
spec 22221 1209 22222
mp 21938 22223 3726
mp 22200 22215 22224
mp 2101 22225 3726
imp 1005 1178
all 22227
all 22228
* 112 750
s 22230
+ 22231 1
= 22232 1014
imp 22233 89
all 22234
imp 22235 89
+ 1019 22230
= 17 22237
imp 22238 89
all 22239
imp 22240 89
imp 22241 89
imp 22236 22242
imp 22243 89
imp 22244 89
imp 22229 22245
imp 22246 89
imp 22247 89
imp 466 22248
imp 22249 89
imp 22250 89
all 22251
imp 22252 89
imp 22253 89
all 22254
imp 22255 89
imp 22147 22195
imp 2243 22257
imp 7411 269
= 169 970
imp 22260 89
all 22261
imp 22262 89
imp 22263 89
imp 204 22264
imp 22265 89
imp 22266 89
imp 13731 22267
imp 22268 89
imp 22269 89
all 22270
imp 22271 89
imp 223 22272
imp 19334 22273
imp 22274 89
imp 2055 22275
imp 22276 89
imp 22277 89
imp 22259 22278
imp 22279 89
imp 13793 22280
imp 19334 22281
all 22282
spec 2080 112 3726
spec 22283 6 22284
spec 22258 1209 22285
mp 2004 22286 3726
= 13754 3177
imp 22288 89
all 22289
imp 22290 89
+ 3182 13752
= 17 22292
imp 22293 89
all 22294
imp 22295 89
imp 22296 89
imp 22291 22297
imp 22298 89
imp 22299 89
imp 22136 22300
imp 22301 89
imp 22302 89
imp 466 22303
imp 22304 89
imp 22305 89
all 22306
imp 22307 89
imp 22308 89
all 22309
imp 22310 89
imp 2023 22311
spec 13825 5 13826
spec 22312 1 22313
mp 1968 22314 3726
mp 22256 22287 22315
subst 22195 1209 489 22226 22316
mp 22160 22161 22317
intro 22318
mp 22131 3726 22319
intro 22320
imp 22014 269
imp 2023 22033
imp 22323 89
imp 22324 89
all 22325
imp 22326 89
imp 22019 22327
imp 2004 22328
imp 22329 89
imp 22322 22330
imp 22331 89
imp 22332 89
imp 2009 22333
imp 22334 89
spec 22129 5 3726
imp 22096 268
imp 2292 22115
imp 22338 89
imp 22339 89
all 22340
imp 22341 89
imp 22101 22342
imp 2243 22343
imp 22344 89
imp 22337 22345
imp 22346 89
imp 22347 89
imp 2249 22348
imp 22349 89
imp 22029 22350
imp 22023 22351
imp 2023 22352
imp 22101 22353
imp 2243 22354
= 219 3175
imp 22356 89
all 22357
imp 22358 89
= 1012 0
imp 22360 269
= 8 13575
imp 22362 89
all 22363
imp 22364 89
s 13575
+ 22366 1
= 22367 970
imp 22368 89
all 22369
imp 22370 89
imp 22371 89
imp 22365 22372
imp 22373 89
imp 22374 89
imp 13731 22375
imp 22376 89
imp 22377 89
all 22378
imp 22379 89
imp 22359 22380
imp 19334 22381
imp 22382 89
imp 22361 22383
imp 22384 89
imp 22385 89
imp 22259 22386
imp 22387 89
imp 22111 22388
imp 22105 22389
imp 13793 22390
imp 22359 22391
imp 19334 22392
all 22393
= 380 970
imp 22395 89
all 22396
imp 22397 89
imp 7479 269
= 358 1163
imp 22400 89
all 22401
imp 22402 89
imp 22403 89
imp 614 22404
imp 22405 89
imp 22406 89
imp 21087 22407
imp 22408 89
imp 22409 89
all 22410
imp 22411 89
imp 274 22412
imp 19397 22413
imp 22414 89
imp 270 22415
imp 22416 89
imp 22417 89
imp 22399 22418
imp 22419 89
imp 22398 22420
imp 552 22421
imp 19467 22422
imp 274 22423
imp 19397 22424
all 22425
all 22426
spec 2052 112 3726
spec 22427 489 22428
spec 22394 5 22429
spec 22355 1 22430
mp 2004 22431 3726
spec 229 168 3726
mp 22019 22432 22433
mp 1968 22434 3726
= 380 2096
imp 22436 89
all 22437
imp 22438 89
= 25 357
imp 22440 89
all 22441
imp 22442 89
imp 2325 108
imp 22443 22444
spec 125 1 3726
spec 124 168 22446
spec 22445 489 22447
mp 2095 22448 3726
spec 102 168 3726
mp 22439 22449 22450
mp 21931 22435 22451
mp 21937 22452 3726
mp 22335 22336 22453
intro 22454
mp 22131 3726 22455
intro 22456
mp 21938 22321 22457
intro 22458
dne 22459
intro 22460
mp 2101 3726 3726
intro 22462
intro 22463
mp 2103 3726 22464
intro 22465
dne 22466
mp 2101 22461 22467
intro 22468
mp 2095 3726 3726
intro 22470
intro 22471
mp 2103 3726 22472
intro 22473
dne 22474
mp 2095 22469 22475
intro 22476
mp 2104 3726 3726
intro 22478
intro 22479
mp 2106 3726 22480
intro 22481
dne 22482
mp 2104 22477 22483
intro 22484
mp 1968 3726 3726
intro 22486
intro 22487
mp 2106 3726 22488
intro 22489
dne 22490
mp 1968 22485 22491
intro 22492
mp 2107 22493 3726
mp 22131 3726 22494
intro 22495
gen 22496
mp 2109 22095 22497
intro 22498
dne 22499
mp 22049 3726 22500
intro 22501
gen 22502
mp 2120 3726 22503
intro 22504
dne 22505
intro 22506
gen 22507
mp 21959 22013 22508
intro 22509
gen 22510
mp 2124 21920 22511
intro 22512
= 7 1921
imp 22514 89
all 22515
imp 22516 89
imp 2008 268
imp 269 268
= 380 486
imp 22520 89
all 22521
imp 22522 89
imp 22523 89
imp 552 22524
imp 22525 89
imp 22526 89
imp 13751 22527
imp 22528 89
imp 22529 89
all 22530
imp 22531 89
imp 301 22532
imp 2004 22533
imp 22534 89
imp 22519 22535
imp 22536 89
imp 22537 89
imp 22518 22538
imp 22539 89
imp 2059 22540
imp 204 22541
imp 1208 22542
imp 301 22543
imp 2004 22544
imp 2248 269
= 358 1088
imp 22547 89
all 22548
imp 22549 89
imp 22550 89
imp 614 22551
imp 22552 89
imp 22553 89
imp 19388 22554
imp 22555 89
imp 22556 89
all 22557
imp 22558 89
imp 274 22559
imp 2243 22560
imp 22561 89
imp 270 22562
imp 22563 89
imp 22564 89
imp 22546 22565
imp 22566 89
imp 22523 22567
imp 552 22568
imp 1280 22569
imp 274 22570
imp 2243 22571
all 22572
= 358 970
imp 22574 89
all 22575
imp 22576 89
imp 22577 89
imp 614 22578
imp 22579 89
imp 22580 89
imp 13731 22581
imp 22582 89
imp 22583 89
all 22584
imp 22585 89
imp 274 22586
imp 19334 22587
imp 22588 89
imp 270 22589
imp 22590 89
imp 22591 89
imp 22259 22592
imp 22593 89
imp 21749 22594
imp 552 22595
imp 13793 22596
imp 274 22597
imp 19334 22598
all 22599
all 22600
spec 2052 17 3726
spec 22601 1 22602
spec 22573 5 22603
spec 22545 1 22604
mp 1949 22605 3726
imp 1208 223
imp 1280 223
all 22608
spec 1388 17 3726
spec 19985 17 19990
mp 1695 22611 19992
mp 1949 22612 3726
mp 274 22610 22613
spec 22609 5 22614
spec 22607 1 22615
mp 1000 22616 3726
mp 223 22606 22617
mp 1000 22618 3726
spec 92 1 3726
mp 92 22619 22620
+ 453 1
= 22622 1921
imp 22623 89
all 22624
imp 22625 89
= 7 453
imp 22627 89
all 22628
imp 22629 89
= 169 17097
imp 22631 89
all 22632
imp 22633 89
= 17098 5
imp 22635 89
all 22636
imp 22637 89
imp 22638 186
imp 22634 22639
s 55
spec 16841 22641 16842
spec 22640 13492 22642
= 193 22641
imp 13095 186
spec 110 193 3726
spec 22645 22641 22646
= 1 453
= 453 1
= 453 193
refl 22641
law 22651
subst 22650 55 1 12767 22652
subst 22649 193 3775 13115 22653
subst 22649 3775 219 13097 22654
subst 22648 22641 219 22655 22652
subst 13095 219 22641 22656 13116
mp 22644 22647 22657
mp 22630 22643 22658
= 1070 1921
imp 22660 89
all 22661
imp 22662 89
= 22622 148
imp 22664 89
all 22665
imp 22666 89
= 17098 146
imp 22668 89
all 22669
imp 22670 89
imp 20070 22638
imp 22671 22672
+ 17040 1
= 22674 17
imp 22675 89
all 22676
imp 22677 89
= 22674 5
imp 22679 89
all 22680
imp 22681 89
imp 108 22682
imp 22678 22683
all 22684
spec 125 22641 3726
spec 22685 70 22686
spec 22673 13492 22687
= 17098 395
imp 22689 89
all 22690
imp 22691 89
imp 108 22692
imp 301 22693
imp 2004 22694
= 17098 19124
imp 22696 89
all 22697
imp 22698 89
imp 108 22699
imp 301 22700
imp 2243 22701
all 22702
spec 17115 17 17116
spec 22703 1 22704
spec 22695 1 22705
mp 1949 22706 3726
mp 223 22707 22617
mp 92 22708 22620
mp 22667 22688 22709
= 70 13492
spec 21589 13492 21590
spec 13390 1 13391
mp 22711 22712 22713
mp 22663 22710 22714
mp 22626 22659 22715
mp 22517 22621 22716
intro 22717
intro 22718
gen 22719
gen 22720
gen 22721
mp 2081 22513 22722
intro 22723
imp 12965 2085
imp 2243 22725
spec 21875 112 21876
spec 22726 51 22727
mp 2004 22728 3726
mp 2008 22729 3726
mp 2412 21870 22730
intro 22731
dne 22732
intro 22733
mp 2009 3726 22734
= 113 0
imp 22736 89
all 22737
imp 22738 89
imp 848 223
imp 610 22740
spec 19988 17 19989
spec 22741 0 22742
mp 274 22743 3726
imp 1766 848
spec 110 17 3726
spec 22745 0 22746
mp 268 22747 3726
mp 22739 22744 22748
mp 2134 21897 22749
intro 22750
dne 22751
intro 22752
mp 270 3726 22753
spec 2034 1 3726
mp 552 3726 3726
mp 1973 22756 3726
intro 22757
mp 1976 22486 22758
intro 22759
mp 1979 22755 22760
intro 22761
intro 22762
intro 22763
mp 2038 22754 22764
intro 22765
mp 2041 22735 22766
intro 22767
intro 22768
intro 22769
intro 22770
intro 22771
intro 22772
gen 22773
gen 22774
gen 22775
gen 22776
mp 2053 22724 22777
intro 22778
mp 186 3726 20226
intro 22780
dne 22781
intro 22782
gen 22783
gen 22784
mp 2000 22779 22785
intro 22786
mp 1987 3726 3726
intro 22788
intro 22789
mp 1989 3726 22790
intro 22791
dne 22792
mp 1984 3726 3726
intro 22794
intro 22795
mp 1986 22793 22796
intro 22797
dne 22798
mp 1949 22799 3726
mp 301 22800 3726
intro 22801
intro 22802
intro 22803
gen 22804
gen 22805
gen 22806
mp 1996 22787 22807
intro 22808
imp 1106 509
imp 22810 89
imp 22811 89
imp 466 22812
imp 22813 89
imp 22814 89
all 22815
imp 22816 89
imp 22817 89
all 22818
imp 22819 89
= 7 3782
imp 22821 89
all 22822
imp 22823 89
imp 22824 89
imp 223 22825
imp 22826 89
imp 22827 89
imp 22820 22828
imp 22829 89
spec 1932 51 3726
spec 520 5 3726
mp 22820 3726 22832
mp 223 3726 3726
refl 452
law 22835
subst 3886 452 5 16375 22836
subst 186 5 452 22837 3726
mp 22824 22834 22838
intro 22839
mp 22827 22833 22840
intro 22841
mp 22830 22831 22842
intro 22843
intro 22844
intro 22845
mp 1936 21869 22846
intro 22847
mp 1939 21868 22848
intro 22849
intro 22850
gen 22851
gen 22852
mp 1945 22809 22853
intro 22854
imp 1864 1103
all 22856
all 22857
imp 22858 1883
imp 22859 89
imp 22860 89
imp 466 22861
imp 22862 89
imp 22863 89
all 22864
imp 22865 89
imp 22866 89
all 22867
imp 22868 89
s 13278
+ 22870 1
= 22871 1869
imp 22872 89
all 22873
imp 22874 89
+ 1874 13278
= 17 22876
imp 22877 89
all 22878
imp 22879 89
imp 22880 89
imp 22875 22881
imp 22882 89
imp 22883 89
imp 22858 22884
imp 22885 89
imp 22886 89
imp 466 22887
imp 22888 89
imp 22889 89
all 22890
imp 22891 89
imp 22892 89
all 22893
imp 22894 89
imp 1130 22895
spec 1042 1 3726
spec 1041 0 22897
spec 22896 51 22898
spec 520 1 3726
mp 520 22899 22900
subst 22869 55 1 12767 22901
gen 22902
mp 1895 22855 22903
intro 22904
+ 2856 1390
= 169 22906
imp 22907 89
all 22908
imp 22909 89
imp 22910 1410
all 22911
all 22912
+ 2789 1416
s 22914
* 22915 5
s 22916
= 380 22917
imp 22918 89
all 22919
imp 22920 89
* 1 22917
+ 22922 112
= 17 22923
imp 22924 89
all 22925
imp 22926 89
imp 22927 89
imp 22921 22928
imp 22929 89
imp 22930 89
imp 22913 22931
imp 22932 89
imp 22933 89
imp 466 22934
imp 22935 89
imp 22936 89
all 22937
imp 22938 89
imp 22939 89
all 22940
imp 22941 89
imp 22942 89
all 22943
+ 1416 750
spec 8224 22945 8225
= 254 1639
imp 22947 89
imp 253 22948
imp 22949 89
imp 22950 89
all 22951
imp 22952 89
imp 301 22953
imp 22954 89
imp 297 22955
imp 22956 89
imp 22957 89
all 22958
imp 8239 89
spec 309 1648 3726
spec 22960 1 22961
+ 3403 1639
= 169 22963
imp 22964 89
all 22965
imp 22966 89
imp 22967 1410
all 22968
all 22969
+ 2852 1648
s 22971
* 22972 5
s 22973
= 380 22974
imp 22975 89
all 22976
imp 22977 89
* 1 22974
+ 22979 112
= 17 22980
imp 22981 89
all 22982
imp 22983 89
imp 22984 89
imp 22978 22985
imp 22986 89
imp 22987 89
imp 22970 22988
imp 22989 89
imp 22990 89
imp 466 22991
imp 22992 89
imp 22993 89
all 22994
imp 22995 89
imp 22996 89
all 22997
imp 22998 89
imp 22999 89
all 23000
spec 8224 1649 8225
= 254 2861
imp 23003 89
imp 253 23004
imp 23005 89
imp 23006 89
all 23007
imp 23008 89
imp 301 23009
imp 23010 89
imp 297 23011
imp 23012 89
imp 23013 89
all 23014
imp 23015 89
spec 309 1639 3726
spec 23016 1 23017
= 750 5
imp 1689 23019
= 6131 450
imp 23021 89
all 23022
imp 23023 89
+ 1700 757
= 23025 17
imp 23026 89
all 23027
imp 23028 89
imp 23029 89
imp 23024 23030
imp 23031 89
imp 1695 23032
imp 23033 89
imp 23020 23034
imp 23035 89
= 757 17
imp 1689 23037
= 8340 112
imp 23039 89
all 23040
imp 23041 89
imp 23042 89
imp 8339 23043
imp 23044 89
imp 1695 23045
imp 23046 89
imp 23038 23047
imp 23048 89
= 757 1
imp 12081 23050
imp 23049 23051
spec 12086 750 12116
spec 23052 1 23053
imp 1689 23050
= 8340 5
imp 23056 89
all 23057
imp 23058 89
imp 23059 89
imp 8339 23060
imp 23061 89
imp 1695 23062
imp 23063 89
imp 23055 23064
imp 23065 89
= 280 2861
imp 23067 89
imp 278 23068
imp 23069 89
imp 23070 89
all 23071
imp 23072 89
imp 274 23073
imp 23074 89
imp 270 23075
imp 23076 89
+ 5992 2852
= 169 23078
imp 23079 89
all 23080
imp 23081 89
imp 23082 1410
all 23083
all 23084
s 22963
* 23086 5
s 23087
= 1589 23088
imp 23089 89
all 23090
imp 23091 89
* 1 23088
+ 23093 359
= 17 23094
imp 23095 89
all 23096
imp 23097 89
imp 23098 89
imp 23092 23099
imp 23100 89
imp 23101 89
imp 23085 23102
imp 23103 89
imp 23104 89
imp 466 23105
imp 23106 89
imp 23107 89
all 23108
imp 23109 89
imp 23110 89
all 23111
imp 23112 89
= 5119 2789
imp 23114 89
imp 5089 23115
imp 23116 89
imp 23117 89
all 23118
imp 23119 89
imp 5085 23120
imp 23121 89
imp 5117 23122
imp 23123 89
= 5052 5524
imp 23125 89
all 23126
imp 23127 89
+ 5529 1469
= 17 23129
imp 23130 89
all 23131
imp 23132 89
imp 23133 89
imp 23128 23134
imp 23135 89
imp 23136 89
imp 5520 23137
imp 23138 89
imp 23139 89
imp 466 23140
imp 23141 89
imp 23142 89
all 23143
imp 23144 89
imp 23145 89
all 23146
imp 23147 89
imp 6897 5830
* 2856 2789
+ 23150 1
= 23151 2861
imp 23152 89
imp 10358 23153
imp 23154 89
imp 23155 89
all 23156
imp 23157 89
imp 10354 23158
imp 23159 89
imp 23149 23160
imp 23161 89
= 10325 8713
imp 23163 89
all 23164
imp 23165 89
+ 8718 2861
= 17 23167
imp 23168 89
all 23169
imp 23170 89
imp 23171 89
imp 23166 23172
imp 23173 89
imp 23174 89
imp 8711 23175
imp 23176 89
imp 23177 89
imp 466 23178
imp 23179 89
imp 23180 89
all 23181
imp 23182 89
imp 23183 89
all 23184
imp 23185 89
= 10458 8831
imp 23187 89
all 23188
imp 23189 89
+ 8836 3403
= 17 23191
imp 23192 89
all 23193
imp 23194 89
imp 23195 89
imp 23190 23196
imp 23197 89
imp 23198 89
imp 8829 23199
imp 23200 89
imp 23201 89
imp 466 23202
imp 23203 89
imp 23204 89
all 23205
imp 23206 89
imp 23207 89
all 23208
imp 23209 89
imp 7010 6739
* 2852 1639
+ 23212 1
= 23213 3403
imp 23214 89
imp 10491 23215
imp 23216 89
imp 23217 89
all 23218
imp 23219 89
imp 10487 23220
imp 23221 89
imp 23211 23222
imp 23223 89
= 5207 5672
imp 23225 89
all 23226
imp 23227 89
+ 5677 1390
= 17 23229
imp 23230 89
all 23231
imp 23232 89
imp 23233 89
imp 23228 23234
imp 23235 89
imp 23236 89
imp 5668 23237
imp 23238 89
imp 23239 89
imp 466 23240
imp 23241 89
imp 23242 89
all 23243
imp 23244 89
imp 23245 89
all 23246
imp 23247 89
= 5274 1639
imp 23249 89
imp 5244 23250
imp 23251 89
imp 23252 89
all 23253
imp 23254 89
imp 5240 23255
imp 23256 89
imp 5272 23257
imp 23258 89
+ 6064 2861
= 169 23260
imp 23261 89
all 23262
imp 23263 89
imp 23264 1410
all 23265
all 23266
+ 5886 2856
s 23268
* 23269 5
s 23270
= 1477 23271
imp 23272 89
all 23273
imp 23274 89
* 1 23271
+ 23276 750
= 17 23277
imp 23278 89
all 23279
imp 23280 89
imp 23281 89
imp 23275 23282
imp 23283 89
imp 23284 89
imp 23267 23285
imp 23286 89
imp 23287 89
imp 466 23288
imp 23289 89
imp 23290 89
all 23291
imp 23292 89
imp 23293 89
all 23294
imp 23295 89
= 396 3403
imp 23297 89
imp 394 23298
imp 23299 89
imp 23300 89
all 23301
imp 23302 89
imp 610 23303
imp 23304 89
imp 8271 23305
imp 23306 89
imp 23307 8514
imp 23296 23308
imp 23259 23309
imp 23248 23310
imp 23224 23311
imp 23210 23312
= 10593 8945
imp 23314 89
all 23315
imp 23316 89
+ 8950 5886
= 17 23318
imp 23319 89
all 23320
imp 23321 89
imp 23322 89
imp 23317 23323
imp 23324 89
imp 23325 89
imp 8943 23326
imp 23327 89
imp 23328 89
imp 466 23329
imp 23330 89
imp 23331 89
all 23332
imp 23333 89
imp 23334 89
all 23335
imp 23336 89
imp 7100 6897
* 2861 2856
+ 23339 1
= 23340 5886
imp 23341 89
imp 10626 23342
imp 23343 89
imp 23344 89
all 23345
imp 23346 89
imp 10622 23347
imp 23348 89
imp 23338 23349
imp 23350 89
= 5367 5804
imp 23352 89
all 23353
imp 23354 89
+ 5809 1648
= 17 23356
imp 23357 89
all 23358
imp 23359 89
imp 23360 89
imp 23355 23361
imp 23362 89
imp 23363 89
imp 5800 23364
imp 23365 89
imp 23366 89
imp 466 23367
imp 23368 89
imp 23369 89
all 23370
imp 23371 89
imp 23372 89
all 23373
imp 23374 89
= 5434 2856
imp 23376 89
imp 5404 23377
imp 23378 89
imp 23379 89
all 23380
imp 23381 89
imp 5400 23382
imp 23383 89
imp 5432 23384
imp 23385 89
+ 6814 3403
= 169 23387
imp 23388 89
all 23389
imp 23390 89
imp 23391 1410
all 23392
all 23393
s 23078
* 23395 5
s 23396
= 358 23397
imp 23398 89
all 23399
imp 23400 89
* 1 23397
+ 23402 127
= 17 23403
imp 23404 89
all 23405
imp 23406 89
imp 23407 89
imp 23401 23408
imp 23409 89
imp 23410 89
imp 23394 23411
imp 23412 89
imp 23413 89
imp 466 23414
imp 23415 89
imp 23416 89
all 23417
imp 23418 89
imp 23419 89
all 23420
imp 23421 89
= 254 5886
imp 23423 89
imp 253 23424
imp 23425 89
imp 23426 89
all 23427
imp 23428 89
imp 301 23429
imp 23430 89
imp 297 23431
imp 23432 89
imp 23433 8628
imp 23422 23434
imp 23386 23435
imp 23375 23436
imp 23351 23437
imp 23337 23438
all 23439
= 10719 9048
imp 23441 89
all 23442
imp 23443 89
+ 9053 5992
= 17 23445
imp 23446 89
all 23447
imp 23448 89
imp 23449 89
imp 23444 23450
imp 23451 89
imp 23452 89
imp 9046 23453
imp 23454 89
imp 23455 89
imp 466 23456
imp 23457 89
imp 23458 89
all 23459
imp 23460 89
imp 23461 89
all 23462
imp 23463 89
imp 7183 7010
* 3403 2852
+ 23466 1
= 23467 5992
imp 23468 89
imp 10752 23469
imp 23470 89
imp 23471 89
all 23472
imp 23473 89
imp 10748 23474
imp 23475 89
imp 23465 23476
imp 23477 89
= 5521 5938
imp 23479 89
all 23480
imp 23481 89
+ 5943 2789
= 17 23483
imp 23484 89
all 23485
imp 23486 89
imp 23487 89
imp 23482 23488
imp 23489 89
imp 23490 89
imp 5935 23491
imp 23492 89
imp 23493 89
imp 466 23494
imp 23495 89
imp 23496 89
all 23497
imp 23498 89
imp 23499 89
all 23500
imp 23501 89
imp 5550 268
* 1390 112
+ 23504 1
= 23505 2852
imp 23506 89
imp 5559 23507
imp 23508 89
imp 23509 89
all 23510
imp 23511 89
imp 5555 23512
imp 23513 89
imp 23503 23514
imp 23515 89
+ 6939 5886
= 169 23517
imp 23518 89
all 23519
imp 23520 89
imp 23521 1410
all 23522
all 23523
s 23260
* 23525 5
s 23526
= 358 23527
imp 23528 89
all 23529
imp 23530 89
* 1 23527
+ 23532 127
= 17 23533
imp 23534 89
all 23535
imp 23536 89
imp 23537 89
imp 23531 23538
imp 23539 89
imp 23540 89
imp 23524 23541
imp 23542 89
imp 23543 89
imp 466 23544
imp 23545 89
imp 23546 89
all 23547
imp 23548 89
imp 23549 89
all 23550
imp 23551 89
= 254 5992
imp 23553 89
imp 253 23554
imp 23555 89
imp 23556 89
all 23557
imp 23558 89
imp 301 23559
imp 23560 89
imp 297 23561
imp 23562 89
imp 23563 402
imp 23552 23564
imp 23516 23565
imp 23502 23566
imp 23478 23567
imp 23464 23568
all 23569
all 23570
+ 8759 1
= 23572 9161
imp 23573 89
all 23574
imp 23575 89
+ 9166 6064
= 17 23577
imp 23578 89
all 23579
imp 23580 89
imp 23581 89
imp 23576 23582
imp 23583 89
imp 23584 89
imp 9159 23585
imp 23586 89
imp 23587 89
imp 466 23588
imp 23589 89
imp 23590 89
all 23591
imp 23592 89
imp 23593 89
all 23594
imp 23595 89
imp 7257 7100
= 219 5886
imp 23598 89
all 23599
imp 23600 89
= 7 5992
imp 23602 89
all 23603
imp 23604 89
* 5886 2861
+ 23606 1
= 23607 6064
imp 23608 89
imp 23605 23609
imp 23610 89
imp 23611 89
all 23612
imp 23613 89
imp 23601 23614
imp 23615 89
imp 23597 23616
imp 23617 89
= 1477 8713
imp 23619 89
all 23620
imp 23621 89
+ 8718 750
= 17 23623
imp 23624 89
all 23625
imp 23626 89
imp 23627 89
imp 23622 23628
imp 23629 89
imp 23630 89
imp 8711 23631
imp 23632 89
imp 23633 89
imp 466 23634
imp 23635 89
imp 23636 89
all 23637
imp 23638 89
imp 23639 89
all 23640
imp 23641 89
= 1507 2861
imp 23643 89
imp 394 23644
imp 23645 89
imp 23646 89
all 23647
imp 23648 89
imp 610 23649
imp 23650 89
imp 1506 23651
imp 23652 89
+ 7042 5992
= 169 23654
imp 23655 89
all 23656
imp 23657 89
imp 23658 1410
all 23659
all 23660
s 23387
* 23662 5
s 23663
= 358 23664
imp 23665 89
all 23666
imp 23667 89
* 1 23664
+ 23669 127
= 17 23670
imp 23671 89
all 23672
imp 23673 89
imp 23674 89
imp 23668 23675
imp 23676 89
imp 23677 89
imp 23661 23678
imp 23679 89
imp 23680 89
imp 466 23681
imp 23682 89
imp 23683 89
all 23684
imp 23685 89
imp 23686 89
all 23687
imp 23688 89
imp 11429 402
imp 23689 23690
imp 23653 23691
imp 23642 23692
imp 23618 23693
imp 23596 23694
all 23695
all 23696
all 23697
+ 8876 1
= 23699 9242
imp 23700 89
all 23701
imp 23702 89
+ 9247 6814
= 17 23704
imp 23705 89
all 23706
imp 23707 89
imp 23708 89
imp 23703 23709
imp 23710 89
imp 23711 89
imp 9240 23712
imp 23713 89
imp 23714 89
imp 466 23715
imp 23716 89
imp 23717 89
all 23718
imp 23719 89
imp 23720 89
all 23721
imp 23722 89
imp 7319 1446
= 219 5992
imp 23725 89
all 23726
imp 23727 89
= 7 6064
imp 23729 89
all 23730
imp 23731 89
* 5992 359
+ 23733 1
= 23734 6814
imp 23735 89
imp 23732 23736
imp 23737 89
imp 23738 89
all 23739
imp 23740 89
imp 23728 23741
imp 23742 89
imp 23724 23743
imp 23744 89
= 1477 8831
imp 23746 89
all 23747
imp 23748 89
+ 8836 750
= 17 23750
imp 23751 89
all 23752
imp 23753 89
imp 23754 89
imp 23749 23755
imp 23756 89
imp 23757 89
imp 8829 23758
imp 23759 89
imp 23760 89
imp 466 23761
imp 23762 89
imp 23763 89
all 23764
imp 23765 89
imp 23766 89
all 23767
imp 23768 89
+ 7129 6064
= 169 23770
imp 23771 89
all 23772
imp 23773 89
imp 23774 1410
all 23775
all 23776
s 23517
* 23778 5
s 23779
= 358 23780
imp 23781 89
all 23782
imp 23783 89
* 1 23780
+ 23785 127
= 17 23786
imp 23787 89
all 23788
imp 23789 89
imp 23790 89
imp 23784 23791
imp 23792 89
imp 23793 89
imp 23777 23794
imp 23795 89
imp 23796 89
imp 466 23797
imp 23798 89
imp 23799 89
all 23800
imp 23801 89
imp 23802 89
all 23803
imp 23804 89
imp 11296 402
imp 23805 23806
imp 1518 23807
imp 23769 23808
imp 23745 23809
imp 23723 23810
all 23811
all 23812
all 23813
all 23814
= 169 7209
imp 23816 89
all 23817
imp 23818 89
imp 23819 1410
all 23820
all 23821
* 9105 5
s 23823
= 1415 23824
imp 23825 89
all 23826
imp 23827 89
* 1 23824
+ 23829 902
= 17 23830
imp 23831 89
all 23832
imp 23833 89
imp 23834 89
imp 23828 23835
imp 23836 89
imp 23837 89
imp 23822 23838
imp 23839 89
imp 23840 89
imp 466 23841
imp 23842 89
imp 23843 89
all 23844
imp 23845 89
imp 23846 89
all 23847
imp 23848 89
= 1457 6939
imp 23850 89
imp 1455 23851
imp 23852 89
imp 23853 89
all 23854
imp 23855 89
imp 1451 23856
imp 23857 89
imp 1447 23858
imp 23859 89
= 1477 8945
imp 23861 89
all 23862
imp 23863 89
+ 8950 750
= 17 23865
imp 23866 89
all 23867
imp 23868 89
imp 23869 89
imp 23864 23870
imp 23871 89
imp 23872 89
imp 8943 23873
imp 23874 89
imp 23875 89
imp 466 23876
imp 23877 89
imp 23878 89
all 23879
imp 23880 89
imp 23881 89
all 23882
imp 23883 89
+ 7209 6814
= 169 23885
imp 23886 89
all 23887
imp 23888 89
imp 23889 1410
all 23890
all 23891
s 23654
* 23893 5
s 23894
= 358 23895
imp 23896 89
all 23897
imp 23898 89
* 1 23895
+ 23900 127
= 17 23901
imp 23902 89
all 23903
imp 23904 89
imp 23905 89
imp 23899 23906
imp 23907 89
imp 23908 89
imp 23892 23909
imp 23910 89
imp 23911 89
imp 466 23912
imp 23913 89
imp 23914 89
all 23915
imp 23916 89
imp 23917 89
all 23918
imp 23919 89
imp 11322 402
imp 23920 23921
imp 1518 23922
imp 23884 23923
imp 23860 23924
imp 23849 23925
all 23926
all 23927
all 23928
all 23929
all 23930
= 169 7278
imp 23932 89
all 23933
imp 23934 89
imp 23935 1410
all 23936
all 23937
* 9198 5
s 23939
= 1415 23940
imp 23941 89
all 23942
imp 23943 89
* 1 23940
+ 23945 902
= 17 23946
imp 23947 89
all 23948
imp 23949 89
imp 23950 89
imp 23944 23951
imp 23952 89
imp 23953 89
imp 23938 23954
imp 23955 89
imp 23956 89
imp 466 23957
imp 23958 89
imp 23959 89
all 23960
imp 23961 89
imp 23962 89
all 23963
imp 23964 89
= 1457 7042
imp 23966 89
imp 1455 23967
imp 23968 89
imp 23969 89
all 23970
imp 23971 89
imp 1451 23972
imp 23973 89
imp 1447 23974
imp 23975 89
+ 7278 1469
= 169 23977
imp 23978 89
all 23979
imp 23980 89
imp 23981 1410
all 23982
all 23983
+ 7129 935
s 23985
* 23986 5
s 23987
= 358 23988
imp 23989 89
all 23990
imp 23991 89
* 1 23988
+ 23993 127
= 17 23994
imp 23995 89
all 23996
imp 23997 89
imp 23998 89
imp 23992 23999
imp 24000 89
imp 24001 89
imp 23984 24002
imp 24003 89
imp 24004 89
imp 466 24005
imp 24006 89
imp 24007 89
all 24008
imp 24009 89
imp 24010 89
all 24011
imp 24012 89
= 254 7042
imp 24014 89
imp 253 24015
imp 24016 89
imp 24017 89
all 24018
imp 24019 89
imp 301 24020
imp 24021 89
imp 297 24022
imp 24023 89
imp 24024 402
imp 24013 24025
imp 1518 24026
imp 1505 24027
imp 23976 24028
imp 23965 24029
all 24030
all 24031
all 24032
all 24033
all 24034
all 24035
= 1457 7129
imp 24037 89
imp 1455 24038
imp 24039 89
imp 24040 89
all 24041
imp 24042 89
imp 1451 24043
imp 24044 89
imp 1447 24045
imp 24046 89
= 254 7129
imp 24048 89
imp 253 24049
imp 24050 89
imp 24051 89
all 24052
imp 24053 89
imp 301 24054
imp 24055 89
imp 297 24056
imp 24057 89
imp 24058 402
imp 1555 24059
imp 1518 24060
imp 1505 24061
imp 24047 24062
imp 1444 24063
all 24064
all 24065
all 24066
all 24067
all 24068
all 24069
all 24070
spec 1580 2852 3726
spec 24071 2856 24072
spec 24036 1390 24073
spec 23931 1639 24074
spec 23815 1648 24075
spec 23698 902 24076
spec 23571 757 24077
spec 23440 17 24078
spec 23313 5 24079
mp 23186 24080 3726
mp 23162 24081 3726
mp 23148 24082 3726
mp 23124 24083 3726
mp 23113 24084 3726
mp 23077 24085 3726
subst 23066 757 5 24086 3726
mp 23036 23054 24087
mp 1765 24088 3726
refl 750
law 24090
subst 2560 750 1 24089 24091
= 1457 3403
imp 24093 89
imp 1455 24094
imp 24095 89
imp 24096 89
all 24097
imp 24098 89
imp 1451 24099
imp 24100 89
imp 1447 24101
imp 24102 89
= 1415 23088
imp 24104 89
all 24105
imp 24106 89
+ 23093 902
= 17 24108
imp 24109 89
all 24110
imp 24111 89
imp 24112 89
imp 24107 24113
imp 24114 89
imp 24115 89
imp 23085 24116
imp 24117 89
imp 24118 89
imp 466 24119
imp 24120 89
imp 24121 89
all 24122
imp 24123 89
imp 24124 89
all 24125
imp 24126 89
= 2738 23271
imp 24128 89
all 24129
imp 24130 89
+ 23276 935
= 17 24132
imp 24133 89
all 24134
imp 24135 89
imp 24136 89
imp 24131 24137
imp 24138 89
imp 24139 89
imp 23267 24140
imp 24141 89
imp 24142 89
imp 466 24143
imp 24144 89
imp 24145 89
all 24146
imp 24147 89
imp 24148 89
all 24149
imp 24150 89
= 1507 3403
imp 24152 89
imp 394 24153
imp 24154 89
imp 24155 89
all 24156
imp 24157 89
imp 610 24158
imp 24159 89
imp 1506 24160
imp 24161 89
imp 24162 12082
imp 23296 24163
imp 5303 24164
imp 6796 24165
imp 24151 24166
= 5020 23397
imp 24168 89
all 24169
imp 24170 89
+ 23402 1416
= 17 24172
imp 24173 89
all 24174
imp 24175 89
imp 24176 89
imp 24171 24177
imp 24178 89
imp 24179 89
imp 23394 24180
imp 24181 89
imp 24182 89
imp 466 24183
imp 24184 89
imp 24185 89
all 24186
imp 24187 89
imp 24188 89
all 24189
imp 24190 89
= 4981 5992
imp 24192 89
imp 4979 24193
imp 24194 89
imp 24195 89
all 24196
imp 24197 89
imp 4975 24198
imp 24199 89
imp 4971 24200
imp 24201 89
= 6131 23397
imp 24203 89
all 24204
imp 24205 89
+ 23402 757
= 17 24207
imp 24208 89
all 24209
imp 24210 89
imp 24211 89
imp 24206 24212
imp 24213 89
imp 24214 89
imp 23394 24215
imp 24216 89
imp 24217 89
imp 466 24218
imp 24219 89
imp 24220 89
all 24221
imp 24222 89
imp 24223 89
all 24224
imp 24225 89
= 18616 5886
imp 24227 89
imp 18030 24228
imp 24229 89
imp 24230 89
all 24231
imp 24232 89
imp 2230 24233
imp 24234 89
imp 18614 24235
imp 24236 89
imp 1765 6204
imp 24237 24238
imp 24226 24239
imp 4956 24240
imp 24202 24241
imp 24191 24242
all 24243
= 5052 23527
imp 24245 89
all 24246
imp 24247 89
+ 23532 1469
= 17 24249
imp 24250 89
all 24251
imp 24252 89
imp 24253 89
imp 24248 24254
imp 24255 89
imp 24256 89
imp 23524 24257
imp 24258 89
imp 24259 89
imp 466 24260
imp 24261 89
imp 24262 89
all 24263
imp 24264 89
imp 24265 89
all 24266
imp 24267 89
= 5119 6064
imp 24269 89
imp 5089 24270
imp 24271 89
imp 24272 89
all 24273
imp 24274 89
imp 5085 24275
imp 24276 89
imp 5117 24277
imp 24278 89
= 750 757
imp 1689 24280
= 23025 902
imp 24282 89
all 24283
imp 24284 89
imp 24285 89
imp 23024 24286
imp 24287 89
imp 1695 24288
imp 24289 89
imp 24281 24290
imp 24291 89
= 1589 23527
imp 24293 89
all 24294
imp 24295 89
+ 23532 359
= 17 24297
imp 24298 89
all 24299
imp 24300 89
imp 24301 89
imp 24296 24302
imp 24303 89
imp 24304 89
imp 23524 24305
imp 24306 89
imp 24307 89
imp 466 24308
imp 24309 89
imp 24310 89
all 24311
imp 24312 89
imp 24313 89
all 24314
imp 24315 89
= 280 5992
imp 24317 89
imp 278 24318
imp 24319 89
imp 24320 89
all 24321
imp 24322 89
imp 274 24323
imp 24324 89
imp 270 24325
imp 24326 89
imp 1765 4893
imp 24327 24328
imp 24316 24329
imp 24292 24330
imp 24279 24331
imp 24268 24332
all 24333
all 24334
= 5207 23664
imp 24336 89
all 24337
imp 24338 89
+ 23669 1390
= 17 24340
imp 24341 89
all 24342
imp 24343 89
imp 24344 89
imp 24339 24345
imp 24346 89
imp 24347 89
imp 23661 24348
imp 24349 89
imp 24350 89
imp 466 24351
imp 24352 89
imp 24353 89
all 24354
imp 24355 89
imp 24356 89
all 24357
imp 24358 89
= 5274 6814
imp 24360 89
imp 5244 24361
imp 24362 89
imp 24363 89
all 24364
imp 24365 89
imp 5240 24366
imp 24367 89
imp 5272 24368
imp 24369 89
= 112 902
imp 1689 24371
= 1701 935
imp 24373 89
all 24374
imp 24375 89
imp 24376 89
imp 1699 24377
imp 24378 89
imp 1695 24379
imp 24380 89
imp 24372 24381
imp 24382 89
= 1589 23664
imp 24384 89
all 24385
imp 24386 89
+ 23669 359
= 17 24388
imp 24389 89
all 24390
imp 24391 89
imp 24392 89
imp 24387 24393
imp 24394 89
imp 24395 89
imp 23661 24396
imp 24397 89
imp 24398 89
imp 466 24399
imp 24400 89
imp 24401 89
all 24402
imp 24403 89
imp 24404 89
all 24405
imp 24406 89
imp 8749 1767
imp 24407 24408
imp 24383 24409
imp 24370 24410
imp 24359 24411
all 24412
all 24413
all 24414
= 5367 23780
imp 24416 89
all 24417
imp 24418 89
+ 23785 1648
= 17 24420
imp 24421 89
all 24422
imp 24423 89
imp 24424 89
imp 24419 24425
imp 24426 89
imp 24427 89
imp 23777 24428
imp 24429 89
imp 24430 89
imp 466 24431
imp 24432 89
imp 24433 89
all 24434
imp 24435 89
imp 24436 89
all 24437
imp 24438 89
= 5420 6939
imp 24440 89
imp 5404 24441
imp 24442 89
imp 24443 89
all 24444
imp 24445 89
imp 5400 24446
imp 24447 89
imp 5418 24448
imp 24449 89
= 1589 23780
imp 24451 89
all 24452
imp 24453 89
+ 23785 359
= 17 24455
imp 24456 89
all 24457
imp 24458 89
imp 24459 89
imp 24454 24460
imp 24461 89
imp 24462 89
imp 23777 24463
imp 24464 89
imp 24465 89
imp 466 24466
imp 24467 89
imp 24468 89
all 24469
imp 24470 89
imp 24471 89
all 24472
imp 24473 89
imp 24474 8868
imp 1712 24475
imp 24450 24476
imp 24439 24477
all 24478
all 24479
all 24480
all 24481
= 1415 23895
imp 24483 89
all 24484
imp 24485 89
+ 23900 902
= 17 24487
imp 24488 89
all 24489
imp 24490 89
imp 24491 89
imp 24486 24492
imp 24493 89
imp 24494 89
imp 23892 24495
imp 24496 89
imp 24497 89
imp 466 24498
imp 24499 89
imp 24500 89
all 24501
imp 24502 89
imp 24503 89
all 24504
imp 24505 89
= 1589 23895
imp 24507 89
all 24508
imp 24509 89
+ 23900 359
= 17 24511
imp 24512 89
all 24513
imp 24514 89
imp 24515 89
imp 24510 24516
imp 24517 89
imp 24518 89
imp 23892 24519
imp 24520 89
imp 24521 89
imp 466 24522
imp 24523 89
imp 24524 89
all 24525
imp 24526 89
imp 24527 89
all 24528
imp 24529 89
imp 24530 8982
imp 1712 24531
imp 23976 24532
imp 24506 24533
all 24534
all 24535
all 24536
all 24537
all 24538
= 1415 23988
imp 24540 89
all 24541
imp 24542 89
+ 23993 902
= 17 24544
imp 24545 89
all 24546
imp 24547 89
imp 24548 89
imp 24543 24549
imp 24550 89
imp 24551 89
imp 23984 24552
imp 24553 89
imp 24554 89
imp 466 24555
imp 24556 89
imp 24557 89
all 24558
imp 24559 89
imp 24560 89
all 24561
imp 24562 89
= 1589 23988
imp 24564 89
all 24565
imp 24566 89
+ 23993 359
= 17 24568
imp 24569 89
all 24570
imp 24571 89
imp 24572 89
imp 24567 24573
imp 24574 89
imp 24575 89
imp 23984 24576
imp 24577 89
imp 24578 89
imp 466 24579
imp 24580 89
imp 24581 89
all 24582
imp 24583 89
imp 24584 89
all 24585
imp 24586 89
imp 24587 9085
imp 1712 24588
imp 24047 24589
imp 24563 24590
all 24591
all 24592
all 24593
all 24594
all 24595
all 24596
spec 24597 1390 3726
spec 24539 359 24598
spec 24482 127 24599
spec 24415 112 24600
spec 24335 17 24601
spec 24244 5 24602
spec 24167 1 24603
mp 24127 24604 3726
mp 24103 24605 3726
mp 1712 24606 3726
mp 23113 24607 3726
mp 23077 24608 3726
mp 1765 24609 3726
subst 6399 1 750 24092 24610
= 935 127
imp 1689 24612
= 8578 359
imp 24614 89
all 24615
imp 24616 89
imp 24617 89
imp 8577 24618
imp 24619 89
imp 1695 24620
imp 24621 89
imp 24613 24622
imp 24623 89
= 1416 359
imp 1689 24625
= 8693 750
imp 24627 89
all 24628
imp 24629 89
imp 24630 89
imp 8692 24631
imp 24632 89
imp 1695 24633
imp 24634 89
imp 24626 24635
imp 24636 89
imp 11558 8750
imp 24637 24638
imp 11641 104
imp 10276 24640
all 24641
= 1051 902
imp 24643 89
all 24644
imp 24645 89
imp 24646 89
imp 952 24647
imp 24648 89
imp 274 24649
imp 24650 89
imp 2538 24651
imp 24652 89
imp 16945 104
imp 24653 24654
all 24655
all 24656
spec 1067 127 3726
spec 24657 450 24658
spec 24642 935 24659
spec 24639 112 24660
imp 1689 8750
= 8693 5
imp 24663 89
all 24664
imp 24665 89
imp 24666 89
imp 8692 24667
imp 24668 89
imp 1695 24669
imp 24670 89
imp 24662 24671
imp 24672 89
= 8559 1639
imp 24674 89
imp 5559 24675
imp 24676 89
imp 24677 89
all 24678
imp 24679 89
imp 5555 24680
imp 24681 89
imp 8557 24682
imp 24683 89
= 10388 3403
imp 24685 89
imp 10358 24686
imp 24687 89
imp 24688 89
all 24689
imp 24690 89
imp 10354 24691
imp 24692 89
imp 10386 24693
imp 24694 89
imp 7010 6897
* 2852 2856
+ 24697 1
= 24698 5886
imp 24699 89
imp 10491 24700
imp 24701 89
imp 24702 89
all 24703
imp 24704 89
imp 10487 24705
imp 24706 89
imp 24696 24707
imp 24708 89
= 8674 2856
imp 24710 89
imp 5707 24711
imp 24712 89
imp 24713 89
all 24714
imp 24715 89
imp 5703 24716
imp 24717 89
imp 8672 24718
imp 24719 89
= 4868 5886
imp 24721 89
imp 2772 24722
imp 24723 89
imp 24724 89
all 24725
imp 24726 89
imp 2768 24727
imp 24728 89
imp 4867 24729
imp 24730 89
imp 24731 8309
imp 24151 24732
imp 24720 24733
imp 5697 24734
imp 24709 24735
imp 23210 24736
imp 7100 7010
* 2861 2852
+ 24739 1
= 24740 5992
imp 24741 89
imp 10626 24742
imp 24743 89
imp 24744 89
all 24745
imp 24746 89
imp 10622 24747
imp 24748 89
imp 24738 24749
imp 24750 89
= 8797 2852
imp 24752 89
imp 5839 24753
imp 24754 89
imp 24755 89
all 24756
imp 24757 89
imp 5835 24758
imp 24759 89
imp 8795 24760
imp 24761 89
= 1390 1
imp 23563 24763
imp 23422 24764
imp 24762 24765
imp 5829 24766
imp 24751 24767
imp 23337 24768
all 24769
imp 7183 7100
* 3403 2861
+ 24772 1
= 24773 6064
imp 24774 89
imp 10752 24775
imp 24776 89
imp 24777 89
all 24778
imp 24779 89
imp 10748 24780
imp 24781 89
imp 24771 24782
imp 24783 89
= 8884 5938
imp 24785 89
all 24786
imp 24787 89
+ 5943 2852
= 17 24789
imp 24790 89
all 24791
imp 24792 89
imp 24793 89
imp 24788 24794
imp 24795 89
imp 24796 89
imp 5935 24797
imp 24798 89
imp 24799 89
imp 466 24800
imp 24801 89
imp 24802 89
all 24803
imp 24804 89
imp 24805 89
all 24806
imp 24807 89
imp 6739 268
* 1639 112
+ 24810 1
= 24811 2861
imp 24812 89
imp 8921 24813
imp 24814 89
imp 24815 89
all 24816
imp 24817 89
imp 8917 24818
imp 24819 89
imp 24809 24820
imp 24821 89
imp 23552 23690
imp 24822 24823
imp 24808 24824
imp 24784 24825
imp 23464 24826
all 24827
all 24828
imp 7257 7183
* 5886 3403
+ 24831 1
= 24832 6814
imp 24833 89
imp 23605 24834
imp 24835 89
imp 24836 89
all 24837
imp 24838 89
imp 23601 24839
imp 24840 89
imp 24830 24841
imp 24842 89
imp 23689 23806
imp 24162 24844
imp 23642 24845
imp 24843 24846
imp 23596 24847
all 24848
all 24849
all 24850
= 23734 6939
imp 24852 89
imp 23732 24853
imp 24854 89
imp 24855 89
all 24856
imp 24857 89
imp 23728 24858
imp 24859 89
imp 23724 24860
imp 24861 89
imp 23805 23921
imp 1518 24863
imp 23769 24864
imp 24862 24865
imp 23723 24866
all 24867
all 24868
all 24869
all 24870
imp 23920 24025
imp 1518 24872
imp 23884 24873
imp 23976 24874
imp 23849 24875
all 24876
all 24877
all 24878
all 24879
all 24880
imp 24013 24059
imp 1518 24882
imp 1505 24883
imp 24047 24884
imp 23965 24885
all 24886
all 24887
all 24888
all 24889
all 24890
all 24891
= 1457 7209
imp 24893 89
imp 1455 24894
imp 24895 89
imp 24896 89
all 24897
imp 24898 89
imp 1451 24899
imp 24900 89
imp 1447 24901
imp 24902 89
= 254 7209
imp 24904 89
imp 253 24905
imp 24906 89
imp 24907 89
all 24908
imp 24909 89
imp 301 24910
imp 24911 89
imp 297 24912
imp 24913 89
imp 24914 402
imp 1555 24915
imp 1518 24916
imp 1505 24917
imp 24903 24918
imp 1444 24919
all 24920
all 24921
all 24922
all 24923
all 24924
all 24925
all 24926
spec 1580 2861 3726
spec 24927 2856 24928
spec 24892 1390 24929
spec 24881 1639 24930
spec 24871 2789 24931
spec 24851 1469 24932
spec 24829 1416 24933
spec 24770 359 24934
spec 24737 127 24935
mp 23186 24936 3726
mp 24695 24937 3726
mp 5549 24938 3726
mp 24684 24939 3726
mp 24127 24940 3726
mp 24103 24941 3726
subst 24673 1416 127 24942 3726
mp 24624 24661 24943
mp 1712 24944 3726
subst 8750 112 750 24611 24945
mp 8307 3726 24946
intro 24947
gen 24948
mp 4889 4891 24949
intro 24950
dne 24951
mp 8306 3726 24952
intro 24953
gen 24954
mp 8252 23018 24955
intro 24956
dne 24957
mp 8286 3726 24958
intro 24959
gen 24960
mp 23001 23002 24961
intro 24962
dne 24963
mp 8270 3726 24964
intro 24965
gen 24966
mp 4889 4891 24967
intro 24968
dne 24969
mp 4892 3726 24970
intro 24971
gen 24972
mp 22959 22962 24973
intro 24974
dne 24975
mp 4887 3726 24976
intro 24977
gen 24978
mp 22944 22946 24979
intro 24980
dne 24981
intro 24982
intro 24983
intro 24984
intro 24985
intro 24986
intro 24987
gen 24988
gen 24989
gen 24990
gen 24991
gen 24992
gen 24993
gen 24994
intro 24995
intro 24996
intro 24997
intro 24998
gen 24999
gen 25000
gen 25001
gen 25002
gen 25003
gen 25004
mp 1860 22905 25005
intro 25006
= 13275 935
imp 25008 89
imp 253 25009
imp 25010 89
imp 25011 89
all 25012
imp 25013 89
imp 301 25014
imp 25015 89
imp 22519 25016
imp 25017 89
imp 268 1328
= 13323 1416
imp 25020 89
imp 278 25021
imp 25022 89
imp 25023 89
all 25024
imp 25025 89
imp 274 25026
imp 25027 89
imp 25019 25028
imp 25029 89
= 1070 1416
imp 25031 89
imp 278 25032
imp 25033 89
imp 25034 89
all 25035
imp 25036 89
imp 274 25037
imp 25038 89
imp 1069 25039
imp 25040 89
imp 25041 1766
imp 25030 25042
= 147 1469
imp 25044 89
imp 394 25045
imp 25046 89
imp 25047 89
all 25048
imp 25049 89
imp 610 25050
imp 25051 89
imp 1329 25052
imp 25053 89
= 396 1469
imp 25055 89
imp 394 25056
imp 25057 89
imp 25058 89
all 25059
imp 25060 89
imp 610 25061
imp 25062 89
imp 8271 25063
imp 25064 89
imp 25065 104
imp 25054 25066
all 25067
= 1070 1390
imp 25069 89
imp 278 25070
imp 25071 89
imp 25072 89
all 25073
imp 25074 89
imp 274 25075
imp 25076 89
imp 1069 25077
imp 25078 89
imp 25079 104
imp 1747 25080
all 25081
all 25082
spec 1086 902 3726
spec 25083 5 25084
spec 25068 17 25085
spec 25043 1 25086
imp 191 1328
= 22196 1416
imp 25089 89
imp 336 25090
imp 25091 89
imp 25092 89
all 25093
imp 25094 89
imp 223 25095
imp 25096 89
imp 25088 25097
imp 25098 89
s 11488
+ 25100 1
= 25101 1530
imp 25102 89
all 25103
imp 25104 89
+ 1535 11488
= 17 25106
imp 25107 89
all 25108
imp 25109 89
imp 25110 89
imp 25105 25111
imp 25112 89
imp 25113 89
imp 1526 25114
imp 25115 89
imp 25116 89
imp 466 25117
imp 25118 89
imp 25119 89
all 25120
imp 25121 89
imp 25122 89
all 25123
imp 25124 89
+ 1648 1390
= 169 25126
imp 25127 89
all 25128
imp 25129 89
imp 25130 1410
all 25131
all 25132
+ 1469 1416
s 25134
* 25135 5
s 25136
= 1589 25137
imp 25138 89
all 25139
imp 25140 89
* 1 25137
+ 25142 359
= 17 25143
imp 25144 89
all 25145
imp 25146 89
imp 25147 89
imp 25141 25148
imp 25149 89
imp 25150 89
imp 25133 25151
imp 25152 89
imp 25153 89
imp 466 25154
imp 25155 89
imp 25156 89
all 25157
imp 25158 89
imp 25159 89
all 25160
imp 25161 89
= 380 25137
imp 25163 89
all 25164
imp 25165 89
+ 25142 112
= 17 25167
imp 25168 89
all 25169
imp 25170 89
imp 25171 89
imp 25166 25172
imp 25173 89
imp 25174 89
imp 25133 25175
imp 25176 89
imp 25177 89
imp 466 25178
imp 25179 89
imp 25180 89
all 25181
imp 25182 89
imp 25183 89
all 25184
imp 25185 89
imp 25186 402
imp 25162 25187
+ 2789 1648
= 169 25189
imp 25190 89
all 25191
imp 25192 89
imp 25193 1410
all 25194
all 25195
s 1519
* 25197 5
s 25198
= 358 25199
imp 25200 89
all 25201
imp 25202 89
* 1 25199
+ 25204 127
= 17 25205
imp 25206 89
all 25207
imp 25208 89
imp 25209 89
imp 25203 25210
imp 25211 89
imp 25212 89
imp 25196 25213
imp 25214 89
imp 25215 89
imp 466 25216
imp 25217 89
imp 25218 89
all 25219
imp 25220 89
imp 25221 89
all 25222
imp 25223 89
= 380 25199
imp 25225 89
all 25226
imp 25227 89
+ 25204 112
= 17 25229
imp 25230 89
all 25231
imp 25232 89
imp 25233 89
imp 25228 25234
imp 25235 89
imp 25236 89
imp 25196 25237
imp 25238 89
imp 25239 89
imp 466 25240
imp 25241 89
imp 25242 89
all 25243
imp 25244 89
imp 25245 89
all 25246
imp 25247 89
imp 25248 104
imp 25224 25249
all 25250
+ 757 750
spec 6286 25252 6287
spec 25251 5 25253
spec 25188 1289 25254
mp 1555 25255 3726
s 5104
+ 25257 1
= 25258 25137
imp 25259 89
all 25260
imp 25261 89
+ 25142 5104
= 17 25263
imp 25264 89
all 25265
imp 25266 89
imp 25267 89
imp 25262 25268
imp 25269 89
imp 25270 89
imp 25133 25271
imp 25272 89
imp 25273 89
imp 466 25274
imp 25275 89
imp 25276 89
all 25277
imp 25278 89
imp 25279 89
all 25280
imp 25281 89
imp 8219 25282
+ 2789 750
= 169 25284
imp 25285 89
all 25286
imp 25287 89
imp 25288 1410
all 25289
all 25290
* 1416 112
s 25292
+ 25293 1
+ 1390 127
s 25295
* 25296 5
s 25297
= 25294 25298
imp 25299 89
all 25300
imp 25301 89
* 1 25298
+ 25303 25292
= 17 25304
imp 25305 89
all 25306
imp 25307 89
imp 25308 89
imp 25302 25309
imp 25310 89
imp 25311 89
imp 25291 25312
imp 25313 89
imp 25314 89
imp 466 25315
imp 25316 89
imp 25317 89
all 25318
imp 25319 89
imp 25320 89
all 25321
imp 25322 89
imp 2431 25323
all 25324
= 380 3312
imp 25326 89
all 25327
imp 25328 89
+ 3317 112
= 17 25330
imp 25331 89
all 25332
imp 25333 89
imp 25334 89
imp 25329 25335
imp 25336 89
imp 25337 89
imp 3310 25338
imp 25339 89
imp 25340 89
imp 466 25341
imp 25342 89
imp 25343 89
all 25344
imp 25345 89
imp 25346 89
all 25347
imp 25348 89
+ 1639 750
= 169 25350
imp 25351 89
all 25352
imp 25353 89
imp 25354 1410
all 25355
all 25356
+ 1648 127
s 25358
* 25359 5
s 25360
= 1291 25361
imp 25362 89
all 25363
imp 25364 89
* 1 25361
+ 25366 1289
= 17 25367
imp 25368 89
all 25369
imp 25370 89
imp 25371 89
imp 25365 25372
imp 25373 89
imp 25374 89
imp 25357 25375
imp 25376 89
imp 25377 89
imp 466 25378
imp 25379 89
imp 25380 89
all 25381
imp 25382 89
imp 25383 89
all 25384
imp 25385 89
imp 2431 25386
all 25387
all 25388
imp 25349 25389
imp 1285 1410
all 25391
all 25392
imp 25393 1309
imp 25394 89
imp 25395 89
imp 466 25396
imp 25397 89
imp 25398 89
all 25399
imp 25400 89
imp 25401 89
all 25402
imp 25403 89
imp 2431 25404
all 25405
all 25406
imp 2431 25407
all 25408
spec 1326 450 3726
spec 25409 757 25410
spec 25390 359 25411
mp 1444 25412 3726
spec 25325 750 25413
spec 25283 112 25414
mp 1505 25415 3726
mp 25125 25256 25416
subst 331 5 1289 25417 16443
= 19125 750
imp 25419 89
imp 18030 25420
imp 25421 89
imp 25422 89
all 25423
imp 25424 89
imp 2230 25425
imp 25426 89
imp 19714 25427
imp 25428 89
* 750 127
= 25430 0
imp 25431 191
= 219 2787
imp 25433 89
all 25434
imp 25435 89
= 7 11488
imp 25437 89
all 25438
imp 25439 89
* 2787 5
+ 25441 1
= 25442 1416
imp 25443 89
imp 25440 25444
imp 25445 89
imp 25446 89
all 25447
imp 25448 89
imp 25436 25449
imp 25450 89
imp 25432 25451
imp 25452 89
imp 25429 25453
imp 3628 25454
imp 2230 25455
imp 2768 25456
= 4994 1469
imp 25458 89
imp 4979 25459
imp 25460 89
imp 25461 89
all 25462
imp 25463 89
imp 4975 25464
imp 25465 89
imp 4993 25466
imp 25467 89
* 750 5
+ 25469 1
= 25470 17
imp 25471 89
imp 1455 25472
imp 25473 89
imp 25474 89
all 25475
imp 25476 89
imp 1451 25477
imp 25478 89
imp 18661 25479
imp 25480 89
= 2787 0
imp 25482 191
= 219 11488
imp 25484 89
all 25485
imp 25486 89
= 7 11520
imp 25488 89
all 25489
imp 25490 89
* 11488 5
+ 25492 1
= 25493 1469
imp 25494 89
imp 25491 25495
imp 25496 89
imp 25497 89
all 25498
imp 25499 89
imp 25487 25500
imp 25501 89
imp 25483 25502
imp 25503 89
imp 25481 25504
imp 25468 25505
imp 1451 25506
imp 4975 25507
all 25508
= 8616 1390
imp 25510 89
imp 5089 25511
imp 25512 89
imp 25513 89
all 25514
imp 25515 89
imp 5085 25516
imp 25517 89
imp 8614 25518
imp 25519 89
= 3083 0
imp 25521 191
= 219 5104
imp 25523 89
all 25524
imp 25525 89
= 7 5259
imp 25527 89
all 25528
imp 25529 89
* 5104 5
+ 25531 1
= 25532 1390
imp 25533 89
imp 25530 25534
imp 25535 89
imp 25536 89
all 25537
imp 25538 89
imp 25526 25539
imp 25540 89
imp 25522 25541
imp 25542 89
imp 1351 25543
imp 25520 25544
imp 274 25545
imp 5085 25546
all 25547
all 25548
= 147 1648
imp 25550 89
imp 394 25551
imp 25552 89
imp 25553 89
all 25554
imp 25555 89
imp 610 25556
imp 25557 89
imp 1329 25558
imp 25559 89
= 1364 1648
imp 25561 89
imp 1362 25562
imp 25563 89
imp 25564 89
all 25565
imp 25566 89
imp 1357 25567
imp 25568 89
imp 1353 25569
imp 25570 89
imp 1351 25571
imp 25560 25572
imp 274 25573
imp 610 25574
all 25575
all 25576
all 25577
spec 1383 902 3726
spec 25578 359 25579
spec 25549 112 25580
spec 25509 127 25581
spec 25457 17 25582
imp 25349 223
spec 11371 757 11373
spec 25584 359 25585
mp 1444 25586 3726
mp 1451 25583 25587
imp 8219 223
spec 11371 750 11373
spec 25589 112 25590
mp 1505 25591 3726
mp 610 25588 25592
mp 1468 25593 3726
mp 1518 25594 3726
subst 25099 1289 5 25418 25595
mp 25018 25087 25596
mp 1566 25597 3726
intro 25598
intro 25599
intro 25600
intro 25601
intro 25602
intro 25603
gen 25604
gen 25605
gen 25606
gen 25607
gen 25608
gen 25609
gen 25610
gen 25611
gen 25612
mp 1581 25007 25613
intro 25614
imp 1158 223
all 25616
imp 1386 25617
all 25618
imp 1130 223
all 25620
ind 1386
imp 1920 1131
spec 1133 5 3726
spec 25623 1 25624
mp 1130 25625 3726
subst 1748 1 51 25626 4070
subst 223 51 1 25627 4708
intro 25628
gen 25629
mp 25621 25622 25630
* 1 127
= 5 25632
imp 25633 89
imp 13751 25634
imp 25635 89
imp 25636 89
all 25637
imp 25638 89
imp 3202 25639
imp 1005 1266
all 25641
all 25642
imp 25643 1147
imp 25644 89
imp 25645 89
imp 466 25646
imp 25647 89
imp 25648 89
all 25649
imp 25650 89
imp 25651 89
all 25652
imp 25653 89
= 5 20719
imp 25655 89
imp 19388 25656
imp 25657 89
imp 25658 89
all 25659
imp 25660 89
imp 25654 25661
all 25662
spec 1219 17 3726
spec 25663 5 25664
spec 25640 1 25665
mp 1158 25666 3726
mp 1210 3726 3726
intro 25668
intro 25669
mp 1212 3726 25670
intro 25671
dne 25672
subst 331 5 1209 25673 16443
spec 528 1 3726
spec 527 112 25675
imp 13751 223
spec 25677 1 3726
mp 1208 3726 3726
intro 25679
intro 25680
mp 1212 3726 25681
intro 25682
dne 25683
mp 1208 25678 25684
mp 223 25676 25685
mp 610 25686 3726
subst 223 1209 5 25674 25687
mp 301 3726 25688
intro 25689
gen 25690
mp 1215 25667 25691
intro 25692
dne 25693
intro 25694
gen 25695
intro 25696
gen 25697
mp 25619 25631 25698
intro 25699
gen 25700
mp 1389 25615 25701
intro 25702
mp 1337 3726 3726
intro 25704
intro 25705
mp 1339 3726 25706
intro 25707
dne 25708
mp 610 25709 3726
= 385 0
imp 25711 269
= 219 1358
imp 25713 89
all 25714
imp 25715 89
= 7 1456
imp 25717 89
all 25718
imp 25719 89
* 1358 17
+ 25721 1
= 25722 750
imp 25723 89
imp 25720 25724
imp 25725 89
imp 25726 89
all 25727
imp 25728 89
imp 25716 25729
imp 25730 89
imp 25712 25731
imp 25732 89
= 147 112
imp 25734 89
imp 394 25735
imp 25736 89
imp 25737 89
all 25738
imp 25739 89
imp 610 25740
imp 25741 89
imp 1329 25742
mp 25741 3726 3726
intro 25744
intro 25745
mp 25743 3726 25746
intro 25747
dne 25748
mp 610 25749 3726
= 1358 0
imp 25751 268
= 219 1456
imp 25753 89
all 25754
imp 25755 89
= 7 2773
imp 25757 89
all 25758
imp 25759 89
* 1456 112
+ 25761 1
= 25762 757
imp 25763 89
imp 25760 25764
imp 25765 89
imp 25766 89
all 25767
imp 25768 89
imp 25756 25769
imp 25770 89
imp 25752 25771
imp 25772 89
+ 25469 17
s 25774
+ 25775 1
= 25776 1456
imp 25777 89
all 25778
imp 25779 89
+ 21152 5
+ 25721 25781
= 25782 750
imp 25783 89
imp 25780 25784
imp 25785 89
= 1456 0
imp 25787 1328
= 219 2773
imp 25789 89
all 25790
imp 25791 89
= 7 4980
imp 25793 89
all 25794
imp 25795 89
* 2773 127
+ 25797 1
= 25798 902
imp 25799 89
imp 25796 25800
imp 25801 89
imp 25802 89
all 25803
imp 25804 89
imp 25792 25805
imp 25806 89
imp 25788 25807
imp 25808 89
imp 25766 25809
* 2773 5
+ 25811 1
= 25812 902
imp 25813 89
imp 25796 25814
imp 25815 89
= 2773 0
imp 25817 269
= 219 4980
imp 25819 89
all 25820
imp 25821 89
= 7 5118
imp 25823 89
all 25824
imp 25825 89
* 4980 17
+ 25827 1
= 25828 935
imp 25829 89
imp 25826 25830
imp 25831 89
imp 25832 89
all 25833
imp 25834 89
imp 25822 25835
imp 25836 89
imp 25818 25837
imp 25838 89
imp 25816 25839
all 25840
imp 1559 16968
all 25842
all 25843
spec 295 750 3726
spec 25844 1358 25845
spec 25841 17 25846
spec 25810 25781 25847
* 750 6
+ 25849 1
= 25850 1456
imp 25851 89
all 25852
imp 25853 89
= 25776 25849
imp 25855 89
all 25856
imp 25857 89
* 757 17
+ 25859 112
s 25860
+ 25861 1
* 757 168
= 25862 25863
imp 25864 89
all 25865
imp 25866 89
+ 25863 1
= 25868 5
imp 25869 89
all 25870
imp 25871 89
= 25862 5
imp 25873 89
all 25874
imp 25875 89
imp 25872 25876
imp 25867 25877
+ 21345 127
s 25879
+ 25880 1
= 25881 17
imp 25882 89
all 25883
imp 25884 89
= 25881 5
imp 25886 89
all 25887
imp 25888 89
imp 108 25889
imp 25885 25890
all 25891
* 359 193
s 25781
spec 125 25894 3726
spec 25892 25893 25895
spec 25878 1358 25896
+ 25469 168
+ 25898 1
= 25899 25849
imp 25900 89
all 25901
imp 25902 89
= 25776 25898
imp 25904 89
all 25905
imp 25906 89
+ 25859 231
= 25862 25908
imp 25909 89
all 25910
imp 25911 89
+ 25908 1
= 25913 5
imp 25914 89
all 25915
imp 25916 89
imp 25917 25876
imp 25912 25918
+ 21152 6
spec 25892 25920 25895
spec 25919 25893 25921
= 25894 25920
= 25775 1
imp 25924 25876
spec 110 25894 3726
spec 25925 25920 25926
+ 20719 5
+ 51 25928
= 1 25898
= 25898 1
+ 20719 3803
+ 1088 219
+ 51 11382
= 25933 25934
+ 20707 8
+ 5 20712
= 25936 25937
all 25938
spec 34 20719 3726
spec 25939 51 25940
spec 25935 5 25941
+ 20719 6
+ 1088 168
= 25944 11382
refl 25943
law 25946
subst 25945 6 3803 20412 25947
+ 1 168
= 25898 25949
* 750 1
* 1 750
= 25951 25952
spec 66 359 3726
spec 25953 1 25954
refl 25920
law 25956
subst 25950 21152 20719 25955 25957
subst 25931 25943 25932 25948 25958
subst 25931 25932 25929 25942 25959
subst 25930 25920 25929 25960 25957
+ 25928 51
+ 1088 17
+ 25963 51
= 25964 1
+ 20719 13098
+ 1088 3751
= 25967 11382
refl 25966
law 25969
subst 25968 13098 3803 20397 25970
+ 25963 1
+ 1088 25
= 25972 25973
+ 20707 5
+ 25975 1
= 25976 25936
all 25977
spec 23 20719 3726
spec 25978 5 25979
spec 25974 51 25980
subst 25965 25966 25932 25971 25981
subst 25965 25932 25929 25942 25982
s 25928
= 1 25964
+ 25928 0
s 25986
+ 25963 0
s 25988
= 25989 193
add0 25928
law 25991
refl 25987
law 25993
subst 25990 25986 25928 25992 25994
addS 25928 0
law 25996
subst 25965 25987 25984 25995 25997
refl 25962
law 25999
subst 25985 25962 25984 25998 26000
= 25775 193
= 25774 42
refl 25781
law 26004
subst 26003 21152 20719 25955 26005
refl 25894
law 26007
subst 26002 25781 25928 26006 26008
subst 25924 25984 25962 26001 26009
subst 25924 25962 25929 25983 26010
subst 25924 25929 25920 25961 26011
mp 25923 25927 26012
mp 25907 25922 26013
+ 25469 750
+ 26015 1
= 26016 25849
imp 26017 89
all 26018
imp 26019 89
= 25899 26015
imp 26021 89
all 26022
imp 26023 89
+ 25859 757
= 25913 26025
imp 26026 89
all 26027
imp 26028 89
+ 26025 1
= 26030 5
imp 26031 89
all 26032
imp 26033 89
imp 26034 25917
imp 26029 26035
+ 21345 357
+ 26037 1
= 26038 17
imp 26039 89
all 26040
imp 26041 89
= 26038 5
imp 26043 89
all 26044
imp 26045 89
imp 108 26046
imp 26042 26047
all 26048
+ 21152 359
spec 125 25920 3726
spec 26049 26050 26051
spec 26036 25893 26052
= 25470 25469
imp 26054 89
all 26055
imp 26056 89
+ 25859 1
= 26058 25859
imp 26059 89
all 26060
imp 26061 89
+ 25859 5
= 25913 26063
imp 26064 89
all 26065
imp 26066 89
imp 16838 26067
imp 26062 26068
+ 21345 1
= 26070 21345
imp 26071 89
all 26072
imp 26073 89
+ 21345 17
+ 26075 1
+ 21345 5
= 26076 26077
imp 26078 89
all 26079
imp 26080 89
imp 108 26081
imp 26074 26082
all 26083
* 935 127
+ 26085 1
= 26086 112
imp 26087 89
all 26088
imp 26089 89
+ 26085 17
+ 26091 1
= 26092 135
imp 26093 89
all 26094
imp 26095 89
imp 108 26096
imp 26090 26097
all 26098
all 26099
spec 144 21152 3726
spec 26100 21152 26101
spec 26084 6 26102
spec 26069 359 26103
spec 92 21152 3726
mp 26057 26104 26105
mp 895 26106 3726
mp 26024 26053 26107
= 26050 25893
= 26015 1
imp 26110 26034
spec 110 26050 3726
spec 26111 25893 26112
+ 20719 359
= 1 25849
= 25849 1
* 359 219
* 750 3803
= 26118 1
+ 359 20719
+ 1 750
= 7407 26121
spec 15 359 3726
spec 26122 20719 26123
+ 19209 21152
+ 11087 25469
= 26126 1
+ 359 21152
+ 750 25469
= 26129 7407
refl 26128
law 26131
subst 26130 21152 20719 25955 26132
+ 1 25469
= 26126 26134
spec 53 359 3726
refl 26125
law 26137
subst 26135 19209 359 26136 26138
subst 26127 26128 26120 26133 26139
* 750 219
+ 11087 25951
= 26141 26142
* 757 8
+ 2629 11106
= 26144 26145
all 26146
spec 74 359 3726
spec 26147 51 26148
spec 26143 1 26149
subst 26119 26125 26120 26140 26150
subst 26119 26120 26114 26124 26151
= 25849 25951
refl 25893
law 26154
subst 26153 193 219 13116 26155
subst 26116 26117 26114 26152 26156
subst 26115 25893 26114 26157 26155
= 26015 26121
refl 26050
law 26160
subst 26159 21152 20719 25955 26161
subst 26110 26114 25893 26158 26162
mp 26109 26113 26163
mp 26020 26108 26164
mp 25903 26014 26165
mp 25858 25897 26166
= 7407 750
imp 26168 89
all 26169
imp 26170 89
= 7475 757
imp 26172 89
all 26173
imp 26174 89
= 25868 2629
imp 26176 89
all 26177
imp 26178 89
imp 186 26179
imp 26175 26180
= 12395 902
imp 26182 89
all 26183
imp 26184 89
= 4994 11110
imp 26186 89
all 26187
imp 26188 89
imp 108 26189
imp 26185 26190
all 26191
= 12400 112
imp 26193 89
all 26194
imp 26195 89
= 8616 148
imp 26197 89
all 26198
imp 26199 89
imp 108 26200
imp 26196 26201
all 26202
all 26203
spec 157 359 3726
spec 26204 359 26205
spec 26192 193 26206
spec 26181 127 26207
spec 92 359 3726
mp 26171 26208 26209
mp 394 26210 3726
mp 25854 26167 26211
mp 25780 3726 26212
+ 25761 25774
= 26214 1
* 359 147
+ 26216 5
+ 1289 5
* 750 26218
+ 26219 17
= 26220 1
+ 25951 17
= 26220 26222
refl 26217
law 26224
subst 26223 147 112 3726 26225
subst 26221 26218 750 3726 26226
* 127 359
* 17 26228
+ 5 26229
+ 20719 26230
= 1 26220
+ 20719 26229
+ 26233 5
* 359 750
* 112 26235
+ 1088 26236
+ 26237 17
= 26238 1
+ 26229 5
+ 20719 26240
+ 26236 17
+ 1088 26242
= 26243 11382
+ 26236 1
+ 1 26236
= 26245 26246
spec 15 26229 3726
spec 26247 5 26248
refl 26241
law 26250
subst 26244 26240 26230 26249 26251
+ 26237 1
+ 1088 26245
= 26253 26254
spec 25978 26229 25979
spec 26255 5 26256
subst 26239 26241 26231 26252 26257
= 26220 42
= 26219 1
* 17 127
+ 1 26261
* 359 26262
+ 5 1009
* 750 26264
= 26265 1
* 359 26261
+ 21152 26267
* 750 1009
+ 25469 26269
= 26270 1
+ 20719 26267
+ 1088 26269
= 26273 11382
= 26269 1
* 17 1358
* 112 1456
= 26277 313
spec 25953 127 25954
refl 26276
law 26280
subst 26278 1358 26228 26279 26281
* 22201 127
* 22230 1
* 112 25951
= 26284 26285
* 395 1
* 127 59
= 26287 26288
all 26289
spec 86 17 3726
spec 26290 359 26291
spec 26286 127 26292
* 18615 127
* 21168 359
= 26295 20719
spec 25953 17 25954
refl 26294
law 26298
subst 26296 18615 22201 26297 26299
= 1 26295
* 21168 1
* 750 313
= 26302 26303
* 2629 1
* 757 59
= 26305 26306
all 26307
spec 86 359 3726
spec 26308 17 26309
spec 26304 127 26310
subst 26301 26294 26267 26311 26299
subst 26275 26294 26283 26300 26312
subst 26275 26283 26276 26293 26313
subst 26275 26276 26229 26282 26314
refl 26272
law 26316
subst 26274 26267 26229 26315 26317
+ 1 26269
= 26270 26319
refl 26268
law 26321
subst 26320 21152 20719 25955 26322
subst 26271 26272 26233 26318 26323
* 750 8
+ 25469 25951
= 26325 26326
spec 26147 1 26148
spec 26327 26261 26328
subst 26266 26268 26233 26324 26329
= 26219 25951
= 26218 1
+ 26261 1
+ 1009 1
+ 1 1009
= 26334 26335
spec 15 26261 3726
spec 26336 1 26337
= 26218 13
= 21152 20719
spec 66 127 3726
spec 26340 17 26341
refl 147
law 26343
subst 26339 146 26261 26342 26344
subst 26332 26333 26262 26338 26345
refl 26216
law 26347
subst 26331 147 26262 26346 26348
subst 26260 26263 26233 26330 26349
subst 26259 26216 26233 26350 26225
subst 26221 26234 26231 26258 26351
subst 26232 26217 26231 26352 26225
+ 26229 25928
+ 26236 25963
= 26355 1
+ 26236 11382
= 26357 26254
* 750 757
* 127 26359
+ 26360 8
+ 26360 1
+ 5 26362
= 26361 26363
all 26364
spec 34 26229 3726
spec 26365 20719 26366
spec 26358 5 26367
subst 26356 26241 26231 26252 26368
+ 26229 25781
+ 26236 25774
= 26371 26245
refl 26370
law 26373
subst 26372 25781 25928 26006 26374
+ 1 25774
= 26214 26376
= 25761 1
* 26228 17
* 26235 112
= 26380 1
* 127 22201
* 359 22230
= 26383 1
* 26261 359
* 1009 1
* 112 21152
= 26386 26387
spec 26290 127 26291
spec 26388 359 26389
* 146 359
* 1289 750
= 26392 25952
refl 26391
law 26394
subst 26393 146 26261 26342 26395
= 1 26392
* 1289 1
* 359 313
= 26398 26399
* 25469 1
* 750 59
= 26401 26402
all 26403
spec 86 127 3726
spec 26404 17 26405
spec 26400 359 26406
subst 26397 26391 26382 26407 26395
subst 26384 26391 26385 26396 26408
subst 26384 26385 26229 26390 26409
* 127 18615
* 359 21168
= 26412 21152
refl 26411
law 26414
subst 26413 18615 22201 26297 26415
* 26235 1
* 359 25951
= 26417 26418
spec 26404 359 26405
spec 26419 17 26420
subst 26381 26411 26382 26416 26421
subst 26381 26382 26229 26410 26422
= 25761 1209
refl 25721
law 26425
subst 26424 1358 26228 26279 26426
subst 26378 26379 26229 26423 26427
refl 25782
law 26429
subst 26377 25721 26229 26428 26430
subst 26215 26370 26354 26375 26431
subst 26215 26354 26231 26369 26432
subst 26215 26231 26217 26353 26433
subst 26215 26217 750 26227 26434
mp 25783 26213 26435
intro 26436
mp 25786 25848 26437
intro 26438
mp 25734 3726 3726
intro 26440
intro 26441
mp 25736 3726 26442
intro 26443
dne 26444
mp 25734 26439 26445
intro 26446
mp 394 3726 3726
intro 26448
intro 26449
mp 25736 3726 26450
intro 26451
dne 26452
mp 394 26447 26453
intro 26454
mp 25737 26455 3726
mp 25773 3726 26456
intro 26457
gen 26458
mp 25739 25750 26459
intro 26460
dne 26461
intro 26462
mp 1330 3726 3726
intro 26464
intro 26465
mp 1332 3726 26466
intro 26467
dne 26468
mp 1330 26463 26469
intro 26470
mp 1332 3726 26450
intro 26472
dne 26473
mp 394 26471 26474
intro 26475
mp 1333 26476 3726
mp 25733 3726 26477
intro 26478
gen 26479
mp 1335 25710 26480
intro 26481
dne 26482
intro 26483
intro 26484
intro 26485
intro 26486
gen 26487
gen 26488
gen 26489
gen 26490
gen 26491
mp 1384 25703 26492
intro 26493
+ 902 1001
= 169 26495
imp 26496 89
all 26497
imp 26498 89
imp 26499 1266
all 26500
all 26501
+ 750 357
s 26503
* 26504 5
s 26505
= 1291 26506
imp 26507 89
all 26508
imp 26509 89
* 1 26506
+ 26511 1289
= 17 26512
imp 26513 89
all 26514
imp 26515 89
imp 26516 89
imp 26510 26517
imp 26518 89
imp 26519 89
imp 26502 26520
imp 26521 89
imp 26522 89
imp 466 26523
imp 26524 89
imp 26525 89
all 26526
imp 26527 89
imp 26528 89
all 26529
imp 26530 89
imp 25654 26531
all 26532
imp 1322 26533
all 26534
+ 757 0
= 169 26536
imp 26537 89
all 26538
imp 26539 89
imp 26540 1178
all 26541
all 26542
s 385
+ 26544 1
s 17768
* 26546 5
s 26547
= 26545 26548
imp 26549 89
all 26550
imp 26551 89
* 1 26548
+ 26553 385
= 17 26554
imp 26555 89
all 26556
imp 26557 89
imp 26558 89
imp 26552 26559
imp 26560 89
imp 26561 89
imp 26543 26562
imp 26563 89
imp 26564 89
imp 466 26565
imp 26566 89
imp 26567 89
all 26568
imp 26569 89
imp 26570 89
all 26571
imp 26572 89
imp 21828 26573
all 26574
ind 1322
+ 902 0
= 169 26577
imp 26578 89
all 26579
imp 26580 89
imp 26581 1266
all 26582
all 26583
+ 750 0
s 26585
* 26586 5
s 26587
= 380 26588
imp 26589 89
all 26590
imp 26591 89
* 1 26588
+ 26593 112
= 17 26594
imp 26595 89
all 26596
imp 26597 89
imp 26598 89
imp 26592 26599
imp 26600 89
imp 26601 89
imp 26584 26602
imp 26603 89
imp 26604 89
imp 466 26605
imp 26606 89
imp 26607 89
all 26608
imp 26609 89
imp 26610 89
all 26611
imp 26612 89
= 1 69
= 70 17
imp 19660 1131
spec 1133 112 3726
spec 26616 1 26617
mp 21828 26618 3726
subst 1748 1 51 26619 4070
spec 53 5 3726
subst 26615 51 1 26620 26621
refl 59
law 26623
subst 26614 59 5 26622 26624
imp 749 1266
all 26626
all 26627
= 1589 19682
imp 26629 89
all 26630
imp 26631 89
+ 19687 359
= 17 26633
imp 26634 89
all 26635
imp 26636 89
imp 26637 89
imp 26632 26638
imp 26639 89
imp 26640 89
imp 26628 26641
imp 26642 89
imp 26643 89
imp 466 26644
imp 26645 89
imp 26646 89
all 26647
imp 26648 89
imp 26649 89
all 26650
imp 26651 89
= 1 12737
add0 17
law 26654
refl 20400
law 26656
subst 26653 20400 17 26655 26657
subst 26652 17 20400 26658 3726
subst 26613 5 59 26625 26659
intro 26660
gen 26661
mp 26575 26576 26662
imp 3171 2265
all 26664
all 26665
imp 26666 3191
imp 26667 89
imp 26668 89
imp 466 26669
imp 26670 89
imp 26671 89
all 26672
imp 26673 89
imp 26674 89
all 26675
imp 26676 89
= 5 25952
imp 26678 89
imp 20790 26679
imp 26680 89
imp 26681 89
all 26682
imp 26683 89
imp 26677 26684
imp 1005 13706
all 26686
all 26687
imp 26688 1147
imp 26689 89
imp 26690 89
imp 466 26691
imp 26692 89
imp 26693 89
all 26694
imp 26695 89
imp 26696 89
all 26697
imp 26698 89
= 5 11077
imp 26700 89
imp 21087 26701
imp 26702 89
imp 26703 89
all 26704
imp 26705 89
imp 26699 26706
all 26707
spec 1219 127 3726
spec 26708 5 26709
spec 26685 1 26710
mp 25654 26711 3726
+ 935 3167
= 169 26713
imp 26714 89
all 26715
imp 26716 89
imp 26717 2265
all 26718
all 26719
s 25430
+ 26721 1
+ 757 360
s 26723
* 26724 5
s 26725
= 26722 26726
imp 26727 89
all 26728
imp 26729 89
* 1 26726
+ 26731 25430
= 17 26732
imp 26733 89
all 26734
imp 26735 89
imp 26736 89
imp 26730 26737
imp 26738 89
imp 26739 89
imp 26720 26740
imp 26741 89
imp 26742 89
imp 466 26743
imp 26744 89
imp 26745 89
all 26746
imp 26747 89
imp 26748 89
all 26749
imp 26750 89
+ 1416 1414
= 169 26752
imp 26753 89
all 26754
imp 26755 89
imp 26756 13706
all 26757
all 26758
s 26495
* 26760 5
s 26761
= 380 26762
imp 26763 89
all 26764
imp 26765 89
* 1 26762
+ 26767 112
= 17 26768
imp 26769 89
all 26770
imp 26771 89
imp 26772 89
imp 26766 26773
imp 26774 89
imp 26775 89
imp 26759 26776
imp 26777 89
imp 26778 89
imp 466 26779
imp 26780 89
imp 26781 89
all 26782
imp 26783 89
imp 26784 89
all 26785
imp 26786 89
* 313 359
* 395 750
= 26789 1
* 112 20719
* 127 1088
= 26792 12272
subst 331 5 20719 3726 16443
refl 26791
law 26795
subst 26793 20719 5 26794 26796
* 1 1009
= 1 26792
= 26792 1
* 1209 359
* 1969 1
* 5 12272
= 26802 26803
spec 86 1 3726
spec 85 112 26805
spec 26804 359 26806
= 26789 25952
= 12272 25632
spec 66 112 3726
spec 26809 1 26810
refl 26788
law 26812
subst 26808 313 1209 26811 26813
= 1 26789
* 19124 1
* 359 59
= 26816 26817
all 26818
spec 86 112 3726
spec 26819 1 26820
spec 26289 359 26821
subst 26815 26788 26791 26822 26813
subst 26800 26788 26801 26814 26823
subst 26800 26801 26798 26807 26824
subst 26799 26791 26798 26825 26796
subst 26790 26801 26798 26807 26814
subst 26790 26798 26791 26826 26827
subst 26790 26791 148 26797 26828
imp 749 13706
all 26830
all 26831
* 2802 935
s 26833
+ 26834 1
= 26835 19682
imp 26836 89
all 26837
imp 26838 89
+ 19687 26833
= 17 26840
imp 26841 89
all 26842
imp 26843 89
imp 26844 89
imp 26839 26845
imp 26846 89
imp 26847 89
imp 26832 26848
imp 26849 89
imp 26850 89
imp 466 26851
imp 26852 89
imp 26853 89
all 26854
imp 26855 89
imp 26856 89
all 26857
imp 26858 89
+ 127 168
= 20462 1
+ 17 127
+ 51 26862
+ 359 231
= 1 26864
= 26864 1
+ 127 3739
+ 359 12695
= 26868 1
+ 51 133
+ 51 20461
= 26871 219
+ 1 359
= 2244 26873
spec 15 127 3726
spec 26874 17 26875
refl 26870
law 26877
subst 26872 133 26862 26876 26878
+ 359 219
+ 51 2244
= 26880 26881
+ 750 8
+ 5 7407
= 26883 26884
all 26885
spec 34 127 3726
spec 26886 51 26887
spec 26882 17 26888
subst 26869 26870 26863 26879 26889
= 26864 2244
= 231 1
= 1 3753
= 3753 1
= 12738 193
refl 20401
law 26896
subst 26895 20400 17 26655 26897
addS 17 0
law 26899
subst 26894 20401 168 26898 26900
refl 3751
law 26902
subst 26893 3751 168 26901 26903
subst 26892 3751 3739 3759 26904
refl 26860
law 26906
subst 26891 168 3739 26905 26907
subst 26866 26867 26863 26890 26908
subst 26865 26860 26863 26909 26907
+ 26862 51
+ 112 359
+ 26912 51
= 26913 1
+ 17 12698
spec 3743 127 3749
+ 17 12734
+ 359 51
+ 112 26918
= 26919 113
spec 26874 51 26875
refl 26917
law 26922
subst 26920 12734 12698 26921 26923
+ 26912 1
+ 112 2244
= 26925 26926
spec 3769 127 3770
spec 26927 51 26928
subst 26914 26917 26915 26924 26929
subst 26914 26915 26863 26916 26930
s 26862
= 1 26913
+ 26862 0
s 26934
+ 26912 0
s 26936
= 26937 193
add0 26862
law 26939
refl 26935
law 26941
subst 26938 26934 26862 26940 26942
addS 26862 0
law 26944
subst 26914 26935 26932 26943 26945
refl 26911
law 26947
subst 26933 26911 26932 26946 26948
= 20462 193
refl 2351
law 26951
subst 26950 133 26862 26876 26952
subst 26861 26932 26911 26949 26953
subst 26861 26911 26863 26931 26954
subst 26861 26863 26860 26910 26955
+ 935 757
= 169 26957
imp 26958 89
all 26959
imp 26960 89
imp 26961 2265
all 26962
all 26963
+ 757 359
s 26965
* 26966 5
s 26967
= 21170 26968
imp 26969 89
all 26970
imp 26971 89
* 1 26968
+ 26973 21168
= 17 26974
imp 26975 89
all 26976
imp 26977 89
imp 26978 89
imp 26972 26979
imp 26980 89
imp 26981 89
imp 26964 26982
imp 26983 89
imp 26984 89
imp 466 26985
imp 26986 89
imp 26987 89
all 26988
imp 26989 89
imp 26990 89
all 26991
imp 26992 89
+ 1416 902
= 169 26994
imp 26995 89
all 26996
imp 26997 89
imp 26998 13706
all 26999
all 27000
s 1281
* 27002 5
s 27003
= 380 27004
imp 27005 89
all 27006
imp 27007 89
* 1 27004
+ 27009 112
= 17 27010
imp 27011 89
all 27012
imp 27013 89
imp 27014 89
imp 27008 27015
imp 27016 89
imp 27017 89
imp 27001 27018
imp 27019 89
imp 27020 89
imp 466 27021
imp 27022 89
imp 27023 89
all 27024
imp 27025 89
imp 27026 89
all 27027
imp 27028 89
s 26994
= 169 27030
imp 27031 89
all 27032
imp 27033 89
imp 27034 13706
all 27035
all 27036
s 27002
* 27038 5
s 27039
= 20886 27040
imp 27041 89
all 27042
imp 27043 89
* 1 27040
+ 27045 20884
= 17 27046
imp 27047 89
all 27048
imp 27049 89
imp 27050 89
imp 27044 27051
imp 27052 89
imp 27053 89
imp 27037 27054
imp 27055 89
imp 27056 89
imp 466 27057
imp 27058 89
imp 27059 89
all 27060
imp 27061 89
imp 27062 89
all 27063
imp 27064 89
imp 27029 27065
spec 20943 133 20944
spec 27066 313 27067
= 21306 27004
imp 27069 89
all 27070
imp 27071 89
+ 27009 3086
= 17 27073
imp 27074 89
all 27075
imp 27076 89
imp 27077 89
imp 27072 27078
imp 27079 89
imp 27080 89
imp 27001 27081
imp 27082 89
imp 27083 89
imp 466 27084
imp 27085 89
imp 27086 89
all 27087
imp 27088 89
imp 27089 89
all 27090
imp 27091 89
imp 20790 27092
spec 27093 1 3726
mp 19388 27094 3726
mp 26993 27068 27095
subst 26859 2351 26860 26956 27096
subst 26787 26788 148 26829 27097
intro 27098
mp 25655 3726 3726
intro 27100
intro 27101
mp 25657 3726 27102
intro 27103
dne 27104
mp 25655 27099 27105
intro 27106
mp 19388 3726 3726
intro 27108
intro 27109
mp 25657 3726 27110
intro 27111
dne 27112
mp 19388 27107 27113
intro 27114
mp 25658 27115 3726
mp 26751 3726 27116
intro 27117
gen 27118
mp 25660 26712 27119
intro 27120
dne 27121
intro 27122
gen 27123
intro 27124
gen 27125
mp 26535 26663 27126
intro 27127
gen 27128
gen 27129
gen 27130
mp 1327 26494 27131
intro 27132
= 358 3177
imp 27134 89
all 27135
imp 27136 89
+ 3182 127
= 17 27138
imp 27139 89
all 27140
imp 27141 89
imp 27142 89
imp 27137 27143
imp 27144 89
imp 27145 89
imp 3174 27146
imp 27147 89
imp 27148 89
imp 466 27149
imp 27150 89
imp 27151 89
all 27152
imp 27153 89
imp 27154 89
all 27155
imp 27156 89
imp 3202 104
imp 27157 27158
all 27159
all 27160
imp 1248 27161
all 27162
= 358 453
imp 27164 89
all 27165
imp 27166 89
+ 458 127
= 17 27168
imp 27169 89
all 27170
imp 27171 89
imp 27172 89
imp 27167 27173
imp 27174 89
imp 27175 89
imp 1909 27176
imp 27177 89
imp 27178 89
imp 466 27179
imp 27180 89
imp 27181 89
all 27182
imp 27183 89
imp 27184 89
all 27185
imp 27186 89
imp 1920 104
imp 27187 27188
all 27189
all 27190
ind 1248
imp 21828 1131
spec 1133 17 3726
spec 27193 1 27194
mp 1920 27195 3726
subst 1748 1 51 27196 4070
spec 27193 5 27194
mp 27187 27198 3726
subst 402 51 1 27197 27199
intro 27200
intro 27201
gen 27202
gen 27203
mp 27191 27192 27204
= 17 25632
imp 27206 89
imp 13751 27207
imp 27208 89
imp 27209 89
all 27210
imp 20993 17940
imp 27212 89
imp 27213 89
imp 466 27214
imp 27215 89
imp 27216 89
all 27217
imp 27218 89
imp 27219 89
all 27220
imp 27221 89
imp 27222 25656
imp 27223 89
imp 27224 89
all 27225
imp 27226 89
imp 13626 27227
imp 13796 1147
imp 27229 89
imp 27230 89
imp 466 27231
imp 27232 89
imp 27233 89
all 27234
imp 27235 89
imp 27236 89
all 27237
imp 27238 89
imp 13731 26679
imp 27240 89
imp 27241 89
all 27242
imp 27243 89
imp 27239 27244
all 27245
spec 1219 112 3726
spec 27246 17 27247
spec 27228 5 27248
mp 27157 27249 3726
= 17 20719
imp 27251 89
imp 27222 27252
imp 27253 89
imp 27254 89
all 27255
imp 21027 18858
imp 27257 89
imp 27258 89
imp 466 27259
imp 27260 89
imp 27261 89
all 27262
imp 27263 89
imp 27264 89
all 27265
imp 27266 89
imp 27267 26679
imp 27268 89
imp 27269 89
all 27270
imp 27271 89
imp 13687 27272
spec 26708 112 26709
spec 27273 5 27274
mp 13602 27275 3726
* 17 750
= 27277 1
mp 27251 3726 3726
intro 27279
intro 27280
mp 27253 3726 27281
intro 27282
dne 27283
subst 311 17 20719 27284 16415
= 27277 25952
imp 20993 19879
imp 27287 89
imp 27288 89
imp 466 27289
imp 27290 89
imp 27291 89
all 27292
imp 27293 89
imp 27294 89
all 27295
imp 27296 89
= 1589 18588
imp 27298 89
all 27299
imp 27300 89
+ 18593 359
= 17 27302
imp 27303 89
all 27304
imp 27305 89
imp 27306 89
imp 27301 27307
imp 27308 89
imp 27309 89
imp 21027 27310
imp 27311 89
imp 27312 89
imp 466 27313
imp 27314 89
imp 27315 89
all 27316
imp 27317 89
imp 27318 89
all 27319
imp 27320 89
imp 27267 402
imp 27321 27322
imp 21413 104
imp 21073 27324
all 27325
spec 27326 5 3726
spec 27323 1 27327
= 112 486
imp 27329 89
imp 27297 27330
mp 27297 3726 3726
intro 27332
intro 27333
mp 27331 3726 27334
intro 27335
dne 27336
mp 27297 27328 27337
mp 27222 3726 3726
intro 27339
intro 27340
mp 27253 3726 27341
intro 27342
dne 27343
mp 27222 27338 27344
refl 486
law 27346
subst 27286 5 1 27345 27347
subst 27278 20719 17 27285 27348
mp 27329 3726 3726
intro 27350
intro 27351
mp 27331 3726 27352
intro 27353
dne 27354
subst 6399 486 17 27349 27355
mp 16872 3726 27356
intro 27357
gen 27358
mp 27256 27276 27359
intro 27360
dne 27361
mp 37 3726 27362
intro 27363
gen 27364
mp 27211 27250 27365
intro 27366
dne 27367
intro 27368
intro 27369
gen 27370
gen 27371
intro 27372
gen 27373
mp 27163 27205 27374
gen 27375
mp 1250 27133 27376
intro 27377
imp 27211 89
= 112 20719
imp 27380 89
imp 27222 27381
imp 27382 89
imp 27383 89
all 27384
imp 27385 89
* 360 17
s 27387
= 7 27388
imp 27389 89
all 27390
imp 27391 89
* 1 27388
+ 27393 5
= 112 27394
imp 27395 89
all 27396
imp 27397 89
imp 27398 89
imp 27392 27399
imp 27400 89
imp 27401 89
all 27402
= 359 478
imp 27404 89
all 27405
imp 27406 89
imp 27407 89
imp 476 27408
imp 27409 89
imp 27410 89
all 27411
imp 27412 89
all 27413
spec 589 5 3726
spec 27414 1 27415
spec 587 112 27416
= 127 25952
imp 27418 89
imp 27267 27419
imp 27420 89
imp 27421 89
all 27422
imp 27423 89
spec 27422 1 3726
= 127 459
imp 27426 89
all 27427
imp 27428 89
imp 27429 89
imp 457 27430
imp 27431 89
= 750 478
imp 27433 89
all 27434
imp 27435 89
imp 27436 89
imp 476 27437
imp 27438 89
= 750 1258
imp 27440 89
all 27441
imp 27442 89
imp 27443 89
imp 1257 27444
imp 27445 89
imp 27439 27446
imp 1585 27447
all 27448
all 27449
= 169 1591
imp 27451 89
all 27452
imp 27453 89
+ 1596 17
= 127 27455
imp 27456 89
all 27457
imp 27458 89
imp 27459 89
imp 27454 27460
imp 27461 89
imp 27462 89
imp 27450 27463
imp 27464 89
imp 27465 89
imp 27432 27466
imp 27467 89
imp 27468 89
all 27469
imp 27470 89
spec 27220 17 3726
= 451 17097
imp 27473 89
all 27474
imp 27475 89
* 1 17097
+ 27477 51
= 112 27478
imp 27479 89
all 27480
imp 27481 89
imp 27482 89
imp 27476 27483
imp 27484 89
* 489 127
s 27486
= 1165 27487
imp 27488 89
all 27489
imp 27490 89
* 1 27487
+ 27492 1163
= 359 27493
imp 27494 89
all 27495
imp 27496 89
imp 27497 89
imp 27491 27498
imp 27499 89
imp 959 27500
imp 1162 27501
all 27502
all 27503
imp 27504 27402
imp 27505 89
imp 27506 89
imp 27485 27507
imp 27508 89
spec 27469 5 3726
mp 27485 3726 3726
= 380 1414
imp 27512 89
all 27513
imp 27514 89
= 7 630
imp 27516 89
all 27517
imp 27518 89
* 1 630
+ 27520 5
= 750 27521
imp 27522 89
all 27523
imp 27524 89
imp 27525 89
imp 27519 27526
imp 27527 89
* 2096 359
s 27529
= 1253 27530
imp 27531 89
all 27532
imp 27533 89
* 1 27530
+ 27535 1251
= 750 27536
imp 27537 89
all 27538
imp 27539 89
imp 27540 89
imp 27534 27541
imp 27542 89
imp 27528 27543
imp 27515 27544
* 489 750
s 27546
= 2252 27547
imp 27548 89
all 27549
imp 27550 89
* 1 27547
+ 27552 2250
= 757 27553
imp 27554 89
all 27555
imp 27556 89
imp 27557 89
imp 27551 27558
imp 27559 89
imp 766 27560
imp 13632 27561
all 27562
spec 27563 5 3726
spec 27545 1 27564
= 7475 3167
imp 27566 89
all 27567
imp 27568 89
= 380 902
imp 27570 89
all 27571
imp 27572 89
= 12395 5
imp 27574 89
all 27575
imp 27576 89
imp 27577 16838
imp 27573 27578
= 358 17
imp 27580 89
all 27581
imp 27582 89
imp 108 2325
imp 27583 27584
all 27585
spec 125 6 3726
spec 27586 750 27587
spec 27579 1001 27588
mp 1162 27589 3726
spec 102 750 3726
mp 27569 27590 27591
mp 3171 27565 27592
mp 959 27593 3726
intro 27594
intro 27595
gen 27596
gen 27597
mp 27504 3726 27598
mp 27401 27599 3726
intro 27600
mp 27506 27511 27601
intro 27602
mp 27509 27510 27603
intro 27604
mp 27471 27472 27605
intro 27606
mp 27222 3726 27607
* 3175 17
s 27609
= 1090 27610
imp 27611 89
all 27612
imp 27613 89
* 1 27610
+ 27615 1088
= 112 27616
imp 27617 89
all 27618
imp 27619 89
imp 27620 89
imp 27614 27621
imp 27622 89
= 358 27610
imp 27624 89
all 27625
imp 27626 89
+ 27615 127
= 112 27628
imp 27629 89
all 27630
imp 27631 89
imp 27632 89
imp 27627 27633
imp 27634 89
* 13575 112
s 27636
= 1589 27637
imp 27638 89
all 27639
imp 27640 89
* 1 27637
+ 27642 359
= 127 27643
imp 27644 89
all 27645
imp 27646 89
imp 27647 89
imp 27641 27648
imp 27649 89
= 7 27637
imp 27651 89
all 27652
imp 27653 89
+ 27642 5
= 127 27655
imp 27656 89
all 27657
imp 27658 89
imp 27659 89
imp 27654 27660
imp 27661 89
imp 27662 6399
imp 27650 27663
* 13636 127
s 27665
= 169 27666
imp 27667 89
all 27668
imp 27669 89
* 1 27666
+ 27671 17
= 359 27672
imp 27673 89
all 27674
imp 27675 89
imp 27676 89
imp 27670 27677
imp 27678 89
= 7 27666
imp 27680 89
all 27681
imp 27682 89
+ 27671 5
= 359 27684
imp 27685 89
all 27686
imp 27687 89
imp 27688 89
imp 27683 27689
imp 27690 89
imp 27691 104
imp 27679 27692
all 27693
= 169 630
imp 27695 89
all 27696
imp 27697 89
+ 27520 17
= 750 27699
imp 27700 89
all 27701
imp 27702 89
imp 27703 89
imp 27698 27704
imp 27705 89
imp 27528 104
imp 27706 27707
all 27708
all 27709
= 757 704
imp 27711 89
all 27712
imp 27713 89
imp 27714 89
imp 702 27715
imp 27716 89
= 757 830
imp 27718 89
all 27719
imp 27720 89
imp 27721 89
imp 829 27722
imp 27723 89
imp 27724 104
imp 27717 27725
all 27726
all 27727
all 27728
spec 843 17 3726
spec 27729 5 27730
spec 27710 357 27731
spec 27694 112 27732
spec 27664 20719 27733
mp 27635 27734 3726
= 1477 1001
imp 27736 89
all 27737
imp 27738 89
* 1001 112
s 27740
= 7 27741
imp 27742 89
all 27743
imp 27744 89
* 1 27741
+ 27746 5
= 127 27747
imp 27748 89
all 27749
imp 27750 89
imp 27751 89
imp 27745 27752
imp 27753 89
= 972 27637
imp 27755 89
all 27756
imp 27757 89
+ 27642 970
= 127 27759
imp 27760 89
all 27761
imp 27762 89
imp 27763 89
imp 27758 27764
imp 27765 89
imp 27754 27766
imp 27739 27767
imp 3171 27501
all 27769
spec 27770 127 3726
spec 27768 1 27771
spec 92 357 3726
mp 18886 27772 27773
mp 27401 27774 3726
mp 27623 27735 27775
mp 27380 27608 27776
intro 27777
mp 27383 27425 27778
intro 27779
mp 27424 3726 27780
intro 27781
gen 27782
mp 27403 27417 27783
intro 27784
dne 27785
intro 27786
mp 1146 3726 3726
intro 27788
intro 27789
mp 1148 3726 27790
intro 27791
dne 27792
mp 1146 27787 27793
intro 27794
mp 1008 3726 3726
intro 27796
intro 27797
mp 1148 3726 27798
intro 27799
dne 27800
mp 1008 27795 27801
intro 27802
mp 1149 3726 3726
intro 27804
intro 27805
mp 1151 3726 27806
intro 27807
dne 27808
mp 1149 27803 27809
intro 27810
mp 466 3726 3726
intro 27812
intro 27813
mp 1151 3726 27814
intro 27815
dne 27816
mp 466 27811 27817
intro 27818
mp 1152 27819 3726
mp 27386 3726 27820
intro 27821
gen 27822
mp 1154 3726 27823
intro 27824
dne 27825
mp 27379 3726 27826
intro 27827
gen 27828
mp 1157 3726 27829
intro 27830
dne 27831
intro 27832
gen 27833
gen 27834
gen 27835
mp 1220 27378 27836
intro 27837
= 358 17097
imp 27839 89
all 27840
imp 27841 89
+ 27477 127
= 112 27843
imp 27844 89
all 27845
imp 27846 89
imp 27847 89
imp 27842 27848
imp 27849 89
= 7 17097
imp 27851 89
all 27852
imp 27853 89
+ 27477 5
= 112 27855
imp 27856 89
all 27857
imp 27858 89
imp 27859 89
imp 27854 27860
imp 27861 89
imp 27862 1766
imp 27850 27863
= 169 17040
imp 27865 89
all 27866
imp 27867 89
* 1 17040
+ 27869 17
= 127 27870
imp 27871 89
all 27872
imp 27873 89
imp 27874 89
imp 27868 27875
imp 27876 89
= 7 17040
imp 27878 89
all 27879
imp 27880 89
+ 27869 5
= 127 27882
imp 27883 89
all 27884
imp 27885 89
imp 27886 89
imp 27881 27887
imp 27888 89
imp 27889 104
imp 27877 27890
all 27891
= 750 704
imp 27893 89
all 27894
imp 27895 89
imp 27896 89
imp 702 27897
imp 27898 89
= 750 830
imp 27900 89
all 27901
imp 27902 89
imp 27903 89
imp 829 27904
imp 27905 89
imp 27906 104
imp 27899 27907
all 27908
all 27909
all 27910
spec 843 5 3726
spec 27911 1 27912
spec 841 0 27913
spec 27892 17 27914
spec 27864 51 27915
mp 1118 27916 3726
mp 466 27917 3726
intro 27918
mp 1118 3726 3726
intro 27920
intro 27921
mp 1120 3726 27922
intro 27923
dne 27924
mp 1118 27919 27925
intro 27926
mp 1106 3726 3726
intro 27928
intro 27929
mp 1120 3726 27930
intro 27931
dne 27932
mp 1106 27927 27933
intro 27934
mp 1121 3726 3726
intro 27936
intro 27937
mp 1123 3726 27938
intro 27939
dne 27940
mp 1121 27935 27941
intro 27942
mp 1123 3726 27814
intro 27944
dne 27945
mp 466 27943 27946
intro 27947
mp 1124 27948 3726
mp 2540 3726 27949
intro 27950
gen 27951
mp 1126 3726 27952
intro 27953
dne 27954
mp 2642 3726 27955
intro 27956
gen 27957
mp 1129 3726 27958
intro 27959
dne 27960
intro 27961
gen 27962
gen 27963
mp 1134 27838 27964
intro 27965
mp 288 3726 3726
intro 27967
intro 27968
mp 290 3726 27969
intro 27970
dne 27971
mp 274 27972 13930
mp 610 25709 13980
imp 16872 187
+ 385 5
= 27976 359
imp 27977 89
imp 749 27978
imp 27979 89
= 380 750
imp 27981 89
all 27982
imp 27983 89
+ 1358 17
= 27985 750
imp 27986 89
imp 27984 27987
imp 27988 89
= 20073 750
imp 27990 89
imp 18030 27991
imp 27992 89
imp 16892 403
imp 27994 89
imp 27993 27995
imp 27989 27996
= 358 757
imp 27998 89
all 27999
imp 28000 89
+ 1456 112
= 28002 757
imp 28003 89
imp 28001 28004
imp 28005 89
= 25470 757
imp 28007 89
imp 1455 28008
imp 28009 89
= 359 5
imp 1766 89
imp 28011 28012
imp 28013 89
imp 28010 28014
imp 28006 28015
all 28016
+ 2773 17
= 28018 902
imp 28019 89
imp 27573 28020
imp 28021 89
= 4868 902
imp 28023 89
imp 2772 28024
imp 28025 89
imp 23019 403
imp 28027 89
imp 28026 28028
imp 28022 28029
all 28030
all 28031
= 380 935
imp 28033 89
all 28034
imp 28035 89
= 26075 935
imp 28037 89
imp 28036 28038
imp 28039 89
= 11241 935
imp 28041 89
imp 4979 28042
imp 28043 89
imp 28044 405
imp 28040 28045
all 28046
all 28047
all 28048
= 386 1416
imp 28050 89
imp 384 28051
imp 28052 89
= 396 1416
imp 28054 89
imp 394 28055
imp 28056 89
imp 28057 405
imp 28053 28058
all 28059
all 28060
all 28061
all 28062
spec 412 359 3726
spec 28063 127 28064
spec 28049 112 28065
spec 28032 5 28066
spec 28017 17 28067
spec 27997 1 28068
mp 27980 28069 3726
mp 1333 28070 3726
mp 16872 3726 3726
intro 28072
intro 28073
mp 27975 28071 28074
intro 28075
dne 28076
intro 28077
mp 1330 28078 26469
intro 28079
mp 394 28080 26474
intro 28081
mp 1333 28082 3726
mp 16872 3726 28083
intro 28084
gen 28085
mp 1335 27974 28086
intro 28087
dne 28088
intro 28089
mp 281 3726 3726
intro 28091
intro 28092
mp 283 3726 28093
intro 28094
dne 28095
mp 281 28090 28096
intro 28097
mp 278 3726 3726
intro 28099
intro 28100
mp 283 3726 28101
intro 28102
dne 28103
mp 278 28098 28104
intro 28105
mp 284 28106 3726
mp 37 3726 28107
intro 28108
gen 28109
mp 286 27973 28110
intro 28111
dne 28112
mp 104 3726 28113
intro 28114
mp 1069 3726 3726
intro 28116
intro 28117
mp 1080 3726 28118
intro 28119
dne 28120
mp 268 28121 3726
subst 1748 1 0 28122 4070
mp 270 3726 3726
intro 28124
intro 28125
mp 290 3726 28126
intro 28127
dne 28128
mp 268 28129 3726
subst 402 0 1 28123 28130
mp 104 3726 28131
intro 28132
mp 5162 28115 28133
intro 28134
dne 28135
intro 28136
intro 28137
gen 28138
gen 28139
gen 28140
gen 28141
mp 1087 27966 28142
intro 28143
= 380 127
imp 28145 89
all 28146
imp 28147 89
imp 28148 1053
imp 28149 89
= 18472 359
imp 28151 89
all 28152
imp 28153 89
imp 28154 89
imp 18471 28155
imp 28156 89
imp 384 28152
imp 28158 89
imp 16872 89
imp 104 28160
= 358 359
imp 28162 89
all 28163
imp 28164 89
+ 395 112
= 28166 359
imp 28167 89
imp 28165 28168
imp 28169 89
= 1589 750
imp 28171 89
all 28172
imp 28173 89
+ 18615 127
= 28175 750
imp 28176 89
imp 28174 28177
imp 28178 89
imp 6399 89
imp 37 28180
imp 28181 89
imp 25422 28182
imp 28179 28183
= 1477 757
imp 28185 89
all 28186
imp 28187 89
+ 21168 359
= 28189 757
imp 28190 89
imp 28188 28191
imp 28192 89
imp 6204 89
imp 401 28194
imp 28195 89
imp 28010 28196
imp 28193 28197
all 28198
+ 2802 17
= 28200 902
imp 28201 89
imp 27573 28202
imp 28203 89
imp 4887 403
imp 28205 89
imp 28026 28206
imp 28204 28207
all 28208
all 28209
spec 28049 5 28065
spec 28210 112 28211
spec 28199 1 28212
spec 28184 17 28213
mp 28170 28214 3726
mp 28159 28215 3726
mp 28161 28216 28074
intro 28217
dne 28218
intro 28219
mp 384 3726 3726
mp 28151 28221 3726
intro 28222
mp 28159 28220 28223
mp 16872 3726 28224
intro 28225
gen 28226
mp 28153 3726 28227
intro 28228
dne 28229
intro 28230
mp 28154 3726 3726
intro 28232
intro 28233
mp 28156 3726 28234
intro 28235
dne 28236
mp 28154 28231 28237
intro 28238
mp 18471 3726 3726
intro 28240
intro 28241
mp 28156 3726 28242
intro 28243
dne 28244
mp 18471 28239 28245
intro 28246
imp 1328 2548
imp 610 28157
imp 28249 89
imp 28248 28250
mp 28249 3726 3726
intro 28252
intro 28253
mp 28251 3726 28254
intro 28255
dne 28256
mp 610 28257 13980
mp 28157 28247 28258
intro 28259
mp 28148 3726 3726
mp 1052 28261 3726
intro 28262
mp 28150 28260 28263
mp 37 3726 28264
intro 28265
gen 28266
mp 1054 3726 28267
intro 28268
dne 28269
intro 28270
mp 1055 3726 3726
intro 28272
intro 28273
mp 1057 3726 28274
intro 28275
dne 28276
mp 1055 28271 28277
intro 28278
mp 952 3726 3726
intro 28280
intro 28281
mp 1057 3726 28282
intro 28283
dne 28284
mp 952 28279 28285
intro 28286
mp 1059 3726 3726
intro 28288
intro 28289
mp 1061 3726 28290
intro 28291
dne 28292
mp 274 28293 13930
mp 1058 28287 28294
mp 104 3726 28295
intro 28296
mp 312 3726 3726
intro 28298
intro 28299
mp 324 3726 28300
intro 28301
dne 28302
mp 268 28303 3726
subst 1748 1 112 28304 4070
mp 1050 3726 3726
intro 28306
intro 28307
mp 1061 3726 28308
intro 28309
dne 28310
mp 268 28311 3726
subst 402 112 1 28305 28312
mp 104 3726 28313
intro 28314
mp 5162 28297 28315
intro 28316
dne 28317
intro 28318
intro 28319
gen 28320
gen 28321
gen 28322
gen 28323
mp 1068 28144 28324
intro 28325
imp 1158 89
all 28327
imp 28328 89
imp 1046 28329
all 28330
imp 1130 89
all 28332
imp 28333 89
ind 1046
spec 28332 51 3726
mp 520 28336 22900
intro 28337
mp 28334 28335 28338
imp 3202 89
all 28340
imp 28341 89
spec 28340 13492 3726
= 22232 3177
imp 28344 89
all 28345
imp 28346 89
+ 3182 22230
= 17 28348
imp 28349 89
all 28350
imp 28351 89
imp 28352 89
imp 28347 28353
imp 28354 89
imp 28355 89
imp 3174 28356
imp 28357 89
imp 28358 89
imp 466 28359
imp 28360 89
imp 28361 89
all 28362
imp 28363 89
imp 28364 89
all 28365
imp 28366 89
imp 1208 28367
= 13754 1014
imp 28369 89
all 28370
imp 28371 89
+ 1019 13752
= 17 28373
imp 28374 89
all 28375
imp 28376 89
imp 28377 89
imp 28372 28378
imp 28379 89
imp 28380 89
imp 25643 28381
imp 28382 89
imp 28383 89
imp 466 28384
imp 28385 89
imp 28386 89
all 28387
imp 28388 89
imp 28389 89
all 28390
imp 28391 89
imp 1280 28392
all 28393
spec 1042 17 3726
spec 28394 5 28395
spec 28368 1 28396
mp 1000 28397 3726
mp 1039 28343 28398
intro 28399
mp 28342 3726 28400
intro 28401
gen 28402
mp 1045 3726 28403
intro 28404
dne 28405
intro 28406
gen 28407
mp 28331 28339 28408
gen 28409
mp 1048 28326 28410
intro 28411
* 359 757
s 28413
+ 28414 1
= 28415 13577
imp 28416 89
all 28417
imp 28418 89
+ 13582 28413
= 17 28420
imp 28421 89
all 28422
imp 28423 89
imp 28424 89
imp 28419 28425
imp 28426 89
imp 28427 89
imp 13574 28428
imp 28429 89
imp 28430 89
imp 466 28431
imp 28432 89
imp 28433 89
all 28434
imp 28435 89
imp 28436 89
all 28437
imp 28438 89
= 7 627
imp 28440 89
all 28441
imp 28442 89
* 1 627
+ 28444 5
= 750 28445
imp 28446 89
all 28447
imp 28448 89
imp 28449 89
imp 28443 28450
imp 28451 89
imp 28452 485
imp 13571 28453
all 28454
all 28455
imp 28456 89
imp 28427 28457
imp 28458 89
imp 28459 89
all 28460
imp 28461 89
imp 28462 89
all 28463
imp 766 485
imp 13632 28465
all 28466
all 28467
imp 28468 89
imp 13675 28469
imp 28470 89
imp 28471 89
all 28472
imp 28473 89
imp 28474 89
all 28475
imp 28476 89
= 935 904
imp 28478 89
all 28479
imp 28480 89
imp 28481 89
imp 901 28482
imp 28483 89
imp 28484 485
imp 895 28485
all 28486
all 28487
imp 28488 89
imp 891 28489
imp 28490 89
imp 28491 89
all 28492
imp 28493 89
imp 28494 89
all 28495
imp 28496 89
all 28497
all 28498
spec 927 5 3726
spec 28499 1 28500
spec 925 231 28501
spec 28477 26261 28502
* 750 902
s 28504
+ 28505 1
= 28506 13638
imp 28507 89
all 28508
imp 28509 89
+ 13643 28504
= 17 28511
imp 28512 89
all 28513
imp 28514 89
imp 28515 89
imp 28510 28516
imp 28517 89
imp 28518 89
imp 13635 28519
imp 28520 89
imp 28521 89
imp 466 28522
imp 28523 89
imp 28524 89
all 28525
imp 28526 89
imp 28527 89
all 28528
imp 28529 89
imp 20798 13706
all 28531
all 28532
* 757 935
s 28534
+ 28535 1
= 28536 20804
imp 28537 89
all 28538
imp 28539 89
+ 20809 28534
= 17 28541
imp 28542 89
all 28543
imp 28544 89
imp 28545 89
imp 28540 28546
imp 28547 89
imp 28548 89
imp 28533 28549
imp 28550 89
imp 28551 89
imp 466 28552
imp 28553 89
imp 28554 89
all 28555
imp 28556 89
imp 28557 89
all 28558
imp 28559 89
= 112 459
imp 28561 89
all 28562
imp 28563 89
imp 28564 89
imp 457 28565
imp 28566 89
= 359 2257
imp 28568 89
all 28569
imp 28570 89
imp 28571 89
imp 2256 28572
imp 28573 89
imp 27410 28574
imp 13632 28575
all 28576
all 28577
= 112 28511
imp 28579 89
all 28580
imp 28581 89
imp 28582 89
imp 28510 28583
imp 28584 89
imp 28585 89
imp 28578 28586
imp 28587 89
imp 28588 89
imp 28567 28589
imp 28590 89
imp 28591 89
all 28592
imp 28593 89
spec 28558 5 3726
spec 28592 1 3726
= 451 17040
imp 28597 89
all 28598
imp 28599 89
+ 27869 51
= 127 28601
imp 28602 89
all 28603
imp 28604 89
imp 28605 89
imp 28600 28606
imp 28607 89
= 219 1001
imp 28609 89
all 28610
imp 28611 89
= 219 3167
imp 28613 89
all 28614
imp 28615 89
= 7 17018
imp 28617 89
all 28618
imp 28619 89
* 1 17018
+ 28621 5
= 359 28622
imp 28623 89
all 28624
imp 28625 89
imp 28626 89
imp 28620 28627
imp 28628 89
imp 28629 27862
imp 28616 28630
spec 28455 0 3726
spec 28631 51 28632
spec 229 359 3726
mp 28612 28633 28634
mp 28608 28635 3726
mp 466 3726 28636
imp 2537 89
* 489 359
s 28639
= 1253 28640
imp 28641 89
all 28642
imp 28643 89
* 1 28640
+ 28645 1251
= 750 28646
imp 28647 89
all 28648
imp 28649 89
imp 28650 89
imp 28644 28651
imp 28652 89
+ 489 1
= 28654 1414
imp 28655 89
all 28656
imp 28657 89
= 2097 1478
imp 28659 89
all 28660
imp 28661 89
* 2096 750
s 28663
= 7 28664
imp 28665 89
all 28666
imp 28667 89
* 1 28664
+ 28669 5
= 757 28670
imp 28671 89
all 28672
imp 28673 89
imp 28674 89
imp 28668 28675
imp 28676 89
* 2096 127
s 28678
= 7 28679
imp 28680 89
all 28681
imp 28682 89
* 1 28679
+ 28684 5
= 359 28685
imp 28686 89
all 28687
imp 28688 89
imp 28689 89
imp 28683 28690
imp 28691 89
imp 28677 28692
imp 28662 28693
* 1 902
imp 911 28452
imp 20798 28696
all 28697
spec 28698 6 3726
spec 28694 28695 28699
= 2097 6
imp 28701 89
all 28702
imp 28703 89
imp 16838 28704
spec 175 6 3726
spec 28705 757 28706
mp 1585 28707 3726
mp 28658 28700 28708
* 231 750
s 28710
= 7 28711
imp 28712 89
all 28713
imp 28714 89
* 1 28711
+ 28716 5
= 757 28717
imp 28718 89
all 28719
imp 28720 89
imp 28721 89
imp 28715 28722
imp 28723 89
= 2252 28664
imp 28725 89
all 28726
imp 28727 89
+ 28669 2250
= 757 28729
imp 28730 89
all 28731
imp 28732 89
imp 28733 89
imp 28728 28734
imp 28735 89
imp 28724 28736
imp 28036 28737
* 489 757
s 28739
= 13693 28740
imp 28741 89
all 28742
imp 28743 89
* 1 28740
+ 28745 13691
= 902 28746
imp 28747 89
all 28748
imp 28749 89
imp 28750 89
imp 28744 28751
imp 28752 89
imp 911 28753
imp 18583 28754
all 28755
spec 28756 5 3726
spec 28738 1 28757
mp 1585 28758 3726
all 28698
imp 3490 945
all 28761
all 28762
= 380 1478
imp 28764 89
all 28765
imp 28766 89
imp 837 28724
imp 28767 28768
imp 28763 28769
= 169 5053
imp 28771 89
all 28772
imp 28773 89
* 168 935
s 28775
= 7 28776
imp 28777 89
all 28778
imp 28779 89
* 1 28776
+ 28781 5
= 1416 28782
imp 28783 89
all 28784
imp 28785 89
imp 28786 89
imp 28780 28787
imp 28788 89
imp 28789 911
imp 28774 28790
all 28791
all 28792
imp 28452 911
imp 20798 28794
imp 28793 28795
all 28796
* 168 1416
s 28798
= 7 28799
imp 28800 89
all 28801
imp 28802 89
* 1 28799
+ 28804 5
= 1469 28805
imp 28806 89
all 28807
imp 28808 89
imp 28809 89
imp 28803 28810
imp 28811 89
imp 28812 944
imp 749 28813
all 28814
all 28815
imp 766 944
imp 952 28817
imp 28816 28818
all 28819
all 28820
* 168 1469
s 28822
= 7 28823
imp 28824 89
all 28825
imp 28826 89
* 1 28823
+ 28828 5
= 1390 28829
imp 28830 89
all 28831
imp 28832 89
imp 28833 89
imp 28827 28834
imp 28835 89
= 1416 759
imp 28837 89
all 28838
imp 28839 89
imp 28840 89
imp 756 28841
imp 28842 89
imp 28836 28843
imp 749 28844
all 28845
all 28846
= 902 856
imp 28848 89
all 28849
imp 28850 89
imp 28851 89
imp 854 28852
imp 28853 89
imp 28854 28789
imp 952 28855
imp 28847 28856
all 28857
all 28858
all 28859
* 168 1390
s 28861
= 7 28862
imp 28863 89
all 28864
imp 28865 89
* 1 28862
+ 28867 5
= 1648 28868
imp 28869 89
all 28870
imp 28871 89
imp 28872 89
imp 28866 28873
imp 28874 89
imp 28875 766
imp 749 28876
all 28877
all 28878
imp 959 28812
imp 952 28880
imp 28879 28881
all 28882
all 28883
all 28884
all 28885
= 2789 937
imp 28887 89
all 28888
imp 28889 89
imp 28890 89
imp 934 28891
imp 28892 89
imp 28893 766
imp 749 28894
all 28895
all 28896
= 1390 759
imp 28898 89
all 28899
imp 28900 89
imp 28901 89
imp 756 28902
imp 28903 89
imp 959 28904
imp 952 28905
imp 28897 28906
all 28907
all 28908
all 28909
all 28910
all 28911
spec 968 359 3726
spec 28912 127 28913
spec 28886 112 28914
spec 28860 17 28915
spec 28821 3167 28916
spec 28797 5 28917
spec 28770 1 28918
mp 28760 28919 3726
mp 13571 28920 3726
mp 485 28921 3726
mp 28452 28759 28922
mp 28653 28709 28923
intro 28924
= 25 902
imp 28926 89
all 28927
imp 28928 89
imp 403 16838
imp 121 28930
spec 210 5 3726
spec 28931 757 28932
spec 10016 757 10017
mp 13571 28934 3726
mp 28929 28933 28935
mp 28638 28936 3726
mp 1585 28925 28937
mp 1265 3726 28938
intro 28939
* 17 1416
s 28941
+ 28942 1
* 21921 127
s 28944
= 28943 28945
imp 28946 89
all 28947
imp 28948 89
* 1 28945
+ 28950 28941
= 359 28951
imp 28952 89
all 28953
imp 28954 89
imp 28955 89
imp 28949 28956
imp 28957 89
subst 331 5 757 3726 16443
* 3494 127
s 28960
= 2252 28961
imp 28962 89
all 28963
imp 28964 89
* 1 28961
+ 28966 2250
= 359 28967
imp 28968 89
all 28969
imp 28970 89
imp 28971 89
imp 28965 28972
imp 28973 89
* 1414 112
s 28975
= 7 28976
imp 28977 89
all 28978
imp 28979 89
* 1 28976
+ 28981 5
= 127 28982
imp 28983 89
all 28984
imp 28985 89
imp 28986 89
imp 28980 28987
imp 28988 89
= 6131 28976
imp 28990 89
all 28991
imp 28992 89
+ 28981 757
= 127 28994
imp 28995 89
all 28996
imp 28997 89
imp 28998 89
imp 28993 28999
imp 29000 89
* 1478 127
s 29002
= 1415 29003
imp 29004 89
all 29005
imp 29006 89
* 1 29003
+ 29008 902
= 359 29009
imp 29010 89
all 29011
imp 29012 89
imp 29013 89
imp 29007 29014
imp 29015 89
= 7 29003
imp 29017 89
all 29018
imp 29019 89
+ 29008 5
= 359 29021
imp 29022 89
all 29023
imp 29024 89
imp 29025 89
imp 29020 29026
imp 29027 89
imp 29028 23050
imp 29016 29029
* 1417 359
s 29031
= 169 29032
imp 29033 89
all 29034
imp 29035 89
* 1 29032
+ 29037 17
= 750 29038
imp 29039 89
all 29040
imp 29041 89
imp 29042 89
imp 29036 29043
imp 29044 89
= 7 29032
imp 29046 89
all 29047
imp 29048 89
+ 29037 5
= 750 29050
imp 29051 89
all 29052
imp 29053 89
imp 29054 89
imp 29049 29055
imp 29056 89
imp 29057 104
imp 29045 29058
all 29059
= 169 28711
imp 29061 89
all 29062
imp 29063 89
+ 28716 17
= 757 29065
imp 29066 89
all 29067
imp 29068 89
imp 29069 89
imp 29064 29070
imp 29071 89
imp 28724 104
imp 29072 29073
all 29074
all 29075
= 902 704
imp 29077 89
all 29078
imp 29079 89
imp 29080 89
imp 702 29081
imp 29082 89
= 902 830
imp 29084 89
all 29085
imp 29086 89
imp 29087 89
imp 829 29088
imp 29089 89
imp 29090 104
imp 29083 29091
all 29092
all 29093
all 29094
spec 843 112 3726
spec 29095 17 29096
spec 29076 757 29097
spec 29060 750 29098
spec 29030 1 29099
* 1414 359
s 29101
= 6131 29102
imp 29103 89
all 29104
imp 29105 89
* 1 29102
+ 29107 757
= 750 29108
imp 29109 89
all 29110
imp 29111 89
imp 29112 89
imp 29106 29113
imp 29114 89
= 1415 1414
imp 29116 89
all 29117
imp 29118 89
= 2738 1478
imp 29120 89
all 29121
imp 29122 89
* 1478 750
s 29124
= 7 29125
imp 29126 89
all 29127
imp 29128 89
* 1 29125
+ 29130 5
= 757 29131
imp 29132 89
all 29133
imp 29134 89
imp 29135 89
imp 29129 29136
imp 29137 89
imp 29138 29028
imp 29123 29139
spec 28698 757 3726
spec 29140 750 29141
spec 92 3167 3726
mp 29119 29142 29143
mp 29115 29144 3726
mp 29001 29100 29145
= 169 667
imp 29147 89
all 29148
imp 29149 89
* 1 667
+ 29151 17
= 359 29152
imp 29153 89
all 29154
imp 29155 89
imp 29156 89
imp 29150 29157
imp 29158 89
subst 29159 5 757 3726 3726
mp 28989 29146 29160
subst 28974 750 1 29161 3726
subst 28958 757 5 28959 29162
mp 1265 3726 29163
intro 29164
mp 28638 28940 29165
intro 29166
dne 29167
intro 29168
intro 29169
gen 29170
gen 29171
mp 13574 3726 29172
mp 28427 29173 3726
intro 29174
mp 28430 28637 29175
intro 29176
mp 28433 28596 29177
intro 29178
mp 28594 28595 29179
intro 29180
intro 29181
mp 28456 3726 3726
intro 29183
intro 29184
mp 28458 3726 29185
intro 29186
dne 29187
mp 28456 29182 29188
intro 29189
mp 28427 3726 3726
intro 29191
intro 29192
mp 28458 3726 29193
intro 29194
dne 29195
mp 28427 29190 29196
intro 29197
mp 28459 29198 3726
mp 28560 3726 29199
intro 29200
gen 29201
mp 28461 3726 29202
intro 29203
dne 29204
mp 28530 3726 29205
intro 29206
gen 29207
mp 28464 28503 29208
intro 29209
dne 29210
intro 29211
mp 891 3726 3726
intro 29213
intro 29214
mp 990 3726 29215
intro 29216
dne 29217
mp 891 29212 29218
intro 29219
mp 988 3726 3726
intro 29221
intro 29222
mp 990 3726 29223
intro 29224
dne 29225
mp 988 29220 29226
intro 29227
mp 991 3726 3726
intro 29229
intro 29230
mp 993 3726 29231
intro 29232
dne 29233
mp 991 29228 29234
intro 29235
mp 993 3726 27814
intro 29237
dne 29238
mp 466 29236 29239
intro 29240
mp 994 29241 3726
mp 28439 3726 29242
intro 29243
gen 29244
mp 996 3726 29245
intro 29246
dne 29247
mp 13567 3726 29248
intro 29249
gen 29250
mp 999 3726 29251
intro 29252
dne 29253
intro 29254
gen 29255
gen 29256
gen 29257
mp 1043 28412 29258
intro 29259
* 231 757
s 29261
= 7 29262
imp 29263 89
all 29264
imp 29265 89
* 1 29262
+ 29267 5
= 902 29268
imp 29269 89
all 29270
imp 29271 89
imp 29272 89
imp 29266 29273
imp 29274 89
imp 29275 89
all 29276
imp 944 89
all 29278
imp 29279 89
= 1416 478
imp 29281 89
all 29282
imp 29283 89
imp 29284 89
imp 476 29285
imp 29286 89
imp 29287 89
all 29288
imp 29289 89
all 29290
spec 589 750 3726
spec 29291 359 29292
spec 29280 5 29293
= 169 29262
imp 29295 89
all 29296
imp 29297 89
+ 29267 17
= 902 29299
imp 29300 89
all 29301
imp 29302 89
imp 29303 89
imp 29298 29304
imp 29305 89
* 357 902
s 29307
= 7 29308
imp 29309 89
all 29310
imp 29311 89
* 1 29308
+ 29313 5
= 935 29314
imp 29315 89
all 29316
imp 29317 89
imp 29318 89
imp 29312 29319
imp 29320 89
* 357 750
s 29322
= 169 29323
imp 29324 89
all 29325
imp 29326 89
* 1 29323
+ 29328 17
= 757 29329
imp 29330 89
all 29331
imp 29332 89
imp 29333 89
imp 29327 29334
imp 29335 89
= 7 29323
imp 29337 89
all 29338
imp 29339 89
+ 29328 5
= 757 29341
imp 29342 89
all 29343
imp 29344 89
imp 29345 89
imp 29340 29346
imp 29347 89
imp 29348 104
imp 29336 29349
* 360 757
s 29351
= 169 29352
imp 29353 89
all 29354
imp 29355 89
* 1 29352
+ 29357 17
= 902 29358
imp 29359 89
all 29360
imp 29361 89
imp 29362 89
imp 29356 29363
imp 29364 89
= 7 29352
imp 29366 89
all 29367
imp 29368 89
+ 29357 5
= 902 29370
imp 29371 89
all 29372
imp 29373 89
imp 29374 89
imp 29369 29375
imp 29376 89
imp 29377 104
imp 29365 29378
all 29379
* 231 902
s 29381
= 169 29382
imp 29383 89
all 29384
imp 29385 89
* 1 29382
+ 29387 17
= 935 29388
imp 29389 89
all 29390
imp 29391 89
imp 29392 89
imp 29386 29393
imp 29394 89
= 7 29382
imp 29396 89
all 29397
imp 29398 89
+ 29387 5
= 935 29400
imp 29401 89
all 29402
imp 29403 89
imp 29404 89
imp 29399 29405
imp 29406 89
imp 29407 104
imp 29395 29408
all 29409
all 29410
= 1416 704
imp 29412 89
all 29413
imp 29414 89
imp 29415 89
imp 702 29416
imp 29417 89
= 1416 830
imp 29419 89
all 29420
imp 29421 89
imp 29422 89
imp 829 29423
imp 29424 89
imp 29425 104
imp 29418 29426
all 29427
all 29428
all 29429
spec 843 359 3726
spec 29430 127 29431
spec 29411 17 29432
spec 29380 1 29433
spec 29350 5 29434
imp 29321 29348
imp 28165 29436
imp 895 28790
all 29438
spec 29439 17 3726
spec 29437 1 29440
mp 28148 29441 3726
mp 29275 29442 3726
mp 27528 29435 29443
mp 27706 29444 3726
subst 29321 1 5 29445 3726
mp 29306 3726 29446
intro 29447
gen 29448
mp 29277 29294 29449
intro 29450
dne 29451
intro 29452
intro 29453
intro 29454
gen 29455
gen 29456
gen 29457
gen 29458
gen 29459
gen 29460
gen 29461
mp 969 29260 29462
intro 29463
imp 614 556
imp 223 29465
all 29466
+ 359 17
+ 29468 1
= 29469 5
imp 29470 89
all 29471
imp 29472 89
imp 29473 89
imp 29467 29474
imp 29475 89
imp 29476 89
imp 223 29477
imp 29478 89
imp 29479 89
all 29480
+ 750 112
+ 29482 1
= 29483 5
imp 29484 89
all 29485
imp 29486 89
imp 29487 89
imp 559 29488
imp 29489 89
imp 29490 89
imp 223 29491
imp 29492 89
imp 29493 89
all 29494
imp 29495 89
spec 569 113 3726
spec 29496 5 29497
imp 944 485
imp 1162 29499
all 29500
all 29501
imp 29502 89
imp 1232 29503
imp 29504 89
imp 29505 89
all 29506
imp 29507 89
imp 29508 89
all 29509
imp 29510 89
imp 911 863
imp 895 29512
all 29513
all 29514
imp 29515 89
all 29516
imp 2296 556
imp 223 29518
all 29519
imp 944 863
imp 1162 29521
all 29522
all 29523
imp 29524 89
all 29525
imp 29526 89
imp 19243 29527
imp 29520 29528
imp 223 29529
= 7475 5
imp 29531 89
all 29532
imp 29533 89
imp 28789 863
imp 749 29535
all 29536
all 29537
imp 29538 89
all 29539
imp 29540 89
imp 29534 29541
imp 559 29542
imp 223 29543
all 29544
= 1469 759
imp 29546 89
all 29547
imp 29548 89
imp 29549 89
imp 756 29550
imp 29551 89
imp 29552 863
imp 749 29553
all 29554
all 29555
imp 29556 89
all 29557
imp 29558 89
imp 27577 29559
imp 559 29560
imp 223 29561
all 29562
all 29563
spec 876 127 3726
spec 29564 112 29565
spec 29545 17 29566
spec 29530 1 29567
mp 223 29568 3726
mp 29467 29569 3726
= 2244 29468
imp 29571 89
all 29572
imp 29573 89
= 7407 29482
imp 29575 89
all 29576
imp 29577 89
imp 29487 19243
imp 29578 29579
= 7475 17
imp 29581 89
all 29582
imp 29583 89
imp 108 29534
imp 29584 29585
all 29586
spec 125 127 3726
spec 29587 3766 29588
spec 29580 1 29589
= 3766 3766
spec 29572 5 3726
refl 3766
law 29593
mp 29591 29592 29594
intro 29595
mp 29574 29590 29596
mp 29473 29597 3726
mp 12965 29570 29598
imp 28789 485
imp 1585 29600
all 29601
all 29602
imp 29603 89
imp 1604 29604
imp 29605 89
imp 29606 89
all 29607
imp 29608 89
imp 29609 89
all 29610
imp 29611 89
* 360 112
s 29613
= 358 29614
imp 29615 89
all 29616
imp 29617 89
* 1 29614
+ 29619 127
= 5 29620
imp 29621 89
all 29622
imp 29623 89
imp 29624 89
imp 29618 29625
imp 29626 89
= 127 28445
imp 29628 89
all 29629
imp 29630 89
imp 29631 89
imp 28443 29632
imp 29633 89
= 112 28445
imp 29635 89
all 29636
imp 29637 89
imp 29638 89
imp 28443 29639
imp 29640 89
imp 29634 29641
imp 1162 29642
all 29643
all 29644
imp 29645 89
imp 29627 29646
imp 29647 89
imp 29648 89
all 29649
imp 2296 662
imp 223 29651
all 29652
imp 18639 735
imp 223 29654
all 29655
* 1001 127
s 29657
= 169 29658
imp 29659 89
all 29660
imp 29661 89
* 1 29658
+ 29663 17
= 5 29664
imp 29665 89
all 29666
imp 29667 89
imp 29668 89
imp 29662 29669
imp 29670 89
= 359 759
imp 29672 89
all 29673
imp 29674 89
imp 29675 89
imp 756 29676
imp 29677 89
imp 29678 773
imp 1585 29679
all 29680
all 29681
imp 29682 89
imp 29671 29683
imp 29684 89
imp 29685 89
all 29686
imp 29687 89
imp 552 29688
imp 29656 29689
imp 274 29690
imp 552 618
imp 223 29692
all 29693
= 5 27699
imp 29695 89
all 29696
imp 29697 89
imp 29698 89
imp 27698 29699
imp 29700 89
= 750 904
imp 29702 89
all 29703
imp 29704 89
imp 29705 89
imp 901 29706
imp 29707 89
= 112 904
imp 29709 89
all 29710
imp 29711 89
imp 29712 89
imp 901 29713
imp 29714 89
imp 29708 29715
imp 749 29716
all 29717
all 29718
imp 29719 89
imp 29701 29720
imp 29721 89
imp 29722 89
all 29723
imp 29724 89
imp 614 29725
imp 29694 29726
imp 610 29727
all 29728
spec 789 1 3726
spec 788 5 29730
spec 29729 112 29731
spec 29691 17 29732
mp 301 29733 3726
mp 29653 29734 3726
= 29483 17
imp 29736 89
all 29737
imp 29738 89
= 113 29482
imp 29740 89
all 29741
imp 29742 89
+ 757 127
= 128 29744
imp 29745 89
all 29746
imp 29747 89
+ 29744 1
= 29749 5
imp 29750 89
all 29751
imp 29752 89
imp 29753 848
imp 29748 29754
spec 19252 29468 19253
spec 29755 5 29756
+ 17 359
= 29758 29468
spec 29741 359 3726
spec 3757 359 3758
mp 29759 29760 29761
intro 29762
mp 29743 29757 29763
mp 29739 29764 3726
mp 117 29735 29765
imp 28812 485
imp 17921 29767
all 29768
all 29769
imp 29770 89
imp 18553 29771
imp 29772 89
imp 29773 89
all 29774
imp 29775 89
imp 29776 89
all 29777
imp 29778 89
spec 29777 1 3726
imp 944 29641
imp 1162 29781
all 29782
all 29783
imp 29784 89
imp 29627 29785
imp 29786 89
spec 29607 17 3726
mp 29627 3726 3726
= 359 28717
imp 29790 89
all 29791
imp 29792 89
imp 29793 89
imp 28715 29794
imp 29795 89
= 127 28717
imp 29797 89
all 29798
imp 29799 89
imp 29800 89
imp 28715 29801
imp 29802 89
imp 29796 29803
imp 27573 29804
= 359 904
imp 29806 89
all 29807
imp 29808 89
imp 29809 89
imp 901 29810
imp 29811 89
imp 29708 29812
imp 17921 29813
all 29814
spec 29815 5 3726
spec 29805 1 29816
mp 1162 29817 3726
* 231 935
s 29819
= 7 29820
imp 29821 89
all 29822
imp 29823 89
* 1 29820
+ 29825 5
= 1416 29826
imp 29827 89
all 29828
imp 29829 89
imp 29830 89
imp 29824 29831
imp 29832 89
imp 29833 29796
imp 27573 29834
imp 28812 29708
imp 17921 29836
all 29837
spec 29838 5 3726
spec 29835 1 29839
mp 1162 29840 3726
mp 944 29841 3726
mp 29634 29818 29842
intro 29843
intro 29844
gen 29845
gen 29846
mp 29784 29789 29847
intro 29848
mp 29787 29788 29849
intro 29850
mp 29609 29780 29851
intro 29852
intro 29853
mp 29645 3726 3726
intro 29855
intro 29856
mp 29647 3726 29857
intro 29858
dne 29859
mp 29645 29854 29860
intro 29861
intro 29789
intro 29863
mp 29647 3726 29864
intro 29865
dne 29866
mp 29627 29862 29867
intro 29868
mp 29648 29869 3726
mp 29779 3726 29870
intro 29871
gen 29872
mp 29650 29766 29873
intro 29874
dne 29875
mp 29612 3726 29876
intro 29877
gen 29878
mp 29517 29599 29879
intro 29880
dne 29881
intro 29882
mp 29473 3726 3726
intro 29884
intro 29885
mp 29475 3726 29886
intro 29887
dne 29888
mp 29473 29883 29889
intro 29890
mp 29467 3726 3726
intro 29892
intro 29893
mp 29475 3726 29894
intro 29895
dne 29896
mp 29467 29891 29897
intro 29898
mp 29476 3726 3726
intro 29900
intro 29901
mp 29478 3726 29902
intro 29903
dne 29904
mp 29476 29899 29905
intro 29906
intro 22834
intro 29908
mp 29478 3726 29909
intro 29910
dne 29911
mp 223 29907 29912
intro 29913
mp 29479 29914 3726
mp 29511 3726 29915
intro 29916
gen 29917
mp 29481 29498 29918
intro 29919
dne 29920
gen 29921
gen 29922
gen 29923
gen 29924
mp 928 29464 29925
intro 29926
imp 911 29641
imp 18471 29928
all 29929
all 29930
imp 29931 89
all 29932
imp 29933 89
imp 552 29934
all 29935
= 25 17
imp 29937 89
all 29938
imp 29939 89
spec 29935 5 3726
spec 92 5 3726
mp 29940 29941 29942
intro 29943
= 169 357
imp 29945 89
all 29946
imp 29947 89
imp 29948 29928
all 29949
all 29950
imp 29951 89
all 29952
imp 29953 89
imp 253 29954
imp 29935 29955
all 29956
= 2 17
imp 29958 89
all 29959
imp 29960 89
imp 470 864
all 29962
all 29963
imp 29964 89
all 29965
imp 29966 89
imp 29961 29967
ind 29935
= 0 478
imp 29970 89
all 29971
imp 29972 89
imp 29973 89
imp 476 29974
imp 29975 89
imp 28452 29976
imp 470 29977
all 29978
all 29979
spec 29965 0 3726
= 169 17
imp 29982 89
all 29983
imp 29984 89
spec 181 5 3726
= 380 0
imp 29987 89
all 29988
imp 29989 89
imp 97 16838
imp 29990 29991
spec 27586 0 27587
spec 29992 5 29993
mp 470 29994 3726
spec 97 5 3726
mp 29961 29995 29996
mp 29985 29986 29997
intro 29998
dne 29999
intro 30000
intro 30001
gen 30002
gen 30003
mp 29980 29981 30004
intro 30005
intro 30006
mp 29968 29969 30007
= 169 360
imp 30009 89
all 30010
imp 30011 89
imp 944 773
imp 30012 30013
all 30014
all 30015
imp 30016 89
all 30017
imp 30018 89
imp 28724 89
all 30020
imp 911 89
all 30022
imp 30023 89
= 935 478
imp 30025 89
all 30026
imp 30027 89
imp 30028 89
imp 476 30029
imp 30030 89
imp 30031 89
all 30032
imp 30033 89
all 30034
spec 589 359 3726
spec 30035 127 30036
spec 30024 5 30037
imp 28789 29715
imp 1005 30039
all 30040
all 30041
imp 30042 89
all 30043
imp 30044 89
* 357 359
s 30046
= 169 30047
imp 30048 89
all 30049
imp 30050 89
* 1 30047
+ 30052 17
= 5 30053
imp 30054 89
all 30055
imp 30056 89
imp 30057 89
imp 30051 30058
imp 30059 89
imp 29812 29715
imp 895 30061
all 30062
all 30063
imp 30064 89
imp 30060 30065
imp 30066 89
imp 30067 89
all 30068
= 59 750
imp 30070 89
all 30071
imp 30072 89
imp 2296 30073
imp 223 30074
all 30075
* 360 750
s 30077
= 169 30078
imp 30079 89
all 30080
imp 30081 89
* 1 30078
+ 30083 17
= 5 30084
imp 30085 89
all 30086
imp 30087 89
imp 30088 89
imp 30082 30089
imp 30090 89
= 750 937
imp 30092 89
all 30093
imp 30094 89
imp 30095 89
imp 934 30096
imp 30097 89
= 112 937
imp 30099 89
all 30100
imp 30101 89
imp 30102 89
imp 934 30103
imp 30104 89
imp 30098 30105
imp 1162 30106
all 30107
all 30108
imp 30109 89
imp 30091 30110
imp 30111 89
imp 30112 89
all 30113
imp 30114 89
imp 2296 30115
imp 30076 30116
imp 2230 30117
= 59 757
imp 30119 89
all 30120
imp 30121 89
imp 552 30122
imp 223 30123
all 30124
= 5 29299
imp 30126 89
all 30127
imp 30128 89
imp 30129 89
imp 29298 30130
imp 30131 89
= 757 28782
imp 30133 89
all 30134
imp 30135 89
imp 30136 89
imp 28780 30137
imp 30138 89
= 112 28782
imp 30140 89
all 30141
imp 30142 89
imp 30143 89
imp 28780 30144
imp 30145 89
imp 30139 30146
imp 749 30147
all 30148
all 30149
imp 30150 89
imp 30132 30151
imp 30152 89
imp 30153 89
all 30154
imp 30155 89
imp 18639 30156
imp 30125 30157
imp 1451 30158
all 30159
= 902 759
imp 30161 89
all 30162
imp 30163 89
imp 30164 89
imp 756 30165
imp 30166 89
imp 30167 773
imp 749 30168
all 30169
all 30170
imp 30171 89
imp 745 30172
imp 30173 89
imp 30174 89
all 30175
imp 30176 89
imp 552 30177
imp 738 30178
imp 274 30179
all 30180
all 30181
spec 789 5 3726
spec 30182 112 30183
spec 30160 17 30184
spec 30118 1 30185
mp 610 30186 3726
imp 18665 30073
imp 223 30188
spec 30189 1 3726
mp 223 30190 3726
imp 12965 108
imp 19453 30192
spec 124 112 22446
spec 30193 359 30194
mp 614 30195 3726
mp 19239 30196 3726
mp 18639 30191 30197
intro 30198
intro 30199
gen 30200
mp 621 30187 30201
= 7475 127
imp 30203 89
all 30204
imp 30205 89
imp 27577 108
imp 28929 30207
spec 124 750 22446
spec 30208 112 30209
* 357 757
s 30211
= 7 30212
imp 30213 89
all 30214
imp 30215 89
* 1 30212
+ 30217 5
= 902 30218
imp 30219 89
all 30220
imp 30221 89
imp 30222 89
imp 30216 30223
imp 30224 89
imp 30225 18933
imp 944 18976
all 30227
= 8 1416
imp 30229 89
all 30230
imp 30231 89
imp 29287 30232
all 30233
all 30234
spec 794 750 3726
spec 30235 359 30236
spec 30228 17 30237
spec 30226 1 30238
mp 28724 30239 3726
mp 18665 30210 30240
mp 30206 30241 3726
mp 614 30202 30242
imp 28812 30105
imp 3171 30244
all 30245
all 30246
imp 30247 89
all 30248
imp 30249 89
spec 30248 1 3726
imp 2545 89
= 380 757
imp 30253 89
all 30254
imp 30255 89
= 750 29400
imp 30257 89
all 30258
imp 30259 89
imp 30260 89
imp 29399 30261
imp 30262 89
= 127 29400
imp 30264 89
all 30265
imp 30266 89
imp 30267 89
imp 29399 30268
imp 30269 89
imp 30263 30270
imp 30256 30271
= 359 28782
imp 30273 89
all 30274
imp 30275 89
imp 30276 89
imp 28780 30277
imp 30278 89
imp 30139 30279
imp 1585 30280
all 30281
spec 30282 5 3726
spec 30272 1 30283
mp 895 30284 3726
* 231 1416
s 30286
= 7 30287
imp 30288 89
all 30289
imp 30290 89
* 1 30287
+ 30292 5
= 1469 30293
imp 30294 89
all 30295
imp 30296 89
imp 30297 89
imp 30291 30298
imp 30299 89
imp 30300 30263
imp 30256 30301
imp 28836 30139
imp 1585 30303
all 30304
spec 30305 5 3726
spec 30302 1 30306
mp 895 30307 3726
mp 28789 30308 3726
mp 29812 30285 30309
intro 30310
spec 28931 359 28932
spec 10016 359 10017
mp 1005 30313 3726
mp 19263 30312 30314
mp 30252 30315 3726
mp 895 30311 30316
mp 29715 3726 30317
intro 30318
* 6 902
s 30320
= 169 30321
imp 30322 89
all 30323
imp 30324 89
* 1 30321
+ 30326 17
= 127 30327
imp 30328 89
all 30329
imp 30330 89
imp 30331 89
imp 30325 30332
imp 30333 89
subst 331 5 359 3726 16443
* 1001 935
s 30336
= 7 30337
imp 30338 89
all 30339
imp 30340 89
* 1 30337
+ 30342 5
= 1416 30343
imp 30344 89
all 30345
imp 30346 89
imp 30347 89
imp 30341 30348
imp 30349 89
* 3167 902
s 30351
= 7 30352
imp 30353 89
all 30354
imp 30355 89
* 1 30352
+ 30357 5
= 127 30358
imp 30359 89
all 30360
imp 30361 89
imp 30362 89
imp 30356 30363
imp 30364 89
= 358 30337
imp 30366 89
all 30367
imp 30368 89
+ 30342 127
= 1416 30370
imp 30371 89
all 30372
imp 30373 89
imp 30374 89
imp 30369 30375
imp 30376 89
* 3167 1416
s 30378
= 1589 30379
imp 30380 89
all 30381
imp 30382 89
* 1 30379
+ 30384 359
= 1469 30385
imp 30386 89
all 30387
imp 30388 89
imp 30389 89
imp 30383 30390
imp 30391 89
= 7 30379
imp 30393 89
all 30394
imp 30395 89
+ 30384 5
= 1469 30397
imp 30398 89
all 30399
imp 30400 89
imp 30401 89
imp 30396 30402
imp 30403 89
imp 30404 6399
imp 30392 30405
* 1414 1469
s 30407
= 169 30408
imp 30409 89
all 30410
imp 30411 89
* 1 30408
+ 30413 17
= 1390 30414
imp 30415 89
all 30416
imp 30417 89
imp 30418 89
imp 30412 30419
imp 30420 89
= 7 30408
imp 30422 89
all 30423
imp 30424 89
+ 30413 5
= 1390 30426
imp 30427 89
all 30428
imp 30429 89
imp 30430 89
imp 30425 30431
imp 30432 89
imp 30433 104
imp 30421 30434
all 30435
* 231 1390
s 30437
= 169 30438
imp 30439 89
all 30440
imp 30441 89
* 1 30438
+ 30443 17
= 1648 30444
imp 30445 89
all 30446
imp 30447 89
imp 30448 89
imp 30442 30449
imp 30450 89
= 7 30438
imp 30452 89
all 30453
imp 30454 89
+ 30443 5
= 1648 30456
imp 30457 89
all 30458
imp 30459 89
imp 30460 89
imp 30455 30461
imp 30462 89
imp 30463 104
imp 30451 30464
all 30465
all 30466
= 2789 704
imp 30468 89
all 30469
imp 30470 89
imp 30471 89
imp 702 30472
imp 30473 89
= 2789 830
imp 30475 89
all 30476
imp 30477 89
imp 30478 89
imp 829 30479
imp 30480 89
imp 30481 104
imp 30474 30482
all 30483
all 30484
all 30485
spec 843 935 3726
spec 30486 902 30487
spec 30467 359 30488
spec 30436 112 30489
spec 30406 1 30490
mp 30377 30491 3726
mp 30350 30492 3726
subst 30365 112 1 30493 3726
intro 30494
* 6 1416
s 30496
= 169 30497
imp 30498 89
all 30499
imp 30500 89
* 1 30497
+ 30502 17
= 1469 30503
imp 30504 89
all 30505
imp 30506 89
imp 30507 89
imp 30501 30508
imp 30509 89
subst 2563 359 5 30335 12393
subst 30510 5 359 30511 3726
mp 30350 30495 30512
subst 30334 359 5 30335 30513
mp 29715 3726 30514
intro 30515
mp 30252 30319 30516
intro 30517
dne 30518
intro 30519
intro 30520
gen 30521
gen 30522
mp 30042 30251 30523
intro 30524
intro 30525
mp 30064 3726 3726
intro 30527
intro 30528
mp 30066 3726 30529
intro 30530
dne 30531
mp 30064 30526 30532
intro 30533
mp 30060 3726 3726
intro 30535
intro 30536
mp 30066 3726 30537
intro 30538
dne 30539
mp 30060 30534 30540
intro 30541
mp 30067 30542 3726
mp 30250 3726 30543
intro 30544
gen 30545
mp 30069 30243 30546
intro 30547
dne 30548
mp 30045 3726 30549
intro 30550
gen 30551
mp 30021 30038 30552
intro 30553
dne 30554
mp 30019 3726 30555
intro 30556
gen 30557
mp 29933 22756 30558
intro 30559
dne 30560
intro 30561
= 25 168
imp 30563 89
all 30564
imp 30565 89
imp 186 108
imp 30566 30567
spec 124 193 22446
spec 30568 17 30569
spec 102 1 3726
mp 102 30570 30571
mp 253 30572 3726
mp 552 30562 30573
intro 30574
intro 30575
gen 30576
mp 29957 30008 30577
mp 29936 29944 30578
intro 30579
intro 30580
intro 30581
gen 30582
gen 30583
gen 30584
gen 30585
mp 877 29927 30586
intro 30587
+ 712 5
= 30589 359
imp 30590 89
all 30591
imp 30592 89
imp 30593 89
imp 829 30594
imp 30595 89
+ 712 17
= 30597 359
imp 30598 89
all 30599
imp 30600 89
imp 30601 89
imp 702 30602
imp 30603 89
= 380 30047
imp 30605 89
all 30606
imp 30607 89
* 30047 1
+ 30609 112
= 30610 750
imp 30611 89
all 30612
imp 30613 89
imp 30614 89
imp 30608 30615
imp 30616 89
= 7 30047
imp 30618 89
all 30619
imp 30620 89
+ 30609 5
= 30622 750
imp 30623 89
all 30624
imp 30625 89
imp 30626 89
imp 30621 30627
imp 30628 89
imp 30629 402
imp 30617 30630
* 30078 1
+ 30632 17
= 30633 757
imp 30634 89
all 30635
imp 30636 89
imp 30637 89
imp 30082 30638
imp 30639 89
= 7 30078
imp 30641 89
all 30642
imp 30643 89
+ 30632 5
= 30645 757
imp 30646 89
all 30647
imp 30648 89
imp 30649 89
imp 30644 30650
imp 30651 89
imp 30652 104
imp 30640 30653
all 30654
= 800 902
imp 30656 89
all 30657
imp 30658 89
imp 30659 89
imp 799 30660
imp 30661 89
= 237 902
imp 30663 89
all 30664
imp 30665 89
imp 30666 89
imp 235 30667
imp 30668 89
imp 30669 104
imp 30662 30670
all 30671
all 30672
spec 819 127 3726
spec 30673 471 30674
spec 30655 5 30675
spec 30631 1 30676
+ 30052 5
= 750 30678
imp 30679 89
all 30680
imp 30681 89
imp 30682 89
imp 30621 30683
imp 30684 89
imp 30685 30629
* 752 1
+ 30687 5
= 30688 757
imp 30689 89
all 30690
imp 30691 89
imp 30692 89
imp 756 30693
imp 30694 89
imp 766 30695
all 30696
= 902 478
imp 30698 89
all 30699
imp 30700 89
imp 30701 89
imp 476 30702
imp 30703 89
= 572 902
imp 30705 89
all 30706
imp 30707 89
imp 30708 89
imp 476 30709
imp 30710 89
imp 30704 30711
all 30712
all 30713
spec 824 127 3726
spec 30714 112 30715
spec 30697 17 30716
spec 30686 5 30717
mp 711 30718 3726
mp 30604 30677 30719
spec 30686 1 30717
mp 837 30721 3726
mp 30596 30720 30722
intro 30723
intro 30724
gen 30725
gen 30726
gen 30727
gen 30728
gen 30729
mp 844 30588 30730
intro 30731
mp 476 3726 3726
intro 30733
intro 30734
mp 484 3726 30735
intro 30736
dne 30737
mp 476 3726 30738
mp 482 3726 3726
intro 30740
intro 30741
mp 484 3726 30742
intro 30743
dne 30744
spec 30599 1 3726
* 670 5
+ 30747 17
= 30748 1
subst 2566 127 478 3726 19310
= 30748 42
= 712 703
spec 66 472 3726
spec 30752 1 30753
refl 572
law 30755
subst 30751 571 477 30754 30756
subst 30749 478 127 30750 30757
mp 573 30746 30758
intro 30759
mp 30601 3726 30760
intro 30761
gen 30762
mp 481 30745 30763
intro 30764
dne 30765
mp 576 30739 30766
intro 30767
intro 30768
gen 30769
gen 30770
gen 30771
gen 30772
mp 825 30732 30773
intro 30774
imp 370 89
all 30776
+ 365 17
= 366 30778
= 12730 3756
imp 30780 16892
= 26873 13
imp 30782 28011
all 30783
spec 46 112 3726
spec 30784 17 30785
spec 30781 365 30786
+ 27387 127
= 30788 1
* 360 1
+ 30790 112
+ 27387 112
= 30791 30792
spec 18761 1 18762
= 380 360
imp 30795 89
all 30796
imp 30797 89
= 358 1001
imp 30799 89
all 30800
imp 30801 89
+ 1182 112
= 30803 750
+ 30790 127
= 30805 750
imp 30806 204
imp 30804 30807
imp 30802 30808
= 1589 3167
imp 30810 89
all 30811
imp 30812 89
+ 1590 127
= 30814 757
* 1001 1
+ 30816 359
= 30817 757
imp 30818 204
imp 30815 30819
imp 30813 30820
all 30821
= 1477 1414
imp 30823 89
all 30824
imp 30825 89
+ 17925 359
= 30827 902
* 3167 1
+ 30829 17
= 30830 902
imp 30831 204
imp 30828 30832
imp 30826 30833
all 30834
all 30835
= 358 1478
imp 30837 89
all 30838
imp 30839 89
+ 18587 112
= 30841 935
* 1414 1
+ 30843 17
= 30844 935
imp 30845 204
imp 30842 30846
imp 30840 30847
all 30848
all 30849
all 30850
= 366 1416
= 369 1416
imp 30853 204
imp 30852 30854
imp 364 30855
all 30856
all 30857
all 30858
all 30859
spec 378 359 3726
spec 30860 127 30861
spec 30851 17 30862
spec 30836 112 30863
spec 30822 1 30864
spec 30809 5 30865
mp 30798 30866 3726
mp 370 30867 3726
mp 367 30868 3726
mp 108 30794 30869
= 1589 1001
imp 30871 89
all 30872
imp 30873 89
= 30788 750
= 30791 750
imp 30876 552
imp 30875 30877
imp 30874 30878
= 1477 3167
imp 30880 89
all 30881
imp 30882 89
+ 1590 359
= 30884 757
+ 30816 127
= 30886 757
imp 30887 204
imp 30885 30888
imp 30883 30889
all 30890
= 6131 1414
imp 30892 89
all 30893
imp 30894 89
+ 17925 750
= 30896 902
imp 30897 30832
imp 30895 30898
all 30899
all 30900
spec 30851 112 30862
spec 30901 17 30902
spec 30891 5 30903
spec 30879 1 30904
mp 364 30905 3726
mp 367 30906 3726
mp 370 30907 3726
mp 204 30870 30908
subst 331 5 1 30909 16443
subst 1748 1 5 30910 4070
refl 30778
law 30912
subst 30793 5 1 30911 30913
= 1 30803
refl 369
law 30916
subst 30915 369 359 3726 30917
subst 4893 369 30778 30914 30918
subst 30789 359 30778 30919 3726
mp 30779 30787 30920
mp 16872 3726 30921
intro 30922
gen 30923
mp 30777 3726 30924
intro 30925
dne 30926
mp 37 3726 30927
intro 30928
gen 30929
mp 803 3726 30930
intro 30931
dne 30932
intro 30933
mp 811 3726 3726
intro 30935
intro 30936
mp 813 3726 30937
intro 30938
dne 30939
mp 811 30934 30940
intro 30941
mp 235 3726 3726
intro 30943
intro 30944
mp 813 3726 30945
intro 30946
dne 30947
mp 235 30942 30948
intro 30949
mp 814 30950 3726
intro 30951
mp 804 3726 3726
intro 30953
intro 30954
mp 806 3726 30955
intro 30956
dne 30957
mp 804 30952 30958
intro 30959
mp 799 3726 3726
intro 30961
intro 30962
mp 806 3726 30963
intro 30964
dne 30965
mp 799 30960 30966
intro 30967
mp 807 30968 3726
intro 30969
intro 30970
gen 30971
gen 30972
gen 30973
gen 30974
mp 820 30775 30975
intro 30976
+ 5 477
= 30978 127
spec 19451 477 3726
* 5 670
+ 17 30981
= 30982 1
spec 20395 477 20396
subst 30983 478 127 30750 30984
mp 30979 30980 30985
intro 30986
mp 19453 3726 30987
intro 30988
gen 30989
mp 481 30745 30990
intro 30991
dne 30992
intro 30993
gen 30994
gen 30995
gen 30996
gen 30997
mp 795 30977 30998
intro 30999
* 6 359
s 31001
* 31002 1
* 30047 17
s 31004
= 31003 31005
imp 31006 89
all 31007
imp 31008 89
imp 278 31009
all 31010
imp 31011 89
all 31012
imp 204 618
imp 223 31014
all 31015
* 6 750
s 31017
* 31018 1
* 28711 17
s 31020
= 31019 31021
imp 31022 89
all 31023
imp 31024 89
imp 253 31025
all 31026
imp 31027 89
all 31028
imp 31029 89
imp 31016 31030
imp 610 31031
spec 684 17 3726
spec 31032 5 31033
mp 274 31034 3726
mp 738 31035 3726
+ 30052 112
= 5 31037
imp 31038 89
all 31039
imp 31040 89
imp 31041 89
imp 30608 31042
imp 31043 89
imp 911 29715
imp 895 31045
all 31046
all 31047
imp 31048 89
imp 31044 31049
imp 31050 89
imp 31051 89
all 31052
imp 31053 89
s 30747
* 669 359
+ 31056 17
* 31055 31057
+ 359 31058
= 31059 704
imp 31060 89
all 31061
imp 31062 89
imp 31063 89
imp 702 31064
imp 31065 89
* 30078 112
s 31067
* 30077 757
+ 31069 127
* 31068 31070
+ 757 31071
= 31072 759
imp 31073 89
all 31074
imp 31075 89
imp 31076 89
imp 756 31077
imp 31078 89
imp 766 31079
imp 749 31080
all 31081
all 31082
imp 31083 89
imp 31066 31084
imp 31085 89
s 571
* 471 127
+ 31088 5
* 31087 31089
+ 127 31090
spec 31052 31091 3726
= 25 669
imp 31093 89
all 31094
imp 31095 89
imp 121 10015
spec 175 5 3726
spec 31097 471 31098
= 128 669
imp 31100 89
all 31101
imp 31102 89
= 25 127
imp 31104 89
all 31105
imp 31106 89
imp 12965 121
imp 19192 31108
spec 19823 112 19824
spec 31109 471 31110
mp 31107 31111 3726
= 15361 669
imp 31113 89
all 31114
imp 31115 89
= 128 15360
imp 31117 89
all 31118
imp 31119 89
= 2244 15436
imp 31121 89
all 31122
imp 31123 89
= 15437 5
imp 31125 89
all 31126
imp 31127 89
imp 31128 12965
imp 31124 31129
= 7407 17
imp 31131 89
all 31132
imp 31133 89
imp 108 19243
imp 31134 31135
all 31136
spec 125 112 3726
spec 31137 3784 31138
spec 31130 471 31139
= 112 3784
imp 6399 12965
spec 110 112 3726
spec 31142 3784 31143
= 1 15360
refl 3784
law 31146
subst 31145 3784 112 17050 31147
mp 31141 31144 31148
mp 31120 31140 31149
= 219 357
imp 31151 89
all 31152
imp 31153 89
= 15437 365
imp 31155 89
all 31156
imp 31157 89
imp 12965 31158
imp 31154 31159
= 219 360
imp 31161 89
all 31162
imp 31163 89
= 14168 1182
imp 31165 89
all 31166
imp 31167 89
imp 108 31168
imp 31164 31169
all 31170
= 14168 148
imp 31172 89
all 31173
imp 31174 89
imp 108 31175
imp 274 31176
all 31177
all 31178
spec 157 51 3726
spec 31179 168 31180
spec 31171 112 31181
spec 31160 112 31182
spec 229 17 3726
mp 22053 31183 31184
mp 17089 31185 17122
mp 31116 31150 31186
mp 31103 31112 31187
mp 31096 31099 31188
mp 702 3726 31189
* 1 31089
+ 31191 127
* 31192 472
+ 31193 5
= 31091 31194
spec 31061 31192 3726
s 712
* 31197 31057
+ 359 31198
* 1 31057
+ 31200 359
* 31201 670
+ 31202 17
= 31199 31203
s 30609
* 30046 750
+ 31206 5
* 31205 31207
+ 750 31208
* 1 31207
+ 31210 750
* 31211 30047
+ 31212 5
= 31209 31213
all 31214
s 30632
* 30077 17
+ 31217 5
* 31216 31218
+ 17 31219
* 1 31218
+ 31221 17
* 31222 30078
+ 31223 5
= 31220 31224
all 31225
all 31226
spec 697 471 3726
spec 31227 127 31228
spec 31215 5 31229
spec 31204 1 31230
mp 31195 31196 31231
intro 31232
mp 31063 31190 31233
intro 31234
mp 31066 3726 31235
= 30687 31071
imp 31237 89
all 31238
imp 31239 89
* 29262 1
= 31241 5
imp 31242 89
all 31243
imp 31244 89
+ 902 5
= 31246 29299
imp 31247 89
all 31248
imp 31249 89
imp 31250 89
imp 29298 31251
imp 31252 89
imp 31245 31253
imp 29306 31254
+ 31206 112
* 31005 31256
= 169 29308
imp 31258 89
all 31259
imp 31260 89
+ 29313 17
= 935 31262
imp 31263 89
all 31264
imp 31265 89
imp 31266 89
imp 31261 31267
imp 31268 89
* 29308 1
= 31270 5
imp 31271 89
all 31272
imp 31273 89
+ 935 5
= 31275 31262
imp 31276 89
all 31277
imp 31278 89
imp 31279 89
imp 31261 31280
imp 31281 89
imp 31274 31282
imp 31269 31283
all 31284
= 169 29820
imp 31286 89
all 31287
imp 31288 89
+ 29825 17
= 1416 31290
imp 31291 89
all 31292
imp 31293 89
imp 31294 89
imp 31289 31295
imp 31296 89
* 29820 1
= 31298 5
imp 31299 89
all 31300
imp 31301 89
+ 1416 5
= 31303 31290
imp 31304 89
all 31305
imp 31306 89
imp 31307 89
imp 31289 31308
imp 31309 89
imp 31302 31310
imp 31297 31311
all 31312
all 31313
= 1469 704
imp 31315 89
all 31316
imp 31317 89
imp 31318 89
imp 702 31319
imp 31320 89
+ 1469 5
= 31322 704
imp 31323 89
all 31324
imp 31325 89
imp 31326 89
imp 702 31327
imp 31328 89
imp 716 31329
imp 31321 31330
all 31331
all 31332
all 31333
spec 730 750 3726
spec 31334 359 31335
spec 31314 5 31336
spec 31285 1 31337
spec 31255 31257 31338
mp 766 31339 3726
= 30687 31068
imp 31341 89
all 31342
imp 31343 89
* 1001 757
s 31345
* 31346 127
s 31347
= 31241 31348
imp 31349 89
all 31350
imp 31351 89
* 31348 5
= 31241 31353
imp 31354 89
all 31355
imp 31356 89
imp 31352 31357
= 31270 17
imp 31359 89
all 31360
imp 31361 89
= 31270 69
imp 31363 89
all 31364
imp 31365 89
imp 31362 31366
all 31367
spec 540 31002 3726
spec 31368 31005 31369
spec 31358 31256 31370
* 6 757
s 31372
* 31373 1
= 31374 31348
imp 31375 89
all 31376
imp 31377 89
imp 18030 31378
spec 31379 5 3726
mp 749 31380 3726
mp 31344 31371 31381
mp 31240 31340 31382
intro 31383
intro 31384
gen 31385
gen 31386
mp 31083 31236 31387
intro 31388
mp 31086 31092 31389
intro 31390
mp 31054 3726 31391
intro 31392
gen 31393
mp 31013 31036 31394
intro 31395
dne 31396
intro 31397
intro 31398
intro 31399
gen 31400
gen 31401
gen 31402
gen 31403
mp 790 31000 31404
intro 31405
mp 702 3726 3726
intro 31407
intro 31408
mp 710 3726 31409
intro 31410
dne 31411
mp 702 3726 31412
mp 708 3726 3726
intro 31414
intro 31415
mp 710 3726 31416
intro 31417
dne 31418
+ 750 17
= 31420 31037
imp 31421 89
all 31422
imp 31423 89
= 30609 17
imp 31425 89
all 31426
+ 757 112
+ 30083 127
= 31428 31429
imp 31430 89
all 31431
imp 31432 89
* 8 30047
+ 31434 112
= 31420 31435
spec 31431 8 3726
* 18 30078
+ 31438 127
= 3756 31439
* 5 30047
+ 31441 112
subst 2560 750 31442 3726 24091
* 17 30078
+ 31444 127
+ 31445 1
= 31446 31439
* 30078 5
= 1 31448
refl 30609
law 31450
subst 31449 30609 17 3726 31451
subst 311 17 30609 31452 16415
+ 31445 31448
= 31454 1
* 1 26228
* 5 26228
+ 486 112
+ 31457 31458
+ 5 31459
+ 20719 31460
+ 31456 31461
+ 1 31462
= 1 31439
= 31439 1
+ 31457 486
+ 5 31466
+ 20719 31467
+ 31456 31468
+ 1 31469
+ 31470 112
* 5 26235
* 17 26235
+ 31473 27277
+ 17 31474
+ 1088 31475
+ 31472 31476
+ 5 31477
+ 31478 127
= 31479 1
+ 31469 112
+ 1 31481
+ 31477 127
+ 5 31483
= 31484 8
= 31483 1
+ 31468 112
+ 31456 31487
+ 31476 127
+ 31472 31489
+ 31472 1
= 31490 31491
= 31489 1
+ 31467 112
+ 20719 31494
+ 31475 127
+ 1088 31496
= 31497 11382
= 31496 1
+ 31466 112
+ 5 31500
+ 31474 127
+ 17 31502
= 31503 25
+ 31474 1
+ 27277 1
+ 31473 31506
= 31505 31507
* 112 26359
+ 31509 5
+ 31510 1
+ 31509 8
= 31511 31512
all 31513
spec 23 31457 3726
spec 31514 486 31515
spec 31508 112 31516
refl 31501
law 31518
subst 31504 31500 31459 31517 31519
+ 31475 1
+ 17 31505
= 31521 31522
+ 112 8
= 159 31524
all 31525
spec 23 5 3726
spec 31526 31466 31527
spec 31523 112 31528
subst 31499 31501 31460 31520 31529
refl 31495
law 31531
subst 31498 31494 31460 31530 31532
+ 31476 1
+ 1088 31521
= 31534 31535
spec 25978 31467 25979
spec 31536 112 31537
subst 31493 31495 31461 31533 31538
refl 31488
law 31540
subst 31492 31487 31461 31539 31541
+ 31477 1
+ 31472 31534
= 31543 31544
* 17 26359
+ 31546 5
+ 31547 1
+ 31546 8
= 31548 31549
all 31550
spec 23 31456 3726
spec 31551 31468 31552
spec 31545 112 31553
subst 31486 31488 31462 31542 31554
refl 31482
law 31556
subst 31485 31481 31462 31555 31557
+ 31478 1
+ 5 31543
= 31559 31560
spec 22 31469 12721
spec 31561 112 31562
subst 31480 31482 31463 31558 31563
= 31439 12730
= 31438 1
+ 26228 359
+ 51 31567
* 13 31568
+ 5 17
+ 26235 750
+ 51 31571
* 31570 31572
= 31573 1
+ 31456 20719
+ 1 31575
+ 31576 31467
+ 31472 1088
+ 5 31578
+ 31579 31475
= 31580 1
+ 31575 31467
+ 1 31582
+ 31578 31475
+ 5 31584
= 31585 8
+ 31578 1
+ 31472 11382
= 31587 31588
spec 31551 20719 31552
spec 31589 31467 31590
refl 31583
law 31592
subst 31586 31582 31469 31591 31593
+ 31579 1
+ 5 31587
= 31595 31596
spec 22 31575 12721
spec 31597 31467 31598
subst 31581 31583 31470 31594 31599
* 1 31568
* 5 31568
+ 31601 31602
* 5 31572
* 17 31572
+ 31604 31605
= 31606 1
+ 31576 31602
+ 31579 31605
= 31609 31595
= 31605 1
* 5 51
* 5 31567
+ 31612 31613
* 17 31571
+ 12250 31615
= 31616 1
+ 5 31613
+ 17 31615
= 31619 25
+ 26235 1
* 17 31621
+ 31473 70
= 31622 31623
* 112 8
+ 148 313
= 31625 31626
all 31627
spec 74 5 3726
spec 31628 26228 31629
spec 31624 359 31630
refl 31618
law 31632
subst 31620 31613 31466 31631 31633
+ 1 31615
= 31616 31635
refl 31614
law 31637
subst 31636 31612 5 26621 31638
subst 31617 31618 31467 31634 31639
* 17 219
+ 12250 70
= 31641 31642
spec 31628 51 31629
spec 31643 31567 31644
subst 31611 31614 31467 31640 31645
refl 31608
law 31647
subst 31610 31602 31467 31646 31648
+ 1 31605
= 31606 31650
= 31604 1
* 1 31567
+ 52 31653
* 5 31571
+ 31612 31655
= 31656 1
+ 1 31653
+ 5 31655
= 31659 8
* 5 31621
+ 31472 59
= 31661 31662
spec 74 1 3726
spec 73 26228 31664
spec 31663 359 31665
refl 31658
law 31667
subst 31660 31653 31575 31666 31668
+ 1 31655
= 31656 31670
spec 53 1 3726
refl 31654
law 31673
subst 31671 52 1 31672 31674
subst 31657 31658 31576 31669 31675
* 5 219
+ 31612 59
= 31677 31678
spec 73 51 31664
spec 31679 31567 31680
subst 31652 31654 31576 31676 31681
refl 31603
law 31683
subst 31651 31601 31576 31682 31684
subst 31607 31608 31577 31649 31685
* 31570 1
+ 59 70
= 31687 31688
spec 80 1 3726
spec 79 5 31690
spec 31689 31568 31691
subst 31574 31603 31577 31686 31692
subst 31574 31577 31470 31600 31693
* 13 30047
* 31570 30078
= 31696 31687
= 30078 1
+ 31567 51
+ 31571 51
= 31700 1
+ 51 359
+ 26228 31702
+ 26235 219
+ 51 31621
= 31704 31705
+ 26359 8
+ 26359 1
+ 5 31708
= 31707 31709
all 31710
spec 34 26228 3726
spec 31711 51 31712
spec 31706 359 31713
+ 26228 26918
+ 750 51
+ 26235 31716
= 31717 31621
spec 26122 51 26123
refl 31715
law 31720
subst 31718 26918 31702 31719 31721
+ 31571 1
+ 26235 7407
= 31723 31724
+ 26359 5
+ 31726 1
= 31727 31707
all 31728
spec 23 26228 3726
spec 31729 359 31730
spec 31725 51 31731
subst 31701 31715 31703 31722 31732
subst 31701 31703 31568 31714 31733
s 31567
= 1 31700
+ 31567 0
s 31737
+ 31571 0
s 31739
= 31740 193
add0 31567
law 31742
refl 31738
law 31744
subst 31741 31737 31567 31743 31745
addS 31567 0
law 31747
subst 31701 31738 31735 31746 31748
refl 31699
law 31750
subst 31736 31699 31735 31749 31751
= 30078 193
= 30077 1
* 12698 359
* 31702 750
= 31756 1
+ 359 26228
spec 26122 26228 26123
+ 15436 26228
+ 11057 26235
+ 1 26235
= 31761 31762
refl 31760
law 31764
subst 31763 15436 359 17772 31765
* 31702 1
+ 55 21152
= 31767 31768
spec 3807 127 3808
spec 31769 359 31770
subst 31757 31760 31758 31766 31771
subst 31757 31758 31567 31759 31772
= 30077 25952
= 360 1
= 1 26918
= 26918 1
= 26546 193
refl 12740
law 31779
subst 31778 12739 127 17807 31780
addS 127 0
law 31782
subst 31777 12740 357 31781 31783
refl 12734
law 31785
subst 31776 12734 357 31784 31786
subst 31775 12734 12698 26921 31787
refl 30046
law 31789
subst 31774 357 12698 31788 31790
subst 31754 31755 31567 31773 31791
refl 30047
law 31793
subst 31753 30046 31567 31792 31794
subst 31698 31735 31699 31752 31795
subst 31698 31699 31568 31734 31796
refl 31695
law 31798
subst 31697 30047 31568 31797 31799
= 31438 30083
spec 20395 1 20396
refl 31434
law 31803
subst 31801 8 13 31802 31804
subst 31566 31695 31569 31800 31805
subst 31566 31569 31470 31694 31806
refl 31435
law 31808
subst 31565 31434 31470 31807 31809
subst 31465 31471 31463 31564 31810
subst 31464 31435 31463 31811 31809
+ 31460 31576
+ 27277 127
+ 31473 31814
+ 17 31815
+ 31816 31579
= 31817 1
+ 20719 31459
+ 31456 31819
+ 1 31820
+ 5 31821
+ 1088 31815
+ 31472 31823
+ 5 31824
+ 17 31825
= 31826 1
+ 5 31820
+ 1 31828
+ 17 31824
+ 5 31830
= 31831 8
= 31830 1
+ 5 31819
+ 31456 31834
+ 17 31823
+ 31472 31836
= 31837 31491
+ 17 11382
= 31839 25973
+ 5 113
= 31524 31841
all 31842
spec 34 5 3726
spec 31843 20719 31844
spec 31840 31459 31845
refl 31835
law 31847
subst 31838 31834 31461 31846 31848
+ 17 31491
+ 31472 25
= 31850 31851
spec 31843 31456 31844
spec 31852 31819 31853
subst 31833 31835 31462 31849 31854
refl 31829
law 31856
subst 31832 31828 31462 31855 31857
spec 31843 1 31844
spec 32 31820 31859
subst 31827 31829 31463 31858 31860
+ 31459 31576
+ 5 31862
+ 31815 31579
+ 17 31864
= 31865 25
= 31864 1
+ 20719 31458
+ 31456 31868
+ 1 31869
+ 31457 31870
+ 1088 31814
+ 31472 31872
+ 5 31873
+ 31473 31874
= 31875 1
+ 31457 31869
+ 1 31877
+ 31473 31873
+ 5 31879
= 31880 8
= 31879 1
+ 31457 31868
+ 31456 31883
+ 31473 31872
+ 31472 31885
= 31886 31491
+ 31473 11382
+ 31473 1
+ 1088 31889
= 31888 31890
+ 31509 1
+ 5 31892
= 31512 31893
all 31894
spec 34 31457 3726
spec 31895 20719 31896
spec 31891 31458 31897
refl 31884
law 31899
subst 31887 31883 31819 31898 31900
+ 31473 31491
+ 31472 31889
= 31902 31903
spec 31895 31456 31896
spec 31904 31868 31905
subst 31882 31884 31820 31901 31906
refl 31878
law 31908
subst 31881 31877 31820 31907 31909
+ 31473 8
+ 5 31889
= 31911 31912
spec 31895 1 31896
spec 31913 31869 31914
subst 31876 31878 31821 31910 31915
+ 31458 31576
+ 31457 31917
+ 31814 31579
+ 31473 31919
= 31920 31889
= 31919 1
+ 20719 112
+ 31456 31923
+ 1 31924
+ 486 31925
+ 1088 127
+ 31472 31927
+ 5 31928
+ 27277 31929
= 31930 1
+ 486 31924
+ 1 31932
+ 27277 31928
+ 5 31934
= 31935 8
= 31934 1
+ 486 31923
+ 31456 31938
+ 27277 31927
+ 31472 31940
= 31941 31491
+ 27277 11382
+ 1088 31506
= 31943 31944
+ 13752 8
+ 13752 1
+ 5 31947
= 31946 31948
all 31949
spec 34 486 3726
spec 31950 20719 31951
spec 31945 112 31952
refl 31939
law 31954
subst 31942 31938 31868 31953 31955
+ 27277 31491
+ 31472 31506
= 31957 31958
spec 31950 31456 31951
spec 31959 31923 31960
subst 31937 31939 31869 31956 31961
refl 31933
law 31963
subst 31936 31932 31869 31962 31964
+ 27277 8
+ 5 31506
= 31966 31967
spec 31950 1 31951
spec 31968 31924 31969
subst 31931 31933 31870 31965 31970
+ 112 31576
+ 486 31972
+ 127 31579
+ 27277 31974
= 31975 31506
= 31974 1
+ 112 31575
+ 1 31978
+ 127 31578
+ 5 31980
= 31981 8
= 31980 1
+ 112 20719
+ 31456 31984
+ 127 1088
+ 31472 31986
= 31987 31491
spec 12731 20719 12732
refl 31985
law 31990
subst 31988 31984 31923 31989 31991
+ 127 31491
+ 31472 128
= 31993 31994
+ 359 8
+ 5 2244
= 31996 31997
all 31998
spec 34 112 3726
spec 31999 31456 32000
spec 31995 20719 32001
subst 31983 31985 31924 31992 32002
refl 31979
law 32004
subst 31982 31978 31924 32003 32005
spec 31999 1 32000
spec 3746 31575 32007
subst 31977 31979 31925 32006 32008
refl 31973
law 32010
subst 31976 31972 31925 32009 32011
+ 31814 1
+ 27277 128
= 32013 32014
+ 13752 5
+ 32016 1
= 32017 31946
all 32018
spec 23 486 3726
spec 32019 112 32020
spec 32015 31576 32021
subst 31922 31973 31926 32012 32022
subst 31922 31926 31870 31971 32023
refl 31918
law 32025
subst 31921 31917 31870 32024 32026
+ 31815 1
+ 31473 32013
= 32028 32029
spec 31514 31458 31515
spec 32030 31576 32031
subst 31867 31918 31871 32027 32032
subst 31867 31871 31821 31916 32033
refl 31863
law 32035
subst 31866 31862 31821 32034 32036
+ 31816 1
+ 17 32028
= 32038 32039
spec 31526 31459 31527
spec 32040 31576 32041
subst 31818 31863 31822 32037 32042
subst 31818 31822 31463 31861 32043
+ 31460 30609
+ 31816 31448
= 32046 32038
= 31448 1
* 31568 1
* 31572 5
= 32050 1
* 31567 1
+ 55 32052
* 31571 5
+ 452 32054
= 32055 1
+ 1 32052
+ 5 32054
= 32058 8
= 32054 1
* 26228 1
+ 32061 21152
* 26235 5
+ 32063 25469
= 32064 1
+ 31456 21152
+ 31472 25469
= 32067 31491
refl 32066
law 32069
subst 32068 21152 20719 25955 32070
= 32064 26134
= 32063 1
* 127 20719
* 359 1088
= 32075 1
* 25632 359
* 486 1
* 5 21152
= 32078 32079
spec 85 127 26805
spec 32080 359 32081
* 12272 359
* 19124 750
= 32084 25952
spec 26340 1 26341
refl 32083
law 32087
subst 32085 12272 25632 32086 32088
= 1 32084
spec 26404 1 26405
spec 26818 359 32091
subst 32090 32083 32074 32092 32088
subst 32076 32083 32077 32089 32093
subst 32076 32077 31456 32082 32094
* 127 21152
* 359 25469
= 32097 21152
refl 32096
law 32099
subst 32098 21152 20719 25955 32100
spec 26419 1 26420
subst 32073 32096 32074 32101 32102
subst 32073 32074 31456 32095 32103
refl 32062
law 32105
subst 32072 32061 31456 32104 32106
subst 32065 32066 31575 32071 32107
* 31571 1
+ 26417 25951
= 32109 32110
* 31726 1
* 26359 1
+ 32113 59
= 32112 32114
all 32115
spec 80 26228 3726
spec 32116 359 32117
spec 32111 1 32118
subst 32060 32062 31575 32108 32119
refl 32057
law 32121
subst 32059 32052 31575 32120 32122
+ 1 32054
= 32055 32124
refl 32053
law 32126
subst 32125 55 1 12767 32127
subst 32056 32057 31576 32123 32128
* 31572 1
+ 55 32109
= 32130 32131
spec 3807 31567 3808
spec 32132 1 32133
subst 32051 32053 31576 32129 32134
= 31448 64
subst 32136 30047 31568 31797 31451
subst 32048 32049 31576 32135 32137
refl 32045
law 32139
subst 32047 30609 31576 32138 32140
+ 1 31448
= 31454 32142
= 31445 1
= 31445 12730
= 31444 1
= 31444 70
refl 31441
law 32148
subst 32147 30047 31568 31797 32149
subst 32146 31602 31467 31646 32150
refl 31442
law 32152
subst 32145 31441 31467 32151 32153
subst 32144 31494 31460 31530 32154
+ 31442 30609
refl 32156
law 32157
subst 32143 31442 31460 32155 32158
subst 31455 32045 31813 32141 32159
subst 31455 31813 31463 32044 32160
subst 31455 31463 31435 31812 32161
subst 31447 30609 17 31453 32162
subst 31440 31442 750 31443 32163
mp 31436 31437 32164
intro 32165
mp 31433 3726 32166
intro 32167
gen 32168
mp 31427 3726 32169
intro 32170
dne 32171
mp 31424 3726 32172
intro 32173
gen 32174
mp 707 31419 32175
intro 32176
dne 32177
mp 721 31413 32178
intro 32179
intro 32180
intro 32181
gen 32182
gen 32183
gen 32184
gen 32185
gen 32186
mp 731 31406 32187
intro 32188
* 878 386
+ 112 32190
= 32191 1
* 1 1921
* 1 13257
* 112 112
* 17 32195
* 1 32196
+ 17 13257
+ 5 32198
+ 32197 32199
+ 32194 32200
+ 32193 32201
+ 64 32202
* 5 386
+ 32204 112
* 32205 357
+ 32206 17
= 1 32207
= 32207 1
+ 32197 32198
+ 32194 32210
+ 32193 32211
+ 64 32212
+ 32213 5
* 5 26261
* 5 13278
* 127 127
* 112 32217
* 5 32218
+ 112 13278
+ 32219 32220
+ 32216 32221
+ 32215 32222
+ 2139 32223
+ 32224 17
= 32225 1
+ 32212 5
+ 64 32227
+ 32223 17
+ 2139 32229
= 32230 13384
= 32229 1
+ 32211 5
+ 32193 32233
+ 32222 17
+ 32215 32235
+ 32215 1
= 32236 32237
= 32235 1
+ 32210 5
+ 32194 32240
+ 32221 17
+ 32216 32242
+ 32216 1
= 32243 32244
= 32242 1
+ 32198 5
+ 32197 32247
+ 32220 17
+ 32219 32249
+ 32219 1
= 32250 32251
= 32249 1
+ 17 13309
+ 112 25
+ 17 113
= 32255 32256
spec 3747 5 3748
spec 32257 13257 32258
+ 13257 5
+ 17 32260
+ 13278 17
+ 112 32262
= 32263 113
+ 1 13278
= 13323 32265
spec 15 13257 3726
spec 32266 5 32267
refl 32261
law 32269
subst 32264 32260 13309 32268 32270
+ 32220 1
+ 112 13323
= 32272 32273
spec 3769 13257 3770
spec 32274 5 32275
subst 32253 32261 32254 32271 32276
subst 32253 32254 32199 32259 32277
refl 32248
law 32279
subst 32252 32247 32199 32278 32280
+ 32221 1
+ 32219 32272
= 32282 32283
* 359 359
* 127 32285
* 17 32286
+ 32287 5
+ 32288 1
+ 32287 8
= 32289 32290
all 32291
spec 23 32197 3726
spec 32292 32198 32293
spec 32284 5 32294
subst 32246 32248 32200 32281 32295
refl 32241
law 32297
subst 32245 32240 32200 32296 32298
+ 32222 1
+ 32216 32282
= 32300 32301
+ 26240 1
+ 26229 8
= 32303 32304
all 32305
spec 23 32194 3726
spec 32306 32210 32307
spec 32302 5 32308
subst 32239 32241 32201 32299 32309
refl 32234
law 32311
subst 32238 32233 32201 32310 32312
+ 32223 1
+ 32215 32300
= 32314 32315
* 17 1009
+ 32317 5
+ 32318 1
+ 32317 8
= 32319 32320
all 32321
spec 23 32193 3726
spec 32322 32211 32323
spec 32316 5 32324
subst 32232 32234 32202 32313 32325
refl 32228
law 32327
subst 32231 32227 32202 32326 32328
+ 32224 1
+ 2139 32314
= 32330 32331
+ 32260 1
= 32333 13320
all 32334
spec 23 64 3726
spec 32335 32212 32336
spec 32332 5 32337
subst 32226 32228 32203 32329 32338
= 32207 42
= 32206 1
+ 32194 17
+ 64 32342
* 32343 12695
+ 32216 112
+ 2139 32345
* 32346 12698
= 32347 1
+ 64 32193
+ 32349 32211
+ 2139 32215
+ 32351 1
+ 2139 32237
= 32352 32353
spec 32335 32193 32336
spec 32354 32211 32355
* 64 12695
* 32342 12695
+ 32357 32358
* 2139 12698
* 32345 12698
+ 32360 32361
= 32362 1
+ 32349 32358
+ 32351 32361
= 32365 32352
= 32361 1
+ 32194 32197
+ 32368 32198
+ 32216 32219
+ 32370 1
+ 32216 32251
= 32371 32372
spec 32306 32197 32307
spec 32373 32198 32374
* 32194 12695
* 17 12695
+ 32376 32377
* 32216 12698
* 112 12698
+ 32379 32380
= 32381 1
+ 32368 32377
+ 32370 32380
= 32384 32371
= 32380 1
+ 12250 13257
+ 12252 13278
= 32388 32265
refl 32387
law 32390
subst 32389 12250 17 12258 32391
spec 12270 112 12277
subst 32386 32387 32198 32392 32393
refl 32383
law 32395
subst 32385 32377 32198 32394 32396
+ 1 32380
= 32381 32398
= 32379 1
* 32194 51
* 32194 112
+ 32401 32402
* 32216 51
* 32216 127
+ 32404 32405
= 32406 1
+ 32194 32402
+ 32216 32405
= 32409 32244
= 32405 1
* 13257 112
* 1 32412
* 13278 127
* 5 32414
= 32415 59
* 13278 1
* 112 12272
= 32417 32418
spec 26290 112 26291
spec 32419 112 32420
refl 32413
law 32422
subst 32416 32412 32196 32421 32423
* 32216 1
* 5 32417
= 32425 32426
spec 85 13257 26805
spec 32427 112 32428
subst 32411 32413 32197 32424 32429
refl 32408
law 32431
subst 32410 32402 32197 32430 32432
+ 1 32405
= 32406 32434
spec 53 32194 3726
refl 32403
law 32437
subst 32435 32401 32194 32436 32438
subst 32407 32408 32368 32433 32439
* 32216 219
+ 32404 32425
= 32441 32442
* 26229 8
* 26229 5
* 26229 1
+ 32445 32446
= 32444 32447
all 32448
spec 74 32194 3726
spec 32449 51 32450
spec 32443 112 32451
subst 32400 32403 32368 32440 32452
refl 32378
law 32454
subst 32399 32376 32368 32453 32455
subst 32382 32383 32369 32397 32456
* 32345 1
+ 32425 313
= 32458 32459
* 26240 1
+ 32446 59
= 32461 32462
all 32463
spec 80 32194 3726
spec 32464 17 32465
spec 32460 12695 32466
subst 32367 32378 32369 32457 32467
subst 32367 32369 32211 32375 32468
refl 32364
law 32470
subst 32366 32358 32211 32469 32471
+ 1 32361
= 32362 32473
= 32360 1
* 64 51
* 64 112
+ 32476 32477
* 2139 51
* 2139 127
+ 32479 32480
= 32481 1
+ 64 32477
+ 2139 32480
= 32484 13384
* 2139 1
* 5 70
= 32486 32487
spec 85 5 26805
spec 32488 112 32489
refl 32483
law 32491
subst 32485 32477 32193 32490 32492
+ 1 32480
= 32481 32494
spec 53 64 3726
refl 32478
law 32497
subst 32495 32476 64 32496 32498
subst 32482 32483 32349 32493 32499
* 2139 219
+ 32479 32486
= 32501 32502
* 13257 8
* 13257 5
* 13257 1
+ 32505 32506
= 32504 32507
all 32508
spec 74 64 3726
spec 32509 51 32510
spec 32503 112 32511
subst 32475 32478 32349 32500 32512
refl 32359
law 32514
subst 32474 32357 32349 32513 32515
subst 32363 32364 32350 32472 32516
* 32346 1
+ 32486 32458
= 32518 32519
* 32260 1
+ 32506 59
= 32521 32522
all 32523
spec 80 64 3726
spec 32524 32342 32525
spec 32520 12695 32526
subst 32348 32359 32350 32517 32527
subst 32348 32350 32213 32356 32528
* 32343 231
* 32346 357
= 32531 32518
refl 32530
law 32533
subst 32532 231 12695 12753 32534
* 1 357
= 32206 32536
= 32205 1
+ 64 32194
+ 32539 17
+ 2139 32216
+ 32541 1
+ 2139 32244
= 32542 32543
spec 32335 32194 32336
spec 32544 17 32545
= 32205 3756
= 32204 1
* 1 13309
* 5 25
+ 2139 59
= 32550 32551
spec 73 5 31664
spec 32552 13257 32553
= 32204 59
= 386 1
= 386 42
spec 26809 17 26810
refl 687
law 32559
subst 32557 279 13257 32558 32560
subst 32556 32260 13309 32268 32561
refl 690
law 32563
subst 32555 687 13309 32562 32564
subst 32548 32549 32539 32554 32565
refl 691
law 32567
subst 32547 690 32539 32566 32568
subst 32538 32540 32343 32546 32569
refl 692
law 32571
subst 32537 691 32343 32570 32572
subst 32341 32530 32344 32535 32573
subst 32341 32344 32213 32529 32574
refl 693
law 32576
subst 32340 692 32213 32575 32577
subst 32209 32214 32203 32339 32578
subst 32208 693 32203 32579 32577
+ 32197 13309
+ 32194 32581
+ 32193 32582
+ 64 32583
+ 17 32584
+ 17 13278
+ 32219 32586
+ 32216 32587
+ 32215 32588
+ 2139 32589
+ 112 32590
= 32591 1
+ 17 32583
+ 64 32593
+ 112 32589
+ 2139 32595
= 32596 13384
= 32595 1
+ 17 32582
+ 32193 32599
+ 112 32588
+ 32215 32601
= 32602 32237
= 32601 1
+ 17 32581
+ 32194 32605
+ 112 32587
+ 32216 32607
= 32608 32244
= 32607 1
+ 32197 32254
+ 112 32586
+ 32219 32612
= 32613 32251
refl 32611
law 32615
subst 32614 32254 32199 32259 32616
+ 112 32251
+ 32219 113
= 32618 32619
spec 3747 32197 3748
spec 32620 13309 32621
subst 32610 32611 32200 32617 32622
refl 32606
law 32624
subst 32609 32605 32200 32623 32625
+ 112 32244
+ 32216 113
= 32627 32628
spec 3747 32194 3748
spec 32629 32581 32630
subst 32604 32606 32201 32626 32631
refl 32600
law 32633
subst 32603 32599 32201 32632 32634
+ 112 32237
+ 32215 113
= 32636 32637
spec 3747 32193 3748
spec 32638 32582 32639
subst 32598 32600 32202 32635 32640
refl 32594
law 32642
subst 32597 32593 32202 32641 32643
+ 112 13384
+ 2139 113
= 32645 32646
spec 3747 64 3748
spec 32647 32583 32648
subst 32592 32594 32203 32644 32649
= 32191 113
= 32190 1
+ 1 1209
+ 51 32653
* 32654 13309
+ 5 1969
+ 51 32656
* 32657 32586
= 32658 1
+ 32193 32368
+ 64 32660
+ 13309 32661
+ 32215 32370
+ 2139 32663
+ 32586 32664
= 32665 1
+ 32197 13257
+ 32194 32667
+ 32193 32668
+ 64 32669
+ 5 32670
+ 32219 13278
+ 32216 32672
+ 32215 32673
+ 2139 32674
+ 17 32675
= 32676 1
+ 5 32669
+ 64 32678
+ 17 32674
+ 2139 32680
= 32681 13384
= 32680 1
+ 5 32668
+ 32193 32684
+ 17 32673
+ 32215 32686
= 32687 32237
= 32686 1
+ 5 32667
+ 32194 32690
+ 17 32672
+ 32216 32692
= 32693 32244
+ 17 32251
+ 32219 25
= 32695 32696
spec 31843 32197 31844
spec 32697 13257 32698
refl 32691
law 32700
subst 32694 32690 32581 32699 32701
+ 17 32244
+ 32216 25
= 32703 32704
spec 31843 32194 31844
spec 32705 32667 32706
subst 32689 32691 32582 32702 32707
refl 32685
law 32709
subst 32688 32684 32582 32708 32710
+ 17 32237
+ 32215 25
= 32712 32713
spec 31843 32193 31844
spec 32714 32668 32715
subst 32683 32685 32583 32711 32716
refl 32679
law 32718
subst 32682 32678 32583 32717 32719
+ 17 13384
+ 2139 25
= 32721 32722
spec 31843 64 31844
spec 32723 32669 32724
subst 32677 32679 32584 32720 32725
+ 13257 32661
+ 5 32727
+ 13278 32664
+ 17 32729
= 32730 25
= 32729 1
+ 13257 32660
+ 64 32733
+ 13278 32663
+ 2139 32735
= 32736 13384
= 32735 1
+ 13257 32368
+ 32193 32739
+ 13278 32370
+ 32215 32741
= 32742 32237
= 32741 1
+ 13257 32197
+ 32194 32745
+ 13278 32219
+ 32216 32747
= 32748 32244
spec 32266 32197 32267
refl 32746
law 32751
subst 32749 32745 32667 32750 32752
+ 13278 32244
+ 32216 13323
= 32754 32755
+ 26228 8
+ 26228 1
+ 5 32758
= 32757 32759
all 32760
spec 34 13257 3726
spec 32761 32194 32762
spec 32756 32197 32763
subst 32744 32746 32668 32753 32764
refl 32740
law 32766
subst 32743 32739 32668 32765 32767
+ 13278 32237
+ 32215 13323
= 32769 32770
spec 32761 32193 32762
spec 32771 32368 32772
subst 32738 32740 32669 32768 32773
refl 32734
law 32775
subst 32737 32733 32669 32774 32776
+ 13278 13384
+ 2139 13323
= 32778 32779
spec 32761 64 32762
spec 32780 32660 32781
subst 32732 32734 32670 32777 32782
refl 32728
law 32784
subst 32731 32727 32670 32783 32785
+ 32586 1
+ 17 13323
= 32787 32788
spec 31526 13257 31527
spec 32789 32661 32790
subst 32666 32728 32671 32786 32791
subst 32666 32671 32584 32726 32792
* 32653 13309
+ 13340 32794
* 51 32586
* 32656 32586
+ 32796 32797
= 32798 1
+ 13309 32794
+ 32586 32797
= 32801 32787
= 32797 1
+ 32193 32197
+ 32539 32804
+ 32215 32219
+ 32541 32806
= 32807 1
+ 32194 32804
+ 64 32809
+ 32216 32806
+ 2139 32811
= 32812 13384
+ 32216 32237
+ 32215 32244
= 32814 32815
+ 26229 1
+ 5 32817
= 32304 32818
all 32819
spec 34 32194 3726
spec 32820 32193 32821
spec 32816 32197 32822
refl 32810
law 32824
subst 32813 32809 32660 32823 32825
spec 32544 32804 32545
subst 32808 32810 32661 32826 32827
* 1209 13309
+ 32549 32829
* 5 32586
* 1969 32586
+ 32831 32832
= 32833 1
+ 32539 32829
+ 32541 32832
= 32836 32542
= 32832 1
* 1209 5
* 1209 13257
+ 32839 32840
* 1969 17
* 1969 13278
+ 32842 32843
= 32844 1
+ 32193 32840
+ 32215 32843
= 32847 32237
= 32843 1
* 112 13257
* 1 32850
* 127 13278
* 5 32852
= 32853 59
= 32852 1
* 279 112
* 385 127
= 32857 25632
refl 32856
law 32859
subst 32858 279 13257 32558 32860
= 1 32857
* 385 1
* 127 313
= 32863 32864
spec 26819 17 26820
spec 32865 112 32866
subst 32862 32856 32850 32867 32860
subst 32855 32856 32412 32861 32868
subst 32855 32412 32196 32421 32869
refl 32851
law 32871
subst 32854 32850 32196 32870 32872
spec 26804 13257 26806
subst 32849 32851 32197 32873 32874
refl 32846
law 32876
subst 32848 32840 32197 32875 32877
+ 1 32843
= 32844 32879
= 32842 1
* 1 148
* 5 146
= 32883 59
spec 26809 5 26810
refl 32882
law 32886
subst 32884 148 1921 32885 32887
spec 26804 5 26806
subst 32881 32882 32193 32888 32889
refl 32841
law 32891
subst 32880 32839 32193 32890 32892
subst 32845 32846 32804 32878 32893
* 1969 25
+ 32842 26802
= 32895 32896
* 22201 8
* 22201 5
* 22201 1
+ 32899 32900
= 32898 32901
all 32902
spec 74 1209 3726
spec 32903 5 32904
spec 32897 13257 32905
subst 32838 32841 32804 32894 32906
refl 32835
law 32908
subst 32837 32829 32804 32907 32909
+ 1 32832
= 32833 32911
refl 32830
law 32913
subst 32912 32549 32539 32554 32914
subst 32834 32835 32805 32910 32915
* 32656 1
+ 59 26802
= 32917 32918
spec 79 1209 31690
spec 32919 13309 32920
subst 32803 32830 32805 32916 32921
subst 32803 32805 32661 32828 32922
refl 32800
law 32924
subst 32802 32794 32661 32923 32925
+ 1 32797
= 32798 32927
= 32796 1
* 51 13278
+ 3782 32930
= 32931 1
+ 17 32930
= 32933 25
spec 56 13257 3726
refl 13353
law 32936
subst 32934 13349 13257 32935 32937
+ 1 32930
= 32931 32939
refl 13350
law 32941
subst 32940 452 5 16375 32942
subst 32932 13353 13309 32938 32943
* 51 25
+ 3782 55
= 32945 32946
spec 13075 5 13076
spec 32947 13257 32948
subst 32929 13350 13309 32944 32949
refl 32795
law 32951
subst 32928 13340 13309 32950 32952
subst 32799 32800 32662 32926 32953
* 32657 1
+ 55 32917
= 32955 32956
spec 3807 32653 3808
spec 32957 13309 32958
subst 32659 32795 32662 32954 32959
subst 32659 32662 32584 32793 32960
* 32654 687
* 32657 386
= 32963 32955
refl 32962
law 32965
subst 32964 687 13309 32562 32966
* 1 386
= 32190 32968
= 878 1
+ 32653 51
+ 32656 51
= 32972 1
+ 51 1209
+ 1 32974
spec 12705 1209 12707
+ 1209 51
+ 1 32977
+ 1969 51
+ 5 32979
= 32980 8
+ 1 1969
= 22196 32982
spec 15 1209 3726
spec 32983 51 32984
refl 32978
law 32986
subst 32981 32977 32974 32985 32987
+ 32656 1
+ 5 22196
= 32989 32990
spec 22 1209 12721
spec 32991 51 32992
subst 32973 32978 32975 32988 32993
subst 32973 32975 32654 32976 32994
s 32653
= 1 32972
+ 32653 0
s 32998
+ 32656 0
s 33000
= 33001 193
add0 32653
law 33003
refl 32999
law 33005
subst 33002 32998 32653 33004 33006
addS 32653 0
law 33008
subst 32973 32999 32996 33007 33009
refl 32971
law 33011
subst 32997 32971 32996 33010 33012
= 878 193
= 365 1
* 12695 1
* 12698 5
= 33017 1
+ 55 313
+ 452 395
= 33020 1
+ 1 313
+ 5 395
= 33023 8
refl 33022
law 33025
subst 33024 313 1209 26811 33026
+ 1 395
= 33020 33028
refl 33019
law 33030
subst 33029 55 1 12767 33031
subst 33021 33022 32653 33027 33032
* 12698 1
+ 55 12272
= 33034 33035
spec 3807 112 3808
spec 33036 1 33037
subst 33018 33019 32653 33033 33038
= 365 64
refl 236
law 33041
subst 33040 231 12695 12753 33042
subst 33015 33016 32653 33039 33043
refl 686
law 33045
subst 33014 236 32653 33044 33046
subst 32970 32996 32971 33013 33047
subst 32970 32971 32654 32995 33048
refl 688
law 33050
subst 32969 686 32654 33049 33051
subst 32652 32962 32655 32967 33052
subst 32652 32655 32584 32961 33053
refl 689
law 33055
subst 32651 688 32584 33054 33056
subst 32192 32585 32203 32650 33057
subst 32192 32203 693 32580 33058
gen 33059
gen 33060
gen 33061
gen 33062
mp 698 32189 33063
intro 33064
imp 253 31009
all 33066
imp 33067 89
all 33068
imp 33069 89
imp 204 33070
all 33071
spec 33071 1 3726
mp 92 33073 22620
intro 33074
imp 235 31009
all 33076
imp 33077 89
all 33078
imp 33079 89
imp 336 33080
imp 33071 33081
all 33082
imp 16828 676
all 33084
imp 33085 89
all 33086
imp 33087 89
imp 97 33088
ind 33071
* 6 112
s 33091
* 33092 1
* 472 0
s 33094
= 33093 33095
imp 33096 89
all 33097
imp 33098 89
imp 16828 33099
all 33100
spec 33086 0 3726
mp 33101 33102 16852
intro 33103
intro 33104
mp 33089 33090 33105
spec 30568 5 30569
mp 102 33107 30571
mp 336 33108 3726
mp 204 3726 33109
= 7 357
imp 33111 89
all 33112
imp 33113 89
* 30078 17
s 33115
= 31019 33116
imp 33117 89
all 33118
imp 33119 89
imp 33114 33120
all 33121
imp 33122 89
all 33123
imp 33124 89
* 630 5
= 33126 31205
imp 33127 89
all 33128
imp 33129 89
imp 33130 89
all 33131
* 752 5
= 33133 31216
imp 33134 89
all 33135
imp 33136 89
imp 33137 89
all 33138
imp 33139 89
imp 278 33140
imp 17089 33141
imp 30076 33142
imp 2230 33143
imp 18639 30122
imp 223 33145
all 33146
* 897 5
s 31241
= 33148 33149
imp 33150 89
all 33151
imp 33152 89
imp 33153 89
all 33154
imp 33155 89
imp 336 33156
imp 19453 33157
imp 33147 33158
imp 1451 33159
all 33160
= 59 902
imp 33162 89
all 33163
imp 33164 89
imp 614 33165
imp 223 33166
all 33167
* 930 5
* 29382 1
s 33170
= 33169 33171
imp 33172 89
all 33173
imp 33174 89
imp 33175 89
all 33176
imp 33177 89
imp 336 33178
imp 625 33179
imp 33168 33180
imp 2768 33181
all 33182
all 33183
spec 646 112 3726
spec 33184 17 33185
spec 33161 17 33186
spec 33144 5 33187
mp 610 33188 3726
mp 621 33189 3726
mp 20091 33190 20117
mp 952 33191 3726
= 7 360
imp 33193 89
all 33194
imp 33195 89
* 31346 17
s 33197
= 31374 33198
imp 33199 89
all 33200
imp 33201 89
imp 33196 33202
all 33203
imp 33204 89
all 33205
imp 33206 89
= 7 1001
imp 33208 89
all 33209
imp 33210 89
* 30321 1
* 30352 17
s 33213
= 33212 33214
imp 33215 89
all 33216
imp 33217 89
imp 33211 33218
all 33219
imp 33220 89
all 33221
imp 33222 89
* 127 33198
+ 33224 17
* 31346 33225
s 33226
= 31374 33227
imp 33228 89
all 33229
imp 33230 89
imp 33196 33231
all 33232
* 17 31205
+ 33234 1
spec 33221 33235 3726
* 930 1
= 33237 5
imp 33238 89
all 33239
imp 33240 89
s 31448
* 31068 33242
* 112 33242
+ 33244 5
* 30078 33245
s 33246
= 1 33227
* 31346 1
s 33249
* 127 33250
+ 33251 1
* 31346 33252
s 33253
* 31348 33250
= 33254 33255
* 30352 1
s 33257
* 5 33258
+ 33259 1
* 30352 33260
s 33261
* 30352 5
s 33263
* 33264 33258
= 33262 33265
all 33266
spec 657 30078 3726
spec 33267 112 33268
spec 33256 5 33269
refl 33247
law 33271
subst 33248 33247 33243 33270 33272
imp 2569 89
* 31348 33198
= 31374 33275
imp 33276 89
all 33277
imp 33278 89
* 30352 359
s 33280
= 33237 33281
imp 33282 89
all 33283
imp 33284 89
* 33281 5
= 33237 33286
imp 33287 89
all 33288
imp 33289 89
imp 33285 33290
= 31298 17
imp 33292 89
all 33293
imp 33294 89
= 31298 69
imp 33296 89
all 33297
imp 33298 89
imp 33295 33299
all 33300
* 193 750
s 33302
spec 540 33303 3726
spec 33301 31068 33304
spec 33291 33242 33305
= 33212 33281
imp 33307 89
all 33308
imp 33309 89
imp 18030 33310
spec 33311 1 3726
spec 210 1 3726
spec 209 127 33313
spec 217 1 3726
spec 216 127 33315
mp 33196 33316 3726
mp 2296 33314 33317
mp 33274 33318 3726
mp 394 33312 33319
mp 31378 33306 33320
mp 33279 3726 33321
intro 33322
* 30352 112
s 33324
* 33281 33325
= 33212 33326
imp 33327 89
all 33328
imp 33329 89
subst 1748 1 127 3726 4070
* 1001 902
s 33332
* 33333 1
= 33334 5
imp 33335 89
all 33336
imp 33337 89
* 33242 31068
= 1 33275
* 31348 1
* 1 31348
= 33341 33342
spec 66 31068 3726
spec 33343 33242 33344
refl 33243
law 33346
subst 33340 33243 33339 33345 33347
* 29352 1
= 33349 33198
imp 33350 89
all 33351
imp 33352 89
= 33334 33325
imp 33354 89
all 33355
imp 33356 89
* 33325 5
= 33334 33358
imp 33359 89
all 33360
imp 33361 89
imp 33357 33362
* 3167 935
s 33364
* 33365 1
= 33366 17
imp 33367 89
all 33368
imp 33369 89
= 33366 69
imp 33371 89
all 33372
imp 33373 89
imp 33370 33374
all 33375
spec 540 29323 3726
spec 33376 33242 33377
spec 33363 31068 33378
* 29323 17
= 33380 33242
spec 33351 17 3726
mp 33381 33382 3726
intro 33383
mp 33353 33379 33384
subst 33338 33339 33243 33348 33385
subst 33330 127 1 33331 33386
mp 33279 3726 33387
intro 33388
mp 33274 33323 33389
intro 33390
dne 33391
subst 33241 33243 33247 33273 33392
intro 33393
gen 33394
mp 33233 33236 33395
intro 33396
mp 33223 3726 33397
intro 33398
gen 33399
mp 33129 3726 33400
intro 33401
dne 33402
mp 33207 3726 33403
intro 33404
gen 33405
mp 33132 33192 33406
intro 33407
dne 33408
mp 33125 3726 33409
intro 33410
gen 33411
mp 33069 33110 33412
intro 33413
dne 33414
intro 33415
intro 33416
gen 33417
mp 33083 33106 33418
mp 33072 33075 33419
intro 33420
intro 33421
gen 33422
gen 33423
mp 685 33065 33424
intro 33425
s 148
* 17 33427
+ 33428 5
* 112 33429
s 33430
= 33431 1
* 17 17
* 5 33433
* 1 33434
+ 13492 2139
+ 33435 33436
+ 51 33437
s 279
* 33439 33427
= 1 33440
= 33440 1
+ 51 2139
+ 51 13492
* 33443 33444
+ 51 13257
+ 51 1921
* 33446 33447
= 33448 1
+ 33435 2139
+ 33444 33450
* 5 32196
+ 33452 13257
+ 33447 33453
= 33454 1
+ 13492 33450
+ 51 33456
+ 1921 33453
+ 51 33458
= 33459 219
+ 33452 1
+ 1921 33461
+ 33452 12230
= 33462 33463
+ 26261 8
+ 5 26333
= 33465 33466
all 33467
spec 34 13492 3726
spec 33468 33435 33469
spec 33464 2139 33470
refl 33457
law 33472
subst 33460 33456 33437 33471 33473
+ 33447 1
+ 51 12230
= 33475 33476
spec 13041 13492 13042
spec 33477 33450 33478
subst 33455 33457 33438 33474 33479
* 51 33444
* 2139 33444
+ 33481 33482
* 51 33447
* 13257 33447
+ 33484 33485
= 33486 1
+ 33444 33482
+ 33447 33485
= 33489 33475
= 33485 1
+ 2139 33435
spec 13386 33435 13387
* 2139 13492
+ 32479 33494
* 13257 51
* 13257 1921
+ 33496 33497
= 33498 1
+ 2139 33494
+ 13257 33497
= 33501 13275
= 33497 1
* 1 33433
* 5 33504
* 5 32195
* 17 33506
= 33507 1
* 64 33433
spec 32488 33433 32489
* 59 33433
* 69 32195
* 1 32195
= 33512 33513
spec 66 5 3726
spec 22711 1 33515
refl 33511
law 33517
subst 33514 59 64 33516 33518
= 1 33512
* 148 1
* 112 59
= 33521 33522
all 33523
spec 86 5 3726
spec 33524 1 33525
spec 84 33433 33526
subst 33520 33511 33505 33527 33518
subst 33508 33511 33509 33519 33528
subst 33508 33509 33435 33510 33529
* 17 13492
* 5 33531
* 112 1921
* 17 33533
= 33534 70
= 33533 1
* 13492 17
* 1921 1
* 5 313
= 33538 33539
spec 85 17 26805
spec 33540 17 33541
* 70 17
* 148 112
= 33544 1209
refl 33543
law 33546
subst 33545 70 13492 22713 33547
= 1 33544
spec 26290 1 26291
spec 33523 17 33550
subst 33549 33543 33531 33551 33547
subst 33536 33543 33537 33548 33552
subst 33536 33537 33504 33542 33553
refl 33532
law 33555
subst 33535 33531 33504 33554 33556
* 17 313
= 32506 33558
spec 33524 17 33525
spec 33559 13492 33560
subst 33503 33532 33505 33557 33561
subst 33503 33505 33435 33530 33562
refl 33500
law 33564
subst 33502 33494 33435 33563 33565
+ 1 33497
= 33498 33567
spec 53 2139 3726
refl 33495
law 33570
subst 33568 32479 2139 33569 33571
subst 33499 33500 33492 33566 33572
* 13257 219
+ 33496 32506
= 33574 33575
* 13278 8
* 13278 5
+ 33578 32417
= 33577 33579
all 33580
spec 74 2139 3726
spec 33581 51 33582
spec 33576 13492 33583
subst 33491 33495 33492 33573 33584
subst 33491 33492 33450 33493 33585
refl 33488
law 33587
subst 33490 33482 33450 33586 33588
+ 1 33485
= 33486 33590
= 33484 1
* 51 13492
+ 13055 33593
* 51 1921
+ 13055 33595
= 33596 1
+ 51 33593
+ 51 33595
= 33599 219
spec 56 13492 3726
refl 33598
law 33602
subst 33600 33593 13492 33601 33603
+ 1 33595
= 33596 33605
refl 33594
law 33607
subst 33606 13055 51 13066 33608
subst 33597 33598 33444 33604 33609
spec 13071 13492 13077
subst 33592 33594 33444 33610 33611
refl 33483
law 33613
subst 33591 33481 33444 33612 33614
subst 33487 33488 33451 33589 33615
* 33446 1
+ 55 32506
= 33617 33618
spec 3807 2139 3808
spec 33619 33444 33620
subst 33449 33483 33451 33616 33621
subst 33449 33451 33438 33480 33622
* 33443 648
* 33446 33427
= 33625 33617
= 33427 1
+ 13492 51
+ 1 1921
= 12230 33629
spec 15 13492 3726
spec 33630 51 33631
s 13492
+ 1921 51
= 1 33634
= 33634 1
+ 13492 0
s 33637
+ 1921 0
s 33639
= 33640 193
add0 13492
law 33642
refl 33638
law 33644
subst 33641 33637 13492 33643 33645
addS 13492 0
law 33647
subst 33636 33638 33633 33646 33648
refl 33628
law 33650
subst 33635 33628 33633 33649 33651
= 33427 193
refl 648
law 33654
subst 33653 70 13492 22713 33655
subst 33627 33633 33628 33652 33656
subst 33627 33628 33444 33632 33657
refl 33624
law 33659
subst 33626 648 33444 33658 33660
* 1 33427
= 33440 33662
= 33439 1
+ 2139 51
spec 13386 51 13387
s 2139
+ 13257 51
= 1 33668
= 33668 1
+ 2139 0
s 33671
+ 13257 0
s 33673
= 33674 193
add0 2139
law 33676
refl 33672
law 33678
subst 33675 33671 2139 33677 33679
addS 2139 0
law 33681
subst 33670 33672 33667 33680 33682
refl 33665
law 33684
subst 33669 33665 33667 33683 33685
= 33439 193
refl 653
law 33688
subst 33687 69 2139 13392 33689
subst 33664 33667 33665 33686 33690
subst 33664 33665 33443 33666 33691
refl 654
law 33693
subst 33663 653 33443 33692 33694
subst 33442 33624 33445 33661 33695
subst 33442 33445 33438 33623 33696
subst 33441 654 33438 33697 33694
+ 33437 51
+ 1921 13257
+ 33452 33700
+ 33701 51
= 33702 1
+ 51 33436
+ 33435 33704
+ 33452 219
+ 51 33461
= 33706 33707
* 17 32218
+ 33709 8
+ 33709 1
+ 5 33711
= 33710 33712
all 33713
spec 34 33435 3726
spec 33714 51 33715
spec 33708 33436 33716
+ 33436 51
+ 33435 33718
+ 33700 51
+ 33452 33720
= 33721 33461
= 33720 1
+ 13492 33443
+ 1921 219
= 33725 33476
spec 33468 51 33469
spec 33726 2139 33727
+ 13492 33665
+ 1921 33668
= 33730 12230
refl 33729
law 33732
subst 33731 33665 33443 33666 33733
+ 33700 1
+ 1921 13275
= 33735 33736
+ 26261 5
+ 33738 1
= 33739 33465
all 33740
spec 23 13492 3726
spec 33741 2139 33742
spec 33737 51 33743
subst 33723 33729 33724 33734 33744
subst 33723 33724 33704 33728 33745
refl 33719
law 33747
subst 33722 33718 33704 33746 33748
+ 33701 1
+ 33452 33735
= 33750 33751
+ 33709 5
+ 33753 1
= 33754 33710
all 33755
spec 23 33435 3726
spec 33756 33436 33757
spec 33752 51 33758
subst 33703 33719 33705 33749 33759
subst 33703 33705 33438 33717 33760
s 33437
= 1 33702
+ 33437 0
s 33764
+ 33701 0
s 33766
= 33767 193
add0 33437
law 33769
refl 33765
law 33771
subst 33768 33764 33437 33770 33772
addS 33437 0
law 33774
subst 33703 33765 33762 33773 33775
refl 33699
law 33777
subst 33763 33699 33762 33776 33778
= 33431 193
= 33430 1
* 1 2139
+ 33782 5
+ 1 33783
* 17 33784
* 5 13257
+ 33786 17
+ 5 33787
* 112 33788
= 33789 1
* 17 33783
+ 70 33791
* 112 33787
+ 148 33793
= 33794 1
+ 13492 33791
+ 1921 33793
= 33797 12230
= 33793 1
* 17 33782
+ 33800 69
* 112 33786
+ 33802 279
= 33803 1
+ 33435 69
+ 33452 279
= 33806 33461
refl 33805
law 33808
subst 33807 69 2139 13392 33809
= 33803 13475
= 33802 1
* 17 2139
* 1 33813
* 5 32850
= 33815 59
= 32850 1
* 2139 17
spec 33559 17 33560
* 69 17
= 32856 1209
refl 33820
law 33822
subst 33821 69 2139 13392 33823
= 1 32856
* 279 1
* 112 70
= 33826 33827
spec 26290 5 26291
spec 33828 17 33829
subst 33825 33820 33813 33830 33823
subst 33817 33820 33818 33824 33831
subst 33817 33818 33434 33819 33832
refl 33814
law 33834
subst 33816 33813 33434 33833 33835
* 13492 2139
spec 33540 2139 33541
* 70 2139
* 148 13257
= 33840 32194
refl 33839
law 33842
subst 33841 70 13492 22713 33843
= 1 33840
spec 33523 2139 33550
subst 33845 33839 33800 33846 33843
subst 33812 33839 33837 33844 33847
subst 33812 33837 33814 33838 33848
subst 33812 33814 33435 33836 33849
refl 33801
law 33851
subst 33811 33800 33435 33850 33852
subst 33804 33805 33450 33810 33853
+ 33786 1
* 112 33855
+ 33802 313
= 33856 33857
spec 12275 33782 12276
spec 33858 5 33859
subst 33799 33801 33450 33854 33860
refl 33796
law 33862
subst 33798 33791 33450 33861 33863
+ 1 33793
= 33794 33865
refl 33792
law 33867
subst 33866 70 13492 22713 33868
subst 33795 33796 33456 33864 33869
spec 12275 1 12276
spec 31627 33783 33871
subst 33790 33792 33456 33870 33872
subst 33790 33456 33437 33471 33873
= 33430 313
= 33429 1
+ 33783 1
+ 33787 5
= 33878 1
+ 33782 13
+ 33786 8
+ 5 33855
= 33881 33882
* 17 13278
+ 33884 8
+ 33884 1
+ 5 33886
= 33885 33887
all 33888
spec 34 33782 3726
spec 33889 1 33890
spec 33883 5 33891
+ 33782 8
+ 33786 18
= 33894 33855
refl 33893
law 33896
subst 33895 8 13 31802 33897
+ 33787 1
+ 33786 25
= 33899 33900
+ 33884 5
+ 33902 1
= 33903 33885
all 33904
spec 23 33782 3726
spec 33905 5 33906
spec 33901 1 33907
subst 33879 33893 33880 33898 33908
subst 33879 33880 33784 33892 33909
= 33429 13
= 33428 1
* 5 33444
* 17 33447
= 33914 1
+ 5 33782
spec 20395 33782 20396
* 5 13492
+ 31612 33918
* 17 1921
+ 12250 33920
= 33921 1
+ 5 33918
+ 17 33920
= 33924 25
= 33920 1
* 64 17
spec 32488 17 32489
* 59 17
* 69 112
= 33930 1209
refl 33929
law 33932
subst 33931 59 64 33516 33933
= 1 33930
spec 84 17 33526
subst 33935 33929 33918 33936 33933
subst 33926 33929 33927 33934 33937
subst 33926 33927 33782 33928 33938
refl 33923
law 33940
subst 33925 33918 33782 33939 33941
+ 1 33920
= 33921 33943
refl 33919
law 33945
subst 33944 31612 5 26621 33946
subst 33922 33923 33916 33942 33947
spec 31643 13492 31644
subst 33915 33919 33916 33948 33949
subst 33915 33916 33783 33917 33950
= 33428 70
refl 649
law 33953
subst 33952 648 33444 33658 33954
subst 33912 33913 33783 33951 33955
refl 650
law 33957
subst 33911 649 33783 33956 33958
subst 33876 33877 33784 33910 33959
refl 651
law 33961
subst 33875 650 33784 33960 33962
subst 33781 33785 33437 33874 33963
refl 652
law 33965
subst 33780 651 33437 33964 33966
subst 33432 33762 33699 33779 33967
subst 33432 33699 33438 33761 33968
subst 33432 33438 654 33698 33969
gen 33970
gen 33971
gen 33972
mp 658 33426 33973
intro 33974
* 28711 5
* 29323 1
s 33977
= 33976 33978
imp 33979 89
all 33980
imp 33981 89
imp 33982 89
all 33983
imp 33984 89
= 58 359
imp 33986 89
all 33987
spec 30075 193 3726
spec 229 1 3726
mp 229 33989 33990
imp 848 186
imp 18471 33992
spec 16841 17 16842
spec 33993 112 33994
+ 193 5
= 33996 17
spec 251 5 3726
+ 6 17
= 33999 1
+ 51 13
+ 168 5
= 1 34002
= 34002 1
+ 3739 5
= 34005 1
+ 51 18
= 34007 219
refl 12704
law 34009
subst 34008 8 13 31802 34010
+ 3739 1
+ 51 25
= 34012 34013
spec 13041 5 13042
spec 34014 1 34015
subst 34006 12704 34001 34011 34016
= 34002 13
refl 7
law 34019
subst 34018 6 3803 20412 34020
subst 34004 13039 34001 34017 34021
subst 34003 7 34001 34022 34020
+ 219 5
spec 13040 5 13043
= 33999 42
refl 33996
law 34027
subst 34026 193 219 13116 34028
subst 34000 34024 34001 34025 34029
subst 34000 34001 7 34023 34030
subst 34000 7 17 3726 34031
mp 33997 33998 34032
intro 34033
mp 253 33995 34034
mp 19374 34035 3726
mp 278 33991 34036
* 30212 5
s 33349
= 34038 34039
imp 34040 89
all 34041
imp 34042 89
imp 34043 89
all 34044
imp 34045 89
* 28711 1
* 28710 28710
* 28710 34048
s 34049
= 34047 34050
imp 34051 89
all 34052
= 219 28710
imp 34054 89
all 34055
imp 34056 89
spec 598 626 3726
= 219 365
imp 34059 89
all 34060
imp 34061 89
imp 223 34062
imp 31154 34063
spec 528 168 3726
spec 34064 359 34065
mp 22053 34066 31184
mp 1451 34067 3726
mp 34057 34058 34068
* 360 902
s 34070
* 34071 5
s 33334
= 34072 34073
imp 34074 89
all 34075
imp 34076 89
imp 34077 89
all 34078
imp 34079 89
* 357 17
* 357 30211
* 34081 34082
+ 34083 5
* 30212 34084
= 34085 34039
imp 34086 89
all 34087
imp 34088 89
* 231 28710
* 19681 34090
+ 34091 1
spec 34078 34092 3726
* 28711 34092
* 29323 34091
s 34095
= 34094 34096
spec 34087 34091 3726
= 34085 1
* 28711 34091
+ 34100 34047
* 30212 34083
+ 34102 34038
= 34103 1
+ 34100 34050
* 30211 30211
* 30211 34106
s 34107
+ 34102 34108
= 34109 1
* 751 34091
s 34111
+ 34100 34112
* 29261 34083
s 34114
+ 34102 34115
= 34116 1
+ 28711 751
* 34118 34091
s 34119
+ 30212 29261
* 34121 34083
s 34122
* 1 34083
s 34124
= 34123 34125
= 1 29352
= 29352 1
+ 231 168
* 34129 750
s 34130
+ 357 231
* 34132 757
s 34133
= 34134 1
+ 28710 751
s 34136
= 1 34121
+ 30212 1
+ 30211 1
s 34140
= 34139 34141
spec 11 28710 3726
spec 34142 751 34143
refl 34118
law 34145
subst 34138 34118 34137 34144 34146
= 34134 193
* 34132 1
+ 368 236
= 34149 34150
+ 360 5
* 34152 1
+ 30790 59
= 34153 34154
all 34155
spec 80 231 3726
spec 34156 168 34157
spec 34151 750 34158
refl 34131
law 34160
subst 34148 34130 34136 34159 34161
subst 34135 34137 34118 34147 34162
s 11077
= 29352 34164
+ 231 17
s 34166
= 1 34132
addS 231 17
law 34169
refl 34129
law 34171
subst 34168 34129 34167 34170 34172
= 360 193
+ 357 112
= 1 34175
refl 34166
law 34177
subst 34176 34166 127 3726 34178
refl 357
law 34180
subst 34174 127 34166 34179 34181
subst 31775 34167 34129 34173 34182
refl 29323
law 34184
subst 34165 357 34129 34183 34185
subst 34128 34131 34118 34163 34186
subst 34127 29323 34118 34187 34185
refl 34120
law 34189
subst 34126 34118 29323 34188 34190
+ 34100 34111
s 34192
+ 34102 34114
s 34194
= 34195 193
= 1 34122
* 34121 1
* 30212 1
* 29261 1
+ 34199 34200
= 34198 34201
+ 34071 5
* 34203 1
* 34071 1
+ 34205 59
= 34204 34206
all 34207
spec 80 28711 3726
spec 34208 751 34209
spec 34202 34091 34210
refl 34119
law 34212
subst 34197 34119 34192 34211 34213
refl 34193
law 34215
subst 34196 34192 34119 34214 34216
addS 34100 34111
law 34218
subst 34117 34193 34120 34217 34219
subst 34117 34120 34096 34191 34220
+ 34102 193
= 34109 34222
= 1 34114
= 34114 1
* 168 19681
* 750 34090
* 34226 34227
* 757 34082
* 1 34229
= 34230 34107
* 231 34081
= 1 34232
= 34232 1
* 168 5
* 231 34235
* 231 17
* 357 34237
= 34238 368
refl 34236
law 34240
subst 34239 34235 750 3726 34241
+ 33786 1921
+ 2139 34243
+ 5 34244
= 1 34238
= 34238 1
+ 5 2139
* 12695 34248
* 12698 32198
= 34250 1
+ 34248 34243
+ 32198 1
+ 17 13275
= 34253 34254
spec 31526 2139 31527
spec 34255 34243 34256
* 51 34248
* 112 34248
+ 34258 34259
* 51 32198
* 127 32198
+ 34261 34262
= 34263 1
+ 34248 34259
+ 32198 34262
= 34266 34253
= 34262 1
+ 1921 33786
= 26333 26262
spec 15 1921 3726
spec 34270 33786 34271
* 112 2139
+ 148 34273
* 127 13257
+ 146 34275
= 34276 1
+ 1921 34273
+ 26261 34275
= 34279 26333
= 34275 1
* 5 279
* 17 385
= 34283 70
refl 34282
law 34285
subst 34284 279 13257 32558 34286
* 1921 17
* 26261 1
* 17 12272
= 34289 34290
spec 33524 112 33525
spec 34291 17 34292
* 148 17
* 146 112
= 34295 1209
refl 34294
law 34297
subst 34296 148 1921 32885 34298
= 1 34295
* 146 1
* 127 70
= 34301 34302
spec 26819 5 26820
spec 34303 17 34304
subst 34300 34294 34273 34305 34298
subst 34281 34294 34288 34299 34306
subst 34281 34288 34282 34293 34307
subst 34281 34282 33786 34287 34308
refl 34278
law 34310
subst 34280 34273 33786 34309 34311
+ 1 34275
= 34276 34313
refl 34274
law 34315
subst 34314 148 1921 32885 34316
subst 34277 34278 34269 34312 34317
* 127 25
+ 146 12272
= 34319 34320
* 359 8
+ 19124 21152
= 34322 34323
all 34324
spec 74 112 3726
spec 34325 5 34326
spec 34321 2139 34327
subst 34268 34274 34269 34318 34328
subst 34268 34269 34243 34272 34329
refl 34265
law 34331
subst 34267 34259 34243 34330 34332
+ 1 34262
= 34263 34334
= 34261 1
+ 452 13347
+ 3782 13349
= 34338 1
+ 5 13347
+ 17 13349
= 34341 25
refl 34340
law 34343
subst 34342 13347 2139 13355 34344
= 34338 13359
refl 34337
law 34347
subst 34346 452 5 16375 34348
subst 34339 34340 34248 34345 34349
spec 32947 2139 32948
subst 34336 34337 34248 34350 34351
refl 34260
law 34353
subst 34335 34258 34248 34352 34354
subst 34264 34265 34252 34333 34355
spec 33036 34248 33037
subst 34251 34260 34252 34356 34357
subst 34251 34252 34245 34257 34358
* 12695 34235
* 12698 34237
= 34361 33034
= 34237 1
* 3739 5
* 12695 17
= 34365 1
+ 452 69
+ 3782 279
= 34368 1
+ 5 69
+ 17 279
= 34371 25
refl 34370
law 34373
subst 34372 69 2139 13392 34374
= 34368 13475
refl 34367
law 34377
subst 34376 452 5 16375 34378
subst 34369 34370 34248 34375 34379
= 33016 33019
spec 3807 17 3808
spec 34381 5 34382
subst 34366 34367 34248 34380 34383
= 34237 13492
refl 34235
law 34386
subst 34385 168 3739 26905 34387
subst 34363 34364 34248 34384 34388
refl 34360
law 34390
subst 34362 34235 34248 34389 34391
* 1 34237
= 34238 34393
subst 34394 231 12695 12753 34241
subst 34247 34360 34249 34392 34395
subst 34247 34249 34245 34359 34396
subst 34246 34236 34245 34397 34241
+ 5 1921
* 3739 34399
+ 17 26261
* 12695 34401
= 34402 1
+ 2139 33786
+ 34399 34404
+ 13257 33884
+ 34401 34406
= 34407 1
+ 1921 34404
+ 5 34409
+ 26261 34406
+ 17 34411
= 34412 25
= 34411 1
+ 2139 34269
+ 26261 33884
+ 13257 34416
= 34417 13275
refl 34415
law 34419
subst 34418 34269 34243 34272 34420
+ 26261 13275
+ 13257 26333
= 34422 34423
+ 1009 8
+ 5 26334
= 34425 34426
all 34427
spec 34 1921 3726
spec 34428 2139 34429
spec 34424 33786 34430
subst 34414 34415 34244 34421 34431
refl 34410
law 34433
subst 34413 34409 34244 34432 34434
+ 34401 1
+ 17 26333
= 34436 34437
spec 31526 1921 31527
spec 34438 34404 34439
subst 34408 34410 34245 34435 34440
* 51 34399
* 17 34399
+ 34442 34443
* 51 34401
* 112 34401
+ 34445 34446
= 34447 1
+ 34399 34443
+ 34401 34446
= 34450 34436
= 34446 1
+ 69 33920
* 112 26261
+ 279 34454
= 34455 1
+ 2139 33920
+ 13257 34454
= 34458 13275
= 34454 1
* 2139 112
spec 33559 112 33560
* 279 127
= 34463 25632
refl 33930
law 34465
subst 34464 69 2139 13392 34466
= 1 34463
spec 33828 112 33829
subst 34468 33930 33920 34469 34466
subst 34460 33930 34461 34467 34470
subst 34460 34461 33786 34462 34471
refl 34457
law 34473
subst 34459 33920 33786 34472 34474
+ 1 34454
= 34455 34476
refl 34453
law 34478
subst 34477 69 2139 13392 34479
subst 34456 34457 34404 34475 34480
* 112 25
+ 279 313
= 34482 34483
spec 12275 5 12276
spec 34484 1921 34485
subst 34452 34453 34404 34481 34486
refl 34449
law 34488
subst 34451 34443 34404 34487 34489
+ 1 34446
= 34447 34491
= 34445 1
+ 452 33595
* 51 26261
+ 3782 34495
= 34496 1
+ 5 33595
+ 17 34495
= 34499 25
spec 56 1921 3726
refl 34498
law 34502
subst 34500 33595 1921 34501 34503
+ 1 34495
= 34496 34505
refl 34494
law 34507
subst 34506 452 5 16375 34508
subst 34497 34498 34399 34504 34509
spec 32947 1921 32948
subst 34493 34494 34399 34510 34511
refl 34444
law 34513
subst 34492 34442 34399 34512 34514
subst 34448 34449 34405 34490 34515
spec 34381 34399 34382
subst 34403 34444 34405 34516 34517
subst 34403 34405 34245 34441 34518
* 3739 19681
* 12695 34081
= 34521 33016
= 34081 1
* 12695 5
* 12698 17
= 34525 1
+ 452 148
+ 3782 146
= 34528 1
+ 5 148
+ 17 146
= 34531 25
refl 34530
law 34533
subst 34532 148 1921 32885 34534
+ 1 146
= 34528 34536
refl 34527
law 34538
subst 34537 452 5 16375 34539
subst 34529 34530 34399 34535 34540
spec 33036 5 33037
subst 34526 34527 34399 34541 34542
= 34081 13492
refl 19681
law 34545
subst 34544 231 12695 12753 34546
subst 34523 34524 34399 34543 34547
refl 34520
law 34549
subst 34522 19681 34399 34548 34550
* 1 34081
= 34232 34552
refl 34226
law 34554
subst 34553 168 3739 26905 34555
subst 34234 34520 34400 34551 34556
subst 34234 34400 34245 34519 34557
subst 34234 34245 34236 34398 34558
subst 34234 34236 28710 34242 34559
subst 34233 34226 28710 34560 34555
* 30211 1
= 34562 34107
= 1 34229
= 34229 1
* 750 231
* 34566 28710
* 757 357
* 34568 30211
* 1 30211
= 34569 34570
= 11106 11077
spec 66 750 3726
spec 34572 231 34573
refl 34567
law 34575
subst 34571 34566 28710 34574 34576
= 1 34569
* 34568 1
* 757 368
= 34579 34580
* 11110 1
* 902 59
= 34582 34583
all 34584
spec 86 750 3726
spec 34585 231 34586
spec 34581 28710 34587
subst 34578 34567 34227 34588 34576
subst 34565 34567 34048 34577 34589
refl 34227
law 34591
subst 34564 34227 34048 34590 34592
refl 34049
law 34594
subst 34563 34048 34227 34593 34595
subst 34231 28710 34226 34561 34596
* 34081 1
* 29261 34598
* 34232 11106
= 34599 34600
* 29307 59
* 365 11111
= 34602 34603
all 34604
* 27387 59
* 1182 70
= 34606 34607
all 34608
all 34609
spec 605 168 3726
spec 34610 750 34611
spec 34605 19681 34612
spec 34601 34090 34613
subst 34225 34228 34049 34597 34614
refl 34111
law 34616
subst 34224 34111 34049 34615 34617
refl 34105
law 34619
subst 34223 34049 34111 34618 34620
subst 34110 34113 34096 34221 34621
+ 34102 1
= 34103 34623
refl 34101
law 34625
subst 34624 34047 34050 3726 34626
subst 34104 34105 34096 34622 34627
+ 34083 1
* 30212 34629
+ 34102 34199
= 34630 34631
* 34071 8
+ 34072 34205
= 34633 34634
all 34635
spec 74 28711 3726
spec 34636 34091 34637
spec 34632 1 34638
subst 34099 34101 34096 34628 34639
mp 34097 34098 34640
intro 34641
mp 34089 34093 34642
intro 34643
mp 34080 3726 34644
intro 34645
gen 34646
mp 34053 34069 34647
intro 34648
dne 34649
mp 34046 3726 34650
intro 34651
gen 34652
mp 33988 34037 34653
intro 34654
dne 34655
mp 33985 3726 34656
intro 34657
gen 34658
mp 335 3726 34659
intro 34660
dne 34661
intro 34662
intro 34663
intro 34664
intro 34665
gen 34666
gen 34667
gen 34668
gen 34669
mp 647 33975 34670
intro 34671
* 385 69
= 34673 1
* 112 83
* 112 69
* 127 34676
= 34677 1
* 112 32487
* 146 148
= 1 34680
spec 34303 70 34304
refl 601
law 34683
subst 34681 601 34679 34682 34684
= 34677 12272
= 34676 1
* 17 148
= 1 34688
= 34688 1
= 34688 70
refl 32487
law 34692
subst 34691 70 13492 22713 34693
subst 34690 33918 33782 33939 34694
subst 34689 32487 33782 34695 34693
* 17 64
= 34273 1
* 1 69
= 34282 59
refl 34699
law 34701
subst 34700 69 2139 13392 34702
* 13492 5
spec 33540 5 33541
* 70 5
= 34294 13492
refl 34706
law 34708
subst 34707 70 13492 22713 34709
= 1 34294
spec 33523 5 33550
subst 34711 34706 34697 34712 34709
subst 34698 34706 34704 34710 34713
subst 34698 34704 34699 34705 34714
subst 34698 34699 33782 34703 34715
= 34676 313
refl 83
law 34718
subst 34717 59 64 33516 34719
subst 34687 34697 33782 34716 34720
subst 34687 33782 32487 34696 34721
refl 34675
law 34723
subst 34686 83 32487 34722 34724
subst 34678 34679 601 34685 34725
spec 32865 59 32866
subst 34674 34675 601 34726 34727
gen 34728
gen 34729
gen 34730
gen 34731
mp 606 34672 34732
intro 34733
spec 224 1 3726
mp 223 34735 3726
* 168 1
* 17 33433
s 34738
= 34737 34739
imp 34740 89
all 34741
imp 34742 89
s 59
* 6 34744
= 34745 593
spec 34741 34744 3726
s 64
* 193 34748
* 1 1
* 1 34750
s 34751
= 34749 34752
* 6 5
s 34754
* 21921 34755
= 34756 1
+ 34750 34751
+ 34750 34758
+ 34750 34759
+ 1 34760
+ 1 34761
+ 1 34762
+ 51 34763
+ 51 34764
* 193 193
* 193 34766
s 34767
* 6 6
* 6 34769
s 34770
= 1 34771
= 34771 1
+ 34764 51
+ 591 592
+ 591 34775
+ 591 34776
+ 5 34777
+ 5 34778
+ 5 34779
+ 51 34780
+ 34781 51
= 34782 1
+ 34763 51
+ 51 34784
+ 34780 51
+ 51 34786
= 34787 219
= 34786 1
+ 51 34762
+ 1 34790
spec 12705 34762 12707
+ 34762 51
+ 1 34793
+ 34779 51
+ 5 34795
= 34796 8
= 34795 1
+ 51 34761
+ 1 34799
spec 12705 34761 12707
+ 34761 51
+ 1 34802
+ 34778 51
+ 5 34804
= 34805 8
= 34804 1
+ 51 34760
+ 1 34808
spec 12705 34760 12707
+ 34760 51
+ 1 34811
+ 34777 51
+ 5 34813
= 34814 8
= 34813 1
+ 51 34759
+ 34750 34817
+ 591 219
+ 591 1
+ 51 34820
= 34819 34821
+ 33433 8
+ 33433 1
+ 5 34824
= 34823 34825
all 34826
spec 34 34750 3726
spec 34827 51 34828
spec 34822 34759 34829
+ 34759 51
+ 34750 34831
+ 34776 51
+ 591 34833
= 34834 34820
= 34833 1
+ 51 34758
+ 34750 34837
spec 34822 34758 34829
+ 34758 51
+ 34750 34840
+ 34775 51
+ 591 34842
= 34843 34820
= 34842 1
+ 51 34751
+ 34750 34846
spec 34822 34751 34829
+ 34751 51
+ 34750 34849
+ 592 51
+ 591 34851
= 34852 34820
+ 592 1
+ 1 592
= 34854 34855
spec 15 34751 3726
spec 34856 51 34857
refl 34850
law 34859
subst 34853 34849 34846 34858 34860
+ 34775 1
+ 591 34854
= 34862 34863
+ 33433 5
+ 34865 1
= 34866 34823
all 34867
spec 23 34750 3726
spec 34868 34751 34869
spec 34864 51 34870
subst 34845 34850 34847 34861 34871
subst 34845 34847 34837 34848 34872
refl 34841
law 34874
subst 34844 34840 34837 34873 34875
+ 34776 1
+ 591 34862
= 34877 34878
spec 34868 34758 34869
spec 34879 51 34880
subst 34836 34841 34838 34876 34881
subst 34836 34838 34817 34839 34882
refl 34832
law 34884
subst 34835 34831 34817 34883 34885
+ 34777 1
+ 591 34877
= 34887 34888
spec 34868 34759 34869
spec 34889 51 34890
subst 34816 34832 34818 34886 34891
subst 34816 34818 34808 34830 34892
refl 34812
law 34894
subst 34815 34811 34808 34893 34895
+ 34778 1
+ 5 34887
= 34897 34898
spec 22 34760 12721
spec 34899 51 34900
subst 34807 34812 34809 34896 34901
subst 34807 34809 34799 34810 34902
refl 34803
law 34904
subst 34806 34802 34799 34903 34905
+ 34779 1
+ 5 34897
= 34907 34908
spec 22 34761 12721
spec 34909 51 34910
subst 34798 34803 34800 34906 34911
subst 34798 34800 34790 34801 34912
refl 34794
law 34914
subst 34797 34793 34790 34913 34915
+ 34780 1
+ 5 34907
= 34917 34918
spec 22 34762 12721
spec 34919 51 34920
subst 34789 34794 34791 34916 34921
subst 34789 34791 34764 34792 34922
refl 34785
law 34924
subst 34788 34784 34764 34923 34925
+ 34781 1
+ 51 34917
= 34927 34928
spec 13041 34763 13042
spec 34929 51 34930
subst 34783 34785 34765 34926 34931
s 34764
= 1 34782
+ 34764 0
s 34935
+ 34781 0
s 34937
= 34938 193
add0 34764
law 34940
refl 34936
law 34942
subst 34939 34935 34764 34941 34943
addS 34764 0
law 34945
subst 34783 34936 34933 34944 34946
refl 34774
law 34948
subst 34934 34774 34933 34947 34949
= 34771 193
= 34770 1
+ 1 34750
+ 1 34953
+ 51 34954
* 219 34955
+ 5 591
+ 5 34957
+ 51 34958
* 3803 34959
= 34960 1
+ 1 34759
+ 34955 34962
+ 5 34776
+ 34959 34964
= 34965 1
+ 34954 34962
+ 51 34967
+ 34958 34964
+ 51 34969
= 34970 219
= 34969 1
+ 34953 34962
+ 1 34973
+ 34957 34964
+ 5 34975
= 34976 8
= 34975 1
+ 34750 34962
+ 1 34979
+ 591 34964
+ 5 34981
= 34982 8
+ 591 8
+ 5 34820
= 34984 34985
spec 34827 1 34828
spec 34986 34759 34987
refl 34980
law 34989
subst 34983 34979 34761 34988 34990
+ 34957 1
= 34992 34985
spec 22 34750 12721
spec 34993 34962 34994
subst 34978 34980 34762 34991 34995
refl 34974
law 34997
subst 34977 34973 34762 34996 34998
+ 34958 1
+ 5 34992
= 35000 35001
spec 22 34953 12721
spec 35002 34962 35003
subst 34972 34974 34763 34999 35004
refl 34968
law 35006
subst 34971 34967 34763 35005 35007
+ 34959 1
+ 51 35000
= 35009 35010
spec 13041 34954 13042
spec 35011 34962 35012
subst 34966 34968 34764 35008 35013
* 51 34955
* 1 34955
+ 35015 35016
* 51 34959
* 5 34959
+ 35018 35019
= 35020 1
+ 34955 35016
+ 34959 35019
= 35023 35009
= 35019 1
* 1 34954
+ 52 35026
* 5 34958
+ 31612 35028
= 35029 1
+ 1 35026
+ 5 35028
= 35032 8
= 35028 1
* 1 34953
+ 34750 35035
* 5 34957
+ 591 35037
= 35038 34820
* 5 8
+ 591 59
= 35040 35041
spec 73 1 31664
spec 35042 34750 35043
refl 35036
law 35045
subst 35039 35035 34758 35044 35046
spec 35042 34953 35043
subst 35034 35036 34759 35047 35048
refl 35031
law 35050
subst 35033 35026 34759 35049 35051
+ 1 35028
= 35029 35053
refl 35027
law 35055
subst 35054 52 1 31672 35056
subst 35030 35031 34962 35052 35057
spec 31679 34954 31680
subst 35025 35027 34962 35058 35059
refl 35022
law 35061
subst 35024 35016 34962 35060 35062
+ 1 35019
= 35020 35064
= 35018 1
* 51 34954
+ 13055 35067
* 51 34958
+ 13055 35069
= 35070 1
+ 51 35067
+ 51 35069
= 35073 219
= 35069 1
* 51 34953
+ 55 35076
* 51 34957
+ 452 35078
= 35079 1
+ 1 35076
+ 5 35078
= 35082 8
= 35078 1
* 51 34750
+ 55 35085
* 51 591
+ 452 35087
= 35088 1
+ 1 35085
+ 5 35087
= 35091 8
spec 56 34750 3726
refl 35090
law 35094
subst 35092 35085 34750 35093 35095
+ 1 35087
= 35088 35097
refl 35086
law 35099
subst 35098 55 1 12767 35100
subst 35089 35090 34953 35096 35101
spec 13074 34750 13365
subst 35084 35086 34953 35102 35103
refl 35081
law 35105
subst 35083 35076 34953 35104 35106
+ 1 35078
= 35079 35108
refl 35077
law 35110
subst 35109 55 1 12767 35111
subst 35080 35081 34954 35107 35112
spec 13074 34953 13365
subst 35075 35077 34954 35113 35114
refl 35072
law 35116
subst 35074 35067 34954 35115 35117
+ 1 35069
= 35070 35119
refl 35068
law 35121
subst 35120 13055 51 13066 35122
subst 35071 35072 34955 35118 35123
spec 13071 34954 13077
subst 35066 35068 34955 35124 35125
refl 35017
law 35127
subst 35065 35015 34955 35126 35128
subst 35021 35022 34963 35063 35129
spec 3807 1 3808
spec 3806 34955 35131
subst 34961 35017 34963 35130 35132
subst 34961 34963 34764 35014 35133
* 219 34766
* 3803 34769
= 35136 3804
= 34769 1
* 219 219
* 3803 3803
= 35140 1
+ 219 34953
spec 13040 34953 13043
* 1 219
+ 13046 35144
* 5 3803
+ 13048 35146
= 35147 1
+ 219 35144
+ 3803 35146
= 35150 13039
= 35146 1
+ 52 34750
+ 31612 591
+ 1 591
= 35154 35155
refl 35153
law 35157
subst 35156 52 1 31672 35158
spec 31679 1 31680
subst 35152 35153 34953 35159 35160
refl 35149
law 35162
subst 35151 35144 34953 35161 35163
+ 1 35146
= 35147 35165
refl 35145
law 35167
subst 35166 13046 219 13079 35168
subst 35148 35149 35142 35164 35169
spec 3806 219 35131
subst 35141 35145 35142 35170 35171
subst 35141 35142 34955 35143 35172
* 219 193
* 3803 6
= 35175 3804
refl 35174
law 35177
subst 35176 193 219 13116 35178
= 34769 13120
refl 34766
law 35181
subst 35180 193 219 13116 35182
subst 35138 35174 35139 35179 35183
subst 35138 35139 34955 35173 35184
refl 35135
law 35186
subst 35137 34766 34955 35185 35187
* 1 34769
= 34770 35189
refl 34767
law 35191
subst 35190 193 219 13116 35192
subst 34952 35135 34956 35188 35193
subst 34952 34956 34764 35134 35194
refl 34768
law 35196
subst 34951 34767 34764 35195 35197
subst 34773 34933 34774 34950 35198
subst 34773 34774 34765 34932 35199
subst 34772 34768 34765 35200 35197
+ 51 34953
* 13131 35202
+ 51 34957
* 13133 35204
= 35205 1
+ 1 34962
+ 51 35207
+ 35202 35208
+ 5 34964
+ 51 35210
+ 35204 35211
= 35212 1
+ 34953 35208
+ 51 35214
+ 34957 35211
+ 51 35216
= 35217 219
= 35216 1
+ 34750 35208
+ 1 35220
+ 591 35211
+ 5 35222
= 35223 8
= 35222 1
+ 34750 35207
+ 51 35226
+ 591 35210
+ 51 35228
= 35229 219
= 35228 1
spec 34986 34962 34987
subst 35231 34980 34762 34991 35232
refl 35227
law 35234
subst 35230 35226 34762 35233 35235
spec 34822 35207 34829
subst 35225 35227 34790 35236 35237
refl 35221
law 35239
subst 35224 35220 34790 35238 35240
spec 34993 35208 34994
subst 35219 35221 34791 35241 35242
subst 35219 34791 34764 34792 35243
refl 35215
law 35245
subst 35218 35214 34764 35244 35246
+ 35204 1
+ 51 34992
= 35248 35249
spec 13041 34953 13042
spec 35250 35208 35251
subst 35213 35215 34765 35247 35252
* 51 35202
* 219 35202
+ 35254 35255
* 51 35204
* 3803 35204
+ 35257 35258
= 35259 1
+ 35202 35255
+ 35204 35258
= 35262 35248
= 35258 1
+ 1 34758
+ 35202 35265
+ 5 34775
+ 35204 35267
= 35268 1
+ 34953 35265
+ 51 35270
+ 34957 35267
+ 51 35272
= 35273 219
= 35272 1
+ 34750 35265
+ 1 35276
+ 591 35267
+ 5 35278
= 35279 8
spec 34986 34758 34987
refl 35277
law 35282
subst 35280 35276 34962 35281 35283
spec 34993 35265 34994
subst 35275 35277 35207 35284 35285
refl 35271
law 35287
subst 35274 35270 35207 35286 35288
spec 35250 35265 35251
subst 35269 35271 35208 35289 35290
* 1 35202
+ 35254 35292
* 5 35204
+ 35257 35294
= 35295 1
+ 35202 35292
+ 35204 35294
= 35298 35248
= 35294 1
+ 52 35035
+ 31612 35037
= 35302 1
+ 1 35035
+ 5 35037
= 35305 8
refl 35304
law 35307
subst 35306 35035 34758 35044 35308
+ 1 35037
= 35302 35310
refl 35301
law 35312
subst 35311 52 1 31672 35313
subst 35303 35304 35265 35309 35314
spec 31679 34953 31680
subst 35300 35301 35265 35315 35316
refl 35297
law 35318
subst 35299 35292 35265 35317 35319
+ 1 35294
= 35295 35321
= 35257 1
+ 13055 35076
+ 13055 35078
= 35325 1
+ 51 35076
+ 51 35078
= 35328 219
refl 35327
law 35330
subst 35329 35076 34953 35104 35331
= 35325 35108
refl 35324
law 35334
subst 35333 13055 51 13066 35335
subst 35326 35327 35202 35332 35336
spec 13071 34953 13077
subst 35323 35324 35202 35337 35338
refl 35293
law 35340
subst 35322 35254 35202 35339 35341
subst 35296 35297 35266 35320 35342
spec 3806 35202 35131
subst 35264 35293 35266 35343 35344
subst 35264 35266 35208 35291 35345
refl 35261
law 35347
subst 35263 35255 35208 35346 35348
+ 1 35258
= 35259 35350
refl 35256
law 35352
subst 35351 35254 35202 35339 35353
subst 35260 35261 35209 35349 35354
* 13133 1
+ 55 3804
= 35356 35357
spec 3807 219 3808
spec 35358 35202 35359
subst 35206 35256 35209 35355 35360
subst 35206 35209 34765 35253 35361
* 193 1
s 35363
* 13131 35364
* 13133 34755
= 35366 35356
= 34755 1
+ 34953 51
+ 34957 51
= 35370 1
+ 51 34750
+ 1 35372
spec 12705 34750 12707
+ 34750 51
+ 1 35375
+ 591 51
+ 5 35377
= 35378 8
= 34820 35155
spec 15 34750 3726
spec 35380 51 35381
refl 35376
law 35383
subst 35379 35375 35372 35382 35384
spec 34993 51 34994
subst 35371 35376 35373 35385 35386
subst 35371 35373 35202 35374 35387
s 34953
= 1 35370
+ 34953 0
s 35391
+ 34957 0
s 35393
= 35394 193
add0 34953
law 35396
refl 35392
law 35398
subst 35395 35391 34953 35397 35399
addS 34953 0
law 35401
subst 35371 35392 35389 35400 35402
refl 35369
law 35404
subst 35390 35369 35389 35403 35405
= 34755 193
= 34754 1
* 219 1
* 3803 5
= 35410 1
+ 55 34750
+ 452 591
= 35413 35155
refl 35412
law 35415
subst 35414 55 1 12767 35416
spec 3806 1 35131
subst 35411 35412 34953 35417 35418
= 34754 64
refl 35363
law 35421
subst 35420 193 219 13116 35422
subst 35408 35409 34953 35419 35423
refl 35364
law 35425
subst 35407 35363 34953 35424 35426
subst 35368 35389 35369 35406 35427
subst 35368 35369 35202 35388 35428
refl 35365
law 35430
subst 35367 35364 35202 35429 35431
* 1 34755
= 34756 35433
s 193
= 21921 1
+ 219 51
+ 3803 51
= 35438 1
spec 13040 51 13043
subst 35439 13144 13131 13149 35440
s 219
= 1 35438
+ 219 0
s 35444
+ 3803 0
s 35446
= 35447 193
add0 219
law 35449
refl 35445
law 35451
subst 35448 35444 219 35450 35452
addS 219 0
law 35454
subst 35439 35445 35442 35453 35455
refl 35437
law 35457
subst 35443 35437 35442 35456 35458
= 21921 193
refl 35435
law 35461
subst 35460 193 219 13116 35462
subst 35436 35442 35437 35459 35463
subst 35436 35437 13131 35441 35464
* 35435 35364
refl 35466
law 35467
subst 35434 35435 13131 35465 35468
subst 34757 35365 35203 35432 35469
subst 34757 35203 34765 35362 35470
subst 34757 34765 34768 35201 35471
subst 34753 193 5 21770 35472
mp 34746 34747 35473
intro 35474
mp 34743 3726 35475
intro 35476
gen 35477
mp 196 34736 35478
intro 35479
dne 35480
intro 35481
gen 35482
mp 599 34734 35483
intro 35484
imp 579 89
all 35486
= 30589 17
imp 35488 89
all 35489
imp 35490 89
imp 35491 89
imp 829 35492
imp 35493 89
imp 35494 89
all 35495
imp 35496 89
* 193 5
spec 248 35498 3726
spec 35497 17 35499
imp 837 89
all 35501
imp 35502 89
spec 35501 1 3726
imp 30596 837
* 627 1
+ 35506 5
= 35507 750
imp 35508 89
all 35509
imp 35510 89
imp 35511 89
imp 28443 35512
imp 35513 89
imp 35514 28452
all 35515
= 572 757
imp 35517 89
all 35518
imp 35519 89
imp 35520 89
imp 476 35521
imp 35522 89
= 757 478
imp 35524 89
all 35525
imp 35526 89
imp 35527 89
imp 476 35528
imp 35529 89
imp 35523 35530
all 35531
all 35532
spec 583 112 3726
spec 35533 17 35534
spec 35516 5 35535
spec 35505 1 35536
mp 579 35537 3726
mp 485 35504 35538
intro 35539
mp 35503 3726 35540
intro 35541
gen 35542
mp 35487 35500 35543
intro 35544
dne 35545
gen 35546
gen 35547
gen 35548
mp 590 35485 35549
intro 35550
mp 578 3726 30735
intro 35552
dne 35553
mp 476 3726 35554
mp 576 3726 3726
intro 35556
intro 35557
mp 578 3726 35558
intro 35559
dne 35560
spec 706 1 3726
= 1 30748
subst 35563 572 127 3726 30756
subst 6204 572 478 30757 35564
mp 479 35562 35565
intro 35566
mp 708 3726 35567
intro 35568
gen 35569
mp 575 35561 35570
intro 35571
dne 35572
mp 482 35555 35573
intro 35574
intro 35575
gen 35576
gen 35577
gen 35578
gen 35579
mp 584 35551 35580
intro 35581
imp 2095 556
imp 223 35583
all 35584
imp 35585 560
imp 35586 89
imp 35587 89
imp 223 35588
imp 35589 89
imp 35590 89
all 35591
imp 35592 89
imp 568 35593
all 35594
imp 2138 556
imp 223 35596
all 35597
imp 35598 200
imp 35599 89
imp 35600 89
imp 223 35601
imp 35602 89
imp 35603 89
all 35604
imp 35605 89
ind 568
= 59 168
imp 35608 89
all 35609
imp 35610 89
imp 2138 35611
imp 223 35612
all 35613
imp 102 89
imp 35614 35615
imp 35616 89
imp 35617 89
imp 229 35618
imp 35619 89
spec 35604 193 3726
mp 229 3726 33990
spec 19987 0 20668
mp 223 35623 3726
mp 2138 35624 3726
mp 2134 21897 35625
intro 35626
dne 35627
intro 35628
intro 35629
gen 35630
mp 35614 3726 35631
mp 102 35632 30571
intro 35633
mp 35617 35622 35634
intro 35635
mp 35620 35621 35636
intro 35637
mp 35606 35607 35638
imp 22059 556
imp 223 35640
all 35641
imp 35642 21797
imp 35643 89
imp 35644 89
imp 223 35645
imp 35646 89
imp 35647 89
all 35648
imp 35649 89
* 5 168
= 219 35651
imp 35652 89
all 35653
imp 35654 89
* 17 231
= 59 35656
imp 35657 89
all 35658
imp 35659 89
imp 2095 35660
imp 223 35661
all 35662
= 113 35651
imp 35664 89
all 35665
imp 35666 89
imp 35667 89
imp 35663 35668
imp 35669 89
imp 35670 89
imp 35655 35671
imp 35672 89
spec 35648 13120 3726
spec 527 6 25675
mp 223 35675 3726
mp 2091 35676 22093
mp 35655 3726 35677
= 1 168
imp 35679 89
= 70 112
imp 35681 89
all 35682
imp 35683 89
= 70 148
imp 35685 89
all 35686
imp 35687 89
imp 35684 35688
spec 540 1 3726
spec 539 5 35690
spec 35689 168 35691
imp 614 662
imp 223 35693
spec 35694 1 3726
mp 223 35695 3726
spec 216 17 33315
spec 209 168 33313
mp 2095 35698 3726
mp 35680 35699 3726
mp 235 35697 35700
mp 552 35696 35701
mp 556 35692 35702
mp 35660 3726 35703
intro 35704
= 64 35651
spec 35658 5 3726
= 13492 35656
subst 1748 1 168 3726 4070
* 1 231
= 236 35710
spec 66 168 3726
spec 35711 5 35712
subst 35708 168 1 35709 35713
mp 35706 35707 35714
intro 35715
mp 35660 3726 35716
intro 35717
mp 35680 35705 35718
intro 35719
dne 35720
intro 35721
intro 35722
gen 35723
mp 35663 3726 35724
= 8 35651
imp 35726 89
all 35727
imp 35728 89
spec 19252 1 19253
spec 19822 13120 35730
mp 121 35731 3726
spec 547 1 3726
spec 546 6 35733
mp 2091 35734 22093
mp 35729 35732 35735
mp 35667 35725 35736
intro 35737
mp 35670 35678 35738
intro 35739
mp 35673 35674 35740
intro 35741
intro 35742
mp 121 3726 3726
intro 35744
intro 35745
mp 561 3726 35746
intro 35747
dne 35748
mp 121 35743 35749
intro 35750
mp 559 3726 3726
intro 35752
intro 35753
mp 561 3726 35754
intro 35755
dne 35756
mp 559 35751 35757
intro 35758
mp 562 3726 3726
intro 35760
intro 35761
mp 564 3726 35762
intro 35763
dne 35764
mp 562 35759 35765
intro 35766
mp 564 3726 29909
intro 35768
dne 35769
mp 223 35767 35770
intro 35771
mp 565 35772 3726
mp 35650 3726 35773
intro 35774
gen 35775
mp 567 3726 35776
intro 35777
dne 35778
intro 35779
gen 35780
mp 35595 35639 35781
gen 35782
mp 570 35582 35783
intro 35784
+ 12250 1
= 35786 69
imp 35787 89
all 35788
imp 35789 89
= 25 12250
imp 35791 89
all 35792
imp 35793 89
= 113 12252
imp 35795 89
all 35796
imp 35797 89
= 19171 5
imp 35799 89
all 35800
imp 35801 89
imp 35802 121
imp 35798 35803
spec 19823 31612 19824
spec 35804 59 35805
= 5 31612
imp 402 121
spec 110 5 3726
spec 35808 31612 35809
= 1 12250
refl 31612
law 35812
subst 35811 31612 5 26621 35813
mp 35807 35810 35814
mp 35794 35806 35815
= 19171 148
imp 35817 89
all 35818
imp 35819 89
imp 223 35820
imp 20091 35821
all 20097
= 2244 112
imp 35824 89
all 35825
imp 35826 89
= 18616 148
imp 35828 89
all 35829
imp 35830 89
imp 108 35831
imp 35827 35832
all 35833
all 35834
spec 157 5 3726
spec 35835 5 35836
spec 35823 51 35837
spec 35822 1 35838
mp 29940 35839 29942
mp 223 35840 3726
mp 35790 35816 35841
intro 35842
gen 35843
gen 35844
mp 548 35785 35845
intro 35846
= 12272 279
imp 35848 89
all 35849
imp 35850 89
* 112 64
= 35852 69
spec 35849 64 3726
* 127 2139
= 35855 1
* 313 5
* 395 17
= 35858 13492
refl 35857
law 35860
subst 35859 313 17 3726 35861
= 1 35858
spec 26289 5 26821
subst 35863 35857 35852 35864 35861
subst 35856 35857 69 35862 35865
mp 35853 35854 35866
intro 35867
mp 35851 3726 35868
intro 35869
gen 35870
mp 532 3726 35871
intro 35872
dne 35873
intro 35874
gen 35875
gen 35876
gen 35877
mp 541 35847 35878
intro 35879
+ 13055 1
= 35881 69
imp 35882 89
all 35883
imp 35884 89
= 219 13055
imp 35886 89
all 35887
imp 35888 89
= 35881 5
imp 35890 89
all 35891
imp 35892 89
imp 35893 223
imp 35889 35894
spec 19988 13055 19989
spec 35895 59 35896
= 51 13055
= 51 1
imp 35899 223
spec 110 51 3726
spec 35900 13055 35901
= 1 13055
refl 13055
law 35904
subst 35903 13055 51 13066 35905
mp 35898 35902 35906
mp 35889 35897 35907
= 35881 148
imp 35909 89
all 35910
imp 35911 89
imp 223 35912
imp 274 35913
= 14168 395
imp 35915 89
all 35916
imp 35917 89
imp 108 35918
imp 610 35919
all 35920
spec 31179 5 31180
spec 35921 51 35922
spec 35914 1 35923
mp 301 35924 3726
mp 223 35925 3726
mp 35885 35908 35926
intro 35927
intro 35928
gen 35929
gen 35930
mp 529 35880 35931
intro 35932
= 51 459
imp 35934 89
all 35935
imp 35936 89
imp 35937 89
imp 457 35938
imp 35939 89
= 51 478
imp 35941 89
all 35942
imp 35943 89
imp 35944 89
imp 476 35945
imp 35946 89
s 1969
+ 35948 1
= 35949 491
imp 35950 89
all 35951
imp 35952 89
+ 496 1969
= 51 35954
imp 35955 89
all 35956
imp 35957 89
imp 35958 89
imp 35953 35959
imp 35960 89
imp 35947 35961
imp 470 35962
all 35963
all 35964
imp 35940 89
imp 35965 35966
imp 35967 89
imp 35968 89
imp 35940 35969
imp 35970 89
imp 35971 89
all 35972
imp 35973 89
spec 518 51 3726
s 13055
= 451 35976
imp 35977 89
all 35978
imp 35979 89
* 1 35976
+ 35981 51
= 51 35982
imp 35983 89
all 35984
imp 35985 89
imp 35986 89
imp 35980 35987
imp 35988 89
* 168 51
s 35990
= 7 35991
imp 35992 89
all 35993
imp 35994 89
* 1 35991
+ 35996 5
= 51 35997
imp 35998 89
all 35999
imp 36000 89
imp 36001 89
imp 35995 36002
imp 36003 89
s 1921
+ 36005 1
* 489 51
s 36007
= 36006 36008
imp 36009 89
all 36010
imp 36011 89
* 1 36008
+ 36013 1921
= 51 36014
imp 36015 89
all 36016
imp 36017 89
imp 36018 89
imp 36012 36019
imp 36020 89
imp 36004 36021
imp 470 36022
all 36023
all 36024
imp 35989 89
imp 36025 36026
imp 36027 89
imp 36028 89
imp 35989 36029
imp 36030 89
spec 35972 51 3726
+ 450 0
= 36033 35976
spec 35978 0 3726
= 36033 1
= 1 35976
= 35976 1
= 35976 193
refl 35976
law 36040
subst 36039 13055 51 13066 36041
subst 36038 450 3778 3828 36042
subst 36037 35976 3778 36043 36041
+ 3778 0
add0 3778
law 36046
= 36033 3858
refl 36033
law 36049
subst 36048 450 3778 3828 36050
subst 36036 36045 3778 36047 36051
subst 36036 3778 35976 36044 36052
mp 36034 36035 36053
intro 36054
mp 35980 3726 36055
* 0 35976
+ 36057 51
= 51 36058
spec 35984 0 3726
= 1 36058
= 36058 1
= 36058 3775
= 36057 1
* 0 3778
spec 49 3778 3726
= 36057 48
refl 36057
law 36068
subst 36067 35976 3778 36043 36069
subst 36064 36065 0 36066 36070
refl 36058
law 36072
subst 36063 36057 0 36071 36073
subst 36062 4738 51 4739 36074
subst 36061 36058 51 36075 36073
mp 36059 36060 36076
intro 36077
mp 35986 36056 36078
intro 36079
mp 35989 3726 36080
mp 36025 3726 30004
mp 35989 36082 36080
intro 36083
mp 36028 36081 36084
intro 36085
mp 36031 36032 36086
intro 36087
mp 35974 35975 36088
intro 36089
gen 36090
mp 521 35933 36091
intro 36092
imp 325 89
all 36094
spec 8303 5 8304
spec 282 1 3726
imp 1328 2569
= 18484 359
imp 36099 89
all 36100
imp 36101 89
imp 36102 89
imp 278 36103
imp 36104 89
imp 610 36105
imp 36106 89
imp 36098 36107
imp 36108 89
imp 36109 281
imp 1518 36110
= 18616 750
imp 36112 89
imp 18030 36113
imp 36114 89
imp 36115 89
all 36116
imp 36117 89
imp 2230 36118
imp 36119 89
imp 18614 36120
imp 36121 89
imp 1446 2566
= 25781 750
imp 36124 89
all 36125
imp 36126 89
imp 36127 89
imp 394 36128
imp 36129 89
imp 2230 36130
imp 36131 89
imp 36123 36132
imp 36133 89
imp 36134 397
imp 36122 36135
all 36136
imp 268 2563
= 314 757
imp 36139 89
all 36140
imp 36141 89
imp 36142 89
imp 253 36143
imp 36144 89
imp 274 36145
imp 36146 89
imp 36138 36147
imp 36148 89
imp 36149 20131
imp 3348 36150
all 36151
all 36152
spec 425 112 3726
spec 36153 17 36154
spec 36137 5 36155
spec 36111 1 36156
mp 291 36157 3726
mp 325 36158 3726
mp 255 36097 36159
intro 36160
mp 20054 3726 36161
intro 36162
gen 36163
mp 36095 36096 36164
intro 36165
dne 36166
intro 36167
gen 36168
gen 36169
gen 36170
mp 449 36093 36171
intro 36172
+ 34081 1
= 36174 148
imp 36175 89
all 36176
imp 36177 89
= 432 34081
imp 36179 89
all 36180
imp 36181 89
= 1291 29613
imp 36183 89
all 36184
imp 36185 89
+ 29613 1
= 36187 5
imp 36188 89
all 36189
imp 36190 89
= 1291 5
imp 36192 89
all 36193
imp 36194 89
imp 36191 36195
imp 36186 36196
= 26722 17
imp 36198 89
all 36199
imp 36200 89
= 26722 5
imp 36202 89
all 36203
imp 36204 89
imp 108 36205
imp 36201 36206
all 36207
spec 125 33427 3726
spec 36208 19681 36209
spec 36197 70 36210
+ 146 51
+ 36212 1
= 36213 34081
imp 36214 89
all 36215
imp 36216 89
= 432 36212
imp 36218 89
all 36219
imp 36220 89
+ 1289 51
= 1291 36222
imp 36223 89
all 36224
imp 36225 89
+ 36222 1
= 36227 5
imp 36228 89
all 36229
imp 36230 89
imp 36231 36195
imp 36226 36232
+ 148 51
spec 36208 36234 36209
spec 36233 19681 36235
= 33427 36234
= 431 1
imp 36238 36195
spec 110 33427 3726
spec 36239 36234 36240
= 1 36212
= 36212 1
spec 34270 51 34271
= 36212 3775
refl 36234
law 36246
subst 36245 148 1921 32885 36247
subst 36243 33634 33447 36244 36248
subst 36242 36234 33447 36249 36247
+ 26261 51
= 1 36251
= 36251 1
+ 26261 0
s 36254
= 36255 193
add0 1921
law 36257
refl 33640
law 36259
subst 36256 33639 1921 36258 36260
addS 1921 0
law 36262
subst 36253 33640 36005 36261 36263
refl 33634
law 36265
subst 36252 33634 36005 36264 36266
= 431 193
refl 33427
law 36269
subst 36268 148 1921 32885 36270
subst 36238 36005 33634 36267 36271
subst 36238 33634 33447 36244 36272
subst 36238 33447 36234 36250 36273
mp 36237 36241 36274
mp 36221 36236 36275
+ 146 17
+ 36277 1
= 36278 34081
imp 36279 89
all 36280
imp 36281 89
= 36213 36277
imp 36283 89
all 36284
imp 36285 89
+ 1289 112
= 36227 36287
imp 36288 89
all 36289
imp 36290 89
+ 36287 1
= 36292 5
imp 36293 89
all 36294
imp 36295 89
imp 36296 36231
imp 36291 36297
+ 25430 51
+ 36299 1
= 36300 17
imp 36301 89
all 36302
imp 36303 89
= 36300 5
imp 36305 89
all 36306
imp 36307 89
imp 108 36308
imp 36304 36309
all 36310
+ 148 5
spec 125 36234 3726
spec 36311 36312 36313
spec 36298 19681 36314
= 147 146
imp 36316 89
all 36317
imp 36318 89
= 20073 1289
imp 36320 89
all 36321
imp 36322 89
= 36227 26218
imp 36324 89
all 36325
imp 36326 89
imp 223 36327
imp 36323 36328
+ 25430 1
= 36330 25430
imp 36331 89
all 36332
imp 36333 89
+ 25430 17
+ 36335 1
+ 25430 5
= 36336 36337
imp 36338 89
all 36339
imp 36340 89
imp 108 36341
imp 36334 36342
all 36343
= 2788 112
imp 36345 89
all 36346
imp 36347 89
+ 2787 17
+ 36349 1
= 36350 135
imp 36351 89
all 36352
imp 36353 89
imp 108 36354
imp 36348 36355
all 36356
all 36357
spec 144 148 3726
spec 36358 148 36359
spec 36344 51 36360
spec 36329 5 36361
spec 92 148 3726
mp 36319 36362 36363
mp 301 36364 3726
mp 36286 36315 36365
= 36312 19681
= 36277 1
imp 36368 36296
spec 110 36312 3726
spec 36369 19681 36370
= 1 34081
subst 36372 19681 34399 34548 34546
+ 1921 5
spec 34270 5 34271
= 36277 42
refl 36312
law 36377
subst 36376 148 1921 32885 36378
subst 36368 36374 34399 36375 36379
subst 36368 34399 19681 36373 36380
mp 36367 36371 36381
mp 36282 36366 36382
mp 36217 36276 36383
mp 36182 36211 36384
= 36187 395
imp 36386 89
all 36387
imp 36388 89
imp 121 36389
imp 20515 36390
* 1001 17
+ 36392 1
= 36393 19124
imp 36394 89
all 36395
imp 36396 89
imp 108 36397
imp 20525 36398
all 36399
* 3167 17
+ 36401 1
= 36402 148
imp 36403 89
all 36404
imp 36405 89
imp 108 36406
imp 20538 36407
all 36408
all 36409
spec 157 231 3726
spec 36410 17 36411
spec 36400 5 36412
spec 36391 1 36413
mp 430 36414 3726
mp 108 36415 3726
mp 36178 36385 36416
intro 36417
intro 36418
intro 36419
gen 36420
gen 36421
gen 36422
gen 36423
mp 443 36173 36424
intro 36425
imp 36109 284
imp 1518 36427
imp 610 36428
imp 36134 400
imp 36122 36430
imp 2230 36431
all 36432
imp 36149 20134
imp 3348 36434
imp 274 36435
all 36436
all 36437
spec 419 112 3726
spec 36438 17 36439
spec 36433 5 36440
spec 36429 1 36441
mp 274 36442 13930
mp 291 36443 3726
mp 325 36444 3726
mp 257 36445 20426
intro 36446
dne 36447
mp 255 3726 36448
intro 36449
spec 3 1 3726
= 279 1
* 0 5
spec 49 5 3726
= 279 13492
refl 69
law 36456
subst 36455 17 0 3726 36457
subst 36452 36453 0 36454 36458
subst 13389 69 0 36459 13394
subst 13383 2 1 36451 36460
subst 13383 1 112 28304 36461
mp 255 3726 36462
intro 36463
mp 5162 36450 36464
intro 36465
dne 36466
intro 36467
intro 36468
gen 36469
gen 36470
gen 36471
gen 36472
mp 426 36426 36473
intro 36474
mp 274 27972 3726
= 687 127
imp 36477 89
imp 18471 36478
imp 36479 89
= 18031 750
imp 36481 89
imp 18030 36482
imp 36483 89
imp 5131 89
imp 1766 36485
imp 25422 28206
imp 27989 36487
spec 28017 1 28067
spec 36488 17 36489
mp 27980 36490 3726
mp 28159 36491 3726
mp 5131 3726 3726
intro 36493
intro 36494
mp 36486 36492 36495
intro 36496
dne 36497
subst 36484 5 17 36498 3726
intro 36499
mp 28159 36500 28223
mp 390 3726 36501
intro 36502
gen 36503
mp 28153 3726 36504
intro 36505
dne 36506
intro 36507
mp 28154 36508 28237
intro 36509
mp 18471 36510 28245
intro 36511
mp 610 28257 3726
mp 28157 36512 36513
intro 36514
mp 281 36515 28096
intro 36516
mp 278 36517 28104
intro 36518
mp 284 36519 3726
mp 36480 3726 36520
intro 36521
gen 36522
mp 286 36476 36523
intro 36524
dne 36525
intro 36526
intro 36527
intro 36528
gen 36529
gen 36530
gen 36531
gen 36532
mp 420 36475 36533
intro 36534
= 359 193
imp 36536 89
all 36537
spec 224 127 3726
imp 2325 223
imp 31154 36540
spec 19988 168 19989
spec 36541 127 36542
imp 97 229
spec 175 0 3726
spec 36544 17 36545
mp 13920 36546 13925
mp 22053 36543 36547
intro 28221
intro 36549
mp 389 3726 36550
intro 36551
dne 36552
mp 384 36548 36553
mp 2230 36539 36554
imp 401 89
imp 12057 36556
imp 36557 89
* 193 127
+ 36559 112
= 36560 750
imp 36561 89
imp 9992 36562
imp 36563 89
* 193 17
+ 36565 5
= 36566 750
imp 36567 89
imp 173 36568
imp 36569 89
imp 18639 6204
imp 19243 36571
spec 214 127 3726
spec 36572 17 36573
= 380 168
imp 36575 89
all 36576
imp 36577 89
+ 33091 17
= 36579 757
+ 58 127
= 36581 757
imp 36582 614
imp 36580 36583
imp 36578 36584
= 358 231
imp 36586 89
all 36587
imp 36588 89
+ 34235 112
= 36590 902
+ 34737 359
= 36592 902
imp 36593 204
imp 36591 36594
imp 36589 36595
all 36596
= 1589 357
imp 36598 89
all 36599
imp 36600 89
+ 19681 127
= 36602 935
= 800 935
imp 36604 204
imp 36603 36605
imp 36601 36606
all 36607
all 36608
= 366 1469
= 369 1469
imp 36611 204
imp 36610 36612
imp 364 36613
all 36614
all 36615
all 36616
all 36617
spec 378 750 3726
spec 36618 1 36619
spec 30859 5 36620
spec 36609 112 36621
spec 36597 17 36622
spec 36585 127 36623
mp 173 36624 3726
mp 36567 36625 3726
mp 36561 36626 3726
mp 35827 36574 36627
= 1589 168
imp 36629 89
all 36630
imp 36631 89
+ 31001 127
= 36633 757
+ 58 17
= 36635 757
imp 36636 18639
imp 36634 36637
imp 36632 36638
= 1477 231
imp 36640 89
all 36641
imp 36642 89
+ 34235 359
= 36644 902
+ 34737 112
= 36646 902
imp 36647 204
imp 36645 36648
imp 36643 36649
all 36650
= 6131 357
imp 36652 89
all 36653
imp 36654 89
+ 19681 750
= 36656 935
imp 36657 36605
imp 36655 36658
all 36659
all 36660
spec 30859 112 36620
spec 36661 5 36662
spec 36651 127 36663
spec 36639 17 36664
mp 9992 36665 3726
mp 36561 36666 3726
mp 36567 36667 3726
mp 19192 36628 36668
mp 12057 3726 36669
+ 36559 5
= 36560 36671
= 12730 42
imp 36673 12057
spec 30784 5 30785
spec 36674 36559 36675
= 36633 1
= 36579 36635
subst 2566 127 17 36669 19310
refl 36566
law 36680
subst 36678 17 127 36679 36681
= 1 36579
subst 36683 36566 750 3726 36681
subst 23050 36566 36671 36682 36684
subst 36677 750 36671 36685 3726
mp 36672 36676 36686
mp 401 36670 36687
intro 36688
intro 36689
mp 36567 3726 3726
intro 36691
intro 36692
mp 36569 3726 36693
intro 36694
dne 36695
mp 36567 36690 36696
intro 36697
mp 173 3726 3726
intro 36699
intro 36700
mp 36569 3726 36701
intro 36702
dne 36703
mp 173 36698 36704
intro 36705
+ 1209 17
= 36707 757
imp 36708 89
imp 16838 36709
imp 36710 89
subst 36711 359 193 3726 3726
mp 36570 36706 36712
intro 36713
mp 36561 3726 3726
intro 36715
intro 36716
mp 36563 3726 36717
intro 36718
dne 36719
mp 36561 36714 36720
intro 36721
mp 9992 3726 3726
intro 36723
intro 36724
mp 36563 3726 36725
intro 36726
dne 36727
mp 9992 36722 36728
intro 36729
+ 20719 127
= 36731 757
imp 36732 89
imp 12924 36733
imp 36734 89
subst 36735 359 193 3726 3726
mp 36564 36730 36736
mp 36558 3726 36737
intro 36738
gen 36739
mp 36538 36555 36740
intro 36741
dne 36742
intro 36743
intro 36744
gen 36745
gen 36746
gen 36747
gen 36748
gen 36749
gen 36750
mp 413 36535 36751
intro 36752
s 30788
+ 36754 1
= 36755 30788
imp 36756 89
all 36757
imp 36758 89
spec 181 366 3726
+ 30803 1
= 36761 30788
imp 36762 89
all 36763
imp 36764 89
= 36755 30803
imp 36766 89
all 36767
imp 36768 89
+ 27740 359
s 36770
+ 36771 1
+ 36392 127
= 36772 36773
imp 36774 89
all 36775
imp 36776 89
+ 36773 1
= 36778 5
imp 36779 89
all 36780
imp 36781 89
= 36772 5
imp 36783 89
all 36784
imp 36785 89
imp 36782 36786
imp 36777 36787
* 3167 127
+ 36789 750
s 36790
+ 36791 1
= 36792 17
imp 36793 89
all 36794
imp 36795 89
= 36792 5
imp 36797 89
all 36798
imp 36799 89
imp 108 36800
imp 36796 36801
all 36802
s 366
spec 125 36804 3726
spec 36803 369 36805
spec 36788 366 36806
+ 27387 360
+ 36808 1
= 36809 30803
imp 36810 89
all 36811
imp 36812 89
= 36755 36808
imp 36814 89
all 36815
imp 36816 89
+ 27740 1001
= 36772 36818
imp 36819 89
all 36820
imp 36821 89
+ 36818 1
= 36823 5
imp 36824 89
all 36825
imp 36826 89
imp 36827 36786
imp 36822 36828
+ 365 357
spec 36803 36830 36805
spec 36829 369 36831
+ 27387 357
+ 36833 1
= 36834 36808
imp 36835 89
all 36836
imp 36837 89
= 36755 36833
imp 36839 89
all 36840
imp 36841 89
+ 27740 360
= 36772 36843
imp 36844 89
all 36845
imp 36846 89
+ 36843 1
= 36848 5
imp 36849 89
all 36850
imp 36851 89
imp 36852 36786
imp 36847 36853
+ 365 231
spec 36803 36855 36805
spec 36854 36830 36856
= 36804 36855
= 36754 1
imp 36859 36786
spec 110 36804 3726
spec 36860 36855 36861
= 1 36833
addS 365 112
law 36864
refl 36855
law 36866
subst 36863 36855 36804 36865 36867
mp 36858 36862 36868
mp 36842 36857 36869
+ 27387 1
= 36871 27387
imp 36872 89
all 36873
imp 36874 89
+ 27740 1
= 36876 27740
imp 36877 89
all 36878
imp 36879 89
+ 27740 5
= 36848 36881
imp 36882 89
all 36883
imp 36884 89
imp 12924 36885
imp 36880 36886
+ 36789 1
= 36888 36789
imp 36889 89
all 36890
imp 36891 89
+ 36789 17
+ 36893 1
+ 36789 5
= 36894 36895
imp 36896 89
all 36897
imp 36898 89
imp 108 36899
imp 36892 36900
all 36901
+ 29101 1
= 36903 112
imp 36904 89
all 36905
imp 36906 89
+ 29101 17
+ 36908 1
= 36909 135
imp 36910 89
all 36911
imp 36912 89
imp 108 36913
imp 36907 36914
all 36915
all 36916
spec 144 365 3726
spec 36917 365 36918
spec 36902 231 36919
spec 36887 357 36920
spec 92 365 3726
mp 36875 36921 36922
mp 364 36923 3726
mp 36838 36870 36924
mp 36817 36832 36925
+ 1182 1
= 36927 30803
imp 36928 89
all 36929
imp 36930 89
= 36809 1182
imp 36932 89
all 36933
imp 36934 89
= 36823 36392
imp 36936 89
all 36937
imp 36938 89
= 36393 5
imp 36940 89
all 36941
imp 36942 89
imp 36943 36827
imp 36939 36944
+ 36789 3167
+ 36946 1
= 36947 17
imp 36948 89
all 36949
imp 36950 89
= 36947 5
imp 36952 89
all 36953
imp 36954 89
imp 108 36955
imp 36951 36956
all 36957
spec 125 36830 3726
spec 36958 368 36959
spec 36945 369 36960
* 360 168
+ 36962 1
= 36963 1182
imp 36964 89
all 36965
imp 36966 89
= 36809 36962
imp 36968 89
all 36969
imp 36970 89
* 1001 231
= 36823 36972
imp 36973 89
all 36974
imp 36975 89
+ 36972 1
= 36977 5
imp 36978 89
all 36979
imp 36980 89
imp 36981 36827
imp 36976 36982
* 357 6
spec 36958 36984 36959
spec 36983 368 36985
= 36830 36984
= 36808 1
imp 36988 36827
spec 110 36830 3726
spec 36989 36984 36990
= 1 36962
mulS 357 5
law 36993
refl 36984
law 36995
subst 36992 36984 36830 36994 36996
mp 36987 36991 36997
mp 36971 36986 36998
= 36977 1590
imp 37000 89
all 37001
imp 37002 89
imp 16838 37003
imp 27739 37004
= 6131 3167
imp 37006 89
all 37007
imp 37008 89
= 36402 17925
imp 37010 89
all 37011
imp 37012 89
imp 108 37013
imp 37009 37014
all 37015
= 1415 112
imp 37017 89
all 37018
imp 37019 89
* 1414 17
+ 37021 1
= 37022 148
imp 37023 89
all 37024
imp 37025 89
imp 108 37026
imp 37020 37027
all 37028
all 37029
spec 157 357 3726
spec 37030 357 37031
spec 37016 6 37032
spec 37005 1 37033
mp 18886 37034 27773
mp 186 37035 3726
mp 36967 36999 37036
mp 36935 36961 37037
= 369 369
spec 36929 17 3726
mp 37039 37040 30917
intro 37041
mp 36931 37038 37042
mp 36813 36926 37043
mp 36769 36807 37044
= 369 366
= 30803 1
imp 37047 36782
spec 110 369 3726
spec 37048 366 37049
= 1 30788
refl 366
law 37052
subst 37051 366 359 3726 37053
subst 37047 359 366 37054 3726
mp 37046 37050 37055
mp 36765 37045 37056
mp 36759 36760 37057
intro 37058
mp 186 37059 20226
intro 37060
dne 37061
intro 37062
intro 37063
intro 37064
gen 37065
gen 37066
gen 37067
gen 37068
gen 37069
gen 37070
mp 379 36753 37071
intro 37072
imp 1748 89
spec 209 5 33313
imp 560 552
spec 206 5 3726
spec 37076 1 37077
mp 200 37078 3726
mp 204 37075 37079
spec 35808 1 35809
subst 1748 1 5 3726 4070
mp 104 37081 37082
mp 108 3726 37083
intro 37084
mp 37074 37080 37085
intro 37086
gen 37087
gen 37088
mp 356 37073 37089
intro 37090
imp 3216 89
all 37092
imp 37093 89
imp 223 37094
spec 266 5 3726
spec 37095 1 37096
mp 223 37097 21585
imp 36095 89
imp 36109 89
all 37100
imp 37101 89
spec 37100 1 3726
imp 284 36109
imp 400 36134
all 37105
imp 20134 36149
all 37107
all 37108
spec 329 112 3726
spec 37109 17 37110
spec 37106 5 37111
spec 37104 1 37112
mp 258 37113 3726
mp 325 37103 37114
intro 37115
mp 37102 3726 37116
intro 37117
gen 37118
mp 260 3726 37119
intro 37120
dne 37121
mp 37099 3726 37122
intro 37123
gen 37124
mp 263 37098 37125
intro 37126
dne 37127
mp 351 3726 37128
intro 37129
= 5 5
imp 191 37131
+ 59 17
= 37133 17
imp 37134 89
all 37135
imp 37136 89
imp 37137 89
imp 186 37138
imp 37139 89
imp 223 37140
imp 37141 89
imp 37132 37142
imp 37143 89
spec 349 5 3726
intro 16443
mp 37132 3726 37146
mp 223 21119 3726
mp 2531 37148 21126
intro 37149
dne 37150
intro 37151
mp 37141 37147 37152
intro 37153
mp 37144 37145 37154
intro 37155
mp 351 3726 37156
intro 37157
mp 192 37130 37158
intro 37159
dne 37160
gen 37161
gen 37162
mp 353 37091 37163
intro 37164
spec 4799 17 4800
imp 186 223
imp 2091 37167
spec 19988 193 19989
spec 37168 17 37169
spec 36544 1 36545
mp 97 37171 16846
mp 229 37170 37172
mp 253 37173 20434
mp 274 37166 37174
mp 13915 37175 16416
intro 37176
dne 37177
intro 37178
mp 312 3726 37179
mp 253 3726 20434
spec 316 5 3726
mp 255 37182 20429
intro 37183
mp 318 37181 37184
intro 37185
intro 37186
mp 322 37180 37187
intro 37188
intro 37189
gen 37190
gen 37191
gen 37192
gen 37193
mp 330 37165 37194
intro 37195
imp 1081 89
all 37197
imp 37198 89
imp 20127 89
all 37200
imp 37201 89
spec 37200 5 3726
imp 284 1518
imp 400 36122
all 37205
imp 20134 3348
all 37207
all 37208
spec 295 112 3726
spec 37209 17 37210
spec 37206 5 37211
spec 37204 1 37212
mp 258 37213 3726
mp 291 37203 37214
intro 37215
mp 37202 3726 37216
intro 37217
gen 37218
mp 260 3726 37219
intro 37220
dne 37221
mp 37199 3726 37222
intro 37223
gen 37224
mp 263 37098 37225
intro 37226
dne 37227
mp 308 3726 37228
intro 37229
+ 18399 1
= 37231 17
imp 37232 89
imp 336 37233
imp 37234 89
imp 37235 89
all 37236
imp 37237 89
imp 223 37238
imp 37239 89
imp 1902 37240
imp 37241 89
spec 306 0 3726
mp 37239 21869 37152
intro 37244
mp 37242 37243 37245
intro 37246
mp 308 3726 37247
intro 37248
mp 192 37230 37249
intro 37250
dne 37251
gen 37252
gen 37253
mp 310 37196 37254
intro 37255
mp 270 3726 37179
spec 285 1 3726
mp 258 37258 3726
intro 37259
intro 37260
mp 288 37257 37261
intro 37262
intro 37263
gen 37264
gen 37265
gen 37266
gen 37267
mp 296 37256 37268
intro 37269
imp 1077 89
all 37271
imp 37272 89
imp 18532 89
all 37274
imp 37275 89
+ 34737 5
= 37277 127
imp 37278 89
all 37279
imp 37280 89
imp 37281 89
imp 16814 37282
imp 37283 89
imp 37284 89
all 37285
spec 248 1 3726
spec 247 17 37287
+ 19681 1
= 37289 359
imp 37290 89
imp 33114 37291
imp 37292 89
imp 37293 89
all 37294
imp 37295 89
imp 37296 89
all 37297
imp 37298 89
+ 365 1
= 37300 750
imp 37301 89
imp 33196 37302
imp 37303 89
imp 37304 89
all 37305
imp 37306 89
imp 37307 89
all 37308
imp 37309 89
spec 37308 1 3726
imp 799 37279
imp 37312 89
spec 37294 5 3726
mp 37278 30961 3726
intro 37315
mp 37313 37314 37316
intro 37317
mp 37296 37311 37318
intro 37319
mp 37310 3726 37320
intro 37321
gen 37322
mp 37280 3726 37323
intro 37324
dne 37325
intro 37326
mp 37281 3726 3726
intro 37328
intro 37329
mp 37283 3726 37330
intro 37331
dne 37332
mp 37281 37327 37333
intro 37334
mp 16814 3726 3726
intro 37336
intro 37337
mp 37283 3726 37338
intro 37339
dne 37340
mp 16814 37335 37341
intro 37342
mp 37284 37343 3726
mp 37299 3726 37344
intro 37345
gen 37346
mp 37286 37288 37347
intro 37348
dne 37349
subst 37276 193 5 21770 37350
mp 37273 3726 37351
intro 37352
gen 37353
mp 196 34736 37354
intro 37355
dne 37356
intro 37357
gen 37358
gen 37359
mp 267 37270 37360
intro 37361
= 237 168
imp 37363 89
all 37364
imp 37365 89
imp 37366 89
imp 235 37367
imp 37368 89
imp 37369 89
all 37370
imp 37371 89
imp 247 37372
all 37373
= 37277 0
imp 37375 89
all 37376
imp 37377 89
imp 37378 89
imp 16814 37379
imp 37380 89
imp 37381 89
all 37382
imp 37383 89
ind 247
+ 58 0
= 37386 0
imp 37387 89
all 37388
imp 37389 89
imp 37390 89
imp 229 37391
imp 37392 89
spec 37382 0 3726
* 193 0
+ 37395 0
= 37396 0
spec 37388 0 3726
* 6 0
+ 37399 0
= 37400 1
mul0 193
law 37402
add0 37395
law 37404
subst 37401 37395 0 37403 37405
mp 37397 37398 37406
intro 37407
mp 37390 35622 37408
intro 37409
mp 37393 37394 37410
intro 37411
mp 37384 37385 37412
+ 368 5
= 37414 231
imp 37415 89
all 37416
imp 37417 89
imp 37418 89
imp 33114 37419
imp 37420 89
imp 37421 89
all 37422
imp 37423 89
mp 241 3726 3726
intro 37425
intro 37426
mp 243 3726 37427
intro 37428
dne 37429
+ 30790 5
= 37431 357
imp 37432 89
all 37433
imp 37434 89
imp 37435 89
imp 33196 37436
imp 37437 89
imp 37438 89
all 37439
imp 37440 89
= 6 231
imp 37442 89
= 28654 357
imp 37444 89
all 37445
imp 37446 89
+ 368 168
= 37448 231
imp 37449 89
all 37450
imp 37451 89
imp 37452 89
imp 37447 37453
imp 37454 89
spec 37439 6 3726
imp 3714 89
= 2097 5
imp 37458 89
all 37459
imp 37460 89
imp 37457 37461
imp 16838 37462
spec 210 6 3726
spec 37463 231 37464
mp 29948 37465 3726
mp 37443 37466 3726
mp 37447 3726 37467
+ 236 6
= 37469 168
spec 37450 1 3726
+ 365 168
= 37472 1
s 237
s 30778
= 37475 193
refl 37474
law 37477
subst 37476 237 17 3726 37478
addS 236 5
law 37480
subst 37473 37474 168 37479 37481
mp 37470 37471 37482
intro 37483
mp 37452 37468 37484
intro 37485
mp 37455 37456 37486
intro 37487
mp 37441 3726 37488
intro 37489
+ 368 0
= 37491 231
imp 37492 89
all 37493
imp 37494 89
imp 37495 89
imp 31154 37496
imp 37497 89
spec 37439 0 3726
spec 229 112 3726
mp 31154 3726 37500
* 231 193
+ 37502 0
= 37503 168
spec 37493 193 3726
+ 36984 0
= 37506 1
+ 236 231
= 36830 1
+ 64 1
+ 64 168
= 37510 37511
= 1 357
subst 35679 6 231 3726 4820
subst 37513 231 6 37514 20294
+ 58 6
refl 37516
law 37517
subst 37512 6 231 37515 37518
subst 37509 37469 168 37482 37519
mulS 231 1
law 37521
add0 37502
law 37523
subst 37507 37502 37508 37522 37524
subst 37507 37508 168 37520 37525
mp 37504 37505 37526
intro 37527
mp 37495 37501 37528
intro 37529
mp 37498 37499 37530
intro 37531
mp 37441 3726 37532
intro 37533
mp 37443 37490 37534
intro 37535
dne 37536
mp 37441 3726 37537
intro 37538
gen 37539
mp 240 37430 37540
intro 37541
dne 37542
intro 37543
mp 243 3726 30945
intro 37545
dne 37546
mp 235 37544 37547
mp 37424 3726 37548
intro 37549
gen 37550
mp 246 3726 37551
intro 37552
dne 37553
intro 37554
gen 37555
mp 37374 37413 37556
gen 37557
mp 249 37362 37558
intro 37559
gen 37172
mp 230 37560 37561
intro 37562
mp 192 21726 37150
intro 37564
gen 37565
mp 225 37563 37566
intro 37567
+ 3751 1
= 37569 13098
imp 37570 89
all 37571
imp 37572 89
= 3767 18
imp 37574 89
all 37575
imp 37576 89
imp 37577 19820
all 37578
spec 166 5 3726
spec 37579 1 37580
spec 164 51 37581
= 169 13098
imp 37583 89
all 37584
imp 37585 89
= 37569 168
imp 37587 89
all 37588
imp 37589 89
+ 3753 1
= 37591 231
imp 37592 89
all 37593
imp 37594 89
= 37591 5
imp 37596 89
all 37597
imp 37598 89
imp 16838 37599
imp 37595 37600
+ 12734 1
= 37602 17
imp 37603 89
all 37604
imp 37605 89
= 37602 5
imp 37607 89
all 37608
imp 37609 89
imp 108 37610
imp 37606 37611
all 37612
spec 125 13098 3726
spec 37613 6 37614
spec 37601 3775 37615
= 13098 6
imp 20399 37599
spec 110 13098 3726
spec 37618 6 37619
subst 35679 6 3803 20412 4820
subst 20399 3803 6 37621 20397
mp 37617 37620 37622
mp 37590 37616 37623
= 7 13098
imp 37625 89
all 37626
imp 37627 89
imp 186 16838
imp 36578 37629
spec 27586 193 27587
spec 37630 3775 37631
mp 173 37632 3726
= 193 3775
spec 22645 3775 22646
subst 13099 3775 219 13097 13114
subst 13095 219 3775 37636 13116
mp 37634 37635 37637
mp 37628 37633 37638
mp 37586 37624 37639
mp 37573 37582 37640
intro 37641
gen 37642
gen 37643
mp 218 37568 37644
intro 37645
spec 27586 1 27587
spec 16840 5 37647
spec 28931 1 28932
mp 108 37649 3726
mp 187 37650 3726
mp 186 37648 37651
mp 204 37652 3726
mp 29985 29986 37653
intro 37654
dne 37655
intro 37656
intro 37657
gen 37658
gen 37659
mp 215 37646 37660
intro 37661
spec 428 1 3726
+ 357 5
= 37664 1
= 1 133
refl 135
law 37667
subst 37666 135 17 3726 37668
subst 311 17 135 37669 16415
= 37664 128
+ 112 193
+ 127 6
= 1 37673
= 37673 1
+ 127 3803
= 37676 1
+ 51 3766
= 37678 219
spec 12731 1 12732
refl 3742
law 37681
subst 37679 113 3756 37680 37682
+ 127 219
+ 51 128
= 37684 37685
spec 31999 51 32000
spec 37686 1 37687
subst 37677 3742 12701 37683 37688
= 37673 128
refl 37672
law 37691
subst 37690 193 219 13116 37692
subst 37675 3741 12701 37689 37693
subst 37674 37672 12701 37694 37692
+ 12695 1
+ 12698 5
= 37697 1
+ 12698 1
= 37699 37685
spec 13041 112 13042
spec 37700 1 37701
subst 37698 3742 12701 37683 37702
= 37664 13
refl 380
law 37705
subst 37704 231 12695 12753 37706
subst 37665 37696 12701 37703 37707
subst 37665 12701 37672 37695 37708
subst 37671 193 5 21770 37709
subst 37665 135 17 37670 37710
mp 2318 37663 37711
intro 37712
mp 430 3726 37713
intro 37714
gen 37715
mp 196 21727 37716
intro 37717
dne 37718
mp 2321 3726 37719
intro 37720
= 112 113
subst 37722 0 1 21126 26658
subst 1766 25 5 3726 37723
mp 37 3726 37724
intro 37725
dne 37726
mp 2321 3726 37727
intro 37728
mp 192 37721 37729
intro 37730
dne 37731
mp 2321 3726 37732
intro 37733
gen 37734
mp 107 3726 37735
intro 37736
dne 37737
intro 37738
intro 37739
gen 37740
gen 37741
mp 211 37662 37742
intro 37743
= 8 168
imp 37745 89
all 37746
imp 37747 89
imp 1997 37748
all 37749
imp 206 37750
all 37751
imp 97 89
imp 37753 2138
all 37754
ind 206
mp 97 3726 16846
intro 37757
dne 37758
intro 37759
gen 37760
mp 37755 37756 37761
= 25 231
imp 37763 89
all 37764
imp 37765 89
spec 175 1 3726
spec 174 17 37767
imp 21797 614
spec 37769 1 3726
spec 16255 1 16256
mp 121 37771 3726
subst 2325 193 5 21770 37772
mp 2321 3726 37773
intro 37774
mp 560 37770 37775
mp 552 37768 37776
subst 22059 193 5 21770 37777
mp 37766 3726 37778
intro 37779
gen 37780
mp 196 21727 37781
intro 37782
dne 37783
mp 37748 3726 37784
intro 37785
spec 97 6 3726
subst 2095 0 1 21126 37787
mp 37748 3726 37788
intro 37789
mp 192 37786 37790
intro 37791
dne 37792
intro 37793
gen 37794
intro 37795
gen 37796
mp 37752 37762 37797
mp 207 37744 37798
intro 37799
= 193 0
imp 37801 89
= 6 193
imp 37803 89
all 37804
imp 37805 89
imp 37802 37806
imp 198 37807
all 37808
imp 1900 89
= 0 193
imp 37811 89
all 37812
imp 37813 89
imp 37810 37814
ind 198
mp 1900 3726 4793
intro 37817
dne 37818
intro 37819
mp 37815 37816 37820
= 193 193
spec 37804 1 3726
refl 193
law 37824
mp 37822 37823 37825
intro 37826
intro 37827
intro 37828
gen 37829
mp 37809 37821 37830
mp 199 37800 37831
intro 37832
mp 186 37648 3726
spec 110 1 3726
spec 109 5 37835
subst 331 5 1 3726 16443
mp 1748 37836 37837
mp 204 37834 37838
mp 29985 29986 37839
intro 37840
intro 37841
gen 37842
gen 37843
mp 190 37833 37844
intro 37845
nz 1
law 37847
+ 5 193
= 37849 13102
+ 1 6
= 37851 3858
imp 37852 2086
= 25949 13
= 168 5
imp 37854 37855
all 37856
spec 46 193 3726
spec 37857 0 37858
spec 37853 5 37859
+ 17 6
= 37861 1
= 1 20400
refl 13102
law 37864
subst 37863 13102 5 16373 37865
subst 34004 5 13102 37866 3726
+ 17 3803
= 37868 1
+ 17 219
= 37870 34013
spec 31843 51 31844
spec 37871 1 37872
subst 37869 12704 34001 34011 37873
= 37861 25
refl 37849
law 37876
subst 37875 193 219 13116 37877
subst 37862 12703 34001 37874 37878
subst 37862 34001 7 34023 37879
subst 37862 7 13102 37867 37880
mp 37850 37860 37881
mp 37801 37848 37882
mp 89 3726 37883
intro 37884
gen 37885
mp 179 3726 37886
intro 37887
dne 37888
intro 37889
gen 37890
mp 182 37846 37891
intro 37892
spec 36576 1 3726
= 20492 193
= 1 135
refl 25
law 37897
subst 37896 25 5 3726 37898
subst 331 5 25 37899 16443
= 20492 1
+ 51 42
s 25
= 1 20493
= 20493 1
+ 42 51
+ 5 112
+ 37907 51
= 37908 1
+ 1 3739
spec 12705 17 12707
+ 1 3751
+ 5 3753
= 37913 8
refl 37912
law 37915
subst 37914 3751 3739 3759 37916
+ 37907 1
= 37918 31841
spec 22 17 12721
spec 37919 51 37920
subst 37909 37912 37910 37917 37921
subst 37909 37910 37902 37911 37922
s 42
= 1 37908
+ 42 0
s 37926
+ 37907 0
s 37928
= 37929 193
add0 42
law 37931
refl 37927
law 37933
subst 37930 37926 42 37932 37934
addS 42 0
law 37936
subst 37909 37927 37924 37935 37937
refl 37906
law 37939
subst 37925 37906 37924 37938 37940
= 20493 193
spec 3757 1 3758
refl 37903
law 37944
subst 37942 25 42 37943 37945
subst 37905 37924 37906 37941 37946
subst 37905 37906 37902 37923 37947
subst 37904 37903 37902 37948 37945
+ 12695 5
= 37950 1
+ 51 135
= 37952 219
refl 34013
law 37954
subst 37953 25 42 37943 37955
= 37696 3742
spec 13041 17 13042
spec 37957 1 37958
subst 37951 34013 37902 37956 37959
= 20492 13
refl 169
law 37962
subst 37961 168 3739 26905 37963
subst 37901 34012 37902 37960 37964
subst 37901 37902 37903 37949 37965
subst 37895 25 5 37900 37966
mp 170 37894 37967
intro 37968
mp 36578 3726 37969
intro 37970
gen 37971
mp 107 3726 37972
intro 37973
dne 37974
intro 37975
gen 37976
gen 37977
mp 176 37893 37978
intro 37979
spec 130 1 3726
+ 113 5
= 37982 18
= 3767 113
= 3766 112
imp 37984 37985
= 29469 8
= 29468 5
imp 37987 37988
all 37989
spec 40 113 3726
spec 37990 17 37991
spec 37986 5 37992
+ 3766 17
= 37994 1
+ 1 37907
+ 133 5
= 1 37997
= 37997 1
+ 26862 5
= 38000 1
+ 5 3756
spec 32 112 31859
+ 17 3766
= 38004 25
refl 31841
law 38006
subst 38005 113 3756 37680 38007
+ 26862 1
+ 17 128
= 38009 38010
spec 31526 112 31527
spec 38011 1 38012
subst 38001 31841 38002 38008 38013
subst 38001 38002 37996 38003 38014
= 37997 13
spec 12731 5 12732
refl 159
law 38018
subst 38016 135 37907 38017 38019
subst 37999 37918 37996 38015 38020
subst 37998 159 37996 38021 38019
+ 3756 5
+ 12791 17
= 38024 1
+ 1 135
+ 5 133
= 38027 8
refl 38026
law 38029
subst 38028 135 37907 38017 38030
spec 12808 5 12809
subst 38025 38026 37996 38031 38032
= 37994 42
refl 37982
law 38035
subst 38034 113 3756 37680 38036
subst 37995 38023 37996 38033 38037
subst 37995 37996 159 38022 38038
subst 37995 159 18 3726 38039
mp 37983 37993 38040
mp 114 37981 38041
intro 38042
mp 132 3726 38043
intro 38044
gen 38045
mp 162 3726 38046
intro 38047
dne 38048
intro 38049
gen 38050
gen 38051
gen 38052
mp 167 37980 38053
intro 38054
= 20073 146
imp 38056 89
all 38057
imp 38058 89
= 36330 1289
imp 38060 89
all 38061
imp 38062 89
+ 1921 12272
+ 1289 38064
= 38065 146
spec 38061 38064 3726
+ 26261 64
+ 25430 38068
= 38069 1209
= 1 31420
refl 717
law 38072
subst 38071 717 127 3726 38073
subst 2566 127 717 38074 19310
* 31420 5
+ 26261 38076
+ 25430 38077
* 31420 1
= 38078 38079
= 1 3766
refl 113
law 38082
subst 38081 113 17 3726 38083
subst 311 17 113 38084 16415
= 38078 1
+ 1921 1009
+ 20719 38087
+ 64 38088
* 717 113
* 31420 3766
= 1 38091
= 38091 1
+ 5 359
* 38094 3756
+ 17 750
* 38096 12791
= 38097 1
+ 64 1921
+ 20719 1009
+ 38099 38100
+ 2139 26261
+ 1088 13541
+ 38102 38103
= 38104 1
+ 1921 38100
+ 64 38106
+ 26261 38103
+ 2139 38108
= 38109 13384
+ 26261 11382
+ 1088 26333
= 38111 38112
spec 34428 20719 34429
spec 38113 1009 38114
refl 38107
law 38116
subst 38110 38106 38088 38115 38117
+ 38102 1
+ 2139 26333
= 38119 38120
spec 32335 1921 32336
spec 38121 38100 38122
subst 38105 38107 38089 38118 38123
* 5 3756
* 359 3756
+ 38125 38126
* 17 12791
* 750 12791
+ 38128 38129
= 38130 1
+ 38099 38126
+ 38102 38129
= 38133 38119
= 38129 1
+ 21152 1289
+ 25469 25430
= 38137 1
+ 20719 1289
+ 1088 25430
= 38140 11382
spec 25953 112 25954
refl 38139
law 38143
subst 38141 1289 1009 38142 38144
+ 1 25430
= 38137 38146
refl 38136
law 38148
subst 38147 21152 20719 25955 38149
subst 38138 38139 38100 38145 38150
spec 26327 112 26328
subst 38135 38136 38100 38151 38152
refl 38132
law 38154
subst 38134 38126 38100 38153 38155
+ 1 38129
= 38130 38157
= 38128 1
+ 59 1921
+ 69 26261
= 38161 26262
refl 38160
law 38163
subst 38162 59 64 33516 38164
spec 31628 1 31629
spec 72 112 38166
subst 38159 38160 38099 38165 38167
refl 38127
law 38169
subst 38158 38125 38099 38168 38170
subst 38131 38132 38101 38156 38171
* 38096 1
+ 70 25951
= 38173 38174
* 135 1
+ 313 59
= 38176 38177
all 38178
spec 80 5 3726
spec 38179 359 38180
spec 38175 3756 38181
subst 38098 38127 38101 38172 38182
subst 38098 38101 38089 38124 38183
* 38094 113
* 38096 3766
= 38186 38173
refl 38185
law 38188
subst 38187 113 3756 37680 38189
* 1 3766
= 38091 38191
spec 26122 5 26123
refl 38090
law 38194
subst 38192 717 38094 38193 38195
subst 38093 38185 38095 38190 38196
subst 38093 38095 38089 38184 38197
subst 38092 38090 38089 38198 38195
+ 20719 1921
+ 64 38200
+ 1009 38201
+ 1088 26261
+ 2139 38203
+ 13541 38204
= 38205 1
+ 1009 38200
+ 64 38207
+ 13541 38203
+ 2139 38209
= 38210 13384
= 38209 1
+ 1009 1921
+ 20719 38213
+ 13541 26261
+ 1088 38215
= 38216 11382
+ 13541 1
+ 1 13541
= 38218 38219
spec 15 1009 3726
spec 38220 1921 38221
refl 38214
law 38223
subst 38217 38213 38087 38222 38224
+ 13541 11382
+ 1088 38218
= 38226 38227
+ 28413 8
+ 28413 1
+ 5 38230
= 38229 38231
all 38232
spec 34 1009 3726
spec 38233 20719 38234
spec 38228 1921 38235
subst 38212 38214 38088 38225 38236
refl 38208
law 38238
subst 38211 38207 38088 38237 38239
+ 13541 13384
+ 2139 38218
= 38241 38242
spec 38233 64 38234
spec 38243 38200 38244
subst 38206 38208 38089 38240 38245
* 717 1
+ 1921 38247
+ 1009 38248
+ 13541 38077
= 38250 38218
= 38077 1
+ 64 20719
+ 1921 38253
+ 2139 1088
+ 26261 38255
= 38256 1
+ 1921 20719
+ 64 38258
+ 26261 1088
+ 2139 38260
= 38261 13384
spec 34270 20719 34271
refl 38259
law 38264
subst 38262 38258 38200 38263 38265
+ 26261 13384
= 38267 38120
spec 34428 64 34429
spec 38268 20719 38269
subst 38257 38259 38201 38266 38270
= 38077 26333
= 38076 1
* 38094 1
* 38096 5
= 38275 1
+ 59 21152
+ 69 25469
= 38278 1
+ 64 21152
+ 2139 25469
= 38281 13384
refl 38280
law 38283
subst 38282 21152 20719 25955 38284
= 38278 26134
refl 38277
law 38287
subst 38286 59 64 33516 38288
subst 38279 38280 38253 38285 38289
spec 38175 1 38181
subst 38276 38277 38253 38290 38291
= 38076 64
refl 38247
law 38294
subst 38293 717 38094 38193 38295
subst 38273 38274 38253 38292 38296
refl 38248
law 38298
subst 38272 38247 38253 38297 38299
subst 38252 38254 38201 38271 38300
refl 38249
law 38302
subst 38251 38248 38201 38301 38303
+ 1 38077
= 38078 38305
+ 1289 38248
refl 38307
law 38308
subst 38306 1289 1009 38142 38309
subst 38086 38249 38202 38304 38310
subst 38086 38202 38089 38246 38311
subst 38086 38089 38090 38199 38312
subst 38080 113 17 38085 38313
subst 38070 717 127 38075 38314
mp 38066 38067 38315
intro 38316
mp 38063 3726 38317
intro 38318
gen 38319
mp 116 3726 38320
intro 38321
dne 38322
mp 38059 3726 38323
intro 38324
gen 38325
mp 131 3726 38326
intro 38327
dne 38328
intro 38329
intro 38330
gen 38331
gen 38332
gen 38333
gen 38334
mp 158 38055 38335
intro 38336
+ 20461 1
= 38338 133
imp 38339 89
all 38340
imp 38341 89
+ 1292 1
= 38343 20461
imp 38344 89
all 38345
imp 38346 89
+ 20461 8
= 38348 133
spec 38345 8 3726
+ 1292 18
= 38351 3756
+ 31420 1
= 38351 38353
= 38351 1
+ 5 26912
+ 1 38356
+ 717 113
+ 31420 3766
= 1 38359
= 38359 1
+ 38094 3756
+ 38096 12791
= 38363 1
+ 1 26912
+ 5 38365
spec 32 26912 31859
+ 359 3756
+ 5 38368
+ 750 12791
+ 17 38370
= 38371 25
= 38370 1
+ 1 20461
+ 5 1292
= 38375 8
spec 26122 112 26123
refl 38374
law 38378
subst 38376 20461 26912 38377 38379
+ 757 8
+ 5 7475
= 38381 38382
all 38383
spec 34 359 3726
spec 38384 1 38385
spec 26885 112 38386
subst 38373 38374 38365 38380 38387
refl 38369
law 38389
subst 38372 38368 38365 38388 38390
+ 38096 1
+ 17 7407
= 38392 38393
spec 31526 359 31527
spec 38394 3756 38395
subst 38364 38369 38366 38391 38396
subst 38364 38366 38357 38367 38397
+ 38094 113
+ 38096 3766
= 38400 38392
refl 38399
law 38402
subst 38401 113 3756 37680 38403
+ 1 3766
= 38359 38405
refl 38358
law 38407
subst 38406 717 38094 38193 38408
subst 38361 38399 38362 38404 38409
subst 38361 38362 38357 38398 38410
subst 38360 38358 38357 38411 38408
+ 26912 13
+ 127 750
+ 38414 31570
= 38415 1
+ 1 38094
+ 112 38417
+ 5 38096
+ 127 38419
= 38420 1
+ 112 38094
+ 1 38422
+ 127 38096
+ 5 38424
= 38425 8
+ 127 25
= 38427 38010
spec 31999 5 32000
spec 38428 359 38429
refl 38423
law 38431
subst 38426 38422 38356 38430 38432
spec 3746 38094 32007
subst 38421 38423 38357 38433 38434
+ 359 13
+ 112 38436
+ 750 31570
+ 127 38438
= 38439 128
= 38438 1
+ 1 717
+ 5 31420
= 38443 8
refl 38442
law 38445
subst 38444 717 38094 38193 38446
spec 26885 5 38386
subst 38441 38442 38417 38447 38448
refl 38437
law 38450
subst 38440 38436 38417 38449 38451
+ 38414 1
+ 127 7407
= 38453 38454
+ 717 1
= 38456 31996
all 38457
spec 23 112 3726
spec 38458 359 38459
spec 38455 13 38460
subst 38416 38437 38418 38452 38461
subst 38416 38418 38357 38435 38462
+ 26912 8
+ 38414 18
= 38465 38453
refl 38464
law 38467
subst 38466 8 13 31802 38468
+ 1 18
= 38351 38470
refl 38348
law 38472
subst 38471 20461 26912 38377 38473
subst 38355 38464 38413 38469 38474
subst 38355 38413 38357 38463 38475
subst 38355 38357 38358 38412 38476
subst 38354 113 17 38085 38477
subst 38352 717 127 38075 38478
mp 38349 38350 38479
intro 38480
mp 38347 3726 38481
intro 38482
gen 38483
mp 116 3726 38484
intro 38485
dne 38486
mp 38342 3726 38487
intro 38488
gen 38489
mp 131 3726 38490
intro 38491
dne 38492
intro 38493
intro 38494
gen 38495
gen 38496
gen 38497
gen 38498
mp 145 38337 38499
intro 38500
= 3744 17
spec 35825 8 3726
+ 359 18
= 38504 1
= 38504 13
= 1 29468
subst 38507 3766 112 3726 29594
subst 2569 112 3766 38508 3728
+ 1 12791
+ 29468 5
= 1 38511
= 38511 1
+ 29758 5
= 38514 1
+ 5 12730
spec 32 127 31859
+ 17 717
= 38518 25
spec 26874 1 26875
refl 3745
law 38521
subst 38519 128 12730 38520 38522
+ 29758 1
+ 17 2244
= 38524 38525
spec 31526 127 31527
spec 38526 1 38527
subst 38515 3745 38516 38523 38528
subst 38515 38516 38510 38517 38529
= 38511 13
spec 26874 5 26875
refl 3767
law 38533
subst 38531 3766 12791 38532 38534
subst 38513 12807 38510 38530 38535
subst 38512 3767 38510 38536 38534
+ 127 13
+ 359 31570
= 38539 1
+ 5 29468
= 38541 8
refl 38405
law 38543
subst 38542 3766 12791 38532 38544
spec 26886 1 26887
spec 31998 5 38546
subst 38540 38405 38510 38545 38547
= 38504 2244
refl 3744
law 38550
subst 38549 8 13 31802 38551
subst 38505 38538 38510 38548 38552
subst 38505 38510 3767 38537 38553
subst 38506 3766 112 38509 38554
subst 38505 113 17 38085 38555
mp 38502 38503 38556
intro 38557
mp 35827 3726 38558
intro 38559
gen 38560
mp 116 3726 38561
intro 38562
dne 38563
mp 19820 3726 38564
intro 38565
gen 38566
mp 116 3726 38567
intro 38568
dne 38569
intro 38570
intro 38571
gen 38572
gen 38573
gen 38574
mp 126 38501 38575
intro 38576
= 13102 1
spec 106 0 3726
= 20400 1
subst 38580 5 1 3726 16373
mp 38578 38579 38581
intro 38582
intro 38583
gen 38584
gen 38585
mp 111 38577 38586
intro 38587
= 3775 193
spec 100 51 3726
= 1 6
subst 38591 193 219 13116 37825
subst 13100 219 193 38592 13097
mp 38589 38590 38593
intro 38594
gen 38595
mp 103 38588 38596
intro 38597
spec 95 1 3726
mp 3 38599 36451
intro 38600
gen 38601
mp 98 38598 38602
intro 38603
= 3858 1
spec 90 0 3726
mp 38605 38606 13106
intro 38607
gen 38608
mp 93 38604 38609
intro 38610
* 69 193
* 5 193
* 17 38613
= 38612 38614
imp 84 38615
all 38616
* 59 0
* 5 4745
= 38618 38619
ind 84
* 69 0
= 38622 1
= 18351 70
= 1 18399
mul0 1
law 38626
refl 4745
law 38628
subst 38625 4745 0 38627 38629
refl 18399
law 38631
subst 38624 0 4745 38630 38632
= 1 18351
subst 38634 18399 0 18414 38632
subst 2531 18399 38619 38633 38635
mul0 59
law 38637
subst 38623 0 38619 38636 38638
mp 38620 38621 38639
* 279 6
= 38641 1
+ 82 69
* 279 5
+ 38644 279
= 38645 1
+ 83 69
+ 34676 279
= 38648 1
+ 59 5
* 17 38650
+ 69 17
* 112 38652
= 38653 313
= 1 2363
mulS 5 1
law 38656
refl 38613
law 38658
subst 38655 38613 38650 38657 38659
refl 38651
law 38661
subst 38654 38650 38613 38660 38662
= 1 38653
* 112 254
+ 34676 313
= 38665 38666
spec 12275 59 12276
spec 38667 5 38668
subst 38664 38651 38647 38669 38662
subst 38649 38651 38614 38663 38670
= 38645 13475
refl 38643
law 38673
subst 38672 82 83 3726 38674
subst 38646 38647 38614 38671 38675
mulS 69 1
law 38677
subst 38642 38643 38614 38676 38678
intro 38679
gen 38680
mp 38617 38640 38681
gen 38682
gen 38683
mp 87 38611 38684
intro 38685
* 20348 5
= 38687 1
* 1 18
* 5 20348
= 38690 1
+ 13492 64
+ 1921 2139
= 38693 1
+ 70 64
+ 148 2139
= 38696 1070
spec 66 1 3726
spec 65 5 38698
refl 38695
law 38700
subst 38697 64 59 38699 38701
= 38693 13307
spec 65 17 38698
refl 38692
law 38705
subst 38703 13492 70 38704 38706
subst 38694 38695 77 38702 38707
* 5 113
+ 1921 59
= 38709 38710
spec 73 17 31664
spec 38711 5 38712
subst 38691 38692 77 38708 38713
* 20348 1
* 1 20348
= 38715 38716
spec 66 18 3726
spec 38717 1 38718
subst 38688 38689 77 38714 38719
gen 38720
gen 38721
gen 38722
mp 81 38686 38723
intro 38724
* 17 37849
* 17 193
+ 69 38727
= 38726 38728
imp 72 38729
all 38730
* 5 3858
+ 59 18399
= 38732 38733
ind 72
* 17 13102
= 38736 1
= 69 1
+ 59 0
+ 69 0
= 38740 254
refl 38739
law 38742
subst 38741 0 18399 38635 38743
= 1 38740
add0 59
law 38746
subst 38745 38739 59 38747 38743
subst 38738 38739 38733 38744 38748
= 38736 70
refl 38732
law 38751
subst 38750 3858 1 13106 38752
subst 38737 59 38733 38749 38753
mp 38734 38735 38754
* 112 37861
= 38756 1
* 17 9
s 18
* 112 38759
= 38760 1
+ 68 17
* 112 18
+ 38763 112
= 38764 1
+ 71 17
+ 279 148
+ 38767 112
= 38768 1
+ 70 17
+ 69 38770
+ 148 112
+ 279 38772
= 38773 280
* 112 6
= 1 38775
mulS 17 1
law 38777
refl 38727
law 38779
subst 38776 38727 38770 38778 38780
refl 38771
law 38782
subst 38774 38770 38727 38781 38783
+ 38767 1
+ 279 1070
= 38785 38786
+ 27976 1
+ 385 8
= 38788 38789
all 38790
spec 23 69 3726
spec 38791 70 38792
spec 38787 17 38793
subst 38769 38771 38728 38784 38794
= 38764 3756
refl 38762
law 38797
subst 38796 68 71 3726 38798
subst 38765 38766 38728 38795 38799
mulS 17 8
law 38801
subst 38761 38762 38728 38800 38802
= 38756 313
addS 5 1
law 38805
refl 38726
law 38807
subst 38804 37849 9 38806 38808
subst 38757 38758 38728 38803 38809
intro 38810
gen 38811
mp 38731 38755 38812
gen 38813
gen 38814
mp 75 38725 38815
intro 38816
= 38613 35498
imp 65 38818
all 38819
= 4745 48
ind 65
= 18399 1
= 1 36453
spec 49 1 3726
refl 48
law 38826
subst 38824 48 0 38825 38827
subst 38823 0 48 38828 38627
mp 38821 38822 38829
= 2363 1
= 38652 1
+ 64 5
* 6 17
= 1 38834
spec 62 1 3726
spec 61 5 38836
refl 35498
law 38838
subst 38835 35498 38833 38837 38839
= 38652 42
refl 38650
law 38842
subst 38841 59 64 3726 38843
subst 38832 38833 35498 38840 38844
subst 38831 38650 35498 38845 38657
intro 38846
gen 38847
mp 38820 38830 38848
gen 38849
mp 67 38817 38850
intro 38851
* 6 193
+ 38613 193
= 38853 38854
imp 61 38855
all 38856
+ 4745 0
= 37395 38858
ind 61
= 37399 1
= 1 18400
add0 4745
law 38863
refl 38858
law 38865
subst 38862 38858 4745 38864 38866
subst 2531 4745 38858 38867 38630
subst 38861 0 38858 38868 37403
mp 38859 38860 38869
* 168 6
= 38871 1
+ 34235 168
= 38873 1
+ 60 6
+ 69 5
+ 38876 168
= 38877 1
+ 60 5
s 38879
+ 38876 17
s 38881
= 38882 1
+ 38650 1
s 38884
+ 38652 5
s 38886
= 38887 1
+ 38650 193
+ 38652 6
= 38890 37851
refl 38889
law 38892
subst 38891 38650 38613 38660 38893
= 1 38890
addS 38650 1
law 38896
subst 38895 38889 38885 38897 38893
subst 38888 38889 38854 38894 38898
= 38882 193
+ 38876 1
+ 254 5
= 38901 38902
+ 687 1
+ 280 5
= 38904 38905
all 38906
spec 29 59 3726
spec 38907 1 38908
spec 38903 5 38909
refl 38880
law 38911
subst 38900 38879 38884 38910 38912
subst 38883 38885 38854 38899 38913
addS 60 5
law 38915
subst 38878 38880 38854 38914 38916
= 38873 25949
subst 38918 58 60 3726 37518
subst 38874 38875 38854 38917 38919
mulS 6 1
law 38921
subst 38872 37516 38854 38920 38922
intro 38923
gen 38924
mp 38857 38870 38925
gen 38926
mp 63 38852 38927
intro 38928
* 51 193
= 38930 193
imp 56 38931
all 38932
* 51 0
= 38934 0
ind 56
mul0 51
law 38937
mp 38935 38936 38938
* 51 6
= 38940 1
+ 55 51
+ 452 51
= 38943 1
+ 55 0
s 38945
s 16342
= 38947 1
subst 22650 55 1 3726 22652
= 38947 193
add0 55
law 38951
refl 38946
law 38953
subst 38950 38945 55 38952 38954
subst 38948 22641 193 38949 38955
addS 55 0
law 38957
subst 38944 38946 193 38956 38958
mulS 51 1
law 38960
subst 38941 38942 193 38959 38961
intro 38962
gen 38963
mp 38933 38939 38964
mp 57 38929 38965
intro 38966
= 31612 1
+ 4745 1
+ 18399 5
= 38970 1
= 38970 13
refl 38969
law 38973
subst 38972 4745 0 38627 38974
subst 38971 2 1 36451 38975
mulS 1 0
law 38977
subst 38968 38969 1 38976 38978
gen 38979
mp 54 38967 38980
intro 38981
* 0 193
= 38983 0
imp 49 38984
all 38985
* 0 0
= 38987 0
ind 49
mul0 0
law 38990
mp 38988 38989 38991
* 0 6
= 38993 1
+ 48 0
+ 36453 0
= 38996 1
add0 48
law 38998
subst 38997 48 0 3726 38999
mulS 0 1
law 39001
subst 38994 38995 0 39000 39002
intro 39003
gen 39004
mp 38986 38992 39005
mp 50 38982 39006
intro 39007
= 113 25
imp 39009 16872
= 128 8
imp 39011 4887
all 39012
spec 40 17 3726
spec 39013 5 39014
spec 39010 1 39015
= 135 1
= 37907 1
spec 14 5 13096
subst 39018 13 8 39019 3726
subst 39017 42 8 39020 37943
mp 36 39016 39021
intro 39022
gen 39023
gen 39024
gen 39025
mp 47 39008 39026
intro 39027
+ 17 193
= 39029 37849
imp 39030 37
imp 38 39031
all 39032
= 13102 3858
imp 39034 104
ind 38
subst 38580 3858 1 13106 3726
subst 402 13102 1 39037 37866
intro 39038
mp 39035 39036 39039
= 37903 9
inj 25 8
law 39042
+ 112 6
= 39044 1
subst 39045 37849 9 38806 3726
= 1 39044
addS 17 1
law 39048
refl 39029
law 39050
subst 39047 39029 37903 39049 39051
subst 37905 39029 9 39046 39052
mp 39041 39043 39053
mp 36 3726 39054
intro 39055
intro 39056
gen 39057
mp 39033 39040 39058
gen 39059
gen 39060
mp 41 39028 39061
intro 39062
+ 112 18
= 39064 1
+ 20348 5
= 39066 1
+ 31570 1
+ 17 112
+ 39069 1
= 39070 32256
spec 31526 17 31527
spec 39071 1 39072
= 39066 13
spec 3757 5 3758
refl 19
law 39076
subst 39074 18 31570 39075 39077
subst 39067 39068 31 39073 39078
= 1 39066
+ 20348 1
= 39081 32255
spec 3769 5 3770
spec 39082 1 39083
subst 39080 19 20 39084 39077
subst 39065 19 31 39079 39085
gen 39086
gen 39087
gen 39088
mp 35 39063 39089
intro 39090
+ 17 13
+ 135 17
= 1 39093
spec 3769 1 3770
spec 31525 5 39095
refl 26
law 39097
subst 39094 26 39092 39096 39098
= 39064 113
refl 20
law 39101
subst 39100 8 13 31802 39102
subst 39065 39092 26 39099 39103
subst 39067 20 26 39104 39084
gen 39105
gen 39106
gen 39107
mp 30 39091 39108
intro 39109
+ 18 193
+ 17 37849
= 39111 39112
imp 21 39113
all 39114
+ 8 0
+ 5 3858
= 39116 39117
ind 21
+ 18 0
= 39120 1
= 18 25
= 1 13102
refl 3858
law 39124
subst 39123 3858 1 13106 39125
refl 8
law 39127
subst 39122 1 3858 39126 39128
add0 8
law 39130
subst 39121 8 39117 39129 39131
mp 39118 39119 39132
+ 20348 6
= 39134 1
s 19
s 39066
= 39137 1
s 20
s 39064
= 39140 1
+ 17 9
+ 112 38759
= 39143 113
= 1 37861
subst 39145 37849 9 38806 37877
refl 39142
law 39147
subst 39144 9 37849 39146 39148
= 1 39143
addS 17 8
law 39151
subst 39150 39142 39139 39152 39148
subst 39141 39142 39112 39149 39153
= 39137 193
refl 39136
law 39156
subst 39155 19 20 3726 39157
subst 39138 39139 39112 39154 39158
addS 18 1
law 39160
subst 39135 39136 39112 39159 39161
intro 39162
gen 39163
mp 39115 39133 39164
gen 39165
gen 39166
mp 24 39110 39167
intro 39168
= 37849 33996
imp 14 39170
all 39171
= 3858 2
ind 14
+ 0 5
= 1 39175
refl 2
law 39177
subst 39176 2 1 36451 39178
subst 38578 1 2 39179 13106
mp 39173 39174 39180
= 38759 1
s 13
= 1 33999
spec 11 1 3726
spec 10 5 39185
subst 39184 33996 39183 39186 34028
= 38759 193
refl 9
law 39189
subst 39188 8 13 3726 39190
subst 39182 39183 33996 39187 39191
subst 37862 9 33996 39192 38806
intro 39193
gen 39194
mp 39172 39181 39195
gen 39196
mp 16 39169 39197
intro 39198
+ 6 193
s 37849
= 39200 39201
imp 10 39202
all 39203
+ 193 0
= 39205 13101
ind 10
+ 6 0
= 39208 1
subst 37803 1 3858 39126 37825
add0 193
law 39211
subst 39209 193 13101 39210 39212
mp 39206 39207 39213
+ 168 6
= 39215 1
s 7
s 34002
= 39218 1
s 9
s 38759
= 39221 193
refl 39220
law 39223
subst 39222 9 37849 39146 39224
= 39218 193
refl 39217
law 39227
subst 39226 7 9 3726 39228
subst 39219 39220 39201 39225 39229
addS 6 1
law 39231
subst 39216 39217 39201 39230 39232
intro 39233
gen 39234
mp 39204 39214 39235
gen 39236
mp 12 39199 39237
intro 39238
+ 0 193
= 39240 193
imp 3 39241
all 39242
= 18409 0
ind 3
mp 39244 39245 18411
+ 0 6
= 39247 1
s 2
s 39175
= 39250 193
refl 39249
law 39252
subst 39251 2 1 3726 39253
addS 0 1
law 39255
subst 39248 39249 193 39254 39256
intro 39257
gen 39258
mp 39243 39246 39259
mp 4 39239 39260"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n4) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n5 = 0) → (n6 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n6) + n12) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n7 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n7) + n12) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n8 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n8) + n12) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((n6 = 0) → (n11 = ((Nat.succ 0) * n10))) → (((((n7 = 0) → (n11 = ((Nat.succ 0) * n9))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = (Nat.succ 0)))))) → ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n4) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n5 = 0) → (n6 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n6) + n12) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n7 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n7) + n12) = 0) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n8 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → ((((n5 * n8) + n12) = n3) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n12 : Nat, (((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8) → False)) → False) → False)) → False)) → False)) → False) → ((((n6 = 0) → (n11 = ((Nat.succ 0) * n10))) → (((((n7 = 0) → (n11 = ((Nat.succ 0) * n9))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))) → ((((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = (Nat.succ 0)))))) → ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((Nat.succ n2) = n0)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n4)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)))))))) → ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n6) + n12) = n0))))) → ((((n5 = 0) → (n7 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n7) + n12) = (Nat.succ 0)))))) → ((((n5 = 0) → (n8 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n8) + n12) = n2))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8))))) → (((n6 = 0) → (n11 = ((Nat.succ 0) * n10))) ∧ (((n7 = 0) → (n11 = ((Nat.succ 0) * n9))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = (Nat.succ 0)))))) ∧ (((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = 0))))))))))))))))))))))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n4)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * (Nat.succ (Nat.succ 0)))) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n5) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n5)))))))) → ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n6) + n12) = n1))))) → ((((n5 = 0) → (n7 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n7) + n12) = 0))))) → ((((n5 = 0) → (n8 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n5)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (((n5 * n8) + n12) = n3))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n9 = n6)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n9) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n10 = n7)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n10) = n7))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n11 = n8)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = (Nat.succ (Nat.succ 0)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) * n12) + n11) = n8))))) → (((n6 = 0) → (n11 = ((Nat.succ 0) * n10))) ∧ (((n7 = 0) → (n11 = ((Nat.succ 0) * n9))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = 0) → (n11 = 0))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = 0) → ((n10 = (Nat.succ 0)) → (n11 = (Nat.succ 0)))))) ∧ ((((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = 0) → (n11 = (Nat.succ 0)))))) ∧ (((n6 = 0) → False) → (((n7 = 0) → False) → ((n9 = (Nat.succ 0)) → ((n10 = (Nat.succ 0)) → (n11 = 0))))))))))))))))))))))))) → ((Nat.succ n2) = n0)))))))) :=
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
