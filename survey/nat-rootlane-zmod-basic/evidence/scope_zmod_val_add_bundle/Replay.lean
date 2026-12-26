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
v n2
v n1
* 1 2
v n0
+ 3 4
= 0 5
+ 2 4
v n4
= 7 8
bot
imp 9 10
all 11
imp 12 10
imp 6 13
all 14
all 15
all 16
all 17
z
= 2 19
v n5
+ 21 0
+ 22 4
+ 8 1
+ 24 2
= 23 25
+ 1 2
+ 27 4
v n6
+ 29 21
+ 8 0
+ 30 31
= 28 32
imp 33 10
all 34
imp 35 10
imp 26 36
imp 20 37
all 38
all 39
all 40
all 41
all 42
all 43
= 4 19
imp 45 37
all 46
all 47
all 48
all 49
all 50
all 51
imp 52 10
imp 44 53
imp 54 10
imp 55 10
imp 18 56
imp 57 10"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 8 5
bot
imp 31 32
all 33
imp 34 32
all 35
= 2 5
imp 37 32
all 38
imp 39 32
all 40
= 5 1
= 25 5
imp 43 32
all 44
imp 45 32
imp 42 46
all 47
all 48
v n3
+ 50 1
= 51 17
imp 52 32
all 53
imp 54 32
= 51 5
imp 56 32
all 57
imp 58 32
imp 46 59
imp 55 60
all 61
all 62
all 63
v n4
+ 65 1
= 66 50
imp 67 32
all 68
imp 69 32
+ 65 17
+ 71 1
+ 50 5
= 72 73
imp 74 32
all 75
imp 76 32
imp 46 77
imp 70 78
all 79
all 80
all 81
all 82
* 17 5
+ 84 1
= 50 85
= 8 65
imp 87 32
all 88
imp 89 32
imp 86 90
all 91
all 92
all 93
all 94
= 5 0
v n5
+ 97 50
+ 98 1
+ 71 5
= 99 100
v n6
+ 102 97
+ 65 50
+ 103 104
= 19 105
imp 106 32
all 107
imp 108 32
imp 101 109
imp 96 110
all 111
all 112
all 113
all 114
all 115
all 116
= 1 0
imp 118 110
all 119
all 120
all 121
all 122
all 123
all 124
imp 125 32
imp 117 126
imp 127 32
hyp
mp 95 129 129
mp 117 129 129
mp 125 131 129
intro 132
mp 128 130 133
intro 134
intro 135
= 25 105
imp 137 32
all 138
imp 139 32
= 19 17
imp 141 32
all 142
imp 143 32
+ 50 17
+ 145 1
= 146 50
imp 147 32
all 148
imp 149 32
= 146 5
imp 151 32
all 152
imp 153 32
imp 59 154
imp 150 155
+ 97 65
+ 157 145
+ 104 1
= 159 17
imp 160 32
all 161
imp 162 32
= 159 5
imp 164 32
all 165
imp 166 32
imp 46 167
imp 163 168
all 169
spec 63 8 129
spec 170 5 171
spec 156 158 172
= 18 1
imp 174 154
spec 48 8 129
spec 175 5 176
+ 5 0
add0 5
law 179
= 18 25
refl 8
law 182
subst 181 1 0 129 183
subst 174 178 5 180 184
mp 31 177 185
mp 144 173 186
+ 105 1
= 188 105
imp 189 32
all 190
imp 191 32
v n7
+ 193 102
+ 194 157
= 51 195
imp 196 32
all 197
imp 198 32
+ 195 1
= 200 5
imp 201 32
all 202
imp 203 32
imp 204 59
imp 199 205
= 66 17
imp 207 32
all 208
imp 209 32
= 66 5
imp 211 32
all 212
imp 213 32
imp 46 214
imp 210 215
all 216
spec 63 5 129
spec 217 158 218
spec 206 158 219
+ 102 65
+ 221 1
= 222 105
imp 223 32
all 224
imp 225 32
= 25 221
imp 227 32
all 228
imp 229 32
+ 193 97
= 51 231
imp 232 32
all 233
imp 234 32
+ 231 1
= 236 5
imp 237 32
all 238
imp 239 32
imp 240 59
imp 235 241
spec 217 98 218
spec 242 158 243
+ 0 17
+ 245 1
= 246 221
imp 247 32
all 248
imp 249 32
= 25 245
imp 251 32
all 252
imp 253 32
+ 0 50
= 51 255
imp 256 32
all 257
imp 258 32
+ 255 1
= 260 5
imp 261 32
all 262
imp 263 32
imp 264 59
imp 259 265
+ 0 5
spec 217 267 218
spec 266 98 268
= 5 267
= 17 1
imp 271 59
spec 48 5 129
spec 272 267 273
= 1 245
spec 3 5 129
refl 267
law 277
subst 275 267 5 276 278
mp 270 274 279
mp 254 269 280
+ 98 17
+ 282 1
= 283 221
imp 284 32
all 285
imp 286 32
= 246 282
imp 288 32
all 289
imp 290 32
+ 221 50
= 260 292
imp 293 32
all 294
imp 295 32
+ 292 1
= 297 5
imp 298 32
all 299
imp 300 32
imp 301 264
imp 296 302
+ 0 65
+ 304 1
= 305 17
imp 306 32
all 307
imp 308 32
= 305 5
imp 310 32
all 311
imp 312 32
imp 46 313
imp 309 314
all 315
spec 63 267 129
spec 316 100 317
spec 303 98 318
= 25 17
imp 320 32
all 321
imp 322 32
= 2 98
imp 324 32
all 325
imp 326 32
= 2 221
imp 328 32
all 329
imp 330 32
+ 221 5
= 260 332
imp 333 32
all 334
imp 335 32
imp 59 336
imp 331 337
= 2 231
imp 339 32
all 340
imp 341 32
+ 231 5
= 246 343
imp 344 32
all 345
imp 346 32
imp 46 347
imp 342 348
all 349
= 2 50
imp 351 32
all 352
imp 353 32
= 246 73
imp 355 32
all 356
imp 357 32
imp 46 358
imp 354 359
all 360
all 361
spec 82 0 129
spec 362 71 363
spec 350 5 364
spec 338 5 365
spec 40 71 129
mp 327 366 367
spec 35 5 129
mp 323 368 369
mp 291 319 370
= 100 98
= 282 1
imp 373 301
spec 48 100 129
spec 374 98 375
= 332 1
+ 98 0
+ 221 0
= 379 1
+ 50 97
= 1 221
+ 102 1
+ 1 102
= 383 384
spec 15 97 129
spec 385 50 386
refl 98
law 388
subst 382 98 381 387 389
+ 381 0
add0 381
law 392
+ 1 0
= 379 394
refl 378
law 396
subst 395 98 381 387 397
subst 380 391 381 393 398
subst 380 381 98 390 399
= 332 222
refl 99
law 402
subst 401 1 0 129 403
subst 377 378 98 400 404
= 1 332
subst 406 99 100 129 403
subst 373 99 98 405 407
mp 372 376 408
mp 287 371 409
mp 250 281 410
mp 230 244 411
+ 379 1
= 413 105
imp 414 32
all 415
imp 416 32
= 222 379
imp 418 32
all 419
imp 420 32
+ 231 0
= 236 422
imp 423 32
all 424
imp 425 32
+ 422 1
= 427 5
imp 428 32
all 429
imp 430 32
imp 431 240
imp 426 432
v n8
+ 434 102
+ 435 1
= 436 17
imp 437 32
all 438
imp 439 32
= 436 5
imp 441 32
all 442
imp 443 32
imp 46 444
imp 440 445
all 446
spec 63 98 129
spec 447 378 448
spec 433 158 449
= 98 378
= 221 1
imp 452 240
spec 48 98 129
spec 453 378 454
= 1 379
subst 456 378 381 399 397
subst 452 381 378 457 387
mp 451 455 458
mp 421 450 459
+ 221 98
+ 461 1
= 462 105
imp 463 32
all 464
imp 465 32
= 413 461
imp 467 32
all 468
imp 469 32
+ 231 221
= 427 471
imp 472 32
all 473
imp 474 32
+ 471 1
= 476 5
imp 477 32
all 478
imp 479 32
imp 480 431
imp 475 481
+ 435 0
+ 483 1
= 484 17
imp 485 32
all 486
imp 487 32
= 484 5
imp 489 32
all 490
imp 491 32
imp 46 492
imp 488 493
all 494
+ 98 71
spec 63 378 129
spec 495 496 497
spec 482 158 498
= 222 221
imp 500 32
all 501
imp 502 32
= 236 231
imp 504 32
all 505
imp 506 32
= 427 343
imp 508 32
all 509
imp 510 32
imp 40 511
imp 507 512
= 436 435
imp 514 32
all 515
imp 516 32
+ 435 17
+ 518 1
+ 435 5
= 519 520
imp 521 32
all 522
imp 523 32
imp 46 524
imp 517 525
all 526
v n9
+ 528 193
+ 529 1
= 530 50
imp 531 32
all 532
imp 533 32
+ 529 17
+ 535 1
= 536 73
imp 537 32
all 538
imp 539 32
imp 46 540
imp 534 541
all 542
all 543
spec 82 98 129
spec 544 98 545
spec 527 0 546
spec 513 71 547
spec 35 98 129
mp 503 548 549
mp 327 550 367
mp 470 499 551
= 496 158
= 461 1
imp 554 480
spec 48 496 129
spec 555 158 556
+ 65 97
+ 50 558
+ 17 559
= 1 105
= 105 1
+ 17 50
+ 558 563
+ 97 102
+ 50 65
+ 565 566
= 567 1
+ 17 381
+ 65 569
+ 65 102
+ 50 571
+ 97 572
= 573 1
+ 65 381
+ 17 575
+ 97 571
+ 50 577
= 578 51
+ 97 66
+ 97 1
+ 65 581
= 580 582
+ 102 8
+ 5 383
= 584 585
all 586
spec 29 65 129
spec 587 50 588
spec 583 97 589
refl 576
law 591
subst 579 575 559 590 592
+ 97 51
+ 50 581
= 594 595
spec 587 17 588
spec 596 381 597
subst 574 576 560 593 598
+ 97 563
+ 65 600
+ 102 566
+ 97 602
= 603 581
= 602 1
+ 17 98
+ 50 221
= 607 51
refl 606
law 609
subst 608 98 381 387 610
+ 102 51
+ 50 383
= 612 613
+ 193 8
+ 193 1
+ 5 616
= 615 617
all 618
spec 29 97 129
spec 619 17 620
spec 614 50 621
subst 605 606 569 611 622
refl 601
law 624
subst 604 600 569 623 625
+ 565 1
+ 97 383
= 627 628
+ 102 5
+ 630 1
= 631 584
all 632
spec 23 65 129
spec 633 97 634
spec 629 563 635
subst 568 601 570 626 636
subst 568 570 560 599 637
+ 558 145
+ 565 104
= 640 627
+ 1 65
= 66 642
spec 15 50 129
spec 643 17 644
refl 639
law 646
subst 641 145 563 645 647
+ 1 104
= 105 649
spec 385 65 386
refl 158
law 652
subst 650 157 558 651 653
subst 562 639 564 648 654
subst 562 564 560 638 655
subst 561 158 560 656 653
+ 17 65
+ 381 658
+ 571 381
= 660 1
+ 17 558
+ 50 662
+ 65 51
+ 50 66
= 664 665
+ 97 8
+ 5 581
= 667 668
all 669
spec 29 50 129
spec 670 17 671
spec 666 558 672
+ 97 658
+ 50 674
+ 102 381
+ 65 676
= 677 66
= 676 1
+ 17 157
+ 50 103
= 681 51
refl 680
law 683
subst 682 157 558 651 684
spec 614 65 621
subst 679 680 662 685 686
refl 675
law 688
subst 678 674 662 687 689
+ 571 1
+ 65 383
= 691 692
+ 97 5
+ 694 1
= 695 667
all 696
spec 23 50 129
spec 697 97 698
spec 693 658 699
subst 661 675 663 690 700
subst 661 663 560 673 701
+ 381 71
+ 571 98
= 704 691
+ 1 97
= 581 706
spec 15 65 129
spec 707 17 708
refl 703
law 710
subst 705 71 658 709 711
+ 1 98
= 461 713
refl 496
law 715
subst 714 98 381 387 716
subst 554 703 659 712 717
subst 554 659 560 702 718
subst 554 560 158 657 719
mp 553 557 720
mp 466 552 721
mp 417 460 722
mp 226 412 723
mp 140 220 724
= 158 158
imp 562 204
spec 48 158 129
spec 727 158 728
mp 726 729 653
mp 192 725 730
mp 140 187 731
intro 732
intro 733
gen 734
gen 735
gen 736
gen 737
gen 738
gen 739
mp 125 136 740
intro 741
= 8 105
imp 743 32
all 744
imp 745 32
= 19 5
imp 747 32
all 748
imp 749 32
= 146 17
imp 751 32
all 752
imp 753 32
imp 46 154
imp 754 755
spec 170 1 171
spec 756 158 757
= 8 1
spec 175 1 176
spec 3 1 129
= 18 13
subst 762 5 0 129 183
subst 174 2 1 761 763
mp 759 760 764
mp 750 758 765
= 25 195
imp 767 32
all 768
imp 769 32
imp 204 46
imp 770 771
spec 63 1 129
spec 62 158 773
spec 772 158 774
= 99 105
imp 776 32
all 777
imp 778 32
= 8 98
imp 780 32
all 781
imp 782 32
= 222 5
imp 784 32
all 785
imp 786 32
imp 787 46
imp 230 788
spec 62 71 773
spec 789 158 790
+ 267 1
= 792 98
imp 793 32
all 794
imp 795 32
= 8 267
imp 797 32
all 798
imp 799 32
= 246 5
imp 801 32
all 802
imp 803 32
imp 804 46
imp 254 805
spec 62 2 773
spec 806 71 807
= 1 2
spec 48 1 129
spec 47 2 810
= 1 267
refl 2
law 813
subst 812 2 1 761 814
mp 809 811 815
mp 800 808 816
+ 332 1
= 818 98
imp 819 32
all 820
imp 821 32
= 792 332
imp 823 32
all 824
imp 825 32
+ 231 17
= 246 827
imp 828 32
all 829
imp 830 32
+ 827 1
= 832 5
imp 833 32
all 834
imp 835 32
imp 836 804
imp 831 837
= 260 17
imp 839 32
all 840
imp 841 32
imp 46 264
imp 842 843
all 844
spec 63 2 129
spec 845 99 846
spec 838 71 847
= 2 435
imp 849 32
all 850
imp 851 32
= 246 520
imp 853 32
all 854
imp 855 32
imp 46 856
imp 852 857
all 858
spec 362 98 363
spec 859 1 860
spec 349 1 861
spec 40 98 129
mp 331 862 863
spec 35 1 129
mp 35 864 865
mp 826 848 866
= 99 71
imp 377 836
spec 48 99 129
spec 869 71 870
+ 71 0
= 378 1
= 1 98
refl 71
law 875
subst 874 71 658 709 876
+ 658 0
add0 658
law 879
= 378 394
refl 872
law 882
subst 881 71 658 709 883
subst 873 878 658 880 884
subst 873 658 71 877 885
= 282 99
refl 100
law 888
subst 887 5 0 129 889
subst 373 872 71 886 890
subst 377 100 71 891 129
mp 868 871 892
mp 822 867 893
mp 796 817 894
mp 783 791 895
+ 0 98
+ 897 1
= 898 105
imp 899 32
all 900
imp 901 32
= 99 897
imp 903 32
all 904
imp 905 32
+ 0 221
= 222 907
imp 908 32
all 909
imp 910 32
+ 907 1
= 912 5
imp 913 32
all 914
imp 915 32
imp 916 787
imp 911 917
= 236 17
imp 919 32
all 920
imp 921 32
imp 46 240
imp 922 923
all 924
+ 0 71
spec 63 71 129
spec 925 926 927
spec 918 158 928
= 71 926
= 98 1
imp 931 787
spec 48 71 129
spec 932 926 933
= 1 897
= 897 1
+ 0 658
spec 3 658 129
= 897 2
refl 926
law 940
subst 939 71 658 709 941
subst 936 937 658 938 942
subst 935 926 658 943 941
subst 931 658 926 944 709
mp 930 934 945
mp 906 929 946
= 898 461
imp 948 32
all 949
imp 950 32
= 912 471
imp 952 32
all 953
imp 954 32
imp 480 916
imp 955 956
+ 0 231
+ 958 1
= 959 17
imp 960 32
all 961
imp 962 32
= 959 5
imp 964 32
all 965
imp 966 32
imp 46 967
imp 963 968
all 969
spec 63 926 129
spec 970 496 971
spec 957 158 972
= 99 98
imp 974 32
all 975
imp 976 32
= 912 343
imp 978 32
all 979
imp 980 32
imp 787 981
imp 342 982
spec 859 71 860
spec 983 71 984
mp 331 985 863
spec 35 71 129
mp 977 986 987
mp 951 973 988
mp 466 989 721
mp 902 947 990
mp 779 896 991
mp 746 775 992
mp 192 993 730
mp 746 766 994
intro 995
intro 996
gen 997
gen 998
gen 999
gen 1000
gen 1001
gen 1002
mp 117 742 1003
intro 1004
= 792 65
imp 1006 32
all 1007
imp 1008 32
spec 806 50 807
mp 800 1010 816
* 50 17
+ 1012 5
+ 1013 1
= 1014 65
imp 1015 32
all 1016
imp 1017 32
= 792 1013
imp 1019 32
all 1020
imp 1021 32
* 65 50
+ 1023 17
= 246 1024
imp 1025 32
all 1026
imp 1027 32
+ 1024 1
= 1029 5
imp 1030 32
all 1031
imp 1032 32
imp 1033 804
imp 1028 1034
spec 845 85 846
spec 1035 50 1036
= 2 1012
imp 1038 32
all 1039
imp 1040 32
= 2 1023
imp 1042 32
all 1043
imp 1044 32
+ 1023 5
= 246 1046
imp 1047 32
all 1048
imp 1049 32
imp 46 1050
imp 1045 1051
* 97 65
= 2 1053
imp 1054 32
all 1055
imp 1056 32
+ 1053 5
= 246 1058
imp 1059 32
all 1060
imp 1061 32
imp 46 1062
imp 1057 1063
all 1064
spec 362 84 363
spec 1065 1 1066
spec 1052 1 1067
spec 40 84 129
mp 1041 1068 1069
mp 35 1070 865
mp 1022 1037 1071
= 85 50
= 1013 1
imp 1074 1033
spec 48 85 129
spec 1075 50 1076
= 1 65
refl 50
law 1079
subst 1078 50 85 129 1080
mp 1073 1077 1081
mp 1018 1072 1082
mp 1009 1011 1083
intro 1084
gen 1085
gen 1086
gen 1087
gen 1088
mp 95 1005 1089
intro 1090
imp 868 32
all 1092
imp 1093 32
= 222 98
imp 1095 32
all 1096
imp 1097 32
+ 98 8
= 1099 71
spec 1096 8 129
+ 221 18
+ 1 50
= 1102 1103
= 1 97
+ 102 17
= 1 1106
refl 694
law 1108
subst 1107 694 65 129 1109
refl 65
law 1111
subst 1105 65 694 1110 1112
+ 1106 1
= 1102 1114
= 1 50
+ 65 5
= 1 1117
refl 51
law 1119
subst 1118 51 17 129 1120
refl 17
law 1122
subst 1116 17 51 1121 1123
= 1102 1
+ 5 381
+ 1 1126
+ 694 51
+ 1106 1117
= 1 1129
= 1129 1
+ 5 97
+ 1132 1103
+ 17 102
+ 5 65
+ 1134 1135
= 1136 1
+ 1 381
+ 5 1138
+ 50 8
+ 5 51
= 1140 1141
all 1142
spec 29 5 129
spec 1143 1 1144
spec 27 381 1145
+ 97 1103
+ 5 1147
+ 102 1135
+ 17 1149
= 1150 25
= 1149 1
+ 5 221
= 1153 8
refl 713
law 1155
subst 1154 98 381 387 1156
spec 619 1 620
spec 586 50 1158
subst 1152 713 1138 1157 1159
refl 1148
law 1161
subst 1151 1147 1138 1160 1162
+ 1134 1
+ 17 383
= 1164 1165
+ 73 1
= 1167 1140
all 1168
spec 23 5 129
spec 1169 97 1170
spec 1166 1103 1171
subst 1137 1148 1139 1163 1172
subst 1137 1139 1127 1146 1173
+ 1132 51
+ 1134 1117
= 1176 1164
spec 643 1 644
refl 1175
law 1179
subst 1177 51 1103 1178 1180
+ 1 1117
= 1129 1182
spec 385 5 386
refl 1128
law 1185
subst 1183 694 1132 1184 1186
subst 1131 1175 1133 1181 1187
subst 1131 1133 1127 1174 1188
subst 1130 1128 1127 1189 1186
+ 381 13
+ 5 17
+ 571 1192
= 1193 1
+ 1 1132
+ 50 1195
+ 5 1134
+ 65 1197
= 1198 1
+ 50 1132
+ 1 1200
+ 65 1134
+ 5 1202
= 1203 8
+ 65 25
+ 17 66
= 1205 1206
spec 670 5 671
spec 1207 97 1208
refl 1201
law 1210
subst 1204 1200 1126 1209 1211
+ 65 8
+ 5 66
= 1213 1214
spec 670 1 671
spec 1215 1132 1216
subst 1199 1201 1127 1212 1217
+ 97 13
+ 50 1219
+ 102 1192
+ 65 1221
= 1222 66
= 1221 1
+ 1 694
+ 5 1106
= 1226 8
refl 1225
law 1228
subst 1227 694 1132 1184 1229
spec 586 5 1158
subst 1224 1225 1195 1230 1231
refl 1220
law 1233
subst 1223 1219 1195 1232 1234
spec 693 13 699
subst 1194 1220 1196 1235 1236
subst 1194 1196 1127 1218 1237
+ 381 8
+ 571 18
= 1240 691
+ 1 17
= 25 1242
spec 15 5 129
spec 1243 1 1244
refl 1239
law 1246
subst 1241 8 13 1245 1247
+ 1 18
= 1102 1249
refl 1099
law 1251
subst 1250 98 381 387 1252
subst 1125 1239 1191 1248 1253
subst 1125 1191 1127 1238 1254
subst 1125 1127 1128 1190 1255
subst 1115 51 17 1124 1256
subst 1104 694 65 1113 1257
mp 1100 1101 1258
intro 1259
mp 1098 129 1260
intro 1261
gen 1262
mp 54 129 1263
intro 1264
dne 1265
mp 1094 129 1266
intro 1267
gen 1268
mp 69 129 1269
intro 1270
dne 1271
intro 1272
intro 1273
gen 1274
gen 1275
gen 1276
gen 1277
mp 83 1091 1278
intro 1279
= 581 50
imp 1281 32
all 1282
imp 1283 32
= 1213 17
spec 1282 8 129
+ 97 18
= 1287 1
= 1287 13
+ 97 17
= 1 1290
refl 1117
law 1292
subst 1291 1117 50 129 1293
subst 1078 50 1117 1294 1080
+ 1 1135
+ 1117 1
+ 1290 5
= 1 1298
= 1298 1
+ 1135 1
+ 17 97
+ 1302 5
= 1303 1
+ 5 642
spec 27 65 1145
+ 17 694
= 1307 25
spec 707 1 708
refl 1214
law 1310
subst 1308 66 642 1309 1311
+ 1302 1
+ 17 581
= 1313 1314
spec 1169 65 1170
spec 1315 1 1316
subst 1304 1214 1305 1312 1317
subst 1304 1305 1296 1306 1318
= 1298 13
spec 707 5 708
refl 1297
law 1322
subst 1320 1117 1135 1321 1323
subst 1300 1301 1296 1319 1324
subst 1299 1297 1296 1325 1323
+ 65 13
+ 97 1192
= 1328 1
+ 5 1290
= 1330 8
refl 1182
law 1332
subst 1331 1117 1135 1321 1333
spec 587 1 588
spec 669 5 1335
subst 1329 1182 1296 1334 1336
= 1287 581
refl 1213
law 1339
subst 1338 8 13 1245 1340
subst 1288 1327 1296 1337 1341
subst 1288 1296 1297 1326 1342
subst 1289 1117 50 1295 1343
subst 1288 51 17 1124 1344
mp 1285 1286 1345
intro 1346
mp 1284 129 1347
intro 1348
gen 1349
mp 54 129 1350
intro 1351
dne 1352
mp 210 129 1353
intro 1354
gen 1355
mp 54 129 1356
intro 1357
dne 1358
intro 1359
intro 1360
gen 1361
gen 1362
gen 1363
mp 64 1280 1364
intro 1365
= 178 1
spec 44 0 129
+ 17 0
= 1369 1
subst 1370 5 1 129 180
mp 1367 1368 1371
intro 1372
intro 1373
gen 1374
gen 1375
mp 49 1366 1376
intro 1377
spec 38 1 129
mp 3 1379 761
intro 1380
gen 1381
mp 41 1378 1382
intro 1383
= 394 1
spec 33 0 129
add0 1
law 1387
mp 1385 1386 1388
intro 1389
gen 1390
mp 36 1384 1391
intro 1392
+ 50 18
= 1394 1
+ 145 5
= 1396 1
+ 1192 1
+ 563 1
+ 17 51
= 1399 1400
spec 1169 17 1170
spec 1401 1 1402
= 1396 13
= 51 1103
spec 15 17 129
spec 1405 5 1406
refl 19
law 1408
subst 1404 18 1192 1407 1409
subst 1397 1398 26 1403 1410
= 1 1396
+ 50 25
= 146 1413
= 1297 1213
all 1415
spec 23 17 129
spec 1416 5 1417
spec 1414 1 1418
subst 1412 19 20 1419 1409
subst 1395 19 26 1411 1420
gen 1421
gen 1422
gen 1423
mp 30 1393 1424
intro 1425
s 1
+ 18 1427
+ 5 1427
+ 17 1429
= 1428 1430
imp 21 1431
all 1432
+ 8 0
+ 5 394
= 1434 1435
ind 21
+ 18 0
= 1438 1
= 1 178
refl 394
law 1441
subst 1440 394 1 1388 1442
subst 181 1 394 1443 183
add0 8
law 1445
subst 1439 8 1435 1444 1446
mp 1436 1437 1447
+ 145 6
= 1449 1
s 19
s 1396
= 1452 1
s 20
s 1394
= 1455 1
+ 17 9
s 18
+ 50 1458
= 1459 51
+ 17 6
= 1 1461
addS 5 1
law 1463
refl 1429
law 1465
subst 1462 1429 9 1464 1466
refl 1457
law 1468
subst 1460 9 1429 1467 1469
= 1 1459
addS 17 8
law 1472
subst 1471 1457 1454 1473 1469
subst 1456 1457 1430 1470 1474
= 1452 1427
refl 1451
law 1477
subst 1476 19 20 129 1478
subst 1453 1454 1430 1475 1479
addS 18 1
law 1481
subst 1450 1451 1430 1480 1482
intro 1483
gen 1484
mp 1433 1448 1485
gen 1486
gen 1487
mp 24 1426 1488
intro 1489
+ 1427 5
= 1429 1491
imp 14 1492
all 1493
= 394 2
ind 14
subst 1367 1 2 815 1388
mp 1495 1496 1497
= 1461 1
= 1458 1
s 13
+ 6 17
= 1 1502
spec 11 1 129
spec 10 5 1504
refl 1491
law 1506
subst 1503 1491 1501 1505 1507
= 1458 1427
refl 9
law 1510
subst 1509 8 13 129 1511
subst 1500 1501 1491 1508 1512
subst 1499 9 1491 1513 1464
intro 1514
gen 1515
mp 1494 1498 1516
gen 1517
mp 16 1490 1518
intro 1519
+ 6 1427
s 1429
= 1521 1522
imp 10 1523
all 1524
+ 1427 0
s 394
= 1526 1527
ind 10
+ 6 0
= 1530 1
= 6 1427
refl 1427
law 1533
subst 1532 1 394 1443 1534
add0 1427
law 1536
subst 1531 1427 1527 1535 1537
mp 1528 1529 1538
s 17
+ 1540 6
= 1541 1
s 7
+ 1540 5
s 1544
= 1545 1
s 9
s 1458
= 1548 1427
refl 1547
law 1550
subst 1549 9 1429 1467 1551
= 1545 1427
refl 1543
law 1554
subst 1553 7 9 129 1555
subst 1546 1547 1522 1552 1556
addS 6 1
law 1558
subst 1542 1543 1522 1557 1559
intro 1560
gen 1561
mp 1525 1539 1562
gen 1563
mp 12 1520 1564
intro 1565
+ 0 1427
= 1567 1427
imp 3 1568
all 1569
+ 0 0
= 1571 0
ind 3
add0 0
law 1574
mp 1572 1573 1575
+ 0 6
= 1577 1
s 2
s 267
= 1580 1427
refl 1579
law 1582
subst 1581 2 1 129 1583
addS 0 1
law 1585
subst 1578 1579 1427 1584 1586
intro 1587
gen 1588
mp 1570 1576 1589
mp 4 1566 1590"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 12
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 1
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 12 result0
    (link Peanis.Theory.pa target part0.rest 1 result1 bodyOk))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = ((n1 * n2) + n3)) → ((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((n4 = 0) → ((((n0 + n2) + n5) = ((n1 + n3) + n4)) → ((∀ n6 : Nat, ((((n4 + n5) + n6) = ((n0 + n1) + (n2 + n3))) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((n5 = 0) → ((((n0 + n2) + n5) = ((n1 + n3) + n4)) → ((∀ n6 : Nat, ((((n4 + n5) + n6) = ((n0 + n1) + (n2 + n3))) → False)) → False))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n0 = ((n1 * n2) + n3)) → (∃ n4 : Nat, ((n3 + n4) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((n4 = 0) → ((((n0 + n2) + n5) = ((n1 + n3) + n4)) → (∃ n6 : Nat, (((n4 + n5) + n6) = ((n0 + n1) + (n2 + n3)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((n5 = 0) → ((((n0 + n2) + n5) = ((n1 + n3) + n4)) → (∃ n6 : Nat, (((n4 + n5) + n6) = ((n0 + n1) + (n2 + n3)))))))))))))) :=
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
