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
  peanis_table% "v n1
z
s 1
= 0 2
bot
imp 3 4
s 2
v n0
+ 6 7
* 2 0
s 9
= 8 10
imp 11 4
all 12
imp 13 4
v n2
* 7 10
+ 16 2
= 15 17
imp 18 4
all 19
imp 20 4
imp 21 4
imp 14 22
imp 23 4
s 15
+ 25 7
v n6
= 26 27
imp 28 4
all 29
imp 30 4
s 0
+ 32 7
v n3
* 25 34
s 35
= 33 36
imp 37 4
all 38
imp 39 4
v n4
* 7 36
+ 42 0
= 41 43
imp 44 4
all 45
imp 46 4
imp 47 4
imp 40 48
imp 49 4
* 25 0
s 51
+ 52 7
s 25
* 54 34
s 55
= 53 56
imp 57 4
all 58
imp 59 4
* 7 56
+ 61 51
= 41 62
imp 63 4
all 64
imp 65 4
imp 66 4
imp 60 67
imp 68 4
imp 50 69
imp 31 70
all 71
all 72
s 34
+ 74 7
s 41
* 76 0
s 77
= 75 78
imp 79 4
all 80
imp 81 4
* 7 78
+ 83 34
= 15 84
imp 85 4
all 86
imp 87 4
imp 88 4
imp 82 89
imp 90 4
imp 91 4
imp 73 92
imp 93 4
imp 94 4
imp 24 95
imp 96 4
imp 97 4
all 98
imp 99 4
imp 100 4
all 101
imp 102 4
* 0 7
= 104 41
imp 105 4
all 106
imp 107 4
= 104 15
imp 109 4
all 110
imp 111 4
= 7 2
imp 112 113
imp 108 114
all 115
imp 103 116
all 117
= 15 2
imp 119 113
imp 119 4
= 8 0
imp 122 4
all 123
imp 124 4
= 104 34
imp 126 4
all 127
imp 128 4
= 33 15
imp 130 4
all 131
imp 132 4
imp 108 4
imp 133 134
imp 125 135
all 136
imp 137 4
imp 129 138
imp 139 4
imp 140 4
imp 125 141
imp 142 4
imp 121 143
imp 144 4
imp 120 145
imp 146 4
= 26 0
imp 148 4
all 149
imp 150 4
imp 147 151
all 152
imp 118 153
imp 153 118
imp 155 4
imp 154 156
imp 157 4
imp 5 158
all 159
all 160"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
s 51
+ 253 1
* 51 5
s 255
= 254 256
imp 257 89
all 258
imp 259 89
* 1 256
+ 261 51
= 17 262
imp 263 89
all 264
imp 265 89
imp 266 89
imp 260 267
imp 268 89
= 184 0
imp 270 89
all 271
imp 272 89
* 183 127
s 274
= 7 275
imp 276 89
all 277
imp 278 89
* 1 275
+ 280 5
= 142 281
imp 282 89
all 283
imp 284 89
imp 285 89
imp 279 286
imp 287 89
* 183 5
s 289
+ 290 1
s 183
* 292 127
s 293
= 291 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 289
= 142 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
imp 288 307
imp 273 308
all 309
all 310
imp 269 89
imp 311 312
imp 313 89
imp 314 89
imp 269 315
imp 316 89
imp 317 89
all 318
imp 319 89
imp 320 89
all 321
imp 322 89
+ 51 1
= 324 6
imp 325 89
all 326
imp 327 89
all 328
= 324 17
imp 330 89
all 331
imp 332 89
= 324 5
imp 334 89
all 335
imp 336 89
= 324 69
imp 338 89
all 339
imp 340 89
imp 337 341
imp 333 342
all 343
all 344
* 127 1
= 346 17
imp 347 89
all 348
imp 349 89
= 346 69
imp 351 89
all 352
imp 353 89
imp 350 354
all 355
all 356
all 357
imp 188 123
all 359
all 360
= 25 69
imp 362 89
all 363
imp 364 89
imp 337 365
all 366
all 367
= 8 127
imp 369 89
all 370
imp 371 89
= 59 17
imp 373 89
all 374
imp 375 89
imp 372 376
imp 337 377
all 378
imp 136 89
imp 379 380
imp 381 89
imp 382 89
imp 337 383
imp 384 89
imp 385 89
all 386
imp 387 89
all 388
all 389
s 127
= 7 391
imp 392 89
all 393
imp 394 89
* 391 1
+ 396 5
= 397 17
imp 398 89
all 399
imp 400 89
imp 401 89
imp 395 402
imp 403 89
imp 404 89
all 405
imp 406 89
all 407
all 408
* 275 1
+ 410 5
= 411 142
imp 412 89
all 413
imp 414 89
imp 415 89
imp 279 416
imp 417 89
imp 418 288
all 419
all 420
all 421
all 422
imp 288 89
all 424
imp 425 89
all 426
all 427
all 428
imp 337 212
all 430
* 5 5
* 5 432
s 433
= 58 434
imp 435 89
all 436
imp 437 89
imp 337 438
all 439
* 127 17
* 441 59
* 163 70
= 442 443
all 444
all 445
all 446
all 447
= 324 142
imp 449 89
all 450
imp 451 89
= 8 142
imp 453 89
all 454
imp 455 89
v n5
= 59 457
imp 458 89
all 459
imp 460 89
imp 456 461
imp 337 462
all 463
= 25 127
imp 465 89
all 466
imp 467 89
* 183 457
s 469
* 470 5
* 391 457
s 472
* 473 1
s 474
= 471 475
imp 476 89
all 477
imp 478 89
imp 479 89
all 480
imp 481 89
imp 249 482
imp 468 483
imp 464 484
imp 452 485
all 486
all 487
all 488
all 489
s 70
* 5 491
+ 492 1
* 17 493
s 494
s 69
* 496 491
= 495 497
all 498
all 499
all 500
= 59 127
imp 502 89
all 503
imp 504 89
imp 219 505
imp 337 506
all 507
= 7 127
imp 509 89
all 510
imp 511 89
* 6 142
s 513
* 514 1
* 391 142
s 516
* 517 17
s 518
= 515 519
imp 520 89
all 521
imp 522 89
imp 512 523
all 524
imp 525 89
all 526
imp 527 89
imp 508 528
imp 333 529
all 530
all 531
s 396
+ 441 5
* 533 534
+ 17 535
* 1 534
+ 537 17
* 538 391
+ 539 5
= 536 540
all 541
all 542
all 543
all 544
= 184 517
imp 546 89
all 547
imp 548 89
* 1 517
+ 550 17
= 457 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 549 556
imp 557 89
* 517 1
= 559 5
imp 560 89
all 561
imp 562 89
+ 457 5
= 564 551
imp 565 89
all 566
imp 567 89
imp 568 89
imp 549 569
imp 570 89
imp 563 571
imp 558 572
all 573
all 574
all 575
all 576
all 577
= 324 127
imp 579 89
all 580
imp 581 89
= 59 142
imp 583 89
all 584
imp 585 89
imp 372 586
imp 337 587
all 588
= 5 551
imp 590 89
all 591
imp 592 89
imp 593 89
imp 549 594
imp 595 89
= 184 457
imp 597 89
all 598
imp 599 89
v n6
* 183 601
s 602
= 7 603
imp 604 89
all 605
imp 606 89
v n7
* 1 603
+ 609 5
= 608 610
imp 611 89
all 612
imp 613 89
imp 614 89
imp 607 615
imp 616 89
= 127 610
imp 618 89
all 619
imp 620 89
imp 621 89
imp 607 622
imp 623 89
imp 617 624
imp 600 625
all 626
all 627
imp 628 89
imp 596 629
imp 630 89
imp 631 89
all 632
imp 633 89
imp 372 634
imp 589 635
imp 582 636
all 637
all 638
all 639
all 640
imp 288 456
all 642
all 643
all 644
all 645
s 142
+ 647 1
s 457
= 648 649
imp 650 89
all 651
imp 652 89
* 647 5
+ 654 127
= 655 457
* 647 1
+ 657 17
= 658 457
imp 659 219
imp 656 660
imp 653 661
all 662
all 663
all 664
all 665
all 666
all 667
= 184 391
imp 669 89
all 670
imp 671 89
+ 396 17
= 673 142
imp 674 89
all 675
imp 676 89
imp 677 89
imp 672 678
imp 679 89
= 397 142
imp 681 89
all 682
imp 683 89
imp 684 89
imp 395 685
imp 686 89
imp 687 119
imp 680 688
all 689
all 690
all 691
all 692
imp 288 418
all 694
all 695
all 696
all 697
= 7 517
imp 699 89
all 700
imp 701 89
+ 550 5
= 457 703
imp 704 89
all 705
imp 706 89
imp 707 89
imp 702 708
imp 709 89
imp 710 119
imp 558 711
all 712
all 713
all 714
all 715
all 716
= 143 5
imp 718 89
all 719
imp 720 89
* 183 142
s 722
= 7 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 5
= 127 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
imp 617 736
imp 600 737
all 738
all 739
imp 740 89
all 741
imp 742 89
imp 721 743
imp 379 744
imp 337 745
all 746
all 747
all 748
all 749
+ 391 1
s 654
= 751 752
imp 753 89
all 754
imp 755 89
* 1 752
+ 757 127
= 17 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 756 763
imp 764 89
= 184 601
imp 766 89
all 767
imp 768 89
* 183 608
s 770
= 7 771
imp 772 89
all 773
imp 774 89
v n8
* 1 771
+ 777 5
= 776 778
imp 779 89
all 780
imp 781 89
imp 782 89
imp 775 783
imp 784 89
imp 785 288
imp 769 786
all 787
all 788
imp 789 89
imp 765 790
imp 791 89
imp 792 89
all 793
imp 794 89
imp 795 89
all 796
imp 797 89
all 798
all 799
all 800
all 801
* 183 776
s 803
= 7 804
imp 805 89
all 806
imp 807 89
v n9
* 1 804
+ 810 5
= 809 811
imp 812 89
all 813
imp 814 89
imp 815 89
imp 808 816
imp 817 89
imp 818 617
imp 600 819
all 820
all 821
= 184 127
imp 823 89
all 824
imp 825 89
= 457 729
imp 827 89
all 828
imp 829 89
imp 830 89
imp 727 831
imp 832 89
imp 833 617
imp 826 834
imp 822 835
all 836
all 837
all 838
all 839
all 840
all 841
all 842
imp 769 308
all 844
all 845
imp 765 89
imp 846 847
imp 848 89
imp 849 89
imp 269 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 855 89
all 856
imp 857 89
s 601
= 184 859
imp 860 89
all 861
imp 862 89
imp 863 308
all 864
all 865
* 647 127
s 867
+ 868 1
s 647
* 870 5
s 871
= 869 872
imp 873 89
all 874
imp 875 89
* 1 872
+ 877 867
= 17 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 876 883
imp 884 89
imp 885 89
imp 866 886
imp 887 89
imp 888 89
imp 269 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 858 897
all 898
all 899
imp 858 89
all 901
imp 902 89
all 903
= 70 5
imp 905 89
all 906
imp 907 89
= 5 51
imp 909 89
= 254 5
imp 911 89
all 912
imp 913 89
= 1 51
imp 915 89
= 1 5
imp 916 917
imp 376 918
all 919
imp 920 89
imp 914 921
imp 922 89
imp 923 89
imp 202 924
imp 910 925
imp 908 926
all 927
all 928
= 254 17
imp 930 89
all 931
imp 932 89
imp 201 924
imp 933 934
imp 908 935
all 936
all 937
imp 917 89
imp 939 89
imp 916 940
imp 941 89
imp 942 89
imp 376 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 924 948
imp 914 949
all 950
= 48 5
imp 952 89
all 953
imp 954 89
imp 955 206
all 956
= 5 0
imp 958 89
imp 207 959
imp 908 960
all 961
all 962
imp 207 123
imp 908 964
all 965
all 966
imp 249 89
imp 914 968
imp 969 89
imp 970 89
imp 376 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 924 976
imp 914 977
all 978
imp 376 89
imp 249 980
imp 914 981
all 982
imp 983 89
imp 914 984
imp 985 89
imp 923 986
imp 986 923
imp 988 89
imp 987 989
imp 990 89
all 991
= 346 5
imp 993 89
all 994
imp 995 89
imp 908 996
imp 350 997
all 998
all 999
all 1000
imp 505 89
imp 249 1002
imp 914 1003
all 1004
imp 1005 89
imp 376 1006
imp 1007 89
imp 1008 89
imp 914 1009
imp 1010 89
imp 1011 923
all 1012
all 1013
imp 909 915
imp 910 1011
imp 1016 89
imp 1015 1017
imp 1018 89
imp 1019 923
all 1020
imp 916 1021
all 1022
imp 505 915
imp 586 1024
all 1025
imp 376 915
imp 505 1027
imp 1026 1028
all 1029
all 1030
all 1031
imp 1019 376
all 1033
all 1034
= 751 872
imp 1036 89
all 1037
imp 1038 89
+ 877 127
= 17 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 1039 1045
imp 1046 89
imp 1047 89
imp 866 1048
imp 1049 89
imp 1050 89
imp 269 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
= 184 608
imp 1060 89
all 1061
imp 1062 89
imp 1063 308
all 1064
all 1065
* 649 5
s 1067
= 751 1068
imp 1069 89
all 1070
imp 1071 89
* 1 1068
+ 1073 127
= 17 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1072 1079
imp 1080 89
imp 1081 89
imp 1066 1082
imp 1083 89
imp 1084 89
imp 269 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
* 183 1
= 5 1094
imp 1095 89
imp 1093 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1059 1101
all 1102
all 1103
imp 858 908
imp 333 1105
all 1106
all 1107
imp 119 908
all 1109
all 1110
= 751 256
imp 1112 89
all 1113
imp 1114 89
+ 261 127
= 17 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1115 1121
imp 1122 89
imp 1123 89
imp 311 1124
imp 1125 89
imp 1126 89
imp 269 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 915
all 1136
= 648 1068
imp 1138 89
all 1139
imp 1140 89
+ 1073 142
= 17 1142
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
imp 1141 1147
imp 1148 89
imp 1149 89
imp 1066 1150
imp 1151 89
imp 1152 89
imp 269 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1093 119
imp 1161 1162
all 1163
all 1164
all 1165
+ 776 601
= 184 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 308
all 1172
all 1173
+ 601 142
s 1175
* 1176 5
s 1177
= 751 1178
imp 1179 89
all 1180
imp 1181 89
* 1 1178
+ 1183 127
= 17 1184
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
imp 1182 1189
imp 1190 89
imp 1191 89
imp 1174 1192
imp 1193 89
imp 1194 89
imp 269 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 996
all 1204
all 1205
imp 858 1206
all 1207
all 1208
= 184 776
imp 1210 89
all 1211
imp 1212 89
imp 1213 308
all 1214
all 1215
* 859 5
s 1217
= 648 1218
imp 1219 89
all 1220
imp 1221 89
* 1 1218
+ 1223 142
= 17 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1222 1229
imp 1230 89
imp 1231 89
imp 1216 1232
imp 1233 89
imp 1234 89
imp 269 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1093 908
imp 1243 1244
all 1245
all 1246
imp 123 1247
all 1248
all 1249
imp 858 996
all 1251
imp 123 1252
imp 333 1253
all 1254
all 1255
* 0 0
+ 1257 1
= 1258 0
imp 1259 89
all 1260
imp 1261 89
* 51 51
= 324 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 201 89
imp 1271 219
all 1272
all 1273
s 432
+ 1275 1
* 6 6
= 1276 1277
imp 1278 89
all 1279
imp 1280 89
all 1281
+ 432 1
= 1283 432
imp 1284 89
all 1285
imp 1286 89
imp 1281 89
imp 1287 1288
imp 1289 89
all 1290
= 1283 17
imp 1292 89
all 1293
imp 1294 89
= 184 1277
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
imp 1295 1300
imp 1301 89
= 1283 391
imp 1303 89
all 1304
imp 1305 89
s 391
+ 1307 1
= 1308 1277
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1306 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1302 1318
all 1319
all 1320
imp 1302 89
all 1322
imp 1323 89
all 1324
= 648 127
imp 1326 89
all 1327
imp 1328 89
s 161
+ 1330 1
= 1331 163
imp 1332 89
all 1333
imp 1334 89
imp 123 1335
imp 333 1336
imp 1329 1337
all 1338
all 1339
all 1340
all 1341
= 7 432
imp 1343 89
all 1344
imp 1345 89
imp 914 1346
all 1347
imp 1302 249
imp 933 1349
all 1350
all 1351
all 1349
imp 914 1353
all 1354
* 17 17
+ 1356 1
= 1357 127
imp 1358 89
all 1359
imp 1360 89
= 1283 127
imp 1362 89
all 1363
imp 1364 89
= 751 1277
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
imp 1365 1370
imp 1371 89
imp 1372 123
imp 1361 1373
all 1374
all 1375
all 1376
all 1373
imp 1378 980
imp 914 1379
all 1380
imp 1381 89
imp 914 1382
imp 1383 89
imp 923 1384
imp 1384 923
imp 1386 89
imp 1385 1387
imp 1388 89
all 1389
imp 219 1002
imp 914 1391
all 1392
= 1 17
imp 916 1394
imp 505 1395
all 1396
imp 1397 89
imp 933 1398
imp 1399 89
imp 1393 1400
imp 1299 1401
imp 933 1402
all 1403
all 1404
= 254 253
imp 1406 89
all 1407
imp 1408 89
= 59 253
imp 1410 89
all 1411
imp 1412 89
= 1 253
imp 916 1414
imp 1413 1415
all 1416
imp 1417 89
imp 1409 1418
imp 1419 89
imp 923 980
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 916 1425
all 1426
imp 505 980
imp 923 1428
all 1429
all 1028
imp 1430 1431
all 1432
all 1433
imp 1011 89
all 1435
imp 1436 89
imp 1437 89
all 1005
imp 1438 1439
all 1440
imp 586 89
imp 249 1442
imp 914 1443
all 1444
imp 1445 89
imp 505 1446
imp 1447 89
imp 1448 89
imp 914 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 376 1454
imp 914 1455
all 1456
all 1457
imp 1019 89
all 1459
imp 1460 89
all 1461
imp 376 119
imp 908 1463
all 1464
all 1465
= 59 51
imp 1467 89
all 1468
imp 1469 89
imp 1470 915
all 1471
imp 1470 89
imp 923 1473
all 1474
imp 231 89
all 1476
imp 1477 89
imp 1478 206
all 1479
imp 376 376
imp 102 1481
all 1482
imp 1483 89
imp 92 1484
imp 1485 89
imp 1486 89
imp 102 1487
imp 1488 89
all 1489
+ 69 1
= 1491 127
imp 1492 89
imp 512 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 337 1501
all 1502
all 1503
= 17 0
= 1 127
imp 1505 1506
+ 346 5
= 1508 142
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
imp 512 1513
imp 1514 89
imp 582 1515
imp 1516 89
imp 1507 1517
imp 1518 89
imp 1495 1519
all 1520
all 1521
all 1522
all 1523
imp 958 1394
+ 70 5
= 1526 127
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 249 1531
imp 1532 89
imp 333 1533
imp 1534 89
imp 1525 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
all 1540
all 1541
imp 505 376
imp 586 1543
all 1544
imp 1545 89
imp 376 1546
imp 1547 89
imp 1548 89
imp 505 1549
imp 1550 89
imp 586 376
imp 505 1552
all 1553
imp 1554 89
imp 505 1555
imp 1556 89
imp 1557 89
imp 376 1558
imp 1559 89
imp 1551 1560
all 1561
all 1562
all 1563
= 346 18
imp 1565 89
all 1566
imp 1567 89
imp 1568 996
imp 350 1569
all 1570
all 1571
all 1572
imp 1568 350
imp 996 1574
all 1575
all 1576
all 1577
+ 17 163
+ 0 346
= 1579 1580
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1587 908
all 1588
all 1589
* 457 5
+ 142 1591
* 457 1
+ 127 1593
= 1592 1594
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
+ 127 1591
+ 17 1593
= 1602 1603
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
= 1592 1603
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1610 1617
imp 1601 1618
all 1619
all 1620
all 1621
all 1622
* 142 5
+ 127 1624
* 142 1
+ 17 1626
= 1625 1627
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
+ 17 1624
+ 127 1626
= 1635 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1634 1643
all 1644
all 1645
all 1646
= 1626 127
imp 1648 89
all 1649
imp 1650 89
imp 1634 1610
imp 1651 1652
all 1653
all 1654
all 1655
all 1656
imp 908 1587
all 1658
all 1659
imp 461 376
imp 586 1661
all 1662
imp 1663 89
imp 586 1664
imp 1665 89
imp 1666 89
imp 505 1667
imp 1668 89
imp 505 1661
all 1670
imp 1671 89
imp 586 1672
imp 1673 89
imp 1674 89
imp 376 1675
imp 1676 89
imp 1669 1677
imp 1601 1678
all 1679
all 1680
all 1681
all 1682
imp 1505 958
= 7 142
imp 1685 89
all 1686
imp 1687 89
+ 441 1
= 1689 142
imp 1690 89
imp 1688 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 582 1696
imp 1697 89
imp 1684 1698
imp 1699 89
imp 1495 1700
all 1701
all 1702
all 1703
all 1704
imp 958 206
imp 333 1498
imp 1707 89
imp 1706 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
all 1713
all 1714
= 751 457
imp 1716 89
all 1717
imp 1718 89
* 142 127
+ 1720 17
= 1721 457
imp 1722 89
imp 1719 1723
imp 1724 89
= 7 457
imp 1726 89
all 1727
imp 1728 89
+ 1624 1
= 1730 457
imp 1731 89
imp 1729 1732
imp 1733 89
= 127 5
= 17 1
imp 1736 89
imp 1735 1737
imp 1738 89
imp 1734 1739
imp 1725 1740
all 1741
all 1742
all 1743
all 1744
all 1745
all 1746
imp 1519 1495
imp 1700 1748
imp 582 1749
all 1750
all 1751
all 1752
all 1753
imp 1519 1492
imp 1700 1755
all 1756
all 1757
all 1758
all 1759
+ 142 346
= 1579 1761
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1537 1768
all 1769
all 1770
all 1771
= 127 0
= 5 17
imp 1773 1774
= 184 142
imp 1776 89
all 1777
imp 1778 89
+ 1626 17
= 1780 127
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 1779 1785
imp 1786 89
imp 452 1787
imp 1788 89
imp 1775 1789
imp 1790 89
imp 461 1552
all 1792
imp 1793 89
imp 505 1794
imp 1795 89
imp 1796 89
imp 586 1797
imp 1798 89
imp 1677 1799
imp 1791 1800
all 1801
all 1802
all 1803
all 1804
imp 1551 89
all 1806
imp 1807 89
imp 468 1808
all 1809
all 1810
all 1811
all 1808
all 1813
* 441 1
= 1815 163
imp 1816 89
all 1817
imp 1818 89
imp 908 1819
all 1820
all 1821
all 1822
imp 1505 89
imp 1819 908
imp 1824 1825
all 1826
all 1827
all 1828
= 346 457
imp 1830 89
all 1831
imp 1832 89
= 346 142
imp 1834 89
all 1835
imp 1836 89
= 59 601
imp 1838 89
all 1839
imp 1840 89
imp 461 586
imp 1841 1842
all 1843
imp 1844 89
imp 1837 1845
imp 1846 89
imp 1847 89
imp 1833 1848
imp 1849 89
* 17 457
= 59 1851
imp 1852 89
all 1853
imp 1854 89
* 17 142
= 59 1856
imp 1857 89
all 1858
imp 1859 89
* 17 127
= 59 1861
imp 1862 89
all 1863
imp 1864 89
imp 1860 1865
imp 1855 1866
imp 1850 1867
all 1868
all 1869
all 1870
all 1871
all 1872
= 55 17
imp 1874 89
all 1875
imp 1876 89
imp 376 1470
imp 505 1878
all 1879
imp 1880 89
imp 97 1881
imp 1882 89
imp 1883 89
imp 1877 1884
imp 1885 89
imp 1431 1886
all 1887
all 1888
imp 376 1024
all 1890
= 59 441
imp 1892 89
all 1893
imp 1894 89
imp 1895 505
imp 505 1895
imp 1897 89
imp 1896 1898
imp 1899 89
imp 1891 1900
all 1901
all 1902
all 1903
imp 586 915
imp 376 1905
all 1906
imp 1895 376
imp 376 1895
imp 1909 89
imp 1908 1910
imp 1911 89
imp 1907 1912
all 1913
all 1914
all 1915
imp 996 132
imp 858 1917
all 1918
all 1919
imp 923 1920
all 1921
imp 586 1027
all 1923
imp 858 1924
all 1925
imp 249 1926
imp 1400 1927
all 1928
all 1929
= 17 51
imp 1931 915
imp 1931 89
imp 1933 1451
imp 1934 89
imp 1932 1935
imp 1936 89
imp 1937 219
all 1938
imp 376 1939
imp 914 1940
all 1941
all 1942
imp 1937 201
all 1944
imp 1945 1926
imp 1926 1945
hyp
imp 219 89
spec 251 1 1948
spec 250 5 1950
imp 1093 89
all 1952
spec 903 5 1948
= 254 51
imp 1955 89
all 1956
imp 1957 89
spec 196 51 1948
= 127 51
imp 1960 909
imp 1960 89
= 70 142
imp 1963 89
all 1964
imp 1965 89
imp 461 89
imp 512 1967
imp 914 1968
all 1969
imp 1970 89
imp 1966 1971
imp 1972 89
imp 1973 89
imp 933 1974
imp 1975 89
imp 1962 1976
imp 1977 89
imp 1961 1978
imp 1979 89
= 142 51
imp 1981 915
imp 1981 89
imp 1841 89
imp 249 1984
imp 914 1985
all 1986
imp 1987 89
imp 461 1988
imp 1989 89
imp 1990 89
imp 914 1991
imp 1992 89
imp 1983 1993
imp 1994 89
imp 1982 1995
imp 1996 89
imp 1997 923
spec 1022 127 1948
mp 1962 1999 1948
spec 1998 5 2000
mp 1980 2001 1948
mp 933 1948 1948
intro 2003
intro 2004
mp 1399 2002 2005
intro 2006
dne 2007
subst 914 5 51 1948 2008
mp 1958 1959 2009
intro 2010
imp 461 1027
all 2012
imp 1841 1024
all 2014
imp 2015 2012
= 59 608
imp 2017 89
all 2018
imp 2019 89
imp 2020 1024
all 2021
imp 1841 1027
imp 2022 2023
all 2024
spec 1031 127 1948
spec 2025 1 2026
spec 2016 5 2027
= 751 1218
imp 2029 89
all 2030
imp 2031 89
+ 1223 127
= 17 2033
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
imp 2032 2038
imp 2039 89
imp 2040 89
imp 1216 2041
imp 2042 89
imp 2043 89
imp 269 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
all 2023
imp 2052 2053
spec 2054 1 1948
mp 1093 2055 1948
mp 2013 2028 2056
imp 1997 461
spec 1034 127 1948
spec 2058 5 2059
mp 1980 2060 1948
mp 1966 2057 2061
imp 2052 996
= 1626 5
imp 2064 89
all 2065
imp 2066 89
imp 858 2067
all 2068
imp 136 2069
imp 582 2070
spec 1255 5 1948
spec 2071 17 2072
= 324 253
imp 2074 89
all 2075
imp 2076 89
imp 914 337
imp 2077 2078
imp 123 337
imp 333 2080
all 2081
spec 140 51 1948
spec 2082 253 2083
spec 2079 5 2084
spec 117 51 1948
mp 2077 2085 2086
mp 933 2087 2008
mp 333 2073 2088
mp 468 2089 1948
spec 2063 1 2090
mp 1093 2091 1948
mp 908 2062 2092
mp 909 2011 2093
mp 89 1948 2094
intro 2095
gen 2096
mp 1953 1954 2097
intro 2098
dne 2099
intro 2100
mp 1949 1951 2101
intro 2102
gen 2103
intro 2104
mp 1947 1948 2105
imp 586 980
imp 923 2107
all 2108
imp 461 980
imp 923 2110
all 2111
imp 2112 2013
spec 1433 17 1948
spec 2113 1 2114
imp 1997 89
all 2116
spec 1461 127 1948
= 70 127
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
mp 1399 1948 2005
intro 2124
dne 2125
subst 914 5 51 1948 2126
mp 1958 1959 2127
intro 2128
= 70 17
imp 2130 89
all 2131
imp 2132 89
imp 505 1905
all 2134
imp 461 915
imp 586 2136
all 2137
imp 2138 2134
imp 461 1024
all 2140
imp 2141 1923
all 2142
spec 1031 5 1948
spec 2143 17 2144
spec 2139 5 2145
+ 649 1
= 2147 1218
imp 2148 89
all 2149
imp 2150 89
+ 1223 457
= 17 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2151 2157
imp 2158 89
imp 2159 89
imp 1216 2160
imp 2161 89
imp 2162 89
imp 269 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
= 184 809
imp 2172 89
all 2173
imp 2174 89
imp 2175 308
all 2176
all 2177
s 608
* 2179 5
s 2180
= 751 2181
imp 2182 89
all 2183
imp 2184 89
* 1 2181
+ 2186 127
= 17 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 2185 2192
imp 2193 89
imp 2194 89
imp 2178 2195
imp 2196 89
imp 2197 89
imp 269 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 1924
= 648 17
imp 2208 89
all 2209
imp 2210 89
= 254 127
imp 2212 89
all 2213
imp 2214 89
imp 916 1506
imp 586 2216
all 2217
imp 2218 89
imp 2215 2219
imp 2220 89
imp 858 2013
all 2222
imp 512 2223
imp 2221 2224
spec 1929 5 1948
spec 2225 127 2226
mp 1400 2227 1948
= 648 5
imp 2229 89
all 2230
imp 2231 89
= 2147 17
imp 2233 89
all 2234
imp 2235 89
= 2147 5
imp 2237 89
all 2238
imp 2239 89
imp 123 2240
imp 2236 2241
+ 859 1
= 2243 17
imp 2244 89
all 2245
imp 2246 89
= 2243 5
imp 2248 89
all 2249
imp 2250 89
imp 123 2251
imp 2247 2252
all 2253
spec 140 391 1948
spec 2254 1 2255
spec 2242 5 2256
= 457 51
imp 2258 915
imp 2258 89
imp 2020 89
imp 249 2261
imp 914 2262
all 2263
imp 2264 89
imp 1841 2265
imp 2266 89
imp 2267 89
imp 914 2268
imp 2269 89
imp 2260 2270
imp 2271 89
imp 2259 2272
imp 2273 89
imp 2274 2240
spec 2275 1 1948
mp 1997 2276 1948
mp 2232 2257 2277
imp 2274 372
= 70 457
imp 2280 89
all 2281
imp 2282 89
= 601 51
imp 2284 915
imp 2284 89
= 59 776
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 249 2291
imp 914 2292
all 2293
imp 2294 89
imp 2020 2295
imp 2296 89
imp 2297 89
imp 914 2298
imp 2299 89
imp 2286 2300
imp 2301 89
imp 2285 2302
imp 2303 89
imp 2304 219
all 2305
imp 1841 2306
imp 914 2307
spec 1942 142 1948
spec 2308 5 2309
mp 933 2310 2126
mp 2283 2311 1948
spec 2279 1 2312
mp 1997 2313 1948
mp 219 2278 2314
mp 2211 2228 2315
spec 2207 17 2316
mp 2171 2317 1948
mp 2135 2146 2318
spec 92 5 1948
mp 2133 2319 2320
mp 2122 2321 1948
mp 909 2129 2322
intro 2323
mp 2123 1948 2324
intro 2325
gen 2326
mp 2117 2118 2327
intro 2328
dne 2329
intro 2330
intro 2331
gen 2332
mp 2109 2115 2333
intro 2334
gen 2335
intro 2336
mp 1946 2106 2337
intro 2338
intro 2339
gen 2340
gen 2341
intro 2342
= 751 5
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2348 372
spec 1273 5 1948
spec 2349 1 2350
mp 1448 1948 1948
intro 2352
intro 2353
mp 1450 1948 2354
intro 2355
dne 2356
mp 1445 1948 1948
intro 2358
intro 2359
mp 1447 2357 2360
intro 2361
dne 2362
spec 1444 5 2363
mp 933 2364 1948
mp 201 2365 1948
mp 2122 2366 1948
intro 2367
mp 1934 1948 1948
intro 2369
intro 2370
mp 1936 1948 2371
intro 2372
dne 2373
mp 1933 2374 1948
mp 1451 2368 2375
intro 2376
mp 1271 2351 2377
mp 219 1948 2378
intro 2379
mp 1932 1948 1948
intro 2381
intro 2382
mp 1936 1948 2383
intro 2384
dne 2385
mp 1931 2386 1948
refl 1
law 2388
subst 917 1 51 2387 2389
mp 933 2087 1948
subst 372 51 1 2390 2391
mp 219 1948 2392
intro 2393
mp 1933 2380 2394
intro 2395
dne 2396
intro 2397
gen 2398
intro 2399
intro 2400
gen 2401
gen 2402
mp 1943 2343 2403
intro 2404
= 1626 17
imp 2406 89
all 2407
imp 2408 89
= 751 127
imp 2410 89
all 2411
imp 2412 89
spec 196 17 1948
= 751 142
imp 2415 89
all 2416
imp 2417 89
= 648 457
imp 2419 89
all 2420
imp 2421 89
+ 457 1
= 2423 5
imp 2424 89
all 2425
imp 2426 89
imp 2427 2232
imp 2422 2428
all 2242
spec 140 183 1948
spec 2430 127 2431
spec 2429 17 2432
mp 2418 2433 1948
= 1593 5
imp 2435 89
all 2436
imp 2437 89
= 2423 142
imp 2439 89
all 2440
imp 2441 89
imp 2438 2442
imp 2052 2443
* 601 1
= 2445 5
imp 2446 89
all 2447
imp 2448 89
+ 601 1
= 2450 17
imp 2451 89
all 2452
imp 2453 89
imp 2449 2454
imp 858 2455
all 2456
= 254 142
imp 2458 89
all 2459
imp 2460 89
= 1 142
imp 916 2462
imp 461 2463
all 2464
imp 2465 89
imp 2461 2466
imp 2467 89
spec 1921 127 1948
mp 2468 2469 1948
spec 2457 17 2470
spec 2444 5 2471
mp 1161 2472 1948
mp 2409 2473 1948
mp 147 2434 2474
mp 2413 2414 2475
intro 2476
mp 2465 1948 1948
intro 2478
intro 2479
mp 2467 1948 2480
intro 2481
dne 2482
spec 2464 1 2483
mp 586 2484 1948
mp 916 2485 1948
subst 505 1 127 2486 1948
mp 2409 2477 2487
intro 2488
dne 2489
intro 2490
intro 2491
gen 2492
intro 2493
gen 2494
intro 2495
intro 2496
gen 2497
gen 2498
mp 1930 2405 2499
intro 2500
= 128 183
imp 2502 89
all 2503
imp 2504 89
imp 996 2505
imp 1059 2506
all 2507
imp 1919 2508
all 2509
= 25 0
imp 2511 89
all 2512
imp 2513 89
imp 908 2514
imp 1135 2515
all 2516
ind 1919
= 70 51
imp 2519 89
all 2520
imp 2521 89
spec 1474 5 1948
mp 1400 2523 1948
spec 1136 1 1948
mp 1135 2525 1948
subst 996 1 51 2526 1948
mp 2522 2524 2527
intro 2528
dne 2529
intro 2530
intro 2531
gen 2532
mp 2517 2518 2533
= 184 2179
imp 2535 89
all 2536
imp 2537 89
imp 2538 308
all 2539
all 2540
s 649
* 2542 5
s 2543
= 751 2544
imp 2545 89
all 2546
imp 2547 89
* 1 2544
+ 2549 127
= 17 2550
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 2548 2555
imp 2556 89
imp 2557 89
imp 2541 2558
imp 2559 89
imp 2560 89
imp 269 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
= 5 396
imp 2570 89
imp 2052 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2569 2576
spec 1103 5 1948
spec 2577 1 2578
mp 1059 2579 1948
= 143 391
imp 2581 89
all 2582
imp 2583 89
= 1626 391
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
= 128 391
imp 2590 89
all 2591
imp 2592 89
imp 721 2427
imp 2442 2594
= 2450 5
imp 2596 89
all 2597
imp 2598 89
imp 123 2599
imp 2454 2600
all 2601
spec 140 127 1948
spec 2602 17 2603
spec 2595 183 2604
spec 2444 1 1948
mp 1093 2606 1948
* 391 5
= 1626 2608
imp 2609 89
all 2610
imp 2611 89
imp 2612 2067
imp 2067 2612
imp 2614 89
imp 2613 2615
= 59 647
imp 2617 89
all 2618
imp 2619 89
imp 2620 915
imp 461 2621
all 2622
= 59 649
imp 2624 89
all 2625
imp 2626 89
imp 2627 915
imp 376 2628
all 2629
* 647 17
= 59 2631
imp 2632 89
all 2633
imp 2634 89
imp 2635 376
imp 376 2635
imp 2637 89
imp 2636 2638
imp 2639 89
imp 2630 2640
= 59 859
imp 2642 89
all 2643
imp 2644 89
imp 2645 915
imp 376 2646
all 2647
* 649 17
= 59 2649
imp 2650 89
all 2651
imp 2652 89
imp 2653 376
imp 376 2653
imp 2655 89
imp 2654 2656
imp 2657 89
imp 2648 2658
all 2659
spec 1915 183 1948
spec 2660 1 2661
spec 2641 127 2662
= 1593 647
imp 2664 89
all 2665
imp 2666 89
= 1 457
imp 916 2668
imp 1841 2669
= 254 457
imp 2671 89
all 2672
imp 2673 89
all 2670
imp 2675 89
imp 2674 2676
mp 2675 1948 1948
intro 2678
intro 2679
mp 2677 1948 2680
intro 2681
dne 2682
spec 2670 1 2683
mp 461 2684 1948
mp 916 2685 1948
subst 2627 1 142 2686 1948
mp 2667 1948 2687
intro 2688
dne 2689
intro 2690
intro 2691
gen 2692
mp 2623 2663 2693
mp 2613 1948 1948
intro 2695
intro 2696
mp 2616 2694 2697
intro 2698
dne 2699
subst 2438 5 1094 1948 1948
mp 2612 2700 2701
mp 2067 2607 2702
mp 147 2605 2703
spec 117 17 1948
mp 2593 2704 2705
mp 2584 1948 2706
intro 2707
= 183 0
imp 2709 89
imp 207 2427
imp 2438 2711
spec 966 127 1948
spec 2712 183 2713
mp 2588 2714 1948
nz 17
law 2716
mp 2710 2715 2717
mp 2584 1948 2718
intro 2719
mp 2589 2708 2720
intro 2721
dne 2722
intro 2723
mp 1095 1948 1948
intro 2725
intro 2726
mp 1097 1948 2727
intro 2728
dne 2729
mp 1095 2724 2730
intro 2731
mp 1093 1948 1948
intro 2733
intro 2734
mp 1097 1948 2735
intro 2736
dne 2737
mp 1093 2732 2738
intro 2739
mp 1098 2740 1948
mp 2584 1948 2741
intro 2742
gen 2743
mp 1100 2580 2744
intro 2745
dne 2746
intro 2747
intro 2748
gen 2749
intro 2750
gen 2751
mp 2510 2534 2752
intro 2753
gen 2754
mp 1922 2501 2755
intro 2756
imp 1865 376
imp 376 1865
imp 2759 89
imp 2758 2760
imp 376 2136
all 2762
* 127 142
= 59 2764
imp 2765 89
all 2766
imp 2767 89
imp 2768 505
imp 505 2768
imp 2770 89
imp 2769 2771
imp 2772 89
imp 2763 2773
= 59 161
imp 2775 89
all 2776
imp 2777 89
imp 2778 586
imp 586 2778
imp 2780 89
imp 2779 2781
imp 2782 89
imp 1891 2783
all 2784
spec 1903 5 1948
spec 2785 17 2786
spec 2774 1 2787
mp 1907 2788 1948
mp 2758 1948 1948
intro 2790
intro 2791
mp 2761 2789 2792
intro 2793
dne 2794
* 5 17
* 1 127
= 346 2797
spec 66 17 1948
spec 2798 5 2799
subst 908 69 2796 2800 1948
mp 1865 2795 2801
intro 2802
mp 1908 1948 2803
= 1 441
refl 69
law 2806
subst 2805 69 2796 2800 2807
= 70 163
imp 2809 89
all 2810
imp 2811 89
imp 2122 2812
spec 357 1 1948
spec 356 5 2814
spec 2813 17 2815
mp 376 2816 1948
subst 908 2796 69 2808 2817
intro 2818
mp 1909 2804 2819
intro 2820
intro 2821
gen 2822
gen 2823
gen 2824
mp 1916 2757 2825
intro 2826
* 17 51
spec 53 17 1948
= 59 163
imp 2830 89
all 2831
imp 2832 89
imp 505 1470
imp 376 2834
all 2835
imp 2836 89
imp 1877 2837
imp 2838 89
imp 2839 89
imp 97 2840
imp 2841 89
= 55 127
imp 2843 89
all 2844
imp 2845 89
imp 586 1470
imp 505 2847
all 2848
imp 2849 89
imp 2846 2850
imp 2851 89
imp 2852 89
imp 1877 2853
imp 2854 89
= 59 1720
imp 2856 89
all 2857
imp 2858 89
* 142 51
= 59 2860
imp 2861 89
all 2862
imp 2863 89
imp 2859 2864
imp 2778 2865
imp 2855 2866
= 55 142
imp 2868 89
all 2869
imp 2870 89
imp 461 1470
imp 586 2872
all 2873
imp 2874 89
imp 2871 2875
imp 2876 89
imp 2877 89
imp 2846 2878
imp 2879 89
= 59 2828
imp 2881 89
all 2882
imp 2883 89
imp 1860 2884
imp 1865 2885
imp 2880 2886
all 2887
imp 1841 586
imp 461 2889
all 2890
imp 2891 89
imp 1833 2892
imp 2893 89
imp 2894 89
imp 1837 2895
imp 2896 89
imp 1855 1865
imp 1860 2898
imp 2897 2899
all 2900
all 2901
spec 1872 1 1948
spec 1871 5 2903
spec 2902 51 2904
spec 2888 17 2905
spec 2867 1 2906
spec 1888 1 1948
spec 1887 5 2908
mp 1891 2909 1948
mp 2842 2907 2910
* 1 17
= 2912 70
spec 2831 17 1948
= 1 163
spec 2798 1 2799
refl 70
law 2917
subst 2915 70 2912 2916 2918
mp 2913 2914 2919
intro 2920
mp 2833 2911 2921
mp 1895 2922 1948
subst 908 2828 17 2829 2923
intro 2924
mp 1896 1948 2925
= 70 1624
imp 2927 89
all 2928
imp 2929 89
imp 1966 2930
spec 356 17 2814
spec 2931 5 2932
mp 505 2933 1948
intro 2934
mp 1897 2926 2935
intro 2936
intro 2937
gen 2938
gen 2939
gen 2940
mp 1904 2827 2941
intro 2942
spec 97 5 1948
mp 1877 1948 2944
spec 97 1 1948
mp 97 1948 2946
spec 1110 1 1948
spec 1109 51 2948
spec 1025 1 1948
mp 505 2950 1948
mp 376 2951 1948
mp 915 2949 2952
intro 2953
intro 2954
gen 2955
mp 1880 2947 2956
intro 2957
mp 1883 2945 2958
intro 2959
intro 2960
gen 2961
gen 2962
mp 1889 2943 2963
intro 2964
* 127 601
= 59 2966
imp 2967 89
all 2968
imp 2969 89
* 127 457
= 59 2971
imp 2972 89
all 2973
imp 2974 89
* 142 608
= 59 2976
imp 2977 89
all 2978
imp 2979 89
* 142 601
= 59 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 376
imp 2980 2986
all 2987
imp 2988 89
imp 2975 2989
imp 2990 89
imp 2991 89
imp 2970 2992
imp 2993 89
imp 2994 89
all 2995
* 457 776
= 59 2997
imp 2998 89
all 2999
imp 3000 89
imp 3001 1543
all 3002
imp 3003 89
imp 376 3004
imp 3005 89
imp 3006 89
imp 2980 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
* 5 127
* 5 142
spec 1813 3014 1948
spec 3012 3013 3015
= 70 2764
imp 3017 89
all 3018
imp 3019 89
= 346 2971
imp 3021 89
all 3022
imp 3023 89
= 346 2966
imp 3025 89
all 3026
imp 3027 89
mp 2991 1948 1948
intro 3029
intro 3030
mp 2993 1948 3031
intro 3032
dne 3033
mp 2988 1948 1948
intro 3035
intro 3036
mp 2990 3034 3037
intro 3038
dne 3039
spec 2987 17 3040
= 1851 1851
spec 3026 457 1948
refl 1851
law 3044
mp 3042 3043 3045
intro 3046
mp 3028 3041 3047
= 1856 1856
spec 3022 142 1948
refl 1856
law 3051
mp 3049 3050 3052
intro 3053
mp 3024 3048 3054
* 142 457
= 346 3056
imp 3057 89
all 3058
imp 3059 89
= 70 3056
imp 3061 89
all 3062
imp 3063 89
imp 996 2067
imp 1651 3065
= 1593 17
imp 3067 89
all 3068
imp 3069 89
imp 908 2438
imp 3070 3071
all 3072
spec 1000 17 1948
spec 3073 5 3074
spec 3066 2764 3075
= 346 2981
imp 3077 89
all 3078
imp 3079 89
= 346 2976
imp 3081 89
all 3082
imp 3083 89
* 457 608
= 59 3085
imp 3086 89
all 3087
imp 3088 89
imp 3089 505
imp 3001 3090
= 70 2981
imp 3092 89
all 3093
imp 3094 89
all 3091
imp 3096 89
imp 3095 3097
= 70 2976
imp 3099 89
all 3100
imp 3101 89
imp 3098 89
imp 3103 89
imp 3102 3104
mp 3103 1948 1948
intro 3106
intro 3107
mp 3105 1948 3108
intro 3109
dne 3110
mp 3096 1948 1948
intro 3112
intro 3113
mp 3098 3111 3114
intro 3115
dne 3116
spec 3091 17 3117
mp 3084 3118 1948
mp 3080 3119 1948
mp 350 3076 3120
* 457 601
= 59 3122
imp 3123 89
all 3124
imp 3125 89
* 457 17
* 3127 1
= 3128 1591
imp 3129 89
all 3130
imp 3131 89
imp 908 3132
* 601 17
* 3134 1
* 601 5
= 3135 3136
imp 3137 89
all 3138
imp 3139 89
imp 908 3140
all 3141
spec 1822 127 1948
spec 3142 1 3143
spec 3133 142 3144
imp 2020 1841
imp 2290 3146
= 1593 601
imp 3148 89
all 3149
imp 3150 89
all 3147
imp 3152 89
imp 3151 3153
= 1593 608
imp 3155 89
all 3156
imp 3157 89
imp 3154 89
imp 3159 89
imp 3158 3160
mp 3159 1948 1948
intro 3162
intro 3163
mp 3161 1948 3164
intro 3165
dne 3166
mp 3152 1948 1948
intro 3168
intro 3169
mp 3154 3167 3170
intro 3171
dne 3172
spec 3147 1 3173
* 1624 1
= 3175 2976
imp 3176 89
all 3177
imp 3178 89
imp 1773 89
= 142 0
imp 3181 89
imp 3132 908
imp 3182 3183
= 457 0
imp 3185 89
imp 3140 908
imp 3186 3187
all 3188
spec 1828 127 1948
spec 3189 1 3190
spec 3184 601 3191
mp 3180 3192 1948
= 1 1624
refl 346
law 3195
subst 3194 346 5 1948 3196
mp 3102 1948 1948
intro 3198
intro 3199
mp 3105 1948 3200
intro 3201
dne 3202
subst 3001 5 346 3197 3203
mp 3179 3193 3204
mp 2020 3174 3205
= 3175 2981
imp 3207 89
all 3208
imp 3209 89
spec 3184 457 3191
mp 3180 3211 1948
mp 3095 1948 1948
intro 3213
intro 3214
mp 3098 3111 3215
intro 3216
dne 3217
subst 3089 5 346 3197 3218
mp 3210 3212 3219
mp 1841 3206 3220
mp 461 3145 3221
subst 3126 346 5 1948 3222
mp 3064 3121 3223
mp 3060 1948 3224
intro 3225
gen 3226
mp 995 3055 3227
intro 3228
dne 3229
mp 3020 1948 3230
intro 3231
gen 3232
mp 2996 3016 3233
intro 3234
dne 3235
mp 1865 1948 3236
intro 3237
= 1 1861
= 2797 0
refl 5
law 3241
subst 1394 5 0 1948 3242
spec 49 17 1948
subst 3240 0 5 3243 3244
refl 2796
law 3246
subst 3239 2796 0 3245 3247
spec 102 1 1948
subst 908 0 2796 3248 3249
mp 1865 1948 3250
intro 3251
mp 959 3238 3252
intro 3253
dne 3254
intro 3255
intro 3256
intro 3257
gen 3258
gen 3259
gen 3260
gen 3261
gen 3262
mp 1873 2965 3263
intro 3264
spec 348 1 1948
= 142 208
imp 3267 89
all 3268
spec 213 127 1948
mp 3180 3270 1948
= 163 17
* 163 208
= 3273 235
* 161 208
* 127 208
= 3275 3276
= 161 127
imp 3277 3278
* 457 127
* 3280 208
= 3281 236
= 3280 5
imp 3282 3283
all 3284
spec 244 163 1948
spec 3285 17 3286
spec 3279 1 3287
* 161 1
= 3289 346
* 161 457
= 3291 1
* 1720 5
* 457 142
* 3294 17
= 3295 1
* 1 457
= 1593 3297
spec 66 142 1948
spec 3298 17 3299
subst 3296 161 1856 3300 1948
* 5 2764
= 1 3295
* 2764 5
* 3056 17
= 3305 1
* 127 3014
* 142 1851
= 3308 1
* 3013 142
* 1856 1
* 17 1626
= 3311 3312
* 163 1
* 127 59
= 3314 3315
all 3316
spec 86 5 1948
spec 3317 127 3318
spec 3313 142 3319
* 163 142
= 3291 3297
* 1 142
= 1626 3323
spec 66 127 1948
spec 3324 5 3325
refl 3321
law 3327
subst 3322 163 3013 3326 3328
= 1 3291
* 142 70
= 3289 3331
* 1591 1
* 457 59
= 3333 3334
all 3335
spec 86 127 1948
spec 3336 5 3337
spec 3332 142 3338
subst 3330 3321 3307 3339 3328
subst 3309 3321 3310 3329 3340
subst 3309 3310 3302 3320 3341
* 127 1624
* 142 3127
= 3344 1626
spec 3298 5 3299
refl 3343
law 3347
subst 3345 1624 3014 3346 3348
* 3056 1
* 142 1593
= 3350 3351
spec 3336 142 3337
spec 3352 5 3353
subst 3306 3343 3307 3349 3354
subst 3306 3307 3302 3342 3355
= 3295 2912
spec 3298 127 3299
refl 3293
law 3359
subst 3357 1720 2764 3358 3360
subst 3296 3304 3302 3356 3361
subst 3303 3293 3302 3362 3360
subst 3292 3310 3302 3320 3329
subst 3292 3302 3293 3363 3364
subst 3292 3293 1856 3301 3365
subst 3290 142 208 1948 3366
mp 3274 3288 3367
mp 3272 1948 3368
intro 3369
gen 3370
mp 3269 3271 3371
intro 3372
dne 3373
mp 905 3266 3374
intro 3375
mp 350 1948 3376
intro 3377
gen 3378
mp 1818 1948 3379
intro 3380
dne 3381
intro 3382
intro 3383
gen 3384
gen 3385
gen 3386
mp 1829 3265 3387
intro 3388
* 1720 1
= 3390 161
imp 3391 89
all 3392
imp 3393 89
spec 3392 1 1948
= 3293 1
* 127 70
* 142 163
= 3398 1626
refl 3397
law 3400
subst 3399 70 5 1948 3401
* 1 1861
= 1 3398
= 3398 1
* 127 2912
* 142 3013
= 3407 1
* 1 441
* 5 1720
= 3410 59
spec 3324 17 3325
refl 3409
law 3413
subst 3411 441 1861 3412 3414
* 2797 17
* 3014 1
* 5 1626
= 3417 3418
spec 86 1 1948
spec 85 127 3420
spec 3419 17 3421
* 346 17
* 1624 127
= 3424 2797
spec 3324 1 3325
refl 3423
law 3427
subst 3425 346 2797 3426 3428
= 1 3424
* 142 59
= 3175 3431
spec 3336 1 3337
spec 3432 17 3433
subst 3430 3423 3406 3434 3428
subst 3408 3423 3416 3429 3435
subst 3408 3416 3409 3422 3436
subst 3408 3409 3403 3415 3437
subst 3399 70 2912 2916 3401
subst 3405 3406 3403 3438 3439
subst 3404 3397 3403 3440 3401
* 1861 1
= 3304 1
* 17 2797
= 3307 1
* 2912 127
* 3013 1
* 5 346
= 3447 3448
spec 85 17 3420
spec 3449 127 3450
* 70 127
= 3321 3323
refl 3452
law 3454
subst 3453 70 2912 2916 3455
= 1 3321
all 3432
spec 86 17 1948
spec 3458 1 3459
spec 3316 127 3460
subst 3457 3452 3444 3461 3455
subst 3445 3452 3446 3456 3462
subst 3445 3446 3403 3451 3463
* 17 346
= 3343 346
refl 3465
law 3467
subst 3466 346 2797 3426 3468
* 2764 1
* 127 1626
= 3470 3471
spec 3458 127 3459
spec 3472 1 3473
subst 3443 3465 3444 3469 3474
subst 3443 3444 3403 3464 3475
= 3293 64
refl 1815
law 3478
subst 3477 441 1861 3412 3479
subst 3396 3442 3403 3476 3480
subst 3396 3403 3397 3441 3481
subst 3396 3397 163 3402 3482
mp 1816 3395 3483
intro 3484
mp 3394 1948 3485
intro 3486
gen 3487
mp 907 1948 3488
intro 3489
dne 3490
intro 3491
gen 3492
gen 3493
gen 3494
mp 1823 3389 3495
intro 3496
= 25 17
imp 3498 89
all 3499
imp 3500 89
= 128 127
imp 3502 89
all 3503
imp 3504 89
imp 461 1543
all 3506
imp 3507 89
imp 376 3508
imp 3509 89
imp 3510 89
imp 586 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3505 3516
= 25 142
imp 3518 89
all 3519
imp 3520 89
imp 3521 1808
all 3522
spec 1811 5 1948
spec 3523 5 3524
spec 3517 1 3525
spec 107 5 1948
mp 3501 3526 3527
gen 3528
gen 3529
mp 1814 3497 3530
intro 3531
= 25 391
imp 3533 89
all 3534
imp 3535 89
imp 3536 1808
all 3537
all 3538
imp 1811 3539
all 3540
imp 2514 1808
all 3542
all 3543
ind 1811
imp 505 1481
all 3546
imp 3547 89
imp 92 3548
imp 3549 89
imp 3550 89
imp 376 3551
imp 3552 89
spec 1806 1 1948
imp 505 505
imp 376 3555
all 3556
imp 3557 89
imp 2133 3558
imp 3559 89
imp 3560 89
imp 908 3561
imp 3562 89
spec 1479 5 1948
mp 2514 3564 1948
subst 1394 5 0 3565 3242
spec 1489 1 1948
subst 3563 0 5 3566 3567
mp 3553 3554 3568
intro 3569
intro 3570
gen 3571
gen 3572
mp 3544 3545 3573
imp 1505 917
= 1508 17
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
imp 512 3580
imp 3581 89
imp 582 3582
imp 3583 89
imp 3575 3584
imp 3585 89
imp 3586 89
all 3587
spec 1541 1 1948
spec 1540 5 3589
imp 1799 89
all 3591
imp 3592 89
imp 1677 89
all 3594
= 25 457
imp 3596 89
all 3597
imp 3598 89
imp 3599 1808
= 25 601
imp 3601 89
all 3602
imp 3603 89
imp 3604 1808
all 3605
spec 3606 1 1948
spec 3600 17 3607
= 7 647
imp 3609 89
all 3610
imp 3611 89
spec 360 1 1948
spec 359 127 3613
= 128 647
imp 3615 89
all 3616
imp 3617 89
imp 721 201
imp 1779 3619
= 751 17
imp 3621 89
all 3622
imp 3623 89
imp 123 2347
imp 3624 3625
all 3626
spec 140 208 1948
spec 3627 17 3628
spec 3620 391 3629
mp 3583 1948 1948
intro 3631
intro 3632
mp 3585 1948 3633
intro 3634
dne 3635
= 0 17
imp 3637 89
= 2 127
imp 3639 89
all 3640
imp 3641 89
= 0 1
imp 3643 89
imp 3644 337
imp 112 3645
spec 225 0 1948
spec 3646 17 3647
spec 112 17 1948
mp 3642 3648 3649
refl 0
law 3651
subst 206 0 17 1948 3652
mp 1505 1948 3653
intro 3654
mp 3638 3650 3655
mp 582 3636 3656
mp 512 1948 1948
intro 3658
intro 3659
mp 3581 3657 3660
intro 3661
dne 3662
mp 512 3630 3663
mp 3618 3664 1948
mp 3612 3614 3665
mp 456 3608 3666
imp 1841 1661
all 3668
imp 3669 89
imp 586 3670
imp 3671 89
imp 3672 89
imp 461 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
spec 3676 1 1948
= 17 127
imp 3181 3680
= 324 457
imp 3682 89
all 3683
imp 3684 89
+ 1593 127
= 3686 142
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
imp 1719 3691
imp 3692 89
imp 3685 3693
imp 3694 89
imp 3681 3695
imp 3696 89
imp 1841 376
imp 586 3698
all 3699
imp 3700 89
imp 461 3701
imp 3702 89
imp 3703 89
imp 505 3704
imp 3705 89
imp 3706 3675
imp 3697 3707
= 5 142
imp 3185 3709
= 324 601
imp 3711 89
all 3712
imp 3713 89
+ 2445 17
= 3715 457
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 769 3720
imp 3721 89
imp 3714 3722
imp 3723 89
imp 3710 3724
imp 3725 89
imp 2020 376
imp 505 3727
all 3728
imp 3729 89
imp 1841 3730
imp 3731 89
imp 3732 89
imp 376 3733
imp 3734 89
imp 2020 3698
all 3736
imp 3737 89
imp 461 3738
imp 3739 89
imp 3740 89
imp 1841 3741
imp 3742 89
imp 3735 3743
imp 3726 3744
all 3745
= 601 0
imp 3747 1774
= 324 608
imp 3749 89
all 3750
imp 3751 89
* 608 1
+ 3753 17
= 3754 127
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 1063 3759
imp 3760 89
imp 3752 3761
imp 3762 89
imp 3748 3763
imp 3764 89
imp 2290 376
imp 505 3766
all 3767
imp 3768 89
imp 2020 3769
imp 3770 89
imp 3771 89
imp 376 3772
imp 3773 89
imp 2290 1552
all 3775
imp 3776 89
imp 505 3777
imp 3778 89
imp 3779 89
imp 2020 3780
imp 3781 89
imp 3774 3782
imp 3765 3783
all 3784
all 3785
spec 1804 127 1948
spec 3786 17 3787
spec 3746 5 3788
spec 3708 1 3789
mp 1791 3790 1948
mp 1677 3791 1948
mp 1799 3679 3792
intro 3793
mp 3678 1948 3794
intro 3795
gen 3796
mp 3595 3667 3797
intro 3798
dne 3799
mp 3593 1948 3800
intro 3801
gen 3802
mp 3588 3590 3803
intro 3804
dne 3805
mp 1808 1948 3806
intro 3807
subst 3563 0 5 3243 3567
mp 3553 3554 3809
intro 3810
mp 1808 1948 3811
intro 3812
mp 959 3808 3813
intro 3814
dne 3815
intro 3816
gen 3817
gen 3818
intro 3819
gen 3820
mp 3541 3574 3821
mp 1812 3532 3822
intro 3823
imp 461 3698
all 3825
imp 3826 89
imp 461 3827
imp 3828 89
imp 3829 89
imp 586 3830
imp 3831 89
imp 3832 3675
imp 1841 1543
all 3834
imp 3835 89
imp 376 3836
imp 3837 89
imp 3838 89
imp 461 3839
imp 3840 89
imp 505 3698
all 3842
imp 3843 89
imp 461 3844
imp 3845 89
imp 3846 89
imp 376 3847
imp 3848 89
imp 3841 3849
all 3850
spec 1563 17 1948
spec 3851 127 3852
spec 3833 1 3853
+ 142 1593
= 1602 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
+ 142 3136
+ 457 2445
= 3863 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3706 3832
imp 3871 3872
* 608 5
+ 457 3874
+ 127 3753
= 3875 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 461 3727
all 3884
imp 3885 89
imp 1841 3886
imp 3887 89
imp 3888 89
imp 586 3889
imp 3890 89
imp 3891 3735
imp 3883 3892
all 3893
* 776 5
+ 142 3895
* 776 1
+ 127 3897
= 3896 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 586 3766
all 3906
imp 3907 89
imp 2020 3908
imp 3909 89
imp 3910 89
imp 505 3911
imp 3912 89
imp 3913 3774
imp 3905 3914
all 3915
all 3916
spec 1682 127 1948
spec 3917 5 3918
spec 3894 17 3919
spec 3873 1 3920
imp 3181 1506
+ 1593 5
= 3923 142
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
imp 1729 3928
imp 3929 89
imp 3685 3930
imp 3931 89
imp 3922 3932
imp 3933 89
+ 17 3136
= 3935 3864
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3934 3942
imp 958 2462
= 1526 457
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
imp 249 3949
imp 3950 89
imp 333 3951
imp 3952 89
imp 3944 3953
imp 3954 89
+ 601 346
= 1579 3956
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3955 3963
all 3964
spec 1771 17 1948
spec 3965 127 3966
spec 3943 5 3967
mp 1791 3968 1948
mp 3862 3921 3969
mp 1677 3970 1948
mp 1669 3854 3971
intro 3972
intro 3973
gen 3974
gen 3975
gen 3976
gen 3977
mp 1805 3824 3978
intro 3979
imp 1505 206
+ 163 1
= 3982 142
imp 3983 89
imp 1688 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 582 3989
imp 3990 89
imp 3981 3991
imp 3992 89
imp 3993 89
all 3994
= 1491 457
imp 3996 89
imp 512 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 333 4002
imp 4003 89
imp 1706 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
spec 1714 17 1948
spec 4009 5 4010
+ 457 1626
= 1625 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
spec 4017 1 1948
+ 5 70
* 17 0
+ 127 4022
= 4021 4023
spec 1763 0 1948
= 1579 1
+ 163 17
= 4027 1
* 127 0
+ 142 4029
= 1 4030
= 4030 1
+ 127 0
add0 127
law 4034
= 4030 143
mul0 17
law 4037
refl 4023
law 4039
subst 4036 4022 0 4038 4040
subst 4032 4033 127 4035 4041
subst 4031 4023 127 4042 4040
= 5 127
imp 1505 4044
+ 346 17
= 4046 142
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 826 4051
imp 4052 89
imp 582 4053
imp 4054 89
imp 4045 4055
imp 4056 89
imp 1773 958
= 162 457
imp 4059 89
imp 1729 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 452 4065
imp 4066 89
imp 4058 4067
imp 4068 89
imp 1773 2462
+ 1626 5
= 4071 457
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
imp 1688 4076
imp 4077 89
imp 452 4078
imp 4079 89
imp 4070 4080
imp 4081 89
imp 4082 3983
imp 4069 4083
imp 3181 958
= 7 601
imp 4086 89
all 4087
imp 4088 89
+ 3127 1
= 4090 601
imp 4091 89
imp 4089 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 3685 4097
imp 4098 89
imp 4085 4099
imp 4100 89
imp 3181 2668
= 3923 601
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 1729 4107
imp 4108 89
imp 3685 4109
imp 4110 89
imp 4102 4111
imp 4112 89
imp 4113 1731
imp 4101 4114
all 4115
= 1689 608
imp 4117 89
imp 1688 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 582 4123
imp 4124 89
imp 1684 4125
imp 4126 89
= 1 601
imp 1505 4128
= 1508 608
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
imp 512 4134
imp 4135 89
imp 582 4136
imp 4137 89
imp 4129 4138
imp 4139 89
= 1491 601
imp 4140 4141
imp 4127 4142
all 4143
all 4144
spec 1759 127 1948
spec 4145 17 4146
spec 4116 1 4147
spec 4084 5 4148
mp 3993 4149 1948
mp 4057 4150 1948
subst 4028 127 4023 4043 4151
+ 2912 5
= 1 4027
= 4027 42
refl 1526
law 4156
subst 4155 70 2912 2916 4157
subst 4154 1526 4153 4158 4157
+ 5 2912
= 25 42
spec 15 5 1948
spec 4161 2912 4162
= 1579 25
refl 4021
law 4165
subst 4164 70 2912 2916 4166
subst 4026 4160 4153 4163 4167
subst 4026 4153 1526 4159 4168
subst 4026 1526 4023 4152 4169
mp 4024 4025 4170
intro 4171
mp 1765 4020 4172
intro 4173
mp 4019 1948 4174
intro 4175
gen 4176
mp 3995 4011 4177
intro 4178
dne 4179
intro 4180
gen 4181
gen 4182
gen 4183
mp 1772 3980 4184
intro 4185
imp 1773 1505
+ 1720 1
= 4188 457
imp 4189 89
imp 1729 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 452 4195
imp 4196 89
imp 4187 4197
imp 4198 89
imp 4082 1693
imp 4199 4200
imp 452 4201
imp 4113 1734
imp 4101 4203
imp 3685 4204
all 4205
imp 4141 89
imp 512 4207
imp 4208 89
imp 4140 4209
imp 4127 4210
imp 582 4211
all 4212
all 4213
spec 1753 127 1948
spec 4214 17 4215
spec 4206 5 4216
spec 4202 1 4217
mp 582 4218 3656
mp 1700 4219 1948
mp 1519 4220 1948
mp 1492 1948 1948
intro 4222
intro 4223
mp 1494 4221 4224
intro 4225
dne 4226
mp 1492 1948 4227
intro 4228
= 534 1
mp 1507 1948 1948
intro 4231
intro 4232
mp 1518 1948 4233
intro 4234
dne 4235
mp 1505 4236 1948
spec 3 1 1948
= 534 13
= 441 1
* 0 5
spec 49 5 1948
= 441 2912
subst 4243 17 0 1948 2807
subst 4240 4241 0 4242 4244
refl 1491
law 4246
subst 4239 69 0 4245 4247
subst 4230 2 1 4238 4248
subst 4230 1 127 4237 4249
mp 1492 1948 4250
intro 4251
mp 1824 4229 4252
intro 4253
dne 4254
intro 4255
intro 4256
gen 4257
gen 4258
gen 4259
gen 4260
mp 1760 4186 4261
intro 4262
mp 1697 1948 1948
intro 4264
intro 4265
mp 1699 1948 4266
intro 4267
dne 4268
mp 582 4269 1948
= 534 142
imp 4271 89
imp 1779 4272
imp 4273 89
= 1780 457
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
imp 1779 4279
imp 4280 89
imp 1719 4276
imp 4282 89
+ 3294 1
= 4284 601
imp 4285 89
imp 4089 4286
imp 4287 89
= 127 1
imp 1774 89
imp 4289 4290
+ 1720 5
= 4292 457
imp 4293 89
imp 600 4294
imp 4295 89
= 751 601
imp 4297 89
all 4298
imp 4299 89
+ 3294 17
= 4301 601
imp 4302 89
imp 4300 4303
imp 4304 89
+ 1591 1
= 4306 601
imp 4307 89
imp 4089 4308
imp 4309 89
= 142 5
imp 4311 1737
imp 4312 89
imp 4310 4313
imp 4305 4314
= 648 608
imp 4316 89
all 4317
imp 4318 89
* 601 457
+ 4320 127
= 4321 608
imp 4322 89
imp 4319 4323
imp 4324 89
= 7 608
imp 4326 89
all 4327
imp 4328 89
+ 3136 1
= 4330 608
imp 4331 89
imp 4329 4332
imp 4333 89
= 457 5
imp 4289 89
imp 4335 4336
imp 4337 89
imp 4334 4338
imp 4325 4339
all 4340
= 751 776
imp 4342 89
all 4343
imp 4344 89
* 608 601
+ 4346 17
= 4347 776
imp 4348 89
imp 4345 4349
imp 4350 89
= 7 776
imp 4352 89
all 4353
imp 4354 89
+ 3874 1
= 4356 776
imp 4357 89
imp 4355 4358
imp 4359 89
= 601 5
imp 4361 1737
imp 4362 89
imp 4360 4363
imp 4351 4364
all 4365
all 4366
= 751 809
imp 4368 89
all 4369
imp 4370 89
* 776 127
+ 4372 17
= 4373 809
imp 4374 89
imp 4371 4375
imp 4376 89
= 7 809
imp 4378 89
all 4379
imp 4380 89
+ 3895 1
= 4382 809
imp 4383 89
imp 4381 4384
imp 4385 89
imp 4386 1739
imp 4377 4387
all 4388
all 4389
all 4390
v n10
= 1721 4392
imp 4393 89
imp 1719 4394
imp 4395 89
= 1730 4392
imp 4397 89
imp 1729 4398
imp 4399 89
imp 4400 1739
imp 4396 4401
all 4402
all 4403
all 4404
all 4405
spec 1746 457 1948
spec 4406 142 4407
spec 4391 127 4408
spec 4367 5 4409
spec 4341 1 4410
spec 4315 17 4411
mp 4296 4412 1948
mp 4283 4413 1948
mp 1774 1948 1948
intro 4415
intro 4416
mp 4291 4414 4417
intro 4418
dne 4419
subst 4288 5 17 4420 1948
intro 4421
mp 1719 1948 1948
mp 4275 4423 1948
intro 4424
mp 4283 4422 4425
mp 1725 1948 4426
intro 4427
gen 4428
mp 4277 1948 4429
intro 4430
dne 4431
intro 4432
mp 4278 1948 1948
intro 4434
intro 4435
mp 4280 1948 4436
intro 4437
dne 4438
mp 4278 4433 4439
intro 4440
mp 1779 1948 1948
intro 4442
intro 4443
mp 4280 1948 4444
intro 4445
dne 4446
mp 1779 4441 4447
intro 4448
imp 1773 3709
imp 452 4281
imp 4451 89
imp 4450 4452
mp 4451 1948 1948
intro 4454
intro 4455
mp 4453 1948 4456
intro 4457
dne 4458
mp 452 4459 1948
mp 4281 4449 4460
intro 4461
mp 1690 1948 1948
intro 4463
intro 4464
mp 1692 1948 4465
intro 4466
dne 4467
mp 1690 4462 4468
intro 4469
mp 1688 1948 1948
intro 4471
intro 4472
mp 1692 1948 4473
intro 4474
dne 4475
mp 1688 4470 4476
intro 4477
mp 1693 4478 1948
mp 4274 1948 4479
intro 4480
gen 4481
mp 1695 4270 4482
intro 4483
dne 4484
intro 4485
intro 4486
intro 4487
gen 4488
gen 4489
gen 4490
gen 4491
mp 1754 4263 4492
intro 4493
= 457 208
imp 4495 89
all 4496
spec 430 142 1948
= 324 391
imp 4499 89
all 4500
imp 4501 89
= 324 647
imp 4503 89
all 4504
imp 4505 89
imp 2232 337
imp 4506 4507
spec 2082 183 2083
spec 4508 142 4509
imp 112 328
spec 190 0 1948
spec 4511 17 4512
mp 3642 4513 3649
mp 4502 4510 4514
intro 4423
intro 4516
mp 1724 1948 4517
intro 4518
dne 4519
mp 1719 4515 4520
mp 3685 4498 4521
= 142 17
imp 1735 89
imp 4523 4524
imp 4525 89
= 648 6
imp 4527 89
all 4528
imp 4529 89
* 208 142
+ 4531 127
= 4532 601
imp 4533 89
imp 4530 4534
imp 4535 89
* 208 17
+ 4537 5
= 4538 601
imp 4539 89
imp 188 4540
imp 4541 89
= 128 457
imp 4543 89
all 4544
imp 4545 89
= 2423 127
imp 4547 89
all 4548
imp 4549 89
= 8 601
imp 4551 89
all 4552
imp 4553 89
= 457 1
imp 4554 4555
imp 2599 4556
spec 229 142 1948
spec 4557 17 4558
= 751 183
imp 4560 89
all 4561
imp 4562 89
* 6 127
+ 4564 17
= 4565 608
+ 58 142
= 4567 608
imp 4568 456
imp 4566 4569
imp 4563 4570
= 648 391
imp 4572 89
all 4573
imp 4574 89
+ 289 127
= 4576 776
+ 1094 457
= 4578 776
imp 4579 219
imp 4577 4580
imp 4575 4581
all 4582
= 2147 647
imp 4584 89
all 4585
imp 4586 89
+ 2608 142
= 4588 809
= 673 809
imp 4590 219
imp 4589 4591
imp 4587 4592
all 4593
all 4594
= 655 4392
= 658 4392
imp 4597 219
imp 4596 4598
imp 653 4599
all 4600
all 4601
all 4602
v n11
= 655 4604
= 658 4604
imp 4606 219
imp 4605 4607
imp 653 4608
all 4609
all 4610
all 4611
all 4612
spec 667 601 1948
spec 4613 1 4614
spec 4603 5 4615
spec 4595 127 4616
spec 4583 17 4617
spec 4571 142 4618
mp 188 4619 1948
mp 4539 4620 1948
mp 4533 4621 1948
mp 4550 4559 4622
= 2147 183
imp 4624 89
all 4625
imp 4626 89
* 6 457
+ 4628 142
= 4629 608
+ 58 17
= 4631 608
imp 4632 4554
imp 4630 4633
imp 4627 4634
= 2243 391
imp 4636 89
all 4637
imp 4638 89
+ 289 457
= 4640 776
+ 1094 127
= 4642 776
imp 4643 219
imp 4641 4644
imp 4639 4645
all 4646
+ 2179 1
= 4648 647
imp 4649 89
all 4650
imp 4651 89
+ 2608 601
= 4653 809
imp 4654 4591
imp 4652 4655
all 4656
all 4657
spec 4603 127 4615
spec 4658 5 4659
spec 4647 142 4660
spec 4635 17 4661
mp 4530 4662 1948
mp 4533 4663 1948
mp 4539 4664 1948
mp 4546 4623 4665
mp 4523 1948 4666
+ 4531 5
= 4532 4668
+ 1 142
= 4670 42
imp 4671 4523
+ 1 457
= 4673 13
imp 4674 4335
all 4675
spec 46 127 1948
spec 4676 5 4677
spec 4672 4531 4678
= 4629 1
= 608 1
= 4565 4631
refl 142
law 4683
subst 2668 142 17 4666 4684
refl 4538
law 4686
subst 4682 17 142 4685 4687
= 1 4565
subst 4689 4538 601 1948 4687
subst 4681 4538 4668 4688 4690
subst 4680 601 4668 4691 1948
mp 4669 4679 4692
mp 1735 4667 4693
intro 4694
intro 4695
mp 4539 1948 1948
intro 4697
intro 4698
mp 4541 1948 4699
intro 4700
dne 4701
mp 4539 4696 4702
intro 4703
mp 188 1948 1948
intro 4705
intro 4706
mp 4541 1948 4707
intro 4708
dne 4709
mp 188 4704 4710
intro 4711
+ 2797 17
= 4713 608
imp 4714 89
imp 2347 4715
imp 4716 89
subst 4717 457 208 1948 1948
mp 4542 4712 4718
intro 4719
mp 4533 1948 1948
intro 4721
intro 4722
mp 4535 1948 4723
intro 4724
dne 4725
mp 4533 4720 4726
intro 4727
mp 4530 1948 1948
intro 4729
intro 4730
mp 4535 1948 4731
intro 4732
dne 4733
mp 4530 4728 4734
intro 4735
+ 3297 142
= 4737 608
imp 4738 89
imp 2240 4739
imp 4740 89
subst 4741 457 208 1948 1948
mp 4536 4736 4742
mp 4526 1948 4743
intro 4744
gen 4745
mp 4497 4522 4746
intro 4747
dne 4748
intro 4749
intro 4750
gen 4751
gen 4752
gen 4753
gen 4754
gen 4755
gen 4756
mp 1747 4494 4757
intro 4758
= 1491 142
imp 4760 89
imp 512 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 337 4769
spec 1503 5 1948
spec 4770 1 4771
spec 3646 1 3647
spec 112 1 1948
mp 112 4773 4774
subst 206 0 1 1948 3652
mp 206 1948 4776
intro 4777
mp 3644 4775 4778
mp 337 4772 4779
imp 3995 89
imp 1773 206
imp 1734 89
all 4783
imp 4784 89
imp 452 4785
imp 4786 89
imp 4782 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
spec 4790 5 1948
imp 1693 4199
imp 1734 4101
all 4795
imp 4209 4127
all 4797
all 4798
spec 1704 127 1948
spec 4799 17 4800
spec 4796 5 4801
spec 4794 1 4802
mp 1495 4803 1948
mp 1700 4793 4804
intro 4805
mp 4792 1948 4806
intro 4807
gen 4808
mp 1497 1948 4809
intro 4810
dne 4811
mp 4781 1948 4812
intro 4813
gen 4814
mp 1500 4780 4815
intro 4816
dne 4817
mp 1713 1948 4818
intro 4819
= 0 0
imp 206 4821
* 5 0
+ 4823 1
= 4824 17
imp 4825 89
imp 249 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 337 4831
imp 4832 89
imp 4822 4833
imp 4834 89
spec 1711 0 1948
intro 3652
mp 4822 1948 4837
imp 337 3644
spec 204 0 1948
spec 4839 1 4840
mp 337 4841 1948
subst 917 1 0 1948 2389
mp 3643 4842 4843
intro 4844
dne 4845
intro 4846
mp 4832 4838 4847
intro 4848
mp 4835 4836 4849
intro 4850
mp 1713 1948 4851
intro 4852
mp 207 4820 4853
intro 4854
dne 4855
gen 4856
gen 4857
mp 1715 4759 4858
intro 4859
spec 4839 17 4840
= 324 183
imp 4862 89
all 4863
imp 4864 89
imp 201 337
imp 4865 4866
spec 2082 208 2083
spec 4867 17 4868
spec 4511 1 4512
mp 112 4870 4774
mp 328 4869 4871
mp 1494 1948 3660
intro 4873
dne 4874
mp 512 4872 4875
mp 582 4861 4876
refl 17
law 4878
subst 1506 17 0 1948 4879
mp 3637 4877 4880
intro 4881
dne 4882
intro 4883
mp 1684 1948 4884
spec 1694 1 1948
mp 1495 4886 1948
intro 4887
intro 4888
mp 1697 4885 4889
intro 4890
intro 4891
gen 4892
gen 4893
gen 4894
gen 4895
mp 1705 4860 4896
intro 4897
+ 127 69
+ 0 70
= 4899 4900
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
spec 1589 1 1948
spec 1588 5 4908
+ 142 69
= 4910 4900
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
+ 142 70
= 4899 4918
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
+ 142 163
+ 457 346
= 4926 4927
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
+ 457 163
+ 17 346
= 4935 4936
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
= 4926 4936
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4943 4950
imp 4934 4951
+ 457 1624
= 4953 1636
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
= 4953 1627
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 1634 4967
imp 4960 4968
all 4969
spec 1622 1 1948
spec 1621 5 4971
spec 4970 17 4972
spec 4952 0 4973
+ 127 70
= 4910 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
= 1579 4927
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4943 4989
spec 1646 1 1948
spec 1645 17 4991
spec 4990 5 4992
+ 457 3136
+ 17 2445
= 4994 4995
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 4943
imp 2283 5003
= 346 601
imp 5005 89
all 5006
imp 5007 89
+ 127 3874
+ 17 3753
= 5009 5010
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 1634
imp 5008 5018
all 5019
spec 1656 1 1948
spec 1655 127 5021
spec 5020 17 5022
spec 5004 5 5023
mp 1666 1948 1948
intro 5025
intro 5026
mp 1668 1948 5027
intro 5028
dne 5029
mp 586 1948 1948
intro 5031
intro 5032
mp 1665 5030 5033
intro 5034
dne 5035
mp 586 5024 5036
mp 1601 5037 1948
mp 4982 4993 5038
mp 4925 4974 5039
spec 1659 1 1948
spec 1658 17 5041
mp 505 1948 1948
intro 5043
intro 5044
mp 1668 1948 5045
intro 5046
dne 5047
mp 505 5042 5048
mp 4917 5040 5049
mp 4907 4909 5050
mp 376 1948 5051
mp 586 1948 5036
imp 1841 505
imp 461 5054
all 5055
imp 5056 89
imp 2283 5057
imp 5058 89
imp 5059 89
imp 1966 5060
mp 5059 1948 1948
intro 5062
intro 5063
mp 5061 1948 5064
intro 5065
dne 5066
mp 5056 1948 1948
intro 5068
intro 5069
mp 5058 5067 5070
intro 5071
dne 5072
spec 5055 1 5073
+ 457 69
= 5075 4900
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
spec 1588 127 4908
= 5075 4918
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
+ 601 163
= 5091 4927
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
= 5091 4936
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 4943 5105
imp 5098 5106
+ 608 1624
= 5108 1636
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
= 5108 1627
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 1634 5122
imp 5115 5123
all 5124
spec 1621 127 4971
spec 5125 17 5126
spec 5107 0 5127
+ 457 70
= 4910 5129
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
spec 4990 127 4992
= 70 601
imp 5138 89
all 5139
imp 5140 89
= 3875 5010
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 4943
imp 5141 5149
= 346 608
imp 5151 89
all 5152
imp 5153 89
+ 127 3895
+ 17 3897
= 5155 5156
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5163 1634
imp 5154 5164
all 5165
spec 1655 142 5021
spec 5166 17 5167
spec 5150 127 5168
mp 461 5169 1948
+ 142 2445
= 4994 5171
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
+ 601 3874
= 5179 5010
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
+ 17 3874
+ 601 3753
= 5187 5188
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5186 5195
+ 17 3895
= 5197 3898
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 5163 5204
all 5205
spec 1646 142 1948
spec 5206 127 5207
spec 5196 17 5208
mp 5178 5209 1948
mp 3871 5170 5210
mp 5136 5137 5211
mp 5090 5128 5212
mp 505 5042 1948
mp 4917 5213 5214
mp 5082 5083 5215
mp 586 5074 5216
mp 461 5217 1948
intro 5218
intro 5219
gen 5220
mp 1671 5053 5221
intro 5222
mp 1674 5052 5223
intro 5224
intro 5225
intro 5226
gen 5227
gen 5228
gen 5229
gen 5230
mp 1683 4898 5231
intro 5232
+ 0 1626
= 1625 5234
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
+ 17 4029
= 5242 1580
imp 5243 89
all 5244
imp 5245 89
spec 5239 0 1948
+ 5 4022
= 5248 4900
spec 5244 1 1948
= 5242 1
= 163 1
+ 0 163
= 1 5253
= 5253 1
+ 0 2912
spec 3 2912 1948
= 5253 2
refl 4900
law 5259
subst 5258 70 2912 2916 5260
subst 5255 5256 2912 5257 5261
subst 5254 4900 2912 5262 5260
subst 5252 2912 4900 5263 2916
subst 2915 70 5 1948 2918
subst 1736 70 4900 5264 5265
+ 5 0
add0 5
law 5268
= 5242 25
refl 5248
law 5271
subst 5270 4022 0 4038 5272
subst 5251 5267 5 5269 5273
subst 5251 5 4900 5266 5274
mp 5249 5250 5275
intro 5276
mp 5246 5247 5277
intro 5278
mp 5241 1948 5279
intro 5280
gen 5281
mp 907 1948 5282
intro 5283
dne 5284
intro 5285
gen 5286
gen 5287
mp 1660 5233 5288
intro 5289
+ 127 2445
= 3863 5291
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
+ 142 3753
= 3875 5299
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
+ 601 3895
+ 457 3897
= 5307 5308
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
* 608 441
+ 457 5316
= 5317 5299
imp 5318 89
all 5319
imp 5320 89
spec 5313 69 1948
* 601 69
+ 142 5323
* 601 70
+ 127 5325
= 5324 5326
spec 5319 70 1948
= 5317 1
* 3134 5
+ 142 5330
* 608 127
* 5332 17
+ 457 5333
= 5334 1
+ 457 3134
= 5336 1
= 3863 1
+ 127 3135
* 5332 5
+ 142 5340
= 5341 1
* 17 601
* 1 5343
+ 5344 127
* 608 163
+ 142 5346
= 1 5347
= 5347 1
+ 127 5344
= 143 4670
spec 15 127 1948
spec 5351 5344 5352
= 5347 143
= 5346 1
* 601 2912
* 608 3013
= 5357 1
* 1 3134
* 5 5332
= 5360 59
* 1 608
= 3753 5362
spec 66 601 1948
spec 5363 17 5364
refl 5359
law 5366
subst 5361 3134 5343 5365 5367
* 1 601
* 5369 17
* 5 608
* 5371 1
* 5 3753
= 5372 5373
spec 85 601 3420
spec 5374 17 5375
* 2445 17
* 3874 127
= 5378 2797
spec 5363 1 5364
refl 5377
law 5381
subst 5379 2445 5369 5380 5382
= 1 5378
* 3874 1
* 608 59
= 5385 5386
* 3895 1
* 776 59
= 5388 5389
all 5390
spec 86 601 1948
spec 5391 1 5392
spec 5387 17 5393
subst 5384 5377 5356 5394 5382
subst 5358 5377 5370 5383 5395
subst 5358 5370 5359 5376 5396
subst 5358 5359 5344 5368 5397
= 5346 3753
refl 5325
law 5400
subst 5399 70 2912 2916 5401
subst 5355 5356 5344 5398 5402
refl 5326
law 5404
subst 5354 5325 5344 5403 5405
subst 5349 5350 5345 5353 5406
subst 5348 5326 5345 5407 5405
= 5341 143
= 5340 1
* 5343 1
* 127 608
* 5412 5
= 5413 1
* 17 5369
* 127 5371
= 5416 1
* 2912 601
spec 3449 601 3450
* 70 601
* 163 608
= 5421 5362
refl 5420
law 5423
subst 5422 70 2912 2916 5424
= 1 5421
spec 3316 601 3460
subst 5426 5420 5415 5427 5424
subst 5417 5420 5418 5425 5428
subst 5417 5418 5344 5419 5429
* 17 2445
* 127 3874
= 5432 346
refl 5431
law 5434
subst 5433 2445 5369 5380 5435
* 5412 1
* 127 3753
= 5437 5438
spec 3458 601 3459
spec 5439 1 5440
subst 5414 5431 5415 5436 5441
subst 5414 5415 5344 5430 5442
= 5340 64
refl 3135
law 5445
subst 5444 3134 5343 5365 5446
subst 5410 5411 5344 5443 5447
refl 5339
law 5449
subst 5409 3135 5344 5448 5450
subst 5342 5350 5345 5353 5451
subst 5342 5345 5326 5408 5452
+ 142 64
= 3863 5454
= 1 5332
refl 3134
law 5457
subst 5456 3134 457 1948 5458
refl 1594
law 5460
subst 5455 457 3134 5459 5461
subst 5338 5339 5326 5453 5462
subst 5337 1594 5326 5463 1948
+ 457 2912
= 5334 5465
refl 5331
law 5467
subst 5466 3134 457 1948 5468
subst 5335 1592 5326 5464 5469
* 5 5343
+ 5471 142
= 1 5334
+ 142 5471
= 2423 4673
spec 15 142 1948
spec 5475 5471 5476
= 5334 2423
= 5333 1
* 5343 5
* 5412 17
= 5481 1
* 5 601
* 17 5483
* 17 608
* 127 5485
= 5486 1
* 2796 601
= 3442 3465
spec 3317 17 3318
spec 5489 601 5490
* 69 601
* 441 608
= 5493 5362
refl 5492
law 5495
subst 5494 69 2796 2800 5496
= 1 5493
= 1815 3397
spec 3458 5 3459
spec 5499 601 5500
subst 5498 5492 5484 5501 5496
subst 5487 5492 5488 5497 5502
subst 5487 5488 5471 5491 5503
* 17 3136
* 608 17
* 127 5506
= 5507 346
spec 5363 5 5364
refl 5505
law 5510
subst 5508 3136 5483 5509 5511
spec 5439 5 5440
subst 5482 5505 5484 5512 5513
subst 5482 5484 5471 5504 5514
= 5333 2912
refl 5330
law 5517
subst 5516 3134 5343 5365 5518
subst 5479 5480 5471 5515 5519
subst 5478 5330 5471 5520 5468
subst 5335 5474 5472 5477 5521
subst 5473 5331 5472 5522 5468
= 5317 2423
= 5316 1
* 601 2796
* 608 1861
= 5527 1
* 5 3134
* 17 5332
= 5530 70
refl 5529
law 5532
subst 5531 3134 5343 5365 5533
* 5483 17
* 5485 1
* 17 3753
= 5536 5537
spec 3317 601 3318
spec 5538 17 5539
* 3136 17
* 5506 127
= 5542 2797
refl 5541
law 5544
subst 5543 3136 5483 5509 5545
= 1 5542
* 5506 1
* 608 70
= 5548 5549
spec 5391 5 5392
spec 5550 17 5551
subst 5547 5541 5526 5552 5545
subst 5528 5541 5535 5546 5553
subst 5528 5535 5529 5540 5554
subst 5528 5529 5471 5534 5555
= 5316 3753
refl 5323
law 5558
subst 5557 69 2796 2800 5559
subst 5525 5526 5471 5556 5560
refl 5324
law 5562
subst 5524 5323 5471 5561 5563
subst 5329 5474 5472 5477 5564
subst 5329 5472 5331 5523 5565
subst 5329 5331 5326 5470 5566
mp 5327 5328 5567
intro 5568
mp 5321 5322 5569
intro 5570
mp 5315 1948 5571
intro 5572
gen 5573
mp 1597 1948 5574
intro 5575
dne 5576
mp 5306 1948 5577
intro 5578
gen 5579
mp 1600 1948 5580
intro 5581
dne 5582
mp 5298 1948 5583
intro 5584
gen 5585
mp 1650 1948 5586
intro 5587
dne 5588
intro 5589
intro 5590
gen 5591
gen 5592
gen 5593
gen 5594
mp 1657 5290 5595
intro 5596
spec 3869 1 1948
= 1627 1625
spec 3857 5 1948
+ 142 3127
= 1 5601
refl 1625
law 5603
subst 5602 1625 1627 1948 5604
mp 5599 5600 5605
intro 5606
mp 3859 5598 5607
intro 5608
mp 3871 1948 5609
intro 5610
gen 5611
mp 1630 1948 5612
intro 5613
dne 5614
mp 3862 1948 5615
intro 5616
gen 5617
mp 1633 1948 5618
intro 5619
dne 5620
intro 5621
gen 5622
gen 5623
gen 5624
mp 1647 5597 5625
intro 5626
= 4994 5291
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
= 5179 5299
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
+ 608 3895
= 5642 5308
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
* 809 5
+ 776 5650
* 809 1
+ 601 5652
= 5651 5653
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
* 776 148
+ 608 5661
= 5662 5308
imp 5663 89
all 5664
imp 5665 89
spec 5658 150 1948
* 608 150
+ 601 5668
* 608 25
+ 142 5670
= 5669 5671
spec 5664 25 1948
= 5662 1
+ 601 5332
+ 5675 3874
* 776 142
+ 608 5677
* 776 17
+ 5678 5679
= 5680 1
+ 457 5506
+ 5682 3874
+ 601 4372
+ 5684 5679
= 5685 1
+ 3875 5506
+ 601 5679
+ 5688 4372
= 5689 1
+ 5299 5506
+ 457 3895
+ 5692 4372
= 5693 1
+ 5485 142
+ 5362 5695
* 776 150
+ 457 5697
= 1 5698
= 5698 1
+ 5362 5485
+ 142 5701
* 5 776
* 127 776
+ 5703 5704
+ 457 5705
= 5706 1
+ 142 5485
+ 5362 5708
+ 457 5704
+ 5703 5710
+ 5703 1
= 5711 5712
spec 5475 5485 5476
refl 5709
law 5715
subst 5713 5708 5695 5714 5716
+ 457 5712
+ 5703 2423
= 5718 5719
+ 601 8
+ 5 2450
= 5721 5722
all 5723
spec 34 142 1948
spec 5724 5362 5725
spec 5720 5485 5726
subst 5707 5709 5696 5717 5727
= 5698 2423
= 5697 1
* 608 42
+ 5 127
* 776 5732
= 5733 1
+ 3753 5506
+ 3895 4372
= 5736 1
+ 5362 5506
+ 5703 4372
= 5739 5712
* 1 776
= 3897 5741
spec 66 608 1948
spec 5742 17 5743
refl 5738
law 5745
subst 5740 5506 5485 5744 5746
+ 1 4372
= 5736 5748
spec 5742 1 5743
refl 5735
law 5751
subst 5749 3753 5362 5750 5752
subst 5737 5738 5701 5747 5753
* 776 8
+ 3895 3897
= 5755 5756
* 809 8
+ 5650 5652
= 5758 5759
all 5760
spec 74 608 1948
spec 5761 1 5762
spec 5757 17 5763
subst 5734 5735 5701 5754 5764
= 5697 3897
+ 1 127
= 128 5767
spec 15 17 1948
spec 5768 1 5769
refl 5670
law 5771
subst 5766 25 42 5770 5772
subst 5730 5731 5701 5765 5773
refl 5671
law 5775
subst 5729 5670 5701 5774 5776
subst 5700 5702 5696 5728 5777
subst 5699 5671 5696 5778 5776
+ 5362 142
+ 5780 5485
+ 5703 457
+ 5782 5704
= 5783 1
+ 5782 1
= 5785 5719
* 17 809
+ 5787 5
+ 5788 1
+ 5787 8
= 5789 5790
all 5791
spec 23 5362 1948
spec 5792 142 5793
spec 5786 5485 5794
subst 5784 5709 5696 5717 5795
+ 5780 5506
+ 5782 4372
= 5798 5785
refl 5797
law 5800
subst 5799 5506 5485 5744 5801
= 5693 5748
= 5692 1
+ 142 5362
spec 5475 5362 5476
= 5692 2423
refl 5299
law 5808
subst 5807 3753 5362 5750 5809
subst 5804 5805 5780 5806 5810
refl 5691
law 5812
subst 5803 5299 5780 5811 5813
subst 5694 5797 5781 5802 5814
subst 5694 5781 5696 5796 5815
subst 5694 5696 5671 5779 5816
= 5689 5748
refl 5687
law 5819
subst 5818 3875 5299 1948 5820
subst 5690 5691 5671 5817 5821
+ 5485 457
+ 5371 5823
= 1 5689
+ 5371 457
+ 5826 5485
* 17 776
+ 5828 601
+ 5829 5704
= 5830 1
+ 457 5485
+ 5371 5832
+ 601 5704
+ 5828 5834
+ 5828 1
= 5835 5836
+ 1 601
= 2450 5838
spec 15 457 1948
spec 5839 5485 5840
refl 5833
law 5842
subst 5837 5832 5823 5841 5843
+ 5829 1
+ 5828 2450
= 5845 5846
* 127 809
+ 5848 5
+ 5849 1
+ 5848 8
= 5850 5851
all 5852
spec 23 5371 1948
spec 5853 457 5854
spec 5847 5485 5855
subst 5831 5833 5824 5844 5856
+ 5826 5506
+ 5829 4372
= 5859 5845
refl 5858
law 5861
subst 5860 5506 5485 5744 5862
= 5688 1
+ 457 5371
spec 5839 5371 5840
= 5688 2450
spec 5742 5 5743
refl 3875
law 5869
subst 5867 3874 5371 5868 5870
subst 5864 5865 5826 5866 5871
subst 5818 3875 5826 5872 5820
subst 5690 5858 5827 5863 5873
subst 5690 5827 5824 5857 5874
subst 5825 5687 5824 5875 5820
+ 5823 5371
+ 5704 601
+ 5878 5828
= 5879 1
+ 5485 5826
+ 5704 5836
+ 5704 1
+ 5828 5883
= 5882 5884
* 142 809
+ 5886 8
+ 5886 1
+ 5 5888
= 5887 5889
all 5890
spec 34 5485 1948
spec 5891 5371 5892
spec 5885 457 5893
+ 5485 5865
+ 601 5828
+ 5704 5896
= 5897 5883
refl 5895
law 5899
subst 5898 5865 5826 5866 5900
+ 5878 1
+ 5704 2450
= 5902 5903
+ 5886 5
+ 5905 1
= 5906 5887
all 5907
spec 23 5485 1948
spec 5908 457 5909
spec 5904 5371 5910
subst 5880 5895 5881 5901 5911
subst 5880 5881 5824 5894 5912
+ 5823 3874
+ 5878 5679
= 5915 5902
refl 5914
law 5917
subst 5916 3874 5371 5868 5918
+ 1 5679
= 5685 5920
= 5684 1
= 5684 2450
refl 5682
law 5924
subst 5923 5506 5485 5744 5925
subst 5922 5832 5823 5841 5926
refl 5683
law 5928
subst 5921 5682 5823 5927 5929
subst 5686 5914 5877 5919 5930
subst 5686 5877 5824 5913 5931
subst 5686 5824 5687 5876 5932
subst 5686 5687 5671 5822 5933
= 5680 5920
refl 5676
law 5936
subst 5935 5675 5682 1948 5937
subst 5681 5683 5671 5934 5938
+ 5412 601
+ 5371 5940
= 1 5680
+ 5940 5371
* 142 776
+ 5944 608
+ 5945 5828
= 5946 1
+ 5371 601
+ 5412 5948
+ 5944 5836
+ 5944 1
+ 5828 5951
= 5950 5952
* 457 809
+ 5954 8
+ 5954 1
+ 5 5956
= 5955 5957
all 5958
spec 34 5412 1948
spec 5959 5371 5960
spec 5953 601 5961
+ 601 5371
+ 5412 5963
+ 608 5828
+ 5944 5965
= 5966 5951
+ 608 1
+ 1 608
= 5968 5969
spec 15 601 1948
spec 5970 5371 5971
refl 5964
law 5973
subst 5967 5963 5948 5972 5974
+ 5945 1
+ 5944 5968
= 5976 5977
+ 5954 5
+ 5979 1
= 5980 5955
all 5981
spec 23 5412 1948
spec 5982 601 5983
spec 5978 5371 5984
subst 5947 5964 5949 5975 5985
subst 5947 5949 5941 5962 5986
+ 5940 3874
+ 5945 5679
= 5989 5976
refl 5988
law 5991
subst 5990 3874 5371 5868 5992
= 5678 1
+ 601 5412
spec 5970 5412 5971
= 5678 5968
spec 5742 127 5743
refl 5675
law 5999
subst 5997 5332 5412 5998 6000
subst 5994 5995 5940 5996 6001
subst 5935 5675 5940 6002 5937
subst 5681 5988 5943 5993 6003
subst 5681 5943 5941 5987 6004
subst 5942 5676 5941 6005 5937
+ 5371 5412
+ 601 6007
+ 5828 5944
+ 608 6009
= 6010 1
+ 5371 5995
+ 608 5944
+ 5828 6013
= 6014 5836
refl 6012
law 6016
subst 6015 5995 5940 5996 6017
+ 608 5836
+ 5828 5968
= 6019 6020
+ 776 8
+ 776 1
+ 5 6023
= 6022 6024
all 6025
spec 34 601 1948
spec 6026 5371 6027
spec 6021 5412 6028
subst 6011 6012 5941 6018 6029
= 5662 5968
= 5661 1
* 608 5732
+ 17 142
* 776 6034
= 6035 1
+ 3874 5332
+ 5679 5677
= 6038 1
+ 5371 5332
+ 5828 5677
= 6041 5836
refl 6040
law 6043
subst 6042 5332 5412 5998 6044
+ 1 5677
= 6038 6046
refl 6037
law 6048
subst 6047 3874 5371 5868 6049
subst 6039 6040 6007 6045 6050
* 776 25
+ 5679 3897
= 6052 6053
spec 5761 5 5762
spec 6054 127 6055
subst 6036 6037 6007 6051 6056
= 5661 3897
spec 5351 5 5352
refl 5668
law 6060
subst 6058 150 5732 6059 6061
subst 6032 6033 6007 6057 6062
refl 5669
law 6064
subst 6031 5668 6007 6063 6065
subst 5674 6008 5941 6030 6066
subst 5674 5941 5676 6006 6067
subst 5674 5676 5671 5939 6068
mp 5672 5673 6069
intro 6070
mp 5666 5667 6071
intro 6072
mp 5660 1948 6073
intro 6074
gen 6075
mp 5302 1948 6076
intro 6077
dne 6078
mp 5649 1948 6079
intro 6080
gen 6081
mp 5305 1948 6082
intro 6083
dne 6084
mp 5641 1948 6085
intro 6086
gen 6087
mp 1597 1948 6088
intro 6089
dne 6090
mp 5634 1948 6091
intro 6092
gen 6093
mp 1600 1948 6094
intro 6095
dne 6096
intro 6097
intro 6098
gen 6099
gen 6100
gen 6101
gen 6102
mp 1623 5627 6103
intro 6104
+ 127 161
= 1626 6106
imp 6107 89
all 6108
imp 6109 89
= 1626 161
imp 6111 89
all 6112
imp 6113 89
+ 142 5
= 1593 6115
imp 6116 89
all 6117
imp 6118 89
= 1593 142
imp 6120 89
all 6121
imp 6122 89
imp 6119 6123
imp 2438 6124
= 2445 18
imp 6126 89
all 6127
imp 6128 89
= 2445 17
imp 6130 89
all 6131
imp 6132 89
imp 6129 6133
imp 2449 6134
all 6135
spec 1577 127 1948
spec 6136 17 6137
spec 6125 163 6138
= 163 163
spec 6112 5 1948
refl 163
law 6142
mp 6140 6141 6143
intro 6144
mp 6114 6139 6145
= 346 1579
spec 6108 1 1948
= 1624 1
= 1 6106
refl 1579
law 6151
subst 6150 1579 1580 1948 6152
+ 0 1624
= 1 6154
= 6154 1
+ 0 2797
spec 3 2797 1948
= 6154 2
refl 1580
law 6160
subst 6159 346 2797 3426 6161
subst 6156 6157 2797 6158 6162
subst 6155 1580 2797 6163 6161
subst 6149 2797 1580 6164 3426
subst 6149 1580 1579 6153 6165
mp 6147 6148 6166
intro 6167
mp 6110 6146 6168
mp 1651 1948 6169
intro 6170
gen 6171
mp 1583 1948 6172
intro 6173
dne 6174
mp 350 1948 6175
intro 6176
gen 6177
mp 1586 1948 6178
intro 6179
dne 6180
intro 6181
gen 6182
gen 6183
mp 1590 6105 6184
intro 6185
+ 5 17
= 346 6187
imp 6188 89
all 6189
imp 6190 89
= 1626 18
imp 6192 89
all 6193
imp 6194 89
imp 6195 2067
imp 2409 6196
= 1593 18
imp 6198 89
all 6199
imp 6200 89
imp 6201 2438
imp 3070 6202
all 6203
spec 1572 17 1948
spec 6204 1 6205
spec 6197 5 6206
mp 996 6207 1948
spec 4161 1 4162
subst 2067 8 13 6209 1948
mp 6191 6208 6210
intro 6211
intro 6212
gen 6213
gen 6214
gen 6215
mp 1578 6186 6216
intro 6217
+ 127 17
= 1626 6219
imp 6220 89
all 6221
= 1593 127
imp 6223 89
all 6224
imp 6225 89
+ 142 127
+ 6227 1
= 6228 142
imp 6229 89
all 6230
imp 6231 89
spec 102 142 1948
subst 2449 0 17 4880 6233
intro 6234
= 128 0
imp 6236 89
all 6237
imp 6238 89
spec 1479 17 1948
+ 127 142
+ 6241 1
+ 0 142
= 6242 6243
imp 6244 89
all 6245
imp 6246 89
+ 6115 1
+ 0 5
= 6248 6249
imp 6250 89
all 6251
imp 6252 89
= 143 0
imp 6254 89
all 6255
imp 6256 89
imp 6253 6257
+ 564 1
= 6259 18
imp 6260 89
all 6261
imp 6262 89
= 2423 17
imp 6264 89
all 6265
imp 6266 89
imp 6263 6267
all 6268
spec 181 17 1948
spec 6269 0 6270
spec 6258 127 6271
= 6228 6243
imp 6273 89
all 6274
imp 6275 89
= 6242 6227
imp 6277 89
all 6278
imp 6279 89
+ 142 457
+ 6281 1
+ 457 142
= 6282 6283
imp 6284 89
all 6285
imp 6286 89
+ 6283 1
= 6288 5
imp 6289 89
all 6290
imp 6291 89
= 6282 5
imp 6293 89
all 6294
imp 6295 89
imp 6292 6296
imp 6287 6297
+ 0 127
+ 457 601
+ 6300 1
= 6301 17
imp 6302 89
all 6303
imp 6304 89
= 6301 5
imp 6306 89
all 6307
imp 6308 89
imp 123 6309
imp 6305 6310
all 6311
+ 17 127
spec 140 6313 1948
spec 6312 6219 6314
spec 6298 6299 6315
= 6313 6219
= 6241 1
imp 6318 6296
spec 125 6313 1948
spec 6319 6219 6320
= 1 6227
spec 5351 17 5352
refl 6219
law 6324
subst 6322 6219 6313 6323 6325
mp 6317 6321 6326
mp 6280 6316 6327
= 143 6243
imp 6329 89
all 6330
imp 6331 89
= 6288 457
imp 6333 89
all 6334
imp 6335 89
imp 2427 6292
imp 6336 6337
+ 601 457
+ 6339 1
= 6340 17
imp 6341 89
all 6342
imp 6343 89
= 6340 5
imp 6345 89
all 6346
imp 6347 89
imp 123 6348
imp 6344 6349
all 6350
spec 140 6219 1948
spec 6351 127 6352
spec 6338 6299 6353
mp 6232 6354 1948
= 127 6299
= 142 1
imp 6357 2427
spec 125 127 1948
spec 6358 6299 6359
= 1 6243
spec 3 127 1948
refl 6299
law 6363
subst 6361 6299 127 6362 6364
mp 6356 6360 6365
mp 6332 6355 6366
mp 6276 6328 6367
mp 6247 6272 6368
mp 6239 6240 6369
mp 1505 6235 6370
intro 6371
= 4306 142
imp 6373 89
all 6374
imp 6375 89
= 6228 1591
imp 6377 89
all 6378
imp 6379 89
= 6288 3134
imp 6381 89
all 6382
imp 6383 89
+ 3134 1
= 6385 5
imp 6386 89
all 6387
imp 6388 89
imp 6389 6292
imp 6384 6390
spec 6351 1626 6352
spec 6391 127 6392
= 6219 1626
= 6227 1
imp 6395 6292
spec 125 6219 1948
spec 6396 1626 6397
= 1 1591
refl 1626
law 6400
subst 6399 1626 6219 1948 6401
mp 6394 6398 6402
mp 6380 6393 6403
= 4090 142
imp 6405 89
all 6406
imp 6407 89
= 4306 3127
imp 6409 89
all 6410
imp 6411 89
* 601 127
= 6385 6413
imp 6414 89
all 6415
imp 6416 89
+ 6413 1
= 6418 5
imp 6419 89
all 6420
imp 6421 89
imp 6422 6389
imp 6417 6423
+ 5332 1
= 6425 17
imp 6426 89
all 6427
imp 6428 89
= 6425 5
imp 6430 89
all 6431
imp 6432 89
imp 123 6433
imp 6429 6434
all 6435
spec 140 1626 1948
spec 6436 1624 6437
spec 6424 127 6438
= 2423 457
imp 6440 89
all 6441
imp 6442 89
= 2450 601
imp 6444 89
all 6445
imp 6446 89
= 6385 3136
imp 6448 89
all 6449
imp 6450 89
imp 123 6451
imp 6447 6452
= 5968 608
imp 6454 89
all 6455
imp 6456 89
+ 5506 1
= 6458 3874
imp 6459 89
all 6460
imp 6461 89
imp 123 6462
imp 6457 6463
all 6464
= 6023 127
imp 6466 89
all 6467
imp 6468 89
+ 5679 1
= 6470 163
imp 6471 89
all 6472
imp 6473 89
imp 123 6474
imp 6469 6475
all 6476
all 6477
spec 172 142 1948
spec 6478 142 6479
spec 6465 1 6480
spec 6453 5 6481
spec 107 142 1948
mp 6443 6482 6483
imp 380 372
spec 221 5 1948
spec 6485 1 6486
mp 215 6487 1948
mp 219 6484 6488
mp 6412 6439 6489
= 1624 127
= 3127 1
imp 6492 6422
spec 125 1624 1948
spec 6493 127 6494
mp 6491 6495 1948
mp 6408 6490 6496
mp 6376 6404 6497
mp 6232 6372 6498
mp 6226 1948 6499
intro 6500
= 2445 142
imp 6502 89
all 6503
imp 6504 89
spec 6503 1 1948
= 3855 6227
+ 1 3136
= 6508 4670
= 3136 142
imp 6509 6510
+ 1 5506
= 6512 13
= 5506 5
imp 6513 6514
all 6515
spec 46 1593 1948
spec 6516 127 6517
spec 6511 142 6518
= 4994 1
+ 3127 1593
+ 6413 3136
= 6522 1
* 457 25
* 601 150
= 6525 1
= 6525 2445
refl 6524
law 6528
subst 6527 25 5 1948 6529
subst 6526 1591 6227 1948 6530
= 1 6525
* 601 128
+ 6413 2445
= 6533 6534
* 608 8
+ 3874 3753
= 6536 6537
all 6538
spec 74 457 1948
spec 6539 17 6540
spec 6535 1 6541
subst 6532 6524 6521 6542 6529
subst 6523 6524 6227 6531 6543
= 4994 6508
= 1 6413
refl 3127
law 6547
subst 6546 3127 142 1948 6548
refl 3855
law 6550
subst 6545 142 3127 6549 6551
subst 6520 6521 6227 6544 6552
mp 6507 6519 6553
mp 6223 6506 6554
intro 6555
mp 6505 1948 6556
intro 6557
gen 6558
mp 122 1948 6559
intro 6560
dne 6561
mp 6226 1948 6562
intro 6563
mp 215 6501 6564
intro 6565
dne 6566
mp 6226 1948 6567
intro 6568
gen 6569
mp 6222 1948 6570
intro 6571
dne 6572
mp 2409 1948 6573
intro 6574
gen 6575
mp 349 1948 6576
intro 6577
dne 6578
intro 6579
intro 6580
gen 6581
gen 6582
gen 6583
mp 1573 6218 6584
intro 6585
mp 1548 1948 1948
intro 6587
intro 6588
mp 1550 1948 6589
intro 6590
dne 6591
mp 376 1948 1948
intro 6593
intro 6594
mp 1547 6592 6595
intro 6596
dne 6597
mp 376 1948 6598
mp 1550 1948 5045
intro 6600
dne 6601
mp 505 1948 6602
imp 586 505
imp 461 6604
all 6605
imp 6606 89
imp 2122 6607
imp 6608 89
imp 6609 89
imp 1966 6610
mp 6609 1948 1948
intro 6612
intro 6613
mp 6611 1948 6614
intro 6615
dne 6616
mp 6606 1948 1948
intro 6618
intro 6619
mp 6608 6617 6620
intro 6621
dne 6622
spec 6605 1 6623
mp 586 6624 1948
mp 505 6625 1948
intro 6626
intro 6627
gen 6628
mp 1554 6603 6629
intro 6630
mp 1557 6599 6631
intro 6632
intro 6633
gen 6634
gen 6635
gen 6636
mp 1564 6586 6637
intro 6638
imp 1519 89
all 6640
imp 6641 89
imp 4082 89
all 6643
imp 6644 89
spec 6643 1 1948
imp 1693 4082
imp 1734 4113
all 6648
imp 4209 4140
all 6650
all 6651
spec 1523 127 1948
spec 6652 17 6653
spec 6649 5 6654
spec 6647 1 6655
mp 1495 6656 1948
mp 1519 6646 6657
intro 6658
mp 6645 1948 6659
intro 6660
gen 6661
mp 1497 1948 6662
intro 6663
dne 6664
mp 6642 1948 6665
intro 6666
gen 6667
mp 1500 4780 6668
intro 6669
dne 6670
mp 1540 1948 6671
intro 6672
= 5 5
imp 206 6674
+ 59 17
= 6676 17
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
imp 201 6681
imp 6682 89
imp 337 6683
imp 6684 89
imp 6675 6685
imp 6686 89
spec 1538 5 1948
intro 3242
mp 6675 1948 6689
mp 6684 6690 4847
intro 6691
mp 6687 6688 6692
intro 6693
mp 1540 1948 6694
intro 6695
mp 207 6673 6696
intro 6697
dne 6698
gen 6699
gen 6700
mp 1542 6639 6701
intro 6702
mp 1507 1948 4884
mp 512 1948 4875
spec 1510 5 1948
mp 1494 1948 4224
intro 6707
dne 6708
mp 1492 6706 6709
intro 6710
mp 1512 6705 6711
intro 6712
intro 6713
mp 1516 6704 6714
intro 6715
intro 6716
gen 6717
gen 6718
gen 6719
gen 6720
mp 1524 6703 6721
intro 6722
spec 430 1 1948
mp 337 6724 1948
imp 3989 89
all 6726
imp 6727 89
imp 4002 89
all 6729
imp 6730 89
subst 1394 5 208 1948 3242
= 7 183
imp 6733 89
all 6734
imp 6735 89
+ 1094 5
= 6737 142
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
imp 6736 6742
imp 6743 89
imp 6744 89
all 6745
spec 408 1 1948
spec 407 17 6747
+ 2608 1
= 6749 457
imp 6750 89
imp 3612 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
= 7 649
imp 6760 89
all 6761
imp 6762 89
+ 654 1
= 6764 601
imp 6765 89
imp 6763 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
spec 6772 1 1948
imp 672 6739
imp 6776 89
spec 6754 5 1948
mp 672 1948 1948
mp 6738 6779 1948
intro 6780
mp 6777 6778 6781
intro 6782
mp 6756 6775 6783
intro 6784
mp 6774 1948 6785
intro 6786
gen 6787
mp 6740 1948 6788
intro 6789
dne 6790
intro 6791
mp 6741 1948 1948
intro 6793
intro 6794
mp 6743 1948 6795
intro 6796
dne 6797
mp 6741 6792 6798
intro 6799
mp 6736 1948 1948
intro 6801
intro 6802
mp 6743 1948 6803
intro 6804
dne 6805
mp 6736 6800 6806
intro 6807
mp 6744 6808 1948
mp 6759 1948 6809
intro 6810
gen 6811
mp 6746 6748 6812
intro 6813
dne 6814
subst 6731 208 5 6732 6815
mp 6728 1948 6816
intro 6817
gen 6818
mp 211 6725 6819
intro 6820
dne 6821
intro 6822
gen 6823
gen 6824
mp 1504 6723 6825
intro 6826
mp 102 1948 3249
spec 92 1 1948
mp 92 1948 6829
intro 1948
intro 6831
gen 6832
mp 1483 6830 6833
intro 6834
mp 1486 6828 6835
intro 6836
gen 6837
mp 1490 6827 6838
intro 6839
spec 229 1 1948
spec 228 0 6841
mp 1478 6842 1948
mp 112 6843 4774
intro 6844
gen 6845
mp 1480 6840 6846
intro 6847
= 51 1
imp 6849 89
imp 914 6850
spec 204 51 1948
spec 6851 1 6852
mp 914 1948 1948
intro 6854
intro 6855
mp 922 1948 6856
intro 6857
dne 6858
mp 914 6853 6859
subst 917 1 51 1948 2389
mp 6849 6860 6861
intro 6862
spec 1471 1 1948
mp 1470 6864 1948
mp 915 6863 6865
intro 6866
intro 6867
gen 6868
mp 1475 6848 6869
intro 6870
spec 1465 1 1948
spec 1464 51 6872
mp 1470 6873 1948
mp 97 6874 2946
intro 6875
gen 6876
mp 1472 6871 6877
intro 6878
imp 372 1736
imp 136 6880
spec 229 5 1948
spec 6881 1 6882
imp 207 136
imp 996 6884
spec 966 5 1948
spec 6885 1 6886
mp 908 6887 1948
mp 207 6888 1948
mp 123 6883 6889
spec 966 1 1948
spec 965 5 6891
mp 376 6892 1948
mp 959 6893 1948
mp 219 6890 6894
mp 119 1948 6895
intro 6896
subst 119 0 5 3243 1948
intro 6898
= 48 17
imp 6900 89
all 6901
imp 6902 89
spec 956 5 1948
subst 505 1 0 1948 1948
mp 6903 6904 6905
mp 958 6899 6906
subst 917 1 5 6907 2389
mp 119 1948 6908
intro 6909
mp 207 6897 6910
intro 6911
dne 6912
mp 119 1948 6913
intro 6914
subst 1736 0 1 4843 1948
intro 6916
spec 956 1 1948
subst 376 5 0 1948 1948
mp 955 6918 6919
mp 206 6917 6920
mp 119 1948 6921
intro 6922
mp 959 6915 6923
intro 6924
dne 6925
intro 6926
intro 6927
gen 6928
gen 6929
mp 1466 6879 6930
intro 6931
spec 1457 1 1948
spec 1456 1 6933
imp 6850 914
imp 337 6935
spec 225 51 1948
spec 6936 1 6937
mp 337 6938 4779
refl 51
law 6940
subst 915 51 1 1948 6941
mp 915 1948 6942
intro 6943
mp 6850 6939 6944
mp 914 6934 6945
mp 92 6946 6829
imp 1937 89
all 6948
imp 6949 89
spec 6948 1 1948
mp 909 1948 1948
intro 6952
dne 6953
intro 6954
mp 1015 1948 6955
mp 1016 6956 6831
intro 6957
mp 1019 6951 6958
intro 6959
mp 6950 1948 6960
intro 6961
gen 6962
mp 1436 6947 6963
intro 6964
dne 6965
mp 1461 1948 6966
intro 6967
* 253 1
= 6969 5
imp 6970 89
all 6971
imp 6972 89
spec 1456 253 6933
spec 107 253 1948
mp 1409 6974 6975
* 253 0
= 6977 0
= 6969 0
imp 6979 89
spec 6980 0 1948
= 6977 1
+ 51 51
* 6983 0
mul0 6983
law 6985
* 1 0
= 6977 6987
= 1 6983
= 6983 1
+ 51 0
s 6991
= 6992 208
add0 51
law 6994
refl 6992
law 6996
subst 6993 6991 51 6995 6997
addS 51 0
law 6999
subst 6990 6992 253 6998 7000
refl 6983
law 7002
subst 6989 6983 253 7001 7003
refl 6977
law 7005
subst 6988 253 6983 7004 7006
subst 6982 6984 0 6986 7007
mp 6978 6981 7008
intro 7009
subst 6973 0 1 4843 7010
mp 6973 6976 7011
mp 1436 7012 6963
intro 7013
dne 7014
mp 1461 1948 7015
intro 7016
mp 207 6968 7017
intro 7018
dne 7019
mp 1461 1948 7020
intro 7021
= 51 51
imp 915 7023
= 7 51
imp 7025 89
all 7026
imp 7027 89
imp 7028 980
imp 914 7029
all 7030
imp 7031 89
imp 97 7032
imp 7033 89
imp 7034 89
imp 1958 7035
imp 7036 89
imp 916 7037
imp 7038 89
imp 7024 7039
imp 7040 89
spec 1459 51 1948
intro 6941
mp 7024 1948 7043
mp 915 1948 1948
intro 7045
dne 7046
intro 7047
mp 7038 7044 7048
intro 7049
mp 7041 7042 7050
intro 7051
mp 1461 1948 7052
intro 7053
mp 916 7022 7054
intro 7055
dne 7056
gen 7057
mp 1462 6932 7058
intro 7059
= 7 6
imp 7061 89
all 7062
imp 7063 89
imp 6736 1002
imp 914 7065
imp 1454 89
spec 1440 5 1948
mp 7067 7068 1948
spec 1445 208 7069
spec 7066 1 7070
mp 914 7071 1948
spec 107 208 1948
mp 7064 7072 7073
mp 376 7074 1948
intro 7075
dne 7076
intro 7077
intro 7078
gen 7079
gen 7080
mp 1458 7060 7081
intro 7082
all 7066
imp 1005 7084
all 7085
= 7 0
imp 7087 89
all 7088
imp 7089 89
imp 7090 980
imp 914 7091
all 7092
ind 1005
spec 196 1 1948
imp 112 201
imp 273 7096
spec 3627 0 3628
spec 7097 1 7098
mp 7090 7099 1948
mp 112 7100 4774
mp 195 7095 7101
intro 7102
intro 7103
intro 7104
gen 7105
mp 7093 7094 7106
imp 249 1967
imp 914 7108
all 7109
imp 7110 89
imp 586 7111
imp 7112 89
imp 7113 89
imp 914 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 512 1442
imp 914 7120
all 7121
imp 7122 89
imp 2122 7123
imp 7124 89
imp 7125 89
imp 933 7126
imp 7127 89
spec 7117 5 1948
spec 228 5 6841
spec 359 5 3613
mp 6736 7131 1948
mp 219 7130 7132
spec 1273 1 1948
spec 1272 5 7134
mp 968 7135 1948
mp 123 7133 7136
subst 914 1 5 7137 1948
mp 933 1948 7138
subst 586 1 5 7137 1948
mp 2122 1948 7140
mp 7122 7141 1948
intro 7142
mp 7125 7139 7143
intro 7144
mp 7128 7129 7145
intro 7146
mp 7119 1948 7147
mp 89 1948 7148
intro 7149
spec 7121 1 1948
mp 914 7151 1948
mp 249 7152 1948
mp 505 7153 1948
mp 89 1948 7154
intro 7155
mp 968 7150 7156
intro 7157
dne 7158
intro 7159
intro 7160
intro 7161
gen 7162
intro 7163
gen 7164
mp 7086 7107 7165
intro 7166
gen 7167
mp 1441 7083 7168
intro 7169
spec 1426 1 1948
mp 916 7171 1948
imp 461 1442
imp 923 7173
spec 7174 1 1948
mp 923 7175 1948
imp 996 908
imp 2122 7177
spec 1000 1 1948
spec 999 5 7179
spec 7178 127 7180
mp 376 7181 1948
mp 1966 7182 1948
mp 586 7176 7183
spec 7178 17 7180
mp 376 7185 1948
mp 2122 7186 1948
mp 505 7184 7187
intro 7188
mp 1421 1948 6595
intro 7190
dne 7191
mp 376 7189 7192
intro 7193
mp 923 1948 1948
intro 7195
intro 7196
mp 1421 1948 7197
intro 7198
dne 7199
mp 923 7194 7200
intro 7201
mp 1422 7202 1948
mp 89 1948 7203
intro 7204
gen 7205
mp 1424 7172 7206
intro 7207
dne 7208
intro 7209
dne 7210
intro 7211
intro 7212
gen 7213
intro 7214
gen 7215
gen 7216
mp 1434 7170 7217
intro 7218
imp 249 1426
all 7220
all 7221
imp 6736 1426
spec 7221 208 1948
spec 7223 1 7224
mp 7064 7225 7073
gen 7226
intro 7227
all 7223
imp 7221 7229
all 7230
imp 7090 1426
all 7232
ind 7221
dne 7103
intro 7235
gen 7236
mp 7233 7234 7237
spec 978 1 1948
mp 914 7239 6945
mp 924 7240 1948
imp 923 1002
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 512 1426
spec 7247 1 1948
mp 249 7248 1948
mp 914 6853 1948
mp 6849 7250 6861
intro 7251
mp 916 7249 7252
imp 923 1442
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
spec 7256 1 1948
mp 505 7195 7187
intro 7260
mp 7243 7259 7261
intro 7262
intro 7263
mp 376 7264 7192
intro 7265
mp 923 7266 7200
intro 7267
mp 1422 7268 1948
mp 7258 1948 7269
intro 7270
gen 7271
mp 1424 7253 7272
intro 7273
dne 7274
intro 7275
mp 249 1948 1948
intro 7277
intro 7278
mp 969 1948 7279
intro 7280
dne 7281
mp 249 7276 7282
intro 7283
mp 969 1948 6856
intro 7285
dne 7286
mp 914 7284 7287
intro 7288
mp 970 1948 1948
intro 7290
intro 7291
mp 972 1948 7292
intro 7293
dne 7294
mp 970 7289 7295
intro 7296
mp 972 1948 6595
intro 7298
dne 7299
mp 376 7297 7300
intro 7301
mp 973 7302 1948
mp 7246 1948 7303
intro 7304
gen 7305
mp 975 7241 7306
intro 7307
dne 7308
mp 1425 1948 7309
intro 7310
imp 92 89
imp 923 7312
imp 7313 89
spec 1423 1 1948
mp 92 7195 6829
intro 7316
mp 7314 7315 7317
intro 7318
mp 1425 1948 7319
intro 7320
mp 924 7311 7321
intro 7322
dne 7323
mp 1425 1948 7324
intro 7325
imp 6973 89
imp 1420 7327
imp 7328 89
spec 1423 253 1948
mp 1420 1948 1948
spec 102 253 1948
subst 6973 0 1 4843 7332
mp 6973 7331 7333
intro 7334
mp 7329 7330 7335
intro 7336
mp 1425 1948 7337
intro 7338
mp 207 7326 7339
intro 7340
dne 7341
intro 7342
intro 7343
imp 1688 1426
spec 7345 1 1948
imp 136 201
imp 826 7347
spec 3627 5 3628
spec 7348 17 7349
mp 249 7350 1948
= 751 6
imp 7352 89
all 7353
imp 7354 89
imp 7355 136
spec 360 5 1948
spec 7356 17 7357
mp 672 7358 1948
mp 468 7351 7359
mp 512 7346 7360
intro 7361
gen 7362
mp 7221 7344 7363
intro 7364
gen 7365
intro 7366
gen 7367
mp 7231 7238 7368
mp 7222 7228 7369
mp 1427 7219 7370
intro 7371
= 8 51
imp 7373 89
all 7374
imp 7375 89
imp 1413 89
imp 7376 7377
imp 914 7378
all 7379
s 253
+ 7381 1
* 253 253
= 7382 7383
imp 7384 89
all 7385
imp 7386 89
= 7382 1277
imp 7388 89
all 7389
imp 7390 89
imp 219 7377
imp 914 7392
all 7393
imp 7394 1420
imp 7391 7395
imp 1409 7396
spec 1404 253 1948
spec 7397 51 7398
+ 253 0
= 7400 253
spec 1407 0 1948
= 7400 1
refl 253
law 7404
subst 1414 253 6983 7004 7405
+ 6983 0
add0 6983
law 7408
+ 1 0
= 7400 7410
refl 7400
law 7412
subst 7411 253 6983 7004 7413
subst 7403 7407 6983 7409 7414
subst 7403 6983 253 7406 7415
mp 7401 7402 7416
intro 7417
mp 1409 7399 7418
+ 7381 51
= 7420 7383
spec 7385 51 1948
= 7420 1
+ 51 6983
+ 51 7424
= 1 7383
= 7383 1
* 6983 6983
= 7428 1
+ 6983 6983
+ 6983 1
+ 51 324
= 7431 7432
+ 51 5
+ 7434 1
+ 51 8
= 7435 7436
all 7437
spec 23 51 1948
spec 7438 51 7439
spec 7433 6983 7440
* 51 6983
+ 7442 7442
= 7443 1
+ 6983 7442
= 7445 7431
= 7442 1
+ 1263 1263
= 7448 1
+ 51 1263
= 7450 324
spec 56 51 1948
refl 7450
law 7453
subst 7451 1263 51 7452 7454
+ 1 1263
= 7448 7456
refl 7448
law 7458
subst 7457 1263 51 7452 7459
subst 7449 7450 6983 7455 7460
* 51 324
+ 1263 55
= 7462 7463
* 51 8
+ 255 55
= 7465 7466
all 7467
spec 74 51 1948
spec 7468 51 7469
spec 7464 51 7470
subst 7447 7448 6983 7461 7471
refl 7445
law 7473
subst 7446 7442 6983 7472 7474
+ 1 7442
= 7443 7476
refl 7443
law 7478
subst 7477 7442 6983 7472 7479
subst 7444 7445 7430 7475 7480
* 6983 1
+ 55 55
= 7482 7483
* 7434 1
+ 55 59
= 7485 7486
all 7487
spec 80 51 1948
spec 7488 51 7489
spec 7484 6983 7490
subst 7429 7443 7430 7481 7491
subst 7429 7430 7425 7441 7492
* 6983 253
= 7494 7482
refl 7494
law 7496
subst 7495 253 6983 7004 7497
* 1 253
= 7383 7499
refl 7383
law 7501
subst 7500 253 6983 7004 7502
subst 7427 7494 7428 7498 7503
subst 7427 7428 7425 7493 7504
subst 7426 7383 7425 7505 7502
+ 7424 51
= 7507 1
+ 6983 51
+ 51 7509
= 7510 324
spec 7433 51 7440
refl 7510
law 7513
subst 7511 7509 7424 7512 7514
+ 7424 1
+ 51 7431
= 7516 7517
spec 7438 6983 7439
spec 7518 51 7519
subst 7508 7510 7425 7515 7520
+ 1 51
= 7420 7522
= 7381 1
s 6983
= 1 7509
= 7509 1
s 7407
= 7528 208
refl 7528
law 7530
subst 7529 7407 6983 7409 7531
addS 6983 0
law 7533
subst 7527 7528 7525 7532 7534
refl 7509
law 7536
subst 7526 7509 7525 7535 7537
= 7381 208
refl 7381
law 7540
subst 7539 253 6983 7004 7541
subst 7524 7525 7509 7538 7542
subst 7524 7509 7424 7512 7543
refl 7420
law 7545
subst 7523 7381 7424 7544 7546
subst 7423 7507 7425 7521 7547
subst 7423 7425 7383 7506 7548
mp 7421 7422 7549
intro 7550
mp 7387 7419 7551
imp 123 914
imp 933 7553
all 7554
spec 140 253 1948
spec 7555 1 7556
spec 7554 51 7557
mp 914 7558 1948
mp 7376 7559 1948
mp 1958 1959 7560
intro 7561
intro 7562
intro 7563
gen 7564
mp 7380 7552 7565
mp 1420 7372 7566
intro 7567
= 1283 142
imp 7569 89
all 7570
imp 7571 89
= 648 1277
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 7572 7577
imp 7578 89
imp 7579 123
all 7580
imp 7581 1002
imp 914 7582
all 7583
imp 7584 89
imp 933 7585
imp 7586 89
imp 1400 7587
imp 7587 1400
imp 7589 89
imp 7588 7590
spec 1389 5 1948
mp 7589 1948 1948
intro 7593
intro 7594
mp 7591 7592 7595
intro 7596
dne 7597
imp 372 1442
imp 914 7599
spec 7600 1 1948
mp 914 7601 1948
imp 7579 89
all 7603
spec 1324 17 1948
= 648 142
imp 7606 89
all 7607
imp 7608 89
spec 196 127 1948
* 391 391
+ 7611 1
= 7612 142
imp 7613 89
all 7614
imp 7615 89
= 648 7611
imp 7617 89
all 7618
imp 7619 89
* 647 647
= 2147 7621
imp 7622 89
all 7623
imp 7624 89
+ 7621 1
= 7626 5
imp 7627 89
all 7628
imp 7629 89
imp 7630 2240
imp 7625 7631
* 183 183
spec 2254 7633 2255
spec 7632 127 7634
mp 7620 7635 1948
= 7612 432
imp 7637 89
all 7638
imp 7639 89
= 7626 1356
imp 7641 89
all 7642
imp 7643 89
= 1357 5
imp 7645 89
all 7646
imp 7647 89
imp 7648 7630
imp 7644 7649
* 649 649
+ 7651 1
= 7652 17
imp 7653 89
all 7654
imp 7655 89
= 7652 5
imp 7657 89
all 7658
imp 7659 89
imp 123 7660
imp 7656 7661
all 7662
* 1 1
spec 140 7633 1948
spec 7663 7664 7665
spec 7650 127 7666
= 7626 69
imp 7668 89
all 7669
imp 7670 89
imp 2232 7671
imp 2211 7672
= 2147 127
imp 7674 89
all 7675
imp 7676 89
+ 2649 1
= 7678 163
imp 7679 89
all 7680
imp 7681 89
imp 123 7682
imp 7677 7683
all 7684
= 2243 127
imp 7686 89
all 7687
imp 7688 89
* 859 17
+ 7690 1
= 7691 163
imp 7692 89
all 7693
imp 7694 89
imp 123 7695
imp 7689 7696
all 7697
all 7698
spec 172 183 1948
spec 7699 1 7700
spec 7685 183 7701
spec 7673 1 7702
imp 136 2232
imp 1329 7704
spec 2430 5 2431
spec 7705 1 7706
mp 3624 7707 1948
= 1283 457
imp 7709 89
all 7710
imp 7711 89
= 2147 1277
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
imp 7712 7717
imp 7718 89
imp 7719 136
spec 7720 1 1948
mp 7579 7721 1948
mp 123 7708 7722
mp 2347 7703 7723
mp 2347 7724 7723
mp 7640 7667 7725
mp 7572 1948 1948
intro 7727
intro 7728
mp 7578 1948 7729
intro 7730
dne 7731
mp 7572 7726 7732
mp 7616 7636 7733
mp 7609 7610 7734
mp 89 1948 7735
intro 7736
gen 7737
mp 7604 7605 7738
intro 7739
dne 7740
intro 7741
mp 1271 2351 7742
mp 219 7602 7743
mp 505 7744 1948
intro 7745
intro 7746
intro 7747
gen 7748
mp 7584 2003 7749
intro 7750
mp 7587 7598 7751
intro 7752
intro 7753
intro 7754
gen 7755
gen 7756
mp 1405 7568 7757
intro 7758
mp 914 1948 6859
imp 1372 89
all 7761
spec 1324 5 1948
imp 2347 924
imp 2215 7764
imp 996 7765
spec 937 5 1948
spec 7766 17 7767
mp 2122 7768 1948
mp 933 7769 1948
imp 201 2347
imp 4563 7771
imp 123 2232
imp 2211 7773
all 7774
spec 140 6 1948
spec 7775 208 7776
spec 7772 17 7777
imp 136 7355
spec 190 5 1948
spec 7779 1 7780
imp 7579 136
spec 7782 1 1948
mp 1372 7783 1948
mp 123 7781 7784
mp 188 7778 7785
imp 7579 1688
spec 1354 17 1948
mp 2215 1948 1948
intro 7789
intro 7790
mp 2220 1948 7791
intro 7792
dne 7793
mp 2215 7788 7794
spec 7787 1 7795
mp 1372 7796 1948
mp 512 7786 7797
mp 826 7770 7798
mp 2221 7799 1948
mp 89 1948 7800
intro 7801
gen 7802
mp 7762 7763 7803
intro 7804
dne 7805
intro 7806
intro 7807
intro 7808
gen 7809
mp 1381 7760 7810
intro 7811
intro 7812
mp 1385 1948 7813
mp 914 7239 1948
mp 924 7815 1948
imp 7719 123
all 7817
imp 7818 1442
imp 914 7819
spec 7820 1 1948
spec 962 1 1948
spec 961 17 7822
= 64 17
spec 503 5 1948
= 2796 1
= 1 69
= 70 2912
spec 66 5 1948
spec 7828 1 7829
refl 59
law 7831
subst 7827 59 64 7830 7832
subst 7826 59 17 1948 7833
mp 7824 7825 7834
intro 7835
mp 505 7823 7836
spec 2079 17 2084
mp 2077 7838 2086
mp 2215 7839 1948
mp 582 4861 7840
mp 3637 7841 4880
intro 7842
mp 1824 7837 7843
mp 206 7844 4776
intro 7845
mp 3644 4775 7846
mp 337 6938 7847
imp 2347 1737
spec 204 5 1948
spec 7849 17 7850
mp 826 7851 1948
spec 53 5 1948
subst 2130 51 1 6861 7853
subst 7827 59 5 7854 7832
subst 1736 59 17 1948 7855
mp 1774 7852 7856
intro 7857
mp 915 7858 6942
intro 7859
mp 6850 7848 7860
mp 914 7821 7861
= 1357 142
imp 7863 89
all 7864
imp 7865 89
* 127 127
+ 7867 1
= 7868 457
imp 7869 89
all 7870
imp 7871 89
imp 7872 7720
= 1357 601
imp 7874 89
all 7875
imp 7876 89
= 1283 601
imp 7878 89
all 7879
imp 7880 89
= 2243 1277
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
imp 7881 7886
imp 7887 89
imp 7888 123
imp 7877 7889
all 7890
spec 1376 127 1948
spec 7891 5 7892
spec 7873 1 7893
all 1691
imp 7895 89
= 1357 441
imp 7897 89
all 7898
imp 7899 89
= 7868 1720
imp 7901 89
all 7902
imp 7903 89
= 4188 5
imp 7905 89
all 7906
imp 7907 89
= 7868 5
imp 7909 89
all 7910
imp 7911 89
imp 7908 7912
imp 7904 7913
* 142 142
+ 7915 1
= 7916 17
imp 7917 89
all 7918
imp 7919 89
= 7916 5
imp 7921 89
all 7922
imp 7923 89
imp 123 7924
imp 7920 7925
all 7926
spec 140 432 1948
spec 7927 69 7928
spec 7914 127 7929
= 128 142
imp 7931 89
all 7932
imp 7933 89
= 7868 1624
imp 7935 89
all 7936
imp 7937 89
imp 136 7938
imp 7934 7939
= 143 457
imp 7941 89
all 7942
imp 7943 89
= 162 1591
imp 7945 89
all 7946
imp 7947 89
imp 123 7948
imp 7944 7949
all 7950
= 4090 163
imp 7952 89
all 7953
imp 7954 89
imp 123 7955
imp 4550 7956
all 7957
all 7958
spec 172 5 1948
spec 7959 17 7960
spec 7951 5 7961
spec 7940 5 7962
imp 132 89
imp 721 89
imp 7965 456
spec 221 17 1948
spec 7966 5 7967
mp 7964 7968 1948
mp 468 7963 7969
mp 3501 7970 3527
mp 7900 7930 7971
= 69 127
imp 4240 7908
spec 125 69 1948
spec 7974 127 7975
mp 7973 7976 1948
mp 7896 7972 7977
mp 7866 7894 7978
mp 7579 7979 1948
intro 7980
gen 7981
mp 7581 7862 7982
mp 505 7983 7836
mp 89 1948 7984
intro 7985
all 7782
spec 7820 5 1948
mp 933 7988 1948
= 7868 142
imp 7990 89
all 7991
imp 7992 89
= 7916 457
imp 7994 89
all 7995
imp 7996 89
imp 7719 721
imp 7997 7998
spec 7891 17 7892
spec 7999 1 8000
= 7868 441
imp 8002 89
all 8003
imp 8004 89
= 7916 1720
imp 8006 89
all 8007
imp 8008 89
imp 7908 7924
imp 8009 8010
* 457 457
+ 8012 1
= 8013 17
imp 8014 89
all 8015
imp 8016 89
= 8013 5
imp 8018 89
all 8019
imp 8020 89
imp 123 8021
imp 8017 8022
all 8023
spec 140 1356 1948
spec 8024 69 8025
spec 8011 127 8026
= 143 142
imp 8028 89
all 8029
imp 8030 89
= 7916 1624
imp 8032 89
all 8033
imp 8034 89
imp 721 8035
imp 8031 8036
= 4090 1591
imp 8038 89
all 8039
imp 8040 89
imp 123 8041
imp 6443 8042
all 8043
= 2450 127
imp 8045 89
all 8046
imp 8047 89
= 6385 163
imp 8049 89
all 8050
imp 8051 89
imp 123 8052
imp 8048 8053
all 8054
all 8055
spec 172 17 1948
spec 8056 17 8057
spec 8044 17 8058
spec 8037 5 8059
spec 107 17 1948
mp 3505 8060 8061
mp 132 8062 1948
mp 8005 8027 8063
mp 7896 8064 7977
mp 7993 8001 8065
mp 7579 8066 1948
intro 8067
gen 8068
mp 7987 7989 8069
mp 2122 8070 1948
mp 89 1948 8071
intro 8072
mp 215 7986 8073
intro 8074
dne 8075
mp 89 1948 8076
intro 8077
gen 8078
mp 375 1948 8079
intro 8080
dne 8081
intro 8082
mp 249 8083 7282
intro 8084
mp 914 8085 7287
intro 8086
mp 970 8087 7295
intro 8088
mp 376 8089 7300
intro 8090
mp 973 8091 1948
mp 89 1948 8092
intro 8093
gen 8094
mp 975 7816 8095
intro 8096
dne 8097
intro 8098
dne 8099
intro 8100
mp 1381 1948 1948
intro 8102
intro 8103
mp 1383 1948 8104
intro 8105
dne 8106
mp 1381 8101 8107
intro 8108
mp 1383 1948 6856
intro 8110
dne 8111
mp 914 8109 8112
intro 8113
mp 1384 8114 1948
intro 8115
mp 1386 7814 8116
intro 8117
gen 8118
mp 1390 7759 8119
intro 8120
+ 1277 1
= 8122 127
imp 8123 89
all 8124
imp 8125 89
= 648 7633
imp 8127 89
all 8128
imp 8129 89
+ 7633 1
= 8131 5
imp 8132 89
all 8133
imp 8134 89
imp 8135 2232
imp 8130 8136
* 208 208
spec 2430 8138 2431
spec 8137 17 8139
mp 1369 1948 1948
intro 8141
intro 8142
mp 1371 1948 8143
intro 8144
dne 8145
mp 1369 8140 8146
= 8122 1356
imp 8148 89
all 8149
imp 8150 89
= 8131 7867
imp 8152 89
all 8153
imp 8154 89
imp 7912 8135
imp 8155 8156
= 7612 17
imp 8158 89
all 8159
imp 8160 89
= 7612 5
imp 8162 89
all 8163
imp 8164 89
imp 123 8165
imp 8161 8166
all 8167
spec 140 8138 1948
spec 8168 432 8169
spec 8157 17 8170
= 8131 163
imp 8172 89
all 8173
imp 8174 89
imp 201 8175
imp 826 8176
* 391 17
+ 8178 1
= 8179 1624
imp 8180 89
all 8181
imp 8182 89
imp 123 8183
imp 2418 8184
all 8185
+ 2631 1
= 8187 163
imp 8188 89
all 8189
imp 8190 89
imp 123 8191
imp 1329 8192
all 8193
all 8194
spec 172 208 1948
spec 8195 5 8196
spec 8186 208 8197
spec 8177 5 8198
mp 249 8199 1948
mp 249 8200 1948
mp 8151 8171 8201
mp 1361 8202 1948
mp 8126 8147 8203
mp 2413 2414 8204
intro 8205
mp 968 7135 8206
intro 8207
intro 8208
gen 8209
gen 8210
gen 8211
mp 1377 8121 8212
intro 8213
imp 1372 512
imp 2215 8215
spec 1351 5 1948
spec 8216 1 8217
mp 933 8218 1948
mp 1302 8219 1948
intro 8220
gen 8221
intro 8222
gen 8223
mp 1355 8214 8224
intro 8225
imp 380 512
spec 251 5 1948
spec 8227 1 8228
= 184 17
imp 8230 89
all 8231
imp 8232 89
spec 196 5 1948
= 1357 17
imp 8235 89
all 8236
imp 8237 89
= 184 1356
imp 8239 89
all 8240
imp 8241 89
= 751 7867
imp 8243 89
all 8244
imp 8245 89
imp 7912 2347
imp 8246 8247
spec 7775 432 7776
spec 8248 5 8249
spec 1347 5 1948
mp 933 8251 1948
mp 8242 8250 8252
= 1357 432
imp 8254 89
all 8255
imp 8256 89
= 7868 1356
imp 8258 89
all 8259
imp 8260 89
imp 7648 7912
imp 8261 8262
spec 7927 7664 7928
spec 8263 5 8264
= 7868 69
imp 8266 89
all 8267
imp 8268 89
imp 136 8269
imp 132 8270
spec 7959 1 7960
spec 170 5 8272
spec 8271 1 8273
mp 123 8274 1948
mp 123 8275 1948
mp 8257 8265 8276
mp 1295 1948 1948
intro 8278
intro 8279
mp 1301 1948 8280
intro 8281
dne 8282
mp 1295 8277 8283
mp 8238 8253 8284
mp 8233 8234 8285
intro 8286
mp 215 8229 8287
intro 8288
intro 8289
gen 8290
gen 8291
mp 1352 8226 8292
intro 8293
+ 256 1
= 8295 432
imp 8296 89
all 8297
imp 8298 89
= 7 256
imp 8300 89
all 8301
imp 8302 89
* 51 17
s 8304
= 184 8305
imp 8306 89
all 8307
imp 8308 89
+ 8305 1
= 8310 5
imp 8311 89
all 8312
imp 8313 89
imp 8314 201
imp 8309 8315
s 55
spec 3627 8317 3628
spec 8316 7664 8318
= 208 8317
= 6 1
imp 8321 201
spec 125 208 1948
spec 8322 8317 8323
= 1 256
= 256 1
spec 15 1 1948
spec 14 51 8327
+ 5 51
= 1 8329
= 8329 1
s 7410
s 5267
= 8333 208
add0 1
law 8335
refl 8332
law 8337
subst 8334 7410 1 8336 8338
addS 1 0
law 8340
subst 8331 8332 208 8339 8341
refl 7522
law 8343
subst 8330 7522 208 8342 8344
= 256 208
spec 56 1 1948
refl 8317
law 8348
subst 8346 55 1 8347 8349
subst 8326 208 7522 8345 8350
subst 8326 7522 324 8328 8351
subst 8325 8317 324 8352 8349
subst 8321 7522 324 8328 8345
subst 8321 324 8317 8353 8354
mp 8320 8324 8355
mp 8303 8319 8356
= 8310 1356
imp 8358 89
all 8359
imp 8360 89
imp 7648 8314
imp 8361 8362
* 51 127
s 8364
+ 8365 1
= 8366 17
imp 8367 89
all 8368
imp 8369 89
= 8366 5
imp 8371 89
all 8372
imp 8373 89
imp 123 8374
imp 8370 8375
all 8376
spec 140 8317 1948
spec 8377 7664 8378
spec 8363 7664 8379
= 8310 69
imp 8381 89
all 8382
imp 8383 89
imp 123 8384
imp 333 8385
imp 933 8386
= 8310 163
imp 8388 89
all 8389
imp 8390 89
imp 123 8391
imp 333 8392
imp 2215 8393
all 8394
all 8395
spec 1341 51 1948
spec 8396 1 8397
spec 8395 1 8398
spec 8387 1 8399
mp 914 8400 1948
spec 2079 1 2084
mp 2077 8402 2086
mp 914 8403 1948
mp 337 8401 8404
spec 107 1 1948
mp 107 8405 8406
mp 8299 8380 8407
= 7664 7664
= 432 1
imp 8410 7648
spec 125 7664 1948
spec 8411 7664 8412
refl 7664
law 8414
mp 8409 8413 8415
mp 1287 8408 8416
mp 8299 8357 8417
intro 8418
gen 8419
mp 1348 8294 8420
intro 8421
= 1331 2631
imp 8423 89
all 8424
imp 8425 89
s 3280
+ 8427 1
* 649 127
= 8428 8429
imp 8430 89
all 8431
imp 8432 89
+ 8429 1
= 8434 5
imp 8435 89
all 8436
imp 8437 89
= 8428 5
imp 8439 89
all 8440
imp 8441 89
imp 8438 8442
imp 8433 8443
* 601 142
s 8445
+ 8446 1
= 8447 17
imp 8448 89
all 8449
imp 8450 89
= 8447 5
imp 8452 89
all 8453
imp 8454 89
imp 123 8455
imp 8451 8456
all 8457
s 163
spec 140 8459 1948
spec 8458 2608 8460
spec 8444 70 8461
+ 161 51
+ 8463 1
= 8464 2631
imp 8465 89
all 8466
imp 8467 89
= 1331 8463
imp 8469 89
all 8470
imp 8471 89
+ 3280 51
= 8428 8473
imp 8474 89
all 8475
imp 8476 89
+ 8473 1
= 8478 5
imp 8479 89
all 8480
imp 8481 89
imp 8482 8442
imp 8477 8483
+ 163 51
spec 8458 8485 8460
spec 8484 2608 8486
= 8459 8485
= 1330 1
imp 8489 8442
spec 125 8459 1948
spec 8490 8485 8491
+ 51 3013
= 1 8463
= 8463 1
+ 3013 51
+ 1856 1
+ 1 1856
= 8497 8498
spec 15 3013 1948
spec 8499 51 8500
= 8463 7522
refl 8485
law 8503
subst 8502 163 3013 3326 8504
subst 8495 8496 8493 8501 8505
subst 8494 8485 8493 8506 8504
s 3013
+ 1856 51
= 1 8509
= 8509 1
+ 3013 0
s 8512
+ 1856 0
s 8514
= 8515 208
add0 3013
law 8517
refl 8513
law 8519
subst 8516 8512 3013 8518 8520
addS 3013 0
law 8522
subst 8511 8513 8508 8521 8523
refl 8496
law 8525
subst 8510 8496 8508 8524 8526
= 1330 208
refl 8459
law 8529
subst 8528 163 3013 3326 8530
subst 8489 8508 8496 8527 8531
subst 8489 8496 8493 8501 8532
subst 8489 8493 8485 8507 8533
mp 8488 8492 8534
mp 8472 8487 8535
+ 161 17
+ 8537 1
= 8538 2631
imp 8539 89
all 8540
imp 8541 89
= 8464 8537
imp 8543 89
all 8544
imp 8545 89
+ 3280 127
= 8478 8547
imp 8548 89
all 8549
imp 8550 89
+ 8547 1
= 8552 5
imp 8553 89
all 8554
imp 8555 89
imp 8556 8482
imp 8551 8557
+ 8445 51
+ 8559 1
= 8560 17
imp 8561 89
all 8562
imp 8563 89
= 8560 5
imp 8565 89
all 8566
imp 8567 89
imp 123 8568
imp 8564 8569
all 8570
+ 163 5
spec 140 8485 1948
spec 8571 8572 8573
spec 8558 2608 8574
= 162 161
imp 8576 89
all 8577
imp 8578 89
+ 3280 1
= 8580 3280
imp 8581 89
all 8582
imp 8583 89
+ 3280 5
= 8478 8585
imp 8586 89
all 8587
imp 8588 89
imp 337 8589
imp 8584 8590
+ 8445 1
= 8592 8445
imp 8593 89
all 8594
imp 8595 89
+ 8445 17
+ 8597 1
+ 8445 5
= 8598 8599
imp 8600 89
all 8601
imp 8602 89
imp 123 8603
imp 8596 8604
all 8605
* 608 457
+ 8607 1
= 8608 127
imp 8609 89
all 8610
imp 8611 89
+ 8607 17
+ 8613 1
= 8614 150
imp 8615 89
all 8616
imp 8617 89
imp 123 8618
imp 8612 8619
all 8620
all 8621
spec 159 163 1948
spec 8622 163 8623
spec 8606 51 8624
spec 8591 5 8625
spec 107 163 1948
mp 8579 8626 8627
mp 333 8628 1948
mp 8546 8575 8629
= 8572 2608
= 8537 1
imp 8632 8556
spec 125 8572 1948
spec 8633 2608 8634
+ 5 3013
= 1 2631
= 2631 1
+ 51 127
* 8639 5
+ 51 142
* 8641 17
= 8642 1
+ 255 163
+ 8304 161
= 8645 1
+ 5 163
+ 17 161
= 8648 25
refl 8647
law 8650
subst 8649 163 3013 3326 8651
+ 1 161
= 8645 8653
spec 56 5 1948
refl 8644
law 8656
subst 8654 255 5 8655 8657
subst 8646 8647 8636 8652 8658
* 8641 1
+ 55 1626
= 8660 8661
spec 7488 127 7489
spec 8662 5 8663
subst 8643 8644 8636 8659 8664
= 2631 2912
= 647 1
+ 127 51
spec 5351 51 5352
+ 142 51
= 1 8670
= 8670 1
s 4033
+ 142 0
s 8674
= 8675 208
refl 8673
law 8677
subst 8676 4033 127 4035 8678
addS 127 0
law 8680
subst 8672 8673 391 8679 8681
refl 8668
law 8683
subst 8671 8668 391 8682 8684
subst 8667 8668 8639 8669 8685
refl 2608
law 8687
subst 8666 391 8639 8686 8688
subst 8638 8640 8636 8665 8689
subst 8637 2608 8636 8690 8688
+ 3013 5
spec 8499 5 8500
= 8537 42
refl 8572
law 8695
subst 8694 163 3013 3326 8696
subst 8632 8692 8636 8693 8697
subst 8632 8636 2608 8691 8698
mp 8631 8635 8699
mp 8542 8630 8700
mp 8468 8536 8701
mp 8426 8462 8702
= 2147 142
imp 8704 89
all 8705
imp 8706 89
= 8434 1624
imp 8708 89
all 8709
imp 8710 89
imp 136 8711
imp 8707 8712
= 2243 457
imp 8714 89
all 8715
imp 8716 89
= 7691 1591
imp 8718 89
all 8719
imp 8720 89
imp 123 8721
imp 8717 8722
all 8723
= 4648 127
imp 8725 89
all 8726
imp 8727 89
* 2179 17
+ 8729 1
= 8730 163
imp 8731 89
all 8732
imp 8733 89
imp 123 8734
imp 8728 8735
all 8736
all 8737
spec 172 391 1948
spec 8738 17 8739
spec 8724 5 8740
spec 8713 1 8741
mp 1329 8742 1948
mp 123 8743 1948
mp 8191 8703 8744
intro 8745
intro 8746
intro 8747
gen 8748
gen 8749
gen 8750
gen 8751
mp 1342 8422 8752
intro 8753
= 1283 183
imp 8755 89
all 8756
imp 8757 89
+ 292 1
= 8759 1277
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
imp 8758 8764
imp 8765 89
imp 8766 89
all 8767
imp 8768 89
imp 1324 8769
all 8770
= 1283 0
imp 8772 89
all 8773
imp 8774 89
= 324 1277
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
imp 8775 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
ind 1324
spec 8783 0 1948
mp 1270 8787 1948
intro 8788
mp 8785 8786 8789
= 1283 647
imp 8791 89
all 8792
imp 8793 89
+ 870 1
= 8795 1277
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
imp 8794 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
imp 1372 8805
spec 1320 5 1948
spec 8806 1 8807
mp 1302 8808 1948
mp 1318 1948 8809
intro 8810
gen 8811
mp 1323 1948 8812
intro 8813
dne 8814
intro 8815
gen 8816
mp 8771 8790 8817
mp 1325 8754 8818
intro 8819
= 8122 183
imp 8821 89
all 8822
imp 8823 89
s 6
* 8825 8825
= 8759 8826
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
imp 8824 8831
imp 8832 89
spec 1316 208 1948
* 292 292
= 7 8835
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
imp 8135 8840
imp 8841 89
= 8 7633
imp 8843 89
all 8844
imp 8845 89
= 1277 1
imp 8846 8847
imp 8135 8848
spec 229 8138 1948
spec 8849 6 8850
= 1308 5
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
= 8 391
imp 8857 89
all 8858
imp 8859 89
imp 8856 8860
spec 1273 6 1948
spec 8861 8138 8862
mp 8764 8863 1948
mp 8824 8851 8864
mp 1299 1948 1948
intro 8866
intro 8867
mp 1301 1948 8868
intro 8869
dne 8870
mp 1299 8865 8871
spec 1290 208 1948
subst 8842 8138 6 8872 8873
mp 8833 8834 8874
intro 8875
mp 1318 1948 8876
intro 8877
spec 1316 1 1948
= 25 183
imp 8880 89
all 8881
imp 8882 89
imp 136 7648
imp 1361 8884
= 7868 17
imp 8886 89
all 8887
imp 8888 89
imp 123 7912
imp 8889 8890
all 8891
spec 140 7664 1948
spec 8892 5 8893
spec 8885 6 8894
mp 1295 8895 8283
spec 117 5 1948
mp 8883 8896 8897
mp 8758 1948 8898
mp 8763 8899 1948
intro 8900
mp 8766 8879 8901
intro 8902
mp 1318 1948 8903
intro 8904
mp 8764 8878 8905
intro 8906
dne 8907
intro 8908
gen 8909
gen 8910
mp 1321 8820 8911
intro 8912
spec 107 7664 1948
mp 1287 1948 8914
spec 1281 1 1948
mp 1281 8915 8916
intro 8917
gen 8918
mp 1291 8913 8919
intro 8920
s 7664
+ 1 1
+ 8922 8923
= 8924 8138
spec 1279 8923 1948
+ 5 5
+ 1275 8927
= 8928 1
+ 1 7664
+ 1 8930
+ 51 8931
= 1 1277
* 324 324
* 7434 7434
= 8935 1
+ 324 8930
spec 7438 1 7439
spec 7437 8930 8938
* 1 324
+ 7462 8940
* 51 7434
* 5 7434
+ 8942 8943
= 8944 1
+ 324 8940
+ 7434 8943
= 8947 7435
= 8943 1
+ 52 7664
* 5 51
+ 8951 432
+ 1 432
= 8952 8953
spec 53 1 1948
refl 8950
law 8956
subst 8954 52 1 8955 8957
* 5 324
+ 8951 59
= 8959 8960
spec 74 1 1948
spec 73 51 8962
spec 8961 1 8963
subst 8949 8950 8930 8958 8964
refl 8946
law 8966
subst 8948 8940 8930 8965 8967
+ 1 8943
= 8944 8969
= 8942 1
+ 1263 255
= 8972 1
+ 51 55
+ 51 255
= 8975 324
refl 8974
law 8977
subst 8976 55 1 8347 8978
+ 1 255
= 8972 8980
refl 7463
law 8982
subst 8981 1263 51 7452 8983
subst 8973 8974 324 8979 8984
spec 7464 1 7470
subst 8971 7463 324 8985 8986
refl 8941
law 8988
subst 8970 7462 324 8987 8989
subst 8945 8946 8937 8968 8990
spec 7488 1 7489
spec 7487 324 8992
subst 8936 8941 8937 8991 8993
subst 8936 8937 8932 8939 8994
* 324 208
* 7434 6
= 8997 7485
refl 8996
law 8999
subst 8998 208 324 8354 9000
* 1 6
= 1277 9002
refl 8138
law 9004
subst 9003 208 324 8354 9005
subst 8847 8996 8934 9001 9006
subst 8847 8934 8932 8995 9007
subst 8933 8138 8932 9008 9005
+ 51 7664
+ 9010 8923
+ 51 432
+ 9012 8927
= 9013 1
+ 7664 8923
+ 51 9015
+ 432 8927
+ 51 9017
= 9018 324
= 9017 1
+ 7664 1
+ 1 9021
+ 432 5
+ 5 9023
= 9024 8
= 1283 8953
spec 15 7664 1948
spec 9026 1 9027
refl 9022
law 9029
subst 9025 9021 8930 9028 9030
+ 432 8
+ 5 1283
= 9032 9033
+ 1356 8
+ 5 1357
= 9035 9036
all 9037
spec 34 7664 1948
spec 9038 1 9039
spec 9034 1 9040
subst 9020 9022 8931 9031 9041
refl 9016
law 9043
subst 9019 9015 8931 9042 9044
+ 9012 1
+ 51 1283
= 9046 9047
spec 7438 7664 7439
spec 9048 8923 9049
subst 9014 9016 8932 9045 9050
+ 1 8927
= 8928 9052
= 1275 1
+ 7664 51
spec 9026 51 9027
+ 432 51
= 1 9057
= 9057 1
+ 7664 0
s 9060
+ 432 0
s 9062
= 9063 208
add0 7664
law 9065
refl 9061
law 9067
subst 9064 9060 7664 9066 9068
addS 7664 0
law 9070
subst 9059 9061 8922 9069 9071
refl 9055
law 9073
subst 9058 9055 8922 9072 9074
subst 9054 9055 9010 9056 9075
refl 8924
law 9077
subst 9053 8922 9010 9076 9078
subst 8929 9011 8932 9051 9079
subst 8929 8932 8138 9009 9080
mp 8925 8926 9081
intro 9082
gen 9083
mp 1282 8921 9084
intro 9085
mp 1949 1951 1948
mp 201 1948 9087
intro 9088
dne 9089
intro 9090
gen 9091
gen 9092
mp 1274 9086 9093
intro 9094
+ 1257 0
= 9096 0
spec 1260 0 1948
= 9096 1
+ 0 0
add0 0
law 9101
= 9096 7410
mul0 0
law 9104
refl 9096
law 9106
subst 9103 1257 0 9105 9107
subst 9099 9100 0 9102 9108
mp 9097 9098 9109
intro 9110
mp 1262 1948 9111
= 6991 1263
spec 1265 0 1948
= 6991 1
= 1 1263
refl 1263
law 9117
subst 9116 1263 51 7452 9118
subst 9115 51 1263 9119 6995
mp 9113 9114 9120
intro 9121
mp 1267 9112 9122
intro 9123
mp 1270 9095 9124
intro 9125
imp 2052 89
all 9127
spec 903 17 1948
imp 908 2449
imp 6133 9130
all 9131
spec 1000 127 1948
spec 9132 1 9133
spec 3072 5 9134
imp 2206 2438
imp 3685 9136
spec 1107 127 1948
spec 9137 1 9138
mp 452 9139 1948
mp 2052 9140 1948
mp 2067 9135 9141
= 648 2181
imp 9143 89
all 9144
imp 9145 89
+ 2186 142
= 17 9147
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
imp 9146 9152
imp 9153 89
imp 9154 89
imp 2178 9155
imp 9156 89
imp 9157 89
imp 269 9158
imp 9159 89
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
all 9164
imp 9165 89
imp 2052 908
imp 9166 9167
= 184 4392
imp 9169 89
all 9170
imp 9171 89
imp 9172 308
all 9173
all 9174
s 776
* 9176 5
s 9177
= 648 9178
imp 9179 89
all 9180
imp 9181 89
* 1 9178
+ 9183 142
= 17 9184
imp 9185 89
all 9186
imp 9187 89
imp 9188 89
imp 9182 9189
imp 9190 89
imp 9191 89
imp 9175 9192
imp 9193 89
imp 9194 89
imp 269 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
all 9201
imp 9202 89
imp 2206 908
imp 9203 9204
all 9205
= 184 4604
imp 9207 89
all 9208
imp 9209 89
imp 9210 308
all 9211
all 9212
s 809
* 9214 5
s 9215
= 648 9216
imp 9217 89
all 9218
imp 9219 89
* 1 9216
+ 9221 142
= 17 9222
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
imp 9220 9227
imp 9228 89
imp 9229 89
imp 9213 9230
imp 9231 89
imp 9232 89
imp 269 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
imp 9241 1244
all 9242
all 9243
imp 2427 9244
spec 1249 127 1948
spec 9245 17 9246
mp 147 9247 1948
spec 9206 1 9248
spec 9168 5 9249
mp 2052 9250 1948
mp 1161 9251 1948
mp 376 9142 9252
mp 2409 1948 9253
intro 9254
gen 9255
mp 9128 9129 9256
intro 9257
dne 9258
intro 9259
gen 9260
intro 9261
intro 9262
gen 9263
gen 9264
mp 1256 9126 9265
intro 9266
+ 809 457
= 184 9268
imp 9269 89
all 9270
imp 9271 89
imp 9272 308
all 9273
all 9274
+ 608 127
s 9276
* 9277 5
s 9278
= 648 9279
imp 9280 89
all 9281
imp 9282 89
* 1 9279
+ 9284 142
= 17 9285
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
imp 9283 9290
imp 9291 89
imp 9292 89
imp 9275 9293
imp 9294 89
imp 9295 89
imp 269 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
+ 4392 601
= 184 9305
imp 9306 89
all 9307
imp 9308 89
imp 9309 308
all 9310
all 9311
+ 776 142
s 9313
* 9314 5
s 9315
= 751 9316
imp 9317 89
all 9318
imp 9319 89
* 1 9316
+ 9321 127
= 17 9322
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
imp 9320 9327
imp 9328 89
imp 9329 89
imp 9312 9330
imp 9331 89
imp 9332 89
imp 269 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
imp 9341 2067
+ 4604 601
= 184 9343
imp 9344 89
all 9345
imp 9346 89
imp 9347 308
all 9348
all 9349
+ 809 142
s 9351
* 9352 5
s 9353
= 751 9354
imp 9355 89
all 9356
imp 9357 89
* 1 9354
+ 9359 127
= 17 9360
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
imp 9358 9365
imp 9366 89
imp 9367 89
imp 9350 9368
imp 9369 89
imp 9370 89
imp 269 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
all 9377
imp 9378 89
imp 9379 2438
all 9380
= 2147 2181
imp 9382 89
all 9383
imp 9384 89
+ 2186 457
= 17 9386
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
imp 9385 9391
imp 9392 89
imp 9393 89
imp 2178 9394
imp 9395 89
imp 9396 89
imp 269 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
all 9403
imp 9404 89
= 751 9178
imp 9406 89
all 9407
imp 9408 89
+ 9183 127
= 17 9410
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
imp 9409 9415
imp 9416 89
imp 9417 89
imp 9175 9418
imp 9419 89
imp 9420 89
imp 269 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
v n12
+ 9430 601
= 184 9431
imp 9432 89
all 9433
imp 9434 89
imp 9435 308
all 9436
all 9437
+ 4392 142
s 9439
* 9440 5
s 9441
= 751 9442
imp 9443 89
all 9444
imp 9445 89
* 1 9442
+ 9447 127
= 17 9448
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
imp 9446 9453
imp 9454 89
imp 9455 89
imp 9438 9456
imp 9457 89
imp 9458 89
imp 269 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
all 9465
imp 9466 89
imp 9467 996
all 9468
all 9469
imp 9429 9470
spec 1208 142 1948
spec 9471 17 9472
mp 9405 9473 1948
spec 9381 1 9474
spec 9342 5 9475
imp 600 308
all 9477
all 9478
s 2608
= 2147 9480
imp 9481 89
all 9482
imp 9483 89
* 1 9480
+ 9485 457
= 17 9486
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
imp 9484 9491
imp 9492 89
imp 9493 89
imp 9479 9494
imp 9495 89
imp 9496 89
imp 269 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
= 1 564
refl 143
law 9507
subst 9506 143 127 1948 9508
subst 9505 127 143 9509 1948
mp 9304 9476 9510
mp 350 1948 9511
intro 9512
gen 9513
mp 146 1948 9514
intro 9515
dne 9516
intro 9517
intro 9518
gen 9519
gen 9520
intro 9521
gen 9522
gen 9523
mp 1250 9267 9524
intro 9525
+ 776 859
= 184 9527
imp 9528 89
all 9529
imp 9530 89
imp 9531 308
all 9532
all 9533
+ 601 647
s 9535
* 9536 5
s 9537
= 751 9538
imp 9539 89
all 9540
imp 9541 89
* 1 9538
+ 9543 127
= 17 9544
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
imp 9542 9549
imp 9550 89
imp 9551 89
imp 9534 9552
imp 9553 89
imp 9554 89
imp 269 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
imp 9563 996
all 9564
imp 1205 9565
all 9566
+ 608 0
= 184 9568
imp 9569 89
all 9570
imp 9571 89
imp 9572 308
all 9573
all 9574
+ 457 0
s 9576
* 9577 5
s 9578
= 751 9579
imp 9580 89
all 9581
imp 9582 89
* 1 9579
+ 9584 127
= 17 9585
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
imp 9583 9590
imp 9591 89
imp 9592 89
imp 9575 9593
imp 9594 89
imp 9595 89
imp 269 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
imp 9604 908
all 9605
ind 1205
imp 1736 996
spec 1110 5 1948
spec 9608 1 9609
imp 2052 1736
imp 2171 9611
imp 2206 119
imp 9166 9613
all 9614
spec 1165 17 1948
spec 9615 5 9616
spec 9612 1 9617
mp 1161 9618 1948
= 648 9480
imp 9620 89
all 9621
imp 9622 89
+ 9485 142
= 17 9624
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
imp 9623 9629
imp 9630 89
imp 9631 89
imp 9479 9632
imp 9633 89
imp 9634 89
imp 269 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
+ 17 0
add0 17
law 9645
subst 9643 9644 17 9646 1948
mp 1093 9619 9647
mp 119 9610 9648
intro 9649
gen 9650
mp 9606 9607 9651
+ 809 608
= 184 9653
imp 9654 89
all 9655
imp 9656 89
imp 9657 308
all 9658
all 9659
+ 608 457
s 9661
* 9662 5
s 9663
= 751 9664
imp 9665 89
all 9666
imp 9667 89
* 1 9664
+ 9669 127
= 17 9670
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
imp 9668 9675
imp 9676 89
imp 9677 89
imp 9660 9678
imp 9679 89
imp 9680 89
imp 269 9681
imp 9682 89
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
s 148
* 9690 1
= 5 9691
imp 9692 89
imp 9689 9693
imp 9694 89
imp 9695 89
all 9696
s 1167
= 184 9698
imp 9699 89
all 9700
imp 9701 89
imp 9702 308
all 9703
all 9704
s 1176
* 9706 5
s 9707
= 751 9708
imp 9709 89
all 9710
imp 9711 89
* 1 9708
+ 9713 127
= 17 9714
imp 9715 89
all 9716
imp 9717 89
imp 9718 89
imp 9712 9719
imp 9720 89
imp 9721 89
imp 9705 9722
imp 9723 89
imp 9724 89
imp 269 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
s 9653
= 184 9734
imp 9735 89
all 9736
imp 9737 89
imp 9738 308
all 9739
all 9740
s 9662
* 9742 5
s 9743
= 751 9744
imp 9745 89
all 9746
imp 9747 89
* 1 9744
+ 9749 127
= 17 9750
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
imp 9748 9755
imp 9756 89
imp 9757 89
imp 9741 9758
imp 9759 89
imp 9760 89
imp 269 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
+ 4392 776
= 184 9770
imp 9771 89
all 9772
imp 9773 89
imp 9774 308
all 9775
all 9776
* 9698 5
s 9778
= 751 9779
imp 9780 89
all 9781
imp 9782 89
* 1 9779
+ 9784 127
= 17 9785
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
imp 9783 9790
imp 9791 89
imp 9792 89
imp 9777 9793
imp 9794 89
imp 9795 89
imp 269 9796
imp 9797 89
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
all 9802
imp 9803 89
+ 457 127
s 9805
* 9806 1
= 5 9807
imp 9808 89
imp 9804 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
imp 9769 9814
spec 1103 150 1948
spec 9815 1 9816
+ 127 6
s 150
+ 142 183
= 9820 1
+ 51 5732
= 1 9690
= 9690 1
+ 5732 51
+ 6034 51
= 9826 1
+ 5 8639
+ 17 324
+ 51 25
= 9829 9830
+ 127 8
+ 5 128
= 9832 9833
all 9834
spec 34 5 1948
spec 9835 51 9836
spec 9831 127 9837
+ 5 8668
+ 17 8670
= 9840 25
refl 9839
law 9842
subst 9841 8668 8639 8669 9843
+ 6034 1
+ 17 143
= 9845 9846
= 174 9832
all 9848
spec 23 5 1948
spec 9849 127 9850
spec 9847 51 9851
subst 9827 9839 9828 9844 9852
subst 9827 9828 9822 9838 9853
s 5732
= 1 9826
+ 5732 0
s 9857
+ 6034 0
s 9859
= 9860 208
add0 5732
law 9862
refl 9858
law 9864
subst 9861 9857 5732 9863 9865
addS 5732 0
law 9867
subst 9827 9858 9855 9866 9868
refl 9825
law 9870
subst 9856 9825 9855 9869 9871
= 9690 208
refl 9819
law 9874
subst 9873 150 5732 6059 9875
subst 9824 9855 9825 9872 9876
subst 9824 9825 9822 9854 9877
subst 9823 9819 9822 9878 9875
+ 127 7434
+ 51 17
+ 142 9881
= 9882 1
+ 51 150
+ 51 148
= 9885 324
refl 9884
law 9887
subst 9886 150 5732 6059 9888
+ 142 324
+ 51 143
= 9890 9891
+ 457 8
+ 5 2423
= 9893 9894
all 9895
spec 34 127 1948
spec 9896 51 9897
spec 9892 5 9898
subst 9883 9884 9822 9889 9899
= 9820 143
= 183 1
spec 4161 51 4162
+ 17 51
= 1 9904
= 9904 1
s 9644
= 9907 208
refl 8333
law 9909
subst 9908 5267 5 5269 9910
addS 5 0
law 9912
subst 9906 8333 6 9911 9913
refl 8329
law 9915
subst 9905 8329 6 9914 9916
subst 9902 8329 7434 9903 9917
refl 9818
law 9919
subst 9901 6 7434 9918 9920
subst 9821 9880 9822 9900 9921
subst 9821 9822 9819 9879 9922
subst 9643 9818 9819 9923 1948
mp 9733 9817 9924
subst 1394 5 9691 1948 3242
* 1 9690
* 5 9806
= 9928 1
+ 2912 3323
+ 1 9930
* 9806 5
= 1 9932
= 9932 1
+ 51 6034
* 9935 1
+ 127 457
+ 51 9937
* 9938 5
= 9939 1
* 6034 1
+ 55 9941
* 9937 5
+ 255 9943
= 9944 1
+ 1 9941
+ 5 9943
= 9947 8
= 9943 1
+ 70 1626
+ 163 1591
= 9951 1
+ 2912 1626
+ 3013 1591
+ 3013 1
= 9954 9955
spec 3298 1 3299
refl 9953
law 9958
subst 9956 1626 3323 9957 9959
+ 1 1591
= 9951 9961
refl 9950
law 9963
subst 9962 70 2912 2916 9964
subst 9952 9953 9930 9960 9965
* 9937 1
+ 346 1593
= 9967 9968
* 6115 1
+ 1626 59
= 9970 9971
all 9972
spec 80 17 1948
spec 9973 142 9974
spec 9969 1 9975
subst 9949 9950 9930 9966 9976
refl 9946
law 9978
subst 9948 9941 9930 9977 9979
+ 1 9943
= 9944 9981
refl 9942
law 9983
subst 9982 55 1 8347 9984
subst 9945 9946 9931 9980 9985
* 9938 1
+ 55 9967
= 9987 9988
spec 7488 6034 7489
spec 9989 1 9990
subst 9940 9942 9931 9986 9991
= 9932 64
= 9806 1
+ 9937 51
= 9995 1
+ 17 8641
+ 127 324
+ 51 128
= 9998 9999
+ 142 8
+ 5 143
= 10001 10002
all 10003
spec 34 17 1948
spec 10004 51 10005
spec 10000 142 10006
+ 457 51
+ 127 10008
= 10009 128
spec 5475 51 5476
refl 9840
law 10012
subst 10010 8670 8641 10011 10013
+ 9937 1
+ 127 2423
= 10015 10016
= 6248 10001
all 10018
spec 23 17 1948
spec 10019 142 10020
spec 10017 51 10021
subst 9996 9840 9997 10014 10022
subst 9996 9997 9935 10007 10023
s 6034
= 1 9995
+ 9937 0
s 10027
= 10028 208
add0 6034
law 10030
refl 9860
law 10032
subst 10029 9859 6034 10031 10033
addS 6034 0
law 10035
subst 9996 9860 10025 10034 10036
refl 9826
law 10038
subst 10026 9826 10025 10037 10039
= 9806 208
spec 5475 17 5476
refl 9690
law 10043
subst 10041 148 6034 10042 10044
subst 9994 10025 9826 10040 10045
subst 9994 9826 9935 10024 10046
refl 9691
law 10048
subst 9993 9690 9935 10047 10049
subst 9934 9936 9931 9992 10050
subst 9933 9691 9931 10051 10049
* 1 9935
* 5 9938
= 10054 1
* 1 6034
+ 52 10056
* 5 9937
+ 8951 10058
= 10059 1
+ 1 10056
+ 5 10058
= 10062 8
* 5 128
+ 3013 59
= 10064 10065
spec 73 17 8962
spec 10066 142 10067
refl 10061
law 10069
subst 10063 10056 9930 10068 10070
+ 1 10058
= 10059 10072
refl 10057
law 10074
subst 10073 52 1 8955 10075
subst 10060 10061 9931 10071 10076
spec 8961 6034 8963
subst 10055 10057 9931 10077 10078
= 9928 59
refl 9927
law 10081
subst 10080 9690 9935 10047 10082
subst 9929 10053 9931 10079 10083
subst 9929 9931 9691 10052 10084
= 1593 69
imp 10086 89
all 10087
imp 10088 89
imp 3070 10089
= 2445 69
imp 10091 89
all 10092
imp 10093 89
imp 6133 10094
all 10095
spec 357 127 1948
spec 10096 1 10097
spec 10090 9690 10098
imp 9804 2438
spec 10100 1 1948
mp 9689 10101 1948
mp 2067 10099 10102
subst 2438 9927 9691 10085 10103
subst 2438 9691 5 9926 10104
intro 10105
mp 9692 1948 1948
intro 10107
intro 10108
mp 9694 1948 10109
intro 10110
dne 10111
mp 9692 10106 10112
intro 10113
mp 9689 1948 1948
intro 10115
intro 10116
mp 9694 1948 10117
intro 10118
dne 10119
mp 9689 10114 10120
intro 10121
mp 9695 10122 1948
mp 2409 1948 10123
intro 10124
gen 10125
mp 9697 9925 10126
intro 10127
dne 10128
intro 10129
gen 10130
intro 10131
gen 10132
mp 9567 9652 10133
intro 10134
gen 10135
gen 10136
mp 1209 9526 10137
intro 10138
= 648 2544
imp 10140 89
all 10141
imp 10142 89
+ 2549 142
= 17 10144
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
imp 10143 10149
imp 10150 89
imp 10151 89
imp 2541 10152
imp 10153 89
imp 10154 89
imp 269 10155
imp 10156 89
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 2569 119
imp 10163 10164
all 10165
all 10166
imp 1165 10167
all 10168
= 648 256
imp 10170 89
all 10171
imp 10172 89
+ 261 142
= 17 10174
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
imp 10173 10179
imp 10180 89
imp 10181 89
imp 311 10182
imp 10183 89
imp 10184 89
imp 269 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
all 10191
imp 10192 89
imp 1135 119
imp 10193 10194
all 10195
all 10196
ind 1165
subst 917 1 51 2526 2389
spec 1136 5 1948
mp 10193 10200 1948
subst 1736 51 1 10199 10201
intro 10202
intro 10203
gen 10204
gen 10205
mp 10197 10198 10206
= 17 396
imp 10208 89
imp 2052 10209
imp 10210 89
imp 10211 89
all 10212
= 184 9176
imp 10214 89
all 10215
imp 10216 89
imp 10217 308
all 10218
all 10219
s 859
* 10221 5
s 10222
= 751 10223
imp 10224 89
all 10225
imp 10226 89
* 1 10223
+ 10228 127
= 17 10229
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
imp 10227 10234
imp 10235 89
imp 10236 89
imp 10220 10237
imp 10238 89
imp 10239 89
imp 269 10240
imp 10241 89
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
all 10246
imp 10247 89
= 5 657
imp 10249 89
imp 2206 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
imp 10248 10255
spec 1103 17 1948
spec 10256 5 10257
mp 10163 10258 1948
= 17 657
imp 10260 89
imp 2206 10261
imp 10262 89
imp 10263 89
all 10264
= 648 10223
imp 10266 89
all 10267
imp 10268 89
+ 10228 142
= 17 10270
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
imp 10269 10275
imp 10276 89
imp 10277 89
imp 10220 10278
imp 10279 89
imp 10280 89
imp 269 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
all 10287
imp 10288 89
= 184 9214
imp 10290 89
all 10291
imp 10292 89
imp 10293 308
all 10294
all 10295
s 2179
* 10297 5
s 10298
= 751 10299
imp 10300 89
all 10301
imp 10302 89
* 1 10299
+ 10304 127
= 17 10305
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
imp 10303 10310
imp 10311 89
imp 10312 89
imp 10296 10313
imp 10314 89
imp 10315 89
imp 269 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
* 649 1
= 5 10325
imp 10326 89
imp 9429 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
imp 10324 10332
spec 1103 127 1948
spec 10333 5 10334
mp 10289 10335 1948
= 127 17
= 2649 1
mp 10260 1948 1948
intro 10339
intro 10340
mp 10262 1948 10341
intro 10342
dne 10343
subst 1506 17 657 10344 4879
= 2649 10325
= 2147 9178
imp 10347 89
all 10348
imp 10349 89
+ 9183 457
= 17 10351
imp 10352 89
all 10353
imp 10354 89
imp 10355 89
imp 10350 10356
imp 10357 89
imp 10358 89
imp 9175 10359
imp 10360 89
imp 10361 89
imp 269 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
all 10368
imp 10369 89
imp 9429 1736
imp 10370 10371
= 751 9216
imp 10373 89
all 10374
imp 10375 89
+ 9221 127
= 17 10377
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
imp 10376 10382
imp 10383 89
imp 10384 89
imp 9213 10385
imp 10386 89
imp 10387 89
imp 269 10388
imp 10389 89
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
all 10394
imp 10395 89
imp 10396 119
imp 9241 10397
all 10398
spec 10399 5 1948
spec 10372 1 10400
= 127 654
imp 10402 89
imp 9166 10403
mp 9166 1948 1948
intro 10405
intro 10406
mp 10404 1948 10407
intro 10408
dne 10409
mp 9166 10401 10410
mp 2206 1948 1948
intro 10412
intro 10413
mp 10262 1948 10414
intro 10415
dne 10416
mp 2206 10411 10417
refl 654
law 10419
subst 10346 5 1 10418 10420
subst 10338 657 17 10345 10421
mp 10402 1948 1948
intro 10423
intro 10424
mp 10404 1948 10425
intro 10426
dne 10427
subst 6357 654 17 10422 10428
mp 10337 1948 10429
intro 10430
gen 10431
mp 10265 10336 10432
intro 10433
dne 10434
mp 37 1948 10435
intro 10436
gen 10437
mp 10213 10259 10438
intro 10439
dne 10440
intro 10441
intro 10442
gen 10443
gen 10444
intro 10445
gen 10446
mp 10169 10207 10447
mp 1166 10139 10448
intro 10449
= 648 8305
imp 10451 89
all 10452
imp 10453 89
* 1 8305
+ 10455 142
= 127 10456
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
imp 10454 10461
imp 10462 89
= 7 8305
imp 10464 89
all 10465
imp 10466 89
+ 10455 5
= 127 10468
imp 10469 89
all 10470
imp 10471 89
imp 10472 89
imp 10467 10473
imp 10474 89
imp 10475 4289
imp 10463 10476
= 184 8365
imp 10478 89
all 10479
imp 10480 89
* 1 8365
+ 10482 17
= 142 10483
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
imp 10481 10488
imp 10489 89
= 7 8365
imp 10491 89
all 10492
imp 10493 89
+ 10482 5
= 142 10495
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
imp 10494 10500
imp 10501 89
imp 10502 119
imp 10490 10503
all 10504
= 601 551
imp 10506 89
all 10507
imp 10508 89
imp 10509 89
imp 549 10510
imp 10511 89
= 601 703
imp 10513 89
all 10514
imp 10515 89
imp 10516 89
imp 702 10517
imp 10518 89
imp 10519 119
imp 10512 10520
all 10521
all 10522
all 10523
spec 716 5 1948
spec 10524 1 10525
spec 714 0 10526
spec 10505 17 10527
spec 10477 51 10528
mp 1123 10529 1948
mp 269 10530 1948
intro 10531
mp 1123 1948 1948
intro 10533
intro 10534
mp 1125 1948 10535
intro 10536
dne 10537
mp 1123 10532 10538
intro 10539
mp 311 1948 1948
intro 10541
intro 10542
mp 1125 1948 10543
intro 10544
dne 10545
mp 311 10540 10546
intro 10547
mp 1126 1948 1948
intro 10549
intro 10550
mp 1128 1948 10551
intro 10552
dne 10553
mp 1126 10548 10554
intro 10555
mp 269 1948 1948
intro 10557
intro 10558
mp 1128 1948 10559
intro 10560
dne 10561
mp 269 10556 10562
intro 10563
mp 1129 10564 1948
mp 1931 1948 10565
intro 10566
gen 10567
mp 1131 1948 10568
intro 10569
dne 10570
mp 909 1948 10571
intro 10572
gen 10573
mp 1134 1948 10574
intro 10575
dne 10576
intro 10577
gen 10578
mp 1137 10450 10579
intro 10580
subst 996 5 1 1948 2320
intro 10582
gen 10583
gen 10584
mp 1111 10581 10585
intro 10586
= 17 208
imp 10588 89
all 10589
spec 430 5 1948
mp 333 10591 1948
= 17 58
imp 10593 89
imp 858 10594
imp 10595 89
imp 10596 89
all 10597
= 184 649
imp 10599 89
all 10600
imp 10601 89
imp 10602 308
all 10603
all 10604
* 1307 5
s 10606
= 648 10607
imp 10608 89
all 10609
imp 10610 89
* 1 10607
+ 10612 142
= 17 10613
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
imp 10611 10618
imp 10619 89
imp 10620 89
imp 10605 10621
imp 10622 89
imp 10623 89
imp 269 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
all 10630
imp 10631 89
spec 1103 1 1948
spec 1102 5 10633
subst 9505 17 208 1948 1948
mp 10632 10634 10635
spec 1649 1 1948
subst 1506 17 58 1948 4879
= 1624 64
subst 10639 127 6 1948 3196
subst 6149 58 17 10638 10640
mp 347 10637 10641
intro 10642
intro 10643
mp 10593 1948 1948
intro 10645
intro 10646
mp 10595 1948 10647
intro 10648
dne 10649
mp 10593 10644 10650
intro 10651
mp 858 1948 1948
intro 10653
intro 10654
mp 10595 1948 10655
intro 10656
dne 10657
mp 858 10652 10658
intro 10659
mp 10596 10660 1948
mp 1651 1948 10661
intro 10662
gen 10663
mp 10598 10636 10664
intro 10665
dne 10666
mp 350 1948 10667
intro 10668
gen 10669
mp 10590 10592 10670
intro 10671
dne 10672
intro 10673
intro 10674
gen 10675
gen 10676
mp 1108 10587 10677
intro 10678
imp 10213 89
= 127 657
imp 10681 89
imp 2206 10682
imp 10683 89
imp 10684 89
all 10685
imp 10686 89
s 2649
= 7 10688
imp 10689 89
all 10690
imp 10691 89
* 1 10688
+ 10693 5
= 127 10694
imp 10695 89
all 10696
imp 10697 89
imp 10698 89
imp 10692 10699
imp 10700 89
imp 10701 89
all 10702
= 457 281
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
imp 279 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
all 10713
spec 428 5 1948
spec 10714 1 10715
spec 426 127 10716
= 142 10325
imp 10718 89
imp 9429 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
spec 10722 1 1948
= 142 262
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
imp 260 10730
imp 10731 89
= 601 281
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
imp 279 10737
imp 10738 89
= 601 300
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
imp 298 10744
imp 10745 89
imp 10739 10746
imp 1213 10747
all 10748
all 10749
= 184 1218
imp 10751 89
all 10752
imp 10753 89
+ 1223 17
= 142 10755
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
imp 10754 10760
imp 10761 89
imp 10762 89
imp 10750 10763
imp 10764 89
imp 10765 89
imp 10732 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
spec 2204 17 1948
= 254 8305
imp 10773 89
all 10774
imp 10775 89
+ 10455 51
= 127 10777
imp 10778 89
all 10779
imp 10780 89
imp 10781 89
imp 10776 10782
imp 10783 89
* 292 142
s 10785
= 291 10786
imp 10787 89
all 10788
imp 10789 89
* 1 10786
+ 10791 289
= 457 10792
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
imp 10790 10797
imp 10798 89
imp 833 10799
imp 1063 10800
all 10801
all 10802
imp 10803 10702
imp 10804 89
imp 10805 89
imp 10784 10806
imp 10807 89
spec 10769 5 1948
mp 10784 1948 1948
= 751 9176
imp 10811 89
all 10812
imp 10813 89
= 7 473
imp 10815 89
all 10816
imp 10817 89
* 1 473
+ 10819 5
= 601 10820
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
imp 10818 10825
imp 10826 89
+ 9480 1
* 1307 457
s 10829
= 10828 10830
imp 10831 89
all 10832
imp 10833 89
* 1 10830
+ 10835 2608
= 601 10836
imp 10837 89
all 10838
imp 10839 89
imp 10840 89
imp 10834 10841
imp 10842 89
imp 10827 10843
imp 10814 10844
* 292 601
s 10846
= 291 10847
imp 10848 89
all 10849
imp 10850 89
* 1 10847
+ 10852 289
= 608 10853
imp 10854 89
all 10855
imp 10856 89
imp 10857 89
imp 10851 10858
imp 10859 89
imp 617 10860
imp 10293 10861
all 10862
spec 10863 5 1948
spec 10845 1 10864
= 5968 2179
imp 10866 89
all 10867
imp 10868 89
= 6023 5
imp 10870 89
all 10871
imp 10872 89
imp 10873 2347
imp 4345 10874
spec 7775 601 7776
spec 10875 859 10876
mp 1063 10877 1948
spec 117 601 1948
mp 10869 10878 10879
mp 2538 10865 10880
mp 833 10881 1948
intro 10882
intro 10883
gen 10884
gen 10885
mp 10803 1948 10886
mp 10701 10887 1948
intro 10888
mp 10805 10810 10889
intro 10890
mp 10808 10809 10891
intro 10892
mp 10771 10772 10893
intro 10894
mp 2206 1948 10895
+ 1068 1
* 2542 17
s 10898
= 10897 10899
imp 10900 89
all 10901
imp 10902 89
* 1 10899
+ 10904 1067
= 127 10905
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
imp 10903 10910
imp 10911 89
= 648 10899
imp 10913 89
all 10914
imp 10915 89
+ 10904 142
= 127 10917
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
imp 10916 10922
imp 10923 89
* 10221 127
s 10925
= 2147 10926
imp 10927 89
all 10928
imp 10929 89
* 1 10926
+ 10931 457
= 142 10932
imp 10933 89
all 10934
imp 10935 89
imp 10936 89
imp 10930 10937
imp 10938 89
= 7 10926
imp 10940 89
all 10941
imp 10942 89
+ 10931 5
= 142 10944
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
imp 10943 10949
imp 10950 89
imp 10951 6357
imp 10939 10952
* 10297 142
s 10954
= 184 10955
imp 10956 89
all 10957
imp 10958 89
* 1 10955
+ 10960 17
= 457 10961
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
imp 10959 10966
imp 10967 89
= 7 10955
imp 10969 89
all 10970
imp 10971 89
+ 10960 5
= 457 10973
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
imp 10972 10978
imp 10979 89
imp 10980 119
imp 10968 10981
all 10982
= 184 473
imp 10984 89
all 10985
imp 10986 89
+ 10819 17
= 601 10988
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
imp 10987 10993
imp 10994 89
imp 10827 119
imp 10995 10996
all 10997
all 10998
= 608 551
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
imp 549 11004
imp 11005 89
= 608 703
imp 11007 89
all 11008
imp 11009 89
imp 11010 89
imp 702 11011
imp 11012 89
imp 11013 119
imp 11006 11014
all 11015
all 11016
all 11017
spec 716 17 1948
spec 11018 5 11019
spec 10999 647 11020
spec 10983 127 11021
spec 10953 657 11022
mp 10924 11023 1948
= 2147 649
imp 11025 89
all 11026
imp 11027 89
= 2243 859
imp 11029 89
all 11030
imp 11031 89
* 859 127
s 11033
= 7 11034
imp 11035 89
all 11036
imp 11037 89
* 1 11034
+ 11039 5
= 142 11040
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
imp 11038 11045
imp 11046 89
+ 1218 1
= 11048 10926
imp 11049 89
all 11050
imp 11051 89
+ 10931 1217
= 142 11053
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
imp 11052 11058
imp 11059 89
imp 11047 11060
imp 11032 11061
imp 2538 10800
all 11063
spec 11064 142 1948
spec 11062 1 11065
spec 107 647 1948
mp 11028 11066 11067
mp 10701 11068 1948
mp 10912 11024 11069
mp 10681 10896 11070
intro 11071
mp 10684 10725 11072
intro 11073
mp 10724 1948 11074
intro 11075
gen 11076
mp 10703 10717 11077
intro 11078
dne 11079
intro 11080
mp 1047 1948 1948
intro 11082
intro 11083
mp 1049 1948 11084
intro 11085
dne 11086
mp 1047 11081 11087
intro 11088
mp 866 1948 1948
intro 11090
intro 11091
mp 1049 1948 11092
intro 11093
dne 11094
mp 866 11089 11095
intro 11096
mp 1050 1948 1948
intro 11098
intro 11099
mp 1052 1948 11100
intro 11101
dne 11102
mp 1050 11097 11103
intro 11104
mp 1052 1948 10559
intro 11106
dne 11107
mp 269 11105 11108
intro 11109
mp 1053 11110 1948
mp 10687 1948 11111
intro 11112
gen 11113
mp 1055 1948 11114
intro 11115
dne 11116
mp 10680 1948 11117
intro 11118
gen 11119
mp 1058 1948 11120
intro 11121
dne 11122
intro 11123
gen 11124
gen 11125
mp 1104 10679 11126
intro 11127
mp 1016 1948 1948
intro 11129
intro 11130
mp 1018 1948 11131
intro 11132
dne 11133
mp 910 11134 1948
mp 1008 1948 1948
intro 11136
intro 11137
mp 1010 11135 11138
intro 11139
dne 11140
mp 1007 11141 6595
intro 11142
dne 11143
mp 376 1948 11144
intro 11145
mp 1015 1948 1948
intro 11147
intro 11148
mp 1018 1948 11149
intro 11150
dne 11151
mp 909 11152 1948
subst 917 1 51 11153 2389
subst 505 51 1 11154 2944
mp 376 1948 11155
intro 11156
mp 910 11146 11157
intro 11158
dne 11159
intro 11160
gen 11161
gen 11162
mp 1035 11128 11163
intro 11164
intro 2952
intro 11166
intro 11167
gen 11168
gen 11169
gen 11170
mp 1032 11165 11171
intro 11172
imp 1451 923
spec 1013 5 1948
spec 11174 1 11175
mp 1011 11176 11135
intro 11177
gen 11178
intro 11179
gen 11180
mp 1023 11173 11181
intro 11182
spec 991 1 1948
mp 988 1948 1948
intro 11185
intro 11186
mp 990 11184 11187
intro 11188
dne 11189
mp 7125 1948 1948
intro 11191
intro 11192
mp 7127 1948 11193
intro 11194
dne 11195
mp 7122 1948 1948
intro 11197
intro 11198
mp 7124 11196 11199
intro 11200
dne 11201
spec 7121 1 11202
mp 914 11203 1948
mp 249 11204 1948
mp 505 11205 7187
intro 11206
intro 11207
intro 11208
gen 11209
mp 983 6854 11210
intro 11211
mp 986 11190 11212
intro 11213
mp 1005 1948 1948
intro 11215
intro 11216
mp 1007 1948 11217
intro 11218
dne 11219
mp 1005 11214 11220
intro 11221
mp 1007 1948 6595
intro 11223
dne 11224
mp 376 11222 11225
intro 11226
mp 1010 1948 11138
intro 11228
dne 11229
mp 1008 11227 11230
intro 11231
mp 1010 1948 6856
intro 11233
dne 11234
mp 914 11232 11235
intro 11236
mp 1011 11237 1948
intro 11238
gen 11239
gen 11240
mp 1014 11183 11241
intro 11242
= 3431 17
spec 6224 59 1948
* 457 69
= 11246 1
* 3127 5
= 11248 1
= 11248 64
refl 3175
law 11251
subst 11250 1624 127 1948 11252
subst 11249 346 17 1948 11253
= 1 11248
* 457 70
= 3128 11256
* 3136 1
* 601 59
= 11258 11259
all 11260
spec 86 142 1948
spec 11261 5 11262
spec 11257 1 11263
subst 11255 3175 3431 11264 11252
subst 11247 3175 17 11254 11265
mp 11244 11245 11266
intro 11267
mp 6226 1948 11268
intro 11269
gen 11270
mp 349 1948 11271
intro 11272
dne 11273
mp 2409 1948 11274
intro 11275
gen 11276
mp 349 1948 11277
intro 11278
dne 11279
intro 11280
intro 11281
gen 11282
gen 11283
gen 11284
mp 1001 11243 11285
intro 11286
spec 937 1 1948
spec 936 5 11288
mp 376 11289 1948
mp 914 11290 1948
mp 249 11291 1948
mp 1400 11292 1948
intro 11293
intro 11294
intro 11295
gen 11296
mp 983 7760 11297
intro 11298
intro 11299
mp 987 1948 11300
imp 512 1002
imp 914 11302
spec 11303 1 1948
mp 914 11304 1948
mp 249 11305 1948
mp 376 11306 1948
intro 11307
mp 249 11308 7282
intro 11309
mp 914 11310 7287
intro 11311
mp 970 11312 7295
intro 11313
mp 376 11314 7300
intro 11315
mp 973 11316 1948
mp 89 1948 11317
intro 11318
gen 11319
mp 975 7816 11320
intro 11321
dne 11322
intro 11323
dne 11324
intro 11325
mp 983 1948 1948
intro 11327
intro 11328
mp 985 1948 11329
intro 11330
dne 11331
mp 983 11326 11332
intro 11333
mp 985 1948 6856
intro 11335
dne 11336
mp 914 11334 11337
intro 11338
mp 986 11339 1948
intro 11340
mp 988 11301 11341
intro 11342
gen 11343
mp 992 11287 11344
intro 11345
spec 950 1 1948
mp 914 11347 1948
mp 924 11348 1948
imp 512 89
imp 914 11350
imp 11351 89
imp 11352 89
imp 505 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
spec 11356 1 1948
spec 961 5 7822
mp 376 11360 1948
= 0 5
spec 4839 5 4840
mp 333 11363 2391
mp 11362 11364 3243
intro 11365
mp 959 11361 11366
mp 206 11367 4776
intro 11368
mp 3644 4775 11369
mp 337 6938 11370
mp 6850 11371 6944
mp 914 1948 11372
spec 225 1 1948
spec 224 5 11374
mp 959 6893 11366
mp 219 11375 11376
mp 939 11377 1948
mp 249 11373 11378
intro 11379
mp 970 6593 11380
intro 11381
mp 973 11359 11382
intro 11383
intro 11384
mp 939 1948 1948
intro 11386
intro 11387
mp 941 1948 11388
intro 11389
dne 11390
mp 939 11385 11391
intro 11392
mp 916 1948 1948
intro 11394
intro 11395
mp 941 1948 11396
intro 11397
dne 11398
mp 916 11393 11399
intro 11400
mp 942 1948 1948
intro 11402
intro 11403
mp 944 1948 11404
intro 11405
dne 11406
mp 942 11401 11407
intro 11408
mp 944 1948 6595
intro 11410
dne 11411
mp 376 11409 11412
intro 11413
mp 945 11414 1948
mp 11358 1948 11415
intro 11416
gen 11417
mp 947 11349 11418
intro 11419
dne 11420
intro 11421
intro 11422
gen 11423
mp 979 11346 11424
intro 11425
= 3982 17
imp 11427 89
all 11428
imp 11429 89
= 128 163
imp 11431 89
all 11432
imp 11433 89
= 143 161
imp 11435 89
all 11436
imp 11437 89
= 162 5
imp 11439 89
all 11440
imp 11441 89
imp 11442 721
imp 11438 11443
imp 123 2427
imp 6267 11445
all 11446
spec 140 17 1948
spec 11447 70 11448
spec 11444 5 11449
= 143 1624
imp 11451 89
all 11452
imp 11453 89
imp 337 11454
spec 367 17 1948
spec 11455 1 11456
mp 337 11457 4779
mp 11434 11450 11458
imp 5252 11442
spec 125 70 1948
spec 11460 5 11461
mp 905 11462 1948
mp 11430 11459 11463
intro 11464
= 163 346
subst 11466 1 0 1948 2918
subst 5252 4022 0 4038 11467
subst 1736 70 0 11468 5265
mp 958 1948 11469
intro 11470
mp 207 11465 11471
mp 132 1948 11472
intro 11473
gen 11474
mp 907 1948 11475
intro 11476
dne 11477
intro 11478
intro 11479
gen 11480
gen 11481
mp 967 11426 11482
intro 11483
mp 206 1948 6920
intro 11485
intro 11486
intro 11487
gen 11488
gen 11489
mp 963 11484 11490
intro 11491
spec 49 1 1948
= 1 4241
refl 48
law 11495
subst 11494 48 5 1948 11496
subst 1736 48 0 11493 11497
mp 958 1948 11498
intro 11499
gen 11500
mp 954 1948 11501
intro 11502
dne 11503
intro 11504
gen 11505
mp 957 11492 11506
intro 11507
imp 1394 89
imp 11509 89
imp 916 11510
imp 11511 89
imp 11512 89
imp 505 11513
imp 11514 89
imp 11515 89
all 11516
imp 11517 89
spec 11516 1 1948
mp 939 11394 1948
intro 11520
mp 942 6593 11521
intro 11522
mp 945 11519 11523
intro 11524
mp 11518 1948 11525
intro 11526
dne 11527
intro 11528
intro 11529
gen 11530
mp 920 6854 11531
intro 11532
mp 923 1948 11533
intro 11534
dne 11535
intro 11536
intro 11537
gen 11538
mp 951 11508 11539
intro 11540
imp 1737 924
imp 1933 11542
imp 996 11543
spec 928 5 1948
spec 11544 1 11545
mp 908 11546 1948
= 51 5
spec 6851 5 6852
mp 933 11549 1948
subst 1394 5 51 1948 3242
mp 11548 11550 11551
intro 11552
mp 910 11547 11553
spec 7849 1 7850
mp 201 11555 1948
mp 202 11554 11556
intro 11557
intro 11558
intro 11559
gen 11560
gen 11561
mp 938 11541 11562
intro 11563
mp 920 1948 1948
intro 11565
intro 11566
mp 922 1948 11567
intro 11568
dne 11569
spec 919 5 11570
mp 908 11571 1948
mp 910 11572 1948
mp 119 1948 11573
intro 11574
intro 11575
intro 11576
intro 11577
gen 11578
gen 11579
mp 929 11564 11580
intro 11581
imp 1059 89
all 11583
imp 11584 89
imp 903 11585
all 11586
imp 1135 89
all 11588
imp 11589 89
ind 903
spec 11588 51 1948
mp 323 11592 1948
intro 11593
mp 11590 11591 11594
imp 2569 89
all 11596
imp 11597 89
spec 11596 58 1948
s 8429
+ 11600 1
= 11601 2544
imp 11602 89
all 11603
imp 11604 89
+ 2549 8429
= 17 11606
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
imp 11605 11611
imp 11612 89
imp 11613 89
imp 2541 11614
imp 11615 89
imp 11616 89
imp 269 11617
imp 11618 89
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
imp 1093 11625
spec 899 5 1948
spec 11626 1 11627
mp 858 11628 1948
mp 897 11599 11629
intro 11630
mp 11598 1948 11631
intro 11632
gen 11633
mp 902 1948 11634
intro 11635
dne 11636
intro 11637
gen 11638
mp 11587 11595 11639
mp 904 11582 11640
intro 11641
* 649 142
s 11643
+ 11644 1
= 11645 2544
imp 11646 89
all 11647
imp 11648 89
+ 2549 11643
= 17 11650
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
imp 11649 11655
imp 11656 89
imp 11657 89
imp 2541 11658
imp 11659 89
imp 11660 89
imp 269 11661
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
* 859 457
s 11670
+ 11671 1
= 11672 10223
imp 11673 89
all 11674
imp 11675 89
+ 10228 11670
= 17 11677
imp 11678 89
all 11679
imp 11680 89
imp 11681 89
imp 11676 11682
imp 11683 89
imp 11684 89
imp 10220 11685
imp 11686 89
imp 11687 89
imp 269 11688
imp 11689 89
imp 11690 89
all 11691
imp 11692 89
imp 11693 89
all 11694
imp 11695 89
= 7 470
imp 11697 89
all 11698
imp 11699 89
* 1 470
+ 11701 5
= 601 11702
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
imp 11700 11707
imp 11708 89
imp 11709 288
imp 10217 11710
all 11711
all 11712
imp 11713 89
imp 11684 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
all 11720
imp 617 288
imp 10293 11722
all 11723
all 11724
imp 11725 89
imp 10312 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
= 809 778
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
imp 775 11739
imp 11740 89
imp 11741 288
imp 769 11742
all 11743
all 11744
imp 11745 89
imp 765 11746
imp 11747 89
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
all 11754
all 11755
spec 801 5 1948
spec 11756 1 11757
spec 799 391 11758
spec 11734 8178 11759
* 2179 601
s 11761
+ 11762 1
= 11763 10299
imp 11764 89
all 11765
imp 11766 89
+ 10304 11761
= 17 11768
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
imp 11767 11773
imp 11774 89
imp 11775 89
imp 10296 11776
imp 11777 89
imp 11778 89
imp 269 11779
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
s 4392
= 184 11788
imp 11789 89
all 11790
imp 11791 89
imp 11792 308
all 11793
all 11794
* 9176 608
s 11796
+ 11797 1
s 9176
* 11799 5
s 11800
= 11798 11801
imp 11802 89
all 11803
imp 11804 89
* 1 11801
+ 11806 11796
= 17 11807
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
imp 11805 11812
imp 11813 89
imp 11814 89
imp 11795 11815
imp 11816 89
imp 11817 89
imp 269 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
all 11824
imp 11825 89
= 127 262
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
imp 260 11831
imp 11832 89
= 457 300
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
imp 298 11838
imp 11839 89
imp 10710 11840
imp 10293 11841
all 11842
all 11843
= 127 11768
imp 11845 89
all 11846
imp 11847 89
imp 11848 89
imp 11767 11849
imp 11850 89
imp 11851 89
imp 11844 11852
imp 11853 89
imp 11854 89
imp 11833 11855
imp 11856 89
imp 11857 89
all 11858
imp 11859 89
spec 11824 5 1948
spec 11858 1 1948
= 254 8365
imp 11863 89
all 11864
imp 11865 89
+ 10482 51
= 142 11867
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
imp 11866 11872
imp 11873 89
= 324 859
imp 11875 89
all 11876
imp 11877 89
= 324 2179
imp 11879 89
all 11880
imp 11881 89
* 51 142
s 11883
= 7 11884
imp 11885 89
all 11886
imp 11887 89
* 1 11884
+ 11889 5
= 457 11890
imp 11891 89
all 11892
imp 11893 89
imp 11894 89
imp 11888 11895
imp 11896 89
imp 11897 10475
imp 11882 11898
spec 11712 0 1948
spec 11899 51 11900
spec 328 457 1948
mp 11878 11901 11902
mp 11874 11903 1948
mp 269 1948 11904
= 5 608
imp 11906 89
* 292 457
s 11908
= 291 11909
imp 11910 89
all 11911
imp 11912 89
* 1 11909
+ 11914 289
= 601 11915
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
imp 11913 11920
imp 11921 89
= 8759 9176
imp 11923 89
all 11924
imp 11925 89
= 1308 9214
imp 11927 89
all 11928
imp 11929 89
* 1307 601
s 11931
= 7 11932
imp 11933 89
all 11934
imp 11935 89
* 1 11932
+ 11937 5
= 608 11938
imp 11939 89
all 11940
imp 11941 89
imp 11942 89
imp 11936 11943
imp 11944 89
* 1307 142
s 11946
= 7 11947
imp 11948 89
all 11949
imp 11950 89
* 1 11947
+ 11952 5
= 457 11953
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
imp 11951 11958
imp 11959 89
imp 11945 11960
imp 11930 11961
imp 785 11709
imp 11792 11963
all 11964
spec 11965 6 1948
spec 11962 58 11966
= 1308 6
imp 11968 89
all 11969
imp 11970 89
imp 2347 11971
spec 190 6 1948
spec 11972 608 11973
mp 1213 11974 1948
mp 11926 11967 11975
* 391 601
s 11977
= 7 11978
imp 11979 89
all 11980
imp 11981 89
* 1 11978
+ 11983 5
= 608 11984
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
imp 11982 11989
imp 11990 89
= 10828 11932
imp 11992 89
all 11993
imp 11994 89
+ 11937 2608
= 608 11996
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
imp 11995 12001
imp 12002 89
imp 11991 12003
imp 4371 12004
* 292 608
s 12006
= 291 12007
imp 12008 89
all 12009
imp 12010 89
* 1 12007
+ 12012 289
= 776 12013
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
imp 12011 12018
imp 12019 89
imp 785 12020
imp 9172 12021
all 12022
spec 12023 5 1948
spec 12005 1 12024
mp 1213 12025 1948
all 11965
s 4604
= 184 12028
imp 12029 89
all 12030
imp 12031 89
imp 12032 819
all 12033
all 12034
= 751 9214
imp 12036 89
all 12037
imp 12038 89
imp 710 11991
imp 12039 12040
imp 12035 12041
s 9430
= 184 12043
imp 12044 89
all 12045
imp 12046 89
* 183 809
s 12048
= 7 12049
imp 12050 89
all 12051
imp 12052 89
* 1 12049
+ 12054 5
= 4392 12055
imp 12056 89
all 12057
imp 12058 89
imp 12059 89
imp 12053 12060
imp 12061 89
imp 12062 785
imp 12047 12063
all 12064
all 12065
imp 11709 785
imp 11792 12067
imp 12066 12068
all 12069
* 183 4392
s 12071
= 7 12072
imp 12073 89
all 12074
imp 12075 89
* 1 12072
+ 12077 5
= 4604 12078
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
imp 12076 12083
imp 12084 89
imp 12085 818
imp 600 12086
all 12087
all 12088
imp 617 818
imp 826 12090
imp 12089 12091
all 12092
all 12093
* 183 4604
s 12095
= 7 12096
imp 12097 89
all 12098
imp 12099 89
* 1 12096
+ 12101 5
= 9430 12102
imp 12103 89
all 12104
imp 12105 89
imp 12106 89
imp 12100 12107
imp 12108 89
= 4392 610
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
imp 607 12114
imp 12115 89
imp 12109 12116
imp 600 12117
all 12118
all 12119
= 776 729
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
imp 727 12125
imp 12126 89
imp 12127 12062
imp 826 12128
imp 12120 12129
all 12130
all 12131
all 12132
* 183 9430
s 12134
= 7 12135
imp 12136 89
all 12137
imp 12138 89
v n13
* 1 12135
+ 12141 5
= 12140 12142
imp 12143 89
all 12144
imp 12145 89
imp 12146 89
imp 12139 12147
imp 12148 89
imp 12149 617
imp 600 12150
all 12151
all 12152
imp 833 12085
imp 826 12154
imp 12153 12155
all 12156
all 12157
all 12158
all 12159
v n14
= 12161 811
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
imp 808 12166
imp 12167 89
imp 12168 617
imp 600 12169
all 12170
all 12171
= 9430 610
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
imp 607 12177
imp 12178 89
imp 833 12179
imp 826 12180
imp 12172 12181
all 12182
all 12183
all 12184
all 12185
all 12186
spec 842 457 1948
spec 12187 142 12188
spec 12160 127 12189
spec 12133 17 12190
spec 12094 2179 12191
spec 12070 5 12192
spec 12042 1 12193
mp 12027 12194 1948
mp 10217 12195 1948
mp 288 12196 1948
mp 11709 12026 12197
mp 11922 11976 12198
intro 12199
= 25 776
imp 12201 89
all 12202
imp 12203 89
imp 1737 2347
imp 136 12205
spec 225 5 1948
spec 12206 608 12207
spec 7356 608 7357
mp 10217 12209 1948
mp 12204 12208 12210
mp 11907 12211 1948
mp 1213 12200 12212
mp 307 1948 12213
intro 12214
* 6 17
s 12216
+ 12217 1
* 8825 142
s 12219
= 12218 12220
imp 12221 89
all 12222
imp 12223 89
* 1 12220
+ 12225 12216
= 457 12226
imp 12227 89
all 12228
imp 12229 89
imp 12230 89
imp 12224 12231
imp 12232 89
subst 1394 5 608 1948 3242
+ 9216 1
s 9214
* 12236 142
s 12237
= 12235 12238
imp 12239 89
all 12240
imp 12241 89
* 1 12238
+ 12243 9215
= 457 12244
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
imp 12242 12249
imp 12250 89
* 9176 127
s 12252
= 7 12253
imp 12254 89
all 12255
imp 12256 89
* 1 12253
+ 12258 5
= 142 12259
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
imp 12257 12264
imp 12265 89
= 4648 12253
imp 12267 89
all 12268
imp 12269 89
+ 12258 608
= 142 12271
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
imp 12270 12276
imp 12277 89
+ 9176 1
* 9214 142
s 12280
= 12279 12281
imp 12282 89
all 12283
imp 12284 89
* 1 12281
+ 12286 776
= 457 12287
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
imp 12285 12292
imp 12293 89
= 7 12281
imp 12295 89
all 12296
imp 12297 89
+ 12286 5
= 457 12299
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
imp 12298 12304
imp 12305 89
imp 12306 4681
imp 12294 12307
* 11788 457
s 12309
= 184 12310
imp 12311 89
all 12312
imp 12313 89
* 1 12310
+ 12315 17
= 601 12316
imp 12317 89
all 12318
imp 12319 89
imp 12320 89
imp 12314 12321
imp 12322 89
= 7 12310
imp 12324 89
all 12325
imp 12326 89
+ 12315 5
= 601 12328
imp 12329 89
all 12330
imp 12331 89
imp 12332 89
imp 12327 12333
imp 12334 89
imp 12335 119
imp 12323 12336
all 12337
= 184 11978
imp 12339 89
all 12340
imp 12341 89
+ 11983 17
= 608 12343
imp 12344 89
all 12345
imp 12346 89
imp 12347 89
imp 12342 12348
imp 12349 89
imp 11991 119
imp 12350 12351
all 12352
all 12353
= 776 551
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
imp 549 12359
imp 12360 89
= 776 703
imp 12362 89
all 12363
imp 12364 89
imp 12365 89
imp 702 12366
imp 12367 89
imp 12368 119
imp 12361 12369
all 12370
all 12371
all 12372
spec 716 127 1948
spec 12373 17 12374
spec 12354 608 12375
spec 12338 601 12376
spec 12308 1 12377
* 9176 457
s 12379
= 4648 12380
imp 12381 89
all 12382
imp 12383 89
* 1 12380
+ 12385 608
= 601 12386
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
imp 12384 12391
imp 12392 89
= 12279 9176
imp 12394 89
all 12395
imp 12396 89
+ 9214 1
= 12398 9214
imp 12399 89
all 12400
imp 12401 89
* 9214 601
s 12403
= 7 12404
imp 12405 89
all 12406
imp 12407 89
* 1 12404
+ 12409 5
= 608 12410
imp 12411 89
all 12412
imp 12413 89
imp 12414 89
imp 12408 12415
imp 12416 89
imp 12417 12306
imp 12402 12418
spec 11965 608 1948
spec 12419 601 12420
spec 107 2179 1948
mp 12397 12421 12422
mp 12393 12423 1948
mp 12278 12378 12424
= 184 514
imp 12426 89
all 12427
imp 12428 89
* 1 514
+ 12430 17
= 457 12431
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
imp 12429 12436
imp 12437 89
subst 12438 5 608 1948 1948
mp 12266 12425 12439
subst 12251 601 1 12440 1948
subst 12233 608 5 12234 12441
mp 307 1948 12442
intro 12443
mp 11907 12215 12444
intro 12445
dne 12446
intro 12447
intro 12448
gen 12449
gen 12450
mp 10220 1948 12451
mp 11684 12452 1948
intro 12453
mp 11687 11905 12454
intro 12455
mp 11690 11862 12456
intro 12457
mp 11860 11861 12458
intro 12459
intro 12460
mp 11713 1948 1948
intro 12462
intro 12463
mp 11715 1948 12464
intro 12465
dne 12466
mp 11713 12461 12467
intro 12468
mp 11684 1948 1948
intro 12470
intro 12471
mp 11715 1948 12472
intro 12473
dne 12474
mp 11684 12469 12475
intro 12476
mp 11716 12477 1948
mp 11826 1948 12478
intro 12479
gen 12480
mp 11718 1948 12481
intro 12482
dne 12483
mp 11787 1948 12484
intro 12485
gen 12486
mp 11721 11760 12487
intro 12488
dne 12489
intro 12490
mp 765 1948 1948
intro 12492
intro 12493
mp 848 1948 12494
intro 12495
dne 12496
mp 765 12491 12497
intro 12498
mp 846 1948 1948
intro 12500
intro 12501
mp 848 1948 12502
intro 12503
dne 12504
mp 846 12499 12505
intro 12506
mp 849 1948 1948
intro 12508
intro 12509
mp 851 1948 12510
intro 12511
dne 12512
mp 849 12507 12513
intro 12514
mp 851 1948 10559
intro 12516
dne 12517
mp 269 12515 12518
intro 12519
mp 852 12520 1948
mp 11696 1948 12521
intro 12522
gen 12523
mp 854 1948 12524
intro 12525
dne 12526
mp 11669 1948 12527
intro 12528
gen 12529
mp 857 1948 12530
intro 12531
dne 12532
intro 12533
gen 12534
gen 12535
mp 900 11642 12536
intro 12537
* 391 608
s 12539
= 7 12540
imp 12541 89
all 12542
imp 12543 89
* 1 12540
+ 12545 5
= 776 12546
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
imp 12544 12551
imp 12552 89
imp 12553 89
all 12554
imp 818 89
all 12556
imp 12557 89
= 4392 281
imp 12559 89
all 12560
imp 12561 89
imp 12562 89
imp 279 12563
imp 12564 89
imp 12565 89
all 12566
imp 12567 89
all 12568
spec 428 601 1948
spec 12569 457 12570
spec 12558 5 12571
= 184 12540
imp 12573 89
all 12574
imp 12575 89
+ 12545 17
= 776 12577
imp 12578 89
all 12579
imp 12580 89
imp 12581 89
imp 12576 12582
imp 12583 89
* 647 776
s 12585
= 7 12586
imp 12587 89
all 12588
imp 12589 89
* 1 12586
+ 12591 5
= 809 12592
imp 12593 89
all 12594
imp 12595 89
imp 12596 89
imp 12590 12597
imp 12598 89
* 647 601
s 12600
= 184 12601
imp 12602 89
all 12603
imp 12604 89
* 1 12601
+ 12606 17
= 608 12607
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
imp 12605 12612
imp 12613 89
= 7 12601
imp 12615 89
all 12616
imp 12617 89
+ 12606 5
= 608 12619
imp 12620 89
all 12621
imp 12622 89
imp 12623 89
imp 12618 12624
imp 12625 89
imp 12626 119
imp 12614 12627
* 649 608
s 12629
= 184 12630
imp 12631 89
all 12632
imp 12633 89
* 1 12630
+ 12635 17
= 776 12636
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
imp 12634 12641
imp 12642 89
= 7 12630
imp 12644 89
all 12645
imp 12646 89
+ 12635 5
= 776 12648
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
imp 12647 12653
imp 12654 89
imp 12655 119
imp 12643 12656
all 12657
* 391 776
s 12659
= 184 12660
imp 12661 89
all 12662
imp 12663 89
* 1 12660
+ 12665 17
= 809 12666
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
imp 12664 12671
imp 12672 89
= 7 12660
imp 12674 89
all 12675
imp 12676 89
+ 12665 5
= 809 12678
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
imp 12677 12683
imp 12684 89
imp 12685 119
imp 12673 12686
all 12687
all 12688
= 4392 551
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
imp 549 12694
imp 12695 89
= 4392 703
imp 12697 89
all 12698
imp 12699 89
imp 12700 89
imp 702 12701
imp 12702 89
imp 12703 119
imp 12696 12704
all 12705
all 12706
all 12707
spec 716 457 1948
spec 12708 142 12709
spec 12689 17 12710
spec 12658 1 12711
spec 12628 5 12712
imp 12599 12626
imp 2422 12714
imp 769 12063
all 12716
spec 12717 17 1948
spec 12715 1 12718
mp 2418 12719 1948
mp 12553 12720 1948
mp 10827 12713 12721
mp 10995 12722 1948
subst 12599 1 5 12723 1948
mp 12584 1948 12724
intro 12725
gen 12726
mp 12555 12572 12727
intro 12728
dne 12729
intro 12730
intro 12731
intro 12732
gen 12733
gen 12734
gen 12735
gen 12736
gen 12737
gen 12738
gen 12739
mp 843 12538 12740
intro 12741
imp 456 376
imp 337 12743
all 12744
+ 457 17
+ 12746 1
= 12747 5
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
imp 12745 12752
imp 12753 89
imp 12754 89
imp 337 12755
imp 12756 89
imp 12757 89
all 12758
+ 601 127
+ 12760 1
= 12761 5
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
imp 379 12766
imp 12767 89
imp 12768 89
imp 337 12769
imp 12770 89
imp 12771 89
all 12772
imp 12773 89
spec 389 128 1948
spec 12774 5 12775
imp 818 288
imp 1063 12777
all 12778
all 12779
imp 12780 89
imp 1149 12781
imp 12782 89
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
all 12787
imp 12788 89
imp 785 736
imp 769 12790
all 12791
all 12792
imp 12793 89
all 12794
= 8 457
imp 12796 89
all 12797
imp 12798 89
imp 12799 376
imp 337 12800
all 12801
imp 818 736
imp 1063 12803
all 12804
all 12805
imp 12806 89
all 12807
imp 12808 89
imp 2599 12809
imp 12802 12810
imp 337 12811
= 5968 5
imp 12813 89
all 12814
imp 12815 89
imp 12062 736
imp 600 12817
all 12818
all 12819
imp 12820 89
all 12821
imp 12822 89
imp 12816 12823
imp 379 12824
imp 337 12825
all 12826
= 4604 610
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
imp 607 12832
imp 12833 89
imp 12834 736
imp 600 12835
all 12836
all 12837
imp 12838 89
all 12839
imp 12840 89
imp 10873 12841
imp 379 12842
imp 337 12843
all 12844
all 12845
spec 749 142 1948
spec 12846 127 12847
spec 12827 17 12848
spec 12812 1 12849
mp 337 12850 1948
mp 12745 12851 1948
= 2423 12746
imp 12853 89
all 12854
imp 12855 89
= 2450 12760
imp 12857 89
all 12858
imp 12859 89
imp 12765 2599
imp 12860 12861
= 5968 17
imp 12863 89
all 12864
imp 12865 89
imp 123 12816
imp 12866 12867
all 12868
spec 140 142 1948
spec 12869 6115 12870
spec 12862 1 12871
= 6115 6115
spec 12854 5 1948
refl 6115
law 12875
mp 12873 12874 12876
intro 12877
mp 12856 12872 12878
mp 12751 12879 1948
mp 2427 12852 12880
imp 12062 288
imp 1213 12882
all 12883
all 12884
imp 12885 89
imp 2159 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
= 648 11600
imp 12895 89
all 12896
imp 12897 89
* 1 11600
+ 12899 142
= 5 12900
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
imp 12898 12905
imp 12906 89
= 142 11702
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
imp 11700 12912
imp 12913 89
= 127 11702
imp 12915 89
all 12916
imp 12917 89
imp 12918 89
imp 11700 12919
imp 12920 89
imp 12914 12921
imp 1063 12922
all 12923
all 12924
imp 12925 89
imp 12907 12926
imp 12927 89
imp 12928 89
all 12929
imp 12799 505
imp 337 12931
all 12932
imp 4554 586
imp 337 12934
all 12935
* 859 142
s 12937
= 184 12938
imp 12939 89
all 12940
imp 12941 89
* 1 12938
+ 12943 17
= 5 12944
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
imp 12942 12949
imp 12950 89
= 457 610
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
imp 607 12956
imp 12957 89
imp 12958 624
imp 1213 12959
all 12960
all 12961
imp 12962 89
imp 12951 12963
imp 12964 89
imp 12965 89
all 12966
imp 12967 89
imp 372 12968
imp 12936 12969
imp 582 12970
imp 372 461
imp 337 12972
all 12973
= 5 10988
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
imp 10987 12979
imp 12980 89
= 601 778
imp 12982 89
all 12983
imp 12984 89
imp 12985 89
imp 775 12986
imp 12987 89
= 127 778
imp 12989 89
all 12990
imp 12991 89
imp 12992 89
imp 775 12993
imp 12994 89
imp 12988 12995
imp 600 12996
all 12997
all 12998
imp 12999 89
imp 12981 13000
imp 13001 89
imp 13002 89
all 13003
imp 13004 89
imp 456 13005
imp 12974 13006
imp 452 13007
all 13008
spec 640 1 1948
spec 639 5 13010
spec 13009 127 13011
spec 12971 17 13012
mp 333 13013 1948
mp 12933 13014 1948
= 12761 17
imp 13016 89
all 13017
imp 13018 89
= 128 12760
imp 13020 89
all 13021
imp 13022 89
+ 608 142
= 143 13024
imp 13025 89
all 13026
imp 13027 89
+ 13024 1
= 13029 5
imp 13030 89
all 13031
imp 13032 89
imp 13033 721
imp 13028 13034
spec 11447 12746 11448
spec 13035 5 13036
+ 17 457
= 13038 12746
spec 13021 457 1948
spec 5768 457 5769
mp 13039 13040 13041
intro 13042
mp 13023 13037 13043
mp 13019 13044 1948
mp 132 13015 13045
= 2243 2181
imp 13047 89
all 13048
imp 13049 89
+ 2186 601
= 17 13051
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
imp 13050 13056
imp 13057 89
imp 12085 288
imp 2175 13059
all 13060
all 13061
imp 13062 89
imp 13058 13063
imp 13064 89
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
spec 13069 1 1948
imp 818 12921
imp 1063 13073
all 13074
all 13075
imp 13076 89
imp 12907 13077
imp 13078 89
spec 12889 17 1948
mp 12907 1948 1948
= 457 11984
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
imp 11982 13086
imp 13087 89
= 142 11984
imp 13089 89
all 13090
imp 13091 89
imp 13092 89
imp 11982 13093
imp 13094 89
imp 13088 13095
imp 4345 13096
= 457 778
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
imp 775 13102
imp 13103 89
imp 12988 13104
imp 2175 13105
all 13106
spec 13107 5 1948
spec 13097 1 13108
mp 1063 13109 1948
* 391 809
s 13111
= 7 13112
imp 13113 89
all 13114
imp 13115 89
* 1 13112
+ 13117 5
= 4392 13118
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
imp 13116 13123
imp 13124 89
imp 13125 13088
imp 4345 13126
imp 12085 12988
imp 2175 13128
all 13129
spec 13130 5 1948
spec 13127 1 13131
mp 1063 13132 1948
mp 818 13133 1948
mp 12914 13110 13134
intro 13135
intro 13136
gen 13137
gen 13138
mp 13076 13081 13139
intro 13140
mp 13079 13080 13141
intro 13142
mp 12891 13072 13143
intro 13144
intro 13145
mp 12925 1948 1948
intro 13147
intro 13148
mp 12927 1948 13149
intro 13150
dne 13151
mp 12925 13146 13152
intro 13153
intro 13081
intro 13155
mp 12927 1948 13156
intro 13157
dne 13158
mp 12907 13154 13159
intro 13160
mp 12928 13161 1948
mp 13071 1948 13162
intro 13163
gen 13164
mp 12930 13046 13165
intro 13166
dne 13167
mp 12894 1948 13168
intro 13169
gen 13170
mp 12795 12881 13171
intro 13172
dne 13173
intro 13174
mp 12751 1948 1948
intro 13176
intro 13177
mp 12753 1948 13178
intro 13179
dne 13180
mp 12751 13175 13181
intro 13182
mp 12745 1948 1948
intro 13184
intro 13185
mp 12753 1948 13186
intro 13187
dne 13188
mp 12745 13183 13189
intro 13190
mp 12754 1948 1948
intro 13192
intro 13193
mp 12756 1948 13194
intro 13195
dne 13196
mp 12754 13191 13197
intro 13198
mp 337 1948 1948
intro 13200
intro 13201
mp 12756 1948 13202
intro 13203
dne 13204
mp 337 13199 13205
intro 13206
mp 12757 13207 1948
mp 12789 1948 13208
intro 13209
gen 13210
mp 12759 12776 13211
intro 13212
dne 13213
gen 13214
gen 13215
gen 13216
gen 13217
mp 802 12742 13218
intro 13219
imp 785 12921
imp 1779 13221
all 13222
all 13223
imp 13224 89
all 13225
imp 13226 89
imp 372 13227
all 13228
spec 13228 5 1948
mp 3501 13230 3527
intro 13231
= 184 647
imp 13233 89
all 13234
imp 13235 89
imp 13236 13221
all 13237
all 13238
imp 13239 89
all 13240
imp 13241 89
imp 512 13242
imp 13228 13243
all 13244
= 2 17
imp 13246 89
all 13247
imp 13248 89
imp 273 737
all 13250
all 13251
imp 13252 89
all 13253
imp 13254 89
imp 13249 13255
ind 13228
= 0 281
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
imp 279 13262
imp 13263 89
imp 11709 13264
imp 273 13265
all 13266
all 13267
spec 13253 0 1948
= 751 0
imp 13270 89
all 13271
imp 13272 89
imp 112 2347
imp 13273 13274
spec 7775 0 7776
spec 13275 5 13276
mp 273 13277 1948
spec 112 5 1948
mp 13249 13278 13279
mp 8233 8234 13280
intro 13281
dne 13282
intro 13283
intro 13284
gen 13285
gen 13286
mp 13268 13269 13287
intro 13288
intro 13289
mp 13256 13257 13290
mp 372 1948 1948
imp 818 624
imp 10602 13293
all 13294
all 13295
imp 13296 89
all 13297
imp 13298 89
imp 11991 89
all 13300
imp 785 89
all 13302
imp 13303 89
= 809 281
imp 13305 89
all 13306
imp 13307 89
imp 13308 89
imp 279 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
all 13314
spec 428 457 1948
spec 13315 142 13316
spec 13304 5 13317
imp 12062 12995
imp 863 13319
all 13320
all 13321
imp 13322 89
all 13323
imp 13324 89
* 647 457
s 13326
= 184 13327
imp 13328 89
all 13329
imp 13330 89
* 1 13327
+ 13332 17
= 5 13333
imp 13334 89
all 13335
imp 13336 89
imp 13337 89
imp 13331 13338
imp 13339 89
imp 13104 12995
imp 769 13341
all 13342
all 13343
imp 13344 89
imp 13340 13345
imp 13346 89
imp 13347 89
all 13348
imp 12799 1841
imp 337 13350
all 13351
* 649 601
s 13353
= 184 13354
imp 13355 89
all 13356
imp 13357 89
* 1 13354
+ 13359 17
= 5 13360
imp 13361 89
all 13362
imp 13363 89
imp 13364 89
imp 13358 13365
imp 13366 89
= 601 811
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
imp 808 13372
imp 13373 89
= 127 811
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
imp 808 13379
imp 13380 89
imp 13374 13381
imp 1063 13382
all 13383
all 13384
imp 13385 89
imp 13367 13386
imp 13387 89
imp 13388 89
all 13389
imp 13390 89
imp 12799 13391
imp 13352 13392
imp 3685 13393
imp 372 2020
imp 337 13395
all 13396
= 5 12577
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
imp 12576 13402
imp 13403 89
= 608 12055
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
imp 12053 13409
imp 13410 89
= 127 12055
imp 13412 89
all 13413
imp 13414 89
imp 13415 89
imp 12053 13416
imp 13417 89
imp 13411 13418
imp 600 13419
all 13420
all 13421
imp 13422 89
imp 13404 13423
imp 13424 89
imp 13425 89
all 13426
imp 13427 89
imp 4554 13428
imp 13397 13429
imp 3714 13430
all 13431
= 776 610
imp 13433 89
all 13434
imp 13435 89
imp 13436 89
imp 607 13437
imp 13438 89
imp 13439 624
imp 600 13440
all 13441
all 13442
imp 13443 89
imp 596 13444
imp 13445 89
imp 13446 89
all 13447
imp 13448 89
imp 372 13449
imp 589 13450
imp 582 13451
all 13452
all 13453
spec 640 5 1948
spec 13454 127 13455
spec 13432 17 13456
spec 13394 1 13457
mp 452 13458 1948
= 8 608
imp 13460 89
all 13461
imp 13462 89
imp 13463 1841
imp 337 13464
spec 13465 1 1948
mp 337 13466 1948
= 143 601
imp 13468 89
all 13469
imp 13470 89
imp 2427 123
imp 3599 13472
spec 140 1 1948
spec 139 127 13474
spec 13473 457 13475
mp 456 13476 1948
mp 13471 13477 1948
mp 4554 13467 13478
intro 13479
intro 13480
gen 13481
mp 464 13459 13482
= 5968 142
imp 13484 89
all 13485
imp 13486 89
imp 10873 123
imp 12204 13488
spec 139 601 13474
spec 13489 127 13490
* 647 608
s 13492
= 7 13493
imp 13494 89
all 13495
imp 13496 89
* 1 13493
+ 13498 5
= 776 13499
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
imp 13497 13504
imp 13505 89
= 8 776
imp 13507 89
all 13508
imp 13509 89
imp 13506 13510
= 8 809
imp 13512 89
all 13513
imp 13514 89
imp 818 13515
all 13516
= 8 4392
imp 13518 89
all 13519
imp 13520 89
imp 12565 13521
all 13522
all 13523
spec 645 601 1948
spec 13524 457 13525
spec 13517 17 13526
spec 13511 1 13527
mp 11991 13528 1948
mp 13463 13491 13529
mp 13487 13530 1948
mp 456 13483 13531
imp 12085 13381
imp 2538 13533
all 13534
all 13535
imp 13536 89
all 13537
imp 13538 89
spec 13537 1 1948
= 5 457
imp 13541 89
= 751 608
imp 13543 89
all 13544
imp 13545 89
= 601 12678
imp 13547 89
all 13548
imp 13549 89
imp 13550 89
imp 12677 13551
imp 13552 89
= 142 12678
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
imp 12677 13558
imp 13559 89
imp 13553 13560
imp 13546 13561
= 457 12055
imp 13563 89
all 13564
imp 13565 89
imp 13566 89
imp 12053 13567
imp 13568 89
imp 13411 13569
imp 1213 13570
all 13571
spec 13572 5 1948
spec 13562 1 13573
mp 769 13574 1948
* 391 4392
s 13576
= 7 13577
imp 13578 89
all 13579
imp 13580 89
* 1 13577
+ 13582 5
= 4604 13583
imp 13584 89
all 13585
imp 13586 89
imp 13587 89
imp 13581 13588
imp 13589 89
imp 13590 13553
imp 13546 13591
imp 12109 13411
imp 1213 13593
all 13594
spec 13595 5 1948
spec 13592 1 13596
mp 769 13597 1948
mp 12062 13598 1948
mp 13104 13575 13599
intro 13600
spec 12206 457 12207
spec 7356 457 7357
mp 863 13603 1948
mp 3604 13602 13604
mp 13542 13605 1948
mp 769 13601 13606
mp 12995 1948 13607
intro 13608
* 6 776
s 13610
= 184 13611
imp 13612 89
all 13613
imp 13614 89
* 1 13611
+ 13616 17
= 142 13617
imp 13618 89
all 13619
imp 13620 89
imp 13621 89
imp 13615 13622
imp 13623 89
subst 1394 5 457 1948 3242
* 859 809
s 13626
= 7 13627
imp 13628 89
all 13629
imp 13630 89
* 1 13627
+ 13632 5
= 4392 13633
imp 13634 89
all 13635
imp 13636 89
imp 13637 89
imp 13631 13638
imp 13639 89
* 2179 776
s 13641
= 7 13642
imp 13643 89
all 13644
imp 13645 89
* 1 13642
+ 13647 5
= 142 13648
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
imp 13646 13653
imp 13654 89
= 648 13627
imp 13656 89
all 13657
imp 13658 89
+ 13632 142
= 4392 13660
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
imp 13659 13665
imp 13666 89
* 2179 4392
s 13668
= 2147 13669
imp 13670 89
all 13671
imp 13672 89
* 1 13669
+ 13674 457
= 4604 13675
imp 13676 89
all 13677
imp 13678 89
imp 13679 89
imp 13673 13680
imp 13681 89
= 7 13669
imp 13683 89
all 13684
imp 13685 89
+ 13674 5
= 4604 13687
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
imp 13686 13692
imp 13693 89
imp 13694 6357
imp 13682 13695
* 9176 4604
s 13697
= 184 13698
imp 13699 89
all 13700
imp 13701 89
* 1 13698
+ 13703 17
= 9430 13704
imp 13705 89
all 13706
imp 13707 89
imp 13708 89
imp 13702 13709
imp 13710 89
= 7 13698
imp 13712 89
all 13713
imp 13714 89
+ 13703 5
= 9430 13716
imp 13717 89
all 13718
imp 13719 89
imp 13720 89
imp 13715 13721
imp 13722 89
imp 13723 119
imp 13711 13724
all 13725
* 391 9430
s 13727
= 184 13728
imp 13729 89
all 13730
imp 13731 89
* 1 13728
+ 13733 17
= 12140 13734
imp 13735 89
all 13736
imp 13737 89
imp 13738 89
imp 13732 13739
imp 13740 89
= 7 13728
imp 13742 89
all 13743
imp 13744 89
+ 13733 5
= 12140 13746
imp 13747 89
all 13748
imp 13749 89
imp 13750 89
imp 13745 13751
imp 13752 89
imp 13753 119
imp 13741 13754
all 13755
all 13756
= 12161 551
imp 13758 89
all 13759
imp 13760 89
imp 13761 89
imp 549 13762
imp 13763 89
= 12161 703
imp 13765 89
all 13766
imp 13767 89
imp 13768 89
imp 702 13769
imp 13770 89
imp 13771 119
imp 13764 13772
all 13773
all 13774
all 13775
spec 716 809 1948
spec 13776 776 13777
spec 13757 457 13778
spec 13726 127 13779
spec 13696 1 13780
mp 13667 13781 1948
mp 13640 13782 1948
subst 13655 127 1 13783 1948
intro 13784
* 6 4392
s 13786
= 184 13787
imp 13788 89
all 13789
imp 13790 89
* 1 13787
+ 13792 17
= 4604 13793
imp 13794 89
all 13795
imp 13796 89
imp 13797 89
imp 13791 13798
imp 13799 89
refl 457
law 13801
subst 4128 457 5 13625 13802
subst 13800 5 457 13803 1948
mp 13640 13785 13804
subst 13624 457 5 13625 13805
mp 12995 1948 13806
intro 13807
mp 13542 13609 13808
intro 13809
dne 13810
intro 13811
intro 13812
gen 13813
gen 13814
mp 13322 13540 13815
intro 13816
intro 13817
mp 13344 1948 1948
intro 13819
intro 13820
mp 13346 1948 13821
intro 13822
dne 13823
mp 13344 13818 13824
intro 13825
mp 13340 1948 1948
intro 13827
intro 13828
mp 13346 1948 13829
intro 13830
dne 13831
mp 13340 13826 13832
intro 13833
mp 13347 13834 1948
mp 13539 1948 13835
intro 13836
gen 13837
mp 13349 13532 13838
intro 13839
dne 13840
mp 13325 1948 13841
intro 13842
gen 13843
mp 13301 13318 13844
intro 13845
dne 13846
mp 13299 1948 13847
intro 13848
gen 13849
mp 13226 13292 13850
intro 13851
dne 13852
intro 13853
imp 201 123
imp 8883 13855
spec 139 208 13474
spec 13856 17 13857
spec 117 1 1948
mp 117 13858 13859
mp 512 13860 1948
mp 372 13854 13861
intro 13862
intro 13863
gen 13864
mp 13245 13291 13865
mp 13229 13232 13866
intro 13867
intro 13868
intro 13869
gen 13870
gen 13871
gen 13872
gen 13873
mp 750 13220 13874
intro 13875
+ 559 5
= 13877 457
imp 13878 89
all 13879
imp 13880 89
imp 13881 89
imp 702 13882
imp 13883 89
+ 559 17
= 13885 457
imp 13886 89
all 13887
imp 13888 89
imp 13889 89
imp 549 13890
imp 13891 89
= 751 13327
imp 13893 89
all 13894
imp 13895 89
* 13327 1
+ 13897 127
= 13898 601
imp 13899 89
all 13900
imp 13901 89
imp 13902 89
imp 13896 13903
imp 13904 89
= 7 13327
imp 13906 89
all 13907
imp 13908 89
+ 13897 5
= 13910 601
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
imp 13909 13915
imp 13916 89
imp 13917 1736
imp 13905 13918
* 13354 1
+ 13920 17
= 13921 608
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
imp 13358 13926
imp 13927 89
= 7 13354
imp 13929 89
all 13930
imp 13931 89
+ 13920 5
= 13933 608
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
imp 13932 13938
imp 13939 89
imp 13940 119
imp 13928 13941
all 13942
= 673 776
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
imp 672 13948
imp 13949 89
= 397 776
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
imp 395 13955
imp 13956 89
imp 13957 119
imp 13950 13958
all 13959
all 13960
spec 692 142 1948
spec 13961 274 13962
spec 13943 5 13963
spec 13919 1 13964
+ 13332 5
= 601 13966
imp 13967 89
all 13968
imp 13969 89
imp 13970 89
imp 13909 13971
imp 13972 89
imp 13973 13917
* 603 1
+ 13975 5
= 13976 608
imp 13977 89
all 13978
imp 13979 89
imp 13980 89
imp 607 13981
imp 13982 89
imp 617 13983
all 13984
= 776 281
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
imp 279 13990
imp 13991 89
= 411 776
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
imp 279 13997
imp 13998 89
imp 13992 13999
all 14000
all 14001
spec 697 142 1948
spec 14002 127 14003
spec 13985 17 14004
spec 13974 5 14005
mp 558 14006 1948
mp 13892 13965 14007
spec 13974 1 14005
mp 710 14009 1948
mp 13884 14008 14010
intro 14011
intro 14012
gen 14013
gen 14014
gen 14015
gen 14016
gen 14017
mp 717 13876 14018
intro 14019
mp 279 1948 1948
intro 14021
intro 14022
mp 287 1948 14023
intro 14024
dne 14025
mp 279 1948 14026
mp 285 1948 1948
intro 14028
intro 14029
mp 287 1948 14030
intro 14031
dne 14032
spec 13887 1 1948
* 517 5
+ 14035 17
= 14036 1
subst 2668 142 281 1948 4684
= 14036 42
= 559 550
spec 66 275 1948
spec 14040 1 14041
refl 411
law 14043
subst 14039 410 280 14042 14044
subst 14037 281 142 14038 14045
mp 412 14034 14046
intro 14047
mp 13889 1948 14048
intro 14049
gen 14050
mp 284 14033 14051
intro 14052
dne 14053
mp 415 14027 14054
intro 14055
intro 14056
gen 14057
gen 14058
gen 14059
gen 14060
mp 698 14020 14061
intro 14062
imp 659 89
all 14064
+ 654 17
= 655 14066
= 4670 5767
= 142 127
imp 14068 14069
spec 4676 17 4677
spec 14070 654 14071
+ 2649 142
= 14073 1
= 601 1
+ 10325 127
+ 2649 127
= 14076 14077
= 751 649
imp 14079 89
all 14080
imp 14081 89
= 648 859
imp 14083 89
all 14084
imp 14085 89
+ 1067 127
= 14087 601
+ 10325 142
= 14089 601
imp 14090 219
imp 14088 14091
imp 14086 14092
= 2147 2179
imp 14094 89
all 14095
imp 14096 89
+ 1217 142
= 14098 608
* 859 1
+ 14100 457
= 14101 608
imp 14102 219
imp 14099 14103
imp 14097 14104
all 14105
= 2243 9176
imp 14107 89
all 14108
imp 14109 89
+ 2180 457
= 14111 776
* 2179 1
+ 14113 17
= 14114 776
imp 14115 219
imp 14112 14116
imp 14110 14117
all 14118
all 14119
= 648 9214
imp 14121 89
all 14122
imp 14123 89
+ 9177 127
= 14125 809
* 9176 1
+ 14127 17
= 14128 809
imp 14129 219
imp 14126 14130
imp 14124 14131
all 14132
all 14133
all 14134
all 4603
spec 667 457 1948
spec 14136 142 14137
spec 14135 17 14138
spec 14120 127 14139
spec 14106 1 14140
spec 14093 5 14141
mp 14082 14142 1948
mp 659 14143 1948
mp 656 14144 1948
mp 123 6883 14145
= 2147 859
imp 14147 89
all 14148
imp 14149 89
= 14073 601
= 14076 601
imp 14152 372
imp 14151 14153
imp 14150 14154
= 2243 2179
imp 14156 89
all 14157
imp 14158 89
+ 1217 457
= 14160 608
+ 14100 142
= 14162 608
imp 14163 219
imp 14161 14164
imp 14159 14165
all 14166
= 4648 9176
imp 14168 89
all 14169
imp 14170 89
+ 2180 601
= 14172 776
imp 14173 14116
imp 14171 14174
all 14175
all 14176
spec 14135 127 14138
spec 14177 17 14178
spec 14167 5 14179
spec 14155 1 14180
mp 653 14181 1948
mp 656 14182 1948
mp 659 14183 1948
mp 219 14146 14184
subst 1394 5 1 14185 3242
subst 917 1 5 14186 2389
refl 14066
law 14188
subst 14078 5 1 14187 14189
= 1 14087
refl 658
law 14192
subst 14191 658 457 1948 14193
subst 14075 658 14066 14190 14194
subst 14074 457 14066 14195 1948
mp 14067 14072 14196
mp 10337 1948 14197
intro 14198
gen 14199
mp 14065 1948 14200
intro 14201
dne 14202
mp 37 1948 14203
intro 14204
gen 14205
mp 676 1948 14206
intro 14207
dne 14208
intro 14209
mp 684 1948 1948
intro 14211
intro 14212
mp 686 1948 14213
intro 14214
dne 14215
mp 684 14210 14216
intro 14217
mp 395 1948 1948
intro 14219
intro 14220
mp 686 1948 14221
intro 14222
dne 14223
mp 395 14218 14224
intro 14225
mp 687 14226 1948
intro 14227
mp 677 1948 1948
intro 14229
intro 14230
mp 679 1948 14231
intro 14232
dne 14233
mp 677 14228 14234
intro 14235
intro 6779
intro 14237
mp 679 1948 14238
intro 14239
dne 14240
mp 672 14236 14241
intro 14242
mp 680 14243 1948
intro 14244
intro 14245
gen 14246
gen 14247
gen 14248
gen 14249
mp 693 14063 14250
intro 14251
s 14073
+ 14253 1
= 14254 14073
imp 14255 89
all 14256
imp 14257 89
spec 196 655 1948
+ 14087 1
= 14260 14073
imp 14261 89
all 14262
imp 14263 89
= 14254 14087
imp 14265 89
all 14266
imp 14267 89
+ 11033 457
s 14269
+ 14270 1
+ 7690 142
= 14271 14272
imp 14273 89
all 14274
imp 14275 89
+ 14272 1
= 14277 5
imp 14278 89
all 14279
imp 14280 89
= 14271 5
imp 14282 89
all 14283
imp 14284 89
imp 14281 14285
imp 14276 14286
* 2179 142
+ 14288 601
s 14289
+ 14290 1
= 14291 17
imp 14292 89
all 14293
imp 14294 89
= 14291 5
imp 14296 89
all 14297
imp 14298 89
imp 123 14299
imp 14295 14300
all 14301
s 655
spec 140 14303 1948
spec 14302 658 14304
spec 14287 655 14305
+ 2649 649
+ 14307 1
= 14308 14087
imp 14309 89
all 14310
imp 14311 89
= 14254 14307
imp 14313 89
all 14314
imp 14315 89
+ 11033 859
= 14271 14317
imp 14318 89
all 14319
imp 14320 89
+ 14317 1
= 14322 5
imp 14323 89
all 14324
imp 14325 89
imp 14326 14285
imp 14321 14327
+ 654 647
spec 14302 14329 14304
spec 14328 658 14330
+ 2649 647
+ 14332 1
= 14333 14307
imp 14334 89
all 14335
imp 14336 89
= 14254 14332
imp 14338 89
all 14339
imp 14340 89
+ 11033 649
= 14271 14342
imp 14343 89
all 14344
imp 14345 89
+ 14342 1
= 14347 5
imp 14348 89
all 14349
imp 14350 89
imp 14351 14285
imp 14346 14352
+ 654 391
spec 14302 14354 14304
spec 14353 14329 14355
= 14303 14354
= 14253 1
imp 14358 14285
spec 125 14303 1948
spec 14359 14354 14360
= 1 14332
addS 654 127
law 14363
refl 14354
law 14365
subst 14362 14354 14303 14364 14366
mp 14357 14361 14367
mp 14341 14356 14368
= 7678 2649
imp 14370 89
all 14371
imp 14372 89
+ 11033 1
= 14374 11033
imp 14375 89
all 14376
imp 14377 89
+ 11033 5
= 14347 14379
imp 14380 89
all 14381
imp 14382 89
imp 2240 14383
imp 14378 14384
+ 14288 1
= 14386 14288
imp 14387 89
all 14388
imp 14389 89
+ 14288 17
+ 14391 1
+ 14288 5
= 14392 14393
imp 14394 89
all 14395
imp 14396 89
imp 123 14397
imp 14390 14398
all 14399
+ 12379 1
= 14401 127
imp 14402 89
all 14403
imp 14404 89
+ 12379 17
+ 14406 1
= 14407 150
imp 14408 89
all 14409
imp 14410 89
imp 123 14411
imp 14405 14412
all 14413
all 14414
spec 159 654 1948
spec 14415 654 14416
spec 14400 391 14417
spec 14385 647 14418
spec 107 654 1948
mp 14373 14419 14420
mp 653 14421 1948
mp 14337 14369 14422
mp 14316 14331 14423
+ 1067 1
= 14425 14087
imp 14426 89
all 14427
imp 14428 89
= 14308 1067
imp 14430 89
all 14431
imp 14432 89
= 14322 7690
imp 14434 89
all 14435
imp 14436 89
= 7691 5
imp 14438 89
all 14439
imp 14440 89
imp 14441 14326
imp 14437 14442
+ 14288 2179
+ 14444 1
= 14445 17
imp 14446 89
all 14447
imp 14448 89
= 14445 5
imp 14450 89
all 14451
imp 14452 89
imp 123 14453
imp 14449 14454
all 14455
spec 140 14329 1948
spec 14456 657 14457
spec 14443 658 14458
* 649 183
+ 14460 1
= 14461 1067
imp 14462 89
all 14463
imp 14464 89
= 14308 14460
imp 14466 89
all 14467
imp 14468 89
* 859 391
= 14322 14470
imp 14471 89
all 14472
imp 14473 89
+ 14470 1
= 14475 5
imp 14476 89
all 14477
imp 14478 89
imp 14479 14326
imp 14474 14480
* 647 6
spec 14456 14482 14457
spec 14481 657 14483
= 14329 14482
= 14307 1
imp 14486 14326
spec 125 14329 1948
spec 14487 14482 14488
= 1 14460
mulS 647 5
law 14491
refl 14482
law 14493
subst 14490 14482 14329 14492 14494
mp 14485 14489 14495
mp 14469 14484 14496
= 14475 1217
imp 14498 89
all 14499
imp 14500 89
imp 2347 14501
imp 11032 14502
= 4648 2179
imp 14504 89
all 14505
imp 14506 89
= 8730 2180
imp 14508 89
all 14509
imp 14510 89
imp 123 14511
imp 14507 14512
all 14513
= 12279 127
imp 14515 89
all 14516
imp 14517 89
* 9176 17
+ 14519 1
= 14520 163
imp 14521 89
all 14522
imp 14523 89
imp 123 14524
imp 14518 14525
all 14526
all 14527
spec 172 647 1948
spec 14528 647 14529
spec 14514 6 14530
spec 14503 1 14531
mp 11028 14532 11067
mp 201 14533 1948
mp 14465 14497 14534
mp 14433 14459 14535
= 658 658
spec 14427 17 1948
mp 14537 14538 14193
intro 14539
mp 14429 14536 14540
mp 14312 14424 14541
mp 14268 14306 14542
= 658 655
= 14087 1
imp 14545 14281
spec 125 658 1948
spec 14546 655 14547
= 1 14073
refl 655
law 14550
subst 14549 655 457 1948 14551
subst 14545 457 655 14552 1948
mp 14544 14548 14553
mp 14264 14543 14554
mp 14258 14259 14555
intro 14556
mp 201 14557 9087
intro 14558
dne 14559
intro 14560
intro 14561
intro 14562
gen 14563
gen 14564
gen 14565
gen 14566
gen 14567
gen 14568
mp 668 14252 14569
intro 14570
+ 5 280
= 14572 142
spec 3597 280 1948
* 5 517
+ 17 14575
= 14576 1
spec 4161 280 4162
subst 14577 281 142 14038 14578
mp 14573 14574 14579
intro 14580
mp 3599 1948 14581
intro 14582
gen 14583
mp 284 14033 14584
intro 14585
dne 14586
intro 14587
gen 14588
gen 14589
gen 14590
gen 14591
mp 646 14571 14592
intro 14593
s 4628
* 14595 1
* 13327 17
s 14597
= 14596 14598
imp 14599 89
all 14600
imp 14601 89
imp 1688 14602
all 14603
imp 14604 89
all 14605
imp 219 461
imp 337 14607
all 14608
* 6 601
s 14610
* 14611 1
* 11978 17
s 14613
= 14612 14614
imp 14615 89
all 14616
imp 14617 89
imp 512 14618
all 14619
imp 14620 89
all 14621
imp 14622 89
imp 14609 14623
imp 452 14624
spec 531 17 1948
spec 14625 5 14626
mp 582 14627 1948
mp 589 14628 1948
+ 13332 127
= 5 14630
imp 14631 89
all 14632
imp 14633 89
imp 14634 89
imp 13896 14635
imp 14636 89
imp 785 12995
imp 769 14638
all 14639
all 14640
imp 14641 89
imp 14637 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
s 14035
* 516 457
+ 14649 17
* 14648 14650
+ 457 14651
= 14652 551
imp 14653 89
all 14654
imp 14655 89
imp 14656 89
imp 549 14657
imp 14658 89
* 13354 127
s 14660
* 13353 608
+ 14662 142
* 14661 14663
+ 608 14664
= 14665 610
imp 14666 89
all 14667
imp 14668 89
imp 14669 89
imp 607 14670
imp 14671 89
imp 617 14672
imp 600 14673
all 14674
all 14675
imp 14676 89
imp 14659 14677
imp 14678 89
s 410
* 274 142
+ 14681 5
* 14680 14682
+ 142 14683
spec 14645 14684 1948
= 25 516
imp 14686 89
all 14687
imp 14688 89
spec 7779 274 7780
= 143 516
imp 14691 89
all 14692
imp 14693 89
imp 2427 136
imp 4546 14695
= 143 17
imp 14697 89
all 14698
imp 14699 89
imp 123 721
imp 14700 14701
all 14702
spec 140 5 1948
spec 14703 127 14704
spec 14696 274 14705
mp 3521 14706 1948
+ 11883 1
= 14708 516
imp 14709 89
all 14710
imp 14711 89
= 143 11883
imp 14713 89
all 14714
imp 14715 89
* 51 457
= 2423 14717
imp 14718 89
all 14719
imp 14720 89
+ 14717 1
= 14722 5
imp 14723 89
all 14724
imp 14725 89
imp 14726 2427
imp 14721 14727
spec 2602 8364 2603
spec 14728 274 14729
= 127 8364
spec 6358 8364 6359
= 1 11883
spec 56 127 1948
refl 8364
law 14735
subst 14733 8364 127 14734 14736
mp 14731 14732 14737
mp 14716 14730 14738
= 14722 654
imp 14740 89
all 14741
imp 14742 89
imp 2427 14743
imp 4506 14744
= 324 649
imp 14746 89
all 14747
imp 14748 89
+ 8304 1
= 14750 1067
imp 14751 89
all 14752
imp 14753 89
imp 123 14754
imp 14749 14755
all 14756
= 14750 163
imp 14758 89
all 14759
imp 14760 89
imp 123 14761
imp 582 14762
all 14763
all 14764
spec 172 51 1948
spec 14765 183 14766
spec 14757 127 14767
spec 14745 127 14768
spec 328 17 1948
mp 4502 14769 14770
spec 107 127 1948
mp 8031 14771 14772
mp 14712 14739 14773
mp 14694 14707 14774
mp 14689 14690 14775
mp 549 1948 14776
* 1 14682
+ 14778 142
* 14779 275
+ 14780 5
= 14684 14781
spec 14654 14779 1948
s 559
* 14784 14650
+ 457 14785
* 1 14650
+ 14787 457
* 14788 517
+ 14789 17
= 14786 14790
s 13897
* 13326 601
+ 14793 5
* 14792 14794
+ 601 14795
* 1 14794
+ 14797 601
* 14798 13327
+ 14799 5
= 14796 14800
all 14801
s 13920
* 13353 17
+ 14804 5
* 14803 14805
+ 17 14806
* 1 14805
+ 14808 17
* 14809 13354
+ 14810 5
= 14807 14811
all 14812
all 14813
spec 544 274 1948
spec 14814 142 14815
spec 14802 5 14816
spec 14791 1 14817
mp 14782 14783 14818
intro 14819
mp 14656 14777 14820
intro 14821
mp 14659 1948 14822
= 13975 14664
imp 14824 89
all 14825
imp 14826 89
* 12540 1
= 14828 5
imp 14829 89
all 14830
imp 14831 89
+ 776 5
= 14833 12577
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
imp 12576 14838
imp 14839 89
imp 14832 14840
imp 12584 14841
+ 14793 127
* 14598 14843
= 184 12586
imp 14845 89
all 14846
imp 14847 89
+ 12591 17
= 809 14849
imp 14850 89
all 14851
imp 14852 89
imp 14853 89
imp 14848 14854
imp 14855 89
* 12586 1
= 14857 5
imp 14858 89
all 14859
imp 14860 89
+ 809 5
= 14862 14849
imp 14863 89
all 14864
imp 14865 89
imp 14866 89
imp 14848 14867
imp 14868 89
imp 14861 14869
imp 14856 14870
all 14871
= 184 13112
imp 14873 89
all 14874
imp 14875 89
+ 13117 17
= 4392 14877
imp 14878 89
all 14879
imp 14880 89
imp 14881 89
imp 14876 14882
imp 14883 89
* 13112 1
= 14885 5
imp 14886 89
all 14887
imp 14888 89
+ 4392 5
= 14890 14877
imp 14891 89
all 14892
imp 14893 89
imp 14894 89
imp 14876 14895
imp 14896 89
imp 14889 14897
imp 14884 14898
all 14899
all 14900
= 4604 551
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
imp 549 14906
imp 14907 89
+ 4604 5
= 14909 551
imp 14910 89
all 14911
imp 14912 89
imp 14913 89
imp 549 14914
imp 14915 89
imp 563 14916
imp 14908 14917
all 14918
all 14919
all 14920
spec 577 601 1948
spec 14921 457 14922
spec 14901 5 14923
spec 14872 1 14924
spec 14842 14844 14925
mp 617 14926 1948
= 13975 14661
imp 14928 89
all 14929
imp 14930 89
* 859 608
s 14932
* 14933 142
s 14934
= 14828 14935
imp 14936 89
all 14937
imp 14938 89
* 14935 5
= 14828 14940
imp 14941 89
all 14942
imp 14943 89
imp 14939 14944
= 14857 17
imp 14946 89
all 14947
imp 14948 89
= 14857 69
imp 14950 89
all 14951
imp 14952 89
imp 14949 14953
all 14954
spec 357 14595 1948
spec 14955 14598 14956
spec 14945 14843 14957
* 6 608
s 14959
* 14960 1
= 14961 14935
imp 14962 89
all 14963
imp 14964 89
imp 4089 14965
spec 14966 5 1948
mp 600 14967 1948
mp 14931 14958 14968
mp 14827 14927 14969
intro 14970
intro 14971
gen 14972
gen 14973
mp 14676 14823 14974
intro 14975
mp 14679 14685 14976
intro 14977
mp 14647 1948 14978
intro 14979
gen 14980
mp 14606 14629 14981
intro 14982
dne 14983
intro 14984
intro 14985
intro 14986
gen 14987
gen 14988
gen 14989
gen 14990
mp 641 14594 14991
intro 14992
mp 549 1948 1948
intro 14994
intro 14995
mp 557 1948 14996
intro 14997
dne 14998
mp 549 1948 14999
mp 555 1948 1948
intro 15001
intro 15002
mp 557 1948 15003
intro 15004
dne 15005
+ 601 17
= 15007 14630
imp 15008 89
all 15009
imp 15010 89
= 13897 17
imp 15012 89
all 15013
+ 13359 142
= 9276 15015
imp 15016 89
all 15017
imp 15018 89
* 8 13327
+ 15020 127
= 15007 15021
spec 15017 8 1948
* 18 13354
+ 15024 142
= 5767 15025
* 5 13327
+ 15027 127
= 1 608
refl 601
law 15030
subst 15029 601 15028 1948 15031
* 17 13354
+ 15033 142
+ 15034 1
= 15035 15025
* 13354 5
= 1 15037
refl 13897
law 15039
subst 15038 13897 17 1948 15040
subst 1506 17 13897 15041 4879
+ 15034 15037
= 15043 1
* 1 3056
* 5 3056
* 5 457
+ 15047 127
+ 15046 15048
+ 5 15049
+ 3297 15050
+ 15045 15051
+ 1 15052
= 1 15025
= 15025 1
+ 15046 15047
+ 5 15056
+ 3297 15057
+ 15045 15058
+ 1 15059
+ 15060 127
* 5 3122
* 17 3122
+ 15063 5343
+ 17 15064
+ 5483 15065
+ 15062 15066
+ 5 15067
+ 15068 142
= 15069 1
+ 15059 127
+ 1 15071
+ 15067 142
+ 5 15073
= 15074 8
= 15073 1
+ 15058 127
+ 15045 15077
+ 15066 142
+ 15062 15079
+ 15062 1
= 15080 15081
= 15079 1
+ 15057 127
+ 3297 15084
+ 15065 142
+ 5483 15086
+ 5483 1
= 15087 15088
= 15086 1
+ 15056 127
+ 5 15091
+ 15064 142
+ 17 15093
= 15094 25
+ 15064 1
+ 5343 1
+ 15063 15097
= 15096 15098
* 601 608
* 127 15100
+ 15101 5
+ 15102 1
+ 15101 8
= 15103 15104
all 15105
spec 23 15046 1948
spec 15106 15047 15107
spec 15099 127 15108
refl 15092
law 15110
subst 15095 15091 15049 15109 15111
+ 15065 1
+ 17 15096
= 15113 15114
spec 9849 15056 9850
spec 15115 127 15116
subst 15090 15092 15050 15112 15117
refl 15085
law 15119
subst 15089 15084 15050 15118 15120
+ 15066 1
+ 5483 15113
= 15122 15123
+ 5485 5
+ 15125 1
+ 5485 8
= 15126 15127
all 15128
spec 23 3297 1948
spec 15129 15057 15130
spec 15124 127 15131
subst 15083 15085 15051 15121 15132
refl 15078
law 15134
subst 15082 15077 15051 15133 15135
+ 15067 1
+ 15062 15122
= 15137 15138
* 17 15100
+ 15140 5
+ 15141 1
+ 15140 8
= 15142 15143
all 15144
spec 23 15045 1948
spec 15145 15058 15146
spec 15139 127 15147
subst 15076 15078 15052 15136 15148
refl 15072
law 15150
subst 15075 15071 15052 15149 15151
+ 15068 1
+ 5 15137
= 15153 15154
spec 23 1 1948
spec 22 15059 15156
spec 15155 127 15157
subst 15070 15072 15053 15152 15158
= 15025 4670
= 15024 1
+ 3056 457
+ 51 15162
* 13 15163
+ 3122 601
+ 51 15165
* 6187 15166
= 15167 1
+ 15045 3297
+ 1 15169
+ 15170 15057
+ 15062 5483
+ 5 15172
+ 15173 15065
= 15174 1
+ 15169 15057
+ 1 15176
+ 15172 15065
+ 5 15178
= 15179 8
+ 15172 1
+ 15062 15088
= 15181 15182
spec 15145 3297 15146
spec 15183 15057 15184
refl 15177
law 15186
subst 15180 15176 15059 15185 15187
+ 15173 1
+ 5 15181
= 15189 15190
spec 22 15169 15156
spec 15191 15057 15192
subst 15175 15177 15060 15188 15193
* 1 15163
* 5 15163
+ 15195 15196
* 5 15166
* 17 15166
+ 15198 15199
= 15200 1
+ 15170 15196
+ 15173 15199
= 15203 15189
= 15199 1
* 5 15162
+ 8951 15206
* 17 15165
+ 2828 15208
= 15209 1
+ 5 15206
+ 17 15208
= 15212 25
+ 3122 1
* 17 15214
+ 15063 70
= 15215 15216
* 127 8
+ 163 346
= 15218 15219
all 15220
spec 74 5 1948
spec 15221 3056 15222
spec 15217 457 15223
refl 15211
law 15225
subst 15213 15206 15056 15224 15226
+ 1 15208
= 15209 15228
refl 15207
law 15230
subst 15229 8951 5 7853 15231
subst 15210 15211 15057 15227 15232
* 17 324
+ 2828 70
= 15234 15235
spec 15221 51 15222
spec 15236 15162 15237
subst 15205 15207 15057 15233 15238
refl 15202
law 15240
subst 15204 15196 15057 15239 15241
+ 1 15199
= 15200 15243
= 15198 1
* 1 15162
+ 52 15246
* 5 15165
+ 8951 15248
= 15249 1
+ 1 15246
+ 5 15248
= 15252 8
* 5 15214
+ 15062 59
= 15254 15255
spec 73 3056 8962
spec 15256 457 15257
refl 15251
law 15259
subst 15253 15246 15169 15258 15260
+ 1 15248
= 15249 15262
refl 15247
law 15264
subst 15263 52 1 8955 15265
subst 15250 15251 15170 15261 15266
spec 8961 15162 8963
subst 15245 15247 15170 15267 15268
refl 15197
law 15270
subst 15244 15195 15170 15269 15271
subst 15201 15202 15171 15242 15272
* 6187 1
+ 59 70
= 15274 15275
spec 80 1 1948
spec 79 5 15277
spec 15276 15163 15278
subst 15168 15197 15171 15273 15279
subst 15168 15171 15060 15194 15280
* 13 13327
* 6187 13354
= 15283 15274
= 13354 1
+ 15162 51
+ 15165 51
= 15287 1
+ 51 457
+ 3056 15289
+ 3122 324
+ 51 15214
= 15291 15292
+ 15100 8
+ 15100 1
+ 5 15295
= 15294 15296
all 15297
spec 34 3056 1948
spec 15298 51 15299
spec 15293 457 15300
+ 3056 10008
+ 601 51
+ 3122 15303
= 15304 15214
spec 5839 51 5840
refl 15302
law 15307
subst 15305 10008 15289 15306 15308
+ 15165 1
+ 3122 2450
= 15310 15311
+ 15100 5
+ 15313 1
= 15314 15294
all 15315
spec 23 3056 1948
spec 15316 457 15317
spec 15312 51 15318
subst 15288 15302 15290 15309 15319
subst 15288 15290 15163 15301 15320
s 15162
= 1 15287
+ 15162 0
s 15324
+ 15165 0
s 15326
= 15327 208
add0 15162
law 15329
refl 15325
law 15331
subst 15328 15324 15162 15330 15332
addS 15162 0
law 15334
subst 15288 15325 15322 15333 15335
refl 15286
law 15337
subst 15323 15286 15322 15336 15338
= 13354 208
= 13353 1
* 8641 457
* 15289 601
= 15343 1
+ 457 3056
spec 5839 3056 5840
+ 14717 3056
* 51 601
+ 15348 3122
+ 1 3122
= 15349 15350
spec 56 457 1948
refl 15347
law 15353
subst 15351 14717 457 15352 15354
* 15289 1
+ 55 1593
= 15356 15357
spec 7488 142 7489
spec 15358 457 15359
subst 15344 15347 15345 15355 15360
subst 15344 15345 15162 15346 15361
= 13353 5369
= 649 1
= 1 10008
= 10008 1
= 9577 208
add0 142
law 15368
refl 8675
law 15370
subst 15367 8674 142 15369 15371
addS 142 0
law 15373
subst 15366 8675 647 15372 15374
refl 8670
law 15376
subst 15365 8670 647 15375 15377
subst 15364 8670 8641 10011 15378
refl 13326
law 15380
subst 15363 647 8641 15379 15381
subst 15341 15342 15162 15362 15382
refl 13327
law 15384
subst 15340 13326 15162 15383 15385
subst 15285 15322 15286 15339 15386
subst 15285 15286 15163 15321 15387
refl 15282
law 15389
subst 15284 13327 15163 15388 15390
= 15024 13359
refl 15020
law 15393
subst 15392 8 13 6209 15394
subst 15161 15282 15164 15391 15395
subst 15161 15164 15060 15281 15396
refl 15021
law 15398
subst 15160 15020 15060 15397 15399
subst 15055 15061 15053 15159 15400
subst 15054 15021 15053 15401 15399
+ 15050 15170
+ 5343 142
+ 15063 15404
+ 17 15405
+ 15406 15173
= 15407 1
+ 3297 15049
+ 15045 15409
+ 1 15410
+ 5 15411
+ 5483 15405
+ 15062 15413
+ 5 15414
+ 17 15415
= 15416 1
+ 5 15410
+ 1 15418
+ 17 15414
+ 5 15420
= 15421 8
= 15420 1
+ 5 15409
+ 15045 15424
+ 17 15413
+ 15062 15426
= 15427 15081
+ 17 15088
+ 5483 25
= 15429 15430
spec 9835 3297 9836
spec 15431 15049 15432
refl 15425
law 15434
subst 15428 15424 15051 15433 15435
+ 17 15081
+ 15062 25
= 15437 15438
spec 9835 15045 9836
spec 15439 15409 15440
subst 15423 15425 15052 15436 15441
refl 15419
law 15443
subst 15422 15418 15052 15442 15444
spec 9835 1 9836
spec 32 15410 15446
subst 15417 15419 15053 15445 15447
+ 15049 15170
+ 5 15449
+ 15405 15173
+ 17 15451
= 15452 25
= 15451 1
+ 3297 15048
+ 15045 15455
+ 1 15456
+ 15046 15457
+ 5483 15404
+ 15062 15459
+ 5 15460
+ 15063 15461
= 15462 1
+ 15046 15456
+ 1 15464
+ 15063 15460
+ 5 15466
= 15467 8
= 15466 1
+ 15046 15455
+ 15045 15470
+ 15063 15459
+ 15062 15472
= 15473 15081
+ 15063 15088
+ 15063 1
+ 5483 15476
= 15475 15477
+ 15101 1
+ 5 15479
= 15104 15480
all 15481
spec 34 15046 1948
spec 15482 3297 15483
spec 15478 15048 15484
refl 15471
law 15486
subst 15474 15470 15409 15485 15487
+ 15063 15081
+ 15062 15476
= 15489 15490
spec 15482 15045 15483
spec 15491 15455 15492
subst 15469 15471 15410 15488 15493
refl 15465
law 15495
subst 15468 15464 15410 15494 15496
+ 15063 8
+ 5 15476
= 15498 15499
spec 15482 1 15483
spec 15500 15456 15501
subst 15463 15465 15411 15497 15502
+ 15048 15170
+ 15046 15504
+ 15404 15173
+ 15063 15506
= 15507 15476
= 15506 1
+ 3297 127
+ 15045 15510
+ 1 15511
+ 15047 15512
+ 5483 142
+ 15062 15514
+ 5 15515
+ 5343 15516
= 15517 1
+ 15047 15511
+ 1 15519
+ 5343 15515
+ 5 15521
= 15522 8
= 15521 1
+ 15047 15510
+ 15045 15525
+ 5343 15514
+ 15062 15527
= 15528 15081
+ 5343 15088
+ 5483 15097
= 15530 15531
+ 5412 8
+ 5412 1
+ 5 15534
= 15533 15535
all 15536
spec 34 15047 1948
spec 15537 3297 15538
spec 15532 127 15539
refl 15526
law 15541
subst 15529 15525 15455 15540 15542
+ 5343 15081
+ 15062 15097
= 15544 15545
spec 15537 15045 15538
spec 15546 15510 15547
subst 15524 15526 15456 15543 15548
refl 15520
law 15550
subst 15523 15519 15456 15549 15551
+ 5343 8
+ 5 15097
= 15553 15554
spec 15537 1 15538
spec 15555 15511 15556
subst 15518 15520 15457 15552 15557
+ 127 15170
+ 15047 15559
+ 142 15173
+ 5343 15561
= 15562 15097
= 15561 1
+ 127 15169
+ 1 15565
+ 142 15172
+ 5 15567
= 15568 8
= 15567 1
+ 127 3297
+ 15045 15571
+ 142 5483
+ 15062 15573
= 15574 15081
spec 5351 3297 5352
refl 15572
law 15577
subst 15575 15571 15510 15576 15578
+ 142 15081
+ 15062 143
= 15580 15581
spec 9896 15045 9897
spec 15582 3297 15583
subst 15570 15572 15511 15579 15584
refl 15566
law 15586
subst 15569 15565 15511 15585 15587
spec 9896 1 9897
spec 10003 15169 15589
subst 15564 15566 15512 15588 15590
refl 15560
law 15592
subst 15563 15559 15512 15591 15593
+ 15404 1
+ 5343 143
= 15595 15596
+ 5412 5
+ 15598 1
= 15599 15533
all 15600
spec 23 15047 1948
spec 15601 127 15602
spec 15597 15170 15603
subst 15509 15560 15513 15594 15604
subst 15509 15513 15457 15558 15605
refl 15505
law 15607
subst 15508 15504 15457 15606 15608
+ 15405 1
+ 15063 15595
= 15610 15611
spec 15106 15048 15107
spec 15612 15170 15613
subst 15454 15505 15458 15609 15614
subst 15454 15458 15411 15503 15615
refl 15450
law 15617
subst 15453 15449 15411 15616 15618
+ 15406 1
+ 17 15610
= 15620 15621
spec 9849 15049 9850
spec 15622 15170 15623
subst 15408 15450 15412 15619 15624
subst 15408 15412 15053 15448 15625
+ 15050 13897
+ 15406 15037
= 15628 15620
= 15037 1
* 15163 1
* 15166 5
= 15632 1
* 15162 1
+ 55 15634
* 15165 5
+ 255 15636
= 15637 1
+ 1 15634
+ 5 15636
= 15640 8
= 15636 1
+ 3350 1593
* 3122 5
+ 15644 3136
= 15645 1
+ 15045 1593
+ 15062 3136
= 15648 15081
= 2445 5369
spec 66 457 1948
spec 15650 1 15651
refl 15647
law 15653
subst 15649 1593 3297 15652 15654
= 15645 6508
= 15644 1
* 142 3297
* 457 5483
= 15659 1
* 3323 457
* 15047 1
* 5 1593
= 15662 15663
spec 85 142 3420
spec 15664 457 15665
* 1626 457
* 1591 601
= 15668 5369
refl 15667
law 15670
subst 15669 1626 3323 9957 15671
= 1 15668
spec 11261 1 11262
spec 3335 457 15674
subst 15673 15667 15658 15675 15671
subst 15660 15667 15661 15672 15676
subst 15660 15661 15045 15666 15677
* 457 3136
= 15679 1593
refl 3351
law 15681
subst 15680 1593 3297 15652 15682
* 3122 1
* 457 2445
= 15684 15685
spec 11261 457 11262
spec 15686 1 15687
subst 15657 3351 15658 15683 15688
subst 15657 15658 15045 15678 15689
refl 15643
law 15691
subst 15656 3350 15045 15690 15692
subst 15646 15647 15169 15655 15693
* 15165 1
+ 15684 2445
= 15695 15696
* 15313 1
* 15100 1
+ 15699 59
= 15698 15700
all 15701
spec 80 3056 1948
spec 15702 457 15703
spec 15697 1 15704
subst 15642 15643 15169 15694 15705
refl 15639
law 15707
subst 15641 15634 15169 15706 15708
+ 1 15636
= 15637 15710
refl 15635
law 15712
subst 15711 55 1 8347 15713
subst 15638 15639 15170 15709 15714
* 15166 1
+ 55 15695
= 15716 15717
spec 7488 15162 7489
spec 15718 1 15719
subst 15633 15635 15170 15715 15720
= 15037 64
subst 15722 13327 15163 15388 15040
subst 15630 15631 15170 15721 15723
refl 15627
law 15725
subst 15629 13897 15170 15724 15726
+ 1 15037
= 15043 15728
= 15034 1
= 15034 4670
= 15033 1
= 15033 70
refl 15027
law 15734
subst 15733 13327 15163 15388 15735
subst 15732 15196 15057 15239 15736
refl 15028
law 15738
subst 15731 15027 15057 15737 15739
subst 15730 15084 15050 15118 15740
+ 15028 13897
refl 15742
law 15743
subst 15729 15028 15050 15741 15744
subst 15044 15627 15403 15727 15745
subst 15044 15403 15053 15626 15746
subst 15044 15053 15021 15402 15747
subst 15036 13897 17 15042 15748
subst 15026 15028 601 15032 15749
mp 15022 15023 15750
intro 15751
mp 15019 1948 15752
intro 15753
gen 15754
mp 15014 1948 15755
intro 15756
dne 15757
mp 15011 1948 15758
intro 15759
gen 15760
mp 554 15006 15761
intro 15762
dne 15763
mp 568 15000 15764
intro 15765
intro 15766
intro 15767
gen 15768
gen 15769
gen 15770
gen 15771
gen 15772
mp 578 14993 15773
intro 15774
* 752 1721
+ 127 15776
= 15777 1
* 1 3013
* 17 7867
* 1 15780
+ 17 1861
+ 5 15782
+ 15781 15783
+ 3403 15784
+ 15779 15785
+ 64 15786
* 5 1721
+ 15788 127
* 15789 647
+ 15790 17
= 1 15791
= 15791 1
+ 15781 15782
+ 3403 15794
+ 15779 15795
+ 64 15796
+ 15797 5
* 5 1856
* 127 7915
* 5 15800
+ 127 2764
+ 15801 15802
+ 3302 15803
+ 15799 15804
+ 2796 15805
+ 15806 17
= 15807 1
+ 15796 5
+ 64 15809
+ 15805 17
+ 2796 15811
+ 2796 1
= 15812 15813
= 15811 1
+ 15795 5
+ 15779 15816
+ 15804 17
+ 15799 15818
+ 15799 1
= 15819 15820
= 15818 1
+ 15794 5
+ 3403 15823
+ 15803 17
+ 3302 15825
+ 3302 1
= 15826 15827
= 15825 1
+ 15782 5
+ 15781 15830
+ 15802 17
+ 15801 15832
+ 15801 1
= 15833 15834
= 15832 1
+ 5 1861
+ 17 15837
+ 127 25
+ 17 128
= 15839 15840
spec 10004 5 10005
spec 15841 1861 15842
+ 1861 5
+ 17 15844
+ 2764 17
+ 127 15846
= 15847 128
+ 2764 1
+ 1 2764
= 15849 15850
spec 15 1861 1948
spec 15851 5 15852
refl 15845
law 15854
subst 15848 15844 15837 15853 15855
+ 15802 1
+ 127 15849
= 15857 15858
spec 10019 1861 10020
spec 15859 5 15860
subst 15836 15845 15838 15856 15861
subst 15836 15838 15783 15843 15862
refl 15831
law 15864
subst 15835 15830 15783 15863 15865
+ 15803 1
+ 15801 15857
= 15867 15868
* 142 8012
* 17 15870
+ 15871 5
+ 15872 1
+ 15871 8
= 15873 15874
all 15875
spec 23 15781 1948
spec 15876 15782 15877
spec 15869 5 15878
subst 15829 15831 15784 15866 15879
refl 15824
law 15881
subst 15828 15823 15784 15880 15882
+ 15804 1
+ 3302 15867
= 15884 15885
* 17 3056
+ 15887 5
+ 15888 1
+ 15887 8
= 15889 15890
all 15891
spec 23 3403 1948
spec 15892 15794 15893
spec 15886 5 15894
subst 15822 15824 15785 15883 15895
refl 15817
law 15897
subst 15821 15816 15785 15896 15898
+ 15805 1
+ 15799 15884
= 15900 15901
* 17 2971
+ 15903 5
+ 15904 1
+ 15903 8
= 15905 15906
all 15907
spec 23 15779 1948
spec 15908 15795 15909
spec 15902 5 15910
subst 15815 15817 15786 15899 15911
refl 15810
law 15913
subst 15814 15809 15786 15912 15914
+ 15806 1
+ 2796 15900
= 15916 15917
+ 15844 1
+ 1861 8
= 15919 15920
all 15921
spec 23 64 1948
spec 15922 15796 15923
spec 15918 5 15924
subst 15808 15810 15787 15915 15925
= 15791 42
= 15790 1
+ 3403 17
+ 64 15929
* 15930 8639
+ 3302 127
+ 2796 15932
* 15933 8641
= 15934 1
+ 64 15779
+ 15936 15795
+ 2796 15799
+ 15938 1
+ 2796 15820
= 15939 15940
spec 15922 15779 15923
spec 15941 15795 15942
* 64 8639
* 15929 8639
+ 15944 15945
* 2796 8641
* 15932 8641
+ 15947 15948
= 15949 1
+ 15936 15945
+ 15938 15948
= 15952 15939
= 15948 1
+ 3403 15781
+ 15955 15782
+ 3302 15801
+ 15957 1
+ 3302 15834
= 15958 15959
spec 15892 15781 15893
spec 15960 15782 15961
* 3403 8639
* 17 8639
+ 15963 15964
* 3302 8641
* 127 8641
+ 15966 15967
= 15968 1
+ 15955 15964
+ 15957 15967
= 15971 15958
= 15967 1
+ 2828 1861
* 127 51
+ 15975 2764
= 15976 15850
refl 15974
law 15978
subst 15977 2828 17 2829 15979
* 127 324
+ 15975 346
= 15981 15982
* 142 8
+ 1624 1626
= 15984 15985
all 15986
spec 74 17 1948
spec 15987 51 15988
spec 15983 127 15989
subst 15973 15974 15782 15980 15990
refl 15970
law 15992
subst 15972 15964 15782 15991 15993
+ 1 15967
= 15968 15995
= 15966 1
* 3403 51
* 3403 127
+ 15998 15999
* 3302 51
* 3302 142
+ 16001 16002
= 16003 1
+ 3403 15999
+ 3302 16002
= 16006 15827
= 16002 1
* 1861 127
* 1 16009
* 2764 142
* 5 16011
= 16012 59
spec 3472 127 3473
refl 16010
law 16015
subst 16013 16009 15780 16014 16016
* 3302 1
* 5 3470
= 16018 16019
spec 85 1861 3420
spec 16020 127 16021
subst 16008 16010 15781 16017 16022
refl 16005
law 16024
subst 16007 15999 15781 16023 16025
+ 1 16002
= 16003 16027
spec 53 3403 1948
refl 16000
law 16030
subst 16028 15998 3403 16029 16031
subst 16004 16005 15955 16026 16032
* 3302 324
+ 16001 16018
= 16034 16035
* 15887 8
* 15887 5
* 15887 1
+ 16038 16039
= 16037 16040
all 16041
spec 74 3403 1948
spec 16042 51 16043
spec 16036 127 16044
subst 15997 16000 15955 16033 16045
refl 15965
law 16047
subst 15996 15963 15955 16046 16048
subst 15969 15970 15956 15994 16049
* 15932 1
+ 16018 346
= 16051 16052
* 15888 1
+ 16039 59
= 16054 16055
all 16056
spec 80 3403 1948
spec 16057 17 16058
spec 16053 8639 16059
subst 15954 15965 15956 16050 16060
subst 15954 15956 15795 15962 16061
refl 15951
law 16063
subst 15953 15945 15795 16062 16064
+ 1 15948
= 15949 16066
= 15947 1
* 64 51
* 64 127
+ 16069 16070
* 2796 51
* 2796 142
+ 16072 16073
= 16074 1
+ 64 16070
+ 2796 16073
= 16077 15813
* 2796 1
* 5 70
= 16079 16080
spec 85 5 3420
spec 16081 127 16082
refl 16076
law 16084
subst 16078 16070 15779 16083 16085
+ 1 16073
= 16074 16087
spec 53 64 1948
refl 16071
law 16090
subst 16088 16069 64 16089 16091
subst 16075 16076 15936 16086 16092
* 2796 324
+ 16072 16079
= 16094 16095
* 1861 8
* 1861 5
+ 16098 3442
= 16097 16099
all 16100
spec 74 64 1948
spec 16101 51 16102
spec 16096 127 16103
subst 16068 16071 15936 16093 16104
refl 15946
law 16106
subst 16067 15944 15936 16105 16107
subst 15950 15951 15937 16065 16108
* 15933 1
+ 16079 16051
= 16110 16111
* 15844 1
+ 3442 59
= 16113 16114
all 16115
spec 80 64 1948
spec 16116 15929 16117
spec 16112 8639 16118
subst 15935 15946 15937 16109 16119
subst 15935 15937 15797 15943 16120
* 15930 391
* 15933 647
= 16123 16110
refl 16122
law 16125
subst 16124 391 8639 8686 16126
* 1 647
= 15790 16128
= 15789 1
+ 64 3403
+ 16131 17
+ 2796 3302
+ 16133 1
+ 2796 15827
= 16134 16135
spec 15922 3403 15923
spec 16136 17 16137
= 15789 5767
= 15788 1
* 1 15837
* 5 25
+ 2796 59
= 16142 16143
spec 73 5 8962
spec 16144 1861 16145
= 15788 59
= 1721 1
= 1721 42
refl 534
law 16150
subst 16149 441 1861 3412 16151
subst 16148 15844 15837 15853 16152
refl 537
law 16154
subst 16147 534 15837 16153 16155
subst 16140 16141 16131 16146 16156
refl 538
law 16158
subst 16139 537 16131 16157 16159
subst 16130 16132 15930 16138 16160
refl 539
law 16162
subst 16129 538 15930 16161 16163
subst 15928 16122 15931 16127 16164
subst 15928 15931 15797 16121 16165
refl 540
law 16167
subst 15927 539 15797 16166 16168
subst 15793 15798 15787 15926 16169
subst 15792 540 15787 16170 16168
+ 15781 15837
+ 3403 16172
+ 15779 16173
+ 64 16174
+ 17 16175
+ 17 2764
+ 15801 16177
+ 3302 16178
+ 15799 16179
+ 2796 16180
+ 127 16181
= 16182 1
+ 17 16174
+ 64 16184
+ 127 16180
+ 2796 16186
= 16187 15813
= 16186 1
+ 17 16173
+ 15779 16190
+ 127 16179
+ 15799 16192
= 16193 15820
= 16192 1
+ 17 16172
+ 3403 16196
+ 127 16178
+ 3302 16198
= 16199 15827
= 16198 1
+ 15781 15838
+ 127 16177
+ 15801 16203
= 16204 15834
refl 16202
law 16206
subst 16205 15838 15783 15843 16207
+ 127 15834
+ 15801 128
= 16209 16210
spec 10004 15781 10005
spec 16211 15837 16212
subst 16201 16202 15784 16208 16213
refl 16197
law 16215
subst 16200 16196 15784 16214 16216
+ 127 15827
+ 3302 128
= 16218 16219
spec 10004 3403 10005
spec 16220 16172 16221
subst 16195 16197 15785 16217 16222
refl 16191
law 16224
subst 16194 16190 15785 16223 16225
+ 127 15820
+ 15799 128
= 16227 16228
spec 10004 15779 10005
spec 16229 16173 16230
subst 16189 16191 15786 16226 16231
refl 16185
law 16233
subst 16188 16184 15786 16232 16234
+ 127 15813
+ 2796 128
= 16236 16237
spec 10004 64 10005
spec 16238 16174 16239
subst 16183 16185 15787 16235 16240
= 15777 128
= 15776 1
+ 1 2797
+ 51 16244
* 16245 15837
+ 5 3014
+ 51 16247
* 16248 16177
= 16249 1
+ 15779 15955
+ 64 16251
+ 15837 16252
+ 15799 15957
+ 2796 16254
+ 16177 16255
= 16256 1
+ 15781 1861
+ 3403 16258
+ 15779 16259
+ 64 16260
+ 5 16261
+ 15801 2764
+ 3302 16263
+ 15799 16264
+ 2796 16265
+ 17 16266
= 16267 1
+ 5 16260
+ 64 16269
+ 17 16265
+ 2796 16271
= 16272 15813
= 16271 1
+ 5 16259
+ 15779 16275
+ 17 16264
+ 15799 16277
= 16278 15820
= 16277 1
+ 5 16258
+ 3403 16281
+ 17 16263
+ 3302 16283
= 16284 15827
+ 17 15834
+ 15801 25
= 16286 16287
spec 9835 15781 9836
spec 16288 1861 16289
refl 16282
law 16291
subst 16285 16281 16172 16290 16292
+ 17 15827
+ 3302 25
= 16294 16295
spec 9835 3403 9836
spec 16296 16258 16297
subst 16280 16282 16173 16293 16298
refl 16276
law 16300
subst 16279 16275 16173 16299 16301
+ 17 15820
+ 15799 25
= 16303 16304
spec 9835 15779 9836
spec 16305 16259 16306
subst 16274 16276 16174 16302 16307
refl 16270
law 16309
subst 16273 16269 16174 16308 16310
+ 17 15813
+ 2796 25
= 16312 16313
spec 9835 64 9836
spec 16314 16260 16315
subst 16268 16270 16175 16311 16316
+ 1861 16252
+ 5 16318
+ 2764 16255
+ 17 16320
= 16321 25
= 16320 1
+ 1861 16251
+ 64 16324
+ 2764 16254
+ 2796 16326
= 16327 15813
= 16326 1
+ 1861 15955
+ 15779 16330
+ 2764 15957
+ 15799 16332
= 16333 15820
= 16332 1
+ 1861 15781
+ 3403 16336
+ 2764 15801
+ 3302 16338
= 16339 15827
spec 15851 15781 15852
refl 16337
law 16342
subst 16340 16336 16258 16341 16343
+ 2764 15827
+ 3302 15849
= 16345 16346
+ 3056 8
+ 3056 1
+ 5 16349
= 16348 16350
all 16351
spec 34 1861 1948
spec 16352 3403 16353
spec 16347 15781 16354
subst 16335 16337 16259 16344 16355
refl 16331
law 16357
subst 16334 16330 16259 16356 16358
+ 2764 15820
+ 15799 15849
= 16360 16361
spec 16352 15779 16353
spec 16362 15955 16363
subst 16329 16331 16260 16359 16364
refl 16325
law 16366
subst 16328 16324 16260 16365 16367
+ 2764 15813
+ 2796 15849
= 16369 16370
spec 16352 64 16353
spec 16371 16251 16372
subst 16323 16325 16261 16368 16373
refl 16319
law 16375
subst 16322 16318 16261 16374 16376
+ 16177 1
+ 17 15849
= 16378 16379
spec 9849 1861 9850
spec 16380 16252 16381
subst 16257 16319 16262 16377 16382
subst 16257 16262 16175 16317 16383
* 51 15837
* 16244 15837
+ 16385 16386
* 51 16177
* 16247 16177
+ 16388 16389
= 16390 1
+ 15837 16386
+ 16177 16389
= 16393 16378
= 16389 1
+ 15779 15781
+ 16131 16396
+ 15799 15801
+ 16133 16398
= 16399 1
+ 3403 16396
+ 64 16401
+ 3302 16398
+ 2796 16403
= 16404 15813
+ 3302 15820
+ 15799 15827
= 16406 16407
+ 15887 1
+ 5 16409
= 15890 16410
all 16411
spec 34 3403 1948
spec 16412 15779 16413
spec 16408 15781 16414
refl 16402
law 16416
subst 16405 16401 16251 16415 16417
spec 16136 16396 16137
subst 16400 16402 16252 16418 16419
* 2797 15837
+ 16141 16421
* 5 16177
* 3014 16177
+ 16423 16424
= 16425 1
+ 16131 16421
+ 16133 16424
= 16428 16134
= 16424 1
* 2797 5
* 2797 1861
+ 16431 16432
* 3014 17
* 3014 2764
+ 16434 16435
= 16436 1
+ 15779 16432
+ 15799 16435
= 16439 15820
= 16435 1
* 127 1861
* 1 16442
* 142 2764
* 5 16444
= 16445 59
= 16444 1
* 441 127
* 1720 142
= 16449 3323
refl 16448
law 16451
subst 16450 441 1861 3412 16452
= 1 16449
* 142 346
= 3390 16455
spec 3336 17 3337
spec 16456 127 16457
subst 16454 16448 16442 16458 16452
subst 16447 16448 16009 16453 16459
subst 16447 16009 15780 16014 16460
refl 16443
law 16462
subst 16446 16442 15780 16461 16463
spec 3419 1861 3421
subst 16441 16443 15781 16464 16465
refl 16438
law 16467
subst 16440 16432 15781 16466 16468
+ 1 16435
= 16436 16470
= 16434 1
* 1 163
* 5 161
= 16474 59
refl 16473
law 16476
subst 16475 163 3013 3326 16477
spec 3419 5 3421
subst 16472 16473 15779 16478 16479
refl 16433
law 16481
subst 16471 16431 15779 16480 16482
subst 16437 16438 16396 16469 16483
* 3014 25
+ 16434 3417
= 16485 16486
* 1851 8
* 1851 5
* 1851 1
+ 16489 16490
= 16488 16491
all 16492
spec 74 2797 1948
spec 16493 5 16494
spec 16487 1861 16495
subst 16430 16433 16396 16484 16496
refl 16427
law 16498
subst 16429 16421 16396 16497 16499
+ 1 16424
= 16425 16501
refl 16422
law 16503
subst 16502 16141 16131 16146 16504
subst 16426 16427 16397 16500 16505
* 16247 1
+ 59 3417
= 16507 16508
spec 79 2797 15277
spec 16509 15837 16510
subst 16395 16422 16397 16506 16511
subst 16395 16397 16252 16420 16512
refl 16392
law 16514
subst 16394 16386 16252 16513 16515
+ 1 16389
= 16390 16517
= 16388 1
* 51 1861
+ 255 16520
* 51 2764
+ 8304 16522
= 16523 1
+ 5 16520
+ 17 16522
= 16526 25
spec 56 1861 1948
refl 16525
law 16529
subst 16527 16520 1861 16528 16530
+ 1 16522
= 16523 16532
refl 16521
law 16534
subst 16533 255 5 8655 16535
subst 16524 16525 15837 16531 16536
* 51 25
+ 8304 55
= 16538 16539
spec 7468 5 7469
spec 16540 1861 16541
subst 16519 16521 15837 16537 16542
refl 16387
law 16544
subst 16518 16385 15837 16543 16545
subst 16391 16392 16253 16516 16546
* 16248 1
+ 55 16507
= 16548 16549
spec 7488 16244 7489
spec 16550 15837 16551
subst 16250 16387 16253 16547 16552
subst 16250 16253 16175 16384 16553
* 16245 534
* 16248 1721
= 16556 16548
refl 16555
law 16558
subst 16557 534 15837 16153 16559
* 1 1721
= 15776 16561
= 752 1
+ 16244 51
+ 16247 51
= 16565 1
+ 51 2797
+ 1 16567
+ 5 324
= 16569 7436
spec 34 1 1948
spec 33 51 16571
spec 16570 2797 16572
+ 2797 51
+ 1 16574
+ 3014 51
+ 5 16576
= 16577 8
+ 3014 1
+ 1 3014
= 16579 16580
spec 15 2797 1948
spec 16581 51 16582
refl 16575
law 16584
subst 16578 16574 16567 16583 16585
+ 16247 1
+ 5 16579
= 16587 16588
spec 22 2797 15156
spec 16589 51 16590
subst 16566 16575 16568 16586 16591
subst 16566 16568 16245 16573 16592
s 16244
= 1 16565
+ 16244 0
s 16596
+ 16247 0
s 16598
= 16599 208
add0 16244
law 16601
refl 16597
law 16603
subst 16600 16596 16244 16602 16604
addS 16244 0
law 16606
subst 16566 16597 16594 16605 16607
refl 16564
law 16609
subst 16595 16564 16594 16608 16610
= 752 208
= 654 1
* 8639 1
* 8641 5
= 16615 1
+ 55 346
+ 255 1624
= 16618 1
+ 1 346
+ 5 1624
= 16621 8
refl 16620
law 16623
subst 16622 346 2797 3426 16624
+ 1 1624
= 16618 16626
refl 16617
law 16628
subst 16627 55 1 8347 16629
subst 16619 16620 16244 16625 16630
spec 8662 1 8663
subst 16616 16617 16244 16631 16632
= 654 64
refl 396
law 16635
subst 16634 391 8639 8686 16636
subst 16613 16614 16244 16633 16637
refl 533
law 16639
subst 16612 396 16244 16638 16640
subst 16563 16594 16564 16611 16641
subst 16563 16564 16245 16593 16642
refl 535
law 16644
subst 16562 533 16245 16643 16645
subst 16243 16555 16246 16560 16646
subst 16243 16246 16175 16554 16647
refl 536
law 16649
subst 16242 535 16175 16648 16650
subst 15778 16176 15787 16241 16651
subst 15778 15787 540 16171 16652
gen 16653
gen 16654
gen 16655
gen 16656
mp 545 15775 16657
intro 16658
imp 512 14602
all 16660
imp 16661 89
all 16662
imp 16663 89
imp 219 16664
all 16665
spec 16665 1 1948
mp 107 16667 8406
intro 16668
imp 395 14602
all 16670
imp 16671 89
all 16672
imp 16673 89
imp 249 16674
imp 16665 16675
all 16676
imp 7090 523
all 16678
imp 16679 89
all 16680
imp 16681 89
imp 112 16682
ind 16665
s 4564
* 16685 1
* 275 0
s 16687
= 16686 16688
imp 16689 89
all 16690
imp 16691 89
imp 7090 16692
all 16693
spec 16680 0 1948
mp 16694 16695 7237
intro 16696
intro 16697
mp 16683 16684 16698
spec 13856 5 13857
mp 117 16700 13859
mp 249 16701 1948
mp 219 1948 16702
* 13354 17
s 16704
= 14612 16705
imp 16706 89
all 16707
imp 16708 89
imp 3612 16709
all 16710
imp 16711 89
all 16712
imp 16713 89
* 473 5
= 16715 14792
imp 16716 89
all 16717
imp 16718 89
imp 16719 89
all 16720
* 603 5
= 16722 14803
imp 16723 89
all 16724
imp 16725 89
imp 16726 89
all 16727
imp 16728 89
imp 1688 16729
imp 8031 16730
imp 13352 16731
imp 3685 16732
imp 4554 2020
imp 337 16734
all 16735
* 771 5
s 14828
= 16737 16738
imp 16739 89
all 16740
imp 16741 89
imp 16742 89
all 16743
imp 16744 89
imp 249 16745
imp 3599 16746
imp 16736 16747
imp 3714 16748
all 16749
imp 456 2290
imp 337 16751
all 16752
* 804 5
* 12660 1
s 16755
= 16754 16756
imp 16757 89
all 16758
imp 16759 89
imp 16760 89
all 16761
imp 16762 89
imp 249 16763
imp 468 16764
imp 16753 16765
imp 3752 16766
all 16767
all 16768
spec 489 127 1948
spec 16769 17 16770
spec 16750 17 16771
spec 16733 5 16772
mp 452 16773 1948
mp 464 16774 1948
mp 3505 16775 8061
mp 826 16776 1948
* 14933 17
s 16778
= 14961 16779
imp 16780 89
all 16781
imp 16782 89
imp 6763 16783
all 16784
imp 16785 89
all 16786
imp 16787 89
= 7 859
imp 16789 89
all 16790
imp 16791 89
* 13611 1
* 13642 17
s 16794
= 16793 16795
imp 16796 89
all 16797
imp 16798 89
imp 16792 16799
all 16800
imp 16801 89
all 16802
imp 16803 89
* 142 16779
+ 16805 17
* 14933 16806
s 16807
= 14961 16808
imp 16809 89
all 16810
imp 16811 89
imp 6763 16812
all 16813
* 17 14792
+ 16815 1
spec 16802 16816 1948
* 804 1
= 16818 5
imp 16819 89
all 16820
imp 16821 89
s 15037
* 14661 16823
* 127 16823
+ 16825 5
* 13354 16826
s 16827
= 1 16808
* 14933 1
s 16830
* 142 16831
+ 16832 1
* 14933 16833
s 16834
* 14935 16831
= 16835 16836
* 13642 1
s 16838
* 5 16839
+ 16840 1
* 13642 16841
s 16842
* 13642 5
s 16844
* 16845 16839
= 16843 16846
all 16847
spec 500 13354 1948
spec 16848 127 16849
spec 16837 5 16850
refl 16828
law 16852
subst 16829 16828 16824 16851 16853
imp 2462 89
* 14935 16779
= 14961 16856
imp 16857 89
all 16858
imp 16859 89
* 13642 457
s 16861
= 16818 16862
imp 16863 89
all 16864
imp 16865 89
* 16862 5
= 16818 16867
imp 16868 89
all 16869
imp 16870 89
imp 16866 16871
= 14885 17
imp 16873 89
all 16874
imp 16875 89
= 14885 69
imp 16877 89
all 16878
imp 16879 89
imp 16876 16880
all 16881
* 208 601
s 16883
spec 357 16884 1948
spec 16882 14661 16885
spec 16872 16823 16886
= 16793 16862
imp 16888 89
all 16889
imp 16890 89
imp 4089 16891
spec 16892 1 1948
spec 224 142 11374
spec 359 142 3613
mp 6763 16895 1948
mp 12799 16894 16896
mp 16855 16897 1948
mp 1729 16893 16898
mp 14965 16887 16899
mp 16860 1948 16900
intro 16901
* 13642 127
s 16903
* 16862 16904
= 16793 16905
imp 16906 89
all 16907
imp 16908 89
subst 917 1 142 1948 2389
* 859 776
s 16911
* 16912 1
= 16913 5
imp 16914 89
all 16915
imp 16916 89
* 16823 14661
= 1 16856
* 14935 1
* 1 14935
= 16920 16921
spec 66 14661 1948
spec 16922 16823 16923
refl 16824
law 16925
subst 16919 16824 16918 16924 16926
* 12630 1
= 16928 16779
imp 16929 89
all 16930
imp 16931 89
= 16913 16904
imp 16933 89
all 16934
imp 16935 89
* 16904 5
= 16913 16937
imp 16938 89
all 16939
imp 16940 89
imp 16936 16941
* 2179 809
s 16943
* 16944 1
= 16945 17
imp 16946 89
all 16947
imp 16948 89
= 16945 69
imp 16950 89
all 16951
imp 16952 89
imp 16949 16953
all 16954
spec 357 12601 1948
spec 16955 16823 16956
spec 16942 14661 16957
* 12601 17
= 16959 16823
spec 16930 17 1948
mp 16960 16961 1948
intro 16962
mp 16932 16958 16963
subst 16917 16918 16824 16927 16964
subst 16909 142 1 16910 16965
mp 16860 1948 16966
intro 16967
mp 16855 16902 16968
intro 16969
dne 16970
subst 16822 16824 16828 16854 16971
intro 16972
gen 16973
mp 16814 16817 16974
intro 16975
mp 16804 1948 16976
intro 16977
gen 16978
mp 16718 1948 16979
intro 16980
dne 16981
mp 16788 1948 16982
intro 16983
gen 16984
mp 16721 16777 16985
intro 16986
dne 16987
mp 16714 1948 16988
intro 16989
gen 16990
mp 16663 16703 16991
intro 16992
dne 16993
intro 16994
intro 16995
gen 16996
mp 16677 16699 16997
mp 16666 16669 16998
intro 16999
intro 17000
gen 17001
gen 17002
mp 532 16659 17003
intro 17004
* 17 8459
+ 17006 5
* 127 17007
s 17008
= 17009 1
* 5 1356
* 1 17011
+ 2912 2796
+ 17012 17013
+ 51 17014
s 441
* 17016 8459
= 1 17017
= 17017 1
+ 51 2796
+ 51 2912
* 17020 17021
+ 51 1861
* 17023 8493
= 17024 1
+ 17012 2796
+ 17021 17026
* 5 15780
+ 17028 1861
+ 8493 17029
= 17030 1
+ 2912 17026
+ 51 17032
+ 3013 17029
+ 51 17034
= 17035 324
+ 17028 1
+ 3013 17037
+ 17028 9955
= 17038 17039
+ 1856 8
+ 5 8497
= 17041 17042
all 17043
spec 34 2912 1948
spec 17044 17012 17045
spec 17040 2796 17046
refl 17033
law 17048
subst 17036 17032 17014 17047 17049
+ 8493 1
+ 51 9955
= 17051 17052
spec 7438 2912 7439
spec 17053 17026 17054
subst 17031 17033 17015 17050 17055
* 51 17021
* 2796 17021
+ 17057 17058
* 51 8493
* 1861 8493
+ 17060 17061
= 17062 1
+ 17021 17058
+ 8493 17061
= 17065 17051
= 17061 1
+ 2796 17012
+ 1861 1
+ 1 1861
= 17069 17070
spec 15 2796 1948
spec 17071 17012 17072
* 2796 2912
+ 16072 17074
* 1861 51
* 1861 3013
+ 17076 17077
= 17078 1
+ 2796 17074
+ 1861 17077
= 17081 17069
= 17077 1
* 1 1356
* 5 17084
* 5 7867
* 17 17086
= 17087 1
* 64 1356
spec 16081 1356 16082
* 59 1356
* 69 7867
* 1 7867
= 17092 17093
refl 17091
law 17095
subst 17094 59 64 7830 17096
= 1 17092
spec 3317 1 3318
spec 84 1356 17099
subst 17098 17091 17085 17100 17096
subst 17088 17091 17089 17097 17101
subst 17088 17089 17012 17090 17102
* 17 2912
* 5 17104
* 127 3013
* 17 17106
= 17107 70
= 17106 1
* 2912 17
spec 3449 17 3450
* 70 17
* 163 127
= 17113 2797
refl 17112
law 17115
subst 17114 70 2912 2916 17116
= 1 17113
spec 3316 17 3460
subst 17118 17112 17104 17119 17116
subst 17109 17112 17110 17117 17120
subst 17109 17110 17084 17111 17121
refl 17105
law 17123
subst 17108 17104 17084 17122 17124
spec 5489 2912 5490
subst 17083 17105 17085 17125 17126
subst 17083 17085 17012 17103 17127
refl 17080
law 17129
subst 17082 17074 17012 17128 17130
+ 1 17077
= 17078 17132
spec 53 2796 1948
refl 17075
law 17135
subst 17133 16072 2796 17134 17136
subst 17079 17080 17068 17131 17137
* 1861 324
+ 17076 3442
= 17139 17140
* 2764 8
+ 3304 3470
= 17142 17143
all 17144
spec 74 2796 1948
spec 17145 51 17146
spec 17141 2912 17147
subst 17067 17075 17068 17138 17148
subst 17067 17068 17026 17073 17149
refl 17064
law 17151
subst 17066 17058 17026 17150 17152
+ 1 17061
= 17062 17154
= 17060 1
* 51 2912
+ 1263 17157
* 51 3013
+ 1263 17159
= 17160 1
+ 51 17157
+ 51 17159
= 17163 324
spec 56 2912 1948
refl 17162
law 17166
subst 17164 17157 2912 17165 17167
+ 1 17159
= 17160 17169
refl 17158
law 17171
subst 17170 1263 51 7452 17172
subst 17161 17162 17021 17168 17173
spec 7464 2912 7470
subst 17156 17158 17021 17174 17175
refl 17059
law 17177
subst 17155 17057 17021 17176 17178
subst 17063 17064 17027 17153 17179
* 17023 1
+ 55 3442
= 17181 17182
spec 7488 2796 7489
spec 17183 17021 17184
subst 17025 17059 17027 17180 17185
subst 17025 17027 17015 17056 17186
* 17020 491
* 17023 8459
= 17189 17181
= 8459 1
+ 2912 51
+ 1 3013
= 9955 17193
spec 15 2912 1948
spec 17194 51 17195
s 2912
= 1 8496
= 8496 1
+ 2912 0
s 17200
= 8513 208
add0 2912
law 17203
refl 17201
law 17205
subst 17202 17200 2912 17204 17206
addS 2912 0
law 17208
subst 17199 17201 17197 17207 17209
refl 17192
law 17211
subst 17198 17192 17197 17210 17212
= 8459 208
refl 491
law 17215
subst 17214 70 2912 2916 17216
subst 17191 17197 17192 17213 17217
subst 17191 17192 17021 17196 17218
refl 17188
law 17220
subst 17190 491 17021 17219 17221
* 1 8459
= 17017 17223
= 17016 1
+ 2796 51
spec 17071 51 17072
s 2796
+ 1861 51
= 1 17229
= 17229 1
+ 2796 0
s 17232
+ 1861 0
s 17234
= 17235 208
add0 2796
law 17237
refl 17233
law 17239
subst 17236 17232 2796 17238 17240
addS 2796 0
law 17242
subst 17231 17233 17228 17241 17243
refl 17226
law 17245
subst 17230 17226 17228 17244 17246
= 17016 208
refl 496
law 17249
subst 17248 69 2796 2800 17250
subst 17225 17228 17226 17247 17251
subst 17225 17226 17020 17227 17252
refl 497
law 17254
subst 17224 496 17020 17253 17255
subst 17019 17188 17022 17222 17256
subst 17019 17022 17015 17187 17257
subst 17018 497 17015 17258 17255
+ 17014 51
+ 3013 1861
+ 17028 17261
+ 17262 51
= 17263 1
+ 51 17013
+ 17012 17265
+ 17028 324
+ 51 17037
= 17267 17268
* 17 15800
+ 17270 8
+ 17270 1
+ 5 17272
= 17271 17273
all 17274
spec 34 17012 1948
spec 17275 51 17276
spec 17269 17013 17277
+ 17013 51
+ 17012 17279
+ 17261 51
+ 17028 17281
= 17282 17037
= 17281 1
+ 2912 17020
+ 3013 324
= 17286 17052
spec 17044 51 17045
spec 17287 2796 17288
+ 2912 17226
+ 3013 17229
= 17291 9955
refl 17290
law 17293
subst 17292 17226 17020 17227 17294
+ 17261 1
+ 3013 17069
= 17296 17297
+ 1856 5
+ 17299 1
= 17300 17041
all 17301
spec 23 2912 1948
spec 17302 2796 17303
spec 17298 51 17304
subst 17284 17290 17285 17295 17305
subst 17284 17285 17265 17289 17306
refl 17280
law 17308
subst 17283 17279 17265 17307 17309
+ 17262 1
+ 17028 17296
= 17311 17312
+ 17270 5
+ 17314 1
= 17315 17271
all 17316
spec 23 17012 1948
spec 17317 17013 17318
spec 17313 51 17319
subst 17264 17280 17266 17310 17320
subst 17264 17266 17015 17278 17321
s 17014
= 1 17263
+ 17014 0
s 17325
+ 17262 0
s 17327
= 17328 208
add0 17014
law 17330
refl 17326
law 17332
subst 17329 17325 17014 17331 17333
addS 17014 0
law 17335
subst 17264 17326 17323 17334 17336
refl 17260
law 17338
subst 17324 17260 17323 17337 17339
= 17009 208
= 17008 1
* 1 2796
+ 17343 5
+ 1 17344
* 17 17345
* 5 1861
+ 17347 17
+ 5 17348
* 127 17349
= 17350 1
* 17 17344
+ 70 17352
* 127 17348
+ 163 17354
= 17355 1
+ 2912 17352
+ 3013 17354
= 17358 9955
= 17354 1
* 17 17343
+ 17361 69
* 127 17347
+ 17363 441
= 17364 1
+ 17012 69
+ 17028 441
= 17367 17037
refl 17366
law 17369
subst 17368 69 2796 2800 17370
+ 1 441
= 17364 17372
= 17363 1
* 17 2796
* 1 17375
* 5 16442
= 17377 59
= 16442 1
* 2796 17
spec 5489 17 5490
* 69 17
= 16448 2797
refl 17382
law 17384
subst 17383 69 2796 2800 17385
= 1 16448
spec 5499 17 5500
subst 17387 17382 17375 17388 17385
subst 17379 17382 17380 17386 17389
subst 17379 17380 17011 17381 17390
refl 17376
law 17392
subst 17378 17375 17011 17391 17393
* 2912 2796
spec 3449 2796 3450
* 70 2796
* 163 1861
= 17398 3403
refl 17397
law 17400
subst 17399 70 2912 2916 17401
= 1 17398
spec 3316 2796 3460
subst 17403 17397 17361 17404 17401
subst 17374 17397 17395 17402 17405
subst 17374 17395 17376 17396 17406
subst 17374 17376 17012 17394 17407
refl 17362
law 17409
subst 17373 17361 17012 17408 17410
subst 17365 17366 17026 17371 17411
+ 17347 1
* 127 17413
+ 17363 346
= 17414 17415
spec 15987 17343 15988
spec 17416 5 17417
subst 17360 17362 17026 17412 17418
refl 17357
law 17420
subst 17359 17352 17026 17419 17421
+ 1 17354
= 17355 17423
refl 17353
law 17425
subst 17424 70 2912 2916 17426
subst 17356 17357 17032 17422 17427
spec 15987 1 15988
spec 15220 17344 17429
subst 17351 17353 17032 17428 17430
subst 17351 17032 17014 17047 17431
= 17008 346
= 17007 1
+ 17344 1
+ 17348 5
= 17436 1
+ 17343 13
+ 17347 8
+ 5 17413
= 17439 17440
* 17 2764
+ 17442 8
+ 17442 1
+ 5 17444
= 17443 17445
all 17446
spec 34 17343 1948
spec 17447 1 17448
spec 17441 5 17449
+ 17343 8
+ 17347 18
= 17452 17413
refl 17451
law 17454
subst 17453 8 13 6209 17455
+ 17348 1
+ 17347 25
= 17457 17458
+ 17442 5
+ 17460 1
= 17461 17443
all 17462
spec 23 17343 1948
spec 17463 5 17464
spec 17459 1 17465
subst 17437 17451 17438 17456 17466
subst 17437 17438 17345 17450 17467
= 17007 13
= 17006 1
* 5 17021
* 17 8493
= 17472 1
+ 5 17343
spec 4161 17343 4162
* 5 2912
+ 8951 17476
* 17 3013
+ 2828 17478
= 17479 1
+ 5 17476
+ 17 17478
= 17482 25
= 17478 1
* 64 17
spec 16081 17 16082
* 59 17
* 69 127
= 17488 2797
refl 17487
law 17490
subst 17489 59 64 7830 17491
= 1 17488
spec 84 17 17099
subst 17493 17487 17476 17494 17491
subst 17484 17487 17485 17492 17495
subst 17484 17485 17343 17486 17496
refl 17481
law 17498
subst 17483 17476 17343 17497 17499
+ 1 17478
= 17479 17501
refl 17477
law 17503
subst 17502 8951 5 7853 17504
subst 17480 17481 17474 17500 17505
spec 15236 2912 15237
subst 17473 17477 17474 17506 17507
subst 17473 17474 17344 17475 17508
= 17006 70
refl 492
law 17511
subst 17510 491 17021 17219 17512
subst 17470 17471 17344 17509 17513
refl 493
law 17515
subst 17469 492 17344 17514 17516
subst 17434 17435 17345 17468 17517
refl 494
law 17519
subst 17433 493 17345 17518 17520
subst 17342 17346 17014 17432 17521
refl 495
law 17523
subst 17341 494 17014 17522 17524
subst 17010 17323 17260 17340 17525
subst 17010 17260 17015 17322 17526
subst 17010 17015 497 17259 17527
gen 17528
gen 17529
gen 17530
mp 501 17005 17531
intro 17532
* 11978 5
* 12601 1
s 17535
= 17534 17536
imp 17537 89
all 17538
imp 17539 89
imp 17540 89
all 17541
imp 17542 89
= 58 457
imp 17544 89
all 17545
spec 13351 208 1948
spec 328 1 1948
mp 328 17547 17548
spec 3620 127 3629
+ 208 5
= 17551 17
spec 510 5 1948
+ 6 17
= 17554 1
+ 51 13
+ 183 5
= 1 17557
= 17557 1
+ 9881 5
= 17560 1
+ 51 18
= 17562 324
refl 7436
law 17564
subst 17563 8 13 6209 17565
+ 9881 1
= 17567 9830
spec 7438 5 7439
spec 17568 1 17569
subst 17561 7436 17556 17566 17570
= 17557 13
refl 7
law 17573
subst 17572 6 7434 9918 17574
subst 17559 7435 17556 17571 17575
subst 17558 7 17556 17576 17574
+ 324 5
spec 7437 5 8938
= 17554 42
refl 17551
law 17581
subst 17580 208 324 8354 17582
subst 17555 17578 17556 17579 17583
subst 17555 17556 7 17577 17584
subst 17555 7 17 1948 17585
mp 17552 17553 17586
intro 17587
mp 512 17550 17588
mp 7934 17589 1948
mp 1688 17549 17590
* 13493 5
s 16928
= 17592 17593
imp 17594 89
all 17595
imp 17596 89
imp 17597 89
all 17598
imp 17599 89
* 11978 1
* 11977 11977
* 11977 17602
s 17603
= 17601 17604
imp 17605 89
all 17606
= 324 11977
imp 17608 89
all 17609
imp 17610 89
spec 439 469 1948
= 324 654
imp 17613 89
all 17614
imp 17615 89
imp 337 17616
imp 4506 17617
spec 344 183 1948
spec 17618 457 17619
mp 4502 17620 14770
mp 3714 17621 1948
mp 17611 17612 17622
* 649 776
s 17624
* 17625 5
s 16913
= 17626 17627
imp 17628 89
all 17629
imp 17630 89
imp 17631 89
all 17632
imp 17633 89
* 647 13492
* 2631 17635
+ 17636 5
* 13493 17637
= 17638 17593
imp 17639 89
all 17640
imp 17641 89
* 391 11977
* 2608 17643
+ 17644 1
spec 17632 17645 1948
* 11978 17645
* 12601 17644
s 17648
= 17647 17649
spec 17640 17644 1948
= 17638 1
* 11978 17644
+ 17653 17601
* 13493 17636
+ 17655 17592
= 17656 1
+ 17653 17604
* 13492 13492
* 13492 17659
s 17660
+ 17655 17661
= 17662 1
* 602 17644
s 17664
+ 17653 17665
* 12539 17636
s 17667
+ 17655 17668
= 17669 1
+ 11978 602
* 17671 17644
s 17672
+ 13493 12539
* 17674 17636
s 17675
* 1 17636
s 17677
= 17676 17678
= 1 12630
= 12630 1
+ 391 183
* 17682 601
s 17683
+ 647 391
* 17685 608
s 17686
= 17687 1
+ 11977 602
s 17689
= 1 17674
+ 13493 1
+ 13492 1
s 17693
= 17692 17694
spec 11 11977 1948
spec 17695 602 17696
refl 17671
law 17698
subst 17691 17671 17690 17697 17699
= 17687 208
* 17685 1
+ 657 396
= 17702 17703
+ 649 5
* 17705 1
+ 10325 59
= 17706 17707
all 17708
spec 80 391 1948
spec 17709 183 17710
spec 17704 601 17711
refl 17684
law 17713
subst 17701 17683 17689 17712 17714
subst 17688 17690 17671 17700 17715
s 5362
= 12630 17717
+ 391 17
s 17719
= 1 17685
addS 391 17
law 17722
refl 17682
law 17724
subst 17721 17682 17720 17723 17725
= 649 208
+ 647 127
= 1 17728
refl 17719
law 17730
subst 17729 17719 142 1948 17731
refl 647
law 17733
subst 17727 142 17719 17732 17734
subst 15364 17720 17682 17726 17735
refl 12601
law 17737
subst 17718 647 17682 17736 17738
subst 17681 17684 17671 17716 17739
subst 17680 12601 17671 17740 17738
refl 17673
law 17742
subst 17679 17671 12601 17741 17743
+ 17653 17664
s 17745
+ 17655 17667
s 17747
= 17748 208
= 1 17675
* 17674 1
* 13493 1
* 12539 1
+ 17752 17753
= 17751 17754
+ 17625 5
* 17756 1
* 17625 1
+ 17758 59
= 17757 17759
all 17760
spec 80 11978 1948
spec 17761 602 17762
spec 17755 17644 17763
refl 17672
law 17765
subst 17750 17672 17745 17764 17766
refl 17746
law 17768
subst 17749 17745 17672 17767 17769
addS 17653 17664
law 17771
subst 17670 17746 17673 17770 17772
subst 17670 17673 17649 17744 17773
+ 17655 208
= 17662 17775
= 1 17667
= 17667 1
* 183 2608
* 601 17643
* 17779 17780
* 608 17635
* 1 17782
= 17783 17660
* 391 2631
= 1 17785
= 17785 1
* 391 289
* 647 8178
= 17789 657
refl 17788
law 17791
subst 17790 289 601 1948 17792
+ 17347 3013
+ 2796 17794
+ 5 17795
= 1 17789
= 17789 1
+ 5 2796
* 8639 17799
* 8641 15782
= 17801 1
+ 17799 17794
+ 15782 1
+ 17 17069
= 17804 17805
spec 9849 2796 9850
spec 17806 17794 17807
* 51 17799
* 127 17799
+ 17809 17810
* 51 15782
* 142 15782
+ 17812 17813
= 17814 1
+ 17799 17810
+ 15782 17813
= 17817 17804
= 17813 1
+ 3013 17347
spec 8499 17347 8500
* 127 2796
+ 163 17822
* 142 1861
+ 161 17824
= 17825 1
+ 3013 17822
+ 1856 17824
= 17828 8497
= 17824 1
* 5 441
* 17 1720
= 17832 70
refl 17831
law 17834
subst 17833 441 1861 3412 17835
* 3013 17
spec 3313 17 3319
* 163 17
* 161 127
= 17840 2797
refl 17839
law 17842
subst 17841 163 3013 3326 17843
= 1 17840
spec 3332 17 3338
subst 17845 17839 17822 17846 17843
subst 17830 17839 17837 17844 17847
subst 17830 17837 17831 17838 17848
subst 17830 17831 17347 17836 17849
refl 17827
law 17851
subst 17829 17822 17347 17850 17852
+ 1 17824
= 17825 17854
refl 17823
law 17856
subst 17855 163 3013 3326 17857
subst 17826 17827 17820 17853 17858
* 142 25
+ 161 1626
= 17860 17861
* 457 8
+ 1591 1593
= 17863 17864
all 17865
spec 74 127 1948
spec 17866 5 17867
spec 17862 2796 17868
subst 17819 17823 17820 17859 17869
subst 17819 17820 17794 17821 17870
refl 17816
law 17872
subst 17818 17810 17794 17871 17873
+ 1 17813
= 17814 17875
= 17812 1
* 51 2796
+ 255 17878
+ 8304 16520
= 17880 1
+ 5 17878
+ 17 16520
= 17883 25
spec 56 2796 1948
refl 17882
law 17886
subst 17884 17878 2796 17885 17887
+ 1 16520
= 17880 17889
refl 17879
law 17891
subst 17890 255 5 8655 17892
subst 17881 17882 17799 17888 17893
spec 16540 2796 16541
subst 17877 17879 17799 17894 17895
refl 17811
law 17897
subst 17876 17809 17799 17896 17898
subst 17815 17816 17803 17874 17899
spec 8662 17799 8663
subst 17802 17811 17803 17900 17901
subst 17802 17803 17796 17808 17902
* 8639 289
* 8641 8178
= 17905 8660
= 8178 1
* 9881 5
* 8639 17
= 17909 1
+ 255 69
+ 8304 441
= 17912 1
+ 5 69
+ 17 441
= 17915 25
refl 17914
law 17917
subst 17916 69 2796 2800 17918
= 17912 17372
refl 17911
law 17921
subst 17920 255 5 8655 17922
subst 17913 17914 17799 17919 17923
= 16614 16617
spec 7488 17 7489
spec 17925 5 17926
subst 17910 17911 17799 17924 17927
= 8178 2912
= 391 1
spec 5768 51 5769
= 1 8668
= 8668 1
= 8673 208
refl 9907
law 17935
subst 17934 9644 17 9646 17936
addS 17 0
law 17938
subst 17933 9907 183 17937 17939
refl 9904
law 17941
subst 17932 9904 183 17940 17942
subst 17930 9904 9881 17931 17943
refl 289
law 17945
subst 17929 183 9881 17944 17946
subst 17907 17908 17799 17928 17947
refl 17904
law 17949
subst 17906 289 17799 17948 17950
* 1 8178
= 17789 17952
subst 17953 391 8639 8686 17792
subst 17798 17904 17800 17951 17954
subst 17798 17800 17796 17903 17955
subst 17797 17788 17796 17956 17792
* 9881 8636
+ 17 1856
* 8639 17959
= 17960 1
+ 2796 17347
+ 8636 17962
+ 1861 17442
+ 17959 17964
= 17965 1
+ 3013 17962
+ 5 17967
+ 1856 17964
+ 17 17969
= 17970 25
= 17969 1
+ 2796 17820
+ 1856 17442
+ 1861 17974
= 17975 17069
refl 17973
law 17977
subst 17976 17820 17794 17821 17978
+ 1856 17069
+ 1861 8497
= 17980 17981
+ 2971 8
+ 2971 1
+ 5 17984
= 17983 17985
all 17986
spec 34 3013 1948
spec 17987 2796 17988
spec 17982 17347 17989
subst 17972 17973 17795 17979 17990
refl 17968
law 17992
subst 17971 17967 17795 17991 17993
+ 17959 1
+ 17 8497
= 17995 17996
spec 9849 3013 9850
spec 17997 17962 17998
subst 17966 17968 17796 17994 17999
* 51 8636
* 17 8636
+ 18001 18002
* 51 17959
* 127 17959
+ 18004 18005
= 18006 1
+ 8636 18002
+ 17959 18005
= 18009 17995
= 18005 1
+ 69 17478
* 127 1856
+ 441 18013
= 18014 1
+ 2796 17478
+ 1861 18013
= 18017 17069
= 18013 1
* 2796 127
spec 5489 127 5490
* 441 142
= 18022 3323
refl 17488
law 18024
subst 18023 69 2796 2800 18025
= 1 18022
spec 5499 127 5500
subst 18027 17488 17478 18028 18025
subst 18019 17488 18020 18026 18029
subst 18019 18020 17347 18021 18030
refl 18016
law 18032
subst 18018 17478 17347 18031 18033
+ 1 18013
= 18014 18035
refl 18012
law 18037
subst 18036 69 2796 2800 18038
subst 18015 18016 17962 18034 18039
* 127 25
+ 441 346
= 18041 18042
spec 15987 5 15988
spec 18043 3013 18044
subst 18011 18012 17962 18040 18045
refl 18008
law 18047
subst 18010 18002 17962 18046 18048
+ 1 18005
= 18006 18050
= 18004 1
+ 255 17159
* 51 1856
+ 8304 18054
= 18055 1
+ 5 17159
+ 17 18054
= 18058 25
spec 56 3013 1948
refl 18057
law 18061
subst 18059 17159 3013 18060 18062
+ 1 18054
= 18055 18064
refl 18053
law 18066
subst 18065 255 5 8655 18067
subst 18056 18057 8636 18063 18068
spec 16540 3013 16541
subst 18052 18053 8636 18069 18070
refl 18003
law 18072
subst 18051 18001 8636 18071 18073
subst 18007 18008 17963 18049 18074
spec 17925 8636 17926
subst 17961 18003 17963 18075 18076
subst 17961 17963 17796 18000 18077
* 9881 2608
* 8639 2631
= 18080 16614
refl 18079
law 18082
subst 18081 2608 8636 8690 18083
* 1 2631
= 17785 18085
refl 17779
law 18087
subst 18086 183 9881 17944 18088
subst 17787 18079 17958 18084 18089
subst 17787 17958 17796 18078 18090
subst 17787 17796 17788 17957 18091
subst 17787 17788 11977 17793 18092
subst 17786 17779 11977 18093 18088
* 13492 1
= 18095 17660
= 1 17782
= 17782 1
* 601 391
* 18099 11977
* 608 647
* 18101 13492
* 1 13492
= 18102 18103
spec 5363 391 5364
refl 18100
law 18106
subst 18104 18099 11977 18105 18107
= 1 18102
* 18101 1
* 608 657
= 18110 18111
spec 5391 391 5392
spec 18112 11977 18113
subst 18109 18100 17780 18114 18107
subst 18098 18100 17602 18108 18115
refl 17780
law 18117
subst 18097 17780 17602 18116 18118
refl 17603
law 18120
subst 18096 17602 17780 18119 18121
subst 17784 11977 17779 18094 18122
* 2631 1
* 12539 18124
* 17785 3753
= 18125 18126
* 12585 59
* 654 3897
= 18128 18129
all 18130
* 2649 59
* 1067 70
= 18132 18133
all 18134
all 18135
spec 447 183 1948
spec 18136 601 18137
spec 18131 2608 18138
spec 18127 17643 18139
subst 17778 17781 17603 18123 18140
refl 17664
law 18142
subst 17777 17664 17603 18141 18143
refl 17658
law 18145
subst 17776 17603 17664 18144 18146
subst 17663 17666 17649 17774 18147
+ 17655 1
= 17656 18149
refl 17654
law 18151
subst 18150 17601 17604 1948 18152
subst 17657 17658 17649 18148 18153
+ 17636 1
* 13493 18155
+ 17655 17752
= 18156 18157
* 17625 8
+ 17626 17758
= 18159 18160
all 18161
spec 74 11978 1948
spec 18162 17644 18163
spec 18158 1 18164
subst 17652 17654 17649 18154 18165
mp 17650 17651 18166
intro 18167
mp 17642 17646 18168
intro 18169
mp 17634 1948 18170
intro 18171
gen 18172
mp 17607 17623 18173
intro 18174
dne 18175
mp 17600 1948 18176
intro 18177
gen 18178
mp 17546 17591 18179
intro 18180
dne 18181
mp 17543 1948 18182
intro 18183
gen 18184
mp 248 1948 18185
intro 18186
dne 18187
intro 18188
intro 18189
intro 18190
intro 18191
gen 18192
gen 18193
gen 18194
gen 18195
mp 490 17533 18196
intro 18197
* 1720 69
= 18199 1
* 127 83
* 127 69
* 142 18202
= 18203 1
* 127 16080
* 161 163
= 1 18206
spec 3332 70 3338
refl 443
law 18209
subst 18207 443 18205 18208 18210
= 18203 1626
= 18202 1
* 17 163
= 1 18214
= 18214 1
= 18214 70
refl 16080
law 18218
subst 18217 70 2912 2916 18219
subst 18216 17476 17343 17497 18220
subst 18215 16080 17343 18221 18219
* 17 64
= 17822 1
* 1 69
= 17831 59
refl 18225
law 18227
subst 18226 69 2796 2800 18228
* 2912 5
spec 3449 5 3450
* 70 5
= 17839 2912
refl 18232
law 18234
subst 18233 70 2912 2916 18235
= 1 17839
spec 3316 5 3460
subst 18237 18232 18223 18238 18235
subst 18224 18232 18230 18236 18239
subst 18224 18230 18225 18231 18240
subst 18224 18225 17343 18229 18241
= 18202 346
refl 83
law 18244
subst 18243 59 64 7830 18245
subst 18213 18223 17343 18242 18246
subst 18213 17343 16080 18222 18247
refl 18201
law 18249
subst 18212 83 16080 18248 18250
subst 18204 18205 443 18211 18251
spec 16456 59 16457
subst 18200 18201 443 18252 18253
gen 18254
gen 18255
gen 18256
gen 18257
mp 448 18198 18258
intro 18259
* 17 1356
s 18261
= 1094 18262
imp 18263 89
all 18264
imp 18265 89
s 59
* 6 18267
= 18268 434
spec 18264 18267 1948
s 64
* 208 18271
* 1 7664
s 18273
= 18272 18274
* 6 5
s 18276
* 8825 18277
= 18278 1
+ 7664 18273
+ 7664 18280
+ 7664 18281
+ 1 18282
+ 1 18283
+ 1 18284
+ 51 18285
+ 51 18286
* 208 8138
s 18288
* 6 1277
s 18290
= 1 18291
= 18291 1
+ 18286 51
+ 432 433
+ 432 18295
+ 432 18296
+ 5 18297
+ 5 18298
+ 5 18299
+ 51 18300
+ 18301 51
= 18302 1
+ 18285 51
+ 51 18304
+ 18300 51
+ 51 18306
= 18307 324
= 18306 1
+ 51 18284
+ 1 18310
spec 16570 18284 16572
+ 18284 51
+ 1 18313
+ 18299 51
+ 5 18315
= 18316 8
= 18315 1
+ 51 18283
+ 1 18319
spec 16570 18283 16572
+ 18283 51
+ 1 18322
+ 18298 51
+ 5 18324
= 18325 8
= 18324 1
+ 51 18282
+ 1 18328
spec 16570 18282 16572
+ 18282 51
+ 1 18331
+ 18297 51
+ 5 18333
= 18334 8
= 18333 1
+ 51 18281
+ 7664 18337
+ 432 324
= 18339 9047
spec 9038 51 9039
spec 18340 18281 18341
+ 18281 51
+ 7664 18343
+ 18296 51
+ 432 18345
= 18346 1283
= 18345 1
+ 51 18280
+ 7664 18349
spec 18340 18280 18341
+ 18280 51
+ 7664 18352
+ 18295 51
+ 432 18354
= 18355 1283
= 18354 1
+ 51 18273
+ 7664 18358
spec 18340 18273 18341
+ 18273 51
+ 7664 18361
+ 433 51
+ 432 18363
= 18364 1283
+ 433 1
+ 1 433
= 18366 18367
spec 15 18273 1948
spec 18368 51 18369
refl 18362
law 18371
subst 18365 18361 18358 18370 18372
+ 18295 1
+ 432 18366
= 18374 18375
+ 1356 5
+ 18377 1
= 18378 9035
all 18379
spec 23 7664 1948
spec 18380 18273 18381
spec 18376 51 18382
subst 18357 18362 18359 18373 18383
subst 18357 18359 18349 18360 18384
refl 18353
law 18386
subst 18356 18352 18349 18385 18387
+ 18296 1
+ 432 18374
= 18389 18390
spec 18380 18280 18381
spec 18391 51 18392
subst 18348 18353 18350 18388 18393
subst 18348 18350 18337 18351 18394
refl 18344
law 18396
subst 18347 18343 18337 18395 18397
+ 18297 1
+ 432 18389
= 18399 18400
spec 18380 18281 18381
spec 18401 51 18402
subst 18336 18344 18338 18398 18403
subst 18336 18338 18328 18342 18404
refl 18332
law 18406
subst 18335 18331 18328 18405 18407
+ 18298 1
+ 5 18399
= 18409 18410
spec 22 18282 15156
spec 18411 51 18412
subst 18327 18332 18329 18408 18413
subst 18327 18329 18319 18330 18414
refl 18323
law 18416
subst 18326 18322 18319 18415 18417
+ 18299 1
+ 5 18409
= 18419 18420
spec 22 18283 15156
spec 18421 51 18422
subst 18318 18323 18320 18418 18423
subst 18318 18320 18310 18321 18424
refl 18314
law 18426
subst 18317 18313 18310 18425 18427
+ 18300 1
+ 5 18419
= 18429 18430
spec 22 18284 15156
spec 18431 51 18432
subst 18309 18314 18311 18428 18433
subst 18309 18311 18286 18312 18434
refl 18305
law 18436
subst 18308 18304 18286 18435 18437
+ 18301 1
+ 51 18429
= 18439 18440
spec 7438 18285 7439
spec 18441 51 18442
subst 18303 18305 18287 18438 18443
s 18286
= 1 18302
+ 18286 0
s 18447
+ 18301 0
s 18449
= 18450 208
add0 18286
law 18452
refl 18448
law 18454
subst 18451 18447 18286 18453 18455
addS 18286 0
law 18457
subst 18303 18448 18445 18456 18458
refl 18294
law 18460
subst 18446 18294 18445 18459 18461
= 18291 208
= 18290 1
* 324 8932
+ 5 432
+ 5 18466
+ 51 18467
* 7434 18468
= 18469 1
+ 1 18281
+ 8932 18471
+ 5 18296
+ 18468 18473
= 18474 1
+ 8931 18471
+ 51 18476
+ 18467 18473
+ 51 18478
= 18479 324
= 18478 1
+ 8930 18471
+ 1 18482
+ 18466 18473
+ 5 18484
= 18485 8
= 18484 1
+ 7664 18471
+ 1 18488
+ 432 18473
+ 5 18490
= 18491 8
spec 9034 18281 9040
refl 18489
law 18494
subst 18492 18488 18283 18493 18495
+ 18466 1
= 18497 9033
spec 22 7664 15156
spec 18498 18471 18499
subst 18487 18489 18284 18496 18500
refl 18483
law 18502
subst 18486 18482 18284 18501 18503
+ 18467 1
+ 5 18497
= 18505 18506
spec 22 8930 15156
spec 18507 18471 18508
subst 18481 18483 18285 18504 18509
refl 18477
law 18511
subst 18480 18476 18285 18510 18512
+ 18468 1
+ 51 18505
= 18514 18515
spec 7438 8931 7439
spec 18516 18471 18517
subst 18475 18477 18286 18513 18518
* 51 8932
* 1 8932
+ 18520 18521
* 51 18468
* 5 18468
+ 18523 18524
= 18525 1
+ 8932 18521
+ 18468 18524
= 18528 18514
= 18524 1
* 1 8931
+ 52 18531
* 5 18467
+ 8951 18533
= 18534 1
+ 1 18531
+ 5 18533
= 18537 8
= 18533 1
* 1 8930
+ 7664 18540
* 5 18466
+ 432 18542
= 18543 1283
* 5 8
+ 432 59
= 18545 18546
spec 73 1 8962
spec 18547 7664 18548
refl 18541
law 18550
subst 18544 18540 18280 18549 18551
spec 18547 8930 18548
subst 18539 18541 18281 18552 18553
refl 18536
law 18555
subst 18538 18531 18281 18554 18556
+ 1 18533
= 18534 18558
refl 18532
law 18560
subst 18559 52 1 8955 18561
subst 18535 18536 18471 18557 18562
spec 8961 8931 8963
subst 18530 18532 18471 18563 18564
refl 18527
law 18566
subst 18529 18521 18471 18565 18567
+ 1 18524
= 18525 18569
= 18523 1
* 51 8931
+ 1263 18572
* 51 18467
+ 1263 18574
= 18575 1
+ 51 18572
+ 51 18574
= 18578 324
= 18574 1
* 51 8930
+ 55 18581
* 51 18466
+ 255 18583
= 18584 1
+ 1 18581
+ 5 18583
= 18587 8
= 18583 1
* 51 7664
+ 55 18590
* 51 432
+ 255 18592
= 18593 1
+ 1 18590
+ 5 18592
= 18596 8
spec 56 7664 1948
refl 18595
law 18599
subst 18597 18590 7664 18598 18600
+ 1 18592
= 18593 18602
refl 18591
law 18604
subst 18603 55 1 8347 18605
subst 18594 18595 8930 18601 18606
spec 7468 1 7469
spec 7467 7664 18608
subst 18589 18591 8930 18607 18609
refl 18586
law 18611
subst 18588 18581 8930 18610 18612
+ 1 18583
= 18584 18614
refl 18582
law 18616
subst 18615 55 1 8347 18617
subst 18585 18586 8931 18613 18618
spec 7467 8930 18608
subst 18580 18582 8931 18619 18620
refl 18577
law 18622
subst 18579 18572 8931 18621 18623
+ 1 18574
= 18575 18625
refl 18573
law 18627
subst 18626 1263 51 7452 18628
subst 18576 18577 8932 18624 18629
spec 7464 8931 7470
subst 18571 18573 8932 18630 18631
refl 18522
law 18633
subst 18570 18520 8932 18632 18634
subst 18526 18527 18472 18568 18635
spec 7487 8932 8992
subst 18470 18522 18472 18636 18637
subst 18470 18472 18286 18519 18638
* 324 8138
* 7434 1277
= 18641 7485
refl 18640
law 18643
subst 18642 8138 8932 9008 18644
* 1 1277
= 18290 18646
refl 18288
law 18648
subst 18647 208 324 8354 18649
subst 18464 18640 18465 18645 18650
subst 18464 18465 18286 18639 18651
refl 18289
law 18653
subst 18463 18288 18286 18652 18654
subst 18293 18445 18294 18462 18655
subst 18293 18294 18287 18444 18656
subst 18292 18289 18287 18657 18654
+ 51 8930
* 7432 18659
+ 51 7434
+ 51 18466
* 18661 18662
= 18663 1
+ 1 18471
+ 51 18665
+ 18659 18666
+ 5 18473
+ 51 18668
+ 18662 18669
= 18670 1
+ 8930 18666
+ 51 18672
+ 18466 18669
+ 51 18674
= 18675 324
= 18674 1
+ 7664 18666
+ 1 18678
+ 432 18669
+ 5 18680
= 18681 8
= 18680 1
+ 7664 18665
+ 51 18684
+ 432 18668
+ 51 18686
= 18687 324
= 18686 1
spec 9034 18471 9040
subst 18689 18489 18284 18496 18690
refl 18685
law 18692
subst 18688 18684 18284 18691 18693
spec 18340 18665 18341
subst 18683 18685 18310 18694 18695
refl 18679
law 18697
subst 18682 18678 18310 18696 18698
spec 18498 18666 18499
subst 18677 18679 18311 18699 18700
subst 18677 18311 18286 18312 18701
refl 18673
law 18703
subst 18676 18672 18286 18702 18704
+ 18662 1
+ 51 18497
= 18706 18707
spec 7438 8930 7439
spec 18708 18666 18709
subst 18671 18673 18287 18705 18710
* 51 18659
* 324 18659
+ 18712 18713
* 51 18662
* 7434 18662
+ 18715 18716
= 18717 1
+ 18659 18713
+ 18662 18716
= 18720 18706
= 18716 1
+ 1 18280
+ 18659 18723
+ 5 18295
+ 18662 18725
= 18726 1
+ 8930 18723
+ 51 18728
+ 18466 18725
+ 51 18730
= 18731 324
= 18730 1
+ 7664 18723
+ 1 18734
+ 432 18725
+ 5 18736
= 18737 8
spec 9034 18280 9040
refl 18735
law 18740
subst 18738 18734 18471 18739 18741
spec 18498 18723 18499
subst 18733 18735 18665 18742 18743
refl 18729
law 18745
subst 18732 18728 18665 18744 18746
spec 18708 18723 18709
subst 18727 18729 18666 18747 18748
* 1 18659
+ 18712 18750
* 5 18662
+ 18715 18752
= 18753 1
+ 18659 18750
+ 18662 18752
= 18756 18706
= 18752 1
+ 52 18540
+ 8951 18542
= 18760 1
+ 1 18540
+ 5 18542
= 18763 8
refl 18762
law 18765
subst 18764 18540 18280 18549 18766
+ 1 18542
= 18760 18768
refl 18759
law 18770
subst 18769 52 1 8955 18771
subst 18761 18762 18723 18767 18772
spec 8961 8930 8963
subst 18758 18759 18723 18773 18774
refl 18755
law 18776
subst 18757 18750 18723 18775 18777
+ 1 18752
= 18753 18779
= 18715 1
+ 1263 18581
+ 1263 18583
= 18783 1
+ 51 18581
+ 51 18583
= 18786 324
refl 18785
law 18788
subst 18787 18581 8930 18610 18789
= 18783 18614
refl 18782
law 18792
subst 18791 1263 51 7452 18793
subst 18784 18785 18659 18790 18794
spec 7464 8930 7470
subst 18781 18782 18659 18795 18796
refl 18751
law 18798
subst 18780 18712 18659 18797 18799
subst 18754 18755 18724 18778 18800
spec 7487 18659 8992
subst 18722 18751 18724 18801 18802
subst 18722 18724 18666 18749 18803
refl 18719
law 18805
subst 18721 18713 18666 18804 18806
+ 1 18716
= 18717 18808
refl 18714
law 18810
subst 18809 18712 18659 18797 18811
subst 18718 18719 18667 18807 18812
* 18661 1
+ 55 7485
= 18814 18815
spec 7488 324 7489
spec 18816 18659 18817
subst 18664 18714 18667 18813 18818
subst 18664 18667 18287 18711 18819
* 208 1
s 18821
* 7432 18822
* 18661 18277
= 18824 18814
= 18277 1
+ 8930 51
+ 18466 51
= 18828 1
+ 1 9010
spec 16570 7664 16572
+ 1 9055
+ 5 9057
= 18833 8
refl 18832
law 18835
subst 18834 9055 9010 9056 18836
spec 18498 51 18499
subst 18829 18832 18830 18837 18838
subst 18829 18830 18659 18831 18839
s 8930
= 1 18828
+ 8930 0
s 18843
+ 18466 0
s 18845
= 18846 208
add0 8930
law 18848
refl 18844
law 18850
subst 18847 18843 8930 18849 18851
addS 8930 0
law 18853
subst 18829 18844 18841 18852 18854
refl 18827
law 18856
subst 18842 18827 18841 18855 18857
= 18277 208
= 18276 1
* 324 1
* 7434 5
= 18862 1
+ 55 7664
+ 255 432
= 18865 8953
refl 18864
law 18867
subst 18866 55 1 8347 18868
spec 7487 1 8992
subst 18863 18864 8930 18869 18870
= 18276 64
refl 18821
law 18873
subst 18872 208 324 8354 18874
subst 18860 18861 8930 18871 18875
refl 18822
law 18877
subst 18859 18821 8930 18876 18878
subst 18826 18841 18827 18858 18879
subst 18826 18827 18659 18840 18880
refl 18823
law 18882
subst 18825 18822 18659 18881 18883
* 1 18277
= 18278 18885
s 208
= 8825 1
+ 324 51
+ 7434 51
= 18890 1
+ 51 7522
+ 51 8329
= 18893 324
refl 18892
law 18895
subst 18894 7522 324 8328 18896
spec 7437 51 8938
subst 18891 18892 7432 18897 18898
s 324
= 1 18890
+ 324 0
s 18902
+ 7434 0
s 18904
= 18905 208
add0 324
law 18907
refl 18903
law 18909
subst 18906 18902 324 18908 18910
addS 324 0
law 18912
subst 18891 18903 18900 18911 18913
refl 18889
law 18915
subst 18901 18889 18900 18914 18916
= 8825 208
refl 18887
law 18919
subst 18918 208 324 8354 18920
subst 18888 18900 18889 18917 18921
subst 18888 18889 7432 18899 18922
* 18887 18822
refl 18924
law 18925
subst 18886 18887 7432 18923 18926
subst 18279 18823 18660 18884 18927
subst 18279 18660 18287 18820 18928
subst 18279 18287 18289 18658 18929
subst 18275 208 5 6732 18930
mp 18269 18270 18931
intro 18932
mp 18266 1948 18933
intro 18934
gen 18935
mp 211 6725 18936
intro 18937
dne 18938
intro 18939
gen 18940
mp 440 18260 18941
intro 18942
spec 213 1 1948
mp 207 18944 4845
intro 18945
gen 18946
mp 431 18943 18947
intro 18948
imp 418 89
all 18950
= 13877 17
imp 18952 89
all 18953
imp 18954 89
imp 18955 89
imp 702 18956
imp 18957 89
imp 18958 89
all 18959
imp 18960 89
* 208 5
spec 408 18962 1948
spec 18961 17 18963
imp 710 89
all 18965
imp 18966 89
spec 18965 1 1948
imp 13884 710
* 470 1
+ 18970 5
= 18971 601
imp 18972 89
all 18973
imp 18974 89
imp 18975 89
imp 11700 18976
imp 18977 89
imp 18978 11709
all 18979
= 411 608
imp 18981 89
all 18982
imp 18983 89
imp 18984 89
imp 279 18985
imp 18986 89
= 608 281
imp 18988 89
all 18989
imp 18990 89
imp 18991 89
imp 279 18992
imp 18993 89
imp 18987 18994
all 18995
all 18996
spec 422 127 1948
spec 18997 17 18998
spec 18980 5 18999
spec 18969 1 19000
mp 418 19001 1948
mp 288 18968 19002
intro 19003
mp 18967 1948 19004
intro 19005
gen 19006
mp 18951 18964 19007
intro 19008
dne 19009
gen 19010
gen 19011
gen 19012
mp 429 18949 19013
intro 19014
mp 417 1948 14023
intro 19016
dne 19017
mp 279 1948 19018
mp 415 1948 1948
intro 19020
intro 19021
mp 417 1948 19022
intro 19023
dne 19024
spec 553 1 1948
= 1 14036
subst 19027 411 142 1948 14044
subst 4555 411 281 14045 19028
mp 282 19026 19029
intro 19030
mp 555 1948 19031
intro 19032
gen 19033
mp 414 19025 19034
intro 19035
dne 19036
mp 285 19019 19037
intro 19038
intro 19039
gen 19040
gen 19041
gen 19042
gen 19043
mp 423 19015 19044
intro 19045
= 397 183
imp 19047 89
all 19048
imp 19049 89
imp 19050 89
imp 395 19051
imp 19052 89
imp 19053 89
all 19054
imp 19055 89
imp 407 19056
all 19057
= 6737 0
imp 19059 89
all 19060
imp 19061 89
imp 19062 89
imp 6736 19063
imp 19064 89
imp 19065 89
all 19066
imp 19067 89
ind 407
+ 58 0
= 19070 0
imp 19071 89
all 19072
imp 19073 89
imp 19074 89
imp 328 19075
imp 19076 89
spec 19066 0 1948
mp 328 1948 17548
* 208 0
+ 19080 0
= 19081 0
spec 19072 0 1948
* 6 0
+ 19084 0
= 19085 1
mul0 208
law 19087
add0 19080
law 19089
subst 19086 19080 0 19088 19090
mp 19082 19083 19091
intro 19092
mp 19074 19079 19093
intro 19094
mp 19077 19078 19095
intro 19096
mp 19068 19069 19097
+ 657 5
= 19099 391
imp 19100 89
all 19101
imp 19102 89
imp 19103 89
imp 3612 19104
imp 19105 89
imp 19106 89
all 19107
imp 19108 89
mp 401 1948 1948
intro 19110
intro 19111
mp 403 1948 19112
intro 19113
dne 19114
+ 10325 5
= 19116 647
imp 19117 89
all 19118
imp 19119 89
imp 19120 89
imp 6763 19121
imp 19122 89
imp 19123 89
all 19124
imp 19125 89
= 6 391
imp 19127 89
= 8759 647
imp 19129 89
all 19130
imp 19131 89
+ 657 183
= 19133 391
imp 19134 89
all 19135
imp 19136 89
imp 19137 89
imp 19132 19138
imp 19139 89
spec 19124 6 1948
imp 9902 89
imp 19142 8855
imp 2347 19143
spec 225 6 1948
spec 19144 391 19145
mp 13236 19146 1948
mp 19128 19147 1948
mp 19132 1948 19148
+ 396 6
= 19150 183
spec 19135 1 1948
+ 654 183
= 19153 1
s 397
s 14066
= 19156 208
refl 19155
law 19158
subst 19157 397 17 1948 19159
addS 396 5
law 19161
subst 19154 19155 183 19160 19162
mp 19151 19152 19163
intro 19164
mp 19137 19149 19165
intro 19166
mp 19140 19141 19167
intro 19168
mp 19126 1948 19169
intro 19170
+ 657 0
= 19172 391
imp 19173 89
all 19174
imp 19175 89
imp 19176 89
imp 4506 19177
imp 19178 89
spec 19124 0 1948
spec 328 127 1948
mp 4506 1948 19181
* 391 208
+ 19183 0
= 19184 183
spec 19174 208 1948
+ 14482 0
= 19187 1
+ 396 391
= 14329 1
+ 64 1
+ 64 183
= 19191 19192
= 1 647
= 1 183
refl 6
law 19196
subst 19195 6 391 1948 19197
refl 391
law 19199
subst 19194 391 6 19198 19200
+ 58 6
refl 19202
law 19203
subst 19193 6 391 19201 19204
subst 19190 19150 183 19163 19205
mulS 391 1
law 19207
add0 19183
law 19209
subst 19188 19183 19189 19208 19210
subst 19188 19189 183 19206 19211
mp 19185 19186 19212
intro 19213
mp 19176 19182 19214
intro 19215
mp 19179 19180 19216
intro 19217
mp 19126 1948 19218
intro 19219
mp 19128 19171 19220
intro 19221
dne 19222
mp 19126 1948 19223
intro 19224
gen 19225
mp 400 19115 19226
intro 19227
dne 19228
intro 19229
mp 403 1948 14221
intro 19231
dne 19232
mp 395 19230 19233
mp 19109 1948 19234
intro 19235
gen 19236
mp 406 1948 19237
intro 19238
dne 19239
intro 19240
gen 19241
mp 19058 19098 19242
gen 19243
mp 409 19046 19244
intro 19245
imp 8860 376
imp 337 19247
all 19248
imp 19249 380
imp 19250 89
imp 19251 89
imp 337 19252
imp 19253 89
imp 19254 89
all 19255
imp 19256 89
imp 388 19257
all 19258
imp 1478 376
imp 337 19260
all 19261
imp 19262 215
imp 19263 89
imp 19264 89
imp 337 19265
imp 19266 89
imp 19267 89
all 19268
imp 19269 89
ind 388
= 59 183
imp 19272 89
all 19273
imp 19274 89
imp 1478 19275
imp 337 19276
all 19277
imp 117 89
imp 19278 19279
imp 19280 89
imp 19281 89
imp 328 19282
imp 19283 89
spec 19268 208 1948
= 324 0
imp 19286 89
all 19287
imp 19288 89
spec 196 0 1948
spec 2082 1 2083
spec 2081 0 19291
mp 337 19292 1948
mp 1478 19293 1948
mp 19289 19290 19294
intro 19295
dne 19296
intro 19297
intro 19298
gen 19299
mp 19278 1948 19300
mp 117 19301 13859
intro 19302
mp 19281 19079 19303
intro 19304
mp 19284 19285 19305
intro 19306
mp 19270 19271 19307
= 8 647
imp 19309 89
all 19310
imp 19311 89
imp 19312 376
imp 337 19313
all 19314
imp 19315 7965
imp 19316 89
imp 19317 89
imp 337 19318
imp 19319 89
imp 19320 89
all 19321
imp 19322 89
* 5 183
= 324 19324
imp 19325 89
all 19326
imp 19327 89
* 17 391
= 59 19329
imp 19330 89
all 19331
imp 19332 89
imp 8860 19333
imp 337 19334
all 19335
= 128 19324
imp 19337 89
all 19338
imp 19339 89
imp 19340 89
imp 19336 19341
imp 19342 89
imp 19343 89
imp 19328 19344
imp 19345 89
spec 19321 9002 1948
spec 344 1 1948
spec 343 6 19348
mp 337 19349 1948
spec 328 5 1948
mp 4865 19350 19351
mp 19328 1948 19352
imp 19195 89
spec 2813 183 2815
imp 456 505
imp 337 19356
spec 19357 1 1948
mp 337 19358 1948
spec 359 17 3613
spec 224 183 11374
mp 8860 19361 1948
mp 19354 19362 1948
mp 395 19360 19363
mp 372 19359 19364
mp 376 19355 19365
mp 19333 1948 19366
intro 19367
= 64 19324
spec 19331 5 1948
= 2912 19329
subst 917 1 183 1948 2389
* 1 391
= 396 19373
spec 66 183 1948
spec 19374 5 19375
subst 19371 183 1 19372 19376
mp 19369 19370 19377
intro 19378
mp 19333 1948 19379
intro 19380
mp 19354 19368 19381
intro 19382
dne 19383
intro 19384
intro 19385
gen 19386
mp 19336 1948 19387
= 8 19324
imp 19389 89
all 19390
imp 19391 89
spec 11447 1 11448
spec 14702 9002 19393
mp 136 19394 1948
spec 367 1 1948
spec 366 6 19396
mp 4865 19397 19351
mp 19392 19395 19398
mp 19340 19388 19399
intro 19400
mp 19343 19353 19401
intro 19402
mp 19346 19347 19403
intro 19404
intro 19405
mp 136 1948 1948
intro 19407
intro 19408
mp 381 1948 19409
intro 19410
dne 19411
mp 136 19406 19412
intro 19413
mp 379 1948 1948
intro 19415
intro 19416
mp 381 1948 19417
intro 19418
dne 19419
mp 379 19414 19420
intro 19421
mp 382 1948 1948
intro 19423
intro 19424
mp 384 1948 19425
intro 19426
dne 19427
mp 382 19422 19428
intro 19429
mp 384 1948 13202
intro 19431
dne 19432
mp 337 19430 19433
intro 19434
mp 385 19435 1948
mp 19323 1948 19436
intro 19437
gen 19438
mp 387 1948 19439
intro 19440
dne 19441
intro 19442
gen 19443
mp 19259 19308 19444
gen 19445
mp 390 19246 19446
intro 19447
+ 2828 1
= 19449 69
imp 19450 89
all 19451
imp 19452 89
= 25 2828
imp 19454 89
all 19455
imp 19456 89
= 128 15975
imp 19458 89
all 19459
imp 19460 89
+ 15975 1
= 19462 5
imp 19463 89
all 19464
imp 19465 89
imp 19466 136
imp 19461 19467
spec 14703 8951 14704
spec 19468 59 19469
= 5 8951
imp 1736 136
spec 125 5 1948
spec 19472 8951 19473
= 1 2828
refl 8951
law 19476
subst 19475 8951 5 7853 19477
mp 19471 19474 19478
mp 19457 19470 19479
= 19462 163
imp 19481 89
all 19482
imp 19483 89
imp 337 19484
imp 3505 19485
= 162 1624
imp 19487 89
all 19488
imp 19489 89
imp 123 19490
imp 8031 19491
all 19492
spec 7959 5 7960
spec 19493 51 19494
spec 19486 1 19495
mp 3501 19496 3527
mp 337 19497 1948
mp 19453 19480 19498
intro 19499
gen 19500
gen 19501
mp 368 19448 19502
intro 19503
+ 9904 1
= 19505 8329
imp 19506 89
all 19507
imp 19508 89
= 6248 18
imp 19510 89
all 19511
imp 19512 89
imp 19513 14700
all 19514
spec 181 5 1948
spec 19515 1 19516
spec 179 51 19517
= 184 8329
imp 19519 89
all 19520
imp 19521 89
= 19505 183
imp 19523 89
all 19524
imp 19525 89
+ 8668 1
= 19527 391
imp 19528 89
all 19529
imp 19530 89
= 19527 5
imp 19532 89
all 19533
imp 19534 89
imp 2347 19535
imp 19531 19536
+ 8670 1
= 19538 17
imp 19539 89
all 19540
imp 19541 89
= 19538 5
imp 19543 89
all 19544
imp 19545 89
imp 123 19546
imp 19542 19547
all 19548
spec 140 8329 1948
spec 19549 6 19550
spec 19537 7522 19551
= 8329 6
imp 9906 19535
spec 125 8329 1948
spec 19554 6 19555
subst 19195 6 7434 9918 19197
subst 9906 7434 6 19557 9903
mp 19553 19556 19558
mp 19526 19552 19559
= 7 8329
imp 19561 89
all 19562
imp 19563 89
spec 7772 7522 7777
mp 188 19565 1948
= 208 7522
spec 8322 7522 8323
subst 8330 7522 324 8328 8344
subst 8321 324 7522 19569 8354
mp 19567 19568 19570
mp 19564 19566 19571
mp 19522 19560 19572
mp 19509 19518 19573
intro 19574
gen 19575
gen 19576
mp 361 19504 19577
intro 19578
= 1626 441
imp 19580 89
all 19581
imp 19582 89
* 127 64
= 19584 69
spec 19581 64 1948
* 142 2796
= 19587 1
* 346 5
* 1624 17
= 19590 2912
refl 19589
law 19592
subst 19591 346 17 1948 19593
= 1 19590
spec 3432 5 3433
subst 19595 19589 19584 19596 19593
subst 19588 19589 69 19594 19597
mp 19585 19586 19598
intro 19599
mp 19583 1948 19600
intro 19601
gen 19602
mp 349 1948 19603
intro 19604
dne 19605
intro 19606
gen 19607
gen 19608
gen 19609
mp 358 19579 19610
intro 19611
+ 1263 1
= 19613 69
imp 19614 89
all 19615
imp 19616 89
= 19613 5
imp 19618 89
all 19619
imp 19620 89
imp 19621 337
imp 1267 19622
spec 2082 1263 2083
spec 19623 59 19624
= 51 1263
imp 6849 337
spec 125 51 1948
spec 19627 1263 19628
mp 19626 19629 9119
mp 1267 19625 19630
= 19613 163
imp 19632 89
all 19633
imp 19634 89
imp 337 19635
imp 582 19636
= 14750 1624
imp 19638 89
all 19639
imp 19640 89
imp 123 19641
imp 452 19642
all 19643
spec 14765 5 14766
spec 19644 51 19645
spec 19637 1 19646
mp 333 19647 1948
mp 337 19648 1948
mp 19617 19631 19649
intro 19650
intro 19651
gen 19652
gen 19653
mp 345 19612 19654
intro 19655
gen 4871
mp 329 19656 19657
intro 19658
= 51 262
imp 19660 89
all 19661
imp 19662 89
imp 19663 89
imp 260 19664
imp 19665 89
= 51 281
imp 19667 89
all 19668
imp 19669 89
imp 19670 89
imp 279 19671
imp 19672 89
= 51 300
imp 19674 89
all 19675
imp 19676 89
imp 19677 89
imp 298 19678
imp 19679 89
imp 19673 19680
imp 273 19681
all 19682
all 19683
imp 19666 89
imp 19684 19685
imp 19686 89
imp 19687 89
imp 19666 19688
imp 19689 89
imp 19690 89
all 19691
imp 19692 89
spec 321 51 1948
s 1263
= 254 19695
imp 19696 89
all 19697
imp 19698 89
* 1 19695
+ 19700 51
= 51 19701
imp 19702 89
all 19703
imp 19704 89
imp 19705 89
imp 19699 19706
imp 19707 89
* 183 51
s 19709
= 7 19710
imp 19711 89
all 19712
imp 19713 89
* 1 19710
+ 19715 5
= 51 19716
imp 19717 89
all 19718
imp 19719 89
imp 19720 89
imp 19714 19721
imp 19722 89
* 292 51
s 19724
= 291 19725
imp 19726 89
all 19727
imp 19728 89
* 1 19725
+ 19730 289
= 51 19731
imp 19732 89
all 19733
imp 19734 89
imp 19735 89
imp 19729 19736
imp 19737 89
imp 19723 19738
imp 273 19739
all 19740
all 19741
imp 19708 89
imp 19742 19743
imp 19744 89
imp 19745 89
imp 19708 19746
imp 19747 89
spec 19691 51 1948
= 7400 19695
spec 19697 0 1948
= 1 19695
= 19695 1
= 19695 208
refl 19695
law 19755
subst 19754 1263 51 7452 19756
subst 19753 253 6983 7004 19757
subst 19752 19695 6983 19758 19756
subst 7403 6983 19695 19759 7415
mp 19750 19751 19760
intro 19761
mp 19699 1948 19762
* 0 19695
+ 19764 51
= 51 19765
spec 19703 0 1948
= 1 19765
= 19765 1
+ 0 51
spec 3 51 1948
= 19765 7522
= 19764 1
* 0 6983
spec 49 6983 1948
= 19764 48
refl 19764
law 19777
subst 19776 19695 6983 19758 19778
subst 19773 19774 0 19775 19779
refl 19765
law 19781
subst 19772 19764 0 19780 19782
subst 19769 19770 51 19771 19783
subst 19768 19765 51 19784 19782
mp 19766 19767 19785
intro 19786
mp 19705 19763 19787
intro 19788
mp 19708 1948 19789
mp 19742 1948 13287
mp 19708 19791 19789
intro 19792
mp 19745 19790 19793
intro 19794
mp 19748 19749 19795
intro 19796
mp 19693 19694 19797
intro 19798
mp 323 19659 19799
intro 19800
mp 219 11375 6488
spec 19472 1 19473
subst 917 1 5 1948 2389
mp 119 19803 19804
mp 123 1948 19805
intro 19806
mp 939 19802 19807
intro 19808
gen 19809
gen 19810
mp 252 19801 19811
intro 19812
= 236 235
= 235 3276
imp 19815 3680
imp 7934 19816
= 3276 236
imp 19818 1735
imp 14700 19819
all 19820
spec 241 5 1948
spec 19821 17 19822
spec 19817 1 19823
mp 468 19824 7969
* 127 6
= 1 19826
refl 235
law 19828
subst 19827 235 236 1948 19829
mp 19814 19825 19830
subst 1394 5 17 19831 3242
mp 37 1948 19832
intro 19833
= 3276 235
imp 19835 10337
imp 147 19836
* 142 208
= 19838 236
imp 19839 4311
imp 6267 19840
all 19841
spec 241 17 1948
spec 19842 5 19843
spec 19837 1 19844
mp 132 19845 1948
mp 237 19846 1948
mp 37 1948 19847
intro 19848
mp 7964 19834 19849
intro 19850
dne 19851
intro 19852
gen 19853
gen 19854
gen 19855
mp 245 19813 19856
intro 19857
= 9002 0
= 142 143
= 1 8674
refl 4033
law 19862
subst 19861 4033 127 4035 19863
subst 19860 0 1 4843 19864
subst 6357 128 17 1948 19865
intro 19866
= 19191 0
= 15813 0
imp 19869 206
spec 233 64 1948
spec 19870 1 19871
+ 2796 5
= 19873 1
= 1 19324
mulS 1 5
law 19876
refl 9002
law 19878
subst 19875 9002 19191 19877 19879
subst 19874 9002 0 1948 19880
mp 19868 19872 19881
mp 206 19867 19882
intro 19883
+ 19826 9002
+ 19826 0
= 19885 19886
+ 1 19324
= 19888 7410
= 19324 0
imp 19889 19890
+ 1 19329
= 19892 13
= 19329 5
imp 19893 19894
all 19895
spec 46 9002 1948
spec 19896 0 19897
spec 19891 19826 19898
* 142 183
+ 19900 19324
= 19901 1
* 128 6
* 6115 183
= 19904 1
* 17 6
* 127 183
= 19907 1
+ 19900 0
= 1 19909
add0 19826
law 19911
refl 19886
law 19913
subst 19910 19886 19826 19912 19914
= 1 19900
refl 19826
law 19917
subst 19916 19826 19906 1948 19918
subst 19908 19826 19886 19915 19919
* 1 183
= 19904 19921
refl 19903
law 19923
subst 19922 128 17 1948 19924
subst 19905 19906 19886 19920 19925
+ 3013 127
+ 64 19927
+ 1 19928
= 1 19904
* 5767 7434
+ 5 142
* 19932 9881
= 19933 1
+ 1 64
+ 19935 19927
+ 17799 1
+ 5 15813
= 19937 19938
spec 22 64 15156
spec 19939 19927 19940
* 1 7434
* 127 7434
+ 19942 19943
* 5 9881
* 142 9881
+ 19945 19946
= 19947 1
+ 19935 19943
+ 17799 19946
= 19950 19937
= 19946 1
+ 127 3013
spec 5351 3013 5352
+ 15975 163
+ 2860 161
= 19956 1
+ 127 163
+ 142 161
= 19959 143
refl 19958
law 19961
subst 19960 163 3013 3326 19962
= 19956 8653
spec 53 127 1948
refl 19955
law 19966
subst 19964 15975 127 19965 19967
subst 19957 19958 19953 19963 19968
* 142 324
+ 2860 1626
= 19970 19971
spec 17866 51 17867
spec 19972 5 19973
subst 19952 19955 19953 19969 19974
subst 19952 19953 19927 19954 19975
refl 19949
law 19977
subst 19951 19943 19927 19976 19978
+ 1 19946
= 19947 19980
= 19945 1
+ 52 64
+ 8951 2796
+ 1 2796
= 19984 19985
refl 19983
law 19987
subst 19986 52 1 8955 19988
spec 8961 5 8963
subst 19982 19983 19935 19989 19990
refl 19944
law 19992
subst 19981 19942 19935 19991 19993
subst 19948 19949 19936 19979 19994
* 19932 1
+ 59 1626
= 19996 19997
spec 79 127 15277
spec 19998 7434 19999
subst 19934 19944 19936 19995 20000
subst 19934 19936 19929 19941 20001
* 5767 6
* 19932 183
= 20004 19996
refl 20003
law 20006
subst 20005 6 7434 9918 20007
spec 5351 1 5352
subst 19922 128 5767 20009 19924
subst 19905 20003 19931 20008 20010
subst 19905 19931 19929 20002 20011
subst 19930 19903 19929 20012 19924
+ 19927 19935
+ 1856 142
+ 20015 17799
= 20016 1
+ 64 127
+ 1 20018
+ 3013 20019
+ 2796 142
+ 5 20021
+ 1856 20022
= 20023 1
+ 3013 20018
+ 1 20025
+ 1856 20021
+ 5 20027
= 20028 8
+ 1856 15813
+ 2796 8497
= 20030 20031
spec 17987 64 17988
spec 20032 127 20033
refl 20026
law 20035
subst 20029 20025 19928 20034 20036
spec 17987 1 17988
spec 17043 20018 20038
subst 20024 20026 19929 20037 20039
+ 127 19935
+ 3013 20041
+ 142 17799
+ 1856 20043
= 20044 8497
= 20043 1
+ 127 64
+ 1 20047
+ 142 2796
+ 5 20049
= 20050 8
spec 5351 64 5352
refl 20048
law 20053
subst 20051 20047 20018 20052 20054
spec 10003 64 15589
subst 20046 20048 20019 20055 20056
refl 20042
law 20058
subst 20045 20041 20019 20057 20059
+ 20015 1
+ 1856 143
= 20061 20062
+ 2971 5
+ 20064 1
= 20065 17983
all 20066
spec 23 3013 1948
spec 20067 127 20068
spec 20063 19935 20069
subst 20017 20042 20020 20060 20070
subst 20017 20020 19929 20040 20071
+ 19927 9002
+ 20015 19324
= 20074 20061
= 19324 1
= 19324 59
subst 20077 6 7434 9918 19879
subst 20076 19942 19935 19991 20078
refl 20073
law 20080
subst 20075 9002 19935 20079 20081
= 19901 19888
= 19900 1
= 19900 1626
subst 20085 6 7434 9918 19918
subst 20084 19943 19927 19976 20086
refl 19885
law 20088
subst 20083 19826 19927 20087 20089
subst 19902 20073 20014 20082 20090
subst 19902 20014 19929 20072 20091
subst 19902 19929 19903 20013 20092
subst 19902 19903 19886 19926 20093
mp 19887 19899 20094
mp 19859 19884 20095
mp 10337 1948 20096
intro 20097
gen 20098
mp 131 1948 20099
intro 20100
dne 20101
intro 20102
intro 20103
gen 20104
gen 20105
gen 20106
mp 242 19858 20107
intro 20108
+ 5 208
= 20110 0
= 208 0
imp 20111 20112
imp 232 20113
all 20114
= 7410 0
imp 20116 4821
ind 232
mp 20117 20118 4837
= 9 0
nz 8
law 20121
s 18
= 20123 1
+ 17 6
= 1 20125
addS 5 1
law 20127
refl 20110
law 20129
subst 20126 20110 9 20128 20130
subst 20124 20110 0 1948 20131
mp 20120 20122 20132
intro 20133
dne 20134
intro 20135
intro 20136
gen 20137
mp 20115 20119 20138
gen 20139
mp 234 20109 20140
intro 20141
spec 7775 1 7776
spec 3626 5 20143
spec 12206 1 12207
mp 123 20145 1948
mp 202 20146 1948
mp 201 20144 20147
mp 219 20148 1948
mp 8233 8234 20149
intro 20150
dne 20151
intro 20152
intro 20153
gen 20154
gen 20155
mp 230 20142 20156
intro 20157
mp 207 18944 1948
spec 1327 1 1948
+ 647 5
= 20161 1
= 1 148
refl 150
law 20164
subst 20163 150 17 1948 20165
subst 1506 17 150 20166 4879
= 20161 143
+ 51 5767
+ 127 208
+ 142 6
= 1 20171
= 20171 1
+ 142 7434
= 20174 1
+ 51 6115
= 20176 324
refl 9999
law 20178
subst 20177 128 5767 20009 20179
spec 9892 1 9898
subst 20175 9999 20169 20180 20181
= 20171 143
refl 20170
law 20184
subst 20183 208 324 8354 20185
subst 20173 9998 20169 20182 20186
subst 20172 20170 20169 20187 20185
+ 8639 1
+ 8641 5
= 20190 1
+ 8641 1
= 20192 9891
spec 7438 127 7439
spec 20193 1 20194
subst 20191 9999 20169 20180 20195
= 20161 13
refl 751
law 20198
subst 20197 391 8639 8686 20199
subst 20162 20189 20169 20196 20200
subst 20162 20169 20170 20188 20201
subst 20168 208 5 6732 20202
subst 20162 150 17 20167 20203
mp 3621 20160 20204
intro 20205
mp 1329 1948 20206
intro 20207
gen 20208
mp 211 20159 20209
intro 20210
dne 20211
mp 3624 1948 20212
intro 20213
= 127 128
= 1 4033
refl 9644
law 20217
subst 20216 9644 17 9646 20218
subst 20215 0 1 4843 20219
subst 4289 25 5 1948 20220
mp 37 1948 20221
intro 20222
dne 20223
mp 3624 1948 20224
intro 20225
mp 207 20214 20226
intro 20227
dne 20228
mp 3624 1948 20229
intro 20230
gen 20231
mp 122 1948 20232
intro 20233
dne 20234
intro 20235
intro 20236
gen 20237
gen 20238
mp 226 20158 20239
intro 20240
= 8 183
imp 20242 89
all 20243
imp 20244 89
imp 1271 20245
all 20246
imp 221 20247
all 20248
imp 112 89
imp 20250 1478
all 20251
ind 221
mp 112 1948 4774
intro 20254
dne 20255
intro 20256
gen 20257
mp 20252 20253 20258
spec 190 1 1948
spec 189 17 20260
spec 7966 1 1948
imp 721 4530
spec 190 17 1948
spec 20263 1 20264
mp 136 20265 1948
subst 2232 208 5 6732 20266
mp 3624 1948 20267
intro 20268
mp 380 20262 20269
mp 372 20261 20270
subst 19312 208 5 6732 20271
mp 3536 1948 20272
intro 20273
gen 20274
mp 211 20159 20275
intro 20276
dne 20277
mp 20245 1948 20278
intro 20279
spec 112 6 1948
subst 8860 0 1 4843 20281
mp 20245 1948 20282
intro 20283
mp 207 20280 20284
intro 20285
dne 20286
intro 20287
gen 20288
intro 20289
gen 20290
mp 20249 20259 20291
mp 222 20241 20292
intro 20293
imp 20112 89
= 6 208
imp 20296 89
all 20297
imp 20298 89
imp 20295 20299
imp 213 20300
all 20301
imp 4821 89
= 0 208
imp 20304 89
all 20305
imp 20306 89
imp 20303 20307
ind 213
mp 4821 1948 3652
intro 20310
dne 20311
intro 20312
mp 20308 20309 20313
= 208 208
spec 20297 1 1948
refl 208
law 20317
mp 20315 20316 20318
intro 20319
intro 20320
intro 20321
gen 20322
mp 20302 20314 20323
mp 214 20294 20324
intro 20325
mp 201 20144 1948
spec 125 1 1948
spec 124 5 20328
subst 1394 5 1 1948 3242
mp 917 20329 20330
mp 219 20327 20331
mp 8233 8234 20332
intro 20333
intro 20334
gen 20335
gen 20336
mp 205 20326 20337
intro 20338
nz 1
law 20340
= 20110 5267
+ 1 6
= 20343 7410
= 6 0
imp 20344 20345
+ 1 183
= 20347 13
= 183 5
imp 20348 20349
all 20350
spec 46 208 1948
spec 20351 0 20352
spec 20346 5 20353
= 20125 1
= 1 9644
refl 5267
law 20357
subst 20356 5267 5 5269 20358
subst 17559 5 5267 20359 1948
+ 17 7434
= 20361 1
spec 9831 1 9837
subst 20362 7436 17556 17566 20363
= 20125 25
subst 20365 208 324 8354 20130
subst 20355 16569 17556 20364 20366
subst 20355 17556 7 17577 20367
subst 20355 7 5267 20360 20368
mp 20342 20354 20369
mp 20112 20341 20370
mp 89 1948 20371
intro 20372
gen 20373
mp 194 1948 20374
intro 20375
dne 20376
intro 20377
gen 20378
mp 197 20339 20379
intro 20380
spec 4561 1 1948
+ 391 5
= 20383 208
= 1 150
refl 25
law 20386
subst 20385 25 5 1948 20387
subst 1394 5 25 20388 3242
= 20383 1
+ 51 42
s 25
= 1 9819
= 9819 1
+ 42 51
= 9825 1
+ 1 9881
spec 16570 17 16572
+ 1 9904
= 9839 8
refl 20399
law 20401
subst 20400 9904 9881 17931 20402
+ 5732 1
= 20404 9833
spec 22 17 15156
spec 20405 51 20406
subst 20396 20399 20397 20403 20407
subst 20396 20397 20391 20398 20408
s 42
= 1 9825
+ 42 0
s 20412
= 9858 208
add0 42
law 20415
refl 20413
law 20417
subst 20414 20412 42 20416 20418
addS 42 0
law 20420
subst 20396 20413 20410 20419 20421
refl 20395
law 20423
subst 20411 20395 20410 20422 20424
= 9819 208
refl 20392
law 20427
subst 20426 25 42 5770 20428
subst 20394 20410 20395 20425 20429
subst 20394 20395 20391 20409 20430
subst 20393 20392 20391 20431 20428
+ 8639 5
= 20433 1
= 9884 324
refl 9830
law 20436
subst 20435 25 42 5770 20437
= 20189 9999
spec 7438 17 7439
spec 20439 1 20440
subst 20434 9830 20391 20438 20441
= 20383 13
refl 184
law 20444
subst 20443 183 9881 17944 20445
subst 20390 17567 20391 20442 20446
subst 20390 20391 20392 20432 20447
subst 20384 25 5 20389 20448
mp 185 20382 20449
intro 20450
mp 4563 1948 20451
intro 20452
gen 20453
mp 122 1948 20454
intro 20455
dne 20456
intro 20457
gen 20458
gen 20459
mp 191 20381 20460
intro 20461
spec 145 1 1948
+ 128 5
= 20464 18
= 6248 128
= 6115 127
imp 20466 20467
= 12747 8
= 12746 5
imp 20469 20470
all 20471
spec 40 128 1948
spec 20472 17 20473
spec 20468 5 20474
+ 6115 17
= 20476 1
+ 1 5732
+ 148 5
= 1 20479
= 20479 1
+ 6034 5
= 20482 1
+ 5 5767
spec 32 127 15446
+ 17 6115
= 20486 25
refl 9833
law 20488
subst 20487 128 5767 20009 20489
spec 9847 1 9851
subst 20483 9833 20484 20490 20491
subst 20483 20484 20478 20485 20492
= 20479 13
refl 174
law 20495
subst 20494 150 5732 6059 20496
subst 20481 20404 20478 20493 20497
subst 20480 174 20478 20498 20496
+ 5767 5
+ 19932 17
= 20501 1
+ 1 150
+ 5 148
= 20504 8
refl 20503
law 20506
subst 20505 150 5732 6059 20507
+ 19932 1
= 20509 10002
spec 22 127 15156
spec 20510 5 20511
subst 20502 20503 20478 20508 20512
= 20476 42
refl 20464
law 20515
subst 20514 128 5767 20009 20516
subst 20477 20500 20478 20513 20517
subst 20477 20478 174 20499 20518
subst 20477 174 18 1948 20519
mp 20465 20475 20520
mp 129 20463 20521
intro 20522
mp 147 1948 20523
intro 20524
gen 20525
mp 177 1948 20526
intro 20527
dne 20528
intro 20529
gen 20530
gen 20531
gen 20532
mp 182 20462 20533
intro 20534
= 8580 161
imp 20536 89
all 20537
imp 20538 89
= 8592 3280
imp 20540 89
all 20541
imp 20542 89
+ 3013 1626
+ 3280 20544
= 20545 161
spec 20541 20544 1948
+ 1856 64
+ 8445 20548
= 20549 2797
= 1 15007
refl 564
law 20552
subst 20551 564 142 1948 20553
subst 2668 142 564 20554 4684
* 15007 5
+ 1856 20556
+ 8445 20557
* 15007 1
= 20558 20559
= 1 6115
refl 128
law 20562
subst 20561 128 17 1948 20563
subst 1506 17 128 20564 4879
= 20558 1
+ 3013 2971
+ 3297 20567
+ 64 20568
* 564 128
* 15007 6115
= 1 20571
= 20571 1
+ 5 457
* 20574 5767
+ 17 601
* 20576 19932
= 20577 1
+ 64 3013
+ 3297 2971
+ 20579 20580
+ 2796 1856
+ 5483 2981
+ 20582 20583
= 20584 1
+ 3013 20580
+ 64 20586
+ 1856 20583
+ 2796 20588
= 20589 15813
+ 1856 15088
+ 5483 8497
= 20591 20592
spec 17987 3297 17988
spec 20593 2971 20594
refl 20587
law 20596
subst 20590 20586 20568 20595 20597
+ 20582 1
= 20599 20031
spec 15922 3013 15923
spec 20600 20580 20601
subst 20585 20587 20569 20598 20602
* 5 5767
* 457 5767
+ 20604 20605
* 17 19932
* 601 19932
+ 20607 20608
= 20609 1
+ 20579 20605
+ 20582 20608
= 20612 20599
= 20608 1
+ 1593 3280
+ 3136 8445
= 20616 1
+ 3297 3280
+ 5483 8445
= 20619 15088
spec 15650 127 15651
refl 20618
law 20622
subst 20620 3280 2971 20621 20623
+ 1 8445
= 20616 20625
refl 20615
law 20627
subst 20626 1593 3297 15652 20628
subst 20617 20618 20580 20624 20629
* 601 8
+ 3136 2445
= 20631 20632
spec 6539 1 6540
spec 20633 127 20634
subst 20614 20615 20580 20630 20635
refl 20611
law 20637
subst 20613 20605 20580 20636 20638
+ 1 20608
= 20609 20640
= 20607 1
+ 59 3013
+ 69 1856
= 20644 8498
refl 20643
law 20646
subst 20645 59 64 7830 20647
spec 15221 1 15222
spec 72 127 20649
subst 20642 20643 20579 20648 20650
refl 20606
law 20652
subst 20641 20604 20579 20651 20653
subst 20610 20611 20581 20639 20654
* 20576 1
+ 70 2445
= 20656 20657
* 150 1
+ 346 59
= 20659 20660
all 20661
spec 80 5 1948
spec 20662 457 20663
spec 20658 5767 20664
subst 20578 20606 20581 20655 20665
subst 20578 20581 20569 20603 20666
* 20574 128
* 20576 6115
= 20669 20656
refl 20668
law 20671
subst 20670 128 5767 20009 20672
* 1 6115
= 20571 20674
spec 5839 5 5840
refl 20570
law 20677
subst 20675 564 20574 20676 20678
subst 20573 20668 20575 20673 20679
subst 20573 20575 20569 20667 20680
subst 20572 20570 20569 20681 20678
+ 3297 3013
+ 64 20683
+ 2971 20684
+ 5483 1856
+ 2796 20686
+ 2981 20687
= 20688 1
+ 2971 20683
+ 64 20690
+ 2981 20686
+ 2796 20692
= 20693 15813
= 20692 1
+ 2971 3013
+ 3297 20696
+ 2981 1856
+ 5483 20698
= 20699 15088
+ 2981 1
+ 1 2981
= 20701 20702
spec 15 2971 1948
spec 20703 3013 20704
refl 20697
law 20706
subst 20700 20696 20567 20705 20707
+ 2981 15088
+ 5483 20701
= 20709 20710
+ 3085 8
+ 3085 1
+ 5 20713
= 20712 20714
all 20715
spec 34 2971 1948
spec 20716 3297 20717
spec 20711 3013 20718
subst 20695 20697 20568 20708 20719
refl 20691
law 20721
subst 20694 20690 20568 20720 20722
+ 2981 15813
+ 2796 20701
= 20724 20725
spec 20716 64 20717
spec 20726 20683 20727
subst 20689 20691 20569 20723 20728
* 564 1
+ 3013 20730
+ 2971 20731
+ 2981 20557
= 20733 20701
= 20557 1
+ 64 3297
+ 3013 20736
+ 2796 5483
+ 1856 20738
= 20739 1
+ 3013 3297
+ 64 20741
+ 1856 5483
+ 2796 20743
= 20744 15813
spec 8499 3297 8500
refl 20742
law 20747
subst 20745 20741 20683 20746 20748
spec 20032 3297 20033
subst 20740 20742 20684 20749 20750
= 20557 8497
= 20556 1
* 20574 1
* 20576 5
= 20755 1
+ 59 1593
+ 69 3136
= 20758 1
+ 64 1593
+ 2796 3136
= 20761 15813
refl 20760
law 20763
subst 20762 1593 3297 15652 20764
= 20758 6508
refl 20757
law 20767
subst 20766 59 64 7830 20768
subst 20759 20760 20736 20765 20769
spec 20658 1 20664
subst 20756 20757 20736 20770 20771
= 20556 64
refl 20730
law 20774
subst 20773 564 20574 20676 20775
subst 20753 20754 20736 20772 20776
refl 20731
law 20778
subst 20752 20730 20736 20777 20779
subst 20735 20737 20684 20751 20780
refl 20732
law 20782
subst 20734 20731 20684 20781 20783
+ 1 20557
= 20558 20785
+ 3280 20731
refl 20787
law 20788
subst 20786 3280 2971 20621 20789
subst 20566 20732 20685 20784 20790
subst 20566 20685 20569 20729 20791
subst 20566 20569 20570 20682 20792
subst 20560 128 17 20565 20793
subst 20550 564 142 20555 20794
mp 20546 20547 20795
intro 20796
mp 20543 1948 20797
intro 20798
gen 20799
mp 131 1948 20800
intro 20801
dne 20802
mp 20539 1948 20803
intro 20804
gen 20805
mp 146 1948 20806
intro 20807
dne 20808
intro 20809
intro 20810
gen 20811
gen 20812
gen 20813
gen 20814
mp 173 20535 20815
intro 20816
+ 9805 1
= 20818 148
imp 20819 89
all 20820
imp 20821 89
+ 1175 1
= 20823 9805
imp 20824 89
all 20825
imp 20826 89
+ 9805 8
= 20828 148
spec 20825 8 1948
+ 1175 18
= 20831 5767
+ 15007 1
= 20831 20833
= 20831 1
+ 5 9937
+ 1 20836
+ 564 128
+ 15007 6115
= 1 20839
= 20839 1
+ 20574 5767
+ 20576 19932
= 20843 1
+ 1 9937
+ 5 20845
spec 32 9937 15446
+ 457 5767
+ 5 20848
+ 601 19932
+ 17 20850
= 20851 25
= 20850 1
+ 1 9805
+ 5 1175
= 20855 8
spec 5839 127 5840
refl 20854
law 20858
subst 20856 9805 9937 20857 20859
+ 608 8
+ 5 5968
= 20861 20862
all 20863
spec 34 457 1948
spec 20864 1 20865
spec 5723 127 20866
subst 20853 20854 20845 20860 20867
refl 20849
law 20869
subst 20852 20848 20845 20868 20870
+ 20576 1
+ 17 2450
= 20872 20873
spec 9849 457 9850
spec 20874 5767 20875
subst 20844 20849 20846 20871 20876
subst 20844 20846 20837 20847 20877
+ 20574 128
+ 20576 6115
= 20880 20872
refl 20879
law 20882
subst 20881 128 5767 20009 20883
+ 1 6115
= 20839 20885
refl 20838
law 20887
subst 20886 564 20574 20676 20888
subst 20841 20879 20842 20884 20889
subst 20841 20842 20837 20878 20890
subst 20840 20838 20837 20891 20888
+ 9937 13
+ 142 601
+ 20894 6187
= 20895 1
+ 1 20574
+ 127 20897
+ 5 20576
+ 142 20899
= 20900 1
+ 127 20574
+ 1 20902
+ 142 20576
+ 5 20904
= 20905 8
+ 142 25
= 20907 9846
spec 9896 5 9897
spec 20908 457 20909
refl 20903
law 20911
subst 20906 20902 20836 20910 20912
spec 10003 20574 15589
subst 20901 20903 20837 20913 20914
+ 457 13
+ 127 20916
+ 601 6187
+ 142 20918
= 20919 143
= 20918 1
+ 1 564
+ 5 15007
= 20923 8
refl 20922
law 20925
subst 20924 564 20574 20676 20926
spec 5723 5 20866
subst 20921 20922 20897 20927 20928
refl 20917
law 20930
subst 20920 20916 20897 20929 20931
+ 20894 1
+ 142 2450
= 20933 20934
= 6259 9893
all 20936
spec 23 127 1948
spec 20937 457 20938
spec 20935 13 20939
subst 20896 20917 20898 20932 20940
subst 20896 20898 20837 20915 20941
+ 9937 8
+ 20894 18
= 20944 20933
refl 20943
law 20946
subst 20945 8 13 6209 20947
+ 1 18
= 20831 20949
refl 20828
law 20951
subst 20950 9805 9937 20857 20952
subst 20835 20943 20893 20948 20953
subst 20835 20893 20837 20942 20954
subst 20835 20837 20838 20892 20955
subst 20834 128 17 20565 20956
subst 20832 564 142 20555 20957
mp 20829 20830 20958
intro 20959
mp 20827 1948 20960
intro 20961
gen 20962
mp 131 1948 20963
intro 20964
dne 20965
mp 20822 1948 20966
intro 20967
gen 20968
mp 146 1948 20969
intro 20970
dne 20971
intro 20972
intro 20973
gen 20974
gen 20975
gen 20976
gen 20977
mp 160 20817 20978
intro 20979
= 10001 17
spec 4548 8 1948
+ 457 18
= 20983 1
= 20983 13
= 1 12746
subst 20986 6115 127 1948 12876
refl 127
law 20988
subst 2462 127 6115 20987 20989
+ 1 19932
+ 12746 5
= 1 20992
= 20992 1
+ 13038 5
= 20995 1
+ 5 4670
spec 32 142 15446
+ 17 564
= 20999 25
spec 5475 1 5476
refl 10002
law 21002
subst 21000 143 4670 21001 21003
+ 13038 1
+ 17 2423
= 21005 21006
spec 9849 142 9850
spec 21007 1 21008
subst 20996 10002 20997 21004 21009
subst 20996 20997 20991 20998 21010
= 20992 13
spec 5475 5 5476
refl 6248
law 21014
subst 21012 6115 19932 21013 21015
subst 20994 20509 20991 21011 21016
subst 20993 6248 20991 21017 21015
+ 142 13
+ 457 6187
= 21020 1
+ 5 12746
= 21022 8
refl 20885
law 21024
subst 21023 6115 19932 21013 21025
spec 5724 1 5725
spec 9895 5 21027
subst 21021 20885 20991 21026 21028
= 20983 2423
refl 10001
law 21031
subst 21030 8 13 6209 21032
subst 20984 21019 20991 21029 21033
subst 20984 20991 6248 21018 21034
subst 20985 6115 127 20990 21035
subst 20984 128 17 20565 21036
mp 20981 20982 21037
intro 21038
mp 4550 1948 21039
intro 21040
gen 21041
mp 131 1948 21042
intro 21043
dne 21044
mp 14700 1948 21045
intro 21046
gen 21047
mp 131 1948 21048
intro 21049
dne 21050
intro 21051
intro 21052
gen 21053
gen 21054
gen 21055
mp 141 20980 21056
intro 21057
= 5267 1
spec 121 0 1948
= 9644 1
subst 21061 5 1 1948 5269
mp 21059 21060 21062
intro 21063
intro 21064
gen 21065
gen 21066
mp 126 21058 21067
intro 21068
= 7522 208
spec 115 51 1948
= 1 6
subst 21072 208 324 8354 20318
subst 8331 324 208 21073 8328
mp 21070 21071 21074
intro 21075
gen 21076
mp 118 21069 21077
intro 21078
spec 110 1 1948
mp 3 21080 4238
intro 21081
gen 21082
mp 113 21079 21083
intro 21084
= 7410 1
spec 105 0 1948
mp 21086 21087 8336
intro 21088
gen 21089
mp 108 21085 21090
intro 21091
= 6987 0
spec 100 0 1948
mul0 1
law 21095
mp 21093 21094 21096
intro 21097
gen 21098
mp 103 21092 21099
intro 21100
spec 95 1 1948
mp 56 21102 8347
intro 21103
gen 21104
mp 98 21101 21105
intro 21106
spec 90 51 1948
mp 53 21108 8955
intro 21109
gen 21110
mp 93 21107 21111
intro 21112
* 69 208
* 17 236
= 21114 21115
imp 84 21116
all 21117
* 59 0
* 5 6987
= 21119 21120
ind 84
* 69 0
= 21123 1
= 4022 70
= 1 4823
refl 6987
law 21127
subst 21126 6987 0 21096 21128
refl 4823
law 21130
subst 21125 0 6987 21129 21131
= 1 4022
mul0 5
law 21134
subst 21133 4823 0 21135 21131
subst 3643 4823 21120 21132 21136
mul0 59
law 21138
subst 21124 0 21120 21137 21139
mp 21121 21122 21140
* 441 6
= 21142 1
+ 82 69
* 441 5
+ 21145 441
= 21146 1
+ 83 69
+ 18202 441
= 21149 1
+ 59 5
* 17 21151
+ 69 17
* 127 21153
= 21154 346
= 1 19906
mulS 5 1
law 21157
refl 236
law 21159
subst 21156 236 21151 21158 21160
refl 21152
law 21162
subst 21155 21151 236 21161 21163
= 1 21154
* 127 1491
+ 18202 346
= 21166 21167
spec 15987 59 15988
spec 21168 5 21169
subst 21165 21152 21148 21170 21163
subst 21150 21152 21115 21164 21171
= 21146 17372
refl 21144
law 21174
subst 21173 82 83 1948 21175
subst 21147 21148 21115 21172 21176
mulS 69 1
law 21178
subst 21143 21144 21115 21177 21179
intro 21180
gen 21181
mp 21118 21141 21182
gen 21183
gen 21184
mp 87 21113 21185
intro 21186
* 6219 5
= 21188 1
* 1 18
* 5 6219
= 21191 1
+ 2912 64
+ 3013 2796
= 21194 1
+ 70 64
+ 163 2796
= 21197 3982
spec 66 1 1948
spec 65 5 21199
refl 21196
law 21201
subst 21198 64 59 21200 21202
= 21194 19985
spec 65 17 21199
refl 21193
law 21206
subst 21204 2912 70 21205 21207
subst 21195 21196 77 21203 21208
spec 10066 5 10067
subst 21192 21193 77 21209 21210
* 6219 1
* 1 6219
= 21212 21213
spec 66 18 1948
spec 21214 1 21215
subst 21189 21190 77 21211 21216
gen 21217
gen 21218
gen 21219
mp 81 21187 21220
intro 21221
* 17 20110
+ 69 235
= 21223 21224
imp 72 21225
all 21226
* 5 7410
+ 59 4823
= 21228 21229
ind 72
* 17 5267
= 21232 1
= 69 1
+ 59 0
+ 69 0
= 21236 1491
refl 21235
law 21238
subst 21237 0 4823 21136 21239
= 1 21236
add0 59
law 21242
subst 21241 21235 59 21243 21239
subst 21234 21235 21229 21240 21244
= 21232 70
refl 21228
law 21247
subst 21246 7410 1 8336 21248
subst 21233 59 21229 21245 21249
mp 21230 21231 21250
* 127 20125
= 21252 1
* 17 9
* 127 20123
= 21255 1
+ 68 17
* 127 18
+ 21258 127
= 21259 1
+ 71 17
+ 441 163
+ 21262 127
= 21263 1
+ 70 17
+ 69 21265
+ 163 127
+ 441 21267
= 21268 1689
mulS 17 1
law 21270
subst 19827 235 21265 21271 19829
refl 21266
law 21273
subst 21269 21265 235 21272 21274
+ 21262 1
+ 441 3982
= 21276 21277
+ 4292 1
+ 1720 8
= 21279 21280
all 21281
spec 23 69 1948
spec 21282 70 21283
spec 21278 17 21284
subst 21264 21266 21224 21275 21285
= 21259 5767
refl 21257
law 21288
subst 21287 68 71 1948 21289
subst 21260 21261 21224 21286 21290
mulS 17 8
law 21292
subst 21256 21257 21224 21291 21293
= 21252 346
refl 21223
law 21296
subst 21295 20110 9 20128 21297
subst 21253 21254 21224 21294 21298
intro 21299
gen 21300
mp 21227 21251 21301
gen 21302
gen 21303
mp 75 21222 21304
intro 21305
= 236 18962
imp 65 21307
all 21308
= 6987 48
ind 65
= 4823 1
subst 11494 48 0 11493 11496
subst 21312 0 48 21313 21096
mp 21310 21311 21314
= 19906 1
= 21153 1
+ 64 5
= 1 12216
spec 62 1 1948
spec 61 5 21320
refl 18962
law 21322
subst 21319 18962 21318 21321 21323
= 21153 42
refl 21151
law 21326
subst 21325 59 64 1948 21327
subst 21317 21318 18962 21324 21328
subst 21316 21151 18962 21329 21158
intro 21330
gen 21331
mp 21309 21315 21332
gen 21333
mp 67 21306 21334
intro 21335
* 6 208
+ 236 208
= 21337 21338
imp 61 21339
all 21340
+ 6987 0
= 19080 21342
ind 61
= 19084 1
+ 4823 0
= 1 21346
add0 6987
law 21348
refl 21342
law 21350
subst 21347 21342 6987 21349 21351
subst 3643 6987 21342 21352 21129
subst 21345 0 21342 21353 19088
mp 21343 21344 21354
* 183 6
= 21356 1
+ 289 183
= 21358 1
+ 60 6
+ 69 5
+ 21361 183
= 21362 1
+ 60 5
s 21364
+ 21361 17
s 21366
= 21367 1
+ 21151 1
s 21369
+ 21153 5
s 21371
= 21372 1
+ 21151 208
+ 21153 6
= 21375 20343
refl 21374
law 21377
subst 21376 21151 236 21161 21378
= 1 21375
addS 21151 1
law 21381
subst 21380 21374 21370 21382 21378
subst 21373 21374 21338 21379 21383
= 21367 208
+ 21361 1
+ 1491 5
= 21386 21387
+ 534 1
+ 1689 5
= 21389 21390
all 21391
spec 29 59 1948
spec 21392 1 21393
spec 21388 5 21394
refl 21365
law 21396
subst 21385 21364 21369 21395 21397
subst 21368 21370 21338 21384 21398
addS 60 5
law 21400
subst 21363 21365 21338 21399 21401
= 21358 20347
subst 21403 58 60 1948 19204
subst 21359 21360 21338 21402 21404
mulS 6 1
law 21406
subst 21357 19202 21338 21405 21407
intro 21408
gen 21409
mp 21341 21355 21410
gen 21411
mp 63 21336 21412
intro 21413
* 51 208
= 21415 208
imp 56 21416
all 21417
* 51 0
= 21419 0
ind 56
mul0 51
law 21422
mp 21420 21421 21423
* 51 6
= 21425 1
+ 55 51
+ 255 51
= 21428 1
+ 55 0
s 21430
+ 255 0
s 21432
= 21433 1
subst 8346 55 1 1948 8349
= 21433 208
add0 55
law 21437
refl 21431
law 21439
subst 21436 21430 55 21438 21440
subst 21434 8317 208 21435 21441
addS 55 0
law 21443
subst 21429 21431 208 21442 21444
mulS 51 1
law 21446
subst 21426 21427 208 21445 21447
intro 21448
gen 21449
mp 21418 21424 21450
mp 57 21414 21451
intro 21452
= 8951 1
+ 6987 1
+ 4823 5
= 21456 1
= 21456 13
refl 21455
law 21459
subst 21458 6987 0 21096 21460
subst 21457 2 1 4238 21461
mulS 1 0
law 21463
subst 21454 21455 1 21462 21464
gen 21465
mp 54 21453 21466
intro 21467
* 0 208
= 21469 0
imp 49 21470
all 21471
= 1257 0
ind 49
mp 21473 21474 9105
* 0 6
= 21476 1
+ 48 0
+ 4241 0
= 21479 1
add0 48
law 21481
subst 21480 48 0 1948 21482
mulS 0 1
law 21484
subst 21477 21478 0 21483 21485
intro 21486
gen 21487
mp 21472 21475 21488
mp 50 21468 21489
intro 21490
= 128 25
imp 21492 10337
= 143 8
imp 21494 4311
all 21495
spec 40 17 1948
spec 21496 5 21497
spec 21493 1 21498
= 150 1
= 5732 1
spec 14 5 8327
subst 21501 13 8 21502 1948
subst 21500 42 8 21503 5770
mp 36 21499 21504
intro 21505
gen 21506
gen 21507
gen 21508
mp 47 21491 21509
intro 21510
+ 17 208
= 21512 20110
imp 21513 37
imp 38 21514
all 21515
= 5267 7410
imp 21517 119
ind 38
subst 21061 7410 1 8336 1948
subst 1736 5267 1 21520 20359
intro 21521
mp 21518 21519 21522
= 20392 9
inj 25 8
law 21525
= 9818 1
subst 21527 20110 9 20128 1948
= 1 9818
addS 17 1
law 21530
refl 21512
law 21532
subst 21529 21512 20392 21531 21533
subst 20394 21512 9 21528 21534
mp 21524 21526 21535
mp 36 1948 21536
intro 21537
intro 21538
gen 21539
mp 21516 21523 21540
gen 21541
gen 21542
mp 41 21511 21543
intro 21544
+ 127 18
= 21546 1
+ 6219 5
= 21548 1
+ 6187 1
+ 6313 1
= 21551 15840
spec 9849 17 9850
spec 21552 1 21553
= 21548 13
spec 5768 5 5769
refl 19
law 21557
subst 21555 18 6187 21556 21558
subst 21549 21550 31 21554 21559
= 1 21548
+ 6219 1
= 21562 15839
spec 10019 5 10020
spec 21563 1 21564
subst 21561 19 20 21565 21558
subst 21547 19 31 21560 21566
gen 21567
gen 21568
gen 21569
mp 35 21545 21570
intro 21571
+ 17 13
+ 150 17
= 1 21574
spec 10019 1 10020
spec 9848 5 21576
refl 26
law 21578
subst 21575 26 21573 21577 21579
= 21546 128
refl 20
law 21582
subst 21581 8 13 6209 21583
subst 21547 21573 26 21580 21584
subst 21549 20 26 21585 21565
gen 21586
gen 21587
gen 21588
mp 30 21572 21589
intro 21590
+ 18 208
+ 17 20110
= 21592 21593
imp 21 21594
all 21595
+ 8 0
+ 5 7410
= 21597 21598
ind 21
+ 18 0
= 21601 1
= 18 25
= 1 5267
refl 7410
law 21605
subst 21604 7410 1 8336 21606
refl 8
law 21608
subst 21603 1 7410 21607 21609
add0 8
law 21611
subst 21602 8 21598 21610 21612
mp 21599 21600 21613
+ 6219 6
= 21615 1
s 19
s 21548
= 21618 1
s 20
s 21546
= 21621 1
+ 17 9
+ 127 20123
= 21624 128
refl 21623
law 21626
subst 21625 9 20110 20131 21627
= 1 21624
addS 17 8
law 21630
subst 21629 21623 21620 21631 21627
subst 21622 21623 21593 21628 21632
= 21618 208
refl 21617
law 21635
subst 21634 19 20 1948 21636
subst 21619 21620 21593 21633 21637
addS 18 1
law 21639
subst 21616 21617 21593 21638 21640
intro 21641
gen 21642
mp 21596 21614 21643
gen 21644
gen 21645
mp 24 21591 21646
intro 21647
= 20110 17551
imp 14 21649
all 21650
= 7410 2
ind 14
= 1 6249
refl 2
law 21655
subst 21654 2 1 4238 21656
subst 21059 1 2 21657 8336
mp 21652 21653 21658
s 13
= 1 17554
spec 11 1 1948
spec 10 5 21662
subst 21661 17551 21660 21663 17582
= 20123 208
refl 9
law 21666
subst 21665 8 13 1948 21667
subst 20124 21660 17551 21664 21668
subst 20355 9 17551 21669 20128
intro 21670
gen 21671
mp 21651 21659 21672
gen 21673
mp 16 21648 21674
intro 21675
+ 6 208
s 20110
= 21677 21678
imp 10 21679
all 21680
+ 208 0
= 21682 8332
ind 10
+ 6 0
= 21685 1
subst 20296 1 7410 21607 20318
add0 208
law 21688
subst 21686 208 8332 21687 21689
mp 21683 21684 21690
+ 183 6
= 21692 1
s 7
s 17557
= 21695 1
s 9
s 20123
= 21698 208
refl 21697
law 21700
subst 21699 9 20110 20131 21701
= 21695 208
refl 21694
law 21704
subst 21703 7 9 1948 21705
subst 21696 21697 21678 21702 21706
addS 6 1
law 21708
subst 21693 21694 21678 21707 21709
intro 21710
gen 21711
mp 21681 21691 21712
gen 21713
mp 12 21676 21714
intro 21715
+ 0 208
= 21717 208
imp 3 21718
all 21719
= 9100 0
ind 3
mp 21721 21722 9102
+ 0 6
= 21724 1
s 2
s 6249
= 21727 208
refl 21726
law 21729
subst 21728 2 1 1948 21730
addS 0 1
law 21732
subst 21725 21726 208 21731 21733
intro 21734
gen 21735
mp 21720 21723 21736
mp 4 21716 21737"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 11
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 13
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 4
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 11
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 8
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 6
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 10
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 5
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part17.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 13 result11
    (link Peanis.Theory.pa target part11.rest 4 result12
    (link Peanis.Theory.pa target part12.rest 11 result13
    (link Peanis.Theory.pa target part13.rest 8 result14
    (link Peanis.Theory.pa target part14.rest 6 result15
    (link Peanis.Theory.pa target part15.rest 10 result16
    (link Peanis.Theory.pa target part16.rest 5 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = (Nat.succ 0)) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))))) → (∀ n2 : Nat, (((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False)))) → (((∀ n2 : Nat, (((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = (Nat.succ 0)) → False) → (((∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))))) → (∀ n2 : Nat, ((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → False)))))))) → (∃ n3 : Nat, (((Nat.succ n1) + n3) = n2))))) ∧ ((∀ n2 : Nat, ((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → False)))))))) → (∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)))) → (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0)))))))))))) :=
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
