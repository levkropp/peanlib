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
v n1
* 0 1
s 2
v n0
+ 3 4
v n2
= 5 6
bot
imp 7 8
all 9
imp 10 8
s 6
+ 12 4
z
s 14
+ 1 15
* 0 16
= 13 17
imp 18 8
all 19
imp 20 8
imp 21 8
imp 11 22
imp 23 8
v n5
+ 25 4
= 26 15
imp 27 8
all 28
imp 29 8
= 1 14
imp 30 31
= 0 14
imp 33 31
s 15
+ 35 4
* 15 1
s 37
= 36 38
imp 39 8
all 40
imp 41 8
* 4 38
+ 43 15
= 6 44
imp 45 8
all 46
imp 47 8
imp 48 8
imp 42 49
imp 50 8
v n7
= 13 52
imp 53 8
all 54
imp 55 8
s 1
+ 57 4
* 12 0
s 59
= 58 60
imp 61 8
all 62
imp 63 8
v n4
* 4 60
+ 66 1
= 65 67
imp 68 8
all 69
imp 70 8
imp 71 8
imp 64 72
imp 73 8
v n10
* 1 75
s 76
+ 77 4
s 12
* 79 0
s 80
= 78 81
imp 82 8
all 83
imp 84 8
* 4 81
+ 86 76
= 65 87
imp 88 8
all 89
imp 90 8
imp 91 8
imp 85 92
imp 93 8
imp 74 94
imp 56 95
all 96
all 97
s 0
+ 99 4
s 25
* 101 1
s 102
= 100 103
imp 104 8
all 105
imp 106 8
* 4 103
+ 108 0
= 6 109
imp 110 8
all 111
imp 112 8
imp 113 8
imp 107 114
imp 115 8
imp 116 8
imp 98 117
imp 118 8
imp 119 8
imp 51 120
imp 121 8
imp 122 8
all 123
imp 124 8
imp 125 8
all 126
imp 127 8
* 4 1
= 129 65
imp 130 8
imp 128 131
imp 132 8
imp 133 8
all 134
imp 135 8
= 36 25
imp 137 8
all 138
imp 139 8
imp 33 8
* 25 4
= 142 1
imp 143 8
all 144
imp 145 8
imp 146 8
imp 141 147
imp 140 148
imp 149 8
imp 136 150
imp 151 8
imp 152 8
imp 34 153
imp 154 8
imp 155 8
imp 32 156
imp 157 8
imp 158 8
all 159
imp 160 8
= 4 14
imp 161 162
all 163
imp 24 164
all 165
all 166
all 167"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
v n5
* 5 267
s 268
+ 269 1
s 168
* 271 112
s 272
= 270 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 268
= 127 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
imp 266 286
imp 251 287
all 288
all 289
imp 247 89
imp 290 291
imp 292 89
imp 293 89
imp 247 294
imp 295 89
imp 296 89
all 297
imp 298 89
imp 299 89
all 300
imp 301 89
all 302
+ 51 1
= 304 6
imp 305 89
all 306
imp 307 89
all 308
= 304 17
imp 310 89
all 311
imp 312 89
= 304 5
imp 314 89
all 315
imp 316 89
= 304 69
imp 318 89
all 319
imp 320 89
imp 317 321
imp 313 322
all 323
all 324
* 112 1
= 326 17
imp 327 89
all 328
imp 329 89
= 326 69
imp 331 89
all 332
imp 333 89
imp 330 334
all 335
all 336
all 337
imp 173 108
all 339
all 340
= 25 69
imp 342 89
all 343
imp 344 89
imp 317 345
all 346
all 347
= 8 112
imp 349 89
all 350
imp 351 89
= 59 17
imp 353 89
all 354
imp 355 89
imp 352 356
imp 317 357
all 358
imp 121 89
imp 359 360
imp 361 89
imp 362 89
imp 317 363
imp 364 89
imp 365 89
all 366
imp 367 89
all 368
all 369
s 112
= 7 371
imp 372 89
all 373
imp 374 89
* 371 1
+ 376 5
= 377 17
imp 378 89
all 379
imp 380 89
imp 381 89
imp 375 382
imp 383 89
imp 384 89
all 385
imp 386 89
all 387
all 388
* 253 1
+ 390 5
= 391 127
imp 392 89
all 393
imp 394 89
imp 395 89
imp 257 396
imp 397 89
imp 398 266
all 399
all 400
all 401
all 402
imp 266 89
all 404
imp 405 89
all 406
all 407
all 408
imp 317 197
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 317 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 304 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 267
imp 437 89
all 438
imp 439 89
imp 436 440
imp 317 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 267
s 452
* 453 5
* 371 267
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 432 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 112
imp 485 89
all 486
imp 487 89
imp 204 488
imp 317 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 371 127
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 313 512
all 513
all 514
s 376
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 371
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 169 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 267 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 267 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 304 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 352 569
imp 317 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 267
imp 580 89
all 581
imp 582 89
v n6
* 168 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 112 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 352 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 266 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 267
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 267
* 633 1
+ 643 17
= 644 267
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 371
imp 655 89
all 656
imp 657 89
+ 376 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 377 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 375 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 266 398
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 267 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 104
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 128 5
imp 704 89
all 705
imp 706 89
* 168 127
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 112 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 359 730
imp 317 731
all 732
all 733
all 734
all 735
+ 371 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 169 584
imp 752 89
all 753
imp 754 89
* 168 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 266
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 168 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 267 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 591
s 830
+ 831 1
= 832 273
imp 833 89
all 834
imp 835 89
+ 278 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 266 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 247 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 584
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 112 267
s 869
+ 870 1
s 633
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 247 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
= 70 5
imp 909 89
all 910
imp 911 89
= 326 5
imp 913 89
all 914
imp 915 89
imp 912 916
imp 330 917
all 918
all 919
all 920
* 5 584
s 922
+ 923 1
= 924 273
imp 925 89
all 926
imp 927 89
+ 278 922
= 127 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 928 934
imp 935 89
imp 266 936
imp 251 937
all 938
all 939
= 737 234
imp 941 89
all 942
imp 943 89
+ 239 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 940 953
imp 954 89
imp 955 89
imp 247 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 1 51
imp 964 965
all 966
all 967
= 737 874
imp 969 89
all 970
imp 971 89
+ 879 112
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
imp 980 89
imp 868 981
imp 982 89
imp 983 89
imp 247 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
= 169 591
imp 993 89
all 994
imp 995 89
* 5 762
s 997
+ 998 1
= 999 273
imp 1000 89
all 1001
imp 1002 89
+ 278 997
= 127 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1003 1009
imp 1010 89
imp 266 1011
imp 996 1012
all 1013
all 1014
* 635 5
s 1016
= 737 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 112
= 17 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
imp 1030 89
imp 1015 1031
imp 1032 89
imp 1033 89
imp 247 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
* 1 112
= 5 1043
imp 1044 89
imp 1042 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 992 1050
all 1051
all 1052
all 1053
= 634 1017
imp 1055 89
all 1056
imp 1057 89
+ 1022 127
= 17 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 1058 1064
imp 1065 89
imp 1066 89
imp 1015 1067
imp 1068 89
imp 1069 89
imp 247 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1042 104
imp 1078 1079
all 1080
all 1081
all 1082
all 1083
* 5 795
s 1085
+ 1086 1
= 1087 273
imp 1088 89
all 1089
imp 1090 89
+ 278 1085
= 127 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 266 1099
imp 755 1100
all 1101
all 1102
imp 1103 849
imp 1104 89
imp 1105 89
imp 247 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
+ 762 584
= 169 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 1100
all 1120
all 1121
* 267 112
s 1123
+ 1124 1
+ 584 127
s 1126
* 1127 5
s 1128
= 1125 1129
imp 1130 89
all 1131
imp 1132 89
* 1 1129
+ 1134 1123
= 17 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1133 1140
imp 1141 89
imp 1142 89
imp 1122 1143
imp 1144 89
imp 1145 89
imp 247 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1114 1154
all 1155
all 1156
imp 860 1157
all 1158
all 1159
all 1160
= 169 762
imp 1162 89
all 1163
imp 1164 89
imp 1165 1100
all 1166
all 1167
* 861 5
s 1169
= 634 1170
imp 1171 89
all 1172
imp 1173 89
* 1 1170
+ 1175 127
= 17 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1174 1181
imp 1182 89
imp 1183 89
imp 1168 1184
imp 1185 89
imp 1186 89
imp 247 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 996 1100
all 1196
all 1197
imp 1198 1031
imp 1199 89
imp 1200 89
imp 247 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 912
imp 1195 1210
imp 132 1211
all 1212
all 1213
all 1214
all 1215
all 1216
= 17 0
imp 1218 89
* 421 1
= 1220 148
imp 1221 89
all 1222
imp 1223 89
imp 1224 912
imp 1219 1225
all 1226
all 1227
all 1228
= 232 267
imp 1230 89
all 1231
imp 1232 89
v n10
* 5 1234
s 1235
+ 1236 1
= 1237 273
imp 1238 89
all 1239
imp 1240 89
+ 278 1235
= 127 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1241 1247
imp 1248 89
imp 266 1249
imp 996 1250
all 1251
all 1252
imp 1253 1031
imp 1254 89
imp 1255 89
imp 247 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
= 64 112
imp 1264 1265
all 1266
* 267 1
= 1268 5
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
= 169 795
imp 1274 89
all 1275
imp 1276 89
imp 1277 1250
all 1278
all 1279
s 591
* 1281 5
s 1282
= 737 1283
imp 1284 89
all 1285
imp 1286 89
* 1 1283
+ 1288 112
= 17 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1287 1294
imp 1295 89
imp 1296 89
imp 1280 1297
imp 1298 89
imp 1299 89
imp 247 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 569
all 1309
= 128 17
imp 1311 89
all 1312
imp 1313 89
imp 1310 1314
imp 1314 1310
imp 1316 89
imp 1315 1317
imp 1318 89
imp 1273 1319
imp 1267 1320
imp 1219 1321
imp 1233 1322
all 1323
all 1324
all 1325
all 1326
all 1327
+ 267 1
= 1329 51
imp 1330 89
all 1331
imp 1332 89
imp 1333 1218
= 112 0
imp 1335 1218
imp 1165 1250
all 1337
all 1338
= 737 1170
imp 1340 89
all 1341
imp 1342 89
+ 1175 112
= 17 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1343 1349
imp 1350 89
imp 1351 89
imp 1339 1352
imp 1353 89
imp 1354 89
imp 247 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
* 1 17
= 1364 127
imp 1365 89
imp 1363 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1335 89
= 1268 17
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1372 1377
imp 1233 1378
imp 1379 89
imp 1371 1380
imp 1381 89
imp 1382 89
imp 1336 1383
imp 1384 89
imp 1385 89
imp 1334 1386
imp 1387 89
imp 1209 1265
imp 1388 1389
all 1390
all 1391
all 1392
all 1393
all 1394
= 128 51
imp 1396 89
all 1397
imp 1398 89
= 5 0
imp 1399 1400
imp 1218 1400
imp 1265 89
imp 1209 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
= 232 127
imp 1409 89
all 1410
imp 1411 89
* 127 1
= 1413 5
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1219 1418
imp 1412 1419
imp 1420 89
imp 1408 1421
imp 1422 89
imp 1423 89
imp 1402 1424
imp 1425 89
imp 1426 89
imp 1401 1427
imp 1428 89
all 1389
imp 1429 1430
all 1431
all 1432
all 1433
all 1434
imp 1429 1420
all 1436
all 1437
all 1438
all 1439
imp 1209 569
all 1441
imp 1429 1442
all 1443
all 1444
all 1445
all 1446
= 113 51
imp 1448 89
all 1449
imp 1450 89
imp 1451 1400
= 0 0
imp 1453 1400
= 64 0
imp 1455 89
imp 1042 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
= 232 112
imp 1462 89
all 1463
imp 1464 89
imp 1453 89
imp 916 89
imp 1466 1467
imp 1465 1468
imp 1469 89
imp 1461 1470
imp 1471 89
imp 1472 89
imp 1454 1473
imp 1474 89
imp 1475 89
imp 1452 1476
imp 1477 89
imp 1478 1400
all 1479
all 1480
all 1481
imp 1429 1401
all 1483
all 1484
all 1485
all 1486
+ 584 1
= 1488 51
imp 1489 89
all 1490
imp 1491 89
imp 1492 1335
= 127 0
imp 1494 1335
v n11
* 5 1496
s 1497
+ 1498 1
= 1499 273
imp 1500 89
all 1501
imp 1502 89
+ 278 1497
= 127 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1503 1509
imp 1510 89
imp 266 1511
imp 1277 1512
all 1513
all 1514
imp 1515 1297
imp 1516 89
imp 1517 89
imp 247 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
= 1043 267
imp 1527 89
imp 1526 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
= 232 584
imp 1534 89
all 1535
imp 1536 89
imp 1494 89
* 584 1
= 1539 112
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1537 1545
imp 1546 89
imp 1533 1547
imp 1548 89
imp 1549 89
imp 1495 1550
imp 1551 89
imp 1552 89
imp 1493 1553
imp 1554 89
imp 1492 1400
imp 1494 1400
imp 996 1512
all 1558
all 1559
imp 1560 1031
imp 1561 89
imp 1562 89
imp 247 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
= 64 267
imp 1572 89
imp 1571 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
= 1539 5
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1538 1583
imp 1537 1584
imp 1585 89
imp 1578 1586
imp 1587 89
imp 1588 89
imp 1557 1589
imp 1590 89
imp 1591 89
imp 1556 1592
imp 1593 89
= 112 5
imp 1594 1595
imp 1555 1596
all 1597
all 1598
all 1599
all 1600
all 1601
all 1602
imp 912 89
imp 1429 89
all 1605
imp 1606 89
imp 1607 191
all 1608
imp 1604 1609
all 1610
all 1611
s 148
+ 1613 1
= 1614 69
imp 1615 89
all 1616
imp 1617 89
= 737 17
imp 1619 89
all 1620
imp 1621 89
imp 1618 1622
all 1623
all 1624
all 1625
= 1614 17
imp 1627 89
all 1628
imp 1629 89
+ 5 51
* 112 1631
= 169 1632
imp 1633 89
all 1634
imp 1635 89
imp 1333 1400
imp 1335 1400
= 64 127
imp 1639 89
imp 1264 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1372 1273
imp 1233 1646
imp 1647 89
imp 1645 1648
imp 1649 89
imp 1650 89
imp 1638 1651
imp 1652 89
imp 1653 89
imp 1637 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1659 191
all 1660
imp 1636 1661
imp 1630 1662
all 1663
all 1664
all 1665
imp 1636 89
imp 1630 1667
imp 1668 89
* 127 5
s 1670
+ 1671 1
= 1672 112
imp 1673 89
all 1674
imp 1675 89
* 127 1631
= 737 1677
imp 1678 89
all 1679
imp 1680 89
imp 1594 89
all 1682
imp 1683 89
imp 1684 191
all 1685
imp 1681 1686
imp 1676 1687
* 267 5
s 1689
+ 1690 1
= 1691 17
imp 1692 89
all 1693
imp 1694 89
* 267 1631
= 169 1696
imp 1697 89
all 1698
imp 1699 89
+ 591 1
= 1701 51
imp 1702 89
all 1703
imp 1704 89
imp 1705 1400
v n12
* 5 1707
s 1708
+ 1709 1
= 1710 273
imp 1711 89
all 1712
imp 1713 89
+ 278 1708
= 127 1715
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 1714 1720
imp 1721 89
imp 266 1722
imp 996 1723
all 1724
all 1725
imp 1726 1031
imp 1727 89
imp 1728 89
imp 247 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 1640
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
= 232 591
imp 1743 89
all 1744
imp 1745 89
* 591 1
= 1747 5
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
imp 1372 1752
imp 1746 1753
imp 1754 89
imp 1742 1755
imp 1756 89
imp 1757 89
imp 1638 1758
imp 1759 89
imp 1760 89
imp 1706 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 191
all 1767
imp 1700 1768
imp 1695 1769
all 1770
hyp
spec 1665 17 1772
spec 1771 5 1773
spec 1688 1 1774
mp 1630 1775 1772
mp 1636 1776 1772
intro 1777
mp 1636 1772 1772
intro 1779
intro 1780
mp 1668 1772 1781
intro 1782
dne 1783
mp 1636 1778 1784
intro 1785
mp 1630 1772 1772
intro 1787
intro 1788
mp 1668 1772 1789
intro 1790
dne 1791
mp 1630 1786 1792
intro 1793
mp 1669 1794 1772
intro 1795
gen 1796
gen 1797
gen 1798
intro 1799
imp 330 89
imp 1571 1403
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1219 1583
imp 1537 1807
imp 1808 89
imp 1806 1809
imp 1810 89
imp 1811 89
imp 1402 1812
imp 1813 89
imp 1814 89
imp 1556 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 191
all 1821
imp 1418 1822
spec 1611 17 1772
spec 1823 5 1824
spec 181 1 1772
= 7 168
imp 1827 89
all 1828
imp 1829 89
= 737 5
imp 1831 89
all 1832
imp 1833 89
imp 1834 186
imp 658 1835
imp 108 1834
imp 1622 1837
all 1838
spec 125 193 1772
spec 1839 6 1840
spec 1836 1 1841
* 5 127
s 1843
+ 1844 1
= 1845 708
imp 1846 89
all 1847
imp 1848 89
+ 479 1
* 371 5
= 1850 1851
imp 1852 89
all 1853
imp 1854 89
imp 1855 658
spec 1625 1 1772
spec 1624 6 1857
spec 1856 112 1858
* 17 267
s 1860
+ 1861 1
= 1862 5
imp 1863 89
all 1864
imp 1865 89
* 6 112
+ 17 51
* 127 1868
= 1869 1
* 5 112
+ 1871 112
= 1 708
= 708 1
+ 51 5
* 1875 112
+ 51 17
* 1877 127
= 1878 1
+ 112 1871
+ 1 127
= 128 1881
spec 15 112 1772
spec 1882 1871 1883
* 51 112
+ 1885 1871
* 51 127
* 17 127
+ 1887 1888
+ 1 1888
= 1889 1890
spec 56 112 1772
refl 1886
law 1893
subst 1891 1885 112 1892 1894
* 1877 1
+ 55 70
= 1896 1897
* 1875 1
+ 55 59
= 1899 1900
all 1901
spec 80 51 1772
spec 1902 5 1903
spec 1898 112 1904
subst 1879 1886 1880 1895 1905
subst 1879 1880 1872 1884 1906
* 1 127
= 708 1908
= 168 1
= 25 42
spec 15 5 1772
spec 1911 51 1912
= 1 1868
= 1868 1
+ 5 0
s 1916
+ 17 0
s 1918
= 1919 193
add0 5
law 1921
refl 1917
law 1923
subst 1920 1916 5 1922 1924
addS 5 0
law 1926
subst 1915 1917 6 1925 1927
refl 1631
law 1929
subst 1914 1631 6 1928 1930
subst 1910 1631 1875 1913 1931
refl 1867
law 1933
subst 1909 6 1875 1932 1934
subst 1874 1876 1872 1907 1935
subst 1873 1867 1872 1936 1934
* 112 1875
* 127 1877
= 1939 1
* 112 51
+ 1941 148
* 127 51
+ 1943 146
= 1944 1
+ 112 148
+ 127 146
= 1947 128
= 1413 1908
spec 66 112 1772
spec 1949 5 1950
refl 1946
law 1952
subst 1948 148 1871 1951 1953
+ 1 146
= 1944 1955
spec 53 112 1772
refl 1942
law 1958
subst 1956 1941 112 1957 1959
subst 1945 1946 1880 1954 1960
* 127 304
+ 1943 1413
= 1962 1963
* 267 8
+ 1689 1268
= 1965 1966
all 1967
spec 74 112 1772
spec 1968 51 1969
spec 1964 5 1970
subst 1940 1942 1880 1961 1971
subst 1940 1880 1872 1884 1972
= 1869 1413
refl 1632
law 1975
subst 1974 1631 1875 1913 1976
subst 1870 1938 1872 1973 1977
subst 1870 1872 1867 1937 1978
+ 112 51
* 267 1980
= 7 1981
imp 1982 89
all 1983
imp 1984 89
spec 1949 1 1950
= 1 1670
refl 326
law 1988
subst 1987 326 17 1772 1989
subst 1985 17 326 1990 1772
subst 1985 326 1043 1986 1991
subst 1866 1632 1867 1979 1992
mp 1849 1859 1993
mp 1830 1842 1994
s 1888
+ 1996 1
= 1997 1843
imp 1998 89
all 1999
imp 2000 89
= 1672 69
imp 2002 89
all 2003
imp 2004 89
= 634 17
imp 2006 89
all 2007
imp 2008 89
imp 2005 2009
all 2010
spec 1625 5 1772
spec 2011 1 2012
spec 1623 112 2013
= 871 5
imp 2015 89
all 2016
imp 2017 89
* 267 17
= 7 2019
imp 2020 89
all 2021
imp 2022 89
= 1125 5
imp 2024 89
all 2025
imp 2026 89
subst 2027 17 326 1990 1772
subst 2023 148 1871 1951 2028
subst 2018 326 1043 1986 2029
mp 2001 2014 2030
mp 186 1995 2031
mp 180 1826 2032
mp 89 1772 2033
intro 2034
gen 2035
mp 329 1772 2036
intro 2037
dne 2038
intro 2039
mp 1801 1825 2040
intro 2041
intro 2042
gen 2043
gen 2044
gen 2045
mp 1666 1800 2046
intro 2047
imp 447 89
imp 360 495
spec 631 5 1772
spec 2050 17 2051
= 1614 148
imp 2053 89
all 2054
imp 2055 89
spec 181 70 1772
+ 69 1
= 2058 148
imp 2059 89
all 2060
imp 2061 89
s 146
+ 2063 1
= 2064 421
imp 2065 89
all 2066
imp 2067 89
+ 421 1
= 2069 5
imp 2070 89
all 2071
imp 2072 89
= 2064 5
imp 2074 89
all 2075
imp 2076 89
imp 2073 2077
imp 2068 2078
= 1125 17
imp 2080 89
all 2081
imp 2082 89
imp 108 2027
imp 2083 2084
all 2085
spec 125 474 1772
spec 2086 59 2087
spec 2079 70 2088
mp 1618 2089 1772
= 113 127
imp 2091 89
all 2092
imp 2093 89
= 2069 1670
imp 2095 89
all 2096
imp 2097 89
imp 108 2098
imp 2094 2099
= 128 267
imp 2101 89
all 2102
imp 2103 89
= 147 1689
imp 2105 89
all 2106
imp 2107 89
imp 108 2108
imp 2104 2109
all 2110
= 1329 112
imp 2112 89
all 2113
imp 2114 89
+ 2019 1
= 2116 148
imp 2117 89
all 2118
imp 2119 89
imp 108 2120
imp 2115 2121
all 2122
all 2123
spec 157 5 1772
spec 2124 17 2125
spec 2111 1 2126
spec 2100 1 2127
mp 447 2128 1772
spec 92 1 1772
mp 92 2129 2130
mp 2062 2090 2131
mp 2056 2057 2132
intro 2133
mp 2049 2052 2134
intro 2135
gen 2136
gen 2137
gen 2138
mp 1626 2048 2139
intro 2140
imp 1399 1453
imp 1218 1453
imp 251 1100
all 2144
all 2145
imp 2146 953
imp 2147 89
imp 2148 89
imp 247 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
= 1043 112
imp 2158 89
imp 2157 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
= 1413 112
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 1219 2169
imp 1412 2170
imp 2171 89
imp 2164 2172
imp 2173 89
imp 2174 89
imp 2143 2175
imp 2176 89
imp 2177 89
imp 2142 2178
imp 2179 89
imp 1333 1453
imp 1335 1453
imp 251 1250
all 2183
all 2184
imp 2185 953
imp 2186 89
imp 2187 89
imp 247 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 1640
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 1648
imp 2202 89
imp 2203 89
imp 2182 2204
imp 2205 89
imp 2206 89
imp 2181 2207
imp 2208 89
imp 2209 1218
imp 1388 2210
imp 1705 1494
= 267 0
imp 2213 1494
= 169 1234
imp 2215 89
all 2216
imp 2217 89
imp 2218 1723
all 2219
all 2220
s 762
* 2222 5
s 2223
= 737 2224
imp 2225 89
all 2226
imp 2227 89
* 1 2224
+ 2229 112
= 17 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2228 2235
imp 2236 89
imp 2237 89
imp 2221 2238
imp 2239 89
imp 2240 89
imp 247 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
= 1043 584
imp 2250 89
imp 2249 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2213 89
= 1747 112
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2257 2262
imp 1746 2263
imp 2264 89
imp 2256 2265
imp 2266 89
imp 2267 89
imp 2214 2268
imp 2269 89
imp 2270 89
imp 2212 2271
imp 2272 89
imp 2213 1400
= 64 584
imp 2275 89
imp 1737 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2257 1752
imp 1746 2282
imp 2283 89
imp 2281 2284
imp 2285 89
imp 2286 89
imp 2274 2287
imp 2288 89
imp 2289 89
imp 1706 2290
imp 2291 89
= 127 5
imp 2292 2293
imp 2273 2294
all 2295
all 2296
+ 762 1
= 2298 51
imp 2299 89
all 2300
imp 2301 89
imp 2302 1335
= 584 0
imp 2304 1335
v n13
* 5 2306
s 2307
+ 2308 1
= 2309 273
imp 2310 89
all 2311
imp 2312 89
+ 278 2307
= 127 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 2313 2319
imp 2320 89
imp 266 2321
imp 1277 2322
all 2323
all 2324
imp 2325 1297
imp 2326 89
imp 2327 89
imp 247 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
= 1043 591
imp 2337 89
imp 2336 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
= 232 762
imp 2344 89
all 2345
imp 2346 89
imp 2304 89
* 762 1
= 2349 112
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
imp 2348 2354
imp 2347 2355
imp 2356 89
imp 2343 2357
imp 2358 89
imp 2359 89
imp 2305 2360
imp 2361 89
imp 2362 89
imp 2303 2363
imp 2364 89
imp 2302 1400
imp 2304 1400
imp 996 2322
all 2368
all 2369
imp 2370 1031
imp 2371 89
imp 2372 89
imp 247 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
= 64 591
imp 2382 89
imp 2381 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
= 2349 5
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
imp 2348 2393
imp 2347 2394
imp 2395 89
imp 2388 2396
imp 2397 89
imp 2398 89
imp 2367 2399
imp 2400 89
imp 2401 89
imp 2366 2402
imp 2403 89
imp 2404 1595
imp 2365 2405
all 2406
all 2407
all 2408
+ 795 1
= 2410 51
imp 2411 89
all 2412
imp 2413 89
imp 2414 1335
v n14
* 5 2416
s 2417
+ 2418 1
= 2419 273
imp 2420 89
all 2421
imp 2422 89
+ 278 2417
= 127 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2423 2429
imp 2430 89
imp 266 2431
imp 1277 2432
all 2433
all 2434
imp 2435 1297
imp 2436 89
imp 2437 89
imp 247 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 1528
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
= 232 795
imp 2452 89
all 2453
imp 2454 89
* 795 1
= 2456 112
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 1538 2461
imp 2455 2462
imp 2463 89
imp 2451 2464
imp 2465 89
imp 2466 89
imp 1495 2467
imp 2468 89
imp 2469 89
imp 2415 2470
imp 2471 89
imp 2414 1400
imp 996 2432
all 2474
all 2475
imp 2476 1031
imp 2477 89
imp 2478 89
imp 247 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 1573
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
= 2456 5
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 1538 2497
imp 2455 2498
imp 2499 89
imp 2492 2500
imp 2501 89
imp 2502 89
imp 1557 2503
imp 2504 89
imp 2505 89
imp 2473 2506
imp 2507 89
imp 2508 1595
imp 2472 2509
all 2510
all 2511
all 2512
all 2513
spec 1602 112 1772
spec 2514 17 2515
spec 2409 5 2516
spec 2297 1 2517
spec 1598 0 2518
spec 2211 17 2519
mp 1429 2520 1772
refl 0
law 2522
intro 2523
mp 2142 1772 2524
mp 2143 1772 2524
imp 251 1012
all 2527
all 2528
imp 2529 291
imp 2530 89
imp 2531 89
imp 247 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
* 51 17
= 2541 17
imp 2542 89
imp 2540 2543
imp 2544 89
spec 2162 51 1772
spec 302 112 1772
mp 2540 1772 2547
spec 56 17 1772
mp 2542 2548 2549
intro 2550
mp 2545 2546 2551
intro 2552
mp 2164 1772 2553
intro 1772
intro 2555
mp 2171 2554 2556
intro 2557
mp 2174 2526 2558
intro 2559
mp 2177 2525 2560
intro 2561
mp 2180 2521 2562
mp 1400 1772 2563
intro 2564
gen 2565
mp 1606 1772 2566
intro 2567
dne 2568
intro 2569
gen 2570
intro 2571
gen 2572
gen 2573
mp 1612 2141 2574
intro 2575
imp 1492 89
= 25 127
imp 2578 89
all 2579
imp 2580 89
= 1329 5
imp 2582 89
all 2583
imp 2584 89
= 8 267
imp 2586 89
all 2587
imp 2588 89
= 127 1
imp 2589 2590
imp 2585 2591
spec 214 112 1772
spec 2592 5 2593
= 59 584
imp 2595 89
all 2596
imp 2597 89
imp 1526 2598
all 2599
imp 2600 1314
imp 1314 2600
imp 2602 89
imp 2601 2603
imp 1571 1572
all 2605
imp 1165 1723
all 2607
all 2608
imp 2609 1352
imp 2610 89
imp 2611 89
imp 247 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 2275
all 2621
= 59 591
imp 2623 89
all 2624
imp 2625 89
imp 2249 2626
all 2627
imp 2628 2115
imp 2115 2628
imp 2630 89
imp 2629 2631
imp 2632 89
imp 1752 2633
imp 2622 2634
imp 2257 2635
imp 1746 2636
imp 2381 2382
all 2638
= 169 1496
imp 2640 89
all 2641
imp 2642 89
imp 2643 2322
all 2644
all 2645
s 795
* 2647 5
s 2648
= 737 2649
imp 2650 89
all 2651
imp 2652 89
* 1 2649
+ 2654 112
= 17 2655
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 2653 2660
imp 2661 89
imp 2662 89
imp 2646 2663
imp 2664 89
imp 2665 89
imp 247 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
= 59 762
imp 2675 89
all 2676
imp 2677 89
imp 2674 2678
all 2679
= 1488 17
imp 2681 89
all 2682
imp 2683 89
imp 2680 2684
imp 2684 2680
imp 2686 89
imp 2685 2687
imp 2688 89
imp 2393 2689
imp 2639 2690
imp 2348 2691
imp 2347 2692
all 2693
imp 2487 1265
all 2695
= 169 1707
imp 2697 89
all 2698
imp 2699 89
imp 2700 2432
all 2701
all 2702
s 1234
* 2704 5
s 2705
= 737 2706
imp 2707 89
all 2708
imp 2709 89
* 1 2706
+ 2711 112
= 17 2712
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
imp 2710 2717
imp 2718 89
imp 2719 89
imp 2703 2720
imp 2721 89
imp 2722 89
imp 247 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 569
all 2732
= 1701 17
imp 2734 89
all 2735
imp 2736 89
imp 2733 2737
imp 2737 2733
imp 2739 89
imp 2738 2740
imp 2741 89
imp 2497 2742
imp 2696 2743
imp 1219 2744
imp 2455 2745
all 2746
all 2747
= 232 1234
imp 2749 89
all 2750
imp 2751 89
v n15
* 5 2753
s 2754
+ 2755 1
= 2756 273
imp 2757 89
all 2758
imp 2759 89
+ 278 2754
= 127 2761
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
imp 2760 2766
imp 2767 89
imp 266 2768
imp 996 2769
all 2770
all 2771
imp 2772 1031
imp 2773 89
imp 2774 89
imp 247 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 1265
all 2784
* 1234 1
= 2786 5
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
imp 1277 2769
all 2792
all 2793
imp 2794 1297
imp 2795 89
imp 2796 89
imp 247 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 569
all 2806
imp 2807 1314
imp 1314 2807
imp 2809 89
imp 2808 2810
imp 2811 89
imp 2791 2812
imp 2785 2813
imp 1219 2814
imp 2752 2815
all 2816
all 2817
all 2818
spec 1327 267 1772
spec 2819 112 2820
spec 2748 127 2821
spec 2694 5 2822
spec 2637 1 2823
= 1701 5
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
= 7 591
imp 2830 89
all 2831
imp 2832 89
imp 2829 2833
spec 631 267 1772
spec 2834 51 2835
mp 2577 2836 1772
mp 1537 2824 2837
mp 1538 2838 1772
imp 1705 1218
imp 2213 1218
imp 2620 2276
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 2284
imp 2847 89
imp 2848 89
imp 2841 2849
imp 2850 89
imp 2851 89
imp 2840 2852
imp 2853 89
imp 2854 2622
imp 2404 2639
all 2856
imp 2487 1403
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 1219 2497
imp 2455 2863
imp 2864 89
imp 2862 2865
imp 2866 89
imp 2867 89
imp 1402 2868
imp 2869 89
imp 2870 89
imp 2473 2871
imp 2872 89
imp 2873 2696
all 2874
all 2875
spec 1434 267 1772
spec 2876 127 2877
spec 2857 5 2878
spec 2855 1 2879
mp 1594 2880 1772
mp 2606 2839 2881
imp 2854 2283
imp 2404 2395
all 2884
imp 2873 2864
all 2886
all 2887
spec 1439 267 1772
spec 2888 127 2889
spec 2885 5 2890
spec 2883 1 2891
mp 1594 2892 1772
mp 1537 2893 2837
mp 1538 2894 1772
mp 1583 2882 2895
mp 2601 1772 1772
intro 2897
intro 2898
mp 2604 2896 2899
intro 2900
dne 2901
imp 2249 2276
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 2284
imp 2908 89
imp 2909 89
imp 2214 2910
imp 2911 89
imp 2912 89
imp 2212 2913
imp 2914 89
imp 2915 2628
imp 2381 2678
all 2917
imp 2404 2918
all 2919
imp 2487 569
all 2921
imp 2873 2922
all 2923
all 2924
spec 1446 267 1772
spec 2925 127 2926
spec 2920 112 2927
spec 2916 17 2928
mp 1555 2929 1772
mp 2600 2902 2930
mp 1314 2594 2931
imp 1571 2598
all 2933
imp 2934 2581
imp 2581 2934
imp 2936 89
imp 2935 2937
imp 1526 1527
all 2939
imp 2249 2275
all 2941
imp 2620 2626
all 2943
= 113 267
imp 2945 89
all 2946
imp 2947 89
imp 2944 2948
imp 2948 2944
imp 2950 89
imp 2949 2951
imp 2952 89
imp 1752 2953
imp 2942 2954
imp 2257 2955
imp 1746 2956
imp 2336 2678
all 2958
imp 2959 1314
imp 1314 2959
imp 2961 89
imp 2960 2962
imp 2963 89
imp 2393 2964
imp 2639 2965
imp 2348 2966
imp 2347 2967
all 2968
imp 2218 2432
all 2970
all 2971
imp 2972 2238
imp 2973 89
imp 2974 89
imp 247 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 569
all 2984
= 1329 17
imp 2986 89
all 2987
imp 2988 89
imp 2985 2989
imp 2989 2985
imp 2991 89
imp 2990 2992
imp 2993 89
imp 2497 2994
imp 2696 2995
imp 1219 2996
imp 2455 2997
all 2998
all 2999
spec 2819 5 2820
spec 3000 127 3001
spec 2969 112 3002
spec 2957 17 3003
mp 1537 3004 2837
mp 1538 3005 1772
imp 2915 2942
spec 2857 112 2878
spec 3007 17 3008
mp 1555 3009 1772
mp 2940 3006 3010
imp 2915 2283
spec 2885 112 2890
spec 3012 17 3013
mp 1555 3014 1772
mp 1537 3015 2837
mp 1538 3016 1772
mp 1544 3011 3017
mp 2935 1772 1772
intro 3019
intro 3020
mp 2938 3018 3021
intro 3022
dne 3023
imp 2854 2944
spec 2920 5 2927
spec 3025 1 3026
mp 1594 3027 1772
mp 2934 3024 3028
mp 2581 2932 3029
mp 1595 1772 3030
intro 3031
= 1 17
imp 1571 1456
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 1466 1583
imp 1537 3039
imp 3040 89
imp 3038 3041
imp 3042 89
imp 3043 89
imp 1454 3044
imp 3045 89
imp 3046 89
imp 1556 3047
imp 3048 89
imp 1453 1218
imp 2620 1456
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 1466 1752
imp 1746 3056
imp 3057 89
imp 3055 3058
imp 3059 89
imp 3060 89
imp 3050 3061
imp 3062 89
imp 3063 89
imp 2840 3064
imp 3065 89
imp 3066 1218
imp 2381 1456
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 1466 2393
imp 2347 3073
imp 3074 89
imp 3072 3075
imp 3076 89
imp 3077 89
imp 1454 3078
imp 3079 89
imp 3080 89
imp 2366 3081
imp 3082 89
imp 3083 1400
all 3084
spec 1481 267 1772
spec 3085 5 3086
spec 3067 1 3087
imp 191 1218
= 1364 5
imp 3090 89
imp 2620 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
= 1747 17
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 192 3101
imp 1746 3102
imp 3103 89
imp 3096 3104
imp 3105 89
imp 3106 89
imp 3089 3107
imp 3108 89
imp 3109 89
imp 2840 3110
imp 3111 89
subst 3112 127 0 1772 1772
mp 3049 3088 3113
refl 5
law 3115
subst 3033 5 0 3114 3116
imp 1453 1335
= 1043 0
imp 3119 89
imp 1526 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 1466 1544
imp 1537 3126
imp 3127 89
imp 3125 3128
imp 3129 89
imp 3130 89
imp 3118 3131
imp 3132 89
imp 3133 89
imp 1493 3134
imp 3135 89
imp 1453 1494
imp 2249 1456
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 3058
imp 3143 89
imp 3144 89
imp 3137 3145
imp 3146 89
imp 3147 89
imp 2212 3148
imp 3149 89
imp 3150 1494
spec 3085 112 3086
spec 3151 17 3152
imp 191 1494
= 1908 5
imp 3155 89
imp 2249 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
= 1747 127
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
imp 192 3166
imp 1746 3167
imp 3168 89
imp 3161 3169
imp 3170 89
imp 3171 89
imp 3154 3172
imp 3173 89
imp 3174 89
imp 2212 3175
imp 3176 89
subst 3177 127 0 1772 1772
mp 3136 3153 3178
subst 2590 0 5 3117 3179
mp 1595 1772 3180
intro 3181
mp 1538 3032 3182
intro 3183
dne 3184
mp 1595 1772 3185
intro 3186
imp 2854 2840
imp 2404 2366
all 3189
imp 2873 2473
all 3191
all 3192
spec 1486 267 1772
spec 3193 127 3194
spec 3190 5 3195
spec 3188 1 3196
mp 1594 3197 1772
mp 1492 3198 1772
subst 3033 5 0 3199 3116
imp 2915 2212
spec 3190 112 3195
spec 3201 17 3202
mp 1555 3203 1772
mp 1492 3204 1772
subst 2590 0 5 3200 3205
mp 1595 1772 3206
intro 3207
mp 2577 3187 3208
intro 3209
dne 3210
intro 3211
intro 3212
gen 3213
gen 3214
gen 3215
gen 3216
gen 3217
gen 3218
mp 1603 2576 3219
intro 3220
mp 1399 1772 1772
intro 3222
mp 1420 1772 1772
intro 3224
intro 3225
mp 1422 1772 3226
intro 3227
dne 3228
mp 1420 3223 3229
intro 3230
mp 1408 1772 1772
intro 3232
intro 3233
mp 1422 1772 3234
intro 3235
dne 3236
mp 1408 3231 3237
intro 3238
mp 1423 1772 1772
intro 3240
intro 3241
mp 1425 1772 3242
intro 3243
dne 3244
mp 1423 3239 3245
intro 3246
mp 1402 1772 1772
intro 3248
intro 3249
mp 1425 1772 3250
intro 3251
dne 3252
mp 1402 3247 3253
intro 3254
mp 1426 1772 1772
intro 3256
intro 3257
mp 1428 1772 3258
intro 3259
dne 3260
mp 1426 3255 3261
intro 3262
mp 1401 1772 1772
intro 3264
intro 3265
mp 1428 1772 3266
intro 3267
dne 3268
mp 1401 3263 3269
intro 3270
mp 1429 3271 1772
intro 3272
intro 3273
gen 3274
gen 3275
gen 3276
gen 3277
mp 1487 3221 3278
intro 3279
mp 1453 1772 2523
intro 3281
mp 1469 1772 1772
intro 3283
intro 3284
mp 1471 1772 3285
intro 3286
dne 3287
mp 1469 3282 3288
intro 3289
mp 1461 1772 1772
intro 3291
intro 3292
mp 1471 1772 3293
intro 3294
dne 3295
mp 1461 3290 3296
intro 3297
mp 1472 1772 1772
intro 3299
intro 3300
mp 1474 1772 3301
intro 3302
dne 3303
mp 1472 3298 3304
intro 3305
mp 1454 1772 1772
intro 3307
intro 3308
mp 1474 1772 3309
intro 3310
dne 3311
mp 1454 3306 3312
intro 3313
mp 1475 1772 1772
intro 3315
intro 3316
mp 1477 1772 3317
intro 3318
dne 3319
mp 1475 3314 3320
intro 3321
mp 1452 1772 1772
intro 3323
intro 3324
mp 1477 1772 3325
intro 3326
dne 3327
mp 1452 3322 3328
intro 3329
mp 1478 3330 1772
intro 3331
gen 3332
gen 3333
gen 3334
mp 1482 3280 3335
intro 3336
spec 567 5 1772
imp 1363 1365
imp 1555 3339
= 1364 584
imp 3341 89
imp 2249 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 2257 3101
imp 1746 3348
imp 3349 89
imp 3347 3350
imp 3351 89
imp 3352 89
imp 2214 3353
imp 3354 89
imp 3355 89
imp 2212 3356
imp 3357 89
imp 1526 1572
imp 3358 3359
all 3360
imp 2302 1218
imp 2304 1218
imp 1165 2322
all 3364
all 3365
imp 3366 1352
imp 3367 89
imp 3368 89
imp 247 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
= 1364 591
imp 3378 89
imp 3377 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
= 2349 17
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 2348 3389
imp 2347 3390
imp 3391 89
imp 3384 3392
imp 3393 89
imp 3394 89
imp 3363 3395
imp 3396 89
imp 3397 89
imp 3362 3398
imp 3399 89
imp 1737 2275
imp 3400 3401
all 3402
all 3403
imp 2414 1218
imp 1165 2432
all 3406
all 3407
imp 3408 1352
imp 3409 89
imp 3410 89
imp 247 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 1366
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
= 2456 17
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 1372 3429
imp 2455 3430
imp 3431 89
imp 3424 3432
imp 3433 89
imp 3434 89
imp 1336 3435
imp 3436 89
imp 3437 89
imp 3405 3438
imp 3439 89
imp 2381 1265
imp 3440 3441
all 3442
all 3443
all 3444
spec 1394 127 1772
spec 3445 112 3446
spec 3404 17 3447
spec 3361 5 3448
spec 3340 1 3449
mp 1388 3450 1772
mp 1209 3451 1772
mp 1265 3338 3452
intro 3453
intro 3454
gen 3455
intro 3456
gen 3457
gen 3458
gen 3459
gen 3460
mp 1447 3337 3461
intro 3462
mp 1412 1772 1772
mp 1219 3464 1772
intro 3465
mp 1420 3466 3229
intro 3467
mp 1408 3468 3237
intro 3469
mp 1423 3470 3245
intro 3471
mp 1402 3472 3253
intro 3473
mp 1426 3474 3261
intro 3475
mp 1401 3476 3269
intro 3477
mp 1429 3478 1772
intro 3479
intro 3480
intro 3481
gen 3482
gen 3483
gen 3484
gen 3485
mp 1440 3463 3486
intro 3487
intro 3452
gen 3489
intro 3490
gen 3491
gen 3492
gen 3493
gen 3494
mp 1435 3488 3495
intro 3496
* 5 17
= 3498 127
imp 1339 1184
imp 3500 89
imp 3501 89
imp 247 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
= 634 1283
imp 3511 89
all 3512
imp 3513 89
+ 1288 127
= 17 3515
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
imp 3514 3520
imp 3521 89
imp 3522 89
imp 1515 3523
imp 3524 89
imp 3525 89
imp 247 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 1526 104
imp 3534 3535
= 634 2224
imp 3537 89
all 3538
imp 3539 89
+ 2229 127
= 17 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 3540 3546
imp 3547 89
imp 3548 89
imp 2221 3549
imp 3550 89
imp 3551 89
imp 247 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 2249 104
imp 3560 3561
all 3562
imp 2370 1067
imp 3564 89
imp 3565 89
imp 247 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 2381 104
imp 3574 3575
all 3576
all 3577
spec 1083 267 1772
spec 3578 112 3579
spec 3563 1 3580
spec 3536 5 3581
mp 1363 3582 1772
mp 3510 3583 1772
subst 1527 1 5 3584 1772
intro 3585
mp 1365 1772 1772
intro 3587
intro 3588
mp 1367 1772 3589
intro 3590
dne 3591
mp 1365 3586 3592
intro 3593
mp 1363 1772 1772
intro 3595
intro 3596
mp 1367 1772 3597
intro 3598
dne 3599
mp 1363 3594 3600
intro 3601
mp 1368 3602 1772
mp 3499 1772 3603
intro 3604
gen 3605
mp 1370 1772 3606
intro 3607
dne 3608
intro 3609
mp 1379 1772 1772
intro 3611
intro 3612
mp 1381 1772 3613
intro 3614
dne 3615
mp 1379 3610 3616
intro 3617
mp 1371 1772 1772
intro 3619
intro 3620
mp 1381 1772 3621
intro 3622
dne 3623
mp 1371 3618 3624
intro 3625
mp 1382 1772 1772
intro 3627
intro 3628
mp 1384 1772 3629
intro 3630
dne 3631
mp 1382 3626 3632
intro 3633
mp 1336 1772 1772
intro 3635
intro 3636
mp 1384 1772 3637
intro 3638
dne 3639
mp 1336 3634 3640
intro 3641
mp 1385 1772 1772
intro 3643
intro 3644
mp 1387 1772 3645
intro 3646
dne 3647
mp 1385 3642 3648
intro 3649
mp 1334 1772 1772
intro 3651
intro 3652
mp 1387 1772 3653
intro 3654
dne 3655
mp 1334 3650 3656
intro 3657
mp 1388 3658 1772
intro 3659
intro 3660
gen 3661
gen 3662
gen 3663
gen 3664
gen 3665
mp 1395 3497 3666
intro 3667
imp 1264 89
all 3669
imp 755 1512
all 3671
all 3672
imp 3673 849
imp 3674 89
imp 3675 89
imp 247 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
spec 907 127 1772
spec 3687 5 3688
imp 2218 1512
all 3690
all 3691
imp 3692 2238
imp 3693 89
imp 3694 89
imp 247 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 755 1723
all 3706
all 3707
imp 3708 849
imp 3709 89
imp 3710 89
imp 247 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
spec 907 267 1772
spec 3722 127 3723
* 17 591
* 3725 1
= 3726 267
imp 3727 89
all 3728
imp 3729 89
* 17 112
= 3726 3731
imp 3732 89
all 3733
imp 3734 89
imp 1400 89
* 112 762
* 3737 1
= 3738 148
imp 3739 89
all 3740
imp 3741 89
imp 3742 2392
imp 1219 3743
* 146 1
= 3745 1670
imp 3746 89
all 3747
imp 3748 89
imp 3749 912
imp 1372 3750
all 3751
spec 1228 5 1772
spec 3752 584 3753
spec 3744 17 3754
= 267 1
subst 3033 5 0 1772 3116
spec 49 17 1772
subst 3119 0 5 3757 3758
= 1 3731
refl 3498
law 3761
subst 3760 3498 127 1772 3762
subst 3756 3498 0 3759 3763
mp 1494 1772 3764
intro 3765
mp 3736 3755 3766
= 3738 5
imp 3768 89
all 3769
imp 3770 89
subst 3771 127 3498 3763 1772
mp 3735 3767 3772
mp 2261 1772 3773
intro 3774
= 3726 5
imp 3776 89
all 3777
imp 3778 89
= 3738 17
imp 3780 89
all 3781
imp 3782 89
imp 912 3771
imp 3783 3784
* 127 795
* 3786 1
= 3787 17
imp 3788 89
all 3789
imp 3790 89
= 3787 5
imp 3792 89
all 3793
imp 3794 89
imp 912 3795
imp 3791 3796
all 3797
spec 920 922 1772
spec 3798 1 3799
spec 3785 127 3800
= 169 2222
imp 3802 89
all 3803
imp 3804 89
imp 3805 1512
all 3806
all 3807
s 3786
+ 3809 1
s 861
* 3811 5
s 3812
= 3810 3813
imp 3814 89
all 3815
imp 3816 89
* 1 3813
+ 3818 3786
= 17 3819
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 3817 3824
imp 3825 89
imp 3826 89
imp 3808 3827
imp 3828 89
imp 3829 89
imp 247 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
= 634 584
imp 3839 89
all 3840
imp 3841 89
+ 635 1
= 3843 591
imp 3844 89
all 3845
imp 3846 89
= 169 2647
imp 3848 89
all 3849
imp 3850 89
imp 3851 1723
all 3852
all 3853
* 267 1234
s 3855
+ 3856 1
s 1281
* 3858 5
s 3859
= 3857 3860
imp 3861 89
all 3862
imp 3863 89
* 1 3860
+ 3865 3855
= 17 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 3864 3871
imp 3872 89
imp 3873 89
imp 3854 3874
imp 3875 89
imp 3876 89
imp 247 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 2643 1723
all 3886
all 3887
imp 3888 2663
imp 3889 89
imp 3890 89
imp 247 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 3771
imp 3885 3900
imp 3847 3901
+ 861 1
= 3903 762
imp 3904 89
all 3905
imp 3906 89
= 169 2704
imp 3908 89
all 3909
imp 3910 89
imp 3911 2322
all 3912
all 3913
s 2222
* 3915 5
s 3916
= 634 3917
imp 3918 89
all 3919
imp 3920 89
* 1 3917
+ 3922 127
= 17 3923
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
imp 3921 3928
imp 3929 89
imp 3930 89
imp 3914 3931
imp 3932 89
imp 3933 89
imp 247 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 2700 2322
all 3943
all 3944
imp 3945 2720
imp 3946 89
imp 3947 89
imp 247 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3956 912
imp 3942 3957
imp 3907 3958
all 3959
+ 1281 1
= 3961 112
imp 3962 89
all 3963
imp 3964 89
s 1496
= 169 3966
imp 3967 89
all 3968
imp 3969 89
imp 3970 2432
all 3971
all 3972
s 2647
* 3974 5
s 3975
= 634 3976
imp 3977 89
all 3978
imp 3979 89
* 1 3976
+ 3981 127
= 17 3982
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
imp 3980 3987
imp 3988 89
imp 3989 89
imp 3973 3990
imp 3991 89
imp 3992 89
imp 247 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 2487 912
imp 4001 4002
imp 3965 4003
all 4004
all 4005
imp 1165 2769
all 4007
all 4008
imp 4009 1184
imp 4010 89
imp 4011 89
imp 247 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 2783 912
imp 4020 4021
imp 132 4022
all 4023
all 4024
all 4025
spec 1216 584 1772
spec 4026 371 4027
spec 4006 267 4028
spec 3960 922 4029
spec 3902 1 4030
= 1488 127
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
spec 2834 112 2835
mp 4036 4037 1772
mp 3842 4031 4038
imp 1165 1512
all 4040
all 4041
imp 4042 1184
imp 4043 89
imp 4044 89
imp 247 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 1277 1723
all 4054
all 4055
imp 4056 1297
imp 4057 89
imp 4058 89
imp 247 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
* 112 1234
s 4068
+ 4069 1
= 4070 3860
imp 4071 89
all 4072
imp 4073 89
+ 3865 4068
= 17 4075
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
imp 4074 4080
imp 4081 89
imp 4082 89
imp 3854 4083
imp 4084 89
imp 4085 89
imp 247 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4067 4094
imp 755 2322
all 4096
all 4097
imp 4098 849
imp 4099 89
imp 4100 89
imp 247 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 865 2322
all 4110
all 4111
* 112 1496
s 4113
+ 4114 1
= 4115 874
imp 4116 89
all 4117
imp 4118 89
+ 879 4113
= 17 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4119 4125
imp 4126 89
imp 4127 89
imp 4112 4128
imp 4129 89
imp 4130 89
imp 247 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4109 4139
all 4140
spec 902 584 1772
spec 4141 112 4142
spec 4095 5 4143
mp 4053 4144 1772
mp 3838 4039 4145
mp 3703 4146 1772
mp 3779 3801 4147
imp 3899 2598
spec 4149 1 1772
mp 3703 4150 1772
mp 440 4148 4151
mp 3730 3775 4152
intro 4153
imp 4067 1527
spec 4155 5 1772
mp 4053 4156 1772
mp 3499 4154 4157
mp 89 1772 4158
intro 4159
gen 4160
mp 3705 3724 4161
intro 4162
dne 4163
mp 89 1772 4164
intro 4165
gen 4166
mp 3670 3689 4167
intro 4168
dne 4169
intro 4170
dne 4171
intro 4172
mp 1315 1772 4173
imp 4042 1352
imp 4175 89
imp 4176 89
imp 247 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
spec 3722 17 3723
= 70 267
imp 4189 89
all 4190
imp 4191 89
= 1413 17
imp 4193 89
all 4194
imp 4195 89
imp 912 1417
imp 4196 4197
all 4198
spec 920 5 1772
spec 4199 1 4200
spec 918 127 4201
imp 3692 3549
imp 4203 89
imp 4204 89
imp 247 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
= 1701 267
imp 4214 89
all 4215
imp 4216 89
= 3843 2649
imp 4218 89
all 4219
imp 4220 89
+ 2654 267
= 17 4222
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 4221 4227
imp 4228 89
imp 4229 89
imp 3888 4230
imp 4231 89
imp 4232 89
imp 247 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4067 916
imp 4241 4242
imp 4217 4243
= 2298 584
imp 4245 89
all 4246
imp 4247 89
= 634 2706
imp 4249 89
all 4250
imp 4251 89
+ 2711 127
= 17 4253
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 4252 4258
imp 4259 89
imp 4260 89
imp 3945 4261
imp 4262 89
imp 4263 89
imp 247 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 2218 2322
all 4273
all 4274
imp 4275 2238
imp 4276 89
imp 4277 89
imp 247 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 912
imp 4272 4287
imp 4248 4288
all 4289
= 2410 112
imp 4291 89
all 4292
imp 4293 89
= 169 2306
imp 4295 89
all 4296
imp 4297 89
imp 4298 2432
all 4299
all 4300
* 3966 5
s 4302
= 634 4303
imp 4304 89
all 4305
imp 4306 89
* 1 4303
+ 4308 127
= 17 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
imp 4307 4314
imp 4315 89
imp 4316 89
imp 4301 4317
imp 4318 89
imp 4319 89
imp 247 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 4002
imp 4294 4329
all 4330
all 4331
spec 4026 267 4027
spec 4332 112 4333
spec 4290 5 4334
spec 4244 1 4335
mp 4035 4336 1772
mp 4213 4337 1772
mp 4185 4338 1772
mp 912 4202 4339
spec 438 17 1772
spec 4155 1 1772
mp 4185 4342 1772
mp 1365 4341 4343
intro 4344
mp 440 4340 4345
mp 4192 1772 4346
intro 4347
gen 4348
mp 4187 4188 4349
intro 4350
dne 4351
intro 4352
gen 4353
intro 4354
mp 1316 4174 4355
intro 4356
intro 4357
intro 4358
intro 4359
intro 4360
gen 4361
gen 4362
gen 4363
gen 4364
gen 4365
mp 1328 3668 4366
intro 4367
spec 328 1 1772
= 127 193
imp 4370 89
all 4371
spec 198 112 1772
mp 1372 4373 1772
= 148 17
* 148 193
= 4376 220
* 146 193
* 112 193
= 4378 4379
= 146 112
imp 4380 4381
* 1123 193
= 4383 221
= 1123 5
imp 4384 4385
all 4386
spec 229 148 1772
spec 4387 17 4388
spec 4382 1 4389
= 3745 326
* 146 267
= 4392 1
* 127 112
* 4394 5
* 267 127
* 4396 17
= 4397 1
* 1 267
= 1268 4399
spec 66 127 1772
spec 4400 17 4401
subst 4398 146 1888 4402 1772
* 112 127
* 5 4404
= 1 4397
* 4404 5
* 127 267
* 4408 17
= 4409 1
* 112 1843
* 127 1860
= 4412 1
* 1871 127
* 1888 1
* 17 1413
= 4415 4416
* 148 1
* 112 59
= 4418 4419
all 4420
spec 86 5 1772
spec 4421 112 4422
spec 4417 127 4423
* 148 127
= 4392 4399
refl 4425
law 4427
subst 4426 148 1871 1951 4428
= 1 4392
* 127 70
= 3745 4431
* 1689 1
* 267 59
= 4433 4434
all 4435
spec 86 112 1772
spec 4436 5 4437
spec 4432 127 4438
subst 4430 4425 4411 4439 4428
subst 4413 4425 4414 4429 4440
subst 4413 4414 4405 4424 4441
* 112 1670
* 127 2019
= 4444 1413
spec 4400 5 4401
refl 4443
law 4447
subst 4445 1670 1843 4446 4448
* 4408 1
* 127 1268
= 4450 4451
spec 4436 127 4437
spec 4452 5 4453
subst 4410 4443 4411 4449 4454
subst 4410 4411 4405 4442 4455
= 4397 1364
spec 4400 112 4401
refl 4395
law 4459
subst 4457 4394 4404 4458 4460
subst 4398 4407 4405 4456 4461
subst 4406 4395 4405 4462 4460
subst 4393 4414 4405 4424 4429
subst 4393 4405 4395 4463 4464
subst 4393 4395 1888 4403 4465
subst 4391 127 193 1772 4466
mp 4377 4390 4467
mp 4375 1772 4468
intro 4469
gen 4470
mp 4372 4374 4471
intro 4472
dne 4473
mp 909 4369 4474
intro 4475
mp 330 1772 4476
intro 4477
gen 4478
mp 1223 1772 4479
intro 4480
dne 4481
intro 4482
intro 4483
gen 4484
gen 4485
gen 4486
mp 1229 4368 4487
intro 4488
spec 3722 1 3723
= 3843 1283
imp 4491 89
all 4492
imp 4493 89
+ 1288 267
= 17 4495
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 4494 4500
imp 4501 89
imp 4502 89
imp 1515 4503
imp 4504 89
imp 4505 89
imp 247 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
* 584 112
s 4515
+ 4516 1
= 4517 1283
imp 4518 89
all 4519
imp 4520 89
+ 1288 4515
= 17 4522
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
imp 4521 4527
imp 4528 89
imp 4529 89
imp 1515 4530
imp 4531 89
imp 4532 89
imp 247 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
* 591 127
s 4542
+ 4543 1
= 4544 2224
imp 4545 89
all 4546
imp 4547 89
+ 2229 4542
= 17 4549
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
imp 4548 4554
imp 4555 89
imp 4556 89
imp 2221 4557
imp 4558 89
imp 4559 89
imp 247 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
= 1670 1
imp 2249 4569
imp 4568 4570
= 634 2649
imp 4572 89
all 4573
imp 4574 89
+ 2654 127
= 17 4576
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 4575 4581
imp 4582 89
imp 4583 89
imp 2646 4584
imp 4585 89
imp 4586 89
imp 247 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 2674 104
imp 4595 4596
all 4597
imp 2476 1067
imp 4599 89
imp 4600 89
imp 247 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 2487 104
imp 4609 4610
all 4611
all 4612
spec 1083 584 1772
spec 4613 127 4614
spec 4598 326 4615
spec 4571 17 4616
imp 583 1723
all 4618
all 4619
s 1851
= 4544 4621
imp 4622 89
all 4623
imp 4624 89
* 1 4621
+ 4626 4542
= 17 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 4625 4632
imp 4633 89
imp 4634 89
imp 4620 4635
imp 4636 89
imp 4637 89
imp 247 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
+ 1496 591
= 169 4647
imp 4648 89
all 4649
imp 4650 89
imp 4651 1723
all 4652
all 4653
* 591 112
s 4655
+ 4656 1
+ 795 267
s 4658
* 4659 5
s 4660
= 4657 4661
imp 4662 89
all 4663
imp 4664 89
* 1 4661
+ 4666 4655
= 17 4667
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
imp 4665 4672
imp 4673 89
imp 4674 89
imp 4654 4675
imp 4676 89
imp 4677 89
imp 247 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 1737 4686
+ 1707 584
= 169 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 2322
all 4693
all 4694
* 762 112
s 4696
+ 4697 1
+ 1234 127
s 4699
* 4700 5
s 4701
= 4698 4702
imp 4703 89
all 4704
imp 4705 89
* 1 4702
+ 4707 4696
= 17 4708
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
imp 4706 4713
imp 4714 89
imp 4715 89
imp 4695 4716
imp 4717 89
imp 4718 89
imp 247 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4109 4727
all 4728
= 3903 2224
imp 4730 89
all 4731
imp 4732 89
+ 2229 584
= 17 4734
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
imp 4733 4739
imp 4740 89
imp 4741 89
imp 3692 4742
imp 4743 89
imp 4744 89
imp 247 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 755 2432
all 4754
all 4755
imp 4756 849
imp 4757 89
imp 4758 89
imp 247 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
+ 2306 584
= 169 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 2432
all 4773
all 4774
+ 1496 127
s 4776
* 4777 5
s 4778
= 1125 4779
imp 4780 89
all 4781
imp 4782 89
* 1 4779
+ 4784 1123
= 17 4785
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 4783 4790
imp 4791 89
imp 4792 89
imp 4775 4793
imp 4794 89
imp 4795 89
imp 247 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4767 4804
all 4805
all 4806
imp 3899 4807
imp 755 2769
all 4809
all 4810
imp 4811 849
imp 4812 89
imp 4813 89
imp 247 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 1119 2769
all 4823
all 4824
imp 4825 1143
imp 4826 89
imp 4827 89
imp 247 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4822 4836
all 4837
all 4838
imp 4109 4839
all 4840
spec 1160 584 1772
spec 4841 267 4842
spec 4808 112 4843
mp 4753 4844 1772
spec 4729 5 4845
spec 4687 1 4846
mp 3684 4847 1772
subst 4646 547 127 1772 4848
mp 4541 4617 4849
mp 4514 4850 1772
= 326 326
= 1413 1670
imp 4853 89
spec 4854 1 1772
mp 4852 4855 1989
intro 4856
subst 1272 326 17 4851 4857
mp 2168 1772 4858
intro 4859
gen 4860
mp 3686 4490 4861
intro 4862
dne 4863
mp 330 1772 4864
intro 4865
gen 4866
mp 131 1772 4867
intro 4868
dne 4869
intro 4870
intro 4871
intro 4872
gen 4873
gen 4874
gen 4875
gen 4876
gen 4877
mp 1217 4489 4878
intro 4879
imp 865 1100
all 4881
all 4882
imp 4883 981
imp 4884 89
imp 4885 89
imp 247 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
+ 762 861
= 169 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 1100
all 4900
all 4901
+ 584 633
s 4903
* 4904 5
s 4905
= 1125 4906
imp 4907 89
all 4908
imp 4909 89
* 1 4906
+ 4911 1123
= 17 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4910 4917
imp 4918 89
imp 4919 89
imp 4902 4920
imp 4921 89
imp 4922 89
imp 247 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4894 4931
all 4932
imp 1156 4933
all 4934
imp 2529 953
imp 4936 89
imp 4937 89
imp 247 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
+ 591 0
= 169 4947
imp 4948 89
all 4949
imp 4950 89
imp 4951 1012
all 4952
all 4953
s 4394
+ 4955 1
+ 267 0
s 4957
* 4958 5
s 4959
= 4956 4960
imp 4961 89
all 4962
imp 4963 89
* 1 4960
+ 4965 4394
= 17 4966
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
imp 4964 4971
imp 4972 89
imp 4973 89
imp 4954 4974
imp 4975 89
imp 4976 89
imp 247 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4946 4985
all 4986
ind 1156
+ 762 0
= 169 4989
imp 4990 89
all 4991
imp 4992 89
imp 4993 1100
all 4994
all 4995
+ 584 0
s 4997
* 4998 5
s 4999
= 737 5000
imp 5001 89
all 5002
imp 5003 89
* 1 5000
+ 5005 112
= 17 5006
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
imp 5004 5011
imp 5012 89
imp 5013 89
imp 4996 5014
imp 5015 89
imp 5016 89
imp 247 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
= 1 69
= 70 17
= 1 5
imp 2157 965
spec 967 112 1772
spec 5029 1 5030
mp 4946 5031 1772
refl 1
law 5033
subst 5028 1 51 5032 5034
spec 53 5 1772
subst 5027 51 1 5035 5036
refl 59
law 5038
subst 5026 59 5 5037 5039
imp 583 1100
all 5041
all 5042
= 3843 4621
imp 5044 89
all 5045
imp 5046 89
+ 4626 267
= 17 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 5047 5053
imp 5054 89
imp 5055 89
imp 5043 5056
imp 5057 89
imp 5058 89
imp 247 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
+ 112 0
= 1 5068
add0 17
law 5070
refl 1918
law 5072
subst 5069 1918 17 5071 5073
subst 5067 17 1918 5074 1772
subst 5025 5 59 5040 5075
intro 5076
gen 5077
mp 4987 4988 5078
= 5 4399
imp 5080 89
imp 1264 5081
imp 5082 89
imp 5083 89
all 5084
= 169 1281
imp 5086 89
all 5087
imp 5088 89
imp 5089 1250
all 5090
all 5091
s 635
* 5093 5
s 5094
= 737 5095
imp 5096 89
all 5097
imp 5098 89
* 1 5095
+ 5100 112
= 17 5101
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
imp 5099 5106
imp 5107 89
imp 5108 89
imp 5092 5109
imp 5110 89
imp 5111 89
imp 247 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
* 1 584
= 5 5121
imp 5122 89
imp 4185 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5120 5128
imp 865 1512
all 5130
all 5131
imp 5132 981
imp 5133 89
imp 5134 89
imp 247 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
* 1 591
= 5 5144
imp 5145 89
imp 1737 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5143 5151
all 5152
spec 1053 127 1772
spec 5153 5 5154
spec 5129 1 5155
mp 4894 5156 1772
+ 795 1281
= 169 5158
imp 5159 89
all 5160
imp 5161 89
imp 5162 1250
all 5163
all 5164
* 584 127
s 5166
+ 5167 1
+ 591 635
s 5169
* 5170 5
s 5171
= 5168 5172
imp 5173 89
all 5174
imp 5175 89
* 1 5172
+ 5177 5166
= 17 5178
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
imp 5176 5183
imp 5184 89
imp 5185 89
imp 5165 5186
imp 5187 89
imp 5188 89
imp 247 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
+ 1234 2222
= 169 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 1512
all 5203
all 5204
s 4895
* 5206 5
s 5207
= 737 5208
imp 5209 89
all 5210
imp 5211 89
* 1 5208
+ 5213 112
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
imp 247 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
* 326 267
* 1670 584
= 5235 1
* 112 4399
* 127 922
= 5238 1413
subst 3033 5 4399 1772 3116
refl 5237
law 5241
subst 5239 4399 5 5240 5242
* 1 869
= 1 5238
= 5238 1
* 1043 267
* 1843 1
* 5 1413
= 5248 5249
spec 86 1 1772
spec 85 112 5251
spec 5250 267 5252
= 5235 5121
refl 5234
law 5255
subst 5254 326 1043 1986 5256
= 1 5235
* 1670 1
* 127 59
= 5259 5260
spec 4436 1 4437
spec 5261 267 5262
subst 5258 5234 5237 5263 5256
subst 5246 5234 5247 5257 5264
subst 5246 5247 5244 5253 5265
subst 5245 5237 5244 5266 5242
subst 5236 5247 5244 5253 5257
subst 5236 5244 5237 5267 5268
subst 5236 5237 148 5243 5269
imp 583 1512
all 5271
all 5272
* 4542 795
s 5274
+ 5275 1
= 5276 4621
imp 5277 89
all 5278
imp 5279 89
+ 4626 5274
= 17 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 5280 5286
imp 5287 89
imp 5288 89
imp 5273 5289
imp 5290 89
imp 5291 89
imp 247 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
s 133
+ 127 168
+ 267 112
s 5303
= 5304 1
+ 17 127
+ 51 5306
+ 267 371
= 1 5308
= 5308 1
+ 127 1877
+ 51 112
+ 267 5312
= 5313 1
+ 51 133
+ 51 5303
= 5316 304
+ 1 267
= 1329 5318
spec 15 127 1772
spec 5319 17 5320
refl 5315
law 5322
subst 5317 133 5306 5321 5323
+ 267 304
+ 51 1329
= 5325 5326
+ 584 8
+ 5 1488
= 5328 5329
all 5330
spec 34 127 1772
spec 5331 51 5332
spec 5327 17 5333
subst 5314 5315 5307 5324 5334
= 5308 1329
= 371 1
+ 1 112
= 113 5338
spec 15 17 1772
spec 5339 51 5340
= 1 1980
= 1980 1
s 5068
= 5344 193
refl 1919
law 5346
subst 5345 1918 17 5071 5347
addS 17 0
law 5349
subst 5343 1919 168 5348 5350
refl 1868
law 5352
subst 5342 1868 168 5351 5353
subst 5337 1868 1877 5341 5354
refl 5302
law 5356
subst 5336 168 1877 5355 5357
subst 5310 5311 5307 5335 5358
subst 5309 5302 5307 5359 5357
+ 5306 51
+ 112 267
+ 5362 51
= 5363 1
+ 51 127
+ 17 5365
+ 112 304
+ 51 113
= 5367 5368
+ 127 8
+ 5 128
= 5370 5371
all 5372
spec 34 17 1772
spec 5373 51 5374
spec 5369 127 5375
+ 127 51
+ 17 5377
+ 267 51
+ 112 5379
= 5380 113
spec 5319 51 5320
refl 5378
law 5383
subst 5381 5377 5365 5382 5384
+ 5362 1
+ 112 1329
= 5386 5387
+ 127 5
+ 5389 1
= 5390 5370
all 5391
spec 23 17 1772
spec 5392 127 5393
spec 5388 51 5394
subst 5364 5378 5366 5385 5395
subst 5364 5366 5307 5376 5396
s 5306
= 1 5363
+ 5306 0
s 5400
+ 5362 0
s 5402
= 5403 193
add0 5306
law 5405
refl 5401
law 5407
subst 5404 5400 5306 5406 5408
addS 5306 0
law 5410
subst 5364 5401 5398 5409 5411
refl 5361
law 5413
subst 5399 5361 5398 5412 5414
= 5304 193
refl 5301
law 5417
subst 5416 133 5306 5321 5418
subst 5305 5398 5361 5415 5419
subst 5305 5361 5307 5397 5420
subst 5305 5307 5302 5360 5421
+ 795 591
= 169 5423
imp 5424 89
all 5425
imp 5426 89
imp 5427 1250
all 5428
all 5429
+ 591 267
s 5431
* 5432 5
s 5433
= 4517 5434
imp 5435 89
all 5436
imp 5437 89
* 1 5434
+ 5439 4515
= 17 5440
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 5438 5445
imp 5446 89
imp 5447 89
imp 5430 5448
imp 5449 89
imp 5450 89
imp 247 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
+ 1234 762
= 169 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 1512
all 5465
all 5466
s 1115
* 5468 5
s 5469
= 737 5470
imp 5471 89
all 5472
imp 5473 89
* 1 5470
+ 5475 112
= 17 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 5474 5481
imp 5482 89
imp 5483 89
imp 5467 5484
imp 5485 89
imp 5486 89
imp 247 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
s 5460
= 169 5496
imp 5497 89
all 5498
imp 5499 89
imp 5500 1512
all 5501
all 5502
* 112 795
s 5504
+ 5505 1
s 5468
* 5507 5
s 5508
= 5506 5509
imp 5510 89
all 5511
imp 5512 89
* 1 5509
+ 5514 5504
= 17 5515
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
imp 5513 5520
imp 5521 89
imp 5522 89
imp 5503 5523
imp 5524 89
imp 5525 89
imp 247 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5495 5534
imp 865 1723
all 5536
all 5537
= 4070 874
imp 5539 89
all 5540
imp 5541 89
+ 879 4068
= 17 5543
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
imp 5542 5548
imp 5549 89
imp 5550 89
imp 5538 5551
imp 5552 89
imp 5553 89
imp 247 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 3719 5562
all 5563
spec 902 267 1772
spec 5564 133 5565
spec 5535 326 5566
= 4657 5470
imp 5568 89
all 5569
imp 5570 89
+ 5475 4655
= 17 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
imp 5571 5577
imp 5578 89
imp 5579 89
imp 5467 5580
imp 5581 89
imp 5582 89
imp 247 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
imp 4185 5591
spec 5592 1 1772
mp 1264 5593 1772
mp 5459 5567 5594
subst 5300 5301 5302 5422 5595
subst 5233 5234 148 5270 5596
intro 5597
mp 5080 1772 1772
intro 5599
intro 5600
mp 5082 1772 5601
intro 5602
dne 5603
mp 5080 5598 5604
intro 5605
mp 1264 1772 1772
intro 5607
intro 5608
mp 5082 1772 5609
intro 5610
dne 5611
mp 1264 5606 5612
intro 5613
mp 5083 5614 1772
mp 5197 1772 5615
intro 5616
gen 5617
mp 5085 5157 5618
intro 5619
dne 5620
intro 5621
gen 5622
intro 5623
gen 5624
mp 4935 5079 5625
intro 5626
gen 5627
gen 5628
gen 5629
mp 1161 4880 5630
intro 5631
imp 5089 1012
all 5633
all 5634
= 634 5095
imp 5636 89
all 5637
imp 5638 89
+ 5100 127
= 17 5640
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
imp 5639 5645
imp 5646 89
imp 5647 89
imp 5635 5648
imp 5649 89
imp 5650 89
imp 247 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 5635 5109
imp 5660 89
imp 5661 89
imp 247 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 5670 104
imp 5659 5671
all 5672
all 5673
imp 1082 5674
all 5675
imp 251 845
all 5677
all 5678
= 634 234
imp 5680 89
all 5681
imp 5682 89
+ 239 127
= 17 5684
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
imp 5683 5689
imp 5690 89
imp 5691 89
imp 5679 5692
imp 5693 89
imp 5694 89
imp 247 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5679 953
imp 5704 89
imp 5705 89
imp 247 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 104
imp 5703 5715
all 5716
all 5717
ind 1082
= 17 1
imp 4946 965
spec 967 17 1772
spec 5721 1 5722
mp 5714 5723 1772
subst 5028 1 51 5724 5034
spec 5721 5 5722
mp 5703 5726 1772
subst 5720 51 1 5725 5727
intro 5728
intro 5729
gen 5730
gen 5731
mp 5718 5719 5732
imp 1168 1352
imp 5734 89
imp 5735 89
imp 247 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
= 17 1908
imp 5745 89
imp 5744 5746
imp 5747 89
imp 5748 89
all 5749
imp 3805 1100
all 5751
all 5752
= 737 3813
imp 5754 89
all 5755
imp 5756 89
+ 3818 112
= 17 5758
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
imp 5757 5763
imp 5764 89
imp 5765 89
imp 5753 5766
imp 5767 89
imp 5768 89
imp 247 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 1308 5081
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5777 5782
imp 865 1250
all 5784
all 5785
imp 5786 981
imp 5787 89
imp 5788 89
imp 247 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
imp 1571 5123
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5797 5802
all 5803
spec 1053 112 1772
spec 5804 17 5805
spec 5783 5 5806
mp 5659 5807 1772
= 17 4399
imp 5809 89
imp 1308 5810
imp 5811 89
imp 5812 89
all 5813
= 634 3813
imp 5815 89
all 5816
imp 5817 89
+ 3818 127
= 17 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 5818 5824
imp 5825 89
imp 5826 89
imp 5753 5827
imp 5828 89
imp 5829 89
imp 247 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 3851 1250
all 5839
all 5840
= 737 3860
imp 5842 89
all 5843
imp 5844 89
+ 3865 112
= 17 5846
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
imp 5845 5851
imp 5852 89
imp 5853 89
imp 5841 5854
imp 5855 89
imp 5856 89
imp 247 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 3703 5123
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5865 5870
spec 5153 112 5154
spec 5871 5 5872
mp 5838 5873 1772
= 112 17
* 17 584
= 5876 1
= 1 112
mp 5809 1772 1772
intro 5879
intro 5880
mp 5811 1772 5881
intro 5882
dne 5883
refl 17
law 5885
subst 5878 17 4399 5884 5886
= 5876 5121
imp 1280 3523
imp 5889 89
imp 5890 89
imp 247 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
= 3843 2224
imp 5900 89
all 5901
imp 5902 89
+ 2229 267
= 17 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 5903 5909
imp 5910 89
imp 5911 89
imp 3692 5912
imp 5913 89
imp 5914 89
imp 247 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 3703 5720
imp 5923 5924
imp 3888 4584
imp 5926 89
imp 5927 89
imp 247 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 3899 104
imp 5936 5937
all 5938
spec 5939 5 1772
spec 5925 1 5940
= 112 268
imp 5942 89
imp 5899 5943
mp 5899 1772 1772
intro 5945
intro 5946
mp 5944 1772 5947
intro 5948
dne 5949
mp 5899 5941 5950
mp 1308 1772 1772
intro 5952
intro 5953
mp 5811 1772 5954
intro 5955
dne 5956
mp 1308 5951 5957
refl 268
law 5959
subst 5888 5 1 5958 5960
subst 5877 4399 17 5887 5961
mp 5942 1772 1772
intro 5963
intro 5964
mp 5944 1772 5965
intro 5966
dne 5967
subst 2590 268 17 5962 5968
mp 5875 1772 5969
intro 5970
gen 5971
mp 5814 5874 5972
intro 5973
dne 5974
mp 37 1772 5975
intro 5976
gen 5977
mp 5750 5808 5978
intro 5979
dne 5980
intro 5981
intro 5982
gen 5983
gen 5984
intro 5985
gen 5986
mp 5676 5733 5987
gen 5988
mp 1084 5632 5989
intro 5990
imp 5750 89
= 112 4399
imp 5993 89
imp 1308 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
* 635 17
s 6000
= 7 6001
imp 6002 89
all 6003
imp 6004 89
* 1 6001
+ 6006 5
= 112 6007
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
imp 6005 6012
imp 6013 89
imp 6014 89
all 6015
= 267 259
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
imp 257 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
all 6026
spec 408 5 1772
spec 6027 1 6028
spec 406 112 6029
= 127 5121
imp 6031 89
imp 3703 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
spec 6035 1 1772
= 127 240
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
imp 238 6043
imp 6044 89
= 584 259
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
imp 257 6050
imp 6051 89
= 584 1092
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
imp 1091 6057
imp 6058 89
imp 6052 6059
imp 1165 6060
all 6061
all 6062
= 169 1170
imp 6064 89
all 6065
imp 6066 89
+ 1175 17
= 127 6068
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
imp 6067 6073
imp 6074 89
imp 6075 89
imp 6063 6076
imp 6077 89
imp 6078 89
imp 6045 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
spec 1306 17 1772
s 2541
= 232 6086
imp 6087 89
all 6088
imp 6089 89
* 1 6086
+ 6091 51
= 112 6092
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
imp 6090 6097
imp 6098 89
* 271 127
s 6100
= 999 6101
imp 6102 89
all 6103
imp 6104 89
* 1 6101
+ 6106 997
= 267 6107
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
imp 6105 6112
imp 6113 89
imp 819 6114
imp 996 6115
all 6116
all 6117
imp 6118 6015
imp 6119 89
imp 6120 89
imp 6099 6121
imp 6122 89
spec 6082 5 1772
mp 6099 1772 1772
= 737 2222
imp 6126 89
all 6127
imp 6128 89
= 7 456
imp 6130 89
all 6131
imp 6132 89
* 1 456
+ 6134 5
= 584 6135
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
imp 6133 6140
imp 6141 89
s 371
* 6143 267
s 6144
= 1087 6145
imp 6146 89
all 6147
imp 6148 89
* 1 6145
+ 6150 1085
= 584 6151
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
imp 6149 6156
imp 6157 89
imp 6142 6158
imp 6129 6159
* 271 584
s 6161
= 1237 6162
imp 6163 89
all 6164
imp 6165 89
* 1 6162
+ 6167 1235
= 591 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6166 6173
imp 6174 89
imp 600 6175
imp 3851 6176
all 6177
spec 6178 5 1772
spec 6160 1 6179
= 1701 1281
imp 6181 89
all 6182
imp 6183 89
= 737 762
imp 6185 89
all 6186
imp 6187 89
= 2298 5
imp 6189 89
all 6190
imp 6191 89
imp 6192 1834
imp 6188 6193
= 634 5
imp 6195 89
all 6196
imp 6197 89
imp 108 6198
imp 2009 6199
all 6200
spec 125 6 1772
spec 6201 584 6202
spec 6194 861 6203
mp 996 6204 1772
spec 102 584 1772
mp 6184 6205 6206
mp 5089 6180 6207
mp 819 6208 1772
intro 6209
intro 6210
gen 6211
gen 6212
mp 6118 1772 6213
mp 6014 6214 1772
intro 6215
mp 6120 6125 6216
intro 6217
mp 6123 6124 6218
intro 6219
mp 6084 6085 6220
intro 6221
mp 1308 1772 6222
* 5093 17
s 6224
= 924 6225
imp 6226 89
all 6227
imp 6228 89
* 1 6225
+ 6230 922
= 112 6231
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 6229 6236
imp 6237 89
= 634 6225
imp 6239 89
all 6240
imp 6241 89
+ 6230 127
= 112 6243
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 6242 6248
imp 6249 89
* 3811 112
s 6251
= 3843 6252
imp 6253 89
all 6254
imp 6255 89
* 1 6252
+ 6257 267
= 127 6258
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
imp 6256 6263
imp 6264 89
= 7 6252
imp 6266 89
all 6267
imp 6268 89
+ 6257 5
= 127 6270
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
imp 6269 6275
imp 6276 89
imp 6277 2590
imp 6265 6278
* 3858 127
s 6280
= 169 6281
imp 6282 89
all 6283
imp 6284 89
* 1 6281
+ 6286 17
= 267 6287
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
imp 6285 6292
imp 6293 89
= 7 6281
imp 6295 89
all 6296
imp 6297 89
+ 6286 5
= 267 6299
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 6298 6304
imp 6305 89
imp 6306 104
imp 6294 6307
all 6308
= 169 456
imp 6310 89
all 6311
imp 6312 89
+ 6134 17
= 584 6314
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
imp 6313 6319
imp 6320 89
imp 6142 104
imp 6321 6322
all 6323
all 6324
= 591 534
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
imp 532 6330
imp 6331 89
= 591 689
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
imp 688 6337
imp 6338 89
imp 6339 104
imp 6332 6340
all 6341
all 6342
all 6343
spec 702 17 1772
spec 6344 5 6345
spec 6325 633 6346
spec 6309 112 6347
spec 6279 4399 6348
mp 6250 6349 1772
= 3843 635
imp 6351 89
all 6352
imp 6353 89
= 3903 861
imp 6355 89
all 6356
imp 6357 89
* 861 112
s 6359
= 7 6360
imp 6361 89
all 6362
imp 6363 89
* 1 6360
+ 6365 5
= 127 6366
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 6364 6371
imp 6372 89
= 832 6252
imp 6374 89
all 6375
imp 6376 89
+ 6257 830
= 127 6378
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 6377 6383
imp 6384 89
imp 6373 6385
imp 6358 6386
imp 5089 6115
all 6388
spec 6389 127 1772
spec 6387 1 6390
spec 92 633 1772
mp 6354 6391 6392
mp 6014 6393 1772
mp 6238 6350 6394
mp 5993 6223 6395
intro 6396
mp 5996 6038 6397
intro 6398
mp 6037 1772 6399
intro 6400
gen 6401
mp 6016 6030 6402
intro 6403
dne 6404
intro 6405
mp 980 1772 1772
intro 6407
intro 6408
mp 982 1772 6409
intro 6410
dne 6411
mp 980 6406 6412
intro 6413
mp 868 1772 1772
intro 6415
intro 6416
mp 982 1772 6417
intro 6418
dne 6419
mp 868 6414 6420
intro 6421
mp 983 1772 1772
intro 6423
intro 6424
mp 985 1772 6425
intro 6426
dne 6427
mp 983 6422 6428
intro 6429
mp 247 1772 1772
intro 6431
intro 6432
mp 985 1772 6433
intro 6434
dne 6435
mp 247 6430 6436
intro 6437
mp 986 6438 1772
mp 5999 1772 6439
intro 6440
gen 6441
mp 988 1772 6442
intro 6443
dne 6444
mp 5992 1772 6445
intro 6446
gen 6447
mp 991 1772 6448
intro 6449
dne 6450
intro 6451
gen 6452
gen 6453
gen 6454
mp 1054 5991 6455
intro 6456
= 5 51
= 17 51
= 634 6086
imp 6460 89
all 6461
imp 6462 89
+ 6091 127
= 112 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 6463 6469
imp 6470 89
= 7 6086
imp 6472 89
all 6473
imp 6474 89
+ 6091 5
= 112 6476
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
imp 6475 6481
imp 6482 89
= 112 1
imp 6483 6484
imp 6471 6485
s 1885
= 169 6487
imp 6488 89
all 6489
imp 6490 89
* 1 6487
+ 6492 17
= 127 6493
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 6491 6498
imp 6499 89
= 7 6487
imp 6501 89
all 6502
imp 6503 89
+ 6492 5
= 127 6505
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
imp 6504 6510
imp 6511 89
imp 6512 104
imp 6500 6513
all 6514
= 584 534
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
imp 532 6520
imp 6521 89
= 584 689
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
imp 688 6527
imp 6528 89
imp 6529 104
imp 6522 6530
all 6531
all 6532
all 6533
spec 702 5 1772
spec 6534 1 6535
spec 700 0 6536
spec 6515 17 6537
spec 6486 51 6538
mp 952 6539 1772
mp 247 6540 1772
intro 6541
mp 952 1772 1772
intro 6543
intro 6544
mp 954 1772 6545
intro 6546
dne 6547
mp 952 6542 6548
intro 6549
mp 940 1772 1772
intro 6551
intro 6552
mp 954 1772 6553
intro 6554
dne 6555
mp 940 6550 6556
intro 6557
mp 955 1772 1772
intro 6559
intro 6560
mp 957 1772 6561
intro 6562
dne 6563
mp 955 6558 6564
intro 6565
mp 957 1772 6433
intro 6567
dne 6568
mp 247 6566 6569
intro 6570
mp 958 6571 1772
mp 6459 1772 6572
intro 6573
gen 6574
mp 960 1772 6575
intro 6576
dne 6577
mp 6458 1772 6578
intro 6579
gen 6580
mp 963 1772 6581
intro 6582
dne 6583
intro 6584
gen 6585
gen 6586
mp 968 6457 6587
intro 6588
= 1268 112
imp 6590 89
all 6591
imp 6592 89
= 5260 17
spec 6591 59 1772
* 267 69
= 6596 1
* 2019 5
= 6598 1
= 6598 64
refl 5259
law 6601
subst 6600 1670 112 1772 6602
subst 6599 326 17 1772 6603
= 1 6598
* 2019 1
* 267 70
= 6606 6607
* 584 5
* 6609 1
* 584 59
= 6610 6611
all 6612
spec 86 127 1772
spec 6613 5 6614
spec 6608 1 6615
subst 6605 5259 5260 6616 6602
subst 6597 5259 17 6604 6617
mp 6594 6595 6618
intro 6619
mp 6593 1772 6620
intro 6621
gen 6622
mp 329 1772 6623
intro 6624
dne 6625
mp 4196 1772 6626
intro 6627
gen 6628
mp 329 1772 6629
intro 6630
dne 6631
intro 6632
intro 6633
gen 6634
gen 6635
gen 6636
mp 921 6589 6637
intro 6638
imp 992 89
all 6640
imp 6641 89
imp 906 6642
all 6643
imp 964 89
all 6645
imp 6646 89
ind 906
spec 6645 51 1772
spec 302 1 1772
mp 302 6649 6650
intro 6651
mp 6647 6648 6652
imp 5670 89
all 6654
imp 6655 89
spec 6654 1364 1772
* 112 584
s 6658
+ 6659 1
= 6660 5095
imp 6661 89
all 6662
imp 6663 89
+ 5100 6658
= 17 6665
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
imp 6664 6670
imp 6671 89
imp 6672 89
imp 5635 6673
imp 6674 89
imp 6675 89
imp 247 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 1042 6684
* 112 591
s 6686
+ 6687 1
= 6688 874
imp 6689 89
all 6690
imp 6691 89
+ 879 6686
= 17 6693
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
imp 6692 6698
imp 6699 89
imp 6700 89
imp 4883 6701
imp 6702 89
imp 6703 89
imp 247 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 1114 6712
all 6713
spec 902 17 1772
spec 6714 5 6715
spec 6685 1 6716
mp 860 6717 1772
mp 899 6657 6718
intro 6719
mp 6656 1772 6720
intro 6721
gen 6722
mp 905 1772 6723
intro 6724
dne 6725
intro 6726
gen 6727
mp 6644 6653 6728
gen 6729
mp 908 6639 6730
intro 6731
* 127 584
s 6733
+ 6734 1
= 6735 5095
imp 6736 89
all 6737
imp 6738 89
+ 5100 6733
= 17 6740
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
imp 6739 6745
imp 6746 89
imp 6747 89
imp 5635 6748
imp 6749 89
imp 6750 89
imp 247 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
* 267 591
s 6760
+ 6761 1
= 6762 3813
imp 6763 89
all 6764
imp 6765 89
+ 3818 6760
= 17 6767
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
imp 6766 6772
imp 6773 89
imp 6774 89
imp 5753 6775
imp 6776 89
imp 6777 89
imp 247 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
= 7 453
imp 6787 89
all 6788
imp 6789 89
* 1 453
+ 6791 5
= 584 6792
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
imp 6790 6797
imp 6798 89
imp 6799 266
imp 3805 6800
all 6801
all 6802
imp 6803 89
imp 6774 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
all 6810
imp 600 266
imp 3851 6812
all 6813
all 6814
imp 6815 89
imp 5853 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
= 795 764
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
imp 761 6829
imp 6830 89
imp 6831 266
imp 755 6832
all 6833
all 6834
imp 6835 89
imp 751 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
all 6844
all 6845
spec 787 5 1772
spec 6846 1 6847
spec 785 371 6848
spec 6824 1888 6849
* 584 762
s 6851
+ 6852 1
= 6853 3860
imp 6854 89
all 6855
imp 6856 89
+ 3865 6851
= 17 6858
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 6857 6863
imp 6864 89
imp 6865 89
imp 5841 6866
imp 6867 89
imp 6868 89
imp 247 6869
imp 6870 89
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 3911 1512
all 6878
all 6879
* 591 795
s 6881
+ 6882 1
= 6883 3917
imp 6884 89
all 6885
imp 6886 89
+ 3922 6881
= 17 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6887 6893
imp 6894 89
imp 6895 89
imp 6880 6896
imp 6897 89
imp 6898 89
imp 247 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
= 112 240
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
imp 238 6912
imp 6913 89
= 267 1242
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
imp 1241 6919
imp 6920 89
imp 6023 6921
imp 3851 6922
all 6923
all 6924
= 112 6858
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 6857 6930
imp 6931 89
imp 6932 89
imp 6925 6933
imp 6934 89
imp 6935 89
imp 6914 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
spec 6905 5 1772
spec 6939 1 1772
= 232 6487
imp 6944 89
all 6945
imp 6946 89
+ 6492 51
= 127 6948
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
imp 6947 6953
imp 6954 89
= 304 861
imp 6956 89
all 6957
imp 6958 89
= 304 1281
imp 6960 89
all 6961
imp 6962 89
s 1887
= 7 6964
imp 6965 89
all 6966
imp 6967 89
* 1 6964
+ 6969 5
= 267 6970
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
imp 6968 6975
imp 6976 89
imp 6977 6483
imp 6963 6978
spec 6802 0 1772
spec 6979 51 6980
spec 308 267 1772
mp 6959 6981 6982
mp 6955 6983 1772
mp 247 1772 6984
= 5 591
imp 6986 89
* 271 267
s 6988
= 1087 6989
imp 6990 89
all 6991
imp 6992 89
* 1 6989
+ 6994 1085
= 584 6995
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
imp 6993 7000
imp 7001 89
+ 271 1
= 7003 2222
imp 7004 89
all 7005
imp 7006 89
+ 6143 1
= 7008 2647
imp 7009 89
all 7010
imp 7011 89
* 6143 584
s 7013
= 7 7014
imp 7015 89
all 7016
imp 7017 89
* 1 7014
+ 7019 5
= 591 7020
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 7018 7025
imp 7026 89
* 6143 127
s 7028
= 7 7029
imp 7030 89
all 7031
imp 7032 89
* 1 7029
+ 7034 5
= 267 7035
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 7033 7040
imp 7041 89
imp 7027 7042
imp 7012 7043
* 1 762
imp 771 6799
imp 3911 7046
all 7047
spec 7048 6 1772
spec 7044 7045 7049
= 7008 6
imp 7051 89
all 7052
imp 7053 89
imp 1834 7054
spec 175 6 1772
spec 7055 591 7056
mp 1165 7057 1772
mp 7007 7050 7058
= 737 795
imp 7060 89
all 7061
imp 7062 89
* 371 584
s 7064
= 7 7065
imp 7066 89
all 7067
imp 7068 89
* 1 7065
+ 7070 5
= 591 7071
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 7069 7076
imp 7077 89
= 1237 7014
imp 7079 89
all 7080
imp 7081 89
+ 7019 1235
= 591 7083
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
imp 7082 7088
imp 7089 89
imp 7078 7090
imp 7063 7091
* 271 591
s 7093
= 1499 7094
imp 7095 89
all 7096
imp 7097 89
* 1 7094
+ 7099 1497
= 762 7100
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 7098 7105
imp 7106 89
imp 771 7107
imp 2218 7108
all 7109
spec 7110 5 1772
spec 7092 1 7111
mp 1165 7112 1772
all 7048
imp 3970 805
all 7115
all 7116
= 737 2647
imp 7118 89
all 7119
imp 7120 89
imp 696 7078
imp 7121 7122
imp 7117 7123
s 1707
= 169 7125
imp 7126 89
all 7127
imp 7128 89
* 168 795
s 7130
= 7 7131
imp 7132 89
all 7133
imp 7134 89
* 1 7131
+ 7136 5
= 1234 7137
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
imp 7135 7142
imp 7143 89
imp 7144 771
imp 7129 7145
all 7146
all 7147
imp 6799 771
imp 3911 7149
imp 7148 7150
all 7151
* 168 1234
s 7153
= 7 7154
imp 7155 89
all 7156
imp 7157 89
* 1 7154
+ 7159 5
= 1496 7160
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 7158 7165
imp 7166 89
imp 7167 804
imp 583 7168
all 7169
all 7170
imp 600 804
imp 812 7172
imp 7171 7173
all 7174
all 7175
* 168 1496
s 7177
= 7 7178
imp 7179 89
all 7180
imp 7181 89
* 1 7178
+ 7183 5
= 1707 7184
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
imp 7182 7189
imp 7190 89
= 1234 593
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
imp 590 7196
imp 7197 89
imp 7191 7198
imp 583 7199
all 7200
all 7201
= 762 715
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
imp 713 7207
imp 7208 89
imp 7209 7144
imp 812 7210
imp 7202 7211
all 7212
all 7213
all 7214
* 168 1707
s 7216
= 7 7217
imp 7218 89
all 7219
imp 7220 89
* 1 7217
+ 7222 5
= 2306 7223
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
imp 7221 7228
imp 7229 89
imp 7230 600
imp 583 7231
all 7232
all 7233
imp 819 7167
imp 812 7235
imp 7234 7236
all 7237
all 7238
all 7239
all 7240
= 2416 797
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 794 7246
imp 7247 89
imp 7248 600
imp 583 7249
all 7250
all 7251
= 1707 593
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
imp 590 7257
imp 7258 89
imp 819 7259
imp 812 7260
imp 7252 7261
all 7262
all 7263
all 7264
all 7265
all 7266
spec 828 267 1772
spec 7267 127 7268
spec 7241 112 7269
spec 7215 17 7270
spec 7176 1281 7271
spec 7152 5 7272
spec 7124 1 7273
mp 7114 7274 1772
mp 3805 7275 1772
mp 266 7276 1772
mp 6799 7113 7277
mp 7002 7059 7278
intro 7279
= 25 762
imp 7281 89
all 7282
imp 7283 89
imp 5720 89
imp 7285 1834
imp 121 7286
spec 210 5 1772
spec 7287 591 7288
= 737 6
imp 7290 89
all 7291
imp 7292 89
imp 7293 121
spec 340 5 1772
spec 7294 591 7295
mp 3805 7296 1772
mp 7284 7289 7297
mp 6987 7298 1772
mp 1165 7280 7299
mp 1099 1772 7300
intro 7301
* 17 1234
s 7303
+ 7304 1
s 6
* 7306 127
s 7307
= 7305 7308
imp 7309 89
all 7310
imp 7311 89
* 1 7308
+ 7313 7303
= 267 7314
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 7312 7319
imp 7320 89
subst 3033 5 591 1772 3116
* 3974 127
s 7323
= 1237 7324
imp 7325 89
all 7326
imp 7327 89
* 1 7324
+ 7329 1235
= 267 7330
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
imp 7328 7335
imp 7336 89
* 2222 112
s 7338
= 7 7339
imp 7340 89
all 7341
imp 7342 89
* 1 7339
+ 7344 5
= 127 7345
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
imp 7343 7350
imp 7351 89
= 3961 7339
imp 7353 89
all 7354
imp 7355 89
+ 7344 591
= 127 7357
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
imp 7356 7362
imp 7363 89
+ 2222 1
* 2647 127
s 7366
= 7365 7367
imp 7368 89
all 7369
imp 7370 89
* 1 7367
+ 7372 762
= 267 7373
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
imp 7371 7378
imp 7379 89
= 7 7367
imp 7381 89
all 7382
imp 7383 89
+ 7372 5
= 267 7385
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
imp 7384 7390
imp 7391 89
= 591 1
imp 7392 7393
imp 7380 7394
* 2704 267
s 7396
= 169 7397
imp 7398 89
all 7399
imp 7400 89
* 1 7397
+ 7402 17
= 584 7403
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
imp 7401 7408
imp 7409 89
= 7 7397
imp 7411 89
all 7412
imp 7413 89
+ 7402 5
= 584 7415
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 7414 7420
imp 7421 89
imp 7422 104
imp 7410 7423
all 7424
= 169 7065
imp 7426 89
all 7427
imp 7428 89
+ 7070 17
= 591 7430
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 7429 7435
imp 7436 89
imp 7078 104
imp 7437 7438
all 7439
all 7440
= 762 534
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
imp 532 7446
imp 7447 89
= 762 689
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
imp 688 7453
imp 7454 89
imp 7455 104
imp 7448 7456
all 7457
all 7458
all 7459
spec 702 112 1772
spec 7460 17 7461
spec 7441 591 7462
spec 7425 584 7463
spec 7395 1 7464
* 2222 267
s 7466
= 3961 7467
imp 7468 89
all 7469
imp 7470 89
* 1 7467
+ 7472 591
= 584 7473
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
imp 7471 7478
imp 7479 89
= 7365 2222
imp 7481 89
all 7482
imp 7483 89
+ 2647 1
= 7485 2647
imp 7486 89
all 7487
imp 7488 89
* 2647 584
s 7490
= 7 7491
imp 7492 89
all 7493
imp 7494 89
* 1 7491
+ 7496 5
= 591 7497
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
imp 7495 7502
imp 7503 89
imp 7504 7392
imp 7489 7505
spec 7048 591 1772
spec 7506 584 7507
spec 92 1281 1772
mp 7484 7508 7509
mp 7480 7510 1772
mp 7364 7465 7511
= 169 497
imp 7513 89
all 7514
imp 7515 89
* 1 497
+ 7517 17
= 267 7518
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7516 7523
imp 7524 89
subst 7525 5 591 1772 1772
mp 7352 7512 7526
subst 7337 584 1 7527 1772
subst 7321 591 5 7322 7528
mp 1099 1772 7529
intro 7530
mp 6987 7302 7531
intro 7532
dne 7533
intro 7534
intro 7535
gen 7536
gen 7537
mp 5753 1772 7538
mp 6774 7539 1772
intro 7540
mp 6777 6985 7541
intro 7542
mp 6780 6943 7543
intro 7544
mp 6941 6942 7545
intro 7546
intro 7547
mp 6803 1772 1772
intro 7549
intro 7550
mp 6805 1772 7551
intro 7552
dne 7553
mp 6803 7548 7554
intro 7555
mp 6774 1772 1772
intro 7557
intro 7558
mp 6805 1772 7559
intro 7560
dne 7561
mp 6774 7556 7562
intro 7563
mp 6806 7564 1772
mp 6907 1772 7565
intro 7566
gen 7567
mp 6808 1772 7568
intro 7569
dne 7570
mp 6877 1772 7571
intro 7572
gen 7573
mp 6811 6850 7574
intro 7575
dne 7576
intro 7577
mp 751 1772 1772
intro 7579
intro 7580
mp 850 1772 7581
intro 7582
dne 7583
mp 751 7578 7584
intro 7585
mp 848 1772 1772
intro 7587
intro 7588
mp 850 1772 7589
intro 7590
dne 7591
mp 848 7586 7592
intro 7593
mp 851 1772 1772
intro 7595
intro 7596
mp 853 1772 7597
intro 7598
dne 7599
mp 851 7594 7600
intro 7601
mp 853 1772 6433
intro 7603
dne 7604
mp 247 7602 7605
intro 7606
mp 854 7607 1772
mp 6786 1772 7608
intro 7609
gen 7610
mp 856 1772 7611
intro 7612
dne 7613
mp 6759 1772 7614
intro 7615
gen 7616
mp 859 1772 7617
intro 7618
dne 7619
intro 7620
gen 7621
gen 7622
gen 7623
mp 903 6732 7624
intro 7625
* 371 591
s 7627
= 7 7628
imp 7629 89
all 7630
imp 7631 89
* 1 7628
+ 7633 5
= 762 7634
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
imp 7632 7639
imp 7640 89
imp 7641 89
all 7642
imp 804 89
all 7644
imp 7645 89
= 1234 259
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
imp 257 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
all 7656
spec 408 584 1772
spec 7657 267 7658
spec 7646 5 7659
= 169 7628
imp 7661 89
all 7662
imp 7663 89
+ 7633 17
= 762 7665
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
imp 7664 7670
imp 7671 89
* 633 762
s 7673
= 7 7674
imp 7675 89
all 7676
imp 7677 89
* 1 7674
+ 7679 5
= 795 7680
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
imp 7678 7685
imp 7686 89
* 633 584
s 7688
= 169 7689
imp 7690 89
all 7691
imp 7692 89
* 1 7689
+ 7694 17
= 591 7695
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
imp 7693 7700
imp 7701 89
= 7 7689
imp 7703 89
all 7704
imp 7705 89
+ 7694 5
= 591 7707
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
imp 7706 7712
imp 7713 89
imp 7714 104
imp 7702 7715
* 635 591
s 7717
= 169 7718
imp 7719 89
all 7720
imp 7721 89
* 1 7718
+ 7723 17
= 762 7724
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
imp 7722 7729
imp 7730 89
= 7 7718
imp 7732 89
all 7733
imp 7734 89
+ 7723 5
= 762 7736
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
imp 7735 7741
imp 7742 89
imp 7743 104
imp 7731 7744
all 7745
* 371 762
s 7747
= 169 7748
imp 7749 89
all 7750
imp 7751 89
* 1 7748
+ 7753 17
= 795 7754
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 7752 7759
imp 7760 89
= 7 7748
imp 7762 89
all 7763
imp 7764 89
+ 7753 5
= 795 7766
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 7765 7771
imp 7772 89
imp 7773 104
imp 7761 7774
all 7775
all 7776
= 1234 534
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
imp 532 7782
imp 7783 89
= 1234 689
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
imp 688 7789
imp 7790 89
imp 7791 104
imp 7784 7792
all 7793
all 7794
all 7795
spec 702 267 1772
spec 7796 127 7797
spec 7777 17 7798
spec 7746 1 7799
spec 7716 5 7800
= 737 127
imp 7802 89
all 7803
imp 7804 89
= 634 267
imp 7806 89
all 7807
imp 7808 89
imp 7687 7714
imp 7809 7810
imp 755 7145
all 7812
spec 7813 17 1772
spec 7811 1 7814
mp 7805 7815 1772
mp 7641 7816 1772
mp 6142 7801 7817
mp 6321 7818 1772
subst 7687 1 5 7819 1772
mp 7672 1772 7820
intro 7821
gen 7822
mp 7643 7660 7823
intro 7824
dne 7825
intro 7826
intro 7827
intro 7828
gen 7829
gen 7830
gen 7831
gen 7832
gen 7833
gen 7834
gen 7835
mp 829 7626 7836
intro 7837
imp 436 356
imp 317 7839
all 7840
+ 267 17
+ 7842 1
= 7843 5
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
imp 7841 7848
imp 7849 89
imp 7850 89
imp 317 7851
imp 7852 89
imp 7853 89
all 7854
+ 584 112
+ 7856 1
= 7857 5
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
imp 359 7862
imp 7863 89
imp 7864 89
imp 317 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
spec 369 113 1772
spec 7870 5 7871
imp 804 266
imp 996 7873
all 7874
all 7875
imp 7876 89
imp 1066 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
imp 771 722
imp 755 7886
all 7887
all 7888
imp 7889 89
all 7890
imp 2589 356
imp 317 7892
all 7893
= 1488 5
imp 7895 89
all 7896
imp 7897 89
imp 804 722
imp 996 7899
all 7900
all 7901
imp 7902 89
all 7903
imp 7904 89
imp 7898 7905
imp 7894 7906
imp 317 7907
imp 7144 722
imp 583 7909
all 7910
all 7911
imp 7912 89
all 7913
imp 7914 89
imp 2828 7915
imp 359 7916
imp 317 7917
all 7918
= 1496 593
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
imp 590 7924
imp 7925 89
imp 7926 722
imp 583 7927
all 7928
all 7929
imp 7930 89
all 7931
imp 7932 89
imp 6192 7933
imp 359 7934
imp 317 7935
all 7936
all 7937
spec 735 127 1772
spec 7938 112 7939
spec 7919 17 7940
spec 7908 1 7941
mp 317 7942 1772
mp 7841 7943 1772
= 1329 7842
imp 7945 89
all 7946
imp 7947 89
= 1488 7856
imp 7949 89
all 7950
imp 7951 89
imp 7861 7898
imp 7952 7953
imp 108 2828
imp 2737 7955
all 7956
spec 125 127 1772
spec 7957 5389 7958
spec 7954 1 7959
= 5389 5389
spec 7946 5 1772
refl 5389
law 7963
mp 7961 7962 7964
intro 7965
mp 7948 7960 7966
mp 7847 7967 1772
mp 2585 7944 7968
= 3843 1170
imp 7970 89
all 7971
imp 7972 89
+ 1175 267
= 17 7974
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
imp 7973 7979
imp 7980 89
imp 7144 266
imp 1165 7982
all 7983
all 7984
imp 7985 89
imp 7981 7986
imp 7987 89
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
all 7992
imp 7993 89
* 635 112
s 7995
= 634 7996
imp 7997 89
all 7998
imp 7999 89
* 1 7996
+ 8001 127
= 5 8002
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 8000 8007
imp 8008 89
= 127 6792
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 6790 8014
imp 8015 89
= 112 6792
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 6790 8021
imp 8022 89
imp 8016 8023
imp 996 8024
all 8025
all 8026
imp 8027 89
imp 8009 8028
imp 8029 89
imp 8030 89
all 8031
imp 2589 488
imp 317 8033
all 8034
= 8 584
imp 8036 89
all 8037
imp 8038 89
imp 8039 569
imp 317 8040
all 8041
* 861 127
s 8043
= 169 8044
imp 8045 89
all 8046
imp 8047 89
* 1 8044
+ 8049 17
= 5 8050
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
imp 8048 8055
imp 8056 89
= 267 593
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
imp 590 8062
imp 8063 89
imp 8064 607
imp 1165 8065
all 8066
all 8067
imp 8068 89
imp 8057 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 352 8074
imp 8042 8075
imp 565 8076
imp 352 440
imp 317 8078
all 8079
= 5 6314
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
imp 6313 8085
imp 8086 89
= 584 764
imp 8088 89
all 8089
imp 8090 89
imp 8091 89
imp 761 8092
imp 8093 89
= 112 764
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
imp 761 8099
imp 8100 89
imp 8094 8101
imp 583 8102
all 8103
all 8104
imp 8105 89
imp 8087 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 436 8111
imp 8080 8112
imp 432 8113
all 8114
spec 623 1 1772
spec 622 5 8116
spec 8115 112 8117
spec 8077 17 8118
mp 313 8119 1772
mp 8035 8120 1772
= 7857 17
imp 8122 89
all 8123
imp 8124 89
= 113 7856
imp 8126 89
all 8127
imp 8128 89
+ 591 127
= 128 8130
imp 8131 89
all 8132
imp 8133 89
+ 8130 1
= 8135 5
imp 8136 89
all 8137
imp 8138 89
imp 8139 707
imp 8134 8140
imp 108 2585
imp 2989 8142
all 8143
spec 125 17 1772
spec 8144 7842 8145
spec 8141 5 8146
+ 17 267
= 8148 7842
spec 8127 267 1772
spec 5339 267 5340
mp 8149 8150 8151
intro 8152
mp 8129 8147 8153
mp 8125 8154 1772
mp 117 8121 8155
= 3903 1283
imp 8157 89
all 8158
imp 8159 89
+ 1288 584
= 17 8161
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
imp 8160 8166
imp 8167 89
imp 7167 266
imp 1277 8169
all 8170
all 8171
imp 8172 89
imp 8168 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
spec 8179 1 1772
imp 804 8023
imp 996 8183
all 8184
all 8185
imp 8186 89
imp 8009 8187
imp 8188 89
spec 7989 17 1772
mp 8009 1772 1772
= 267 7071
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
imp 7069 8196
imp 8197 89
= 127 7071
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
imp 7069 8203
imp 8204 89
imp 8198 8205
imp 6188 8206
= 267 764
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 761 8212
imp 8213 89
imp 8094 8214
imp 1277 8215
all 8216
spec 8217 5 1772
spec 8207 1 8218
mp 996 8219 1772
* 371 795
s 8221
= 7 8222
imp 8223 89
all 8224
imp 8225 89
* 1 8222
+ 8227 5
= 1234 8228
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
imp 8226 8233
imp 8234 89
imp 8235 8198
imp 6188 8236
imp 7167 8094
imp 1277 8238
all 8239
spec 8240 5 1772
spec 8237 1 8241
mp 996 8242 1772
mp 804 8243 1772
mp 8016 8220 8244
intro 8245
intro 8246
gen 8247
gen 8248
mp 8186 8191 8249
intro 8250
mp 8189 8190 8251
intro 8252
mp 7991 8182 8253
intro 8254
intro 8255
mp 8027 1772 1772
intro 8257
intro 8258
mp 8029 1772 8259
intro 8260
dne 8261
mp 8027 8256 8262
intro 8263
intro 8191
intro 8265
mp 8029 1772 8266
intro 8267
dne 8268
mp 8009 8264 8269
intro 8270
mp 8030 8271 1772
mp 8181 1772 8272
intro 8273
gen 8274
mp 8032 8156 8275
intro 8276
dne 8277
mp 7994 1772 8278
intro 8279
gen 8280
mp 7891 7969 8281
intro 8282
dne 8283
intro 8284
mp 7847 1772 1772
intro 8286
intro 8287
mp 7849 1772 8288
intro 8289
dne 8290
mp 7847 8285 8291
intro 8292
mp 7841 1772 1772
intro 8294
intro 8295
mp 7849 1772 8296
intro 8297
dne 8298
mp 7841 8293 8299
intro 8300
mp 7850 1772 1772
intro 8302
intro 8303
mp 7852 1772 8304
intro 8305
dne 8306
mp 7850 8301 8307
intro 8308
mp 317 1772 1772
intro 8310
intro 8311
mp 7852 1772 8312
intro 8313
dne 8314
mp 317 8309 8315
intro 8316
mp 7853 8317 1772
mp 7885 1772 8318
intro 8319
gen 8320
mp 7855 7872 8321
intro 8322
dne 8323
gen 8324
gen 8325
gen 8326
gen 8327
mp 788 7838 8328
intro 8329
= 169 127
imp 8331 89
all 8332
imp 8333 89
imp 771 8023
imp 8334 8335
all 8336
all 8337
imp 8338 89
all 8339
imp 8340 89
imp 352 8341
all 8342
= 25 17
imp 8344 89
all 8345
imp 8346 89
spec 8342 5 1772
spec 92 5 1772
mp 8347 8348 8349
intro 8350
= 169 633
imp 8352 89
all 8353
imp 8354 89
imp 8355 8335
all 8356
all 8357
imp 8358 89
all 8359
imp 8360 89
imp 495 8361
imp 8342 8362
all 8363
= 2 17
imp 8365 89
all 8366
imp 8367 89
imp 251 723
all 8369
all 8370
imp 8371 89
all 8372
imp 8373 89
imp 8368 8374
ind 8342
= 0 259
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 257 8381
imp 8382 89
imp 6799 8383
imp 251 8384
all 8385
all 8386
spec 8372 0 1772
= 169 17
imp 8389 89
all 8390
imp 8391 89
spec 181 5 1772
= 737 0
imp 8394 89
all 8395
imp 8396 89
imp 97 1834
imp 8397 8398
spec 6201 0 6202
spec 8399 5 8400
mp 251 8401 1772
spec 97 5 1772
mp 8368 8402 8403
mp 8392 8393 8404
intro 8405
dne 8406
intro 8407
intro 8408
gen 8409
gen 8410
mp 8387 8388 8411
intro 8412
intro 8413
mp 8375 8376 8414
mp 352 1772 1772
= 169 635
imp 8417 89
all 8418
imp 8419 89
imp 804 607
imp 8420 8421
all 8422
all 8423
imp 8424 89
all 8425
imp 8426 89
imp 7078 89
all 8428
imp 771 89
all 8430
imp 8431 89
= 795 259
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
imp 257 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
all 8442
spec 408 267 1772
spec 8443 127 8444
spec 8432 5 8445
imp 7144 8101
imp 865 8447
all 8448
all 8449
imp 8450 89
all 8451
imp 8452 89
* 633 267
s 8454
= 169 8455
imp 8456 89
all 8457
imp 8458 89
* 1 8455
+ 8460 17
= 5 8461
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
imp 8459 8466
imp 8467 89
imp 8214 8101
imp 755 8469
all 8470
all 8471
imp 8472 89
imp 8468 8473
imp 8474 89
imp 8475 89
all 8476
= 304 267
imp 8478 89
all 8479
imp 8480 89
imp 2589 2598
imp 317 8482
all 8483
* 635 584
s 8485
= 169 8486
imp 8487 89
all 8488
imp 8489 89
* 1 8486
+ 8491 17
= 5 8492
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
imp 8490 8497
imp 8498 89
= 584 797
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
imp 794 8504
imp 8505 89
= 112 797
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 794 8511
imp 8512 89
imp 8506 8513
imp 996 8514
all 8515
all 8516
imp 8517 89
imp 8499 8518
imp 8519 89
imp 8520 89
all 8521
imp 8522 89
imp 2589 8523
imp 8484 8524
imp 8481 8525
= 304 584
imp 8527 89
all 8528
imp 8529 89
imp 352 2626
imp 317 8531
all 8532
= 5 7665
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
imp 7664 8538
imp 8539 89
= 591 7137
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
imp 7135 8545
imp 8546 89
= 112 7137
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
imp 7135 8552
imp 8553 89
imp 8547 8554
imp 583 8555
all 8556
all 8557
imp 8558 89
imp 8540 8559
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
imp 8039 8564
imp 8533 8565
imp 8530 8566
all 8567
= 762 593
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
imp 590 8573
imp 8574 89
imp 8575 607
imp 583 8576
all 8577
all 8578
imp 8579 89
imp 579 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 352 8585
imp 572 8586
imp 565 8587
all 8588
all 8589
spec 623 5 1772
spec 8590 112 8591
spec 8568 17 8592
spec 8526 1 8593
mp 432 8594 1772
= 8 591
imp 8596 89
all 8597
imp 8598 89
imp 8599 2598
imp 317 8600
spec 8601 1 1772
mp 317 8602 1772
= 128 584
imp 8604 89
all 8605
imp 8606 89
= 25 267
imp 8608 89
all 8609
imp 8610 89
imp 2585 108
imp 8611 8612
spec 125 1 1772
spec 124 112 8614
spec 8613 267 8615
mp 436 8616 1772
mp 8607 8617 1772
mp 8039 8603 8618
intro 8619
intro 8620
gen 8621
mp 443 8595 8622
= 1701 127
imp 8624 89
all 8625
imp 8626 89
imp 6192 108
imp 7284 8628
spec 124 584 8614
spec 8629 112 8630
* 633 591
s 8632
= 7 8633
imp 8634 89
all 8635
imp 8636 89
* 1 8633
+ 8638 5
= 762 8639
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
imp 8637 8644
imp 8645 89
= 8 762
imp 8647 89
all 8648
imp 8649 89
imp 8646 8650
= 8 795
imp 8652 89
all 8653
imp 8654 89
imp 804 8655
all 8656
= 8 1234
imp 8658 89
all 8659
imp 8660 89
imp 7653 8661
all 8662
all 8663
spec 628 584 1772
spec 8664 267 8665
spec 8657 17 8666
spec 8651 1 8667
mp 7078 8668 1772
mp 8599 8631 8669
mp 8627 8670 1772
mp 436 8623 8671
imp 7167 8513
imp 5089 8673
all 8674
all 8675
imp 8676 89
all 8677
imp 8678 89
spec 8677 1 1772
= 5 267
imp 8681 89
= 737 591
imp 8683 89
all 8684
imp 8685 89
= 584 7766
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
imp 7765 8691
imp 8692 89
= 127 7766
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
imp 7765 8698
imp 8699 89
imp 8693 8700
imp 8686 8701
= 267 7137
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
imp 7135 8707
imp 8708 89
imp 8547 8709
imp 1165 8710
all 8711
spec 8712 5 1772
spec 8702 1 8713
mp 755 8714 1772
* 371 1234
s 8716
= 7 8717
imp 8718 89
all 8719
imp 8720 89
* 1 8717
+ 8722 5
= 1496 8723
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
imp 8721 8728
imp 8729 89
imp 8730 8693
imp 8686 8731
imp 7191 8547
imp 1165 8733
all 8734
spec 8735 5 1772
spec 8732 1 8736
mp 755 8737 1772
mp 7144 8738 1772
mp 8214 8715 8739
intro 8740
= 25 584
imp 8742 89
all 8743
imp 8744 89
spec 7287 267 7288
spec 7294 267 7295
mp 865 8747 1772
mp 8745 8746 8748
mp 8682 8749 1772
mp 755 8741 8750
mp 8101 1772 8751
intro 8752
* 6 762
s 8754
= 169 8755
imp 8756 89
all 8757
imp 8758 89
* 1 8755
+ 8760 17
= 127 8761
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
imp 8759 8766
imp 8767 89
subst 3033 5 267 1772 3116
* 861 795
s 8770
= 7 8771
imp 8772 89
all 8773
imp 8774 89
* 1 8771
+ 8776 5
= 1234 8777
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
imp 8775 8782
imp 8783 89
* 1281 762
s 8785
= 7 8786
imp 8787 89
all 8788
imp 8789 89
* 1 8786
+ 8791 5
= 127 8792
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
imp 8790 8797
imp 8798 89
= 634 8771
imp 8800 89
all 8801
imp 8802 89
+ 8776 127
= 1234 8804
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
imp 8803 8809
imp 8810 89
* 1281 1234
s 8812
= 3843 8813
imp 8814 89
all 8815
imp 8816 89
* 1 8813
+ 8818 267
= 1496 8819
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
imp 8817 8824
imp 8825 89
= 7 8813
imp 8827 89
all 8828
imp 8829 89
+ 8818 5
= 1496 8831
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
imp 8830 8836
imp 8837 89
imp 8838 2590
imp 8826 8839
* 2222 1496
s 8841
= 169 8842
imp 8843 89
all 8844
imp 8845 89
* 1 8842
+ 8847 17
= 1707 8848
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
imp 8846 8853
imp 8854 89
= 7 8842
imp 8856 89
all 8857
imp 8858 89
+ 8847 5
= 1707 8860
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
imp 8859 8865
imp 8866 89
imp 8867 104
imp 8855 8868
all 8869
* 371 1707
s 8871
= 169 8872
imp 8873 89
all 8874
imp 8875 89
* 1 8872
+ 8877 17
= 2306 8878
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
imp 8876 8883
imp 8884 89
= 7 8872
imp 8886 89
all 8887
imp 8888 89
+ 8877 5
= 2306 8890
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
imp 8889 8895
imp 8896 89
imp 8897 104
imp 8885 8898
all 8899
all 8900
= 2416 534
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
imp 532 8906
imp 8907 89
= 2416 689
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
imp 688 8913
imp 8914 89
imp 8915 104
imp 8908 8916
all 8917
all 8918
all 8919
spec 702 795 1772
spec 8920 762 8921
spec 8901 267 8922
spec 8870 112 8923
spec 8840 1 8924
mp 8811 8925 1772
mp 8784 8926 1772
subst 8799 112 1 8927 1772
intro 8928
* 6 1234
s 8930
= 169 8931
imp 8932 89
all 8933
imp 8934 89
* 1 8931
+ 8936 17
= 1496 8937
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
imp 8935 8942
imp 8943 89
= 1 584
refl 267
law 8946
subst 8945 267 5 8769 8947
subst 8944 5 267 8948 1772
mp 8784 8929 8949
subst 8768 267 5 8769 8950
mp 8101 1772 8951
intro 8952
mp 8682 8753 8953
intro 8954
dne 8955
intro 8956
intro 8957
gen 8958
gen 8959
mp 8450 8680 8960
intro 8961
intro 8962
mp 8472 1772 1772
intro 8964
intro 8965
mp 8474 1772 8966
intro 8967
dne 8968
mp 8472 8963 8969
intro 8970
mp 8468 1772 1772
intro 8972
intro 8973
mp 8474 1772 8974
intro 8975
dne 8976
mp 8468 8971 8977
intro 8978
mp 8475 8979 1772
mp 8679 1772 8980
intro 8981
gen 8982
mp 8477 8672 8983
intro 8984
dne 8985
mp 8453 1772 8986
intro 8987
gen 8988
mp 8429 8446 8989
intro 8990
dne 8991
mp 8427 1772 8992
intro 8993
gen 8994
mp 8340 8416 8995
intro 8996
dne 8997
intro 8998
= 25 168
imp 9000 89
all 9001
imp 9002 89
imp 186 108
imp 9003 9004
spec 124 193 8614
spec 9005 17 9006
spec 102 1 1772
mp 102 9007 9008
mp 495 9009 1772
mp 352 8999 9010
intro 9011
intro 9012
gen 9013
mp 8364 8415 9014
mp 8343 8351 9015
intro 9016
intro 9017
intro 9018
gen 9019
gen 9020
gen 9021
gen 9022
mp 736 8330 9023
intro 9024
+ 542 5
= 9026 267
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
imp 688 9031
imp 9032 89
+ 542 17
= 9034 267
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
imp 532 9039
imp 9040 89
= 737 8455
imp 9042 89
all 9043
imp 9044 89
* 8455 1
+ 9046 112
= 9047 584
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
imp 9045 9052
imp 9053 89
= 7 8455
imp 9055 89
all 9056
imp 9057 89
+ 9046 5
= 9059 584
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
imp 9058 9064
imp 9065 89
imp 9066 5720
imp 9054 9067
* 8486 1
+ 9069 17
= 9070 591
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
imp 8490 9075
imp 9076 89
= 7 8486
imp 9078 89
all 9079
imp 9080 89
+ 9069 5
= 9082 591
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
imp 9081 9087
imp 9088 89
imp 9089 104
imp 9077 9090
all 9091
= 659 762
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
imp 658 9097
imp 9098 89
= 377 762
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
imp 375 9104
imp 9105 89
imp 9106 104
imp 9099 9107
all 9108
all 9109
spec 678 127 1772
spec 9110 252 9111
spec 9092 5 9112
spec 9068 1 9113
+ 8460 5
= 584 9115
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
imp 9058 9120
imp 9121 89
imp 9122 9066
* 586 1
+ 9124 5
= 9125 591
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
imp 590 9130
imp 9131 89
imp 600 9132
all 9133
= 762 259
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
imp 257 9139
imp 9140 89
= 391 762
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
imp 257 9146
imp 9147 89
imp 9141 9148
all 9149
all 9150
spec 683 127 1772
spec 9151 112 9152
spec 9134 17 9153
spec 9123 5 9154
mp 541 9155 1772
mp 9041 9114 9156
spec 9123 1 9154
mp 696 9158 1772
mp 9033 9157 9159
intro 9160
intro 9161
gen 9162
gen 9163
gen 9164
gen 9165
gen 9166
mp 703 9025 9167
intro 9168
mp 257 1772 1772
intro 9170
intro 9171
mp 265 1772 9172
intro 9173
dne 9174
mp 257 1772 9175
mp 263 1772 1772
intro 9177
intro 9178
mp 265 1772 9179
intro 9180
dne 9181
spec 9036 1 1772
* 500 5
+ 9184 17
= 9185 1
= 1 267
refl 127
law 9188
subst 9187 127 259 1772 9189
= 9185 42
= 542 533
spec 66 253 1772
spec 9192 1 9193
refl 391
law 9195
subst 9191 390 258 9194 9196
subst 9186 259 127 9190 9197
mp 392 9183 9198
intro 9199
mp 9038 1772 9200
intro 9201
gen 9202
mp 262 9182 9203
intro 9204
dne 9205
mp 395 9176 9206
intro 9207
intro 9208
gen 9209
gen 9210
gen 9211
gen 9212
mp 684 9169 9213
intro 9214
imp 645 89
all 9216
+ 640 17
= 641 9218
= 1881 5338
= 127 112
imp 9220 9221
= 5318 13
= 267 5
imp 9223 9224
all 9225
spec 46 112 1772
spec 9226 17 9227
spec 9222 640 9228
+ 6000 127
= 9230 1
= 584 1
* 635 1
+ 9233 112
+ 6000 112
= 9234 9235
imp 352 5720
imp 121 9237
spec 214 5 1772
spec 9238 1 9239
= 737 635
imp 9241 89
all 9242
imp 9243 89
= 634 861
imp 9245 89
all 9246
imp 9247 89
+ 1016 112
= 9249 584
+ 9233 127
= 9251 584
imp 9252 204
imp 9250 9253
imp 9248 9254
= 3843 1281
imp 9256 89
all 9257
imp 9258 89
+ 1169 127
= 9260 591
* 861 1
+ 9262 267
= 9263 591
imp 9264 204
imp 9261 9265
imp 9259 9266
all 9267
= 3903 2222
imp 9269 89
all 9270
imp 9271 89
+ 1282 267
= 9273 762
* 1281 1
+ 9275 17
= 9276 762
imp 9277 204
imp 9274 9278
imp 9272 9279
all 9280
all 9281
= 634 2647
imp 9283 89
all 9284
imp 9285 89
+ 2223 112
= 9287 795
* 2222 1
+ 9289 17
= 9290 795
imp 9291 204
imp 9288 9292
imp 9286 9293
all 9294
all 9295
all 9296
= 641 1234
= 644 1234
imp 9299 204
imp 9298 9300
imp 639 9301
all 9302
all 9303
all 9304
all 9305
spec 653 267 1772
spec 9306 127 9307
spec 9297 17 9308
spec 9282 112 9309
spec 9268 1 9310
spec 9255 5 9311
mp 9244 9312 1772
mp 645 9313 1772
mp 642 9314 1772
mp 108 9240 9315
= 3843 861
imp 9317 89
all 9318
imp 9319 89
= 9230 584
= 9234 584
imp 9322 352
imp 9321 9323
imp 9320 9324
= 3903 1281
imp 9326 89
all 9327
imp 9328 89
+ 1169 267
= 9330 591
+ 9262 127
= 9332 591
imp 9333 204
imp 9331 9334
imp 9329 9335
all 9336
= 3961 2222
imp 9338 89
all 9339
imp 9340 89
+ 1282 584
= 9342 762
imp 9343 9278
imp 9341 9344
all 9345
all 9346
spec 9297 112 9308
spec 9347 17 9348
spec 9337 5 9349
spec 9325 1 9350
mp 639 9351 1772
mp 642 9352 1772
mp 645 9353 1772
mp 204 9316 9354
subst 3033 5 1 9355 3116
subst 5028 1 5 9356 5034
refl 9218
law 9358
subst 9236 5 1 9357 9359
= 1 9249
refl 644
law 9362
subst 9361 644 267 1772 9363
subst 9232 644 9218 9360 9364
subst 9231 267 9218 9365 1772
mp 9219 9229 9366
mp 5875 1772 9367
intro 9368
gen 9369
mp 9217 1772 9370
intro 9371
dne 9372
mp 37 1772 9373
intro 9374
gen 9375
mp 662 1772 9376
intro 9377
dne 9378
intro 9379
mp 670 1772 1772
intro 9381
intro 9382
mp 672 1772 9383
intro 9384
dne 9385
mp 670 9380 9386
intro 9387
mp 375 1772 1772
intro 9389
intro 9390
mp 672 1772 9391
intro 9392
dne 9393
mp 375 9388 9394
intro 9395
mp 673 9396 1772
intro 9397
mp 663 1772 1772
intro 9399
intro 9400
mp 665 1772 9401
intro 9402
dne 9403
mp 663 9398 9404
intro 9405
mp 658 1772 1772
intro 9407
intro 9408
mp 665 1772 9409
intro 9410
dne 9411
mp 658 9406 9412
intro 9413
mp 666 9414 1772
intro 9415
intro 9416
gen 9417
gen 9418
gen 9419
gen 9420
mp 679 9215 9421
intro 9422
s 9230
+ 9424 1
= 9425 9230
imp 9426 89
all 9427
imp 9428 89
spec 181 641 1772
+ 9249 1
= 9431 9230
imp 9432 89
all 9433
imp 9434 89
= 9425 9249
imp 9436 89
all 9437
imp 9438 89
+ 6359 267
s 9440
+ 9441 1
* 861 17
+ 9443 127
= 9442 9444
imp 9445 89
all 9446
imp 9447 89
+ 9444 1
= 9449 5
imp 9450 89
all 9451
imp 9452 89
= 9442 5
imp 9454 89
all 9455
imp 9456 89
imp 9453 9457
imp 9448 9458
* 1281 127
+ 9460 584
s 9461
+ 9462 1
= 9463 17
imp 9464 89
all 9465
imp 9466 89
= 9463 5
imp 9468 89
all 9469
imp 9470 89
imp 108 9471
imp 9467 9472
all 9473
s 641
spec 125 9475 1772
spec 9474 644 9476
spec 9459 641 9477
+ 6000 635
+ 9479 1
= 9480 9249
imp 9481 89
all 9482
imp 9483 89
= 9425 9479
imp 9485 89
all 9486
imp 9487 89
+ 6359 861
= 9442 9489
imp 9490 89
all 9491
imp 9492 89
+ 9489 1
= 9494 5
imp 9495 89
all 9496
imp 9497 89
imp 9498 9457
imp 9493 9499
+ 640 633
spec 9474 9501 9476
spec 9500 644 9502
+ 6000 633
+ 9504 1
= 9505 9479
imp 9506 89
all 9507
imp 9508 89
= 9425 9504
imp 9510 89
all 9511
imp 9512 89
+ 6359 635
= 9442 9514
imp 9515 89
all 9516
imp 9517 89
+ 9514 1
= 9519 5
imp 9520 89
all 9521
imp 9522 89
imp 9523 9457
imp 9518 9524
+ 640 371
spec 9474 9526 9476
spec 9525 9501 9527
= 9475 9526
= 9424 1
imp 9530 9457
spec 110 9475 1772
spec 9531 9526 9532
= 1 9504
addS 640 112
law 9535
refl 9526
law 9537
subst 9534 9526 9475 9536 9538
mp 9529 9533 9539
mp 9513 9528 9540
+ 6000 1
= 9542 6000
imp 9543 89
all 9544
imp 9545 89
+ 6359 1
= 9547 6359
imp 9548 89
all 9549
imp 9550 89
= 3843 5
imp 9552 89
all 9553
imp 9554 89
+ 6359 5
= 9519 9556
imp 9557 89
all 9558
imp 9559 89
imp 9555 9560
imp 9551 9561
+ 9460 1
= 9563 9460
imp 9564 89
all 9565
imp 9566 89
+ 9460 17
+ 9568 1
+ 9460 5
= 9569 9570
imp 9571 89
all 9572
imp 9573 89
imp 108 9574
imp 9567 9575
all 9576
+ 7466 1
= 9578 112
imp 9579 89
all 9580
imp 9581 89
+ 7466 17
+ 9583 1
= 9584 135
imp 9585 89
all 9586
imp 9587 89
imp 108 9588
imp 9582 9589
all 9590
all 9591
spec 144 640 1772
spec 9592 640 9593
spec 9577 371 9594
spec 9562 633 9595
spec 92 640 1772
mp 9546 9596 9597
mp 639 9598 1772
mp 9509 9541 9599
mp 9488 9503 9600
+ 1016 1
= 9602 9249
imp 9603 89
all 9604
imp 9605 89
= 9480 1016
imp 9607 89
all 9608
imp 9609 89
= 9494 9443
imp 9611 89
all 9612
imp 9613 89
+ 9443 1
= 9615 5
imp 9616 89
all 9617
imp 9618 89
imp 9619 9498
imp 9614 9620
+ 9460 1281
+ 9622 1
= 9623 17
imp 9624 89
all 9625
imp 9626 89
= 9623 5
imp 9628 89
all 9629
imp 9630 89
imp 108 9631
imp 9627 9632
all 9633
spec 125 9501 1772
spec 9634 643 9635
spec 9621 644 9636
* 635 168
+ 9638 1
= 9639 1016
imp 9640 89
all 9641
imp 9642 89
= 9480 9638
imp 9644 89
all 9645
imp 9646 89
* 861 371
= 9494 9648
imp 9649 89
all 9650
imp 9651 89
+ 9648 1
= 9653 5
imp 9654 89
all 9655
imp 9656 89
imp 9657 9498
imp 9652 9658
* 633 6
spec 9634 9660 9635
spec 9659 643 9661
= 9501 9660
= 9479 1
imp 9664 9498
spec 110 9501 1772
spec 9665 9660 9666
= 1 9638
mulS 633 5
law 9669
refl 9660
law 9671
subst 9668 9660 9501 9670 9672
mp 9663 9667 9673
mp 9647 9662 9674
= 9653 1169
imp 9676 89
all 9677
imp 9678 89
imp 1834 9679
imp 6358 9680
= 3961 1281
imp 9682 89
all 9683
imp 9684 89
* 1281 17
+ 9686 1
= 9687 1282
imp 9688 89
all 9689
imp 9690 89
imp 108 9691
imp 9685 9692
all 9693
= 7365 112
imp 9695 89
all 9696
imp 9697 89
* 2222 17
+ 9699 1
= 9700 148
imp 9701 89
all 9702
imp 9703 89
imp 108 9704
imp 9698 9705
all 9706
all 9707
spec 157 633 1772
spec 9708 633 9709
spec 9694 6 9710
spec 9681 1 9711
mp 6354 9712 6392
mp 186 9713 1772
mp 9643 9675 9714
mp 9610 9637 9715
= 644 644
spec 9604 17 1772
mp 9717 9718 9363
intro 9719
mp 9606 9716 9720
mp 9484 9601 9721
mp 9439 9478 9722
= 644 641
= 9249 1
imp 9725 9453
spec 110 644 1772
spec 9726 641 9727
= 1 9230
refl 641
law 9730
subst 9729 641 267 1772 9731
subst 9725 267 641 9732 1772
mp 9724 9728 9733
mp 9435 9723 9734
mp 9429 9430 9735
intro 9736
imp 204 89
spec 631 1 1772
spec 630 5 9739
mp 9738 9740 1772
mp 186 9737 9741
intro 9742
dne 9743
intro 9744
intro 9745
intro 9746
gen 9747
gen 9748
gen 9749
gen 9750
gen 9751
gen 9752
mp 654 9423 9753
intro 9754
imp 5028 89
spec 210 1 1772
spec 209 5 9757
imp 360 352
spec 206 5 1772
spec 9759 1 9760
mp 200 9761 1772
mp 204 9758 9762
imp 5720 121
spec 110 5 1772
spec 9764 1 9765
subst 5028 1 5 1772 5034
mp 104 9766 9767
mp 108 1772 9768
intro 9769
mp 9756 9763 9770
intro 9771
gen 9772
gen 9773
mp 632 9755 9774
intro 9775
+ 5 258
= 9777 127
spec 8609 258 1772
* 5 500
+ 17 9780
= 9781 1
spec 1911 258 1912
subst 9782 259 127 9190 9783
mp 9778 9779 9784
intro 9785
mp 8611 1772 9786
intro 9787
gen 9788
mp 262 9182 9789
intro 9790
dne 9791
intro 9792
gen 9793
gen 9794
gen 9795
gen 9796
mp 629 9776 9797
intro 9798
= 7 127
imp 9800 89
all 9801
imp 9802 89
* 6 267
s 9804
* 9805 1
* 8455 17
s 9807
= 9806 9808
imp 9809 89
all 9810
imp 9811 89
imp 9803 9812
all 9813
imp 9814 89
all 9815
imp 204 440
imp 317 9817
all 9818
* 6 584
s 9820
* 9821 1
* 7065 17
s 9823
= 9822 9824
imp 9825 89
all 9826
imp 9827 89
imp 495 9828
all 9829
imp 9830 89
all 9831
imp 9832 89
imp 9819 9833
imp 432 9834
spec 514 17 1772
spec 9835 5 9836
mp 565 9837 1772
mp 572 9838 1772
+ 8460 112
= 5 9840
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
imp 9045 9845
imp 9846 89
imp 771 8101
imp 755 9848
all 9849
all 9850
imp 9851 89
imp 9847 9852
imp 9853 89
imp 9854 89
all 9855
imp 9856 89
s 9184
* 499 267
+ 9859 17
* 9858 9860
+ 267 9861
= 9862 534
imp 9863 89
all 9864
imp 9865 89
imp 9866 89
imp 532 9867
imp 9868 89
* 8486 112
s 9870
* 8485 591
+ 9872 127
* 9871 9873
+ 591 9874
= 9875 593
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
imp 590 9880
imp 9881 89
imp 600 9882
imp 583 9883
all 9884
all 9885
imp 9886 89
imp 9869 9887
imp 9888 89
s 390
* 252 127
+ 9891 5
* 9890 9892
+ 127 9893
spec 9855 9894 1772
= 25 499
imp 9896 89
all 9897
imp 9898 89
imp 121 7293
spec 175 5 1772
spec 9900 252 9901
= 128 499
imp 9903 89
all 9904
imp 9905 89
imp 2585 121
imp 2948 9907
imp 108 707
imp 1314 9909
all 9910
spec 125 5 1772
spec 9911 112 9912
spec 9908 252 9913
mp 2581 9914 1772
+ 1887 1
= 9916 499
imp 9917 89
all 9918
imp 9919 89
= 128 1887
imp 9921 89
all 9922
imp 9923 89
* 51 267
= 1329 9925
imp 9926 89
all 9927
imp 9928 89
+ 9925 1
= 9930 5
imp 9931 89
all 9932
imp 9933 89
imp 9934 2585
imp 9929 9935
imp 108 7898
imp 2684 9937
all 9938
spec 125 112 1772
spec 9939 1885 9940
spec 9936 252 9941
= 112 1885
imp 2590 2585
spec 110 112 1772
spec 9944 1885 9945
= 1 1887
refl 1885
law 9948
subst 9947 1885 112 1892 9949
mp 9943 9946 9950
mp 9924 9942 9951
= 128 127
imp 9953 89
all 9954
imp 9955 89
= 304 371
imp 9957 89
all 9958
imp 9959 89
= 304 633
imp 9961 89
all 9962
imp 9963 89
= 9930 640
imp 9965 89
all 9966
imp 9967 89
imp 2585 9968
imp 9964 9969
= 304 635
imp 9971 89
all 9972
imp 9973 89
+ 2541 1
= 9975 1016
imp 9976 89
all 9977
imp 9978 89
imp 108 9979
imp 9974 9980
all 9981
= 9975 148
imp 9983 89
all 9984
imp 9985 89
imp 108 9986
imp 565 9987
all 9988
all 9989
spec 157 51 1772
spec 9990 168 9991
spec 9982 112 9992
spec 9970 112 9993
spec 308 17 1772
mp 9960 9994 9995
spec 92 112 1772
mp 9956 9996 9997
mp 9920 9952 9998
mp 9906 9915 9999
mp 9899 9902 10000
mp 532 1772 10001
* 1 9892
+ 10003 127
* 10004 253
+ 10005 5
= 9894 10006
spec 9864 10004 1772
s 542
* 10009 9860
+ 267 10010
* 1 9860
+ 10012 267
* 10013 500
+ 10014 17
= 10011 10015
s 9046
* 8454 584
+ 10018 5
* 10017 10019
+ 584 10020
* 1 10019
+ 10022 584
* 10023 8455
+ 10024 5
= 10021 10025
all 10026
s 9069
* 8485 17
+ 10029 5
* 10028 10030
+ 17 10031
* 1 10030
+ 10033 17
* 10034 8486
+ 10035 5
= 10032 10036
all 10037
all 10038
spec 527 252 1772
spec 10039 127 10040
spec 10027 5 10041
spec 10016 1 10042
mp 10007 10008 10043
intro 10044
mp 9866 10002 10045
intro 10046
mp 9869 1772 10047
= 9124 9874
imp 10049 89
all 10050
imp 10051 89
* 7628 1
= 10053 5
imp 10054 89
all 10055
imp 10056 89
+ 762 5
= 10058 7665
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 7664 10063
imp 10064 89
imp 10057 10065
imp 7672 10066
+ 10018 112
* 9808 10068
= 169 7674
imp 10070 89
all 10071
imp 10072 89
+ 7679 17
= 795 10074
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
imp 10073 10079
imp 10080 89
* 7674 1
= 10082 5
imp 10083 89
all 10084
imp 10085 89
+ 795 5
= 10087 10074
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
imp 10073 10092
imp 10093 89
imp 10086 10094
imp 10081 10095
all 10096
= 169 8222
imp 10098 89
all 10099
imp 10100 89
+ 8227 17
= 1234 10102
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
imp 10101 10107
imp 10108 89
* 8222 1
= 10110 5
imp 10111 89
all 10112
imp 10113 89
+ 1234 5
= 10115 10102
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
imp 10101 10120
imp 10121 89
imp 10114 10122
imp 10109 10123
all 10124
all 10125
= 1496 534
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
imp 532 10131
imp 10132 89
+ 1496 5
= 10134 534
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
imp 532 10139
imp 10140 89
imp 546 10141
imp 10133 10142
all 10143
all 10144
all 10145
spec 560 584 1772
spec 10146 267 10147
spec 10126 5 10148
spec 10097 1 10149
spec 10067 10069 10150
mp 600 10151 1772
= 9124 9871
imp 10153 89
all 10154
imp 10155 89
* 861 591
s 10157
* 10158 127
s 10159
= 10053 10160
imp 10161 89
all 10162
imp 10163 89
* 10160 5
= 10053 10165
imp 10166 89
all 10167
imp 10168 89
imp 10164 10169
= 10082 17
imp 10171 89
all 10172
imp 10173 89
= 10082 69
imp 10175 89
all 10176
imp 10177 89
imp 10174 10178
all 10179
spec 337 9805 1772
spec 10180 9808 10181
spec 10170 10068 10182
= 7 584
imp 10184 89
all 10185
imp 10186 89
* 6 591
s 10188
* 10189 1
= 10190 10160
imp 10191 89
all 10192
imp 10193 89
imp 10187 10194
spec 10195 5 1772
mp 583 10196 1772
mp 10156 10183 10197
mp 10052 10152 10198
intro 10199
intro 10200
gen 10201
gen 10202
mp 9886 10048 10203
intro 10204
mp 9889 9895 10205
intro 10206
mp 9857 1772 10207
intro 10208
gen 10209
mp 9816 9839 10210
intro 10211
dne 10212
intro 10213
intro 10214
intro 10215
gen 10216
gen 10217
gen 10218
gen 10219
mp 624 9799 10220
intro 10221
mp 532 1772 1772
intro 10223
intro 10224
mp 540 1772 10225
intro 10226
dne 10227
mp 532 1772 10228
mp 538 1772 1772
intro 10230
intro 10231
mp 540 1772 10232
intro 10233
dne 10234
+ 584 17
= 10236 9840
imp 10237 89
all 10238
imp 10239 89
= 9046 17
imp 10241 89
all 10242
+ 591 112
+ 8491 127
= 10244 10245
imp 10246 89
all 10247
imp 10248 89
* 8 8455
+ 10250 112
= 10236 10251
spec 10247 8 1772
* 18 8486
+ 10254 127
= 5338 10255
* 5 8455
+ 10257 112
= 1 591
refl 584
law 10260
subst 10259 584 10258 1772 10261
* 17 8486
+ 10263 127
+ 10264 1
= 10265 10255
* 8486 5
= 1 10267
refl 9046
law 10269
subst 10268 9046 17 1772 10270
subst 5878 17 9046 10271 5886
+ 10264 10267
= 10273 1
* 1 4408
* 5 4408
+ 268 112
+ 10276 10277
+ 5 10278
+ 4399 10279
+ 10275 10280
+ 1 10281
= 1 10255
= 10255 1
+ 10276 268
+ 5 10285
+ 4399 10286
+ 10275 10287
+ 1 10288
+ 10289 112
* 267 584
* 5 10291
* 17 10291
+ 10293 5876
+ 17 10294
+ 922 10295
+ 10292 10296
+ 5 10297
+ 10298 127
= 10299 1
+ 10288 112
+ 1 10301
+ 10297 127
+ 5 10303
= 10304 8
= 10303 1
+ 10287 112
+ 10275 10307
+ 10296 127
+ 10292 10309
+ 10292 1
= 10310 10311
= 10309 1
+ 10286 112
+ 4399 10314
+ 10295 127
+ 922 10316
+ 922 1
= 10317 10318
= 10316 1
+ 10285 112
+ 5 10321
+ 10294 127
+ 17 10323
= 10324 25
+ 10294 1
+ 5876 1
+ 10293 10327
= 10326 10328
* 584 591
* 112 10330
+ 10331 5
+ 10332 1
+ 10331 8
= 10333 10334
all 10335
spec 23 10276 1772
spec 10336 268 10337
spec 10329 112 10338
refl 10322
law 10340
subst 10325 10321 10278 10339 10341
+ 10295 1
+ 17 10326
= 10343 10344
+ 112 8
= 159 10346
all 10347
spec 23 5 1772
spec 10348 10285 10349
spec 10345 112 10350
subst 10320 10322 10279 10342 10351
refl 10315
law 10353
subst 10319 10314 10279 10352 10354
+ 10296 1
+ 922 10343
= 10356 10357
+ 3725 5
+ 10359 1
+ 3725 8
= 10360 10361
all 10362
spec 23 4399 1772
spec 10363 10286 10364
spec 10358 112 10365
subst 10313 10315 10280 10355 10366
refl 10308
law 10368
subst 10312 10307 10280 10367 10369
+ 10297 1
+ 10292 10356
= 10371 10372
* 17 10330
+ 10374 5
+ 10375 1
+ 10374 8
= 10376 10377
all 10378
spec 23 10275 1772
spec 10379 10287 10380
spec 10373 112 10381
subst 10306 10308 10281 10370 10382
refl 10302
law 10384
subst 10305 10301 10281 10383 10385
+ 10298 1
+ 5 10371
= 10387 10388
spec 23 1 1772
spec 22 10288 10390
spec 10389 112 10391
subst 10300 10302 10282 10386 10392
= 10255 1881
= 10254 1
+ 4408 267
+ 51 10396
* 13 10397
+ 5 17
+ 10291 584
+ 51 10400
* 10399 10401
= 10402 1
+ 10275 4399
+ 1 10404
+ 10405 10286
+ 10292 922
+ 5 10407
+ 10408 10295
= 10409 1
+ 10404 10286
+ 1 10411
+ 10407 10295
+ 5 10413
= 10414 8
+ 10407 1
+ 10292 10318
= 10416 10417
spec 10379 4399 10380
spec 10418 10286 10419
refl 10412
law 10421
subst 10415 10411 10288 10420 10422
+ 10408 1
+ 5 10416
= 10424 10425
spec 22 10404 10390
spec 10426 10286 10427
subst 10410 10412 10289 10423 10428
* 1 10397
* 5 10397
+ 10430 10431
* 5 10401
* 17 10401
+ 10433 10434
= 10435 1
+ 10405 10431
+ 10408 10434
= 10438 10424
= 10434 1
* 5 51
* 5 10396
+ 10441 10442
* 17 51
* 17 10400
+ 10444 10445
= 10446 1
+ 5 10442
+ 17 10445
= 10449 25
+ 10291 1
* 17 10451
+ 10293 70
= 10452 10453
* 112 8
+ 148 326
= 10455 10456
all 10457
spec 74 5 1772
spec 10458 4408 10459
spec 10454 267 10460
refl 10448
law 10462
subst 10450 10442 10285 10461 10463
+ 1 10445
= 10446 10465
refl 10443
law 10467
subst 10466 10441 5 5036 10468
subst 10447 10448 10286 10464 10469
* 17 304
+ 10444 70
= 10471 10472
spec 10458 51 10459
spec 10473 10396 10474
subst 10440 10443 10286 10470 10475
refl 10437
law 10477
subst 10439 10431 10286 10476 10478
+ 1 10434
= 10435 10480
= 10433 1
* 1 10396
+ 52 10483
* 5 10400
+ 10441 10485
= 10486 1
+ 1 10483
+ 5 10485
= 10489 8
* 5 10451
+ 10292 59
= 10491 10492
spec 74 1 1772
spec 73 4408 10494
spec 10493 267 10495
refl 10488
law 10497
subst 10490 10483 10404 10496 10498
+ 1 10485
= 10486 10500
spec 53 1 1772
refl 10484
law 10503
subst 10501 52 1 10502 10504
subst 10487 10488 10405 10499 10505
* 5 304
+ 10441 59
= 10507 10508
spec 73 51 10494
spec 10509 10396 10510
subst 10482 10484 10405 10506 10511
refl 10432
law 10513
subst 10481 10430 10405 10512 10514
subst 10436 10437 10406 10479 10515
* 10399 1
+ 59 70
= 10517 10518
spec 80 1 1772
spec 79 5 10520
spec 10519 10397 10521
subst 10403 10432 10406 10516 10522
subst 10403 10406 10289 10429 10523
* 13 8455
* 10399 8486
= 10526 10517
= 8486 1
+ 10396 51
+ 10400 51
= 10530 1
+ 51 267
+ 4408 10532
+ 10291 304
+ 51 10451
= 10534 10535
+ 10330 8
+ 10330 1
+ 5 10538
= 10537 10539
all 10540
spec 34 4408 1772
spec 10541 51 10542
spec 10536 267 10543
+ 4408 5379
+ 584 51
+ 10291 10546
= 10547 10451
+ 1 584
= 1488 10549
spec 15 267 1772
spec 10550 51 10551
refl 10545
law 10553
subst 10548 5379 10532 10552 10554
+ 10400 1
+ 10291 1488
= 10556 10557
+ 10330 5
+ 10559 1
= 10560 10537
all 10561
spec 23 4408 1772
spec 10562 267 10563
spec 10558 51 10564
subst 10531 10545 10533 10555 10565
subst 10531 10533 10397 10544 10566
s 10396
= 1 10530
+ 10396 0
s 10570
+ 10400 0
s 10572
= 10573 193
add0 10396
law 10575
refl 10571
law 10577
subst 10574 10570 10396 10576 10578
addS 10396 0
law 10580
subst 10531 10571 10568 10579 10581
refl 10529
law 10583
subst 10569 10529 10568 10582 10584
= 8486 193
= 8485 1
* 5365 267
* 10532 584
= 10589 1
+ 267 4408
spec 10550 4408 10551
+ 9925 4408
* 51 584
+ 10594 10291
+ 1 10291
= 10595 10596
spec 56 267 1772
refl 10593
law 10599
subst 10597 9925 267 10598 10600
* 10532 1
+ 55 1268
= 10602 10603
spec 1902 127 1903
spec 10604 267 10605
subst 10590 10593 10591 10601 10606
subst 10590 10591 10396 10592 10607
= 8485 5121
= 635 1
= 1 5379
= 5379 1
+ 127 0
s 10613
= 4958 193
add0 127
law 10616
refl 10614
law 10618
subst 10615 10613 127 10617 10619
addS 127 0
law 10621
subst 10612 10614 633 10620 10622
refl 5377
law 10624
subst 10611 5377 633 10623 10625
subst 10610 5377 5365 5382 10626
refl 8454
law 10628
subst 10609 633 5365 10627 10629
subst 10587 10588 10396 10608 10630
refl 8455
law 10632
subst 10586 8454 10396 10631 10633
subst 10528 10568 10529 10585 10634
subst 10528 10529 10397 10567 10635
refl 10525
law 10637
subst 10527 8455 10397 10636 10638
= 10254 8491
spec 1911 1 1912
refl 10250
law 10642
subst 10640 8 13 10641 10643
subst 10395 10525 10398 10639 10644
subst 10395 10398 10289 10524 10645
refl 10251
law 10647
subst 10394 10250 10289 10646 10648
subst 10284 10290 10282 10393 10649
subst 10283 10251 10282 10650 10648
+ 10279 10405
+ 5876 127
+ 10293 10653
+ 17 10654
+ 10655 10408
= 10656 1
+ 4399 10278
+ 10275 10658
+ 1 10659
+ 5 10660
+ 922 10654
+ 10292 10662
+ 5 10663
+ 17 10664
= 10665 1
+ 5 10659
+ 1 10667
+ 17 10663
+ 5 10669
= 10670 8
= 10669 1
+ 5 10658
+ 10275 10673
+ 17 10662
+ 10292 10675
= 10676 10311
+ 17 10318
+ 922 25
= 10678 10679
+ 5 113
= 10346 10681
all 10682
spec 34 5 1772
spec 10683 4399 10684
spec 10680 10278 10685
refl 10674
law 10687
subst 10677 10673 10280 10686 10688
+ 17 10311
+ 10292 25
= 10690 10691
spec 10683 10275 10684
spec 10692 10658 10693
subst 10672 10674 10281 10689 10694
refl 10668
law 10696
subst 10671 10667 10281 10695 10697
spec 10683 1 10684
spec 32 10659 10699
subst 10666 10668 10282 10698 10700
+ 10278 10405
+ 5 10702
+ 10654 10408
+ 17 10704
= 10705 25
= 10704 1
+ 4399 10277
+ 10275 10708
+ 1 10709
+ 10276 10710
+ 922 10653
+ 10292 10712
+ 5 10713
+ 10293 10714
= 10715 1
+ 10276 10709
+ 1 10717
+ 10293 10713
+ 5 10719
= 10720 8
= 10719 1
+ 10276 10708
+ 10275 10723
+ 10293 10712
+ 10292 10725
= 10726 10311
+ 10293 10318
+ 10293 1
+ 922 10729
= 10728 10730
+ 10331 1
+ 5 10732
= 10334 10733
all 10734
spec 34 10276 1772
spec 10735 4399 10736
spec 10731 10277 10737
refl 10724
law 10739
subst 10727 10723 10658 10738 10740
+ 10293 10311
+ 10292 10729
= 10742 10743
spec 10735 10275 10736
spec 10744 10708 10745
subst 10722 10724 10659 10741 10746
refl 10718
law 10748
subst 10721 10717 10659 10747 10749
+ 10293 8
+ 5 10729
= 10751 10752
spec 10735 1 10736
spec 10753 10709 10754
subst 10716 10718 10660 10750 10755
+ 10277 10405
+ 10276 10757
+ 10653 10408
+ 10293 10759
= 10760 10729
= 10759 1
+ 4399 112
+ 10275 10763
+ 1 10764
+ 268 10765
+ 922 127
+ 10292 10767
+ 5 10768
+ 5876 10769
= 10770 1
+ 268 10764
+ 1 10772
+ 5876 10768
+ 5 10774
= 10775 8
= 10774 1
+ 268 10763
+ 10275 10778
+ 5876 10767
+ 10292 10780
= 10781 10311
+ 5876 10318
+ 922 10327
= 10783 10784
+ 6686 8
+ 6686 1
+ 5 10787
= 10786 10788
all 10789
spec 34 268 1772
spec 10790 4399 10791
spec 10785 112 10792
refl 10779
law 10794
subst 10782 10778 10708 10793 10795
+ 5876 10311
+ 10292 10327
= 10797 10798
spec 10790 10275 10791
spec 10799 10763 10800
subst 10777 10779 10709 10796 10801
refl 10773
law 10803
subst 10776 10772 10709 10802 10804
+ 5876 8
+ 5 10327
= 10806 10807
spec 10790 1 10791
spec 10808 10764 10809
subst 10771 10773 10710 10805 10810
+ 112 10405
+ 268 10812
+ 127 10408
+ 5876 10814
= 10815 10327
= 10814 1
+ 112 10404
+ 1 10818
+ 127 10407
+ 5 10820
= 10821 8
= 10820 1
+ 112 4399
+ 10275 10824
+ 127 922
+ 10292 10826
= 10827 10311
spec 1882 4399 1883
refl 10825
law 10830
subst 10828 10824 10763 10829 10831
+ 127 10311
+ 10292 128
= 10833 10834
+ 267 8
+ 5 1329
= 10836 10837
all 10838
spec 34 112 1772
spec 10839 10275 10840
spec 10835 4399 10841
subst 10823 10825 10764 10832 10842
refl 10819
law 10844
subst 10822 10818 10764 10843 10845
spec 10839 1 10840
spec 5372 10404 10847
subst 10817 10819 10765 10846 10848
refl 10813
law 10850
subst 10816 10812 10765 10849 10851
+ 10653 1
+ 5876 128
= 10853 10854
+ 6686 5
+ 10856 1
= 10857 10786
all 10858
spec 23 268 1772
spec 10859 112 10860
spec 10855 10405 10861
subst 10762 10813 10766 10852 10862
subst 10762 10766 10710 10811 10863
refl 10758
law 10865
subst 10761 10757 10710 10864 10866
+ 10654 1
+ 10293 10853
= 10868 10869
spec 10336 10277 10337
spec 10870 10405 10871
subst 10707 10758 10711 10867 10872
subst 10707 10711 10660 10756 10873
refl 10703
law 10875
subst 10706 10702 10660 10874 10876
+ 10655 1
+ 17 10868
= 10878 10879
spec 10348 10278 10349
spec 10880 10405 10881
subst 10657 10703 10661 10877 10882
subst 10657 10661 10282 10701 10883
+ 10279 9046
+ 10655 10267
= 10886 10878
= 10267 1
* 10397 1
* 10401 5
= 10890 1
* 10396 1
+ 55 10892
* 10400 5
+ 233 10894
= 10895 1
+ 1 10892
+ 5 10894
= 10898 8
= 10894 1
+ 4450 1268
* 10291 5
+ 10902 6609
= 10903 1
+ 10275 1268
+ 10292 6609
= 10906 10311
= 1539 5121
spec 66 267 1772
spec 10908 1 10909
refl 10905
law 10911
subst 10907 1268 4399 10910 10912
+ 1 6609
= 10903 10914
= 10902 1
* 127 4399
* 267 922
= 10918 1
* 1908 267
* 268 1
* 5 1268
= 10921 10922
spec 85 127 5251
spec 10923 267 10924
* 1413 267
* 1689 584
= 10927 5121
spec 4400 1 4401
refl 10926
law 10930
subst 10928 1413 1908 10929 10931
= 1 10927
spec 6613 1 6614
spec 4435 267 10934
subst 10933 10926 10917 10935 10931
subst 10919 10926 10920 10932 10936
subst 10919 10920 10275 10925 10937
* 267 6609
= 10939 1268
refl 4451
law 10941
subst 10940 1268 4399 10910 10942
* 10291 1
* 267 1539
= 10944 10945
spec 6613 267 6614
spec 10946 1 10947
subst 10916 4451 10917 10943 10948
subst 10916 10917 10275 10938 10949
refl 10901
law 10951
subst 10915 4450 10275 10950 10952
subst 10904 10905 10404 10913 10953
* 10400 1
+ 10944 1539
= 10955 10956
* 10559 1
* 10330 1
+ 10959 59
= 10958 10960
all 10961
spec 80 4408 1772
spec 10962 267 10963
spec 10957 1 10964
subst 10900 10901 10404 10954 10965
refl 10897
law 10967
subst 10899 10892 10404 10966 10968
+ 1 10894
= 10895 10970
spec 56 1 1772
refl 10893
law 10973
subst 10971 55 1 10972 10974
subst 10896 10897 10405 10969 10975
* 10401 1
+ 55 10955
= 10977 10978
spec 1902 10396 1903
spec 10979 1 10980
subst 10891 10893 10405 10976 10981
= 10267 64
subst 10983 8455 10397 10636 10270
subst 10888 10889 10405 10982 10984
refl 10885
law 10986
subst 10887 9046 10405 10985 10987
+ 1 10267
= 10273 10989
= 10264 1
= 10264 1881
= 10263 1
= 10263 70
refl 10257
law 10995
subst 10994 8455 10397 10636 10996
subst 10993 10431 10286 10476 10997
refl 10258
law 10999
subst 10992 10257 10286 10998 11000
subst 10991 10314 10279 10352 11001
+ 10258 9046
refl 11003
law 11004
subst 10990 10258 10279 11002 11005
subst 10274 10885 10652 10988 11006
subst 10274 10652 10282 10884 11007
subst 10274 10282 10251 10651 11008
subst 10266 9046 17 10272 11009
subst 10256 10258 584 10262 11010
mp 10252 10253 11011
intro 11012
mp 10249 1772 11013
intro 11014
gen 11015
mp 10243 1772 11016
intro 11017
dne 11018
mp 10240 1772 11019
intro 11020
gen 11021
mp 537 10235 11022
intro 11023
dne 11024
mp 551 10229 11025
intro 11026
intro 11027
intro 11028
gen 11029
gen 11030
gen 11031
gen 11032
gen 11033
mp 561 10222 11034
intro 11035
+ 4394 17
* 738 11037
+ 112 11038
= 11039 1
* 1 1871
* 1 3731
* 112 112
* 17 11043
* 1 11044
+ 17 3731
+ 5 11046
+ 11045 11047
+ 11042 11048
+ 11041 11049
+ 64 11050
* 5 11037
+ 11052 112
* 11053 633
+ 11054 17
= 1 11055
= 11055 1
+ 11045 11046
+ 11042 11058
+ 11041 11059
+ 64 11060
+ 11061 5
* 5 1888
* 127 127
* 112 11064
* 5 11065
+ 112 4404
+ 11066 11067
+ 4405 11068
+ 11063 11069
+ 3498 11070
+ 11071 17
= 11072 1
+ 11060 5
+ 64 11074
+ 11070 17
+ 3498 11076
+ 3498 1
= 11077 11078
= 11076 1
+ 11059 5
+ 11041 11081
+ 11069 17
+ 11063 11083
+ 11063 1
= 11084 11085
= 11083 1
+ 11058 5
+ 11042 11088
+ 11068 17
+ 4405 11090
+ 4405 1
= 11091 11092
= 11090 1
+ 11046 5
+ 11045 11095
+ 11067 17
+ 11066 11097
+ 11066 1
= 11098 11099
= 11097 1
+ 5 3731
+ 17 11102
+ 112 25
+ 17 113
= 11104 11105
spec 5373 5 5374
spec 11106 3731 11107
+ 3731 5
+ 17 11109
+ 4404 17
+ 112 11111
= 11112 113
+ 4404 1
+ 1 4404
= 11114 11115
spec 15 3731 1772
spec 11116 5 11117
refl 11110
law 11119
subst 11113 11109 11102 11118 11120
+ 11067 1
+ 112 11114
= 11122 11123
spec 5392 3731 5393
spec 11124 5 11125
subst 11101 11110 11103 11121 11126
subst 11101 11103 11047 11108 11127
refl 11096
law 11129
subst 11100 11095 11047 11128 11130
+ 11068 1
+ 11066 11122
= 11132 11133
* 267 267
* 127 11135
* 17 11136
+ 11137 5
+ 11138 1
+ 11137 8
= 11139 11140
all 11141
spec 23 11045 1772
spec 11142 11046 11143
spec 11134 5 11144
subst 11094 11096 11048 11131 11145
refl 11089
law 11147
subst 11093 11088 11048 11146 11148
+ 11069 1
+ 4405 11132
= 11150 11151
* 17 4408
+ 11153 5
+ 11154 1
+ 11153 8
= 11155 11156
all 11157
spec 23 11042 1772
spec 11158 11058 11159
spec 11152 5 11160
subst 11087 11089 11049 11149 11161
refl 11082
law 11163
subst 11086 11081 11049 11162 11164
+ 11070 1
+ 11063 11150
= 11166 11167
* 17 869
+ 11169 5
+ 11170 1
+ 11169 8
= 11171 11172
all 11173
spec 23 11041 1772
spec 11174 11059 11175
spec 11168 5 11176
subst 11080 11082 11050 11165 11177
refl 11075
law 11179
subst 11079 11074 11050 11178 11180
+ 11071 1
+ 3498 11166
= 11182 11183
+ 11109 1
+ 3731 8
= 11185 11186
all 11187
spec 23 64 1772
spec 11188 11060 11189
spec 11184 5 11190
subst 11073 11075 11051 11181 11191
= 11055 42
= 11054 1
+ 11042 17
+ 64 11195
* 11196 5312
+ 4405 112
+ 3498 11198
* 11199 5365
= 11200 1
+ 64 11041
+ 11202 11059
+ 3498 11063
+ 11204 1
+ 3498 11085
= 11205 11206
spec 11188 11041 11189
spec 11207 11059 11208
* 64 5312
* 11195 5312
+ 11210 11211
* 3498 5365
* 11198 5365
+ 11213 11214
= 11215 1
+ 11202 11211
+ 11204 11214
= 11218 11205
= 11214 1
+ 11042 11045
+ 11221 11046
+ 4405 11066
+ 11223 1
+ 4405 11099
= 11224 11225
spec 11158 11045 11159
spec 11226 11046 11227
* 11042 5312
* 17 5312
+ 11229 11230
* 4405 5365
* 112 5365
+ 11232 11233
= 11234 1
+ 11221 11230
+ 11223 11233
= 11237 11224
= 11233 1
+ 10444 3731
+ 1941 4404
= 11241 11115
spec 53 17 1772
refl 11240
law 11244
subst 11242 10444 17 11243 11245
* 112 304
+ 1941 326
= 11247 11248
* 127 8
+ 1670 1413
= 11250 11251
all 11252
spec 74 17 1772
spec 11253 51 11254
spec 11249 112 11255
subst 11239 11240 11046 11246 11256
refl 11236
law 11258
subst 11238 11230 11046 11257 11259
+ 1 11233
= 11234 11261
= 11232 1
* 11042 51
* 11042 112
+ 11264 11265
* 4405 51
* 4405 127
+ 11267 11268
= 11269 1
+ 11042 11265
+ 4405 11268
= 11272 11092
= 11268 1
* 3731 112
* 1 11275
* 4404 127
* 5 11277
= 11278 59
* 4404 1
* 112 1413
= 11280 11281
all 5261
spec 86 17 1772
spec 11283 112 11284
spec 11282 112 11285
refl 11276
law 11287
subst 11279 11275 11044 11286 11288
* 4405 1
* 5 11280
= 11290 11291
spec 85 3731 5251
spec 11292 112 11293
subst 11274 11276 11045 11289 11294
refl 11271
law 11296
subst 11273 11265 11045 11295 11297
+ 1 11268
= 11269 11299
spec 53 11042 1772
refl 11266
law 11302
subst 11300 11264 11042 11301 11303
subst 11270 11271 11221 11298 11304
* 4405 304
+ 11267 11290
= 11306 11307
* 11153 8
* 11153 5
* 11153 1
+ 11310 11311
= 11309 11312
all 11313
spec 74 11042 1772
spec 11314 51 11315
spec 11308 112 11316
subst 11263 11266 11221 11305 11317
refl 11231
law 11319
subst 11262 11229 11221 11318 11320
subst 11235 11236 11222 11260 11321
* 11198 1
+ 11290 326
= 11323 11324
* 11154 1
+ 11311 59
= 11326 11327
all 11328
spec 80 11042 1772
spec 11329 17 11330
spec 11325 5312 11331
subst 11220 11231 11222 11322 11332
subst 11220 11222 11059 11228 11333
refl 11217
law 11335
subst 11219 11211 11059 11334 11336
+ 1 11214
= 11215 11338
= 11213 1
* 64 51
* 64 112
+ 11341 11342
* 3498 51
* 3498 127
+ 11344 11345
= 11346 1
+ 64 11342
+ 3498 11345
= 11349 11078
* 3498 1
* 5 70
= 11351 11352
spec 85 5 5251
spec 11353 112 11354
refl 11348
law 11356
subst 11350 11342 11041 11355 11357
+ 1 11345
= 11346 11359
spec 53 64 1772
refl 11343
law 11362
subst 11360 11341 64 11361 11363
subst 11347 11348 11202 11358 11364
* 3498 304
+ 11344 11351
= 11366 11367
* 3731 8
* 3731 5
* 3731 1
+ 11370 11371
= 11369 11372
all 11373
spec 74 64 1772
spec 11374 51 11375
spec 11368 112 11376
subst 11340 11343 11202 11365 11377
refl 11212
law 11379
subst 11339 11210 11202 11378 11380
subst 11216 11217 11203 11337 11381
* 11199 1
+ 11351 11323
= 11383 11384
* 11109 1
+ 11371 59
= 11386 11387
all 11388
spec 80 64 1772
spec 11389 11195 11390
spec 11385 5312 11391
subst 11201 11212 11203 11382 11392
subst 11201 11203 11061 11209 11393
* 11196 371
* 11199 633
= 11396 11383
= 633 1
spec 1882 51 1883
= 1 5377
= 5377 1
= 10614 193
add0 112
law 11403
refl 5344
law 11405
subst 11402 5068 112 11404 11406
addS 112 0
law 11408
subst 11401 5344 371 11407 11409
refl 1980
law 11411
subst 11400 1980 371 11410 11412
subst 11398 1980 5312 11399 11413
refl 11395
law 11415
subst 11397 371 5312 11414 11416
* 1 633
= 11054 11418
= 11053 1
+ 64 11042
+ 11421 17
+ 3498 4405
+ 11423 1
+ 3498 11092
= 11424 11425
spec 11188 11042 11189
spec 11426 17 11427
= 11053 5338
= 11052 1
* 1 11102
* 5 25
+ 3498 59
= 11432 11433
spec 73 5 10494
spec 11434 3731 11435
= 11052 59
= 11037 1
= 11037 42
spec 1949 17 1950
refl 517
law 11441
subst 11439 421 3731 11440 11442
subst 11438 11109 11102 11118 11443
refl 520
law 11445
subst 11437 517 11102 11444 11446
subst 11430 11431 11421 11436 11447
refl 521
law 11449
subst 11429 520 11421 11448 11450
subst 11420 11422 11196 11428 11451
refl 522
law 11453
subst 11419 521 11196 11452 11454
subst 11194 11395 11197 11417 11455
subst 11194 11197 11061 11394 11456
refl 523
law 11458
subst 11193 522 11061 11457 11459
subst 11057 11062 11051 11192 11460
subst 11056 523 11051 11461 11459
+ 11045 11102
+ 11042 11463
+ 11041 11464
+ 64 11465
+ 17 11466
+ 17 4404
+ 11066 11468
+ 4405 11469
+ 11063 11470
+ 3498 11471
+ 112 11472
= 11473 1
+ 17 11465
+ 64 11475
+ 112 11471
+ 3498 11477
= 11478 11078
= 11477 1
+ 17 11464
+ 11041 11481
+ 112 11470
+ 11063 11483
= 11484 11085
= 11483 1
+ 17 11463
+ 11042 11487
+ 112 11469
+ 4405 11489
= 11490 11092
= 11489 1
+ 11045 11103
+ 112 11468
+ 11066 11494
= 11495 11099
refl 11493
law 11497
subst 11496 11103 11047 11108 11498
+ 112 11099
+ 11066 113
= 11500 11501
spec 5373 11045 5374
spec 11502 11102 11503
subst 11492 11493 11048 11499 11504
refl 11488
law 11506
subst 11491 11487 11048 11505 11507
+ 112 11092
+ 4405 113
= 11509 11510
spec 5373 11042 5374
spec 11511 11463 11512
subst 11486 11488 11049 11508 11513
refl 11482
law 11515
subst 11485 11481 11049 11514 11516
+ 112 11085
+ 11063 113
= 11518 11519
spec 5373 11041 5374
spec 11520 11464 11521
subst 11480 11482 11050 11517 11522
refl 11476
law 11524
subst 11479 11475 11050 11523 11525
+ 112 11078
+ 3498 113
= 11527 11528
spec 5373 64 5374
spec 11529 11465 11530
subst 11474 11476 11051 11526 11531
= 11039 113
= 11038 1
+ 1 1043
+ 51 11535
* 11536 11102
+ 5 1843
+ 51 11538
* 11539 11468
= 11540 1
+ 11041 11221
+ 64 11542
+ 11102 11543
+ 11063 11223
+ 3498 11545
+ 11468 11546
= 11547 1
+ 11045 3731
+ 11042 11549
+ 11041 11550
+ 64 11551
+ 5 11552
+ 11066 4404
+ 4405 11554
+ 11063 11555
+ 3498 11556
+ 17 11557
= 11558 1
+ 5 11551
+ 64 11560
+ 17 11556
+ 3498 11562
= 11563 11078
= 11562 1
+ 5 11550
+ 11041 11566
+ 17 11555
+ 11063 11568
= 11569 11085
= 11568 1
+ 5 11549
+ 11042 11572
+ 17 11554
+ 4405 11574
= 11575 11092
+ 17 11099
+ 11066 25
= 11577 11578
spec 10683 11045 10684
spec 11579 3731 11580
refl 11573
law 11582
subst 11576 11572 11463 11581 11583
+ 17 11092
+ 4405 25
= 11585 11586
spec 10683 11042 10684
spec 11587 11549 11588
subst 11571 11573 11464 11584 11589
refl 11567
law 11591
subst 11570 11566 11464 11590 11592
+ 17 11085
+ 11063 25
= 11594 11595
spec 10683 11041 10684
spec 11596 11550 11597
subst 11565 11567 11465 11593 11598
refl 11561
law 11600
subst 11564 11560 11465 11599 11601
+ 17 11078
+ 3498 25
= 11603 11604
spec 10683 64 10684
spec 11605 11551 11606
subst 11559 11561 11466 11602 11607
+ 3731 11543
+ 5 11609
+ 4404 11546
+ 17 11611
= 11612 25
= 11611 1
+ 3731 11542
+ 64 11615
+ 4404 11545
+ 3498 11617
= 11618 11078
= 11617 1
+ 3731 11221
+ 11041 11621
+ 4404 11223
+ 11063 11623
= 11624 11085
= 11623 1
+ 3731 11045
+ 11042 11627
+ 4404 11066
+ 4405 11629
= 11630 11092
spec 11116 11045 11117
refl 11628
law 11633
subst 11631 11627 11549 11632 11634
+ 4404 11092
+ 4405 11114
= 11636 11637
+ 4408 8
+ 4408 1
+ 5 11640
= 11639 11641
all 11642
spec 34 3731 1772
spec 11643 11042 11644
spec 11638 11045 11645
subst 11626 11628 11550 11635 11646
refl 11622
law 11648
subst 11625 11621 11550 11647 11649
+ 4404 11085
+ 11063 11114
= 11651 11652
spec 11643 11041 11644
spec 11653 11221 11654
subst 11620 11622 11551 11650 11655
refl 11616
law 11657
subst 11619 11615 11551 11656 11658
+ 4404 11078
+ 3498 11114
= 11660 11661
spec 11643 64 11644
spec 11662 11542 11663
subst 11614 11616 11552 11659 11664
refl 11610
law 11666
subst 11613 11609 11552 11665 11667
+ 11468 1
+ 17 11114
= 11669 11670
spec 10348 3731 10349
spec 11671 11543 11672
subst 11548 11610 11553 11668 11673
subst 11548 11553 11466 11608 11674
* 51 11102
* 11535 11102
+ 11676 11677
* 51 11468
* 11538 11468
+ 11679 11680
= 11681 1
+ 11102 11677
+ 11468 11680
= 11684 11669
= 11680 1
+ 11041 11045
+ 11421 11687
+ 11063 11066
+ 11423 11689
= 11690 1
+ 11042 11687
+ 64 11692
+ 4405 11689
+ 3498 11694
= 11695 11078
+ 4405 11085
+ 11063 11092
= 11697 11698
+ 11153 1
+ 5 11700
= 11156 11701
all 11702
spec 34 11042 1772
spec 11703 11041 11704
spec 11699 11045 11705
refl 11693
law 11707
subst 11696 11692 11542 11706 11708
spec 11426 11687 11427
subst 11691 11693 11543 11709 11710
* 1043 11102
+ 11431 11712
* 5 11468
* 1843 11468
+ 11714 11715
= 11716 1
+ 11421 11712
+ 11423 11715
= 11719 11424
= 11715 1
* 1043 5
* 1043 3731
+ 11722 11723
* 1843 17
* 1843 4404
+ 11725 11726
= 11727 1
+ 11041 11723
+ 11063 11726
= 11730 11085
= 11726 1
* 112 3731
* 1 11733
* 127 4404
* 5 11735
= 11736 59
= 11735 1
* 421 112
* 4394 127
= 11740 1908
refl 11739
law 11742
subst 11741 421 3731 11440 11743
= 1 11740
* 4394 1
* 127 326
= 11746 11747
spec 4436 17 4437
spec 11748 112 11749
subst 11745 11739 11733 11750 11743
subst 11738 11739 11275 11744 11751
subst 11738 11275 11044 11286 11752
refl 11734
law 11754
subst 11737 11733 11044 11753 11755
spec 5250 3731 5252
subst 11732 11734 11045 11756 11757
refl 11729
law 11759
subst 11731 11723 11045 11758 11760
+ 1 11726
= 11727 11762
= 11725 1
* 1 148
* 5 146
= 11766 59
refl 11765
law 11768
subst 11767 148 1871 1951 11769
spec 5250 5 5252
subst 11764 11765 11041 11770 11771
refl 11724
law 11773
subst 11763 11722 11041 11772 11774
subst 11728 11729 11687 11761 11775
* 1843 25
+ 11725 5248
= 11777 11778
* 1860 8
* 1860 5
* 1860 1
+ 11781 11782
= 11780 11783
all 11784
spec 74 1043 1772
spec 11785 5 11786
spec 11779 3731 11787
subst 11721 11724 11687 11776 11788
refl 11718
law 11790
subst 11720 11712 11687 11789 11791
+ 1 11715
= 11716 11793
refl 11713
law 11795
subst 11794 11431 11421 11436 11796
subst 11717 11718 11688 11792 11797
* 11538 1
+ 59 5248
= 11799 11800
spec 79 1043 10520
spec 11801 11102 11802
subst 11686 11713 11688 11798 11803
subst 11686 11688 11543 11711 11804
refl 11683
law 11806
subst 11685 11677 11543 11805 11807
+ 1 11680
= 11681 11809
= 11679 1
* 51 3731
+ 233 11812
* 51 4404
+ 2541 11814
= 11815 1
+ 5 11812
+ 17 11814
= 11818 25
spec 56 3731 1772
refl 11817
law 11821
subst 11819 11812 3731 11820 11822
+ 1 11814
= 11815 11824
spec 56 5 1772
refl 11813
law 11827
subst 11825 233 5 11826 11828
subst 11816 11817 11102 11823 11829
* 51 25
+ 2541 55
= 11831 11832
* 51 8
+ 233 55
= 11834 11835
all 11836
spec 74 51 1772
spec 11837 5 11838
spec 11833 3731 11839
subst 11811 11813 11102 11830 11840
refl 11678
law 11842
subst 11810 11676 11102 11841 11843
subst 11682 11683 11544 11808 11844
* 11539 1
+ 55 11799
= 11846 11847
spec 1902 11535 1903
spec 11848 11102 11849
subst 11541 11678 11544 11845 11850
subst 11541 11544 11466 11675 11851
* 11536 517
* 11539 11037
= 11854 11846
refl 11853
law 11856
subst 11855 517 11102 11444 11857
* 1 11037
= 11038 11859
= 738 1
+ 11535 51
+ 11538 51
= 11863 1
+ 51 1043
+ 1 11865
+ 5 304
+ 51 8
= 11867 11868
spec 34 1 1772
spec 33 51 11870
spec 11869 1043 11871
+ 1043 51
+ 1 11873
+ 1843 51
+ 5 11875
= 11876 8
+ 1843 1
+ 1 1843
= 11878 11879
spec 15 1043 1772
spec 11880 51 11881
refl 11874
law 11883
subst 11877 11873 11865 11882 11884
+ 11538 1
+ 5 11878
= 11886 11887
spec 22 1043 10390
spec 11888 51 11889
subst 11864 11874 11866 11885 11890
subst 11864 11866 11536 11872 11891
s 11535
= 1 11863
+ 11535 0
s 11895
+ 11538 0
s 11897
= 11898 193
add0 11535
law 11900
refl 11896
law 11902
subst 11899 11895 11535 11901 11903
addS 11535 0
law 11905
subst 11864 11896 11893 11904 11906
refl 11862
law 11908
subst 11894 11862 11893 11907 11909
= 738 193
= 640 1
* 5312 1
* 5365 5
= 11914 1
+ 55 326
+ 233 1670
= 11917 1
+ 1 326
+ 5 1670
= 11920 8
refl 11919
law 11922
subst 11921 326 1043 1986 11923
+ 1 1670
= 11917 11925
refl 11916
law 11927
subst 11926 55 1 10972 11928
subst 11918 11919 11535 11924 11929
* 5365 1
+ 55 1413
= 11931 11932
spec 1902 112 1903
spec 11933 1 11934
subst 11915 11916 11535 11930 11935
= 640 64
refl 376
law 11938
subst 11937 371 5312 11414 11939
subst 11912 11913 11535 11936 11940
refl 516
law 11942
subst 11911 376 11535 11941 11943
subst 11861 11893 11862 11910 11944
subst 11861 11862 11536 11892 11945
refl 518
law 11947
subst 11860 516 11536 11946 11948
subst 11534 11853 11537 11858 11949
subst 11534 11537 11466 11852 11950
refl 519
law 11952
subst 11533 518 11466 11951 11953
subst 11040 11467 11051 11532 11954
subst 11040 11051 523 11462 11955
gen 11956
gen 11957
gen 11958
gen 11959
mp 528 11036 11960
intro 11961
imp 495 9812
all 11963
imp 11964 89
all 11965
imp 11966 89
imp 204 11967
all 11968
spec 11968 1 1772
mp 92 11970 2130
intro 11971
imp 375 9812
all 11973
imp 11974 89
all 11975
imp 11976 89
imp 451 11977
imp 11968 11978
all 11979
= 7 0
imp 11981 89
all 11982
imp 11983 89
imp 11984 506
all 11985
imp 11986 89
all 11987
imp 11988 89
imp 97 11989
ind 11968
s 1867
* 11992 1
* 253 0
s 11994
= 11993 11995
imp 11996 89
all 11997
imp 11998 89
imp 11984 11999
all 12000
spec 11987 0 1772
imp 97 186
imp 251 12003
spec 1839 0 1840
spec 12004 1 12005
mp 11984 12006 1772
spec 97 1 1772
mp 97 12007 12008
mp 180 1826 12009
intro 12010
dne 12011
intro 12012
gen 12013
mp 12001 12002 12014
intro 12015
intro 12016
mp 11990 11991 12017
spec 9005 5 9006
mp 102 12019 9008
mp 451 12020 1772
mp 204 1772 12021
= 7 633
imp 12023 89
all 12024
imp 12025 89
* 8486 17
s 12027
= 9822 12028
imp 12029 89
all 12030
imp 12031 89
imp 12026 12032
all 12033
imp 12034 89
all 12035
imp 12036 89
* 456 5
= 12038 10017
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
all 12043
= 113 112
imp 12045 89
all 12046
imp 12047 89
* 586 5
= 12049 10028
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
imp 9803 12056
imp 9956 12057
imp 8484 12058
imp 8481 12059
imp 8039 2626
imp 317 12061
all 12062
* 757 5
s 10053
= 12064 12065
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
all 12070
imp 12071 89
imp 451 12072
imp 8611 12073
imp 12063 12074
imp 8530 12075
all 12076
= 304 591
imp 12078 89
all 12079
imp 12080 89
imp 436 2678
imp 317 12082
all 12083
* 790 5
* 7748 1
s 12086
= 12085 12087
imp 12088 89
all 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
imp 451 12094
imp 447 12095
imp 12084 12096
imp 12081 12097
all 12098
all 12099
spec 472 112 1772
spec 12100 17 12101
spec 12077 17 12102
spec 12060 5 12103
mp 432 12104 1772
mp 443 12105 1772
spec 92 17 1772
mp 12048 12106 12107
mp 812 12108 1772
= 7 635
imp 12110 89
all 12111
imp 12112 89
* 10158 17
s 12114
= 10190 12115
imp 12116 89
all 12117
imp 12118 89
imp 12113 12119
all 12120
imp 12121 89
all 12122
imp 12123 89
= 7 861
imp 12125 89
all 12126
imp 12127 89
* 8755 1
* 8786 17
s 12130
= 12129 12131
imp 12132 89
all 12133
imp 12134 89
imp 12128 12135
all 12136
imp 12137 89
all 12138
imp 12139 89
* 127 12115
+ 12141 17
* 10158 12142
s 12143
= 10190 12144
imp 12145 89
all 12146
imp 12147 89
imp 12113 12148
all 12149
* 17 10017
+ 12151 1
spec 12138 12152 1772
* 790 1
= 12154 5
imp 12155 89
all 12156
imp 12157 89
s 10267
* 9871 12159
* 112 12159
+ 12161 5
* 8486 12162
s 12163
= 1 12144
* 10158 1
s 12166
* 127 12167
+ 12168 1
* 10158 12169
s 12170
* 10160 12167
= 12171 12172
* 8786 1
s 12174
* 5 12175
+ 12176 1
* 8786 12177
s 12178
* 8786 5
s 12180
* 12181 12175
= 12179 12182
all 12183
spec 483 8486 1772
spec 12184 112 12185
spec 12173 5 12186
refl 12164
law 12188
subst 12165 12164 12160 12187 12189
= 1 127
imp 12191 89
* 10160 12115
= 10190 12193
imp 12194 89
all 12195
imp 12196 89
* 8786 267
s 12198
= 12154 12199
imp 12200 89
all 12201
imp 12202 89
* 12199 5
= 12154 12204
imp 12205 89
all 12206
imp 12207 89
imp 12203 12208
= 10110 17
imp 12210 89
all 12211
imp 12212 89
= 10110 69
imp 12214 89
all 12215
imp 12216 89
imp 12213 12217
all 12218
* 193 584
s 12220
spec 337 12221 1772
spec 12219 9871 12222
spec 12209 12159 12223
= 7 267
imp 12225 89
all 12226
imp 12227 89
= 12129 12199
imp 12229 89
all 12230
imp 12231 89
imp 10187 12232
spec 12233 1 1772
spec 209 127 9757
spec 340 1 1772
spec 339 127 12236
mp 12113 12237 1772
mp 2589 12235 12238
mp 12192 12239 1772
mp 12228 12234 12240
mp 10194 12224 12241
mp 12197 1772 12242
intro 12243
* 8786 112
s 12245
* 12199 12246
= 12129 12247
imp 12248 89
all 12249
imp 12250 89
subst 5028 1 127 1772 5034
* 861 762
s 12253
* 12254 1
= 12255 5
imp 12256 89
all 12257
imp 12258 89
* 12159 9871
= 1 12193
* 10160 1
* 1 10160
= 12262 12263
spec 66 9871 1772
spec 12264 12159 12265
refl 12160
law 12267
subst 12261 12160 12260 12266 12268
* 7718 1
= 12270 12115
imp 12271 89
all 12272
imp 12273 89
= 12255 12246
imp 12275 89
all 12276
imp 12277 89
* 12246 5
= 12255 12279
imp 12280 89
all 12281
imp 12282 89
imp 12278 12283
* 1281 795
s 12285
* 12286 1
= 12287 17
imp 12288 89
all 12289
imp 12290 89
= 12287 69
imp 12292 89
all 12293
imp 12294 89
imp 12291 12295
all 12296
spec 337 7689 1772
spec 12297 12159 12298
spec 12284 9871 12299
* 7689 17
= 12301 12159
spec 12272 17 1772
mp 12302 12303 1772
intro 12304
mp 12274 12300 12305
subst 12259 12260 12160 12269 12306
subst 12251 127 1 12252 12307
mp 12197 1772 12308
intro 12309
mp 12192 12244 12310
intro 12311
dne 12312
subst 12158 12160 12164 12190 12313
intro 12314
gen 12315
mp 12150 12153 12316
intro 12317
mp 12140 1772 12318
intro 12319
gen 12320
mp 12041 1772 12321
intro 12322
dne 12323
mp 12124 1772 12324
intro 12325
gen 12326
mp 12044 12109 12327
intro 12328
dne 12329
mp 12037 1772 12330
intro 12331
gen 12332
mp 11966 12022 12333
intro 12334
dne 12335
intro 12336
intro 12337
gen 12338
mp 11980 12018 12339
mp 11969 11972 12340
intro 12341
intro 12342
gen 12343
gen 12344
mp 515 11962 12345
intro 12346
* 17 1613
+ 12348 5
* 112 12349
s 12350
= 12351 1
* 17 17
* 5 12353
* 1 12354
+ 1364 3498
+ 12355 12356
+ 51 12357
s 421
* 12359 1613
= 1 12360
= 12360 1
+ 51 3498
+ 51 1364
* 12363 12364
+ 51 3731
+ 51 1871
* 12366 12367
= 12368 1
+ 12355 3498
+ 12364 12370
* 5 11044
+ 12372 3731
+ 12367 12373
= 12374 1
+ 1364 12370
+ 51 12376
+ 1871 12373
+ 51 12378
= 12379 304
+ 12372 1
+ 1871 12381
+ 1871 1
+ 12372 12383
= 12382 12384
+ 1888 8
+ 1888 1
+ 5 12387
= 12386 12388
all 12389
spec 34 1364 1772
spec 12390 12355 12391
spec 12385 3498 12392
refl 12377
law 12394
subst 12380 12376 12357 12393 12395
+ 12367 1
+ 51 12383
= 12397 12398
+ 1875 1
= 12400 11868
all 12401
spec 23 51 1772
spec 12402 1364 12403
spec 12399 12370 12404
subst 12375 12377 12358 12396 12405
* 51 12364
* 3498 12364
+ 12407 12408
* 51 12367
* 3731 12367
+ 12410 12411
= 12412 1
+ 12364 12408
+ 12367 12411
= 12415 12397
= 12411 1
+ 3498 12355
+ 3731 1
+ 1 3731
= 12419 12420
spec 15 3498 1772
spec 12421 12355 12422
* 3498 1364
+ 11344 12424
* 3731 51
* 3731 1871
+ 12426 12427
= 12428 1
+ 3498 12424
+ 3731 12427
= 12431 12419
= 12427 1
* 1 12353
* 5 12434
* 5 11043
* 17 12436
= 12437 1
* 64 12353
spec 11353 12353 11354
* 59 12353
* 69 11043
* 1 11043
= 12442 12443
= 70 1364
spec 66 5 1772
spec 12445 1 12446
refl 12441
law 12448
subst 12444 59 64 12447 12449
= 1 12442
spec 4421 1 4422
spec 84 12353 12452
subst 12451 12441 12435 12453 12449
subst 12438 12441 12439 12450 12454
subst 12438 12439 12355 12440 12455
* 17 1364
* 5 12457
* 112 1871
* 17 12459
= 12460 70
= 12459 1
* 1364 17
* 1871 1
* 5 326
= 12464 12465
spec 85 17 5251
spec 12466 17 12467
* 70 17
* 148 112
= 12470 1043
= 326 1043
spec 66 17 1772
spec 12472 1 12473
refl 12469
law 12475
subst 12471 70 1364 12474 12476
= 1 12470
spec 11283 1 11284
spec 4420 17 12479
subst 12478 12469 12457 12480 12476
subst 12462 12469 12463 12477 12481
subst 12462 12463 12434 12468 12482
refl 12458
law 12484
subst 12461 12457 12434 12483 12485
* 17 326
= 11371 12487
spec 4421 17 4422
spec 12488 1364 12489
subst 12433 12458 12435 12486 12490
subst 12433 12435 12355 12456 12491
refl 12430
law 12493
subst 12432 12424 12355 12492 12494
+ 1 12427
= 12428 12496
spec 53 3498 1772
refl 12425
law 12499
subst 12497 11344 3498 12498 12500
subst 12429 12430 12418 12495 12501
* 3731 304
+ 12426 11371
= 12503 12504
* 4404 8
+ 4407 11280
= 12506 12507
all 12508
spec 74 3498 1772
spec 12509 51 12510
spec 12505 1364 12511
subst 12417 12425 12418 12502 12512
subst 12417 12418 12370 12423 12513
refl 12414
law 12515
subst 12416 12408 12370 12514 12516
+ 1 12411
= 12412 12518
= 12410 1
* 51 51
* 51 1364
+ 12521 12522
* 51 1871
+ 12521 12524
= 12525 1
+ 51 12522
+ 51 12524
= 12528 304
spec 56 1364 1772
refl 12527
law 12531
subst 12529 12522 1364 12530 12532
+ 1 12524
= 12525 12534
spec 56 51 1772
refl 12523
law 12537
subst 12535 12521 51 12536 12538
subst 12526 12527 12364 12533 12539
* 51 304
+ 12521 55
= 12541 12542
spec 11837 51 11838
spec 12543 1364 12544
subst 12520 12523 12364 12540 12545
refl 12409
law 12547
subst 12519 12407 12364 12546 12548
subst 12413 12414 12371 12517 12549
* 12366 1
+ 55 11371
= 12551 12552
spec 1902 3498 1903
spec 12553 12364 12554
subst 12369 12409 12371 12550 12555
subst 12369 12371 12358 12406 12556
* 12363 474
* 12366 1613
= 12559 12551
= 1613 1
+ 1364 51
+ 1 1871
= 12383 12563
spec 15 1364 1772
spec 12564 51 12565
s 1364
+ 1871 51
= 1 12568
= 12568 1
+ 1364 0
s 12571
+ 1871 0
s 12573
= 12574 193
add0 1364
law 12576
refl 12572
law 12578
subst 12575 12571 1364 12577 12579
addS 1364 0
law 12581
subst 12570 12572 12567 12580 12582
refl 12562
law 12584
subst 12569 12562 12567 12583 12585
= 1613 193
refl 474
law 12588
subst 12587 70 1364 12474 12589
subst 12561 12567 12562 12586 12590
subst 12561 12562 12364 12566 12591
refl 12558
law 12593
subst 12560 474 12364 12592 12594
* 1 1613
= 12360 12596
= 12359 1
+ 3498 51
spec 12421 51 12422
s 3498
+ 3731 51
= 1 12602
= 12602 1
+ 3498 0
s 12605
+ 3731 0
s 12607
= 12608 193
add0 3498
law 12610
refl 12606
law 12612
subst 12609 12605 3498 12611 12613
addS 3498 0
law 12615
subst 12604 12606 12601 12614 12616
refl 12599
law 12618
subst 12603 12599 12601 12617 12619
= 12359 193
spec 12472 5 12473
refl 479
law 12623
subst 12621 69 3498 12622 12624
subst 12598 12601 12599 12620 12625
subst 12598 12599 12363 12600 12626
refl 480
law 12628
subst 12597 479 12363 12627 12629
subst 12362 12558 12365 12595 12630
subst 12362 12365 12358 12557 12631
subst 12361 480 12358 12632 12629
+ 12357 51
+ 1871 3731
+ 12372 12635
+ 12636 51
= 12637 1
+ 51 12356
+ 12355 12639
+ 12372 304
+ 51 12381
= 12641 12642
* 17 11065
+ 12644 8
+ 12644 1
+ 5 12646
= 12645 12647
all 12648
spec 34 12355 1772
spec 12649 51 12650
spec 12643 12356 12651
+ 12356 51
+ 12355 12653
+ 12635 51
+ 12372 12655
= 12656 12381
= 12655 1
+ 1364 12363
+ 1871 304
= 12660 12398
spec 12390 51 12391
spec 12661 3498 12662
+ 1364 12599
+ 1871 12602
= 12665 12383
refl 12664
law 12667
subst 12666 12599 12363 12600 12668
+ 12635 1
+ 1871 12419
= 12670 12671
+ 1888 5
+ 12673 1
= 12674 12386
all 12675
spec 23 1364 1772
spec 12676 3498 12677
spec 12672 51 12678
subst 12658 12664 12659 12669 12679
subst 12658 12659 12639 12663 12680
refl 12654
law 12682
subst 12657 12653 12639 12681 12683
+ 12636 1
+ 12372 12670
= 12685 12686
+ 12644 5
+ 12688 1
= 12689 12645
all 12690
spec 23 12355 1772
spec 12691 12356 12692
spec 12687 51 12693
subst 12638 12654 12640 12684 12694
subst 12638 12640 12358 12652 12695
s 12357
= 1 12637
+ 12357 0
s 12699
+ 12636 0
s 12701
= 12702 193
add0 12357
law 12704
refl 12700
law 12706
subst 12703 12699 12357 12705 12707
addS 12357 0
law 12709
subst 12638 12700 12697 12708 12710
refl 12634
law 12712
subst 12698 12634 12697 12711 12713
= 12351 193
= 12350 1
* 1 3498
+ 12717 5
+ 1 12718
* 17 12719
* 5 3731
+ 12721 17
+ 5 12722
* 112 12723
= 12724 1
* 17 12718
+ 70 12726
* 112 12722
+ 148 12728
= 12729 1
+ 1364 12726
+ 1871 12728
= 12732 12383
= 12728 1
* 17 12717
+ 12735 69
* 112 12721
+ 12737 421
= 12738 1
+ 12355 69
+ 12372 421
= 12741 12381
refl 12740
law 12743
subst 12742 69 3498 12622 12744
+ 1 421
= 12738 12746
= 12737 1
* 17 3498
* 1 12749
* 5 11733
= 12751 59
= 11733 1
* 3498 17
spec 12488 17 12489
* 69 17
= 11739 1043
refl 12756
law 12758
subst 12757 69 3498 12622 12759
= 1 11739
* 112 70
= 1220 12762
spec 11283 5 11284
spec 12763 17 12764
subst 12761 12756 12749 12765 12759
subst 12753 12756 12754 12760 12766
subst 12753 12754 12354 12755 12767
refl 12750
law 12769
subst 12752 12749 12354 12768 12770
* 1364 3498
spec 12466 3498 12467
* 70 3498
* 148 3731
= 12775 11042
refl 12774
law 12777
subst 12776 70 1364 12474 12778
= 1 12775
spec 4420 3498 12479
subst 12780 12774 12735 12781 12778
subst 12748 12774 12772 12779 12782
subst 12748 12772 12750 12773 12783
subst 12748 12750 12355 12771 12784
refl 12736
law 12786
subst 12747 12735 12355 12785 12787
subst 12739 12740 12370 12745 12788
+ 12721 1
* 112 12790
+ 12737 326
= 12791 12792
spec 11253 12717 11254
spec 12793 5 12794
subst 12734 12736 12370 12789 12795
refl 12731
law 12797
subst 12733 12726 12370 12796 12798
+ 1 12728
= 12729 12800
refl 12727
law 12802
subst 12801 70 1364 12474 12803
subst 12730 12731 12376 12799 12804
spec 11253 1 11254
spec 10457 12718 12806
subst 12725 12727 12376 12805 12807
subst 12725 12376 12357 12393 12808
= 12350 326
= 12349 1
+ 12718 1
+ 12722 5
= 12813 1
+ 12717 13
+ 12721 8
+ 5 12790
= 12816 12817
* 17 4404
+ 12819 8
+ 12819 1
+ 5 12821
= 12820 12822
all 12823
spec 34 12717 1772
spec 12824 1 12825
spec 12818 5 12826
+ 12717 8
+ 12721 18
= 12829 12790
refl 12828
law 12831
subst 12830 8 13 10641 12832
+ 12722 1
+ 12721 25
= 12834 12835
+ 12819 5
+ 12837 1
= 12838 12820
all 12839
spec 23 12717 1772
spec 12840 5 12841
spec 12836 1 12842
subst 12814 12828 12815 12833 12843
subst 12814 12815 12719 12827 12844
= 12349 13
= 12348 1
* 5 12364
* 17 12367
= 12849 1
+ 5 12717
spec 1911 12717 1912
* 5 1364
+ 10441 12853
* 17 1871
+ 10444 12855
= 12856 1
+ 5 12853
+ 17 12855
= 12859 25
= 12855 1
* 64 17
spec 11353 17 11354
* 59 17
* 69 112
= 12865 1043
refl 12864
law 12867
subst 12866 59 64 12447 12868
= 1 12865
spec 84 17 12452
subst 12870 12864 12853 12871 12868
subst 12861 12864 12862 12869 12872
subst 12861 12862 12717 12863 12873
refl 12858
law 12875
subst 12860 12853 12717 12874 12876
+ 1 12855
= 12856 12878
refl 12854
law 12880
subst 12879 10441 5 5036 12881
subst 12857 12858 12851 12877 12882
spec 10473 1364 10474
subst 12850 12854 12851 12883 12884
subst 12850 12851 12718 12852 12885
= 12348 70
refl 475
law 12888
subst 12887 474 12364 12592 12889
subst 12847 12848 12718 12886 12890
refl 476
law 12892
subst 12846 475 12718 12891 12893
subst 12811 12812 12719 12845 12894
refl 477
law 12896
subst 12810 476 12719 12895 12897
subst 12716 12720 12357 12809 12898
refl 478
law 12900
subst 12715 477 12357 12899 12901
subst 12352 12697 12634 12714 12902
subst 12352 12634 12358 12696 12903
subst 12352 12358 480 12633 12904
gen 12905
gen 12906
gen 12907
mp 484 12347 12908
intro 12909
* 7065 5
* 7689 1
s 12912
= 12911 12913
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
all 12918
imp 12919 89
= 58 267
imp 12921 89
all 12922
spec 8483 193 1772
spec 308 1 1772
mp 308 12924 12925
imp 707 186
imp 8334 12927
spec 1839 17 1840
spec 12928 112 12929
+ 193 5
= 12931 17
spec 493 5 1772
+ 6 17
= 12934 1
+ 51 13
+ 168 5
= 1 12937
= 12937 1
+ 1877 5
= 12940 1
+ 51 18
= 12942 304
refl 11868
law 12944
subst 12943 8 13 10641 12945
+ 1877 1
+ 51 25
= 12947 12948
spec 12402 5 12403
spec 12949 1 12950
subst 12941 11868 12936 12946 12951
= 12937 13
refl 7
law 12954
subst 12953 6 1875 1932 12955
subst 12939 12400 12936 12952 12956
subst 12938 7 12936 12957 12955
+ 304 5
spec 12402 1 12403
spec 12401 5 12960
= 12934 42
= 6 1
+ 1 51
spec 15 1 1772
spec 14 51 12965
= 1 1631
= 1631 1
+ 1 0
s 12969
= 1917 193
add0 1
law 12972
refl 12970
law 12974
subst 12971 12969 1 12973 12975
addS 1 0
law 12977
subst 12968 12970 193 12976 12978
refl 12964
law 12980
subst 12967 12964 193 12979 12981
subst 12963 12964 304 12966 12982
refl 12931
law 12984
subst 12962 193 304 12983 12985
subst 12935 12959 12936 12961 12986
subst 12935 12936 7 12958 12987
subst 12935 7 17 1772 12988
mp 12932 12933 12989
intro 12990
mp 495 12930 12991
mp 2094 12992 1772
mp 9803 12926 12993
* 8633 5
s 12270
= 12995 12996
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
* 7065 1
* 7064 7064
* 7064 13005
s 13006
= 13004 13007
imp 13008 89
all 13009
= 304 7064
imp 13011 89
all 13012
imp 13013 89
spec 419 452 1772
= 304 640
imp 13016 89
all 13017
imp 13018 89
imp 317 13019
imp 9964 13020
spec 324 168 1772
spec 13021 267 13022
mp 9960 13023 9995
mp 8530 13024 1772
mp 13014 13015 13025
* 635 762
s 13027
* 13028 5
s 12255
= 13029 13030
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
all 13035
imp 13036 89
* 633 17
* 633 8632
* 13038 13039
+ 13040 5
* 8633 13041
= 13042 12996
imp 13043 89
all 13044
imp 13045 89
* 371 7064
* 1851 13047
+ 13048 1
spec 13035 13049 1772
* 7065 13049
* 7689 13048
s 13052
= 13051 13053
spec 13044 13048 1772
= 13042 1
* 7065 13048
+ 13057 13004
* 8633 13040
+ 13059 12995
= 13060 1
+ 13057 13007
* 8632 8632
* 8632 13063
s 13064
+ 13059 13065
= 13066 1
* 585 13048
s 13068
+ 13057 13069
* 7627 13040
s 13071
+ 13059 13072
= 13073 1
+ 7065 585
* 13075 13048
s 13076
+ 8633 7627
* 13078 13040
s 13079
* 1 13040
s 13081
= 13080 13082
= 1 7718
= 7718 1
+ 371 168
* 13086 584
s 13087
+ 633 371
* 13089 591
s 13090
= 13091 1
+ 7064 585
s 13093
= 1 13078
+ 8633 1
+ 8632 1
s 13097
= 13096 13098
spec 11 7064 1772
spec 13099 585 13100
refl 13075
law 13102
subst 13095 13075 13094 13101 13103
= 13091 193
* 13089 1
+ 643 376
= 13106 13107
+ 635 5
* 13109 1
+ 9233 59
= 13110 13111
all 13112
spec 80 371 1772
spec 13113 168 13114
spec 13108 584 13115
refl 13088
law 13117
subst 13105 13087 13093 13116 13118
subst 13092 13094 13075 13104 13119
s 5144
= 7718 13121
+ 371 17
s 13123
= 1 13089
addS 371 17
law 13126
refl 13086
law 13128
subst 13125 13086 13124 13127 13129
= 635 193
+ 633 112
= 1 13132
refl 13123
law 13134
subst 13133 13123 127 1772 13135
refl 633
law 13137
subst 13131 127 13123 13136 13138
subst 10610 13124 13086 13130 13139
refl 7689
law 13141
subst 13122 633 13086 13140 13142
subst 13085 13088 13075 13120 13143
subst 13084 7689 13075 13144 13142
refl 13077
law 13146
subst 13083 13075 7689 13145 13147
+ 13057 13068
s 13149
+ 13059 13071
s 13151
= 13152 193
= 1 13079
* 13078 1
* 8633 1
* 7627 1
+ 13156 13157
= 13155 13158
+ 13028 5
* 13160 1
* 13028 1
+ 13162 59
= 13161 13163
all 13164
spec 80 7065 1772
spec 13165 585 13166
spec 13159 13048 13167
refl 13076
law 13169
subst 13154 13076 13149 13168 13170
refl 13150
law 13172
subst 13153 13149 13076 13171 13173
addS 13057 13068
law 13175
subst 13074 13150 13077 13174 13176
subst 13074 13077 13053 13148 13177
+ 13059 193
= 13066 13179
= 1 13071
= 13071 1
* 168 1851
* 584 13047
* 13183 13184
* 591 13039
* 1 13186
= 13187 13064
* 371 13038
= 1 13189
= 13189 1
* 168 5
* 371 13192
* 371 17
* 633 13194
= 13195 643
refl 13193
law 13197
subst 13196 13192 584 1772 13198
+ 12721 1871
+ 3498 13200
+ 5 13201
= 1 13195
= 13195 1
+ 5 3498
* 5312 13205
* 5365 11046
= 13207 1
+ 13205 13200
+ 11046 1
+ 17 12419
= 13210 13211
spec 10348 3498 10349
spec 13212 13200 13213
* 51 13205
* 112 13205
+ 13215 13216
* 51 11046
* 127 11046
+ 13218 13219
= 13220 1
+ 13205 13216
+ 11046 13219
= 13223 13210
= 13219 1
+ 1871 12721
= 12387 1890
spec 15 1871 1772
spec 13227 12721 13228
* 112 3498
+ 148 13230
* 127 3731
+ 146 13232
= 13233 1
+ 1871 13230
+ 1888 13232
= 13236 12387
= 13232 1
* 5 421
* 17 4394
= 13240 70
refl 13239
law 13242
subst 13241 421 3731 11440 13243
* 1871 17
spec 4417 17 4423
* 148 17
* 146 112
= 13248 1043
refl 13247
law 13250
subst 13249 148 1871 1951 13251
= 1 13248
spec 4432 17 4438
subst 13253 13247 13230 13254 13251
subst 13238 13247 13245 13252 13255
subst 13238 13245 13239 13246 13256
subst 13238 13239 12721 13244 13257
refl 13235
law 13259
subst 13237 13230 12721 13258 13260
+ 1 13232
= 13233 13262
refl 13231
law 13264
subst 13263 148 1871 1951 13265
subst 13234 13235 13226 13261 13266
* 127 25
+ 146 1413
= 13268 13269
spec 1968 5 1969
spec 13270 3498 13271
subst 13225 13231 13226 13267 13272
subst 13225 13226 13200 13229 13273
refl 13222
law 13275
subst 13224 13216 13200 13274 13276
+ 1 13219
= 13220 13278
= 13218 1
* 51 3498
+ 233 13281
+ 2541 11812
= 13283 1
+ 5 13281
+ 17 11812
= 13286 25
spec 56 3498 1772
refl 13285
law 13289
subst 13287 13281 3498 13288 13290
+ 1 11812
= 13283 13292
refl 13282
law 13294
subst 13293 233 5 11826 13295
subst 13284 13285 13205 13291 13296
spec 11833 3498 11839
subst 13280 13282 13205 13297 13298
refl 13217
law 13300
subst 13279 13215 13205 13299 13301
subst 13221 13222 13209 13277 13302
spec 11933 13205 11934
subst 13208 13217 13209 13303 13304
subst 13208 13209 13202 13214 13305
* 5312 13192
* 5365 13194
= 13308 11931
= 13194 1
* 1877 5
* 5312 17
= 13312 1
+ 233 69
+ 2541 421
= 13315 1
+ 5 69
+ 17 421
= 13318 25
refl 13317
law 13320
subst 13319 69 3498 12622 13321
= 13315 12746
refl 13314
law 13324
subst 13323 233 5 11826 13325
subst 13316 13317 13205 13322 13326
= 11913 11916
spec 1902 17 1903
spec 13328 5 13329
subst 13313 13314 13205 13327 13330
= 13194 1364
refl 13192
law 13333
subst 13332 168 1877 5355 13334
subst 13310 13311 13205 13331 13335
refl 13307
law 13337
subst 13309 13192 13205 13336 13338
* 1 13194
= 13195 13340
subst 13341 371 5312 11414 13198
subst 13204 13307 13206 13339 13342
subst 13204 13206 13202 13306 13343
subst 13203 13193 13202 13344 13198
+ 5 1871
* 1877 13346
+ 17 1888
* 5312 13348
= 13349 1
+ 3498 12721
+ 13346 13351
+ 3731 12819
+ 13348 13353
= 13354 1
+ 1871 13351
+ 5 13356
+ 1888 13353
+ 17 13358
= 13359 25
= 13358 1
+ 3498 13226
+ 1888 12819
+ 3731 13363
= 13364 12419
refl 13362
law 13366
subst 13365 13226 13200 13229 13367
+ 1888 12419
+ 3731 12387
= 13369 13370
+ 869 8
+ 869 1
+ 5 13373
= 13372 13374
all 13375
spec 34 1871 1772
spec 13376 3498 13377
spec 13371 12721 13378
subst 13361 13362 13201 13368 13379
refl 13357
law 13381
subst 13360 13356 13201 13380 13382
+ 13348 1
+ 17 12387
= 13384 13385
spec 10348 1871 10349
spec 13386 13351 13387
subst 13355 13357 13202 13383 13388
* 51 13346
* 17 13346
+ 13390 13391
* 51 13348
* 112 13348
+ 13393 13394
= 13395 1
+ 13346 13391
+ 13348 13394
= 13398 13384
= 13394 1
+ 69 12855
* 112 1888
+ 421 13402
= 13403 1
+ 3498 12855
+ 3731 13402
= 13406 12419
= 13402 1
* 3498 112
spec 12488 112 12489
* 421 127
= 13411 1908
refl 12865
law 13413
subst 13412 69 3498 12622 13414
= 1 13411
spec 12763 112 12764
subst 13416 12865 12855 13417 13414
subst 13408 12865 13409 13415 13418
subst 13408 13409 12721 13410 13419
refl 13405
law 13421
subst 13407 12855 12721 13420 13422
+ 1 13402
= 13403 13424
refl 13401
law 13426
subst 13425 69 3498 12622 13427
subst 13404 13405 13351 13423 13428
* 112 25
+ 421 326
= 13430 13431
spec 11253 5 11254
spec 13432 1871 13433
subst 13400 13401 13351 13429 13434
refl 13397
law 13436
subst 13399 13391 13351 13435 13437
+ 1 13394
= 13395 13439
= 13393 1
+ 233 12524
* 51 1888
+ 2541 13443
= 13444 1
+ 5 12524
+ 17 13443
= 13447 25
spec 56 1871 1772
refl 13446
law 13450
subst 13448 12524 1871 13449 13451
+ 1 13443
= 13444 13453
refl 13442
law 13455
subst 13454 233 5 11826 13456
subst 13445 13446 13346 13452 13457
spec 11833 1871 11839
subst 13441 13442 13346 13458 13459
refl 13392
law 13461
subst 13440 13390 13346 13460 13462
subst 13396 13397 13352 13438 13463
spec 13328 13346 13329
subst 13350 13392 13352 13464 13465
subst 13350 13352 13202 13389 13466
* 1877 1851
* 5312 13038
= 13469 11913
= 13038 1
* 5312 5
* 5365 17
= 13473 1
+ 233 148
+ 2541 146
= 13476 1
+ 5 148
+ 17 146
= 13479 25
refl 13478
law 13481
subst 13480 148 1871 1951 13482
= 13476 1955
refl 13475
law 13485
subst 13484 233 5 11826 13486
subst 13477 13478 13346 13483 13487
spec 11933 5 11934
subst 13474 13475 13346 13488 13489
= 13038 1364
refl 1851
law 13492
subst 13491 371 5312 11414 13493
subst 13471 13472 13346 13490 13494
refl 13468
law 13496
subst 13470 1851 13346 13495 13497
* 1 13038
= 13189 13499
refl 13183
law 13501
subst 13500 168 1877 5355 13502
subst 13191 13468 13347 13498 13503
subst 13191 13347 13202 13467 13504
subst 13191 13202 13193 13345 13505
subst 13191 13193 7064 13199 13506
subst 13190 13183 7064 13507 13502
* 8632 1
= 13509 13064
= 1 13186
= 13186 1
* 584 371
* 13513 7064
* 591 633
* 13515 8632
* 1 8632
= 13516 13517
= 1747 5144
spec 66 584 1772
spec 13519 371 13520
refl 13514
law 13522
subst 13518 13513 7064 13521 13523
= 1 13516
* 13515 1
* 591 643
= 13526 13527
* 762 5
* 13529 1
* 762 59
= 13530 13531
all 13532
spec 86 584 1772
spec 13533 371 13534
spec 13528 7064 13535
subst 13525 13514 13184 13536 13523
subst 13512 13514 13005 13524 13537
refl 13184
law 13539
subst 13511 13184 13005 13538 13540
refl 13006
law 13542
subst 13510 13005 13184 13541 13543
subst 13188 7064 13183 13508 13544
* 13038 1
* 7627 13546
* 13189 1747
= 13547 13548
* 7673 59
* 640 2349
= 13550 13551
all 13552
* 6000 59
* 1016 70
= 13554 13555
all 13556
all 13557
spec 427 168 1772
spec 13558 584 13559
spec 13553 1851 13560
spec 13549 13047 13561
subst 13182 13185 13006 13545 13562
refl 13068
law 13564
subst 13181 13068 13006 13563 13565
refl 13062
law 13567
subst 13180 13006 13068 13566 13568
subst 13067 13070 13053 13178 13569
+ 13059 1
= 13060 13571
refl 13058
law 13573
subst 13572 13004 13007 1772 13574
subst 13061 13062 13053 13570 13575
+ 13040 1
* 8633 13577
+ 13059 13156
= 13578 13579
* 13028 8
+ 13029 13162
= 13581 13582
all 13583
spec 74 7065 1772
spec 13584 13048 13585
spec 13580 1 13586
subst 13056 13058 13053 13576 13587
mp 13054 13055 13588
intro 13589
mp 13046 13050 13590
intro 13591
mp 13037 1772 13592
intro 13593
gen 13594
mp 13010 13026 13595
intro 13596
dne 13597
mp 13003 1772 13598
intro 13599
gen 13600
mp 12923 12994 13601
intro 13602
dne 13603
mp 12920 1772 13604
intro 13605
gen 13606
mp 450 1772 13607
intro 13608
dne 13609
intro 13610
intro 13611
intro 13612
intro 13613
gen 13614
gen 13615
gen 13616
gen 13617
mp 473 12910 13618
intro 13619
* 4394 69
= 13621 1
* 112 83
* 112 69
* 127 13624
= 13625 1
* 112 11352
* 146 148
= 1 13628
spec 4432 70 4438
refl 423
law 13631
subst 13629 423 13627 13630 13632
= 13625 1413
= 13624 1
* 17 148
= 1 13636
= 13636 1
= 13636 70
refl 11352
law 13640
subst 13639 70 1364 12474 13641
subst 13638 12853 12717 12874 13642
subst 13637 11352 12717 13643 13641
* 17 64
= 13230 1
* 1 69
= 13239 59
refl 13647
law 13649
subst 13648 69 3498 12622 13650
* 1364 5
spec 12466 5 12467
* 70 5
= 13247 1364
refl 13654
law 13656
subst 13655 70 1364 12474 13657
= 1 13247
spec 4420 5 12479
subst 13659 13654 13645 13660 13657
subst 13646 13654 13652 13658 13661
subst 13646 13652 13647 13653 13662
subst 13646 13647 12717 13651 13663
= 13624 326
refl 83
law 13666
subst 13665 59 64 12447 13667
subst 13635 13645 12717 13664 13668
subst 13635 12717 11352 13644 13669
refl 13623
law 13671
subst 13634 83 11352 13670 13672
subst 13626 13627 423 13633 13673
spec 11748 59 11749
subst 13622 13623 423 13674 13675
gen 13676
gen 13677
gen 13678
gen 13679
mp 428 13620 13680
intro 13681
spec 410 1 1772
mp 317 13683 1772
* 168 1
* 17 12353
s 13686
= 13685 13687
imp 13688 89
all 13689
imp 13690 89
s 59
* 6 13692
= 13693 414
spec 13689 13692 1772
s 64
* 193 13696
* 1 1
* 1 13698
s 13699
= 13697 13700
subst 3033 5 193 1772 3116
* 6 5
s 13703
* 7306 13704
= 13705 1
+ 13698 13699
+ 13698 13707
+ 13698 13708
+ 1 13709
+ 1 13710
+ 1 13711
+ 51 13712
+ 51 13713
* 193 193
* 193 13715
s 13716
* 6 6
* 6 13718
s 13719
= 1 13720
= 13720 1
+ 13713 51
+ 412 413
+ 412 13724
+ 412 13725
+ 5 13726
+ 5 13727
+ 5 13728
+ 51 13729
+ 13730 51
= 13731 1
+ 13712 51
+ 51 13733
+ 13729 51
+ 51 13735
= 13736 304
= 13735 1
+ 51 13711
+ 1 13739
spec 11869 13711 11871
+ 13711 51
+ 1 13742
+ 13728 51
+ 5 13744
= 13745 8
= 13744 1
+ 51 13710
+ 1 13748
spec 11869 13710 11871
+ 13710 51
+ 1 13751
+ 13727 51
+ 5 13753
= 13754 8
= 13753 1
+ 51 13709
+ 1 13757
spec 11869 13709 11871
+ 13709 51
+ 1 13760
+ 13726 51
+ 5 13762
= 13763 8
= 13762 1
+ 51 13708
+ 13698 13766
+ 412 304
+ 412 1
+ 51 13769
= 13768 13770
+ 12353 8
+ 12353 1
+ 5 13773
= 13772 13774
all 13775
spec 34 13698 1772
spec 13776 51 13777
spec 13771 13708 13778
+ 13708 51
+ 13698 13780
+ 13725 51
+ 412 13782
= 13783 13769
= 13782 1
+ 51 13707
+ 13698 13786
spec 13771 13707 13778
+ 13707 51
+ 13698 13789
+ 13724 51
+ 412 13791
= 13792 13769
= 13791 1
+ 51 13699
+ 13698 13795
spec 13771 13699 13778
+ 13699 51
+ 13698 13798
+ 413 51
+ 412 13800
= 13801 13769
+ 413 1
+ 1 413
= 13803 13804
spec 15 13699 1772
spec 13805 51 13806
refl 13799
law 13808
subst 13802 13798 13795 13807 13809
+ 13724 1
+ 412 13803
= 13811 13812
+ 12353 5
+ 13814 1
= 13815 13772
all 13816
spec 23 13698 1772
spec 13817 13699 13818
spec 13813 51 13819
subst 13794 13799 13796 13810 13820
subst 13794 13796 13786 13797 13821
refl 13790
law 13823
subst 13793 13789 13786 13822 13824
+ 13725 1
+ 412 13811
= 13826 13827
spec 13817 13707 13818
spec 13828 51 13829
subst 13785 13790 13787 13825 13830
subst 13785 13787 13766 13788 13831
refl 13781
law 13833
subst 13784 13780 13766 13832 13834
+ 13726 1
+ 412 13826
= 13836 13837
spec 13817 13708 13818
spec 13838 51 13839
subst 13765 13781 13767 13835 13840
subst 13765 13767 13757 13779 13841
refl 13761
law 13843
subst 13764 13760 13757 13842 13844
+ 13727 1
+ 5 13836
= 13846 13847
spec 22 13709 10390
spec 13848 51 13849
subst 13756 13761 13758 13845 13850
subst 13756 13758 13748 13759 13851
refl 13752
law 13853
subst 13755 13751 13748 13852 13854
+ 13728 1
+ 5 13846
= 13856 13857
spec 22 13710 10390
spec 13858 51 13859
subst 13747 13752 13749 13855 13860
subst 13747 13749 13739 13750 13861
refl 13743
law 13863
subst 13746 13742 13739 13862 13864
+ 13729 1
+ 5 13856
= 13866 13867
spec 22 13711 10390
spec 13868 51 13869
subst 13738 13743 13740 13865 13870
subst 13738 13740 13713 13741 13871
refl 13734
law 13873
subst 13737 13733 13713 13872 13874
+ 13730 1
+ 51 13866
= 13876 13877
spec 12402 13712 12403
spec 13878 51 13879
subst 13732 13734 13714 13875 13880
s 13713
= 1 13731
+ 13713 0
s 13884
+ 13730 0
s 13886
= 13887 193
add0 13713
law 13889
refl 13885
law 13891
subst 13888 13884 13713 13890 13892
addS 13713 0
law 13894
subst 13732 13885 13882 13893 13895
refl 13723
law 13897
subst 13883 13723 13882 13896 13898
= 13720 193
= 13719 1
+ 1 13698
+ 1 13902
+ 51 13903
* 304 13904
+ 5 412
+ 5 13906
+ 51 13907
* 1875 13908
= 13909 1
+ 1 13708
+ 13904 13911
+ 5 13725
+ 13908 13913
= 13914 1
+ 13903 13911
+ 51 13916
+ 13907 13913
+ 51 13918
= 13919 304
= 13918 1
+ 13902 13911
+ 1 13922
+ 13906 13913
+ 5 13924
= 13925 8
= 13924 1
+ 13698 13911
+ 1 13928
+ 412 13913
+ 5 13930
= 13931 8
+ 412 8
+ 5 13769
= 13933 13934
spec 13776 1 13777
spec 13935 13708 13936
refl 13929
law 13938
subst 13932 13928 13710 13937 13939
+ 13906 1
= 13941 13934
spec 22 13698 10390
spec 13942 13911 13943
subst 13927 13929 13711 13940 13944
refl 13923
law 13946
subst 13926 13922 13711 13945 13947
+ 13907 1
+ 5 13941
= 13949 13950
spec 22 13902 10390
spec 13951 13911 13952
subst 13921 13923 13712 13948 13953
refl 13917
law 13955
subst 13920 13916 13712 13954 13956
+ 13908 1
+ 51 13949
= 13958 13959
spec 12402 13903 12403
spec 13960 13911 13961
subst 13915 13917 13713 13957 13962
* 51 13904
* 1 13904
+ 13964 13965
* 51 13908
* 5 13908
+ 13967 13968
= 13969 1
+ 13904 13965
+ 13908 13968
= 13972 13958
= 13968 1
* 1 13903
+ 52 13975
* 5 13907
+ 10441 13977
= 13978 1
+ 1 13975
+ 5 13977
= 13981 8
= 13977 1
* 1 13902
+ 13698 13984
* 5 13906
+ 412 13986
= 13987 13769
* 5 8
+ 412 59
= 13989 13990
spec 73 1 10494
spec 13991 13698 13992
refl 13985
law 13994
subst 13988 13984 13707 13993 13995
spec 13991 13902 13992
subst 13983 13985 13708 13996 13997
refl 13980
law 13999
subst 13982 13975 13708 13998 14000
+ 1 13977
= 13978 14002
refl 13976
law 14004
subst 14003 52 1 10502 14005
subst 13979 13980 13911 14001 14006
spec 10509 13903 10510
subst 13974 13976 13911 14007 14008
refl 13971
law 14010
subst 13973 13965 13911 14009 14011
+ 1 13968
= 13969 14013
= 13967 1
* 51 13903
+ 12521 14016
* 51 13907
+ 12521 14018
= 14019 1
+ 51 14016
+ 51 14018
= 14022 304
= 14018 1
* 51 13902
+ 55 14025
* 51 13906
+ 233 14027
= 14028 1
+ 1 14025
+ 5 14027
= 14031 8
= 14027 1
* 51 13698
+ 55 14034
* 51 412
+ 233 14036
= 14037 1
+ 1 14034
+ 5 14036
= 14040 8
spec 56 13698 1772
refl 14039
law 14043
subst 14041 14034 13698 14042 14044
+ 1 14036
= 14037 14046
refl 14035
law 14048
subst 14047 55 1 10972 14049
subst 14038 14039 13902 14045 14050
spec 11837 1 11838
spec 11836 13698 14052
subst 14033 14035 13902 14051 14053
refl 14030
law 14055
subst 14032 14025 13902 14054 14056
+ 1 14027
= 14028 14058
refl 14026
law 14060
subst 14059 55 1 10972 14061
subst 14029 14030 13903 14057 14062
spec 11836 13902 14052
subst 14024 14026 13903 14063 14064
refl 14021
law 14066
subst 14023 14016 13903 14065 14067
+ 1 14018
= 14019 14069
refl 14017
law 14071
subst 14070 12521 51 12536 14072
subst 14020 14021 13904 14068 14073
spec 12543 13903 12544
subst 14015 14017 13904 14074 14075
refl 13966
law 14077
subst 14014 13964 13904 14076 14078
subst 13970 13971 13912 14012 14079
spec 1902 1 1903
spec 1901 13904 14081
subst 13910 13966 13912 14080 14082
subst 13910 13912 13713 13963 14083
* 304 13715
* 1875 13718
= 14086 1899
= 13718 1
* 304 304
* 1875 1875
= 14090 1
+ 304 13902
spec 12401 13902 12960
* 1 304
+ 12541 14094
* 51 1875
* 5 1875
+ 14096 14097
= 14098 1
+ 304 14094
+ 1875 14097
= 14101 12400
= 14097 1
+ 52 13698
+ 10441 412
+ 1 412
= 14105 14106
refl 14104
law 14108
subst 14107 52 1 10502 14109
spec 10509 1 10510
subst 14103 14104 13902 14110 14111
refl 14100
law 14113
subst 14102 14094 13902 14112 14114
+ 1 14097
= 14098 14116
= 14096 1
+ 12521 233
= 14119 1
+ 51 55
+ 51 233
= 14122 304
refl 14121
law 14124
subst 14123 55 1 10972 14125
+ 1 233
= 14119 14127
refl 12542
law 14129
subst 14128 12521 51 12536 14130
subst 14120 14121 304 14126 14131
spec 12543 1 12544
subst 14118 12542 304 14132 14133
refl 14095
law 14135
subst 14117 12541 304 14134 14136
subst 14099 14100 14092 14115 14137
spec 1901 304 14081
subst 14091 14095 14092 14138 14139
subst 14091 14092 13904 14093 14140
* 304 193
* 1875 6
= 14143 1899
refl 14142
law 14145
subst 14144 193 304 12983 14146
* 1 6
= 13718 14148
refl 13715
law 14150
subst 14149 193 304 12983 14151
subst 14088 14142 14089 14147 14152
subst 14088 14089 13904 14141 14153
refl 14085
law 14155
subst 14087 13715 13904 14154 14156
* 1 13718
= 13719 14158
refl 13716
law 14160
subst 14159 193 304 12983 14161
subst 13901 14085 13905 14157 14162
subst 13901 13905 13713 14084 14163
refl 13717
law 14165
subst 13900 13716 13713 14164 14166
subst 13722 13882 13723 13899 14167
subst 13722 13723 13714 13881 14168
subst 13721 13717 13714 14169 14166
+ 51 304
+ 51 13902
* 14171 14172
+ 51 1875
+ 51 13906
* 14174 14175
= 14176 1
+ 1 13911
+ 51 14178
+ 14172 14179
+ 5 13913
+ 51 14181
+ 14175 14182
= 14183 1
+ 13902 14179
+ 51 14185
+ 13906 14182
+ 51 14187
= 14188 304
= 14187 1
+ 13698 14179
+ 1 14191
+ 412 14182
+ 5 14193
= 14194 8
= 14193 1
+ 13698 14178
+ 51 14197
+ 412 14181
+ 51 14199
= 14200 304
= 14199 1
spec 13935 13911 13936
subst 14202 13929 13711 13940 14203
refl 14198
law 14205
subst 14201 14197 13711 14204 14206
spec 13771 14178 13778
subst 14196 14198 13739 14207 14208
refl 14192
law 14210
subst 14195 14191 13739 14209 14211
spec 13942 14179 13943
subst 14190 14192 13740 14212 14213
subst 14190 13740 13713 13741 14214
refl 14186
law 14216
subst 14189 14185 13713 14215 14217
+ 14175 1
+ 51 13941
= 14219 14220
spec 12402 13902 12403
spec 14221 14179 14222
subst 14184 14186 13714 14218 14223
* 51 14172
* 304 14172
+ 14225 14226
* 51 14175
* 1875 14175
+ 14228 14229
= 14230 1
+ 14172 14226
+ 14175 14229
= 14233 14219
= 14229 1
+ 1 13707
+ 14172 14236
+ 5 13724
+ 14175 14238
= 14239 1
+ 13902 14236
+ 51 14241
+ 13906 14238
+ 51 14243
= 14244 304
= 14243 1
+ 13698 14236
+ 1 14247
+ 412 14238
+ 5 14249
= 14250 8
spec 13935 13707 13936
refl 14248
law 14253
subst 14251 14247 13911 14252 14254
spec 13942 14236 13943
subst 14246 14248 14178 14255 14256
refl 14242
law 14258
subst 14245 14241 14178 14257 14259
spec 14221 14236 14222
subst 14240 14242 14179 14260 14261
* 1 14172
+ 14225 14263
* 5 14175
+ 14228 14265
= 14266 1
+ 14172 14263
+ 14175 14265
= 14269 14219
= 14265 1
+ 52 13984
+ 10441 13986
= 14273 1
+ 1 13984
+ 5 13986
= 14276 8
refl 14275
law 14278
subst 14277 13984 13707 13993 14279
+ 1 13986
= 14273 14281
refl 14272
law 14283
subst 14282 52 1 10502 14284
subst 14274 14275 14236 14280 14285
spec 10509 13902 10510
subst 14271 14272 14236 14286 14287
refl 14268
law 14289
subst 14270 14263 14236 14288 14290
+ 1 14265
= 14266 14292
= 14228 1
+ 12521 14025
+ 12521 14027
= 14296 1
+ 51 14025
+ 51 14027
= 14299 304
refl 14298
law 14301
subst 14300 14025 13902 14054 14302
= 14296 14058
refl 14295
law 14305
subst 14304 12521 51 12536 14306
subst 14297 14298 14172 14303 14307
spec 12543 13902 12544
subst 14294 14295 14172 14308 14309
refl 14264
law 14311
subst 14293 14225 14172 14310 14312
subst 14267 14268 14237 14291 14313
spec 1901 14172 14081
subst 14235 14264 14237 14314 14315
subst 14235 14237 14179 14262 14316
refl 14232
law 14318
subst 14234 14226 14179 14317 14319
+ 1 14229
= 14230 14321
refl 14227
law 14323
subst 14322 14225 14172 14310 14324
subst 14231 14232 14180 14320 14325
* 14174 1
+ 55 1899
= 14327 14328
spec 1902 304 1903
spec 14329 14172 14330
subst 14177 14227 14180 14326 14331
subst 14177 14180 13714 14224 14332
* 193 1
s 14334
* 14171 14335
* 14174 13704
= 14337 14327
= 13704 1
+ 13902 51
+ 13906 51
= 14341 1
+ 51 13698
+ 1 14343
spec 11869 13698 11871
+ 13698 51
+ 1 14346
+ 412 51
+ 5 14348
= 14349 8
= 13769 14106
spec 15 13698 1772
spec 14351 51 14352
refl 14347
law 14354
subst 14350 14346 14343 14353 14355
spec 13942 51 13943
subst 14342 14347 14344 14356 14357
subst 14342 14344 14172 14345 14358
s 13902
= 1 14341
+ 13902 0
s 14362
+ 13906 0
s 14364
= 14365 193
add0 13902
law 14367
refl 14363
law 14369
subst 14366 14362 13902 14368 14370
addS 13902 0
law 14372
subst 14342 14363 14360 14371 14373
refl 14340
law 14375
subst 14361 14340 14360 14374 14376
= 13704 193
= 13703 1
* 304 1
* 1875 5
= 14381 1
+ 55 13698
+ 233 412
= 14384 14106
refl 14383
law 14386
subst 14385 55 1 10972 14387
spec 1901 1 14081
subst 14382 14383 13902 14388 14389
= 13703 64
refl 14334
law 14392
subst 14391 193 304 12983 14393
subst 14379 14380 13902 14390 14394
refl 14335
law 14396
subst 14378 14334 13902 14395 14397
subst 14339 14360 14340 14377 14398
subst 14339 14340 14172 14359 14399
refl 14336
law 14401
subst 14338 14335 14172 14400 14402
* 1 13704
= 13705 14404
s 193
= 7306 1
+ 304 51
+ 1875 51
= 14409 1
+ 51 12964
+ 51 1631
= 14412 304
refl 14411
law 14414
subst 14413 12964 304 12966 14415
spec 12401 51 12960
subst 14410 14411 14171 14416 14417
s 304
= 1 14409
+ 304 0
s 14421
+ 1875 0
s 14423
= 14424 193
add0 304
law 14426
refl 14422
law 14428
subst 14425 14421 304 14427 14429
addS 304 0
law 14431
subst 14410 14422 14419 14430 14432
refl 14408
law 14434
subst 14420 14408 14419 14433 14435
= 7306 193
refl 14406
law 14438
subst 14437 193 304 12983 14439
subst 14407 14419 14408 14436 14440
subst 14407 14408 14171 14418 14441
* 14406 14335
refl 14443
law 14444
subst 14405 14406 14171 14442 14445
subst 13706 14336 14173 14403 14446
subst 13706 14173 13714 14333 14447
subst 13706 13714 13717 14170 14448
subst 13701 193 5 13702 14449
mp 13694 13695 14450
intro 14451
mp 13691 1772 14452
intro 14453
gen 14454
mp 196 13684 14455
intro 14456
dne 14457
intro 14458
gen 14459
mp 420 13682 14460
intro 14461
spec 198 1 1772
= 0 1
imp 14464 89
imp 317 14465
spec 189 0 1772
spec 14466 1 14467
mp 317 14468 1772
subst 5028 1 0 1772 5034
mp 14464 14469 14470
intro 14471
mp 192 14463 14472
intro 14473
gen 14474
mp 411 14462 14475
intro 14476
imp 398 89
all 14478
= 9026 17
imp 14480 89
all 14481
imp 14482 89
imp 14483 89
imp 688 14484
imp 14485 89
imp 14486 89
all 14487
imp 14488 89
* 193 5
spec 388 14490 1772
spec 14489 17 14491
imp 696 89
all 14493
imp 14494 89
spec 14493 1 1772
imp 9033 696
* 453 1
+ 14498 5
= 14499 584
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
imp 6790 14504
imp 14505 89
imp 14506 6799
all 14507
= 391 591
imp 14509 89
all 14510
imp 14511 89
imp 14512 89
imp 257 14513
imp 14514 89
= 591 259
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
imp 257 14520
imp 14521 89
imp 14515 14522
all 14523
all 14524
spec 402 112 1772
spec 14525 17 14526
spec 14508 5 14527
spec 14497 1 14528
mp 398 14529 1772
mp 266 14496 14530
intro 14531
mp 14495 1772 14532
intro 14533
gen 14534
mp 14479 14492 14535
intro 14536
dne 14537
gen 14538
gen 14539
gen 14540
mp 409 14477 14541
intro 14542
mp 397 1772 9172
intro 14544
dne 14545
mp 257 1772 14546
mp 395 1772 1772
intro 14548
intro 14549
mp 397 1772 14550
intro 14551
dne 14552
spec 536 1 1772
= 1 9185
subst 14555 391 127 1772 9196
subst 3756 391 259 9197 14556
mp 260 14554 14557
intro 14558
mp 538 1772 14559
intro 14560
gen 14561
mp 394 14553 14562
intro 14563
dne 14564
mp 263 14547 14565
intro 14566
intro 14567
gen 14568
gen 14569
gen 14570
gen 14571
mp 403 14543 14572
intro 14573
= 377 168
imp 14575 89
all 14576
imp 14577 89
imp 14578 89
imp 375 14579
imp 14580 89
imp 14581 89
all 14582
imp 14583 89
imp 387 14584
all 14585
+ 13685 5
= 14587 0
imp 14588 89
all 14589
imp 14590 89
imp 14591 89
imp 1830 14592
imp 14593 89
imp 14594 89
all 14595
imp 14596 89
ind 387
+ 58 0
= 14599 0
imp 14600 89
all 14601
imp 14602 89
imp 14603 89
imp 308 14604
imp 14605 89
spec 14595 0 1772
mp 308 1772 12925
* 193 0
+ 14609 0
= 14610 0
spec 14601 0 1772
* 6 0
+ 14613 0
= 14614 1
mul0 193
law 14616
add0 14609
law 14618
subst 14615 14609 0 14617 14619
mp 14611 14612 14620
intro 14621
mp 14603 14608 14622
intro 14623
mp 14606 14607 14624
intro 14625
mp 14597 14598 14626
+ 643 5
= 14628 371
imp 14629 89
all 14630
imp 14631 89
imp 14632 89
imp 12026 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
mp 381 1772 1772
intro 14639
intro 14640
mp 383 1772 14641
intro 14642
dne 14643
+ 9233 5
= 14645 633
imp 14646 89
all 14647
imp 14648 89
imp 14649 89
imp 12113 14650
imp 14651 89
imp 14652 89
all 14653
imp 14654 89
= 6 371
imp 14656 89
= 7003 633
imp 14658 89
all 14659
imp 14660 89
+ 643 168
= 14662 371
imp 14663 89
all 14664
imp 14665 89
imp 14666 89
imp 14661 14667
imp 14668 89
spec 14653 6 1772
imp 1910 89
= 7008 5
imp 14672 89
all 14673
imp 14674 89
imp 14671 14675
imp 1834 14676
spec 210 6 1772
spec 14677 371 14678
mp 8355 14679 1772
mp 14657 14680 1772
mp 14661 1772 14681
+ 376 6
= 14683 168
spec 14664 1 1772
+ 640 168
= 14686 1
s 377
s 9218
= 14689 193
refl 14688
law 14691
subst 14690 377 17 1772 14692
addS 376 5
law 14694
subst 14687 14688 168 14693 14695
mp 14684 14685 14696
intro 14697
mp 14666 14682 14698
intro 14699
mp 14669 14670 14700
intro 14701
mp 14655 1772 14702
intro 14703
+ 643 0
= 14705 371
imp 14706 89
all 14707
imp 14708 89
imp 14709 89
imp 9964 14710
imp 14711 89
spec 14653 0 1772
spec 308 112 1772
mp 9964 1772 14714
* 371 193
+ 14716 0
= 14717 168
spec 14707 193 1772
+ 9660 0
= 14720 1
+ 376 371
= 9501 1
+ 64 1
+ 64 168
= 14724 14725
= 1 633
= 1 168
refl 6
law 14729
subst 14728 6 371 1772 14730
refl 371
law 14732
subst 14727 371 6 14731 14733
+ 58 6
refl 14735
law 14736
subst 14726 6 371 14734 14737
subst 14723 14683 168 14696 14738
mulS 371 1
law 14740
add0 14716
law 14742
subst 14721 14716 14722 14741 14743
subst 14721 14722 168 14739 14744
mp 14718 14719 14745
intro 14746
mp 14709 14715 14747
intro 14748
mp 14712 14713 14749
intro 14750
mp 14655 1772 14751
intro 14752
mp 14657 14704 14753
intro 14754
dne 14755
mp 14655 1772 14756
intro 14757
gen 14758
mp 380 14644 14759
intro 14760
dne 14761
intro 14762
mp 383 1772 9391
intro 14764
dne 14765
mp 375 14763 14766
mp 14638 1772 14767
intro 14768
gen 14769
mp 386 1772 14770
intro 14771
dne 14772
intro 14773
gen 14774
mp 14586 14627 14775
gen 14776
mp 389 14574 14777
intro 14778
= 8 371
imp 14780 89
all 14781
imp 14782 89
imp 14783 356
imp 317 14784
all 14785
imp 14786 360
imp 14787 89
imp 14788 89
imp 317 14789
imp 14790 89
imp 14791 89
all 14792
imp 14793 89
imp 368 14794
all 14795
imp 216 89
all 14797
imp 14798 89
imp 14799 356
imp 317 14800
all 14801
imp 14802 200
imp 14803 89
imp 14804 89
imp 317 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
ind 368
= 59 168
imp 14812 89
all 14813
imp 14814 89
imp 14799 14815
imp 317 14816
all 14817
imp 102 89
imp 14818 14819
imp 14820 89
imp 14821 89
imp 308 14822
imp 14823 89
spec 14808 193 1772
= 304 0
imp 14826 89
all 14827
imp 14828 89
spec 181 0 1772
imp 108 317
imp 313 14831
all 14832
spec 125 51 1772
spec 14833 1 14834
spec 14832 0 14835
mp 317 14836 1772
mp 14799 14837 1772
mp 14829 14830 14838
intro 14839
dne 14840
intro 14841
intro 14842
gen 14843
mp 14818 1772 14844
mp 102 14845 9008
intro 14846
mp 14821 14608 14847
intro 14848
mp 14824 14825 14849
intro 14850
mp 14810 14811 14851
= 8 633
imp 14853 89
all 14854
imp 14855 89
imp 14856 356
imp 317 14857
all 14858
imp 707 89
imp 14859 14860
imp 14861 89
imp 14862 89
imp 317 14863
imp 14864 89
imp 14865 89
all 14866
imp 14867 89
* 5 168
= 304 14869
imp 14870 89
all 14871
imp 14872 89
* 17 371
= 59 14874
imp 14875 89
all 14876
imp 14877 89
imp 14783 14878
imp 317 14879
all 14880
= 113 14869
imp 14882 89
all 14883
imp 14884 89
imp 14885 89
imp 14881 14886
imp 14887 89
imp 14888 89
imp 14873 14889
imp 14890 89
spec 14866 14148 1772
= 304 168
imp 14893 89
all 14894
imp 14895 89
spec 324 1 1772
spec 323 6 14897
mp 317 14898 1772
spec 308 5 1772
mp 14896 14899 14900
mp 14873 1772 14901
imp 14728 89
= 70 112
imp 14904 89
all 14905
imp 14906 89
= 70 148
imp 14908 89
all 14909
imp 14910 89
imp 14907 14911
spec 337 1 1772
spec 336 5 14913
spec 14912 168 14914
imp 436 488
imp 317 14916
spec 14917 1 1772
mp 317 14918 1772
spec 339 17 12236
spec 209 168 9757
mp 14783 14921 1772
mp 14903 14922 1772
mp 375 14920 14923
mp 352 14919 14924
mp 356 14915 14925
mp 14878 1772 14926
intro 14927
= 64 14869
spec 14876 5 1772
= 1364 14874
subst 5028 1 168 1772 5034
* 1 371
= 376 14933
spec 66 168 1772
spec 14934 5 14935
subst 14931 168 1 14932 14936
mp 14929 14930 14937
intro 14938
mp 14878 1772 14939
intro 14940
mp 14903 14928 14941
intro 14942
dne 14943
intro 14944
intro 14945
gen 14946
mp 14881 1772 14947
= 8 14869
imp 14949 89
all 14950
imp 14951 89
spec 8144 1 8145
spec 9910 14148 14953
mp 121 14954 1772
spec 347 1 1772
spec 346 6 14956
mp 14896 14957 14900
mp 14952 14955 14958
mp 14885 14948 14959
intro 14960
mp 14888 14902 14961
intro 14962
mp 14891 14892 14963
intro 14964
intro 14965
mp 121 1772 1772
intro 14967
intro 14968
mp 361 1772 14969
intro 14970
dne 14971
mp 121 14966 14972
intro 14973
mp 359 1772 1772
intro 14975
intro 14976
mp 361 1772 14977
intro 14978
dne 14979
mp 359 14974 14980
intro 14981
mp 362 1772 1772
intro 14983
intro 14984
mp 364 1772 14985
intro 14986
dne 14987
mp 362 14982 14988
intro 14989
mp 364 1772 8312
intro 14991
dne 14992
mp 317 14990 14993
intro 14994
mp 365 14995 1772
mp 14868 1772 14996
intro 14997
gen 14998
mp 367 1772 14999
intro 15000
dne 15001
intro 15002
gen 15003
mp 14796 14852 15004
gen 15005
mp 370 14779 15006
intro 15007
+ 10444 1
= 15009 69
imp 15010 89
all 15011
imp 15012 89
= 25 10444
imp 15014 89
all 15015
imp 15016 89
= 113 1941
imp 15018 89
all 15019
imp 15020 89
+ 1941 1
= 15022 5
imp 15023 89
all 15024
imp 15025 89
imp 15026 121
imp 15021 15027
spec 9911 10441 9912
spec 15028 59 15029
= 5 10441
spec 9764 10441 9765
= 1 10444
refl 10441
law 15034
subst 15033 10441 5 5036 15035
mp 15031 15032 15036
mp 15017 15030 15037
= 15022 148
imp 15039 89
all 15040
imp 15041 89
imp 317 15042
imp 12048 15043
= 147 1670
imp 15045 89
all 15046
imp 15047 89
imp 108 15048
imp 9956 15049
all 15050
spec 2124 5 2125
spec 15051 51 15052
spec 15044 1 15053
mp 8347 15054 8349
mp 317 15055 1772
mp 15013 15038 15056
intro 15057
gen 15058
gen 15059
mp 348 15008 15060
intro 15061
+ 1868 1
= 15063 1631
imp 15064 89
all 15065
imp 15066 89
= 5390 18
imp 15068 89
all 15069
imp 15070 89
imp 15071 1314
all 15072
spec 166 5 1772
spec 15073 1 15074
spec 164 51 15075
= 169 1631
imp 15077 89
all 15078
imp 15079 89
= 15063 168
imp 15081 89
all 15082
imp 15083 89
+ 1980 1
= 15085 371
imp 15086 89
all 15087
imp 15088 89
= 15085 5
imp 15090 89
all 15091
imp 15092 89
imp 1834 15093
imp 15089 15094
+ 5377 1
= 15096 17
imp 15097 89
all 15098
imp 15099 89
= 15096 5
imp 15101 89
all 15102
imp 15103 89
imp 108 15104
imp 15100 15105
all 15106
spec 125 1631 1772
spec 15107 6 15108
spec 15095 12964 15109
= 1631 6
imp 1915 15093
spec 110 1631 1772
spec 15112 6 15113
subst 14728 6 1875 1932 14730
subst 1915 1875 6 15115 1913
mp 15111 15114 15116
mp 15084 15110 15117
= 7 1631
imp 15119 89
all 15120
imp 15121 89
= 737 168
imp 15123 89
all 15124
imp 15125 89
imp 186 1834
imp 15126 15127
spec 6201 193 6202
spec 15128 12964 15129
mp 173 15130 1772
= 193 12964
imp 12963 186
spec 110 193 1772
spec 15133 12964 15134
subst 12967 12964 304 12966 12981
subst 12963 304 12964 15136 12983
mp 15132 15135 15137
mp 15122 15131 15138
mp 15080 15118 15139
mp 15067 15076 15140
intro 15141
gen 15142
gen 15143
mp 341 15062 15144
intro 15145
= 1413 421
imp 15147 89
all 15148
imp 15149 89
* 112 64
= 15151 69
spec 15148 64 1772
* 127 3498
= 15154 1
* 326 5
* 1670 17
= 15157 1364
refl 15156
law 15159
subst 15158 326 17 1772 15160
= 1 15157
spec 5261 5 5262
subst 15162 15156 15151 15163 15160
subst 15155 15156 69 15161 15164
mp 15152 15153 15165
intro 15166
mp 15150 1772 15167
intro 15168
gen 15169
mp 329 1772 15170
intro 15171
dne 15172
intro 15173
gen 15174
gen 15175
gen 15176
mp 338 15146 15177
intro 15178
+ 12521 1
= 15180 69
imp 15181 89
all 15182
imp 15183 89
= 304 12521
imp 15185 89
all 15186
imp 15187 89
= 15180 5
imp 15189 89
all 15190
imp 15191 89
imp 15192 317
imp 15188 15193
spec 14833 12521 14834
spec 15194 59 15195
= 51 12521
= 51 1
imp 15198 317
spec 110 51 1772
spec 15199 12521 15200
= 1 12521
refl 12521
law 15203
subst 15202 12521 51 12536 15204
mp 15197 15201 15205
mp 15188 15196 15206
= 15180 148
imp 15208 89
all 15209
imp 15210 89
imp 317 15211
imp 565 15212
= 9975 1670
imp 15214 89
all 15215
imp 15216 89
imp 108 15217
imp 432 15218
all 15219
spec 9990 5 9991
spec 15220 51 15221
spec 15213 1 15222
mp 313 15223 1772
mp 317 15224 1772
mp 15184 15207 15225
intro 15226
intro 15227
gen 15228
gen 15229
mp 325 15179 15230
intro 15231
imp 97 308
spec 175 0 1772
spec 15233 1 15234
mp 97 15235 12008
gen 15236
mp 309 15232 15237
intro 15238
= 51 240
imp 15240 89
all 15241
imp 15242 89
imp 15243 89
imp 238 15244
imp 15245 89
= 51 259
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
imp 257 15251
imp 15252 89
= 1845 273
imp 15254 89
all 15255
imp 15256 89
+ 278 1843
= 51 15258
imp 15259 89
all 15260
imp 15261 89
imp 15262 89
imp 15257 15263
imp 15264 89
imp 15253 15265
imp 251 15266
all 15267
all 15268
imp 15246 89
imp 15269 15270
imp 15271 89
imp 15272 89
imp 15246 15273
imp 15274 89
imp 15275 89
all 15276
imp 15277 89
spec 300 51 1772
s 12521
= 232 15280
imp 15281 89
all 15282
imp 15283 89
* 1 15280
+ 15285 51
= 51 15286
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
imp 15284 15291
imp 15292 89
* 168 51
s 15294
= 7 15295
imp 15296 89
all 15297
imp 15298 89
* 1 15295
+ 15300 5
= 51 15301
imp 15302 89
all 15303
imp 15304 89
imp 15305 89
imp 15299 15306
imp 15307 89
s 1871
+ 15309 1
* 271 51
s 15311
= 15310 15312
imp 15313 89
all 15314
imp 15315 89
* 1 15312
+ 15317 1871
= 51 15318
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
imp 15316 15323
imp 15324 89
imp 15308 15325
imp 251 15326
all 15327
all 15328
imp 15293 89
imp 15329 15330
imp 15331 89
imp 15332 89
imp 15293 15333
imp 15334 89
spec 15276 51 1772
+ 231 0
= 15337 15280
spec 15282 0 1772
= 15337 1
+ 51 51
= 1 15280
= 15280 1
= 1 15341
= 15341 1
+ 51 0
s 15346
= 15347 193
add0 51
law 15349
refl 15347
law 15351
subst 15348 15346 51 15350 15352
addS 51 0
law 15354
subst 15345 15347 231 15353 15355
refl 15341
law 15357
subst 15344 15341 231 15356 15358
= 15280 193
refl 15280
law 15361
subst 15360 12521 51 12536 15362
subst 15343 231 15341 15359 15363
subst 15342 15280 15341 15364 15362
+ 15341 0
add0 15341
law 15367
= 15337 12969
refl 15337
law 15370
subst 15369 231 15341 15359 15371
subst 15340 15366 15341 15368 15372
subst 15340 15341 15280 15365 15373
mp 15338 15339 15374
intro 15375
mp 15284 1772 15376
* 0 15280
+ 15378 51
= 51 15379
spec 15288 0 1772
= 1 15379
= 15379 1
+ 0 51
spec 3 51 1772
= 15379 12964
= 15378 1
* 0 15341
spec 49 15341 1772
= 15378 48
refl 15378
law 15391
subst 15390 15280 15341 15364 15392
subst 15387 15388 0 15389 15393
refl 15379
law 15395
subst 15386 15378 0 15394 15396
subst 15383 15384 51 15385 15397
subst 15382 15379 51 15398 15396
mp 15380 15381 15399
intro 15400
mp 15290 15377 15401
intro 15402
mp 15293 1772 15403
mp 15329 1772 8411
mp 15293 15405 15403
intro 15406
mp 15332 15404 15407
intro 15408
mp 15335 15336 15409
intro 15410
mp 15278 15279 15411
intro 15412
gen 15413
mp 303 15239 15414
intro 15415
imp 117 89
= 221 220
= 220 4379
= 17 112
imp 15419 15420
imp 2094 15421
= 4379 221
imp 15423 1595
imp 1314 15424
all 15425
spec 226 5 1772
spec 15426 17 15427
spec 15422 1 15428
imp 14860 436
spec 206 17 1772
spec 15430 5 15431
mp 15417 15432 1772
mp 447 15429 15433
* 112 6
= 1 15435
refl 220
law 15437
subst 15436 220 221 1772 15438
mp 15418 15434 15439
subst 3033 5 17 15440 3116
mp 37 1772 15441
intro 15442
= 4379 220
imp 15444 5875
imp 132 15445
* 127 193
= 15447 221
imp 15448 2293
imp 2989 15449
all 15450
spec 226 17 1772
spec 15451 5 15452
spec 15446 1 15453
mp 117 15454 1772
mp 222 15455 1772
mp 37 1772 15456
intro 15457
mp 15417 15443 15458
intro 15459
dne 15460
intro 15461
gen 15462
gen 15463
gen 15464
mp 230 15416 15465
intro 15466
= 14148 0
= 127 128
= 1 10613
refl 5068
law 15471
subst 15470 5068 112 11404 15472
subst 15469 0 1 14470 15473
subst 2590 113 17 1772 15474
intro 15475
= 14724 0
= 11078 0
imp 15478 191
spec 218 64 1772
spec 15479 1 15480
+ 3498 5
= 15482 1
= 1 14869
mulS 1 5
law 15485
refl 14148
law 15487
subst 15484 14148 14724 15486 15488
subst 15483 14148 0 1772 15489
mp 15477 15481 15490
mp 191 15476 15491
intro 15492
+ 15435 14148
+ 15435 0
= 15494 15495
+ 1 14869
= 15497 12969
= 14869 0
imp 15498 15499
+ 1 14874
= 15501 13
= 14874 5
imp 15502 15503
all 15504
spec 46 14148 1772
spec 15505 0 15506
spec 15500 15435 15507
* 127 168
+ 15509 14869
= 15510 1
* 113 6
* 5389 168
= 15513 1
* 17 6
* 112 168
= 15516 1
+ 15509 0
= 1 15518
add0 15435
law 15520
refl 15495
law 15522
subst 15519 15495 15435 15521 15523
= 1 15509
refl 15435
law 15526
subst 15525 15435 15515 1772 15527
subst 15517 15435 15495 15524 15528
* 1 168
= 15513 15530
refl 15512
law 15532
subst 15531 113 17 1772 15533
subst 15514 15515 15495 15529 15534
+ 64 1872
+ 1 15536
= 1 15513
* 5338 1875
+ 5 127
* 15540 1877
= 15541 1
+ 1 64
+ 15543 1872
+ 13205 1
+ 5 11078
= 15545 15546
spec 22 64 10390
spec 15547 1872 15548
* 1 1875
+ 15550 1938
* 5 1877
+ 15552 1939
= 15553 1
+ 15543 1938
+ 13205 1939
= 15556 15545
refl 15555
law 15558
subst 15557 1938 1872 1973 15559
+ 1 1939
= 15553 15561
= 15552 1
+ 52 64
+ 10441 3498
+ 1 3498
= 15565 15566
refl 15564
law 15568
subst 15567 52 1 10502 15569
spec 10509 5 10510
subst 15563 15564 15543 15570 15571
refl 15551
law 15573
subst 15562 15550 15543 15572 15574
subst 15554 15555 15544 15560 15575
* 15540 1
+ 59 1413
= 15577 15578
spec 79 112 10520
spec 15579 1875 15580
subst 15542 15551 15544 15576 15581
subst 15542 15544 15537 15549 15582
* 5338 6
* 15540 168
= 15585 15577
refl 15584
law 15587
subst 15586 6 1875 1932 15588
spec 1882 1 1883
subst 15531 113 5338 15590 15533
subst 15514 15584 15539 15589 15591
subst 15514 15539 15537 15583 15592
subst 15538 15512 15537 15593 15533
+ 1872 15543
+ 1888 127
+ 15596 13205
= 15597 1
+ 64 112
+ 1 15599
+ 1871 15600
+ 3498 127
+ 5 15602
+ 1888 15603
= 15604 1
+ 1871 15599
+ 1 15606
+ 1888 15602
+ 5 15608
= 15609 8
+ 1888 11078
+ 3498 12387
= 15611 15612
spec 13376 64 13377
spec 15613 112 15614
refl 15607
law 15616
subst 15610 15606 15536 15615 15617
spec 13376 1 13377
spec 12389 15599 15619
subst 15605 15607 15537 15618 15620
+ 112 15543
+ 1871 15622
+ 127 13205
+ 1888 15624
= 15625 12387
= 15624 1
+ 112 64
+ 1 15628
+ 127 3498
+ 5 15630
= 15631 8
spec 1882 64 1883
refl 15629
law 15634
subst 15632 15628 15599 15633 15635
spec 5372 64 10847
subst 15627 15629 15600 15636 15637
refl 15623
law 15639
subst 15626 15622 15600 15638 15640
+ 15596 1
+ 1888 128
= 15642 15643
+ 869 5
+ 15645 1
= 15646 13372
all 15647
spec 23 1871 1772
spec 15648 112 15649
spec 15644 15543 15650
subst 15598 15623 15601 15641 15651
subst 15598 15601 15537 15621 15652
+ 1872 14148
+ 15596 14869
= 15655 15642
= 14869 1
= 14869 59
subst 15658 6 1875 1932 15488
subst 15657 15550 15543 15572 15659
refl 15654
law 15661
subst 15656 14148 15543 15660 15662
= 15510 15497
= 15509 1
= 15509 1413
subst 15666 6 1875 1932 15527
subst 15665 1938 1872 1973 15667
refl 15494
law 15669
subst 15664 15435 1872 15668 15670
subst 15511 15654 15595 15663 15671
subst 15511 15595 15537 15653 15672
subst 15511 15537 15512 15594 15673
subst 15511 15512 15495 15535 15674
mp 15496 15508 15675
mp 15468 15493 15676
mp 5875 1772 15677
intro 15678
gen 15679
mp 116 1772 15680
intro 15681
dne 15682
intro 15683
intro 15684
gen 15685
gen 15686
gen 15687
mp 227 15467 15688
intro 15689
+ 5 193
= 15691 0
= 193 0
imp 15692 15693
imp 217 15694
all 15695
= 12969 0
imp 15697 1453
ind 217
mp 15698 15699 2524
= 9 0
nz 8
law 15702
s 18
= 15704 1
+ 17 6
= 1 15706
addS 5 1
law 15708
refl 15691
law 15710
subst 15707 15691 9 15709 15711
subst 15705 15691 0 1772 15712
mp 15701 15703 15713
intro 15714
dne 15715
intro 15716
intro 15717
gen 15718
mp 15696 15700 15719
gen 15720
mp 219 15690 15721
intro 15722
spec 6201 1 6202
spec 1838 5 15724
spec 7287 1 7288
mp 108 15726 1772
mp 187 15727 1772
mp 186 15725 15728
mp 204 15729 1772
mp 8392 8393 15730
intro 15731
dne 15732
intro 15733
intro 15734
gen 15735
gen 15736
mp 215 15723 15737
intro 15738
mp 192 14463 1772
= 634 112
imp 15741 89
all 15742
imp 15743 89
spec 15742 1 1772
+ 633 5
= 15746 1
= 1 133
refl 135
law 15749
subst 15748 135 17 1772 15750
subst 5878 17 135 15751 5886
= 15746 128
+ 51 5338
+ 112 193
+ 127 6
= 1 15756
= 15756 1
+ 127 1875
= 15759 1
+ 51 5389
= 15761 304
refl 5368
law 15763
subst 15762 113 5338 15590 15764
+ 127 304
+ 51 128
= 15766 15767
spec 10839 51 10840
spec 15768 1 15769
subst 15760 5368 15754 15765 15770
= 15756 128
refl 15755
law 15773
subst 15772 193 304 12983 15774
subst 15758 5367 15754 15771 15775
subst 15757 15755 15754 15776 15774
+ 5312 1
+ 5365 5
= 15779 1
+ 5365 1
= 15781 15767
spec 12402 112 12403
spec 15782 1 15783
subst 15780 5368 15754 15765 15784
= 15746 13
refl 737
law 15787
subst 15786 371 5312 11414 15788
subst 15747 15778 15754 15785 15789
subst 15747 15754 15755 15777 15790
subst 15753 193 5 13702 15791
subst 15747 135 17 15752 15792
mp 1619 15745 15793
intro 15794
mp 15744 1772 15795
intro 15796
gen 15797
mp 196 15740 15798
intro 15799
dne 15800
mp 1622 1772 15801
intro 15802
= 112 113
subst 15804 0 1 14470 5074
subst 6484 25 5 1772 15805
mp 37 1772 15806
intro 15807
dne 15808
mp 1622 1772 15809
intro 15810
mp 192 15803 15811
intro 15812
dne 15813
mp 1622 1772 15814
intro 15815
gen 15816
mp 107 1772 15817
intro 15818
dne 15819
intro 15820
intro 15821
gen 15822
gen 15823
mp 211 15739 15824
intro 15825
imp 186 89
= 8 168
imp 15828 89
all 15829
imp 15830 89
imp 15827 15831
all 15832
imp 206 15833
all 15834
imp 97 89
imp 15836 14799
all 15837
ind 206
mp 97 1772 12008
intro 15840
dne 15841
intro 15842
gen 15843
mp 15838 15839 15844
= 25 371
imp 15846 89
all 15847
imp 15848 89
spec 175 1 1772
spec 174 17 15850
spec 15430 1 1772
= 634 6
imp 15853 89
all 15854
imp 15855 89
imp 707 15856
spec 175 17 1772
spec 15857 1 15858
mp 121 15859 1772
subst 6198 193 5 13702 15860
mp 1622 1772 15861
intro 15862
mp 360 15852 15863
mp 352 15851 15864
subst 14856 193 5 13702 15865
mp 15849 1772 15866
intro 15867
gen 15868
mp 196 15740 15869
intro 15870
dne 15871
mp 15831 1772 15872
intro 15873
spec 97 6 1772
subst 14783 0 1 14470 15875
mp 15831 1772 15876
intro 15877
mp 192 15874 15878
intro 15879
dne 15880
intro 15881
gen 15882
intro 15883
gen 15884
mp 15835 15845 15885
mp 207 15826 15886
intro 15887
imp 15693 89
= 6 193
imp 15890 89
all 15891
imp 15892 89
imp 15889 15893
imp 198 15894
all 15895
= 0 193
imp 15897 89
all 15898
imp 15899 89
imp 1466 15900
ind 198
dne 3282
intro 15903
mp 15901 15902 15904
= 193 193
spec 15891 1 1772
refl 193
law 15908
mp 15906 15907 15909
intro 15910
intro 15911
intro 15912
gen 15913
mp 15896 15905 15914
mp 199 15888 15915
intro 15916
mp 186 15725 1772
spec 110 1 1772
spec 109 5 15919
subst 3033 5 1 1772 3116
mp 5028 15920 15921
mp 204 15918 15922
mp 8392 8393 15923
intro 15924
intro 15925
gen 15926
gen 15927
mp 190 15917 15928
intro 15929
nz 1
law 15931
= 15691 1916
+ 1 6
= 15934 12969
= 6 0
imp 15935 15936
+ 1 168
= 15938 13
= 168 5
imp 15939 15940
all 15941
spec 46 193 1772
spec 15942 0 15943
spec 15937 5 15944
= 15706 1
= 1 1918
refl 1916
law 15948
subst 15947 1916 5 1922 15949
subst 12939 5 1916 15950 1772
+ 17 1875
= 15952 1
+ 17 304
= 15954 12948
spec 10683 51 10684
spec 15955 1 15956
subst 15953 11868 12936 12946 15957
= 15706 25
subst 15959 193 304 12983 15711
subst 15946 11867 12936 15958 15960
subst 15946 12936 7 12958 15961
subst 15946 7 1916 15951 15962
mp 15933 15945 15963
mp 15693 15932 15964
mp 89 1772 15965
intro 15966
gen 15967
mp 179 1772 15968
intro 15969
dne 15970
intro 15971
gen 15972
mp 182 15930 15973
intro 15974
spec 15124 1 1772
+ 371 5
= 15977 193
= 1 135
refl 25
law 15980
subst 15979 25 5 1772 15981
subst 3033 5 25 15982 3116
= 15977 1
+ 51 42
s 25
s 135
= 1 15987
= 15987 1
+ 42 51
+ 5 112
+ 15991 51
= 15992 1
+ 1 1877
spec 11869 17 11871
+ 1 1868
+ 5 1980
= 15997 8
refl 15996
law 15999
subst 15998 1868 1877 5341 16000
+ 15991 1
= 16002 10681
spec 22 17 10390
spec 16003 51 16004
subst 15993 15996 15994 16001 16005
subst 15993 15994 15985 15995 16006
s 42
= 1 15992
+ 42 0
s 16010
+ 15991 0
s 16012
= 16013 193
add0 42
law 16015
refl 16011
law 16017
subst 16014 16010 42 16016 16018
addS 42 0
law 16020
subst 15993 16011 16008 16019 16021
refl 15990
law 16023
subst 16009 15990 16008 16022 16024
= 15987 193
spec 5339 1 5340
refl 15986
law 16028
subst 16026 25 42 16027 16029
subst 15989 16008 15990 16025 16030
subst 15989 15990 15985 16007 16031
subst 15988 15986 15985 16032 16029
+ 5312 5
= 16034 1
+ 51 135
= 16036 304
refl 12948
law 16038
subst 16037 25 42 16027 16039
= 15778 5368
spec 12402 17 12403
spec 16041 1 16042
subst 16035 12948 15985 16040 16043
= 15977 13
refl 169
law 16046
subst 16045 168 1877 5355 16047
subst 15984 12947 15985 16044 16048
subst 15984 15985 15986 16033 16049
subst 15978 25 5 15983 16050
mp 170 15976 16051
intro 16052
mp 15126 1772 16053
intro 16054
gen 16055
mp 107 1772 16056
intro 16057
dne 16058
intro 16059
gen 16060
gen 16061
mp 176 15975 16062
intro 16063
spec 130 1 1772
+ 113 5
= 16066 18
= 5390 113
= 5389 112
imp 16068 16069
= 7843 8
= 7842 5
imp 16071 16072
all 16073
spec 40 113 1772
spec 16074 17 16075
spec 16070 5 16076
+ 5389 17
= 16078 1
+ 1 15991
+ 133 5
= 1 16081
= 16081 1
+ 5306 5
= 16084 1
+ 5 5338
spec 32 112 10699
+ 17 5389
= 16088 25
refl 10681
law 16090
subst 16089 113 5338 15590 16091
+ 5306 1
+ 17 128
= 16093 16094
spec 10348 112 10349
spec 16095 1 16096
subst 16085 10681 16086 16092 16097
subst 16085 16086 16080 16087 16098
= 16081 13
spec 1882 5 1883
refl 159
law 16102
subst 16100 135 15991 16101 16103
subst 16083 16002 16080 16099 16104
subst 16082 159 16080 16105 16103
+ 5338 5
+ 15540 17
= 16108 1
+ 1 135
+ 5 133
= 16111 8
refl 16110
law 16113
subst 16112 135 15991 16101 16114
+ 15540 1
= 16116 5371
spec 22 112 10390
spec 16117 5 16118
subst 16109 16110 16080 16115 16119
= 16078 42
refl 16066
law 16122
subst 16121 113 5338 15590 16123
subst 16079 16107 16080 16120 16124
subst 16079 16080 159 16106 16125
subst 16079 159 18 1772 16126
mp 16067 16077 16127
mp 114 16065 16128
intro 16129
mp 132 1772 16130
intro 16131
gen 16132
mp 162 1772 16133
intro 16134
dne 16135
intro 16136
gen 16137
gen 16138
gen 16139
mp 167 16064 16140
intro 16141
+ 1123 1
= 16143 146
imp 16144 89
all 16145
imp 16146 89
+ 5166 1
= 16148 1123
imp 16149 89
all 16150
imp 16151 89
+ 1871 1413
+ 1123 16153
= 16154 146
spec 16150 16153 1772
+ 1888 64
+ 5166 16157
= 16158 1043
= 1 10236
refl 547
law 16161
subst 16160 547 127 1772 16162
subst 9187 127 547 16163 9189
* 10236 5
+ 1888 16165
+ 5166 16166
* 10236 1
= 16167 16168
= 1 5389
refl 113
law 16171
subst 16170 113 17 1772 16172
subst 5878 17 113 16173 5886
= 16167 1
+ 1871 869
+ 4399 16176
+ 64 16177
* 547 113
* 10236 5389
= 1 16180
= 16180 1
+ 5 267
* 16183 5338
+ 17 584
* 16185 15540
= 16186 1
+ 64 1871
+ 4399 869
+ 16188 16189
+ 3498 1888
+ 922 6733
+ 16191 16192
= 16193 1
+ 1871 16189
+ 64 16195
+ 1888 16192
+ 3498 16197
= 16198 11078
+ 1888 10318
+ 922 12387
= 16200 16201
spec 13376 4399 13377
spec 16202 869 16203
refl 16196
law 16205
subst 16199 16195 16177 16204 16206
+ 16191 1
= 16208 15612
spec 11188 1871 11189
spec 16209 16189 16210
subst 16194 16196 16178 16207 16211
* 5 5338
* 267 5338
+ 16213 16214
* 17 15540
* 584 15540
+ 16216 16217
= 16218 1
+ 16188 16214
+ 16191 16217
= 16221 16208
= 16217 1
+ 1268 1123
+ 6609 5166
= 16225 1
+ 4399 1123
+ 922 5166
= 16228 10318
spec 10908 112 10909
refl 16227
law 16231
subst 16229 1123 869 16230 16232
+ 1 5166
= 16225 16234
refl 16224
law 16236
subst 16235 1268 4399 10910 16237
subst 16226 16227 16189 16233 16238
* 584 8
+ 6609 1539
= 16240 16241
* 591 8
* 591 5
+ 16244 1747
= 16243 16245
all 16246
spec 74 267 1772
spec 16247 1 16248
spec 16242 112 16249
subst 16223 16224 16189 16239 16250
refl 16220
law 16252
subst 16222 16214 16189 16251 16253
+ 1 16217
= 16218 16255
= 16216 1
+ 59 1871
+ 69 1888
= 16259 1890
refl 16258
law 16261
subst 16260 59 64 12447 16262
spec 10458 1 10459
spec 72 112 16264
subst 16257 16258 16188 16263 16265
refl 16215
law 16267
subst 16256 16213 16188 16266 16268
subst 16219 16220 16190 16254 16269
* 16185 1
+ 70 1539
= 16271 16272
* 135 1
+ 326 59
= 16274 16275
all 16276
spec 80 5 1772
spec 16277 267 16278
spec 16273 5338 16279
subst 16187 16215 16190 16270 16280
subst 16187 16190 16178 16212 16281
* 16183 113
* 16185 5389
= 16284 16271
refl 16283
law 16286
subst 16285 113 5338 15590 16287
* 1 5389
= 16180 16289
spec 10550 5 10551
refl 16179
law 16292
subst 16290 547 16183 16291 16293
subst 16182 16283 16184 16288 16294
subst 16182 16184 16178 16282 16295
subst 16181 16179 16178 16296 16293
+ 4399 1871
+ 64 16298
+ 869 16299
+ 922 1888
+ 3498 16301
+ 6733 16302
= 16303 1
+ 869 16298
+ 64 16305
+ 6733 16301
+ 3498 16307
= 16308 11078
= 16307 1
+ 869 1871
+ 4399 16311
+ 6733 1888
+ 922 16313
= 16314 10318
+ 6733 1
+ 1 6733
= 16316 16317
spec 15 869 1772
spec 16318 1871 16319
refl 16312
law 16321
subst 16315 16311 16176 16320 16322
+ 6733 10318
+ 922 16316
= 16324 16325
+ 6760 8
+ 6760 1
+ 5 16328
= 16327 16329
all 16330
spec 34 869 1772
spec 16331 4399 16332
spec 16326 1871 16333
subst 16310 16312 16177 16323 16334
refl 16306
law 16336
subst 16309 16305 16177 16335 16337
+ 6733 11078
+ 3498 16316
= 16339 16340
spec 16331 64 16332
spec 16341 16298 16342
subst 16304 16306 16178 16338 16343
* 547 1
+ 1871 16345
+ 869 16346
+ 6733 16166
= 16348 16316
= 16166 1
+ 64 4399
+ 1871 16351
+ 3498 922
+ 1888 16353
= 16354 1
+ 1871 4399
+ 64 16356
+ 1888 922
+ 3498 16358
= 16359 11078
spec 13227 4399 13228
refl 16357
law 16362
subst 16360 16356 16298 16361 16363
spec 15613 4399 15614
subst 16355 16357 16299 16364 16365
= 16166 12387
= 16165 1
* 16183 1
* 16185 5
= 16370 1
+ 59 1268
+ 69 6609
= 16373 1
+ 64 1268
+ 3498 6609
= 16376 11078
refl 16375
law 16378
subst 16377 1268 4399 10910 16379
= 16373 10914
refl 16372
law 16382
subst 16381 59 64 12447 16383
subst 16374 16375 16351 16380 16384
spec 16273 1 16279
subst 16371 16372 16351 16385 16386
= 16165 64
refl 16345
law 16389
subst 16388 547 16183 16291 16390
subst 16368 16369 16351 16387 16391
refl 16346
law 16393
subst 16367 16345 16351 16392 16394
subst 16350 16352 16299 16366 16395
refl 16347
law 16397
subst 16349 16346 16299 16396 16398
+ 1 16166
= 16167 16400
+ 1123 16346
refl 16402
law 16403
subst 16401 1123 869 16230 16404
subst 16175 16347 16300 16399 16405
subst 16175 16300 16178 16344 16406
subst 16175 16178 16179 16297 16407
subst 16169 113 17 16174 16408
subst 16159 547 127 16164 16409
mp 16155 16156 16410
intro 16411
mp 16152 1772 16412
intro 16413
gen 16414
mp 116 1772 16415
intro 16416
dne 16417
mp 16147 1772 16418
intro 16419
gen 16420
mp 131 1772 16421
intro 16422
dne 16423
intro 16424
intro 16425
gen 16426
gen 16427
gen 16428
gen 16429
mp 158 16142 16430
intro 16431
+ 5303 1
= 16433 133
imp 16434 89
all 16435
imp 16436 89
+ 1126 1
= 16438 5303
imp 16439 89
all 16440
imp 16441 89
+ 5303 8
= 16443 133
spec 16440 8 1772
+ 1126 18
= 16446 5338
+ 10236 1
= 16446 16448
= 16446 1
+ 5 5362
+ 1 16451
+ 547 113
+ 10236 5389
= 1 16454
= 16454 1
+ 16183 5338
+ 16185 15540
= 16458 1
+ 1 5362
+ 5 16460
spec 32 5362 10699
+ 267 5338
+ 5 16463
+ 584 15540
+ 17 16465
= 16466 25
= 16465 1
+ 1 5303
+ 5 1126
= 16470 8
spec 10550 112 10551
refl 16469
law 16473
subst 16471 5303 5362 16472 16474
+ 591 8
+ 5 1701
= 16476 16477
all 16478
spec 34 267 1772
spec 16479 1 16480
spec 5330 112 16481
subst 16468 16469 16460 16475 16482
refl 16464
law 16484
subst 16467 16463 16460 16483 16485
+ 16185 1
+ 17 1488
= 16487 16488
spec 10348 267 10349
spec 16489 5338 16490
subst 16459 16464 16461 16486 16491
subst 16459 16461 16452 16462 16492
+ 16183 113
+ 16185 5389
= 16495 16487
refl 16494
law 16497
subst 16496 113 5338 15590 16498
+ 1 5389
= 16454 16500
refl 16453
law 16502
subst 16501 547 16183 16291 16503
subst 16456 16494 16457 16499 16504
subst 16456 16457 16452 16493 16505
subst 16455 16453 16452 16506 16503
+ 5362 13
+ 127 584
+ 16509 10399
= 16510 1
+ 1 16183
+ 112 16512
+ 5 16185
+ 127 16514
= 16515 1
+ 112 16183
+ 1 16517
+ 127 16185
+ 5 16519
= 16520 8
+ 127 25
= 16522 16094
spec 10839 5 10840
spec 16523 267 16524
refl 16518
law 16526
subst 16521 16517 16451 16525 16527
spec 5372 16183 10847
subst 16516 16518 16452 16528 16529
+ 267 13
+ 112 16531
+ 584 10399
+ 127 16533
= 16534 128
= 16533 1
+ 1 547
+ 5 10236
= 16538 8
refl 16537
law 16540
subst 16539 547 16183 16291 16541
spec 5330 5 16481
subst 16536 16537 16512 16542 16543
refl 16532
law 16545
subst 16535 16531 16512 16544 16546
+ 16509 1
+ 127 1488
= 16548 16549
+ 547 1
= 16551 10836
all 16552
spec 23 112 1772
spec 16553 267 16554
spec 16550 13 16555
subst 16511 16532 16513 16547 16556
subst 16511 16513 16452 16530 16557
+ 5362 8
+ 16509 18
= 16560 16548
refl 16559
law 16562
subst 16561 8 13 10641 16563
+ 1 18
= 16446 16565
refl 16443
law 16567
subst 16566 5303 5362 16472 16568
subst 16450 16559 16508 16564 16569
subst 16450 16508 16452 16558 16570
subst 16450 16452 16453 16507 16571
subst 16449 113 17 16174 16572
subst 16447 547 127 16164 16573
mp 16444 16445 16574
intro 16575
mp 16442 1772 16576
intro 16577
gen 16578
mp 116 1772 16579
intro 16580
dne 16581
mp 16437 1772 16582
intro 16583
gen 16584
mp 131 1772 16585
intro 16586
dne 16587
intro 16588
intro 16589
gen 16590
gen 16591
gen 16592
gen 16593
mp 145 16432 16594
intro 16595
= 5370 17
spec 2113 8 1772
+ 267 18
= 16599 1
= 16599 13
= 1 7842
subst 16602 5389 112 1772 7964
refl 112
law 16604
subst 12191 112 5389 16603 16605
+ 1 15540
+ 7842 5
= 1 16608
= 16608 1
+ 8148 5
= 16611 1
+ 5 1881
spec 32 127 10699
+ 17 547
= 16615 25
spec 5319 1 5320
refl 5371
law 16618
subst 16616 128 1881 16617 16619
+ 8148 1
+ 17 1329
= 16621 16622
spec 10348 127 10349
spec 16623 1 16624
subst 16612 5371 16613 16620 16625
subst 16612 16613 16607 16614 16626
= 16608 13
spec 5319 5 5320
refl 5390
law 16630
subst 16628 5389 15540 16629 16631
subst 16610 16116 16607 16627 16632
subst 16609 5390 16607 16633 16631
+ 127 13
+ 267 10399
= 16636 1
+ 5 7842
= 16638 8
refl 16500
law 16640
subst 16639 5389 15540 16629 16641
spec 5331 1 5332
spec 10838 5 16643
subst 16637 16500 16607 16642 16644
= 16599 1329
refl 5370
law 16647
subst 16646 8 13 10641 16648
subst 16600 16635 16607 16645 16649
subst 16600 16607 5390 16634 16650
subst 16601 5389 112 16606 16651
subst 16600 113 17 16174 16652
mp 16597 16598 16653
intro 16654
mp 2115 1772 16655
intro 16656
gen 16657
mp 116 1772 16658
intro 16659
dne 16660
mp 1314 1772 16661
intro 16662
gen 16663
mp 116 1772 16664
intro 16665
dne 16666
intro 16667
intro 16668
gen 16669
gen 16670
gen 16671
mp 126 16596 16672
intro 16673
= 1916 1
spec 106 0 1772
= 1918 1
subst 16677 5 1 1772 1922
mp 16675 16676 16678
intro 16679
intro 16680
gen 16681
gen 16682
mp 111 16674 16683
intro 16684
= 12964 193
spec 100 51 1772
= 1 6
subst 16688 193 304 12983 15909
subst 12968 304 193 16689 12966
mp 16686 16687 16690
intro 16691
gen 16692
mp 103 16685 16693
intro 16694
spec 95 1 1772
spec 3 1 1772
mp 3 16696 16697
intro 16698
gen 16699
mp 98 16695 16700
intro 16701
= 12969 1
spec 90 0 1772
mp 16703 16704 12973
intro 16705
gen 16706
mp 93 16702 16707
intro 16708
* 69 193
* 17 221
= 16710 16711
imp 84 16712
all 16713
* 59 0
* 1 0
* 5 16716
= 16715 16717
ind 84
* 69 0
= 16720 1
* 5 0
* 17 0
= 16723 70
= 1 16722
mul0 1
law 16726
refl 16716
law 16728
subst 16725 16716 0 16727 16729
refl 16722
law 16731
subst 16724 0 16716 16730 16732
= 1 16723
mul0 5
law 16735
subst 16734 16722 0 16736 16732
subst 14464 16722 16717 16733 16737
mul0 59
law 16739
subst 16721 0 16717 16738 16740
mp 16718 16719 16741
* 421 6
= 16743 1
+ 82 69
* 421 5
+ 16746 421
= 16747 1
+ 83 69
+ 13624 421
= 16750 1
+ 59 5
* 17 16752
+ 69 17
* 112 16754
= 16755 326
= 1 15515
mulS 5 1
law 16758
refl 221
law 16760
subst 16757 221 16752 16759 16761
refl 16753
law 16763
subst 16756 16752 221 16762 16764
= 1 16755
* 112 2058
+ 13624 326
= 16767 16768
spec 11253 59 11254
spec 16769 5 16770
subst 16766 16753 16749 16771 16764
subst 16751 16753 16711 16765 16772
= 16747 12746
refl 16745
law 16775
subst 16774 82 83 1772 16776
subst 16748 16749 16711 16773 16777
mulS 69 1
law 16779
subst 16744 16745 16711 16778 16780
intro 16781
gen 16782
mp 16714 16742 16783
gen 16784
gen 16785
mp 87 16709 16786
intro 16787
+ 112 17
* 16789 5
= 16790 1
* 1 18
* 5 16789
= 16793 1
+ 1364 64
+ 1871 3498
= 16796 1
+ 70 64
+ 148 3498
+ 148 1
= 16799 16800
spec 66 1 1772
spec 65 5 16802
refl 16798
law 16804
subst 16801 64 59 16803 16805
= 16796 15566
spec 65 17 16802
refl 16795
law 16809
subst 16807 1364 70 16808 16810
subst 16797 16798 77 16806 16811
* 5 113
+ 1871 59
= 16813 16814
spec 73 17 10494
spec 16815 5 16816
subst 16794 16795 77 16812 16817
* 16789 1
* 1 16789
= 16819 16820
spec 66 18 1772
spec 16821 1 16822
subst 16791 16792 77 16818 16823
gen 16824
gen 16825
gen 16826
mp 81 16788 16827
intro 16828
* 17 15691
+ 69 220
= 16830 16831
imp 72 16832
all 16833
* 5 12969
+ 59 16722
= 16835 16836
ind 72
* 17 1916
= 16839 1
= 69 1
+ 59 0
+ 69 0
= 16843 2058
refl 16842
law 16845
subst 16844 0 16722 16737 16846
= 1 16843
add0 59
law 16849
subst 16848 16842 59 16850 16846
subst 16841 16842 16836 16847 16851
= 16839 70
refl 16835
law 16854
subst 16853 12969 1 12973 16855
subst 16840 59 16836 16852 16856
mp 16837 16838 16857
* 112 15706
= 16859 1
* 17 9
* 112 15704
= 16862 1
+ 68 17
* 112 18
+ 16865 112
= 16866 1
+ 71 17
+ 421 148
+ 16869 112
= 16870 1
+ 70 17
+ 69 16872
+ 148 112
+ 421 16874
= 16875 2069
mulS 17 1
law 16877
subst 15436 220 16872 16878 15438
refl 16873
law 16880
subst 16876 16872 220 16879 16881
+ 16869 1
+ 421 16800
= 16883 16884
+ 4394 5
+ 16886 1
+ 4394 8
= 16887 16888
all 16889
spec 23 69 1772
spec 16890 70 16891
spec 16885 17 16892
subst 16871 16873 16831 16882 16893
= 16866 5338
refl 16864
law 16896
subst 16895 68 71 1772 16897
subst 16867 16868 16831 16894 16898
mulS 17 8
law 16900
subst 16863 16864 16831 16899 16901
= 16859 326
refl 16830
law 16904
subst 16903 15691 9 15709 16905
subst 16860 16861 16831 16902 16906
intro 16907
gen 16908
mp 16834 16858 16909
gen 16910
gen 16911
mp 75 16829 16912
intro 16913
= 221 14490
imp 65 16915
all 16916
= 16716 48
ind 65
= 16722 1
* 0 5
= 1 16921
spec 49 1 1772
refl 48
law 16924
subst 16922 48 0 16923 16925
subst 16920 0 48 16926 16727
mp 16918 16919 16927
= 15515 1
= 16754 1
+ 64 5
* 6 17
= 1 16932
spec 62 1 1772
spec 61 5 16934
refl 14490
law 16936
subst 16933 14490 16931 16935 16937
= 16754 42
refl 16752
law 16940
subst 16939 59 64 1772 16941
subst 16930 16931 14490 16938 16942
subst 16929 16752 14490 16943 16759
intro 16944
gen 16945
mp 16917 16928 16946
gen 16947
mp 67 16914 16948
intro 16949
* 6 193
+ 221 193
= 16951 16952
imp 61 16953
all 16954
+ 16716 0
= 14609 16956
ind 61
= 14613 1
+ 16722 0
= 1 16960
add0 16716
law 16962
refl 16956
law 16964
subst 16961 16956 16716 16963 16965
subst 14464 16716 16956 16966 16730
subst 16959 0 16956 16967 14617
mp 16957 16958 16968
* 168 6
= 16970 1
+ 13192 168
= 16972 1
+ 60 6
+ 69 5
+ 16975 168
= 16976 1
+ 60 5
s 16978
+ 16975 17
s 16980
= 16981 1
+ 16752 1
s 16983
+ 16754 5
s 16985
= 16986 1
+ 16752 193
+ 16754 6
= 16989 15934
refl 16988
law 16991
subst 16990 16752 221 16762 16992
= 1 16989
addS 16752 1
law 16995
subst 16994 16988 16984 16996 16992
subst 16987 16988 16952 16993 16997
= 16981 193
+ 16975 1
+ 2058 5
= 17000 17001
+ 517 1
+ 2069 5
= 17003 17004
all 17005
spec 29 59 1772
spec 17006 1 17007
spec 17002 5 17008
refl 16979
law 17010
subst 16999 16978 16983 17009 17011
subst 16982 16984 16952 16998 17012
addS 60 5
law 17014
subst 16977 16979 16952 17013 17015
= 16972 15938
subst 17017 58 60 1772 14737
subst 16973 16974 16952 17016 17018
mulS 6 1
law 17020
subst 16971 14735 16952 17019 17021
intro 17022
gen 17023
mp 16955 16969 17024
gen 17025
mp 63 16950 17026
intro 17027
* 51 193
= 17029 193
imp 56 17030
all 17031
* 51 0
= 17033 0
ind 56
mul0 51
law 17036
mp 17034 17035 17037
* 51 6
= 17039 1
+ 55 51
+ 233 51
= 17042 1
+ 55 0
s 17044
+ 233 0
s 17046
= 17047 1
s 55
= 234 193
refl 17049
law 17051
subst 17050 55 1 1772 17052
= 17047 193
add0 55
law 17055
refl 17045
law 17057
subst 17054 17044 55 17056 17058
subst 17048 17049 193 17053 17059
addS 55 0
law 17061
subst 17043 17045 193 17060 17062
mulS 51 1
law 17064
subst 17040 17041 193 17063 17065
intro 17066
gen 17067
mp 17032 17038 17068
mp 57 17028 17069
intro 17070
= 10441 1
+ 16716 1
+ 16722 5
= 17074 1
= 17074 13
refl 17073
law 17077
subst 17076 16716 0 16727 17078
subst 17075 2 1 16697 17079
mulS 1 0
law 17081
subst 17072 17073 1 17080 17082
gen 17083
mp 54 17071 17084
intro 17085
* 0 193
= 17087 0
imp 49 17088
all 17089
* 0 0
= 17091 0
ind 49
mul0 0
law 17094
mp 17092 17093 17095
* 0 6
= 17097 1
+ 48 0
+ 16921 0
= 17100 1
add0 48
law 17102
subst 17101 48 0 1772 17103
mulS 0 1
law 17105
subst 17098 17099 0 17104 17106
intro 17107
gen 17108
mp 17090 17096 17109
mp 50 17086 17110
intro 17111
= 113 25
imp 17113 5875
= 128 8
imp 17115 2293
all 17116
spec 40 17 1772
spec 17117 5 17118
spec 17114 1 17119
= 135 1
= 15991 1
spec 14 5 12965
subst 17122 13 8 17123 1772
subst 17121 42 8 17124 16027
mp 36 17120 17125
intro 17126
gen 17127
gen 17128
gen 17129
mp 47 17112 17130
intro 17131
+ 17 193
= 17133 15691
imp 17134 37
imp 38 17135
all 17136
= 1916 12969
imp 17138 104
ind 38
subst 16677 12969 1 12973 1772
subst 5720 1916 1 17141 15950
intro 17142
mp 17139 17140 17143
= 15986 9
inj 25 8
law 17146
+ 112 6
= 17148 1
subst 17149 15691 9 15709 1772
= 1 17148
addS 17 1
law 17152
refl 17133
law 17154
subst 17151 17133 15986 17153 17155
subst 15989 17133 9 17150 17156
mp 17145 17147 17157
mp 36 1772 17158
intro 17159
intro 17160
gen 17161
mp 17137 17144 17162
gen 17163
gen 17164
mp 41 17132 17165
intro 17166
+ 112 18
= 17168 1
+ 16789 5
= 17170 1
+ 10399 1
+ 17 112
+ 17173 1
= 17174 11105
spec 10348 17 10349
spec 17175 1 17176
= 17170 13
spec 5339 5 5340
refl 19
law 17180
subst 17178 18 10399 17179 17181
subst 17171 17172 31 17177 17182
= 1 17170
+ 16789 1
= 17185 11104
spec 5392 5 5393
spec 17186 1 17187
subst 17184 19 20 17188 17181
subst 17169 19 31 17183 17189
gen 17190
gen 17191
gen 17192
mp 35 17167 17193
intro 17194
+ 17 13
+ 135 17
= 1 17197
spec 5392 1 5393
spec 10347 5 17199
refl 26
law 17201
subst 17198 26 17196 17200 17202
= 17168 113
refl 20
law 17205
subst 17204 8 13 10641 17206
subst 17169 17196 26 17203 17207
subst 17171 20 26 17208 17188
gen 17209
gen 17210
gen 17211
mp 30 17195 17212
intro 17213
+ 18 193
+ 17 15691
= 17215 17216
imp 21 17217
all 17218
+ 8 0
+ 5 12969
= 17220 17221
ind 21
+ 18 0
= 17224 1
= 18 25
= 1 1916
refl 12969
law 17228
subst 17227 12969 1 12973 17229
refl 8
law 17231
subst 17226 1 12969 17230 17232
add0 8
law 17234
subst 17225 8 17221 17233 17235
mp 17222 17223 17236
+ 16789 6
= 17238 1
s 19
s 17170
= 17241 1
s 20
s 17168
= 17244 1
+ 17 9
+ 112 15704
= 17247 113
refl 17246
law 17249
subst 17248 9 15691 15712 17250
= 1 17247
addS 17 8
law 17253
subst 17252 17246 17243 17254 17250
subst 17245 17246 17216 17251 17255
= 17241 193
refl 17240
law 17258
subst 17257 19 20 1772 17259
subst 17242 17243 17216 17256 17260
addS 18 1
law 17262
subst 17239 17240 17216 17261 17263
intro 17264
gen 17265
mp 17219 17237 17266
gen 17267
gen 17268
mp 24 17214 17269
intro 17270
= 15691 12931
imp 14 17272
all 17273
= 12969 2
ind 14
+ 0 5
= 1 17277
refl 2
law 17279
subst 17278 2 1 16697 17280
subst 16675 1 2 17281 12973
mp 17275 17276 17282
s 13
= 1 12934
spec 11 1 1772
spec 10 5 17286
subst 17285 12931 17284 17287 12985
= 15704 193
refl 9
law 17290
subst 17289 8 13 1772 17291
subst 15705 17284 12931 17288 17292
subst 15946 9 12931 17293 15709
intro 17294
gen 17295
mp 17274 17283 17296
gen 17297
mp 16 17271 17298
intro 17299
+ 6 193
s 15691
= 17301 17302
imp 10 17303
all 17304
+ 193 0
= 17306 12970
ind 10
+ 6 0
= 17309 1
subst 15890 1 12969 17230 15909
add0 193
law 17312
subst 17310 193 12970 17311 17313
mp 17307 17308 17314
+ 168 6
= 17316 1
s 7
s 12937
= 17319 1
s 9
s 15704
= 17322 193
refl 17321
law 17324
subst 17323 9 15691 15712 17325
= 17319 193
refl 17318
law 17328
subst 17327 7 9 1772 17329
subst 17320 17321 17302 17326 17330
addS 6 1
law 17332
subst 17317 17318 17302 17331 17333
intro 17334
gen 17335
mp 17305 17315 17336
gen 17337
mp 12 17300 17338
intro 17339
+ 0 193
= 17341 193
imp 3 17342
all 17343
+ 0 0
= 17345 0
ind 3
add0 0
law 17348
mp 17346 17347 17349
+ 0 6
= 17351 1
s 2
s 17277
= 17354 193
refl 17353
law 17356
subst 17355 2 1 1772 17357
addS 0 1
law 17359
subst 17352 17353 193 17358 17360
intro 17361
gen 17362
mp 17344 17350 17363
mp 4 17340 17364"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 4 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (n0 * n2)) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (n0 * (n2 + (Nat.succ 0)))) → False)) → False) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n1) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = 0))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (n0 * n2)) + n3) = n1)) ∧ (∃ n3 : Nat, (((Nat.succ n1) + n3) = (n0 * (n2 + (Nat.succ 0)))))) → (∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n1))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n1 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (n3 = 0))))))) :=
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
