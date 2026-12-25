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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
s 5
+ 27 3
= 28 11
imp 29 7
all 30
imp 31 7
v n4
+ 33 3
= 34 1
imp 35 7
all 36
imp 37 7
= 11 0
imp 38 39
= 5 0
imp 41 39
* 1 11
s 43
= 4 44
imp 45 7
all 46
imp 47 7
* 3 44
+ 49 1
= 5 50
imp 51 7
all 52
imp 53 7
imp 54 7
imp 48 55
imp 56 7
v n7
= 28 58
imp 59 7
all 60
imp 61 7
s 11
+ 63 3
* 27 13
s 65
= 64 66
imp 67 7
all 68
imp 69 7
* 3 66
+ 71 11
= 33 72
imp 73 7
all 74
imp 75 7
imp 76 7
imp 70 77
imp 78 7
v n9
* 11 80
s 81
+ 82 3
s 27
* 84 13
s 85
= 83 86
imp 87 7
all 88
imp 89 7
* 3 86
+ 91 81
= 33 92
imp 93 7
all 94
imp 95 7
imp 96 7
imp 90 97
imp 98 7
imp 79 99
imp 62 100
all 101
all 102
s 13
+ 104 3
v n5
s 106
* 107 11
s 108
= 105 109
imp 110 7
all 111
imp 112 7
* 3 109
+ 114 13
= 5 115
imp 116 7
all 117
imp 118 7
imp 119 7
imp 113 120
imp 121 7
imp 122 7
imp 103 123
imp 124 7
imp 125 7
imp 57 126
imp 127 7
imp 128 7
all 129
imp 130 7
imp 131 7
all 132
imp 133 7
* 3 11
= 135 13
imp 136 7
imp 134 137
imp 138 7
imp 139 7
all 140
imp 141 7
= 4 33
imp 143 7
all 144
imp 145 7
imp 41 7
* 33 3
= 148 11
imp 149 7
all 150
imp 151 7
imp 152 7
imp 147 153
imp 146 154
imp 155 7
imp 142 156
imp 157 7
imp 158 7
imp 42 159
imp 160 7
imp 161 7
imp 40 162
imp 163 7
imp 164 7
all 165
imp 166 7
+ 11 13
+ 168 3
= 169 5
imp 170 7
all 171
imp 172 7
imp 167 173
all 174
imp 32 175
imp 26 176
all 177
all 178"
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
* 5 584
s 909
+ 910 1
= 911 273
imp 912 89
all 913
imp 914 89
+ 278 909
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 266 923
imp 251 924
all 925
all 926
= 737 234
imp 928 89
all 929
imp 930 89
+ 239 112
= 17 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 931 937
imp 938 89
imp 939 89
imp 927 940
imp 941 89
imp 942 89
imp 247 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 948 89
all 949
imp 950 89
= 1 51
imp 951 952
all 953
all 954
= 737 874
imp 956 89
all 957
imp 958 89
+ 879 112
= 17 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 967 89
imp 868 968
imp 969 89
imp 970 89
imp 247 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
= 169 591
imp 980 89
all 981
imp 982 89
* 5 762
s 984
+ 985 1
= 986 273
imp 987 89
all 988
imp 989 89
+ 278 984
= 127 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 990 996
imp 997 89
imp 266 998
imp 983 999
all 1000
all 1001
* 635 5
s 1003
= 737 1004
imp 1005 89
all 1006
imp 1007 89
* 1 1004
+ 1009 112
= 17 1010
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1008 1015
imp 1016 89
imp 1017 89
imp 1002 1018
imp 1019 89
imp 1020 89
imp 247 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
* 1 112
= 5 1030
imp 1031 89
imp 1029 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 979 1037
all 1038
all 1039
all 1040
= 634 1004
imp 1042 89
all 1043
imp 1044 89
+ 1009 127
= 17 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1045 1051
imp 1052 89
imp 1053 89
imp 1002 1054
imp 1055 89
imp 1056 89
imp 247 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1029 104
imp 1065 1066
all 1067
all 1068
all 1069
all 1070
= 169 51
imp 1072 89
all 1073
imp 1074 89
imp 1075 287
all 1076
all 1077
* 231 5
s 1079
= 737 1080
imp 1081 89
all 1082
imp 1083 89
* 1 1080
+ 1085 112
= 17 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1084 1091
imp 1092 89
imp 1093 89
imp 1078 1094
imp 1095 89
imp 1096 89
imp 247 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
all 1105
= 169 231
imp 1107 89
all 1108
imp 1109 89
imp 1110 287
all 1111
all 1112
* 112 112
s 1114
+ 1115 1
s 231
* 1117 5
s 1118
= 1116 1119
imp 1120 89
all 1121
imp 1122 89
* 1 1119
+ 1124 1114
= 17 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1123 1130
imp 1131 89
imp 1132 89
imp 1113 1133
imp 1134 89
imp 1135 89
imp 247 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
all 1144
s 591
= 169 1146
imp 1147 89
all 1148
imp 1149 89
imp 1150 999
all 1151
all 1152
s 635
* 1154 5
s 1155
= 737 1156
imp 1157 89
all 1158
imp 1159 89
* 1 1156
+ 1161 112
= 17 1162
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 1160 1167
imp 1168 89
imp 1169 89
imp 1153 1170
imp 1171 89
imp 1172 89
imp 247 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
* 5 112
= 1 1182
imp 1181 1183
imp 1065 1184
all 1185
all 1186
all 1187
all 1188
imp 860 317
all 1190
all 1191
imp 317 1192
all 1193
= 232 5
imp 1195 89
all 1196
imp 1197 89
s 861
= 169 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 845
all 1204
all 1205
s 872
* 1207 5
s 1208
= 737 1209
imp 1210 89
all 1211
imp 1212 89
* 1 1209
+ 1214 112
= 17 1215
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
imp 1213 1220
imp 1221 89
imp 1222 89
imp 1206 1223
imp 1224 89
imp 1225 89
imp 247 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
+ 112 271
+ 1235 1
= 1236 5
imp 1237 89
all 1238
imp 1239 89
imp 1234 1240
all 1241
all 1242
imp 1198 1243
all 1244
= 70 5
imp 1246 89
all 1247
imp 1248 89
imp 192 108
imp 1249 1250
all 1251
all 1252
= 326 5
imp 1254 89
all 1255
imp 1256 89
imp 1249 1257
imp 330 1258
all 1259
all 1260
all 1261
* 5 795
s 1263
+ 1264 1
= 1265 273
imp 1266 89
all 1267
imp 1268 89
+ 278 1263
= 127 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
imp 1269 1275
imp 1276 89
imp 266 1277
imp 755 1278
all 1279
all 1280
imp 1281 849
imp 1282 89
imp 1283 89
imp 247 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
+ 762 584
= 169 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 1278
all 1298
all 1299
* 267 112
s 1301
+ 1302 1
+ 584 127
s 1304
* 1305 5
s 1306
= 1303 1307
imp 1308 89
all 1309
imp 1310 89
* 1 1307
+ 1312 1301
= 17 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
imp 1311 1318
imp 1319 89
imp 1320 89
imp 1300 1321
imp 1322 89
imp 1323 89
imp 247 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1292 1332
all 1333
all 1334
imp 860 1335
all 1336
all 1337
all 1338
= 169 762
imp 1340 89
all 1341
imp 1342 89
imp 1343 1278
all 1344
all 1345
* 861 5
s 1347
= 634 1348
imp 1349 89
all 1350
imp 1351 89
* 1 1348
+ 1353 127
= 17 1354
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
imp 1352 1359
imp 1360 89
imp 1361 89
imp 1346 1362
imp 1363 89
imp 1364 89
imp 247 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 983 1278
all 1374
all 1375
imp 1376 1018
imp 1377 89
imp 1378 89
imp 247 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1387 1249
imp 1373 1388
imp 132 1389
all 1390
all 1391
all 1392
all 1393
all 1394
= 17 0
imp 1396 89
* 421 1
= 1398 148
imp 1399 89
all 1400
imp 1401 89
imp 1402 1249
imp 1397 1403
all 1404
all 1405
all 1406
= 232 267
imp 1408 89
all 1409
imp 1410 89
v n10
* 5 1412
s 1413
+ 1414 1
= 1415 273
imp 1416 89
all 1417
imp 1418 89
+ 278 1413
= 127 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 1419 1425
imp 1426 89
imp 266 1427
imp 983 1428
all 1429
all 1430
imp 1431 1018
imp 1432 89
imp 1433 89
imp 247 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
= 64 112
imp 1442 1443
all 1444
* 267 1
= 1446 5
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
= 169 795
imp 1452 89
all 1453
imp 1454 89
imp 1455 1428
all 1456
all 1457
* 1146 5
s 1459
= 737 1460
imp 1461 89
all 1462
imp 1463 89
* 1 1460
+ 1465 112
= 17 1466
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
imp 1464 1471
imp 1472 89
imp 1473 89
imp 1458 1474
imp 1475 89
imp 1476 89
imp 247 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1485 569
all 1486
= 128 17
imp 1488 89
all 1489
imp 1490 89
imp 1487 1491
imp 1491 1487
imp 1493 89
imp 1492 1494
imp 1495 89
imp 1451 1496
imp 1445 1497
imp 1397 1498
imp 1411 1499
all 1500
all 1501
all 1502
all 1503
all 1504
+ 267 1
= 1506 51
imp 1507 89
all 1508
imp 1509 89
imp 1510 1396
= 112 0
imp 1512 1396
imp 1343 1428
all 1514
all 1515
= 737 1348
imp 1517 89
all 1518
imp 1519 89
+ 1353 112
= 17 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1520 1526
imp 1527 89
imp 1528 89
imp 1516 1529
imp 1530 89
imp 1531 89
imp 247 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
* 1 17
= 1541 127
imp 1542 89
imp 1540 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1512 89
= 1446 17
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 1549 1554
imp 1411 1555
imp 1556 89
imp 1548 1557
imp 1558 89
imp 1559 89
imp 1513 1560
imp 1561 89
imp 1562 89
imp 1511 1563
imp 1564 89
imp 1387 1443
imp 1565 1566
all 1567
all 1568
all 1569
all 1570
all 1571
= 128 51
imp 1573 89
all 1574
imp 1575 89
= 5 0
imp 1576 1577
imp 1396 1577
imp 1443 89
imp 1387 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
= 232 127
imp 1586 89
all 1587
imp 1588 89
* 127 1
= 1590 5
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
imp 1397 1595
imp 1589 1596
imp 1597 89
imp 1585 1598
imp 1599 89
imp 1600 89
imp 1579 1601
imp 1602 89
imp 1603 89
imp 1578 1604
imp 1605 89
all 1566
imp 1606 1607
all 1608
all 1609
all 1610
all 1611
imp 1606 1597
all 1613
all 1614
all 1615
all 1616
= 634 112
imp 1618 89
all 1619
imp 1620 89
s 146
+ 1622 1
= 1623 148
imp 1624 89
all 1625
imp 1626 89
imp 108 1627
imp 313 1628
imp 1621 1629
all 1630
all 1631
all 1632
all 1633
imp 1606 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
all 1640
all 1641
= 232 112
imp 1643 89
all 1644
imp 1645 89
imp 1029 356
all 1647
imp 1510 1577
imp 1442 1580
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1397 1451
imp 1411 1655
imp 1656 89
imp 1654 1657
imp 1658 89
imp 1659 89
imp 1579 1660
imp 1661 89
imp 1662 89
imp 1649 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 121
all 1669
imp 1648 1670
imp 1670 1648
imp 1672 89
imp 1671 1673
imp 1674 89
imp 192 1675
imp 1646 1676
all 1677
all 1678
all 1679
imp 1387 569
all 1681
imp 1606 1682
all 1683
all 1684
all 1685
all 1686
= 113 51
imp 1688 89
all 1689
imp 1690 89
imp 1691 1577
= 0 0
imp 1693 1577
= 64 0
imp 1695 89
imp 1029 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1693 89
imp 1257 89
imp 1702 1703
imp 1646 1704
imp 1705 89
imp 1701 1706
imp 1707 89
imp 1708 89
imp 1694 1709
imp 1710 89
imp 1711 89
imp 1692 1712
imp 1713 89
imp 1714 1577
all 1715
all 1716
all 1717
imp 1606 1578
all 1719
all 1720
all 1721
all 1722
+ 584 1
= 1724 51
imp 1725 89
all 1726
imp 1727 89
imp 1728 1512
= 127 0
imp 1730 1512
v n11
* 5 1732
s 1733
+ 1734 1
= 1735 273
imp 1736 89
all 1737
imp 1738 89
+ 278 1733
= 127 1740
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
imp 1739 1745
imp 1746 89
imp 266 1747
imp 1455 1748
all 1749
all 1750
imp 1751 1474
imp 1752 89
imp 1753 89
imp 247 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
= 1030 267
imp 1763 89
imp 1762 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
= 232 584
imp 1770 89
all 1771
imp 1772 89
imp 1730 89
* 584 1
= 1775 112
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1774 1780
imp 1773 1781
imp 1782 89
imp 1769 1783
imp 1784 89
imp 1785 89
imp 1731 1786
imp 1787 89
imp 1788 89
imp 1729 1789
imp 1790 89
imp 1728 1577
imp 1730 1577
imp 983 1748
all 1794
all 1795
imp 1796 1018
imp 1797 89
imp 1798 89
imp 247 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
= 64 267
imp 1808 89
imp 1807 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
= 1775 5
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 1774 1819
imp 1773 1820
imp 1821 89
imp 1814 1822
imp 1823 89
imp 1824 89
imp 1793 1825
imp 1826 89
imp 1827 89
imp 1792 1828
imp 1829 89
= 112 5
imp 1830 1831
imp 1791 1832
all 1833
all 1834
all 1835
all 1836
all 1837
all 1838
= 64 127
imp 1840 89
imp 1540 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1549 1451
imp 1411 1847
imp 1848 89
imp 1846 1849
imp 1850 89
imp 1851 89
imp 1513 1852
imp 1853 89
imp 1854 89
imp 1511 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1512 1577
imp 1442 1841
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 1849
imp 1867 89
imp 1868 89
imp 1861 1869
imp 1870 89
imp 1871 89
imp 1649 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 104
imp 1860 1878
all 1879
all 1880
all 1881
all 1882
+ 5 112
+ 1884 1
= 1885 17
imp 1886 89
all 1887
imp 1888 89
hyp
imp 952 89
+ 1 112
= 113 1892
spec 15 17 1890
spec 1893 1 1894
= 51 1
imp 1896 89
imp 1897 1198
imp 317 1898
spec 210 51 1890
spec 1899 1 1900
= 0 1
imp 1902 89
imp 1903 317
imp 97 1904
spec 210 0 1890
spec 1905 1 1906
spec 97 1 1890
mp 97 1907 1908
refl 0
law 1910
subst 191 0 1 1890 1911
mp 191 1890 1912
intro 1913
mp 1903 1909 1914
mp 317 1901 1915
refl 51
law 1917
subst 952 51 1 1890 1918
mp 952 1890 1919
intro 1920
mp 1897 1916 1921
= 134 112
imp 1923 89
all 1924
imp 1925 89
imp 1387 89
all 1927
imp 755 1428
all 1929
all 1930
imp 1931 849
imp 1932 89
imp 1933 89
imp 247 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
spec 907 112 1890
spec 1945 5 1946
+ 267 112
+ 1948 1
= 1949 127
imp 1950 89
all 1951
imp 1952 89
= 1949 5
imp 1954 89
all 1955
imp 1956 89
+ 1304 1
= 1958 17
imp 1959 89
all 1960
imp 1961 89
= 1958 5
imp 1963 89
all 1964
imp 1965 89
imp 108 1966
imp 1962 1967
+ 591 267
+ 1969 1
= 1970 17
imp 1971 89
all 1972
imp 1973 89
= 1970 5
imp 1975 89
all 1976
imp 1977 89
imp 108 1978
imp 1974 1979
all 1980
spec 125 133 1890
spec 1981 1 1982
spec 1968 112 1983
+ 584 5
+ 1985 1
= 1986 17
imp 1987 89
all 1988
imp 1989 89
s 6
= 271 1
+ 231 5
+ 51 5
+ 51 1994
+ 231 17
= 1 1996
= 1996 1
+ 51 51
+ 1999 5
+ 1999 1
+ 51 304
= 2001 2002
+ 1994 1
+ 51 8
= 2004 2005
all 2006
spec 23 51 1890
spec 2007 51 2008
spec 2003 5 2009
= 1996 42
= 1 1999
= 1999 1
+ 51 0
s 2014
= 2015 193
add0 51
law 2017
refl 2015
law 2019
subst 2016 2014 51 2018 2020
addS 51 0
law 2022
subst 2013 2015 231 2021 2023
refl 1999
law 2025
subst 2012 1999 231 2024 2026
refl 1993
law 2028
subst 2011 231 1999 2027 2029
subst 1998 2000 1995 2010 2030
subst 1997 1993 1995 2031 2029
+ 1994 51
+ 51 17
+ 2034 51
= 2035 1
+ 5 51
+ 51 2037
+ 17 51
+ 51 2039
= 2040 304
= 25 42
spec 15 5 1890
spec 2042 51 2043
refl 2038
law 2045
subst 2041 2037 1994 2044 2046
+ 2034 1
+ 51 25
= 2048 2049
spec 2007 5 2008
spec 2050 51 2051
subst 2036 2038 1995 2047 2052
s 1994
= 1 2035
+ 1994 0
s 2056
+ 2034 0
s 2058
= 2059 193
add0 1994
law 2061
refl 2057
law 2063
subst 2060 2056 1994 2062 2064
addS 1994 0
law 2066
subst 2036 2057 2054 2065 2067
refl 2033
law 2069
subst 2055 2033 2054 2068 2070
= 271 193
= 168 1
= 1 2039
= 2039 1
+ 5 0
s 2076
+ 17 0
s 2078
= 2079 193
add0 5
law 2081
refl 2077
law 2083
subst 2080 2076 5 2082 2084
addS 5 0
law 2086
subst 2075 2077 6 2085 2087
refl 2037
law 2089
subst 2074 2037 6 2088 2090
subst 2073 2037 1994 2044 2091
refl 1991
law 2093
subst 2072 6 1994 2092 2094
subst 1992 2054 2033 2071 2095
subst 1992 2033 1995 2053 2096
subst 1992 1995 1993 2032 2097
subst 1992 1993 17 1890 2098
imp 1203 1278
all 2100
all 2101
imp 2102 1223
imp 2103 89
imp 2104 89
imp 247 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
s 1146
= 169 2114
imp 2115 89
all 2116
imp 2117 89
imp 2118 1428
all 2119
all 2120
s 1154
* 2122 5
s 2123
= 737 2124
imp 2125 89
all 2126
imp 2127 89
* 1 2124
+ 2129 112
= 17 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2128 2135
imp 2136 89
imp 2137 89
imp 2121 2138
imp 2139 89
imp 2140 89
imp 247 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
s 371
+ 584 2150
+ 2151 1
= 2152 5
imp 2153 89
all 2154
imp 2155 89
imp 2149 2156
imp 1203 1748
all 2158
all 2159
imp 2160 1223
imp 2161 89
imp 2162 89
imp 247 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
+ 591 271
+ 2172 1
= 2173 5
imp 2174 89
all 2175
imp 2176 89
imp 2171 2177
all 2178
spec 1244 127 1890
= 59 584
imp 2181 89
all 2182
imp 2183 89
= 1 267
imp 1891 2185
imp 2184 2186
all 2187
imp 2188 89
imp 1411 2189
mp 1411 1890 1890
intro 2191
intro 2192
mp 2190 1890 2193
intro 2194
dne 2195
mp 1411 2180 2196
spec 2179 5 2197
spec 2157 1 2198
imp 583 1428
all 2200
all 2201
* 371 5
s 2203
= 634 2204
imp 2205 89
all 2206
imp 2207 89
* 1 2204
+ 2209 127
= 17 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2208 2215
imp 2216 89
imp 2217 89
imp 2202 2218
imp 2219 89
imp 2220 89
imp 247 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
= 112 1
= 1 271
subst 2231 1991 1995 2097 2094
subst 1998 1995 1991 2232 2031
subst 1997 1993 17 1890 2029
subst 2230 1993 1991 2233 2234
subst 2229 17 1991 2235 1890
mp 2113 2199 2236
subst 1990 1991 17 2099 2237
mp 1957 1984 2238
spec 1252 1 1890
spec 1251 112 2240
imp 1540 440
+ 591 1
= 2243 51
imp 2244 89
all 2245
imp 2246 89
imp 2247 1577
= 267 0
imp 2249 1577
v n12
* 5 2251
s 2252
+ 2253 1
= 2254 273
imp 2255 89
all 2256
imp 2257 89
+ 278 2252
= 127 2259
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 2258 2264
imp 2265 89
imp 266 2266
imp 983 2267
all 2268
all 2269
imp 2270 1018
imp 2271 89
imp 2272 89
imp 247 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
= 64 584
imp 2282 89
imp 2281 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
= 232 591
imp 2289 89
all 2290
imp 2291 89
imp 2249 89
* 591 1
= 2294 5
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 2293 2299
imp 2292 2300
imp 2301 89
imp 2288 2302
imp 2303 89
imp 2304 89
imp 2250 2305
imp 2306 89
imp 2307 89
imp 2248 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 707
all 2314
all 2242
imp 2316 2315
imp 2315 2316
imp 2318 89
imp 2317 2319
imp 1762 356
all 2321
+ 762 1
= 2323 51
imp 2324 89
all 2325
imp 2326 89
imp 2327 1577
v n13
* 5 2329
s 2330
+ 2331 1
= 2332 273
imp 2333 89
all 2334
imp 2335 89
+ 278 2330
= 127 2337
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
imp 2336 2342
imp 2343 89
imp 266 2344
imp 983 2345
all 2346
all 2347
imp 2348 1018
imp 2349 89
imp 2350 89
imp 247 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2359 1580
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
= 232 762
imp 2365 89
all 2366
imp 2367 89
* 762 1
= 2369 5
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 1397 2374
imp 2368 2375
imp 2376 89
imp 2364 2377
imp 2378 89
imp 2379 89
imp 1579 2380
imp 2381 89
imp 2382 89
imp 2328 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
= 1506 5
imp 2389 89
all 2390
imp 2391 89
imp 2388 2392
all 2393
imp 2322 2394
imp 2394 2322
imp 2396 89
imp 2395 2397
imp 2398 89
imp 192 2399
imp 1773 2400
imp 2281 356
all 2402
+ 795 1
= 2404 51
imp 2405 89
all 2406
imp 2407 89
imp 2408 1577
v n14
* 5 2410
s 2411
+ 2412 1
= 2413 273
imp 2414 89
all 2415
imp 2416 89
+ 278 2411
= 127 2418
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
imp 2417 2423
imp 2424 89
imp 266 2425
imp 983 2426
all 2427
all 2428
imp 2429 1018
imp 2430 89
imp 2431 89
imp 247 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 1580
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
= 232 795
imp 2446 89
all 2447
imp 2448 89
* 795 1
= 2450 5
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
imp 1397 2455
imp 2449 2456
imp 2457 89
imp 2445 2458
imp 2459 89
imp 2460 89
imp 1579 2461
imp 2462 89
imp 2463 89
imp 2409 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 121
all 2470
imp 2403 2471
imp 2471 2403
imp 2473 89
imp 2472 2474
imp 2475 89
imp 192 2476
imp 2292 2477
all 2478
spec 1679 127 1890
spec 2479 17 2480
spec 2401 112 2481
mp 1411 2482 2196
= 0 112
imp 317 1903
spec 189 0 1890
spec 2485 112 2486
+ 635 1
= 2488 127
imp 2489 89
all 2490
imp 2491 89
= 304 635
imp 2493 89
all 2494
imp 2495 89
= 304 861
imp 2497 89
all 2498
imp 2499 89
+ 861 1
= 2501 5
imp 2502 89
all 2503
imp 2504 89
imp 2505 317
imp 2500 2506
imp 108 317
imp 313 2508
all 2509
spec 125 51 1890
spec 2510 633 2511
spec 2507 112 2512
= 2 267
imp 2514 89
all 2515
imp 2516 89
imp 97 308
spec 175 0 1890
spec 2518 127 2519
spec 97 127 1890
mp 2517 2520 2521
mp 2496 2513 2522
mp 2492 2523 1890
mp 432 2487 2524
= 1 127
refl 112
law 2527
subst 2526 112 0 1890 2528
mp 2484 2525 2529
intro 2530
mp 1549 2483 2531
mp 2318 1890 1890
intro 2533
intro 2534
mp 2320 2532 2535
intro 2536
dne 2537
= 127 1
imp 2539 2392
spec 110 112 1890
spec 2540 1 2541
imp 2247 1730
imp 2249 1730
= 169 1412
imp 2545 89
all 2546
imp 2547 89
imp 2548 2267
all 2549
all 2550
s 762
* 2552 5
s 2553
= 737 2554
imp 2555 89
all 2556
imp 2557 89
* 1 2554
+ 2559 112
= 17 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2558 2565
imp 2566 89
imp 2567 89
imp 2551 2568
imp 2569 89
imp 2570 89
imp 247 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 2579 2283
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 2302
imp 2585 89
imp 2586 89
imp 2544 2587
imp 2588 89
imp 2589 89
imp 2543 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2327 2249
= 584 0
imp 2597 2249
= 169 1732
imp 2599 89
all 2600
imp 2601 89
imp 2602 2345
all 2603
all 2604
s 795
* 2606 5
s 2607
= 737 2608
imp 2609 89
all 2610
imp 2611 89
* 1 2608
+ 2613 112
= 17 2614
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
imp 2612 2619
imp 2620 89
imp 2621 89
imp 2605 2622
imp 2623 89
imp 2624 89
imp 247 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
= 64 591
imp 2634 89
imp 2633 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2597 89
imp 2641 2374
imp 2368 2642
imp 2643 89
imp 2640 2644
imp 2645 89
imp 2646 89
imp 2598 2647
imp 2648 89
imp 2649 89
imp 2596 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2597 1577
imp 2359 2635
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 2644
imp 2662 89
imp 2663 89
imp 2656 2664
imp 2665 89
imp 2666 89
imp 2328 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 2539
imp 2655 2673
imp 2408 1396
= 591 0
imp 2676 1396
imp 1343 2426
all 2678
all 2679
imp 2680 1529
imp 2681 89
imp 2682 89
imp 247 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
= 64 762
imp 2692 89
imp 2691 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2676 89
imp 2699 2455
imp 2449 2700
imp 2701 89
imp 2698 2702
imp 2703 89
imp 2704 89
imp 2677 2705
imp 2706 89
imp 2707 89
imp 2675 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2676 1577
imp 2440 2693
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 2702
imp 2720 89
imp 2721 89
imp 2714 2722
imp 2723 89
imp 2724 89
imp 2409 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 104
imp 2713 2731
all 2732
+ 1412 1
= 2734 51
imp 2735 89
all 2736
imp 2737 89
imp 2738 1396
v n15
* 5 2740
s 2741
+ 2742 1
= 2743 273
imp 2744 89
all 2745
imp 2746 89
+ 278 2741
= 127 2748
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 2747 2753
imp 2754 89
imp 266 2755
imp 1343 2756
all 2757
all 2758
imp 2759 1529
imp 2760 89
imp 2761 89
imp 247 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 1841
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
= 232 1412
imp 2776 89
all 2777
imp 2778 89
* 1412 1
= 2780 5
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 1549 2785
imp 2779 2786
imp 2787 89
imp 2775 2788
imp 2789 89
imp 2790 89
imp 1513 2791
imp 2792 89
imp 2793 89
imp 2739 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2738 1577
imp 983 2756
all 2801
all 2802
imp 2803 1018
imp 2804 89
imp 2805 89
imp 247 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 1841
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 2819 2788
imp 2820 89
imp 2821 89
imp 1861 2822
imp 2823 89
imp 2824 89
imp 2800 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 104
imp 2799 2831
all 2832
all 2833
spec 1882 267 1890
spec 2834 127 2835
spec 2733 112 2836
spec 2674 1 2837
mp 2595 2838 1890
mp 2313 2839 1890
mp 2230 2542 2840
intro 2841
gen 2842
mp 2315 2538 2843
spec 2242 1 2844
mp 1387 2845 1890
mp 569 2241 2846
mp 1549 2847 2531
mp 436 2239 2848
mp 1953 1890 2849
intro 2850
gen 2851
mp 1928 1947 2852
intro 2853
dne 2854
mp 1926 1890 2855
intro 2856
gen 2857
mp 1197 1922 2858
intro 2859
dne 2860
subst 352 25 42 1895 2861
mp 1889 1890 2862
intro 2863
+ 5 127
+ 2865 1
= 2866 112
imp 2867 89
all 2868
imp 2869 89
= 1 5
refl 1
law 2872
subst 2871 1 51 1890 2873
= 737 17
imp 2875 89
all 2876
imp 2877 89
+ 51 112
+ 2879 1
= 2880 371
imp 2881 89
all 2882
imp 2883 89
+ 51 127
+ 2885 1
= 2886 633
imp 2887 89
all 2888
imp 2889 89
= 634 5
imp 2891 89
all 2892
imp 2893 89
= 2886 5
imp 2895 89
all 2896
imp 2897 89
imp 2894 2898
imp 2890 2899
+ 51 267
+ 2901 1
= 2902 17
imp 2903 89
all 2904
imp 2905 89
= 2902 5
imp 2907 89
all 2908
imp 2909 89
imp 108 2910
imp 2906 2911
all 2912
spec 125 2034 1890
spec 2913 168 2914
spec 2900 5 2915
= 2034 168
= 2879 1
imp 2918 2898
spec 110 2034 1890
spec 2919 168 2920
= 1 371
= 371 1
spec 1893 51 1894
+ 112 51
= 1 2925
= 2925 1
+ 112 0
s 2928
= 2929 193
add0 17
law 2931
refl 2079
law 2933
subst 2930 2078 17 2932 2934
addS 17 0
law 2936
subst 2927 2079 168 2935 2937
refl 2039
law 2939
subst 2926 2039 168 2938 2940
subst 2923 2039 2034 2924 2941
refl 168
law 2943
subst 2922 168 2034 2942 2944
mp 2917 2921 2945
mp 2884 2916 2946
= 25 17
imp 2948 89
all 2949
imp 2950 89
imp 121 2894
imp 1621 2952
= 2488 17
imp 2954 89
all 2955
imp 2956 89
= 2488 5
imp 2958 89
all 2959
imp 2960 89
imp 108 2961
imp 2957 2962
all 2963
spec 125 168 1890
spec 2964 5 2965
spec 2953 5 2966
mp 2878 2967 1890
= 5 5
= 17 1
imp 2970 121
spec 110 5 1890
spec 2971 5 2972
refl 5
law 2974
mp 2969 2973 2975
mp 2951 2968 2976
mp 2878 2947 2977
subst 2870 51 1 2874 2978
mp 1889 1890 2979
intro 2980
mp 1891 2864 2981
intro 2982
dne 2983
mp 1889 1890 2984
intro 2985
subst 2871 1 0 1890 2873
+ 0 112
+ 2988 1
= 2989 112
imp 2990 89
all 2991
imp 2992 89
+ 0 127
+ 2994 1
= 2995 127
imp 2996 89
all 2997
imp 2998 89
= 2995 5
imp 3000 89
all 3001
imp 3002 89
imp 707 3003
imp 2999 3004
+ 0 267
+ 3006 1
= 3007 17
imp 3008 89
all 3009
imp 3010 89
= 3007 5
imp 3012 89
all 3013
imp 3014 89
imp 108 3015
imp 3011 3016
all 3017
+ 0 17
spec 125 3019 1890
spec 3018 17 3020
spec 3005 5 3021
= 3019 17
= 2988 1
imp 3024 3003
spec 110 3019 1890
spec 3025 17 3026
spec 3 17 1890
mp 3023 3027 3028
mp 2993 3022 3029
imp 121 707
imp 132 3031
= 1506 17
imp 3033 89
all 3034
imp 3035 89
imp 108 2392
imp 3036 3037
all 3038
spec 125 17 1890
spec 3039 5 3040
spec 3032 5 3041
= 113 371
imp 3043 89
all 3044
imp 3045 89
= 128 633
imp 3047 89
all 3048
imp 3049 89
imp 2894 707
imp 3050 3051
spec 3039 168 3040
spec 3052 5 3053
spec 102 17 1890
mp 3046 3054 3055
mp 2878 3056 1890
mp 117 3042 3057
mp 2951 3058 2976
mp 117 3030 3059
subst 2870 0 1 2987 3060
mp 1889 1890 3061
intro 3062
mp 192 2986 3063
intro 3064
dne 3065
intro 3066
gen 3067
intro 3068
intro 3069
gen 3070
gen 3071
intro 3072
imp 1728 1396
imp 1730 1396
imp 1343 1748
all 3076
all 3077
imp 3078 1529
imp 3079 89
imp 3080 89
imp 247 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 1809
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 1822
imp 3095 89
imp 3096 89
imp 3075 3097
imp 3098 89
imp 3099 89
imp 3074 3100
imp 3101 89
imp 3102 89
all 3103
= 112 17
= 1541 267
imp 3106 89
imp 1762 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
= 1775 17
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 1774 3117
imp 1773 3118
imp 3119 89
imp 3112 3120
imp 3121 89
imp 3122 89
imp 1731 3123
imp 3124 89
imp 3125 89
imp 1729 3126
imp 3127 89
= 1030 584
imp 3129 89
imp 2579 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
= 2294 112
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 2293 3140
imp 2292 3141
imp 3142 89
imp 3135 3143
imp 3144 89
imp 3145 89
imp 2544 3146
imp 3147 89
imp 3148 89
imp 2543 3149
imp 3150 89
imp 2247 1512
imp 2249 1512
imp 1455 2267
all 3154
all 3155
imp 3156 1474
imp 3157 89
imp 3158 89
imp 247 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 2283
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 2302
imp 3173 89
imp 3174 89
imp 3153 3175
imp 3176 89
imp 3177 89
imp 3152 3178
imp 3179 89
= 127 112
imp 3180 3181
imp 3151 3182
* 1 127
= 3184 591
imp 3185 89
imp 2633 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
= 2369 127
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
imp 2641 3196
imp 2368 3197
imp 3198 89
imp 3191 3199
imp 3200 89
imp 3201 89
imp 2598 3202
imp 3203 89
imp 3204 89
imp 2596 3205
imp 3206 89
= 267 5
imp 2669 3208
imp 3207 3209
all 3210
imp 2408 2597
imp 2676 2597
= 169 2251
imp 3214 89
all 3215
imp 3216 89
imp 3217 2426
all 3218
all 3219
s 1412
* 3221 5
s 3222
= 737 3223
imp 3224 89
all 3225
imp 3226 89
* 1 3223
+ 3228 112
= 17 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 3227 3234
imp 3235 89
imp 3236 89
imp 3220 3237
imp 3238 89
imp 3239 89
imp 247 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
= 1030 762
imp 3249 89
imp 3248 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
= 2450 112
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 2699 3260
imp 2449 3261
imp 3262 89
imp 3255 3263
imp 3264 89
imp 3265 89
imp 3213 3266
imp 3267 89
imp 3268 89
imp 3212 3269
imp 3270 89
= 584 5
imp 2727 3272
imp 3271 3273
all 3274
all 3275
imp 2738 1512
= 762 0
imp 3278 1512
imp 1455 2756
all 3280
all 3281
imp 3282 1474
imp 3283 89
imp 3284 89
imp 247 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
= 1030 795
imp 3294 89
imp 3293 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3278 89
= 2780 112
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3301 3306
imp 2779 3307
imp 3308 89
imp 3300 3309
imp 3310 89
imp 3311 89
imp 3279 3312
imp 3313 89
imp 3314 89
imp 3277 3315
imp 3316 89
imp 3278 1577
= 64 795
imp 3319 89
imp 2814 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3301 2785
imp 2779 3326
imp 3327 89
imp 3325 3328
imp 3329 89
imp 3330 89
imp 3318 3331
imp 3332 89
imp 3333 89
imp 2800 3334
imp 3335 89
imp 3336 1831
imp 3317 3337
all 3338
all 3339
all 3340
+ 1732 1
= 3342 51
imp 3343 89
all 3344
imp 3345 89
imp 3346 1512
v n16
* 5 3348
s 3349
+ 3350 1
= 3351 273
imp 3352 89
all 3353
imp 3354 89
+ 278 3349
= 127 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3355 3361
imp 3362 89
imp 266 3363
imp 1455 3364
all 3365
all 3366
imp 3367 1474
imp 3368 89
imp 3369 89
imp 247 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 1764
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
= 232 1732
imp 3384 89
all 3385
imp 3386 89
* 1732 1
= 3388 112
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 1774 3393
imp 3387 3394
imp 3395 89
imp 3383 3396
imp 3397 89
imp 3398 89
imp 1731 3399
imp 3400 89
imp 3401 89
imp 3347 3402
imp 3403 89
imp 3346 1577
imp 983 3364
all 3406
all 3407
imp 3408 1018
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
imp 3419 1809
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
= 3388 5
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 1774 3429
imp 3387 3430
imp 3431 89
imp 3424 3432
imp 3433 89
imp 3434 89
imp 1793 3435
imp 3436 89
imp 3437 89
imp 3405 3438
imp 3439 89
imp 3440 1831
imp 3404 3441
all 3442
all 3443
all 3444
all 3445
spec 1838 267 1890
spec 3446 127 3447
spec 3341 112 3448
spec 3276 5 3449
spec 3211 17 3450
spec 3183 1 3451
mp 3128 3452 1890
mp 3102 3453 1890
mp 3105 1890 3454
intro 3455
gen 3456
mp 3104 1890 3457
intro 3458
dne 3459
mp 37 1890 3460
intro 3461
gen 3462
mp 1859 1890 3463
intro 3464
dne 3465
intro 3466
intro 3467
gen 3468
gen 3469
gen 3470
gen 3471
mp 1883 3073 3472
intro 3473
imp 1728 89
= 25 127
imp 3476 89
all 3477
imp 3478 89
= 8 267
imp 3480 89
all 3481
imp 3482 89
imp 3483 2539
imp 2392 3484
spec 214 112 1890
spec 3485 5 3486
imp 1762 2184
all 3488
imp 3489 1491
imp 1491 3489
imp 3491 89
imp 3490 3492
imp 1807 1808
all 3494
imp 1343 2267
all 3496
all 3497
imp 3498 1529
imp 3499 89
imp 3500 89
imp 247 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 2282
all 3510
= 59 591
imp 3512 89
all 3513
imp 3514 89
imp 2579 3515
all 3516
= 1506 112
imp 3518 89
all 3519
imp 3520 89
imp 3517 3521
imp 3521 3517
imp 3523 89
imp 3522 3524
imp 3525 89
imp 2299 3526
imp 3511 3527
imp 2293 3528
imp 2292 3529
imp 2359 2634
all 3531
= 59 762
imp 3533 89
all 3534
imp 3535 89
imp 2633 3536
all 3537
= 1724 17
imp 3539 89
all 3540
imp 3541 89
imp 3538 3542
imp 3542 3538
imp 3544 89
imp 3543 3545
imp 3546 89
imp 2374 3547
imp 3532 3548
imp 2641 3549
imp 2368 3550
all 3551
imp 2440 1443
all 3553
imp 3248 569
all 3555
= 2243 17
imp 3557 89
all 3558
imp 3559 89
imp 3556 3560
imp 3560 3556
imp 3562 89
imp 3561 3563
imp 3564 89
imp 2455 3565
imp 3554 3566
imp 1397 3567
imp 2449 3568
all 3569
all 3570
imp 2814 1443
all 3572
imp 3293 569
all 3574
imp 3575 1491
imp 1491 3575
imp 3577 89
imp 3576 3578
imp 3579 89
imp 2785 3580
imp 3573 3581
imp 1397 3582
imp 2779 3583
all 3584
all 3585
all 3586
spec 1504 267 1890
spec 3587 112 3588
spec 3571 127 3589
spec 3552 5 3590
spec 3530 1 3591
= 2243 5
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
= 7 591
imp 3598 89
all 3599
imp 3600 89
imp 3597 3601
spec 631 267 1890
spec 3602 51 3603
mp 3475 3604 1890
mp 1773 3592 3605
mp 1774 3606 1890
imp 2247 1396
imp 2249 1396
imp 3509 2283
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 2302
imp 3615 89
imp 3616 89
imp 3609 3617
imp 3618 89
imp 3619 89
imp 3608 3620
imp 3621 89
imp 3622 3511
imp 2669 3532
all 3624
imp 2466 3554
all 3626
all 3627
spec 1611 267 1890
spec 3628 127 3629
spec 3625 5 3630
spec 3623 1 3631
mp 1830 3632 1890
mp 3495 3607 3633
imp 3622 2301
imp 2669 2643
all 3636
imp 2466 2457
all 3638
all 3639
spec 1616 267 1890
spec 3640 127 3641
spec 3637 5 3642
spec 3635 1 3643
mp 1830 3644 1890
mp 1773 3645 3605
mp 1774 3646 1890
mp 1819 3634 3647
mp 3490 1890 1890
intro 3649
intro 3650
mp 3493 3648 3651
intro 3652
dne 3653
imp 2592 3517
imp 2359 3536
all 3656
imp 2669 3657
all 3658
imp 2440 569
all 3660
imp 2466 3661
all 3662
all 3663
spec 1686 267 1890
spec 3664 127 3665
spec 3659 112 3666
spec 3655 17 3667
mp 1791 3668 1890
mp 3489 3654 3669
mp 1491 3487 3670
imp 1807 2184
all 3672
imp 3673 3479
imp 3479 3673
imp 3675 89
imp 3674 3676
imp 1762 1763
all 3678
imp 2579 2282
all 3680
imp 3509 3515
all 3682
= 113 267
imp 3684 89
all 3685
imp 3686 89
imp 3683 3687
imp 3687 3683
imp 3689 89
imp 3688 3690
imp 3691 89
imp 2299 3692
imp 3681 3693
imp 2293 3694
imp 2292 3695
imp 1455 2345
all 3697
all 3698
imp 3699 1474
imp 3700 89
imp 3701 89
imp 247 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 3536
all 3711
imp 3712 1491
imp 1491 3712
imp 3714 89
imp 3713 3715
imp 3716 89
imp 2374 3717
imp 3532 3718
imp 2641 3719
imp 2368 3720
all 3721
imp 2548 2426
all 3723
all 3724
imp 3725 2568
imp 3726 89
imp 3727 89
imp 247 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 569
all 3737
imp 3738 3036
imp 3036 3738
imp 3740 89
imp 3739 3741
imp 3742 89
imp 2455 3743
imp 3554 3744
imp 1397 3745
imp 2449 3746
all 3747
all 3748
spec 3587 5 3588
spec 3749 127 3750
spec 3722 112 3751
spec 3696 17 3752
mp 1773 3753 3605
mp 1774 3754 1890
imp 2592 3681
spec 3625 112 3630
spec 3756 17 3757
mp 1791 3758 1890
mp 3679 3755 3759
imp 2592 2301
spec 3637 112 3642
spec 3761 17 3762
mp 1791 3763 1890
mp 1773 3764 3605
mp 1774 3765 1890
mp 1780 3760 3766
mp 3674 1890 1890
intro 3768
intro 3769
mp 3677 3767 3770
intro 3771
dne 3772
imp 3622 3683
spec 3659 5 3666
spec 3774 1 3775
mp 1830 3776 1890
mp 3673 3773 3777
mp 3479 3671 3778
mp 1831 1890 3779
intro 3780
= 1 17
imp 1807 1696
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 1702 1819
imp 1773 3788
imp 3789 89
imp 3787 3790
imp 3791 89
imp 3792 89
imp 1694 3793
imp 3794 89
imp 3795 89
imp 1792 3796
imp 3797 89
imp 1693 1396
imp 3509 1696
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 1702 2299
imp 2292 3805
imp 3806 89
imp 3804 3807
imp 3808 89
imp 3809 89
imp 3799 3810
imp 3811 89
imp 3812 89
imp 3608 3813
imp 3814 89
imp 3815 1396
imp 2359 1696
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 1702 2374
imp 2368 3822
imp 3823 89
imp 3821 3824
imp 3825 89
imp 3826 89
imp 1694 3827
imp 3828 89
imp 3829 89
imp 2328 3830
imp 3831 89
imp 3832 1577
all 3833
spec 1717 267 1890
spec 3834 5 3835
spec 3816 1 3836
imp 191 1396
= 1541 5
imp 3839 89
imp 3509 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
= 2294 17
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 192 3850
imp 2292 3851
imp 3852 89
imp 3845 3853
imp 3854 89
imp 3855 89
imp 3838 3856
imp 3857 89
imp 3858 89
imp 3608 3859
imp 3860 89
subst 3861 127 0 1890 1890
mp 3798 3837 3862
subst 3782 5 0 3863 2975
imp 1693 1512
= 1030 0
imp 3866 89
imp 1762 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 1702 1780
imp 1773 3873
imp 3874 89
imp 3872 3875
imp 3876 89
imp 3877 89
imp 3865 3878
imp 3879 89
imp 3880 89
imp 1729 3881
imp 3882 89
imp 1693 1730
imp 2579 1696
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 3807
imp 3890 89
imp 3891 89
imp 3884 3892
imp 3893 89
imp 3894 89
imp 2543 3895
imp 3896 89
imp 3897 1730
spec 3834 112 3835
spec 3898 17 3899
imp 191 1730
= 3184 5
imp 3902 89
imp 2579 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
= 2294 127
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
imp 192 3913
imp 2292 3914
imp 3915 89
imp 3908 3916
imp 3917 89
imp 3918 89
imp 3901 3919
imp 3920 89
imp 3921 89
imp 2543 3922
imp 3923 89
subst 3924 127 0 1890 1890
mp 3883 3900 3925
subst 2539 0 5 3864 3926
mp 1831 1890 3927
intro 3928
mp 1774 3781 3929
intro 3930
dne 3931
mp 1831 1890 3932
intro 3933
imp 3622 3608
imp 2669 2328
all 3936
imp 2466 2409
all 3938
all 3939
spec 1722 267 1890
spec 3940 127 3941
spec 3937 5 3942
spec 3935 1 3943
mp 1830 3944 1890
mp 1728 3945 1890
subst 3782 5 0 3946 2975
imp 2592 2543
spec 3937 112 3942
spec 3948 17 3949
mp 1791 3950 1890
mp 1728 3951 1890
subst 2539 0 5 3947 3952
mp 1831 1890 3953
intro 3954
mp 3475 3934 3955
intro 3956
dne 3957
intro 3958
intro 3959
gen 3960
gen 3961
gen 3962
gen 3963
gen 3964
gen 3965
mp 1839 3474 3966
intro 3967
mp 1576 1890 1890
intro 3969
mp 1597 1890 1890
intro 3971
intro 3972
mp 1599 1890 3973
intro 3974
dne 3975
mp 1597 3970 3976
intro 3977
mp 1585 1890 1890
intro 3979
intro 3980
mp 1599 1890 3981
intro 3982
dne 3983
mp 1585 3978 3984
intro 3985
mp 1600 1890 1890
intro 3987
intro 3988
mp 1602 1890 3989
intro 3990
dne 3991
mp 1600 3986 3992
intro 3993
mp 1579 1890 1890
intro 3995
intro 3996
mp 1602 1890 3997
intro 3998
dne 3999
mp 1579 3994 4000
intro 4001
mp 1603 1890 1890
intro 4003
intro 4004
mp 1605 1890 4005
intro 4006
dne 4007
mp 1603 4002 4008
intro 4009
mp 1578 1890 1890
intro 4011
intro 4012
mp 1605 1890 4013
intro 4014
dne 4015
mp 1578 4010 4016
intro 4017
mp 1606 4018 1890
intro 4019
intro 4020
gen 4021
gen 4022
gen 4023
gen 4024
mp 1723 3968 4025
intro 4026
mp 1693 1890 1911
intro 4028
mp 1705 1890 1890
intro 4030
intro 4031
mp 1707 1890 4032
intro 4033
dne 4034
mp 1705 4029 4035
intro 4036
mp 1701 1890 1890
intro 4038
intro 4039
mp 1707 1890 4040
intro 4041
dne 4042
mp 1701 4037 4043
intro 4044
mp 1708 1890 1890
intro 4046
intro 4047
mp 1710 1890 4048
intro 4049
dne 4050
mp 1708 4045 4051
intro 4052
mp 1694 1890 1890
intro 4054
intro 4055
mp 1710 1890 4056
intro 4057
dne 4058
mp 1694 4053 4059
intro 4060
mp 1711 1890 1890
intro 4062
intro 4063
mp 1713 1890 4064
intro 4065
dne 4066
mp 1711 4061 4067
intro 4068
mp 1692 1890 1890
intro 4070
intro 4071
mp 1713 1890 4072
intro 4073
dne 4074
mp 1692 4069 4075
intro 4076
mp 1714 4077 1890
intro 4078
gen 4079
gen 4080
gen 4081
mp 1718 4027 4082
intro 4083
spec 567 5 1890
imp 1540 1542
imp 1791 4086
= 1541 584
imp 4088 89
imp 2579 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 2293 3850
imp 2292 4095
imp 4096 89
imp 4094 4097
imp 4098 89
imp 4099 89
imp 2544 4100
imp 4101 89
imp 4102 89
imp 2543 4103
imp 4104 89
imp 1762 1808
imp 4105 4106
all 4107
imp 2327 1396
imp 2597 1396
imp 1343 2345
all 4111
all 4112
imp 4113 1529
imp 4114 89
imp 4115 89
imp 247 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
= 1541 591
imp 4125 89
imp 4124 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
= 2369 17
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
imp 2641 4136
imp 2368 4137
imp 4138 89
imp 4131 4139
imp 4140 89
imp 4141 89
imp 4110 4142
imp 4143 89
imp 4144 89
imp 4109 4145
imp 4146 89
imp 2281 2282
imp 4147 4148
all 4149
all 4150
imp 2691 1543
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
= 2450 17
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 1549 4161
imp 2449 4162
imp 4163 89
imp 4156 4164
imp 4165 89
imp 4166 89
imp 1513 4167
imp 4168 89
imp 4169 89
imp 2675 4170
imp 4171 89
imp 2359 1443
imp 4172 4173
all 4174
all 4175
all 4176
spec 1571 127 1890
spec 4177 112 4178
spec 4151 17 4179
spec 4108 5 4180
spec 4087 1 4181
mp 1565 4182 1890
mp 1387 4183 1890
mp 1443 4085 4184
intro 4185
intro 4186
gen 4187
intro 4188
gen 4189
gen 4190
gen 4191
gen 4192
mp 1687 4084 4193
intro 4194
imp 3089 1840
all 4196
imp 2548 1748
all 4198
all 4199
imp 4200 2568
imp 4201 89
imp 4202 89
imp 247 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 440
all 4212
imp 4213 3521
imp 3521 4213
imp 4215 89
imp 4214 4216
imp 4217 89
imp 1819 4218
imp 4197 4219
imp 1549 4220
imp 1773 4221
imp 2281 1808
all 4223
imp 2602 2267
all 4225
all 4226
imp 4227 2622
imp 4228 89
imp 4229 89
imp 247 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 2184
all 4239
imp 4240 3542
imp 3542 4240
imp 4242 89
imp 4241 4243
imp 4244 89
imp 2299 4245
imp 4224 4246
imp 1774 4247
imp 2292 4248
all 4249
all 4173
imp 3217 2345
all 4252
all 4253
imp 4254 3237
imp 4255 89
imp 4256 89
imp 247 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4265 569
all 4266
imp 4267 3560
imp 3560 4267
imp 4269 89
imp 4268 4270
imp 4271 89
imp 2374 4272
imp 4251 4273
imp 1397 4274
imp 2368 4275
all 4276
all 4277
imp 1455 2426
all 4279
all 4280
imp 4281 1474
imp 4282 89
imp 4283 89
imp 247 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 569
all 4293
imp 4294 1491
imp 1491 4294
imp 4296 89
imp 4295 4297
imp 4298 89
imp 2455 4299
imp 3554 4300
imp 1397 4301
imp 2449 4302
all 4303
all 4304
all 4305
spec 1504 127 1890
spec 4306 112 4307
spec 4278 17 4308
spec 4250 5 4309
spec 4222 1 4310
mp 1411 4311 1890
mp 1397 4312 1890
imp 3089 1841
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 1549 1819
imp 1773 4319
imp 4320 89
imp 4318 4321
imp 4322 89
imp 4323 89
imp 1513 4324
imp 4325 89
imp 4326 89
imp 3074 4327
imp 4328 89
imp 4329 4197
imp 2281 1809
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 1774 2299
imp 2292 4336
imp 4337 89
imp 4335 4338
imp 4339 89
imp 4340 89
imp 1793 4341
imp 4342 89
imp 4343 89
imp 2248 4344
imp 4345 89
imp 4346 4224
all 4347
imp 2385 4251
all 4349
all 4350
spec 1611 127 1890
spec 4351 17 4352
spec 4348 5 4353
spec 4330 1 4354
mp 1665 4355 1890
mp 1445 4313 4356
imp 4329 4320
imp 4346 4337
all 4359
imp 2385 2376
all 4361
all 4362
spec 1616 127 1890
spec 4363 17 4364
spec 4360 5 4365
spec 4358 1 4366
mp 1665 4367 1890
mp 1411 4368 1890
mp 1397 4369 1890
mp 1451 4357 4370
mp 1492 1890 1890
intro 4372
intro 4373
mp 1495 4371 4374
intro 4375
dne 4376
mp 1487 4377 1890
mp 1491 1890 4378
intro 4379
gen 4380
mp 1667 1890 4381
intro 4382
dne 4383
intro 4384
gen 4385
intro 4386
mp 1671 1890 4387
imp 1668 89
all 4389
imp 1807 1580
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 1397 1819
imp 1773 4396
imp 4397 89
imp 4395 4398
imp 4399 89
imp 4400 89
imp 1579 4401
imp 4402 89
imp 4403 89
imp 1792 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
spec 1641 17 1890
spec 4412 1 4413
imp 1346 1529
imp 4415 89
imp 4416 89
imp 247 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 488
all 4426
mp 1493 1890 1890
intro 4428
intro 4429
mp 1495 4371 4430
intro 4431
dne 4432
imp 4329 89
all 4434
imp 4435 89
imp 4346 89
all 4437
imp 4438 89
imp 4439 2392
spec 4440 5 1890
spec 4434 1 1890
mp 1665 4442 1890
intro 4443
mp 4436 4441 4444
mp 1491 4433 4445
mp 1487 1890 4446
intro 4447
gen 4448
mp 1667 1890 4449
intro 4450
dne 4451
mp 4427 1890 4452
intro 4453
gen 4454
mp 4390 4414 4455
intro 4456
dne 4457
intro 4458
mp 1672 4388 4459
intro 4460
intro 4461
intro 4462
gen 4463
gen 4464
gen 4465
mp 1680 4195 4466
intro 4467
imp 4390 89
imp 451 4469
all 4470
all 4471
= 7 6
imp 4473 89
all 4474
imp 4475 89
= 7 168
imp 4477 89
all 4478
imp 4479 89
imp 4480 4469
imp 451 4412
all 4482
spec 4483 193 1890
spec 4481 1 4484
spec 92 193 1890
mp 4476 4485 4486
gen 4487
intro 4488
all 4481
imp 4471 4490
all 4491
= 7 0
imp 4493 89
all 4494
imp 4495 89
imp 4496 1640
all 4497
ind 4471
spec 181 1 1890
imp 97 186
imp 251 4501
= 737 5
imp 4503 89
all 4504
imp 4505 89
imp 108 4506
imp 2878 4507
all 4508
spec 125 193 1890
spec 4509 0 4510
spec 4502 1 4511
mp 4496 4512 1890
mp 97 4513 1908
mp 180 4500 4514
intro 4515
dne 4516
intro 4517
gen 4518
mp 4498 4499 4519
imp 1691 89
imp 1576 1693
imp 1577 1693
imp 251 1278
all 4524
all 4525
imp 4526 940
imp 4527 89
imp 4528 89
imp 247 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
= 64 17
imp 4538 89
imp 4537 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 1577 89
imp 4545 1595
imp 1589 4546
imp 4547 89
imp 4544 4548
imp 4549 89
imp 4550 89
imp 4523 4551
imp 4552 89
imp 4553 89
imp 4522 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
spec 4389 0 1890
imp 1691 1693
imp 191 1693
imp 251 999
all 4563
all 4564
imp 4565 940
imp 4566 89
imp 4567 89
imp 247 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
= 64 5
imp 4577 89
imp 4576 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 192 1703
imp 1646 4584
imp 4585 89
imp 4583 4586
imp 4587 89
imp 4588 89
imp 4562 4589
imp 4590 89
imp 4591 89
imp 4561 4592
imp 4593 89
spec 4557 1 1890
intro 1911
mp 4561 1890 4596
mp 4562 1890 4596
imp 251 845
all 4599
all 4600
imp 4601 291
imp 4602 89
imp 4603 89
imp 247 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 56 89
imp 4612 4613
imp 4614 89
spec 4581 51 1890
spec 302 17 1890
mp 4612 1890 4617
spec 56 1 1890
mp 56 4618 4619
intro 4620
mp 4615 4616 4621
intro 4622
mp 4583 1890 4623
intro 1890
intro 4625
mp 4585 4624 4626
intro 4627
mp 4588 4598 4628
intro 4629
mp 4591 4597 4630
intro 4631
mp 4594 4595 4632
intro 4633
mp 4559 4560 4634
intro 4635
mp 4469 1890 4636
intro 4637
imp 1807 1841
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 4321
imp 4644 89
imp 4645 89
imp 1861 4646
imp 4647 89
imp 4648 89
imp 1792 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 2281 1580
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 1397 2299
imp 2292 4663
imp 4664 89
imp 4662 4665
imp 4666 89
imp 4667 89
imp 1579 4668
imp 4669 89
imp 4670 89
imp 2248 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 495 4679
spec 4680 1 1890
+ 234 1
= 4682 17
imp 4683 89
all 4684
imp 4685 89
= 7 234
imp 4687 89
all 4688
imp 4689 89
* 51 17
s 4691
= 169 4692
imp 4693 89
all 4694
imp 4695 89
+ 4692 1
= 4697 5
imp 4698 89
all 4699
imp 4700 89
imp 4701 186
imp 4696 4702
s 55
spec 4509 4704 4510
spec 4703 5 4705
= 193 4704
= 6 1
imp 4708 186
spec 110 193 1890
spec 4709 4704 4710
= 1 234
= 234 1
+ 1 51
spec 15 1 1890
spec 14 51 4715
= 1 2037
= 2037 1
+ 1 0
s 4719
= 2077 193
add0 1
law 4722
refl 4720
law 4724
subst 4721 4719 1 4723 4725
addS 1 0
law 4727
subst 4718 4720 193 4726 4728
refl 4714
law 4730
subst 4717 4714 193 4729 4731
= 234 193
refl 4704
law 4734
subst 4733 55 1 4619 4735
subst 4713 193 4714 4732 4736
subst 4713 4714 304 4716 4737
subst 4712 4704 304 4738 4735
subst 4708 4714 304 4716 4732
subst 4708 304 4704 4739 4740
mp 4707 4711 4741
mp 4690 4706 4742
* 127 5
+ 4744 1
= 4745 17
imp 4746 89
all 4747
imp 4748 89
= 4682 4744
imp 4750 89
all 4751
imp 4752 89
* 267 17
= 4697 4754
imp 4755 89
all 4756
imp 4757 89
+ 4754 1
= 4759 5
imp 4760 89
all 4761
imp 4762 89
imp 4763 4701
imp 4758 4764
* 51 112
s 4766
+ 4767 1
= 4768 17
imp 4769 89
all 4770
imp 4771 89
= 4768 5
imp 4773 89
all 4774
imp 4775 89
imp 108 4776
imp 4772 4777
all 4778
spec 125 4704 1890
spec 4779 326 4780
spec 4765 5 4781
* 267 5
= 4697 4783
imp 4784 89
all 4785
imp 4786 89
imp 108 4787
imp 313 4788
imp 1411 4789
* 584 5
= 4697 4791
imp 4792 89
all 4793
imp 4794 89
imp 108 4795
imp 313 4796
imp 1773 4797
all 4798
= 4697 148
imp 4800 89
all 4801
imp 4802 89
imp 108 4803
imp 313 4804
imp 1646 4805
all 4806
all 4807
spec 1633 51 1890
spec 4808 112 4809
spec 4799 1 4810
spec 4790 1 4811
imp 1576 89
imp 2392 89
= 7 267
imp 4815 89
all 4816
imp 4817 89
imp 4814 4818
spec 631 112 1890
spec 4819 51 4820
mp 4813 4821 1890
mp 1589 4812 4822
= 1590 0
mul0 112
law 4825
subst 4824 0 1 2987 4826
= 1 4744
refl 326
law 4829
subst 4828 326 5 1890 4830
subst 2970 326 0 4827 4831
mp 1577 1890 4832
intro 4833
mp 191 4834 1912
intro 4835
mp 1903 1909 4836
mp 317 4823 4837
spec 92 1 1890
mp 92 4838 4839
mp 4753 4782 4840
= 4744 1
imp 4842 4763
spec 110 326 1890
spec 4843 5 4844
mp 1254 4845 1890
mp 4749 4841 4846
mp 4686 4743 4847
mp 451 4681 4848
imp 4439 89
all 4850
imp 4851 89
imp 2359 2283
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 2293 2374
imp 2368 4858
imp 4859 89
imp 4857 4860
imp 4861 89
imp 4862 89
imp 2250 4863
imp 4864 89
imp 4865 89
imp 2328 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 2440 2635
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 2641 2455
imp 2449 4880
imp 4881 89
imp 4879 4882
imp 4883 89
imp 4884 89
imp 2656 4885
imp 4886 89
imp 4887 89
imp 2409 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
= 371 0
imp 2327 4897
imp 2249 4897
= 169 2606
imp 4900 89
all 4901
imp 4902 89
imp 4903 2345
all 4904
all 4905
* 2114 5
s 4907
= 737 4908
imp 4909 89
all 4910
imp 4911 89
* 1 4908
+ 4913 112
= 17 4914
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 4912 4919
imp 4920 89
imp 4921 89
imp 4906 4922
imp 4923 89
imp 4924 89
imp 247 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 2283
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 4860
imp 4939 89
imp 4940 89
imp 4899 4941
imp 4942 89
imp 4943 89
imp 4898 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
spec 4894 168 1890
= 168 0
imp 2247 4951
imp 1730 4951
= 169 2552
imp 4954 89
all 4955
imp 4956 89
imp 4957 2267
all 4958
all 4959
* 1199 5
s 4961
= 737 4962
imp 4963 89
all 4964
imp 4965 89
* 1 4962
+ 4967 112
= 17 4968
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
imp 4966 4973
imp 4974 89
imp 4975 89
imp 4960 4976
imp 4977 89
imp 4978 89
imp 247 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 3107
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 1774 3850
imp 2292 4993
imp 4994 89
imp 4992 4995
imp 4996 89
imp 4997 89
imp 4953 4998
imp 4999 89
imp 5000 89
imp 4952 5001
imp 5002 89
spec 4947 5 1890
mp 2247 1890 1890
intro 5005
dne 5006
intro 5007
mp 4952 1890 5008
mp 1730 1890 1890
intro 5010
dne 5011
intro 5012
mp 4953 1890 5013
imp 1150 1748
all 5015
all 5016
* 112 795
s 5018
+ 5019 1
= 5020 1156
imp 5021 89
all 5022
imp 5023 89
+ 1161 5018
= 17 5025
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
imp 5024 5030
imp 5031 89
imp 5032 89
imp 5017 5033
imp 5034 89
imp 5035 89
imp 247 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
* 1 584
* 5045 5
= 5046 127
imp 5047 89
imp 5044 5048
imp 5049 89
spec 4990 5045 1890
* 112 1412
s 5052
+ 5053 1
= 5054 4962
imp 5055 89
all 5056
imp 5057 89
+ 4967 5052
= 17 5059
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
imp 5058 5064
imp 5065 89
imp 5066 89
imp 4960 5067
imp 5068 89
imp 5069 89
imp 247 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 3509 5078
imp 755 2345
all 5080
all 5081
imp 5082 849
imp 5083 89
imp 5084 89
imp 247 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 865 2345
all 5094
all 5095
* 112 1732
s 5097
+ 5098 1
= 5099 874
imp 5100 89
all 5101
imp 5102 89
+ 879 5097
= 17 5104
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 5103 5109
imp 5110 89
imp 5111 89
imp 5096 5112
imp 5113 89
imp 5114 89
imp 247 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 5093 5123
all 5124
spec 902 584 1890
spec 5125 17 5126
spec 5079 1 5127
mp 1807 5128 1890
mp 5044 1890 5129
* 830 17
= 5131 1
* 584 64
* 5 17
* 591 5134
= 5135 1
* 584 112
= 5135 2294
refl 5133
law 5139
subst 5138 64 112 1890 5140
subst 5136 5137 127 1890 5141
* 1 909
= 1 5135
* 1 4791
* 591 17
* 5 5146
= 5147 59
* 1 591
= 2294 5149
spec 66 584 1890
spec 5150 5 5151
refl 5145
law 5153
subst 5148 4791 909 5152 5154
* 830 1
* 5 2294
= 5156 5157
spec 86 1 1890
spec 85 584 5159
spec 5158 5 5160
* 1775 5
* 591 5
* 5163 17
= 5164 1541
spec 5150 1 5151
refl 5162
law 5167
subst 5165 1775 5045 5166 5168
= 1 5164
* 5163 1
* 591 59
= 5171 5172
* 762 5
* 5174 1
* 762 59
= 5175 5176
all 5177
spec 86 584 1890
spec 5178 1 5179
spec 5173 5 5180
subst 5170 5162 5133 5181 5168
subst 5136 5162 5046 5169 5182
subst 5136 5046 5145 5161 5183
subst 5136 5145 5143 5155 5184
subst 5144 5133 5143 5185 5140
subst 5132 5145 5143 5155 5161
subst 5132 5143 5133 5186 5187
subst 5132 5133 127 5142 5188
mp 5047 5130 5189
intro 5190
mp 5050 5051 5191
intro 5192
mp 4992 1890 5193
mp 2292 1890 1890
= 267 1
= 2294 0
mul0 584
law 5198
subst 5197 0 112 2529 5199
* 591 127
= 1 5201
refl 5137
law 5203
subst 5202 5137 127 1890 5204
subst 5196 5137 0 5200 5205
mp 1730 1890 5206
intro 5207
mp 1549 5195 5208
intro 5209
intro 5210
mp 4994 5194 5211
intro 5212
mp 4997 5014 5213
intro 5214
mp 5000 5009 5215
intro 5216
mp 5003 5004 5217
intro 5218
mp 4949 4950 5219
intro 5220
intro 5221
mp 1443 1890 1890
intro 5223
intro 5224
mp 4391 1890 5225
intro 5226
dne 5227
mp 1443 5222 5228
intro 5229
mp 1807 1890 1890
intro 5231
intro 5232
mp 4391 1890 5233
intro 5234
dne 5235
mp 1807 5230 5236
intro 5237
mp 4392 5238 1890
mp 4896 1890 5239
intro 5240
gen 5241
mp 4394 1890 5242
intro 5243
dne 5244
intro 5245
mp 4397 1890 1890
intro 5247
intro 5248
mp 4399 1890 5249
intro 5250
dne 5251
mp 4397 5246 5252
intro 5253
mp 4395 1890 1890
intro 5255
intro 5256
mp 4399 1890 5257
intro 5258
dne 5259
mp 4395 5254 5260
intro 5261
mp 4400 1890 1890
intro 5263
intro 5264
mp 4402 1890 5265
intro 5266
dne 5267
mp 4400 5262 5268
intro 5269
mp 4402 1890 3997
intro 5271
dne 5272
mp 1579 5270 5273
intro 5274
mp 4403 1890 1890
intro 5276
intro 5277
mp 4405 1890 5278
intro 5279
dne 5280
mp 4403 5275 5281
intro 5282
mp 1792 1890 1890
intro 5284
intro 5285
mp 4405 1890 5286
intro 5287
dne 5288
mp 1792 5283 5289
intro 5290
mp 4406 5291 1890
mp 4874 1890 5292
intro 5293
gen 5294
mp 4408 1890 5295
intro 5296
dne 5297
mp 4852 1890 5298
intro 5299
gen 5300
mp 4411 4849 5301
intro 5302
dne 5303
mp 4657 1890 5304
intro 5305
gen 5306
mp 1256 1890 5307
intro 5308
dne 5309
mp 4469 1890 5310
intro 5311
mp 1703 4638 5312
intro 5313
dne 5314
mp 4469 1890 5315
intro 5316
mp 191 1890 1890
intro 5318
dne 5319
intro 5320
intro 5321
mp 4585 4624 5322
intro 5323
mp 4588 4598 5324
intro 5325
mp 4591 4597 5326
intro 5327
mp 4594 4595 5328
intro 5329
mp 4559 4560 5330
intro 5331
mp 4469 1890 5332
intro 5333
mp 192 5317 5334
intro 5335
dne 5336
mp 4469 1890 5337
intro 5338
= 232 51
imp 5340 89
all 5341
imp 5342 89
spec 181 51 1890
imp 707 1198
imp 1589 5345
= 232 17
imp 5347 89
all 5348
imp 5349 89
imp 108 1198
imp 5350 5351
all 5352
spec 125 231 1890
spec 5353 17 5354
spec 5346 51 5355
mp 1646 5356 1890
mp 1691 5357 1890
mp 5343 5344 5358
intro 5359
dne 5360
intro 5361
intro 5362
mp 4585 4624 5363
intro 5364
mp 4588 4598 5365
intro 5366
mp 4591 4597 5367
intro 5368
mp 4594 4595 5369
intro 5370
mp 4559 4560 5371
intro 5372
mp 4469 1890 5373
intro 5374
mp 4521 5339 5375
intro 5376
dne 5377
intro 5378
= 7 127
imp 5380 89
all 5381
imp 5382 89
imp 5383 4679
spec 5384 1 1890
imp 121 186
imp 812 5386
spec 4509 5 4510
spec 5387 17 5388
mp 451 5389 1890
= 737 6
imp 5391 89
all 5392
imp 5393 89
imp 5394 121
spec 340 5 1890
spec 5395 17 5396
mp 658 5397 1890
mp 447 5390 5398
mp 495 5385 5399
intro 5400
gen 5401
mp 4483 5379 5402
intro 5403
gen 5404
intro 5405
gen 5406
mp 4492 4520 5407
mp 4472 4489 5408
gen 5409
mp 1642 4468 5410
intro 5411
* 633 17
+ 5413 1
= 5414 148
imp 5415 89
all 5416
imp 5417 89
= 1623 5413
imp 5419 89
all 5420
imp 5421 89
* 635 112
= 1303 5423
imp 5424 89
all 5425
imp 5426 89
+ 5423 1
= 5428 5
imp 5429 89
all 5430
imp 5431 89
= 1303 5
imp 5433 89
all 5434
imp 5435 89
imp 5432 5436
imp 5427 5437
* 584 127
s 5439
+ 5440 1
= 5441 17
imp 5442 89
all 5443
imp 5444 89
= 5441 5
imp 5446 89
all 5447
imp 5448 89
imp 108 5449
imp 5445 5450
all 5451
s 148
spec 125 5453 1890
spec 5452 2203 5454
spec 5438 70 5455
+ 146 51
+ 5457 1
= 5458 5413
imp 5459 89
all 5460
imp 5461 89
= 1623 5457
imp 5463 89
all 5464
imp 5465 89
+ 1301 51
= 1303 5467
imp 5468 89
all 5469
imp 5470 89
+ 5467 1
= 5472 5
imp 5473 89
all 5474
imp 5475 89
imp 5476 5436
imp 5471 5477
+ 148 51
spec 5452 5479 5454
spec 5478 2203 5480
= 5453 5479
= 1622 1
imp 5483 5436
spec 110 5453 1890
spec 5484 5479 5485
+ 51 1182
= 1 5457
= 5457 1
+ 1182 51
* 17 127
+ 5491 1
+ 1 5491
= 5492 5493
spec 15 1182 1890
spec 5494 51 5495
= 5457 4714
= 1590 3184
spec 66 112 1890
spec 5498 5 5499
refl 5479
law 5501
subst 5497 148 1182 5500 5502
subst 5489 5490 5487 5496 5503
subst 5488 5479 5487 5504 5502
s 1182
+ 5491 51
= 1 5507
= 5507 1
+ 1182 0
s 5510
+ 5491 0
s 5512
= 5513 193
add0 1182
law 5515
refl 5511
law 5517
subst 5514 5510 1182 5516 5518
addS 1182 0
law 5520
subst 5509 5511 5506 5519 5521
refl 5490
law 5523
subst 5508 5490 5506 5522 5524
= 1622 193
refl 5453
law 5527
subst 5526 148 1182 5500 5528
subst 5483 5506 5490 5525 5529
subst 5483 5490 5487 5496 5530
subst 5483 5487 5479 5505 5531
mp 5482 5486 5532
mp 5466 5481 5533
+ 146 17
+ 5535 1
= 5536 5413
imp 5537 89
all 5538
imp 5539 89
= 5458 5535
imp 5541 89
all 5542
imp 5543 89
+ 1301 112
= 5472 5545
imp 5546 89
all 5547
imp 5548 89
+ 5545 1
= 5550 5
imp 5551 89
all 5552
imp 5553 89
imp 5554 5476
imp 5549 5555
+ 5439 51
+ 5557 1
= 5558 17
imp 5559 89
all 5560
imp 5561 89
= 5558 5
imp 5563 89
all 5564
imp 5565 89
imp 108 5566
imp 5562 5567
all 5568
+ 148 5
spec 125 5479 1890
spec 5569 5570 5571
spec 5556 2203 5572
= 147 146
imp 5574 89
all 5575
imp 5576 89
+ 1301 1
= 5578 1301
imp 5579 89
all 5580
imp 5581 89
+ 1301 5
= 5472 5583
imp 5584 89
all 5585
imp 5586 89
imp 317 5587
imp 5582 5588
+ 5439 1
= 5590 5439
imp 5591 89
all 5592
imp 5593 89
+ 5439 17
+ 5595 1
+ 5439 5
= 5596 5597
imp 5598 89
all 5599
imp 5600 89
imp 108 5601
imp 5594 5602
all 5603
* 591 267
+ 5605 1
= 5606 112
imp 5607 89
all 5608
imp 5609 89
+ 5605 17
+ 5611 1
= 5612 135
imp 5613 89
all 5614
imp 5615 89
imp 108 5616
imp 5610 5617
all 5618
all 5619
spec 144 148 1890
spec 5620 148 5621
spec 5604 51 5622
spec 5589 5 5623
spec 92 148 1890
mp 5577 5624 5625
mp 313 5626 1890
mp 5544 5573 5627
= 5570 2203
= 5535 1
imp 5630 5554
spec 110 5570 1890
spec 5631 2203 5632
+ 5 1182
= 1 5413
= 5413 1
* 2879 5
* 2885 17
= 5638 1
+ 233 148
+ 4691 146
= 5641 1
+ 5 148
+ 17 146
= 5644 25
refl 5643
law 5646
subst 5645 148 1182 5500 5647
+ 1 146
= 5641 5649
spec 56 5 1890
refl 5640
law 5652
subst 5650 233 5 5651 5653
subst 5642 5643 5634 5648 5654
* 2885 1
+ 55 1590
= 5656 5657
* 1994 1
+ 55 59
= 5659 5660
all 5661
spec 80 51 1890
spec 5662 112 5663
spec 5658 5 5664
subst 5639 5640 5634 5655 5665
= 5413 1541
= 633 1
+ 1 127
= 128 5669
spec 15 112 1890
spec 5670 51 5671
+ 127 51
= 1 5673
= 5673 1
+ 127 0
s 5676
= 5677 193
add0 112
law 5679
refl 2929
law 5681
subst 5678 2928 112 5680 5682
addS 112 0
law 5684
subst 5675 2929 371 5683 5685
refl 2925
law 5687
subst 5674 2925 371 5686 5688
subst 5668 2925 2879 5672 5689
refl 2203
law 5691
subst 5667 371 2879 5690 5692
subst 5636 5637 5634 5666 5693
subst 5635 2203 5634 5694 5692
+ 1182 5
spec 5494 5 5495
= 5535 42
refl 5570
law 5699
subst 5698 148 1182 5500 5700
subst 5630 5696 5634 5697 5701
subst 5630 5634 2203 5695 5702
mp 5629 5633 5703
mp 5540 5628 5704
mp 5462 5534 5705
mp 5422 5456 5706
= 5428 4744
imp 5708 89
all 5709
imp 5710 89
imp 121 5711
imp 2492 5712
= 2501 267
imp 5714 89
all 5715
imp 5716 89
* 861 17
+ 5718 1
= 5719 4783
imp 5720 89
all 5721
imp 5722 89
imp 108 5723
imp 5717 5724
all 5725
+ 1146 1
= 5727 112
imp 5728 89
all 5729
imp 5730 89
* 1146 17
+ 5732 1
= 5733 148
imp 5734 89
all 5735
imp 5736 89
imp 108 5737
imp 5731 5738
all 5739
all 5740
spec 157 371 1890
spec 5741 17 5742
spec 5726 5 5743
spec 5713 1 5744
mp 1621 5745 1890
mp 108 5746 1890
mp 5418 5707 5747
intro 5748
intro 5749
intro 5750
gen 5751
gen 5752
gen 5753
gen 5754
mp 1634 5412 5755
intro 5756
mp 1589 1890 1890
mp 1397 5758 1890
intro 5759
mp 1597 5760 3976
intro 5761
mp 1585 5762 3984
intro 5763
mp 1600 5764 3992
intro 5765
mp 1579 5766 4000
intro 5767
mp 1603 5768 4008
intro 5769
mp 1578 5770 4016
intro 5771
mp 1606 5772 1890
intro 5773
intro 5774
intro 5775
gen 5776
gen 5777
gen 5778
gen 5779
mp 1617 5757 5780
intro 5781
intro 4184
gen 5783
intro 5784
gen 5785
gen 5786
gen 5787
gen 5788
mp 1612 5782 5789
intro 5790
= 5134 127
imp 1516 1362
imp 5793 89
imp 5794 89
imp 247 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
= 634 1460
imp 5804 89
all 5805
imp 5806 89
+ 1465 127
= 17 5808
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
imp 5807 5813
imp 5814 89
imp 5815 89
imp 1751 5816
imp 5817 89
imp 5818 89
imp 247 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 1762 104
imp 5827 5828
= 634 2554
imp 5830 89
all 5831
imp 5832 89
+ 2559 127
= 17 5834
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 5833 5839
imp 5840 89
imp 5841 89
imp 2551 5842
imp 5843 89
imp 5844 89
imp 247 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 2579 104
imp 5853 5854
all 5855
imp 2348 1054
imp 5857 89
imp 5858 89
imp 247 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 2359 104
imp 5867 5868
all 5869
all 5870
spec 1070 267 1890
spec 5871 112 5872
spec 5856 1 5873
spec 5829 5 5874
mp 1540 5875 1890
mp 5803 5876 1890
subst 1763 1 5 5877 1890
intro 5878
mp 1542 1890 1890
intro 5880
intro 5881
mp 1544 1890 5882
intro 5883
dne 5884
mp 1542 5879 5885
intro 5886
mp 1540 1890 1890
intro 5888
intro 5889
mp 1544 1890 5890
intro 5891
dne 5892
mp 1540 5887 5893
intro 5894
mp 1545 5895 1890
mp 5792 1890 5896
intro 5897
gen 5898
mp 1547 1890 5899
intro 5900
dne 5901
intro 5902
mp 1556 1890 1890
intro 5904
intro 5905
mp 1558 1890 5906
intro 5907
dne 5908
mp 1556 5903 5909
intro 5910
mp 1548 1890 1890
intro 5912
intro 5913
mp 1558 1890 5914
intro 5915
dne 5916
mp 1548 5911 5917
intro 5918
mp 1559 1890 1890
intro 5920
intro 5921
mp 1561 1890 5922
intro 5923
dne 5924
mp 1559 5919 5925
intro 5926
mp 1513 1890 1890
intro 5928
intro 5929
mp 1561 1890 5930
intro 5931
dne 5932
mp 1513 5927 5933
intro 5934
mp 1562 1890 1890
intro 5936
intro 5937
mp 1564 1890 5938
intro 5939
dne 5940
mp 1562 5935 5941
intro 5942
mp 1511 1890 1890
intro 5944
intro 5945
mp 1564 1890 5946
intro 5947
dne 5948
mp 1511 5943 5949
intro 5950
mp 1565 5951 1890
intro 5952
intro 5953
gen 5954
gen 5955
gen 5956
gen 5957
gen 5958
mp 1572 5791 5959
intro 5960
imp 1442 89
all 5962
imp 755 1748
all 5964
all 5965
imp 5966 849
imp 5967 89
imp 5968 89
imp 247 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
spec 907 127 1890
spec 5980 5 5981
imp 4211 89
all 5983
imp 755 2267
all 5985
all 5986
imp 5987 849
imp 5988 89
imp 5989 89
imp 247 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
spec 907 267 1890
spec 6001 127 6002
* 17 591
* 6004 1
= 6005 267
imp 6006 89
all 6007
imp 6008 89
* 17 112
= 6005 6010
imp 6011 89
all 6012
imp 6013 89
* 112 762
* 6015 1
= 6016 148
imp 6017 89
all 6018
imp 6019 89
imp 6020 2373
imp 1397 6021
* 146 1
= 6023 4744
imp 6024 89
all 6025
imp 6026 89
imp 6027 1249
imp 1549 6028
all 6029
spec 1406 5 1890
spec 6030 584 6031
spec 6022 17 6032
subst 3782 5 0 1890 2975
spec 49 17 1890
subst 3866 0 5 6034 6035
= 1 6010
refl 5134
law 6038
subst 6037 5134 127 1890 6039
subst 5196 5134 0 6036 6040
mp 1730 1890 6041
intro 6042
mp 4545 6033 6043
= 6016 5
imp 6045 89
all 6046
imp 6047 89
subst 6048 127 5134 6040 1890
mp 6014 6044 6049
mp 3139 1890 6050
intro 6051
= 6005 5
imp 6053 89
all 6054
imp 6055 89
= 6016 17
imp 6057 89
all 6058
imp 6059 89
imp 1249 6048
imp 6060 6061
* 127 795
* 6063 1
= 6064 17
imp 6065 89
all 6066
imp 6067 89
= 6064 5
imp 6069 89
all 6070
imp 6071 89
imp 1249 6072
imp 6068 6073
all 6074
spec 1261 909 1890
spec 6075 1 6076
spec 6062 127 6077
imp 4957 1748
all 6079
all 6080
s 6063
+ 6082 1
= 6083 4962
imp 6084 89
all 6085
imp 6086 89
+ 4967 6063
= 17 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 6087 6093
imp 6094 89
imp 6095 89
imp 6081 6096
imp 6097 89
imp 6098 89
imp 247 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
= 634 584
imp 6108 89
all 6109
imp 6110 89
= 2488 591
imp 6112 89
all 6113
imp 6114 89
imp 4903 2267
all 6116
all 6117
* 267 1412
s 6119
+ 6120 1
= 6121 4908
imp 6122 89
all 6123
imp 6124 89
+ 4913 6119
= 17 6126
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
imp 6125 6131
imp 6132 89
imp 6133 89
imp 6118 6134
imp 6135 89
imp 6136 89
imp 247 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 4238 6048
imp 6145 6146
imp 6115 6147
= 2501 762
imp 6149 89
all 6150
imp 6151 89
= 169 3221
imp 6153 89
all 6154
imp 6155 89
imp 6156 2345
all 6157
all 6158
s 2552
* 6160 5
s 6161
= 634 6162
imp 6163 89
all 6164
imp 6165 89
* 1 6162
+ 6167 127
= 17 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6166 6173
imp 6174 89
imp 6175 89
imp 6159 6176
imp 6177 89
imp 6178 89
imp 247 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 4265 1249
imp 6187 6188
imp 6152 6189
all 6190
s 1732
= 169 6192
imp 6193 89
all 6194
imp 6195 89
imp 6196 2426
all 6197
all 6198
s 2606
* 6200 5
s 6201
= 634 6202
imp 6203 89
all 6204
imp 6205 89
* 1 6202
+ 6207 127
= 17 6208
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
imp 6206 6213
imp 6214 89
imp 6215 89
imp 6199 6216
imp 6217 89
imp 6218 89
imp 247 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 2440 1249
imp 6227 6228
imp 5731 6229
all 6230
all 6231
imp 2759 1362
imp 6233 89
imp 6234 89
imp 247 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 2814 1249
imp 6243 6244
imp 132 6245
all 6246
all 6247
all 6248
spec 1394 584 1890
spec 6249 371 6250
spec 6232 267 6251
spec 6191 909 6252
spec 6148 1 6253
= 1724 127
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
spec 3602 112 3603
mp 6259 6260 1890
mp 6111 6254 6261
imp 3078 1362
imp 6263 89
imp 6264 89
imp 247 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
= 5054 4908
imp 6274 89
all 6275
imp 6276 89
+ 4913 5052
= 17 6278
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
imp 6277 6283
imp 6284 89
imp 6285 89
imp 6118 6286
imp 6287 89
imp 6288 89
imp 247 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 3167 6297
spec 5125 112 5126
spec 6298 5 6299
mp 6273 6300 1890
mp 6107 6262 6301
mp 4211 6302 1890
mp 6056 6078 6303
spec 4239 1 1890
mp 4211 6305 1890
mp 440 6304 6306
mp 6009 6052 6307
intro 6308
imp 3167 1763
spec 6310 5 1890
mp 6273 6311 1890
mp 5792 6309 6312
mp 89 1890 6313
intro 6314
gen 6315
mp 5984 6003 6316
intro 6317
dne 6318
mp 89 1890 6319
intro 6320
gen 6321
mp 5963 5982 6322
intro 6323
dne 6324
intro 6325
dne 6326
intro 6327
mp 1492 1890 6328
imp 3089 89
all 6330
spec 6001 17 6002
= 70 267
imp 6333 89
all 6334
imp 6335 89
= 1590 17
imp 6337 89
all 6338
imp 6339 89
imp 1249 1594
imp 6340 6341
all 6342
spec 1261 5 1890
spec 6343 1 6344
spec 1259 127 6345
imp 4200 5842
imp 6347 89
imp 6348 89
imp 247 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
= 2243 267
imp 6358 89
all 6359
imp 6360 89
= 2488 2608
imp 6362 89
all 6363
imp 6364 89
+ 2613 267
= 17 6366
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 6365 6371
imp 6372 89
imp 6373 89
imp 4227 6374
imp 6375 89
imp 6376 89
imp 247 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 3167 1257
imp 6385 6386
imp 6361 6387
= 2323 584
imp 6389 89
all 6390
imp 6391 89
= 634 3223
imp 6393 89
all 6394
imp 6395 89
+ 3228 127
= 17 6397
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
imp 6396 6402
imp 6403 89
imp 6404 89
imp 4254 6405
imp 6406 89
imp 6407 89
imp 247 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 2548 2345
all 6417
all 6418
imp 6419 2568
imp 6420 89
imp 6421 89
imp 247 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 1249
imp 6416 6431
imp 6392 6432
all 6433
= 2404 112
imp 6435 89
all 6436
imp 6437 89
= 169 2329
imp 6439 89
all 6440
imp 6441 89
imp 6442 2426
all 6443
all 6444
* 6192 5
s 6446
= 634 6447
imp 6448 89
all 6449
imp 6450 89
* 1 6447
+ 6452 127
= 17 6453
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
imp 6451 6458
imp 6459 89
imp 6460 89
imp 6445 6461
imp 6462 89
imp 6463 89
imp 247 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6472 6228
imp 6438 6473
all 6474
all 6475
spec 6249 267 6250
spec 6476 112 6477
spec 6434 5 6478
spec 6388 1 6479
mp 6258 6480 1890
mp 6357 6481 1890
mp 3089 6482 1890
mp 1249 6346 6483
spec 438 17 1890
spec 6310 1 1890
mp 3089 6486 1890
mp 1542 6485 6487
intro 6488
mp 440 6484 6489
mp 6336 1890 6490
intro 6491
gen 6492
mp 6331 6332 6493
intro 6494
dne 6495
intro 6496
gen 6497
intro 6498
mp 1493 6329 6499
intro 6500
intro 6501
intro 6502
intro 6503
intro 6504
gen 6505
gen 6506
gen 6507
gen 6508
gen 6509
mp 1505 5961 6510
intro 6511
spec 328 1 1890
= 127 193
imp 6514 89
all 6515
spec 198 112 1890
mp 1549 6517 1890
= 148 17
* 148 193
= 6520 220
* 146 193
* 112 193
= 6522 6523
= 146 112
imp 6524 6525
* 1301 193
= 6527 221
= 1301 5
imp 6528 6529
all 6530
spec 229 148 1890
spec 6531 17 6532
spec 6526 1 6533
= 6023 326
* 146 267
= 6536 1
* 127 112
* 6538 5
* 267 127
* 6540 17
= 6541 1
* 1 267
= 1446 6543
spec 66 127 1890
spec 6544 17 6545
subst 6542 146 5491 6546 1890
* 112 127
* 5 6548
= 1 6541
* 6548 5
* 127 267
* 6552 17
= 6553 1
* 5 127
* 112 6555
* 17 267
* 127 6557
= 6558 1
* 1182 127
* 5491 1
* 17 1590
= 6561 6562
* 148 1
* 112 59
= 6564 6565
all 6566
spec 86 5 1890
spec 6567 112 6568
spec 6563 127 6569
* 148 127
= 6536 6543
refl 6571
law 6573
subst 6572 148 1182 5500 6574
= 1 6536
* 127 70
= 6023 6577
* 4783 1
* 267 59
= 6579 6580
all 6581
spec 86 112 1890
spec 6582 5 6583
spec 6578 127 6584
subst 6576 6571 6556 6585 6574
subst 6559 6571 6560 6575 6586
subst 6559 6560 6549 6570 6587
* 112 4744
* 127 4754
= 6590 1590
spec 6544 5 6545
refl 6589
law 6593
subst 6591 4744 6555 6592 6594
* 6552 1
* 127 1446
= 6596 6597
spec 6582 127 6583
spec 6598 5 6599
subst 6554 6589 6556 6595 6600
subst 6554 6556 6549 6588 6601
= 6541 1541
spec 6544 112 6545
refl 6539
law 6605
subst 6603 6538 6548 6604 6606
subst 6542 6551 6549 6602 6607
subst 6550 6539 6549 6608 6606
subst 6537 6560 6549 6570 6575
subst 6537 6549 6539 6609 6610
subst 6537 6539 5491 6547 6611
subst 6535 127 193 1890 6612
mp 6521 6534 6613
mp 6519 1890 6614
intro 6615
gen 6616
mp 6516 6518 6617
intro 6618
dne 6619
mp 1246 6513 6620
intro 6621
mp 330 1890 6622
intro 6623
gen 6624
mp 1401 1890 6625
intro 6626
dne 6627
intro 6628
intro 6629
gen 6630
gen 6631
gen 6632
mp 1407 6512 6633
intro 6634
spec 6001 1 6002
= 1590 112
imp 6637 89
all 6638
imp 6639 89
= 2488 1460
imp 6641 89
all 6642
imp 6643 89
+ 1465 267
= 17 6645
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
imp 6644 6650
imp 6651 89
imp 6652 89
imp 1751 6653
imp 6654 89
imp 6655 89
imp 247 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
s 5137
+ 6665 1
= 6666 1460
imp 6667 89
all 6668
imp 6669 89
+ 1465 5137
= 17 6671
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
imp 6670 6676
imp 6677 89
imp 6678 89
imp 1751 6679
imp 6680 89
imp 6681 89
imp 247 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
s 5201
+ 6691 1
= 6692 2554
imp 6693 89
all 6694
imp 6695 89
+ 2559 5201
= 17 6697
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
imp 6696 6702
imp 6703 89
imp 6704 89
imp 2551 6705
imp 6706 89
imp 6707 89
imp 247 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 2579 4842
imp 6716 6717
= 634 2608
imp 6719 89
all 6720
imp 6721 89
+ 2613 127
= 17 6723
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
imp 6722 6728
imp 6729 89
imp 6730 89
imp 2605 6731
imp 6732 89
imp 6733 89
imp 247 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 2633 104
imp 6742 6743
all 6744
imp 2429 1054
imp 6746 89
imp 6747 89
imp 247 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 2440 104
imp 6756 6757
all 6758
all 6759
spec 1070 584 1890
spec 6760 127 6761
spec 6745 326 6762
spec 6718 17 6763
imp 583 2267
all 6765
all 6766
= 6692 2204
imp 6768 89
all 6769
imp 6770 89
+ 2209 5201
= 17 6772
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
imp 6771 6777
imp 6778 89
imp 6779 89
imp 6767 6780
imp 6781 89
imp 6782 89
imp 247 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
+ 1732 591
= 169 6792
imp 6793 89
all 6794
imp 6795 89
imp 6796 2267
all 6797
all 6798
* 591 112
s 6800
+ 6801 1
+ 795 267
s 6803
* 6804 5
s 6805
= 6802 6806
imp 6807 89
all 6808
imp 6809 89
* 1 6806
+ 6811 6800
= 17 6812
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
imp 6810 6817
imp 6818 89
imp 6819 89
imp 6799 6820
imp 6821 89
imp 6822 89
imp 247 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 2281 6831
+ 2251 584
= 169 6833
imp 6834 89
all 6835
imp 6836 89
imp 6837 2345
all 6838
all 6839
* 762 112
s 6841
+ 6842 1
+ 1412 127
s 6844
* 6845 5
s 6846
= 6843 6847
imp 6848 89
all 6849
imp 6850 89
* 1 6847
+ 6852 6841
= 17 6853
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
imp 6851 6858
imp 6859 89
imp 6860 89
imp 6840 6861
imp 6862 89
imp 6863 89
imp 247 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 5093 6872
all 6873
= 2501 2554
imp 6875 89
all 6876
imp 6877 89
+ 2559 584
= 17 6879
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 6878 6884
imp 6885 89
imp 6886 89
imp 4200 6887
imp 6888 89
imp 6889 89
imp 247 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 755 2426
all 6899
all 6900
imp 6901 849
imp 6902 89
imp 6903 89
imp 247 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
+ 2329 584
= 169 6913
imp 6914 89
all 6915
imp 6916 89
imp 6917 2426
all 6918
all 6919
+ 1732 127
s 6921
* 6922 5
s 6923
= 1303 6924
imp 6925 89
all 6926
imp 6927 89
* 1 6924
+ 6929 1301
= 17 6930
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
imp 6928 6935
imp 6936 89
imp 6937 89
imp 6920 6938
imp 6939 89
imp 6940 89
imp 247 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6912 6949
all 6950
all 6951
imp 4238 6952
imp 755 2756
all 6954
all 6955
imp 6956 849
imp 6957 89
imp 6958 89
imp 247 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 1297 2756
all 6968
all 6969
imp 6970 1321
imp 6971 89
imp 6972 89
imp 247 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 6967 6981
all 6982
all 6983
imp 5093 6984
all 6985
spec 1338 584 1890
spec 6986 267 6987
spec 6953 112 6988
mp 6898 6989 1890
spec 6874 5 6990
spec 6832 1 6991
mp 5977 6992 1890
subst 6791 547 127 1890 6993
mp 6690 6764 6994
mp 6664 6995 1890
= 326 326
= 1590 4744
imp 6998 89
spec 6999 1 1890
mp 6997 7000 4830
intro 7001
subst 1450 326 17 6996 7002
mp 6640 1890 7003
intro 7004
gen 7005
mp 5979 6636 7006
intro 7007
dne 7008
mp 330 1890 7009
intro 7010
gen 7011
mp 131 1890 7012
intro 7013
dne 7014
intro 7015
intro 7016
intro 7017
gen 7018
gen 7019
gen 7020
gen 7021
gen 7022
mp 1395 6635 7023
intro 7024
imp 865 1278
all 7026
all 7027
imp 7028 968
imp 7029 89
imp 7030 89
imp 247 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
+ 762 861
= 169 7040
imp 7041 89
all 7042
imp 7043 89
imp 7044 1278
all 7045
all 7046
+ 584 633
s 7048
* 7049 5
s 7050
= 1303 7051
imp 7052 89
all 7053
imp 7054 89
* 1 7051
+ 7056 1301
= 17 7057
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
imp 7055 7062
imp 7063 89
imp 7064 89
imp 7047 7065
imp 7066 89
imp 7067 89
imp 247 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 7039 7076
all 7077
imp 1334 7078
all 7079
+ 591 0
= 169 7081
imp 7082 89
all 7083
imp 7084 89
imp 7085 999
all 7086
all 7087
s 6538
+ 7089 1
+ 267 0
s 7091
* 7092 5
s 7093
= 7090 7094
imp 7095 89
all 7096
imp 7097 89
* 1 7094
+ 7099 6538
= 17 7100
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 7098 7105
imp 7106 89
imp 7107 89
imp 7088 7108
imp 7109 89
imp 7110 89
imp 247 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 4576 7119
all 7120
ind 1334
+ 762 0
= 169 7123
imp 7124 89
all 7125
imp 7126 89
imp 7127 1278
all 7128
all 7129
+ 584 0
s 7131
* 7132 5
s 7133
= 737 7134
imp 7135 89
all 7136
imp 7137 89
* 1 7134
+ 7139 112
= 17 7140
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
imp 7138 7145
imp 7146 89
imp 7147 89
imp 7130 7148
imp 7149 89
imp 7150 89
imp 247 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
= 1 69
= 70 17
imp 4537 952
spec 954 112 1890
spec 7162 1 7163
mp 4576 7164 1890
subst 2871 1 51 7165 2873
spec 53 5 1890
subst 7161 51 1 7166 7167
refl 59
law 7169
subst 7160 59 5 7168 7170
imp 583 1278
all 7172
all 7173
= 2488 2204
imp 7175 89
all 7176
imp 7177 89
+ 2209 267
= 17 7179
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 7178 7184
imp 7185 89
imp 7186 89
imp 7174 7187
imp 7188 89
imp 7189 89
imp 247 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
= 1 2928
refl 2078
law 7200
subst 7199 2078 17 2932 7201
subst 7198 17 2078 7202 1890
subst 7159 5 59 7171 7203
intro 7204
gen 7205
mp 7121 7122 7206
= 5 6543
imp 7208 89
imp 1442 7209
imp 7210 89
imp 7211 89
all 7212
imp 1150 1428
all 7214
all 7215
imp 7216 1170
imp 7217 89
imp 7218 89
imp 247 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
= 5 5045
imp 7228 89
imp 3089 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7227 7234
imp 865 1748
all 7236
all 7237
imp 7238 968
imp 7239 89
imp 7240 89
imp 247 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
= 5 5149
imp 7250 89
imp 2281 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7249 7256
all 7257
spec 1040 127 1890
spec 7258 5 7259
spec 7235 1 7260
mp 7039 7261 1890
+ 795 1146
= 169 7263
imp 7264 89
all 7265
imp 7266 89
imp 7267 1428
all 7268
all 7269
+ 591 635
s 7271
* 7272 5
s 7273
= 5441 7274
imp 7275 89
all 7276
imp 7277 89
* 1 7274
+ 7279 5439
= 17 7280
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
imp 7278 7285
imp 7286 89
imp 7287 89
imp 7270 7288
imp 7289 89
imp 7290 89
imp 247 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
+ 1412 2552
= 169 7300
imp 7301 89
all 7302
imp 7303 89
imp 7304 1748
all 7305
all 7306
s 7040
* 7308 5
s 7309
= 737 7310
imp 7311 89
all 7312
imp 7313 89
* 1 7310
+ 7315 112
= 17 7316
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
imp 7314 7321
imp 7322 89
imp 7323 89
imp 7307 7324
imp 7325 89
imp 7326 89
imp 247 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
* 326 267
* 4744 584
= 7337 1
* 112 6543
* 127 909
= 7340 1590
subst 3782 5 6543 1890 2975
refl 7339
law 7343
subst 7341 6543 5 7342 7344
* 1 869
= 1 7340
= 7340 1
* 1030 267
* 6555 1
* 5 1590
= 7350 7351
spec 85 112 5159
spec 7352 267 7353
= 7337 5045
spec 5498 1 5499
refl 7336
law 7357
subst 7355 326 1030 7356 7358
= 1 7337
* 4744 1
* 127 59
= 7361 7362
spec 6582 1 6583
spec 7363 267 7364
subst 7360 7336 7339 7365 7358
subst 7348 7336 7349 7359 7366
subst 7348 7349 7346 7354 7367
subst 7347 7339 7346 7368 7344
subst 7338 7349 7346 7354 7359
subst 7338 7346 7339 7369 7370
subst 7338 7339 148 7345 7371
imp 583 1748
all 7373
all 7374
* 5201 795
s 7376
+ 7377 1
= 7378 2204
imp 7379 89
all 7380
imp 7381 89
+ 2209 7376
= 17 7383
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
imp 7382 7388
imp 7389 89
imp 7390 89
imp 7375 7391
imp 7392 89
imp 7393 89
imp 247 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
s 133
+ 127 168
s 1948
= 7405 1
+ 17 127
+ 51 7407
+ 267 371
= 1 7409
= 7409 1
+ 127 2034
+ 267 2879
= 7413 1
+ 51 133
+ 51 1948
= 7416 304
+ 1 267
= 1506 7418
spec 15 127 1890
spec 7419 17 7420
refl 7415
law 7422
subst 7417 133 7407 7421 7423
+ 267 304
+ 51 1506
= 7425 7426
+ 584 8
+ 5 1724
= 7428 7429
all 7430
spec 34 127 1890
spec 7431 51 7432
spec 7427 17 7433
subst 7414 7415 7408 7424 7434
= 7409 1506
refl 7404
law 7437
subst 7436 168 2034 2942 7438
subst 7411 7412 7408 7435 7439
subst 7410 7404 7408 7440 7438
+ 7407 51
+ 112 267
+ 7443 51
= 7444 1
+ 17 2885
+ 112 304
+ 51 113
= 7447 7448
+ 127 8
+ 5 128
= 7450 7451
all 7452
spec 34 17 1890
spec 7453 51 7454
spec 7449 127 7455
+ 17 5673
+ 267 51
+ 112 7458
= 7459 113
spec 7419 51 7420
refl 7457
law 7462
subst 7460 5673 2885 7461 7463
+ 7443 1
+ 112 1506
= 7465 7466
+ 127 5
+ 7468 1
= 7469 7450
all 7470
spec 23 17 1890
spec 7471 127 7472
spec 7467 51 7473
subst 7445 7457 7446 7464 7474
subst 7445 7446 7408 7456 7475
s 7407
= 1 7444
+ 7407 0
s 7479
+ 7443 0
s 7481
= 7482 193
add0 7407
law 7484
refl 7480
law 7486
subst 7483 7479 7407 7485 7487
addS 7407 0
law 7489
subst 7445 7480 7477 7488 7490
refl 7442
law 7492
subst 7478 7442 7477 7491 7493
= 7405 193
refl 7403
law 7496
subst 7495 133 7407 7421 7497
subst 7406 7477 7442 7494 7498
subst 7406 7442 7408 7476 7499
subst 7406 7408 7404 7441 7500
+ 795 591
= 169 7502
imp 7503 89
all 7504
imp 7505 89
imp 7506 1428
all 7507
all 7508
s 1969
* 7510 5
s 7511
= 6666 7512
imp 7513 89
all 7514
imp 7515 89
* 1 7512
+ 7517 5137
= 17 7518
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7516 7523
imp 7524 89
imp 7525 89
imp 7509 7526
imp 7527 89
imp 7528 89
imp 247 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
+ 1412 762
= 169 7538
imp 7539 89
all 7540
imp 7541 89
imp 7542 1748
all 7543
all 7544
s 1293
* 7546 5
s 7547
= 737 7548
imp 7549 89
all 7550
imp 7551 89
* 1 7548
+ 7553 112
= 17 7554
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
imp 7552 7559
imp 7560 89
imp 7561 89
imp 7545 7562
imp 7563 89
imp 7564 89
imp 247 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
s 7538
= 169 7574
imp 7575 89
all 7576
imp 7577 89
imp 7578 1748
all 7579
all 7580
s 7546
* 7582 5
s 7583
= 5020 7584
imp 7585 89
all 7586
imp 7587 89
* 1 7584
+ 7589 5018
= 17 7590
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
imp 7588 7595
imp 7596 89
imp 7597 89
imp 7581 7598
imp 7599 89
imp 7600 89
imp 247 7601
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
imp 7573 7609
imp 865 2267
all 7611
all 7612
= 5054 874
imp 7614 89
all 7615
imp 7616 89
+ 879 5052
= 17 7618
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
imp 7617 7623
imp 7624 89
imp 7625 89
imp 7613 7626
imp 7627 89
imp 7628 89
imp 247 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
imp 5998 7637
all 7638
spec 902 267 1890
spec 7639 133 7640
spec 7610 326 7641
= 6802 7548
imp 7643 89
all 7644
imp 7645 89
+ 7553 6800
= 17 7647
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
imp 7646 7652
imp 7653 89
imp 7654 89
imp 7545 7655
imp 7656 89
imp 7657 89
imp 247 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 3089 7666
spec 7667 1 1890
mp 1442 7668 1890
mp 7537 7642 7669
subst 7402 7403 7404 7501 7670
subst 7335 7336 148 7372 7671
intro 7672
mp 7208 1890 1890
intro 7674
intro 7675
mp 7210 1890 7676
intro 7677
dne 7678
mp 7208 7673 7679
intro 7680
mp 1442 1890 1890
intro 7682
intro 7683
mp 7210 1890 7684
intro 7685
dne 7686
mp 1442 7681 7687
intro 7688
mp 7211 7689 1890
mp 7299 1890 7690
intro 7691
gen 7692
mp 7213 7262 7693
intro 7694
dne 7695
intro 7696
gen 7697
intro 7698
gen 7699
mp 7080 7207 7700
intro 7701
gen 7702
gen 7703
gen 7704
mp 1339 7025 7705
intro 7706
= 1446 112
imp 7708 89
all 7709
imp 7710 89
= 7362 17
spec 7709 59 1890
* 267 69
= 7714 1
* 4754 5
= 7716 1
= 7716 64
refl 7361
law 7719
subst 7718 4744 112 1890 7720
subst 7717 326 17 1890 7721
= 1 7716
* 4754 1
* 267 70
= 7724 7725
* 4791 1
* 584 59
= 7727 7728
all 7729
spec 86 127 1890
spec 7730 5 7731
spec 7726 1 7732
subst 7723 7361 7362 7733 7720
subst 7715 7361 17 7722 7734
mp 7712 7713 7735
intro 7736
mp 7711 1890 7737
intro 7738
gen 7739
mp 329 1890 7740
intro 7741
dne 7742
mp 6340 1890 7743
intro 7744
gen 7745
mp 329 1890 7746
intro 7747
dne 7748
intro 7749
intro 7750
gen 7751
gen 7752
gen 7753
mp 1262 7707 7754
intro 7755
+ 148 1
= 7757 17
imp 7758 89
all 7759
imp 7760 89
= 113 148
imp 7762 89
all 7763
imp 7764 89
= 128 146
imp 7766 89
all 7767
imp 7768 89
= 147 5
imp 7770 89
all 7771
imp 7772 89
imp 7773 707
imp 7769 7774
spec 3039 70 3040
spec 7775 5 7776
= 128 4744
imp 7778 89
all 7779
imp 7780 89
imp 317 7781
spec 347 17 1890
spec 7782 1 7783
mp 317 7784 1915
mp 7765 7777 7785
= 148 1
imp 7787 7773
spec 110 70 1890
spec 7788 5 7789
mp 1246 7790 1890
mp 7761 7786 7791
intro 7792
* 17 0
mul0 17
law 7795
= 148 326
refl 70
law 7798
subst 7797 1 0 1890 7799
subst 7787 7794 0 7796 7800
= 1 148
subst 7802 70 5 1890 7799
subst 2970 70 0 7801 7803
mp 1577 1890 7804
intro 7805
mp 192 7793 7806
mp 117 1890 7807
intro 7808
gen 7809
mp 1248 1890 7810
intro 7811
dne 7812
intro 7813
intro 7814
gen 7815
gen 7816
mp 1253 7756 7817
intro 7818
s 1199
= 169 7820
imp 7821 89
all 7822
imp 7823 89
imp 7824 845
all 7825
all 7826
s 1207
* 7828 5
s 7829
= 737 7830
imp 7831 89
all 7832
imp 7833 89
* 1 7830
+ 7835 112
= 17 7836
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
imp 7834 7841
imp 7842 89
imp 7843 89
imp 7827 7844
imp 7845 89
imp 7846 89
imp 247 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
s 271
+ 112 7856
+ 7857 1
= 7858 5
imp 7859 89
all 7860
imp 7861 89
imp 7855 7862
all 7863
imp 1242 7864
all 7865
imp 1110 924
all 7867
all 7868
= 737 1119
imp 7870 89
all 7871
imp 7872 89
+ 1124 112
= 17 7874
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 7873 7879
imp 7880 89
imp 7881 89
imp 7869 7882
imp 7883 89
imp 7884 89
imp 247 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
+ 17 231
+ 7894 1
= 7895 5
imp 7896 89
all 7897
imp 7898 89
imp 7893 7899
all 7900
ind 1242
+ 112 231
+ 7903 1
= 7904 5
imp 7905 89
all 7906
imp 7907 89
* 127 127
s 7909
+ 7910 1
= 7911 1119
imp 7912 89
all 7913
imp 7914 89
+ 1124 7909
= 17 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 7915 7921
imp 7922 89
imp 7923 89
imp 7869 7924
imp 7925 89
imp 7926 89
imp 247 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 1110 845
all 7936
all 7937
= 634 1119
imp 7939 89
all 7940
imp 7941 89
+ 1124 127
= 17 7943
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
imp 7942 7948
imp 7949 89
imp 7950 89
imp 7938 7951
imp 7952 89
imp 7953 89
imp 247 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
imp 7938 7882
imp 7963 89
imp 7964 89
imp 247 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7973 104
imp 7962 7974
imp 1110 999
all 7976
all 7977
imp 7978 7951
imp 7979 89
imp 7980 89
imp 247 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7978 7882
imp 7990 89
imp 7991 89
imp 247 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
imp 8000 104
imp 7989 8001
all 8002
imp 1376 1054
imp 8004 89
imp 8005 89
imp 247 8006
imp 8007 89
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
imp 1387 104
imp 8014 8015
all 8016
all 8017
spec 1070 5 1890
spec 8018 231 8019
spec 8003 1 8020
spec 7975 412 8021
mp 7893 8022 1890
spec 1144 5 1890
mp 7935 8023 8024
subst 2871 1 412 8025 2873
+ 17 17
+ 8027 1
* 17 17
= 8028 8029
imp 8030 89
all 8031
imp 8032 89
= 7895 8027
imp 8034 89
all 8035
imp 8036 89
+ 112 112
= 7904 8038
imp 8039 89
all 8040
imp 8041 89
+ 8038 1
= 8043 5
imp 8044 89
all 8045
imp 8046 89
imp 8047 7908
imp 8042 8048
+ 127 231
+ 8050 1
= 8051 17
imp 8052 89
all 8053
imp 8054 89
= 8051 5
imp 8056 89
all 8057
imp 8058 89
imp 108 8059
imp 8055 8060
all 8061
+ 5 5
+ 5 231
spec 125 8064 1890
spec 8062 8063 8065
spec 8049 412 8066
= 113 112
imp 8068 89
all 8069
imp 8070 89
= 7904 135
imp 8072 89
all 8073
imp 8074 89
imp 1198 8075
imp 8071 8076
= 128 127
imp 8078 89
all 8079
imp 8080 89
= 134 7468
imp 8082 89
all 8083
imp 8084 89
imp 108 8085
imp 8081 8086
all 8087
+ 267 17
+ 8089 1
= 8090 135
imp 8091 89
all 8092
imp 8093 89
imp 108 8094
imp 3521 8095
all 8096
all 8097
spec 144 5 1890
spec 8098 5 8099
spec 8088 231 8100
spec 8077 5 8101
spec 92 5 1890
mp 2951 8102 8103
mp 5350 8104 1890
mp 8037 8067 8105
* 231 17
+ 8107 1
= 8108 8029
imp 8109 89
all 8110
imp 8111 89
= 8028 8107
imp 8113 89
all 8114
imp 8115 89
* 231 112
= 8043 8117
imp 8118 89
all 8119
imp 8120 89
+ 8117 1
= 8122 5
imp 8123 89
all 8124
imp 8125 89
imp 8126 8047
imp 8121 8127
+ 127 127
+ 8129 1
= 8130 17
imp 8131 89
all 8132
imp 8133 89
= 8130 5
imp 8135 89
all 8136
imp 8137 89
imp 108 8138
imp 8134 8139
all 8140
spec 125 8063 1890
spec 8141 1079 8142
spec 8128 412 8143
= 8063 1079
= 8027 1
imp 8146 8047
spec 110 8063 1890
spec 8147 1079 8148
= 1 8107
= 8107 1
* 1999 5
* 1999 17
= 8153 1
+ 233 233
+ 4691 4691
= 8156 1
+ 5 233
+ 17 4691
= 8159 25
refl 8158
law 8161
subst 8160 233 5 5651 8162
+ 1 4691
= 8156 8164
refl 8155
law 8166
subst 8165 233 5 5651 8167
subst 8157 8158 8063 8163 8168
* 1999 1
+ 55 55
= 8170 8171
spec 5662 51 5663
spec 8172 5 8173
subst 8154 8155 8063 8169 8174
= 8107 1541
refl 1079
law 8177
subst 8176 231 1999 2027 8178
subst 8151 8152 8063 8175 8179
subst 8150 1079 8063 8180 8178
mp 8145 8149 8181
mp 8116 8144 8182
+ 8029 1
= 8184 8029
imp 8185 89
all 8186
imp 8187 89
= 8122 1114
imp 8189 89
all 8190
imp 8191 89
+ 1114 1
= 8193 5
imp 8194 89
all 8195
imp 8196 89
imp 8197 8126
imp 8192 8198
* 231 127
+ 8200 1
= 8201 17
imp 8202 89
all 8203
imp 8204 89
= 8201 5
imp 8206 89
all 8207
imp 8208 89
imp 108 8209
imp 8205 8210
all 8211
spec 125 1079 1890
spec 8212 412 8213
spec 8199 412 8214
= 8122 148
imp 8216 89
all 8217
imp 8218 89
imp 121 8219
imp 1646 8220
= 8108 4744
imp 8222 89
all 8223
imp 8224 89
imp 108 8225
imp 1589 8226
all 8227
= 8108 148
imp 8229 89
all 8230
imp 8231 89
imp 108 8232
imp 1646 8233
all 8234
all 8235
spec 157 231 1890
spec 8236 5 8237
spec 8228 5 8238
spec 8221 5 8239
mp 5350 8240 1890
mp 2951 8241 8103
mp 8112 8215 8242
= 412 412
= 8029 1
imp 8245 8197
spec 110 412 1890
spec 8246 412 8247
refl 412
law 8249
mp 8244 8248 8250
mp 8188 8243 8251
mp 8112 8183 8252
mp 8033 8106 8253
subst 7908 412 1 8026 8254
intro 8255
gen 8256
mp 7901 7902 8257
imp 2118 999
all 8259
all 8260
imp 8261 2138
imp 8262 89
imp 8263 89
imp 247 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
all 8273
imp 1292 89
all 8275
imp 8276 89
spec 907 17 1890
spec 8277 1991 8278
s 2150
+ 127 8280
+ 8281 1
= 8282 17
imp 8283 89
all 8284
imp 8285 89
+ 267 1207
+ 8287 1
= 8288 5
imp 8289 89
all 8290
imp 8291 89
s 2114
= 169 8293
imp 8294 89
all 8295
imp 8296 89
imp 8297 999
all 8298
all 8299
s 2122
* 8301 5
s 8302
= 634 8303
imp 8304 89
all 8305
imp 8306 89
* 1 8303
+ 8308 127
= 17 8309
imp 8310 89
all 8311
imp 8312 89
imp 8313 89
imp 8307 8314
imp 8315 89
imp 8316 89
imp 8300 8317
imp 8318 89
imp 8319 89
imp 247 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
= 169 6160
imp 8329 89
all 8330
imp 8331 89
imp 8332 1278
all 8333
all 8334
* 7820 5
s 8336
= 634 8337
imp 8338 89
all 8339
imp 8340 89
* 1 8337
+ 8342 127
= 17 8343
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
imp 8341 8348
imp 8349 89
imp 8350 89
imp 8335 8351
imp 8352 89
imp 8353 89
imp 247 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
all 8360
imp 8361 89
s 6160
= 169 8363
imp 8364 89
all 8365
imp 8366 89
imp 8367 1278
all 8368
all 8369
s 7820
* 8371 5
s 8372
= 737 8373
imp 8374 89
all 8375
imp 8376 89
* 1 8373
+ 8378 112
= 17 8379
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 8377 8384
imp 8385 89
imp 8386 89
imp 8370 8387
imp 8388 89
imp 8389 89
imp 247 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
= 1 6555
imp 8398 8399
imp 8362 8400
= 169 6200
imp 8402 89
all 8403
imp 8404 89
imp 8405 1428
all 8406
all 8407
* 8293 5
s 8409
= 634 8410
imp 8411 89
all 8412
imp 8413 89
* 1 8410
+ 8415 127
= 17 8416
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
imp 8414 8421
imp 8422 89
imp 8423 89
imp 8408 8424
imp 8425 89
imp 8426 89
imp 247 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
s 6200
= 169 8436
imp 8437 89
all 8438
imp 8439 89
imp 8440 1428
all 8441
all 8442
s 8293
* 8444 5
s 8445
= 737 8446
imp 8447 89
all 8448
imp 8449 89
* 1 8446
+ 8451 112
= 17 8452
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
imp 8450 8457
imp 8458 89
imp 8459 89
imp 8443 8460
imp 8461 89
imp 8462 89
imp 247 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
= 1 268
imp 8471 8472
imp 8435 8473
all 8474
imp 1796 1054
imp 8476 89
imp 8477 89
imp 247 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
imp 5017 1170
imp 8487 89
imp 8488 89
imp 247 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
all 8495
imp 8496 89
= 1 909
imp 8497 8498
imp 8486 8499
all 8500
all 8501
spec 1188 112 1890
spec 8502 271 8503
spec 8475 1 8504
spec 8401 5 8505
mp 8272 8506 1890
mp 8328 8507 1890
subst 3782 5 1030 8508 2975
+ 2037 1
= 8510 6555
imp 8511 89
all 8512
imp 8513 89
= 8282 2037
imp 8515 89
all 8516
imp 8517 89
= 8288 2039
imp 8519 89
all 8520
imp 8521 89
+ 2039 1
= 8523 5
imp 8524 89
all 8525
imp 8526 89
imp 8527 8292
imp 8522 8528
+ 584 2122
+ 8530 1
= 8531 17
imp 8532 89
all 8533
imp 8534 89
= 8531 5
imp 8536 89
all 8537
imp 8538 89
imp 108 8539
imp 8535 8540
all 8541
spec 125 7857 1890
spec 8542 4714 8543
spec 8529 1030 8544
+ 127 2150
s 8546
+ 8547 1
= 8548 2037
imp 8549 89
all 8550
imp 8551 89
= 8282 8547
imp 8553 89
all 8554
imp 8555 89
+ 267 872
s 8557
= 8288 8558
imp 8559 89
all 8560
imp 8561 89
+ 8558 1
= 8563 5
imp 8564 89
all 8565
imp 8566 89
imp 8567 8292
imp 8562 8568
s 1235
spec 8542 8570 8543
spec 8569 4714 8571
= 7857 8570
= 8281 1
imp 8574 8292
spec 110 7857 1890
spec 8575 8570 8576
+ 17 112
+ 51 8578
+ 51 8579
+ 51 8580
= 1 8547
= 8547 1
+ 8580 51
+ 112 127
+ 51 8585
+ 51 8586
+ 8587 51
= 8588 1
+ 8579 51
+ 51 8590
+ 8586 51
+ 51 8592
= 8593 304
= 8592 1
+ 8578 51
+ 51 8596
+ 8585 51
+ 51 8598
= 8599 304
= 8598 1
+ 17 2879
spec 7449 112 7455
+ 17 2925
+ 112 5673
= 8605 113
refl 8604
law 8607
subst 8606 2925 2879 5672 8608
+ 8585 1
+ 112 128
= 8610 8611
spec 7471 112 7472
spec 8612 51 8613
subst 8601 8604 8602 8609 8614
subst 8601 8602 8579 8603 8615
refl 8597
law 8617
subst 8600 8596 8579 8616 8618
+ 8586 1
+ 51 8610
= 8620 8621
spec 2007 8578 2008
spec 8622 51 8623
subst 8595 8597 8580 8619 8624
refl 8591
law 8626
subst 8594 8590 8580 8625 8627
+ 8587 1
+ 51 8620
= 8629 8630
spec 2007 8579 2008
spec 8631 51 8632
subst 8589 8591 8581 8628 8633
s 8580
= 1 8588
+ 8580 0
s 8637
+ 8587 0
s 8639
= 8640 193
add0 8580
law 8642
refl 8638
law 8644
subst 8641 8637 8580 8643 8645
addS 8580 0
law 8647
subst 8589 8638 8635 8646 8648
refl 8584
law 8650
subst 8636 8584 8635 8649 8651
= 8547 193
= 8546 1
+ 51 2034
+ 112 8655
+ 51 2879
+ 127 8657
= 8658 1
+ 112 2034
+ 51 8660
+ 127 2879
+ 51 8662
= 8663 304
= 8662 1
+ 112 17
+ 51 8666
+ 127 112
+ 51 8668
= 8669 304
spec 5670 17 5671
refl 8667
law 8672
subst 8670 8666 8578 8671 8673
+ 127 304
+ 51 128
= 8675 8676
+ 267 8
+ 5 1506
= 8678 8679
all 8680
spec 34 112 1890
spec 8681 51 8682
spec 8677 17 8683
subst 8665 8667 8579 8674 8684
refl 8661
law 8686
subst 8664 8660 8579 8685 8687
spec 8677 2034 8683
subst 8659 8661 8580 8688 8689
= 8546 128
= 2150 1
+ 2879 51
= 8693 1
+ 51 2925
= 8695 304
refl 2040
law 8697
subst 8696 2039 2034 2924 8698
= 2880 7448
spec 2007 17 2008
spec 8700 51 8701
subst 8694 2040 8655 8699 8702
s 2034
= 1 8693
+ 2879 0
s 8706
= 8707 193
add0 2034
law 8709
refl 2059
law 8711
subst 8708 2058 2034 8710 8712
addS 2034 0
law 8714
subst 8694 2059 8704 8713 8715
refl 2035
law 8717
subst 8705 2035 8704 8716 8718
= 2150 193
refl 271
law 8721
subst 8720 168 2034 2942 8722
subst 8692 8704 2035 8719 8723
subst 8692 2035 8655 8703 8724
refl 1235
law 8726
subst 8691 271 8655 8725 8727
subst 8654 8656 8580 8690 8728
refl 8570
law 8730
subst 8653 1235 8580 8729 8731
subst 8583 8635 8584 8652 8732
subst 8583 8584 8581 8634 8733
subst 8582 8570 8581 8734 8731
+ 51 8655
+ 112 8736
+ 51 8657
+ 127 8738
= 8739 1
+ 51 8656
+ 51 8658
= 8742 304
refl 8741
law 8744
subst 8743 8656 8580 8690 8745
spec 8677 8655 8683
subst 8740 8741 8581 8746 8747
= 8281 128
= 8280 1
+ 8655 51
+ 8657 51
= 8752 1
+ 51 2035
+ 51 8693
= 8755 304
refl 8754
law 8757
subst 8756 2035 8655 8703 8758
+ 8657 1
+ 51 2880
= 8760 8761
spec 2007 2034 2008
spec 8762 51 8763
subst 8753 8754 8736 8759 8764
s 8655
= 1 8752
+ 8655 0
s 8768
+ 8657 0
s 8770
= 8771 193
add0 8655
law 8773
refl 8769
law 8775
subst 8772 8768 8655 8774 8776
addS 8655 0
law 8778
subst 8753 8769 8766 8777 8779
refl 8751
law 8781
subst 8767 8751 8766 8780 8782
= 8280 193
refl 7856
law 8785
subst 8784 271 8655 8725 8786
subst 8750 8766 8751 8783 8787
subst 8750 8751 8736 8765 8788
refl 7857
law 8790
subst 8749 7856 8736 8789 8791
subst 8574 8737 8581 8748 8792
subst 8574 8581 8570 8735 8793
mp 8573 8577 8794
mp 8556 8572 8795
= 7 2037
imp 8797 89
all 8798
imp 8799 89
= 8548 6
imp 8801 89
all 8802
imp 8803 89
= 8563 168
imp 8805 89
all 8806
imp 8807 89
imp 186 8567
imp 8808 8809
+ 584 1154
s 8811
+ 8812 1
= 8813 17
imp 8814 89
all 8815
imp 8816 89
= 8813 5
imp 8818 89
all 8819
imp 8820 89
imp 108 8821
imp 8817 8822
all 8823
spec 125 8570 1890
spec 8824 193 8825
spec 8810 4714 8826
+ 8546 1
= 8828 5
imp 8829 89
all 8830
imp 8831 89
+ 8557 1
= 8833 5
imp 8834 89
all 8835
imp 8836 89
= 8563 6
imp 8838 89
all 8839
imp 8840 89
imp 8837 8841
spec 175 1235 1890
spec 8842 1 8843
= 737 8337
imp 8845 89
all 8846
imp 8847 89
+ 8342 112
= 17 8849
imp 8850 89
all 8851
imp 8852 89
imp 8853 89
imp 8848 8854
imp 8855 89
imp 8856 89
imp 8335 8857
imp 8858 89
imp 8859 89
imp 247 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 8868 8837
spec 8869 1 1890
mp 8272 8870 1890
mp 8832 8844 8871
mp 8804 8827 8872
= 193 4714
spec 4709 4714 4710
subst 4717 4714 304 4716 4731
subst 4708 304 4714 8876 4740
mp 8874 8875 8877
mp 8800 8873 8878
mp 8552 8796 8879
mp 8518 8545 8880
+ 8063 1
= 8882 6555
imp 8883 89
all 8884
imp 8885 89
= 8510 8063
imp 8887 89
all 8888
imp 8889 89
= 8523 8027
imp 8891 89
all 8892
imp 8893 89
= 8028 5
imp 8895 89
all 8896
imp 8897 89
imp 8898 8527
imp 8894 8899
+ 2925 1
= 8901 17
imp 8902 89
all 8903
imp 8904 89
= 8901 5
imp 8906 89
all 8907
imp 8908 89
imp 108 8909
imp 8905 8910
all 8911
+ 1 1
spec 125 4714 1890
spec 8912 8913 8914
spec 8900 1030 8915
= 8523 18
imp 8917 89
all 8918
imp 8919 89
imp 317 8920
imp 2951 8921
+ 8666 1
= 8923 135
imp 8924 89
all 8925
imp 8926 89
imp 108 8927
imp 8071 8928
all 8929
spec 144 1 1890
spec 143 1 8931
spec 8930 51 8932
spec 8922 1 8933
mp 92 8934 4839
imp 8868 317
imp 1942 317
all 8937
spec 1193 112 1890
= 304 231
imp 8940 89
all 8941
imp 8942 89
imp 1198 317
imp 8943 8944
spec 2510 231 2511
spec 8945 112 8946
spec 102 51 1890
mp 8943 8947 8948
mp 1589 8949 1890
mp 432 8939 8950
spec 8938 271 8951
spec 8936 1 8952
mp 8272 8953 1890
mp 317 8935 8954
mp 8890 8916 8955
* 5 231
+ 8957 1
= 8958 6555
imp 8959 89
all 8960
imp 8961 89
= 8882 8957
imp 8963 89
all 8964
imp 8965 89
* 17 231
= 8028 8967
imp 8968 89
all 8969
imp 8970 89
+ 8967 1
= 8972 5
imp 8973 89
all 8974
imp 8975 89
imp 8976 8898
imp 8971 8977
= 8043 17
imp 8979 89
all 8980
imp 8981 89
imp 108 8047
imp 8982 8983
all 8984
* 1 231
spec 125 8913 1890
spec 8985 8986 8987
spec 8978 1030 8988
= 8913 8986
= 8063 1
imp 8991 8898
spec 110 8913 1890
spec 8992 8986 8993
= 1 8957
= 8957 1
* 1 1999
* 5 1999
= 8998 1
+ 52 52
* 5 51
+ 9001 9001
= 9002 1
+ 1 52
+ 5 9001
= 9005 8
spec 53 1 1890
refl 9004
law 9008
subst 9006 52 1 9007 9009
+ 1 9001
= 9002 9011
refl 9000
law 9013
subst 9012 52 1 9007 9014
subst 9003 9004 8913 9010 9015
* 5 304
+ 9001 59
= 9017 9018
spec 74 1 1890
spec 73 51 9020
spec 9019 51 9021
subst 8999 9000 8913 9016 9022
= 8957 59
refl 8986
law 9025
subst 9024 231 1999 2027 9026
subst 8996 8997 8913 9023 9027
subst 8995 8986 8913 9028 9026
mp 8990 8994 9029
mp 8966 8989 9030
+ 6555 1
= 9032 6555
imp 9033 89
all 9034
imp 9035 89
= 8972 6557
imp 9037 89
all 9038
imp 9039 89
+ 6557 1
= 9041 5
imp 9042 89
all 9043
imp 9044 89
imp 9045 8976
imp 9040 9046
* 112 231
+ 9048 1
= 9049 17
imp 9050 89
all 9051
imp 9052 89
= 9049 5
imp 9054 89
all 9055
imp 9056 89
imp 108 9057
imp 9053 9058
all 9059
spec 125 8986 1890
spec 9060 1030 9061
spec 9047 1030 9062
= 8972 69
imp 9064 89
all 9065
imp 9066 89
imp 1198 9067
imp 2951 9068
+ 421 1
= 9070 148
imp 9071 89
all 9072
imp 9073 89
imp 108 9074
imp 8071 9075
all 9076
spec 157 1 1890
spec 156 1 9078
spec 9077 231 9079
spec 9069 112 9080
mp 92 9081 4839
mp 1589 9082 1890
mp 8962 9063 9083
= 1030 1030
= 6555 1
imp 9086 9045
spec 110 1030 1890
spec 9087 1030 9088
refl 1030
law 9090
mp 9085 9089 9091
mp 9036 9084 9092
mp 8962 9031 9093
mp 8886 8956 9094
mp 8514 8881 9095
subst 8292 1030 5 8509 9096
mp 8286 1890 9097
intro 9098
gen 9099
mp 8274 8279 9100
intro 9101
dne 9102
intro 9103
gen 9104
intro 9105
gen 9106
mp 7866 8258 9107
intro 9108
gen 9109
mp 1245 7819 9110
intro 9111
imp 979 317
all 9113
imp 1191 9114
all 9115
imp 951 317
all 9117
ind 1191
imp 4601 940
imp 9120 89
imp 9121 89
imp 247 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
all 9128
imp 9129 89
imp 9130 952
spec 954 5 1890
spec 9131 1 9132
mp 951 9133 1890
subst 2871 1 51 9134 2873
spec 92 51 1890
subst 317 51 1 9135 9136
intro 9137
gen 9138
mp 9118 9119 9139
= 5 3184
imp 9141 89
imp 4425 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 1181 9147
imp 7213 89
imp 7039 9149
all 9150
spec 1040 17 1890
spec 9151 5 9152
spec 9148 1 9153
mp 979 9154 1890
mp 1031 1890 1890
intro 9156
intro 9157
mp 1033 1890 9158
intro 9159
dne 9160
subst 3782 5 1030 9161 2975
spec 324 1 1890
spec 323 112 9163
imp 4425 317
spec 9165 1 1890
mp 1029 1890 1890
intro 9167
intro 9168
mp 1033 1890 9169
intro 9170
dne 9171
mp 1029 9166 9172
mp 317 9164 9173
mp 432 9174 1890
subst 317 1030 5 9162 9175
mp 313 1890 9176
intro 9177
gen 9178
mp 1036 9155 9179
intro 9180
dne 9181
intro 9182
gen 9183
intro 9184
gen 9185
mp 9116 9140 9186
intro 9187
gen 9188
mp 1194 9112 9189
intro 9190
* 127 584
s 9192
+ 9193 1
= 9194 1156
imp 9195 89
all 9196
imp 9197 89
+ 1161 9192
= 17 9199
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
imp 9198 9204
imp 9205 89
imp 9206 89
imp 1153 9207
imp 9208 89
imp 9209 89
imp 247 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 4957 1278
all 9219
all 9220
= 634 4962
imp 9222 89
all 9223
imp 9224 89
+ 4967 127
= 17 9226
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
imp 9225 9231
imp 9232 89
imp 9233 89
imp 9221 9234
imp 9235 89
imp 9236 89
imp 247 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
imp 9221 4976
imp 9246 89
imp 9247 89
imp 247 9248
imp 9249 89
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
all 9254
imp 9255 89
imp 9256 104
imp 9245 9257
imp 4903 1428
all 9259
all 9260
= 634 4908
imp 9262 89
all 9263
imp 9264 89
+ 4913 127
= 17 9266
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
imp 9265 9271
imp 9272 89
imp 9273 89
imp 9261 9274
imp 9275 89
imp 9276 89
imp 247 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
imp 9261 4922
imp 9286 89
imp 9287 89
imp 247 9288
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
imp 9296 104
imp 9285 9297
all 9298
imp 1807 104
imp 8486 9300
all 9301
all 9302
spec 1070 112 1890
spec 9303 168 9304
spec 9299 1 9305
spec 9258 1182 9306
mp 1181 9307 1890
* 112 591
s 9309
+ 9310 1
= 9311 4962
imp 9312 89
all 9313
imp 9314 89
+ 4967 9309
= 17 9316
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
imp 9315 9321
imp 9322 89
imp 9323 89
imp 9221 9324
imp 9325 89
imp 9326 89
imp 247 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 4425 9335
imp 865 1428
all 9337
all 9338
s 6015
+ 9340 1
= 9341 874
imp 9342 89
all 9343
imp 9344 89
+ 879 6015
= 17 9346
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
imp 9345 9351
imp 9352 89
imp 9353 89
imp 9339 9354
imp 9355 89
imp 9356 89
imp 247 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 1942 9365
all 9366
spec 902 112 1890
spec 9367 17 9368
spec 9336 5 9369
mp 1065 9370 1890
mp 9218 9308 9371
intro 9372
intro 9373
gen 9374
gen 9375
gen 9376
gen 9377
mp 1189 9191 9378
intro 9379
imp 1075 924
all 9381
all 9382
imp 9383 1094
imp 9384 89
imp 9385 89
imp 247 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
s 6548
+ 9395 1
= 9396 1119
imp 9397 89
all 9398
imp 9399 89
+ 1124 6548
= 17 9401
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
imp 9400 9406
imp 9407 89
imp 9408 89
imp 7869 9409
imp 9410 89
imp 9411 89
imp 247 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
imp 9394 9420
spec 902 1 1890
spec 901 51 9422
spec 9421 1 9423
spec 1105 1 1890
mp 1105 9424 9425
gen 9426
mp 1145 9380 9427
intro 9428
= 9396 1080
imp 9430 89
all 9431
imp 9432 89
+ 1085 6548
= 17 9434
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
imp 9433 9439
imp 9440 89
imp 9441 89
imp 9383 9442
imp 9443 89
imp 9444 89
imp 247 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
all 9451
imp 9452 89
imp 951 9453
spec 901 0 9422
spec 9454 51 9455
spec 302 1 1890
mp 302 9456 9457
subst 9394 55 1 4619 9458
gen 9459
mp 1106 9429 9460
intro 9461
= 634 1156
imp 9463 89
all 9464
imp 9465 89
+ 1161 127
= 17 9467
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
imp 9466 9472
imp 9473 89
imp 9474 89
imp 1153 9475
imp 9476 89
imp 9477 89
imp 247 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 1181 104
imp 9486 9487
all 9488
all 9489
imp 1069 9490
all 9491
= 634 234
imp 9493 89
all 9494
imp 9495 89
+ 239 127
= 17 9497
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
imp 9496 9502
imp 9503 89
imp 9504 89
imp 4601 9505
imp 9506 89
imp 9507 89
imp 247 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
imp 9130 104
imp 9516 9517
all 9518
all 9519
ind 1069
imp 4576 952
spec 954 17 1890
spec 9522 1 9523
mp 9130 9524 1890
subst 2871 1 51 9525 2873
spec 9522 5 9523
mp 9516 9527 1890
subst 2970 51 1 9526 9528
intro 9529
intro 9530
gen 9531
gen 9532
mp 9520 9521 9533
= 17 3184
imp 9535 89
imp 4425 9536
imp 9537 89
imp 9538 89
all 9539
imp 1485 7209
imp 9541 89
imp 9542 89
all 9543
imp 9544 89
imp 9256 9545
imp 9339 968
imp 9547 89
imp 9548 89
imp 247 9549
imp 9550 89
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
imp 1807 7229
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9557 9562
all 9563
spec 1040 112 1890
spec 9564 17 9565
spec 9546 5 9566
mp 9486 9567 1890
= 17 6543
imp 9569 89
imp 1485 9570
imp 9571 89
imp 9572 89
all 9573
imp 4211 7229
imp 9575 89
imp 9576 89
all 9577
imp 9578 89
imp 9296 9579
spec 7258 112 7259
spec 9580 5 9581
mp 9245 9582 1890
* 17 584
= 9584 1
= 1 112
mp 9569 1890 1890
intro 9587
intro 9588
mp 9571 1890 9589
intro 9590
dne 9591
refl 17
law 9593
subst 9586 17 6543 9592 9594
= 9584 5045
imp 1458 5816
imp 9597 89
imp 9598 89
imp 247 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
= 2488 2554
imp 9608 89
all 9609
imp 9610 89
+ 2559 267
= 17 9612
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
imp 9611 9617
imp 9618 89
imp 9619 89
imp 4200 9620
imp 9621 89
imp 9622 89
imp 247 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
imp 4211 2970
imp 9631 9632
imp 4227 6731
imp 9634 89
imp 9635 89
imp 247 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 4238 104
imp 9644 9645
all 9646
spec 9647 5 1890
spec 9633 1 9648
= 112 268
imp 9650 89
imp 9607 9651
mp 9607 1890 1890
intro 9653
intro 9654
mp 9652 1890 9655
intro 9656
dne 9657
mp 9607 9649 9658
mp 1485 1890 1890
intro 9660
intro 9661
mp 9571 1890 9662
intro 9663
dne 9664
mp 1485 9659 9665
refl 268
law 9667
subst 9596 5 1 9666 9668
subst 9585 6543 17 9595 9669
mp 9650 1890 1890
intro 9671
intro 9672
mp 9652 1890 9673
intro 9674
dne 9675
subst 2539 268 17 9670 9676
mp 3105 1890 9677
intro 9678
gen 9679
mp 9574 9583 9680
intro 9681
dne 9682
mp 37 1890 9683
intro 9684
gen 9685
mp 9540 9568 9686
intro 9687
dne 9688
intro 9689
intro 9690
gen 9691
gen 9692
intro 9693
gen 9694
mp 9492 9534 9695
gen 9696
mp 1071 9462 9697
intro 9698
imp 9540 89
= 112 6543
imp 9701 89
imp 1485 9702
imp 9703 89
imp 9704 89
all 9705
imp 9706 89
* 635 17
s 9708
= 7 9709
imp 9710 89
all 9711
imp 9712 89
* 1 9709
+ 9714 5
= 112 9715
imp 9716 89
all 9717
imp 9718 89
imp 9719 89
imp 9713 9720
imp 9721 89
imp 9722 89
all 9723
= 267 259
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
imp 257 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
all 9734
spec 408 5 1890
spec 9735 1 9736
spec 406 112 9737
= 127 5045
imp 9739 89
imp 4211 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
spec 9743 1 1890
= 127 240
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
imp 238 9751
imp 9752 89
= 584 259
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
imp 257 9758
imp 9759 89
= 584 1270
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
imp 1269 9765
imp 9766 89
imp 9760 9767
imp 1343 9768
all 9769
all 9770
= 169 1348
imp 9772 89
all 9773
imp 9774 89
+ 1353 17
= 127 9776
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
imp 9775 9781
imp 9782 89
imp 9783 89
imp 9771 9784
imp 9785 89
imp 9786 89
imp 9753 9787
imp 9788 89
imp 9789 89
all 9790
imp 9791 89
spec 1483 17 1890
= 232 4692
imp 9794 89
all 9795
imp 9796 89
* 1 4692
+ 9798 51
= 112 9799
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
imp 9797 9804
imp 9805 89
* 271 127
s 9807
= 986 9808
imp 9809 89
all 9810
imp 9811 89
* 1 9808
+ 9813 984
= 267 9814
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
imp 9812 9819
imp 9820 89
imp 819 9821
imp 983 9822
all 9823
all 9824
imp 9825 9723
imp 9826 89
imp 9827 89
imp 9806 9828
imp 9829 89
spec 9790 5 1890
mp 9806 1890 1890
= 737 2552
imp 9833 89
all 9834
imp 9835 89
= 7 456
imp 9837 89
all 9838
imp 9839 89
* 1 456
+ 9841 5
= 584 9842
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
imp 9840 9847
imp 9848 89
* 2150 267
s 9850
= 1265 9851
imp 9852 89
all 9853
imp 9854 89
* 1 9851
+ 9856 1263
= 584 9857
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
imp 9855 9862
imp 9863 89
imp 9849 9864
imp 9836 9865
* 271 584
s 9867
= 1415 9868
imp 9869 89
all 9870
imp 9871 89
* 1 9868
+ 9873 1413
= 591 9874
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
imp 9872 9879
imp 9880 89
imp 600 9881
imp 4903 9882
all 9883
spec 9884 5 1890
spec 9866 1 9885
= 2243 1146
imp 9887 89
all 9888
imp 9889 89
= 737 762
imp 9891 89
all 9892
imp 9893 89
= 2323 5
imp 9895 89
all 9896
imp 9897 89
imp 9898 4506
imp 9894 9899
= 634 17
imp 9901 89
all 9902
imp 9903 89
imp 108 2894
imp 9904 9905
all 9906
spec 125 6 1890
spec 9907 584 9908
spec 9900 861 9909
mp 983 9910 1890
spec 102 584 1890
mp 9890 9911 9912
mp 1150 9886 9913
mp 819 9914 1890
intro 9915
intro 9916
gen 9917
gen 9918
mp 9825 1890 9919
mp 9722 9920 1890
intro 9921
mp 9827 9832 9922
intro 9923
mp 9830 9831 9924
intro 9925
mp 9792 9793 9926
intro 9927
mp 1485 1890 9928
* 1154 17
s 9930
= 911 9931
imp 9932 89
all 9933
imp 9934 89
* 1 9931
+ 9936 909
= 112 9937
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
imp 9935 9942
imp 9943 89
= 634 9931
imp 9945 89
all 9946
imp 9947 89
+ 9936 127
= 112 9949
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
imp 9948 9954
imp 9955 89
* 1199 112
s 9957
= 2488 9958
imp 9959 89
all 9960
imp 9961 89
* 1 9958
+ 9963 267
= 127 9964
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
imp 9962 9969
imp 9970 89
= 7 9958
imp 9972 89
all 9973
imp 9974 89
+ 9963 5
= 127 9976
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
imp 9975 9981
imp 9982 89
imp 9983 2539
imp 9971 9984
* 2114 127
s 9986
= 169 9987
imp 9988 89
all 9989
imp 9990 89
* 1 9987
+ 9992 17
= 267 9993
imp 9994 89
all 9995
imp 9996 89
imp 9997 89
imp 9991 9998
imp 9999 89
= 7 9987
imp 10001 89
all 10002
imp 10003 89
+ 9992 5
= 267 10005
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
imp 10004 10010
imp 10011 89
imp 10012 104
imp 10000 10013
all 10014
= 169 456
imp 10016 89
all 10017
imp 10018 89
+ 9841 17
= 584 10020
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
imp 10019 10025
imp 10026 89
imp 9849 104
imp 10027 10028
all 10029
all 10030
= 591 534
imp 10032 89
all 10033
imp 10034 89
imp 10035 89
imp 532 10036
imp 10037 89
= 591 689
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
imp 688 10043
imp 10044 89
imp 10045 104
imp 10038 10046
all 10047
all 10048
all 10049
spec 702 17 1890
spec 10050 5 10051
spec 10031 633 10052
spec 10015 112 10053
spec 9985 6543 10054
mp 9956 10055 1890
= 2488 635
imp 10057 89
all 10058
imp 10059 89
= 2501 861
imp 10061 89
all 10062
imp 10063 89
* 861 112
s 10065
= 7 10066
imp 10067 89
all 10068
imp 10069 89
* 1 10066
+ 10071 5
= 127 10072
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
imp 10070 10077
imp 10078 89
= 832 9958
imp 10080 89
all 10081
imp 10082 89
+ 9963 830
= 127 10084
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
imp 10083 10089
imp 10090 89
imp 10079 10091
imp 10064 10092
imp 1150 9822
all 10094
spec 10095 127 1890
spec 10093 1 10096
spec 92 633 1890
mp 10060 10097 10098
mp 9722 10099 1890
mp 9944 10056 10100
mp 9701 9929 10101
intro 10102
mp 9704 9746 10103
intro 10104
mp 9745 1890 10105
intro 10106
gen 10107
mp 9724 9738 10108
intro 10109
dne 10110
intro 10111
mp 967 1890 1890
intro 10113
intro 10114
mp 969 1890 10115
intro 10116
dne 10117
mp 967 10112 10118
intro 10119
mp 868 1890 1890
intro 10121
intro 10122
mp 969 1890 10123
intro 10124
dne 10125
mp 868 10120 10126
intro 10127
mp 970 1890 1890
intro 10129
intro 10130
mp 972 1890 10131
intro 10132
dne 10133
mp 970 10128 10134
intro 10135
mp 247 1890 1890
intro 10137
intro 10138
mp 972 1890 10139
intro 10140
dne 10141
mp 247 10136 10142
intro 10143
mp 973 10144 1890
mp 9707 1890 10145
intro 10146
gen 10147
mp 975 1890 10148
intro 10149
dne 10150
mp 9700 1890 10151
intro 10152
gen 10153
mp 978 1890 10154
intro 10155
dne 10156
intro 10157
gen 10158
gen 10159
gen 10160
mp 1041 9699 10161
intro 10162
= 5 51
= 17 51
= 634 4692
imp 10166 89
all 10167
imp 10168 89
+ 9798 127
= 112 10170
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
imp 10169 10175
imp 10176 89
= 7 4692
imp 10178 89
all 10179
imp 10180 89
+ 9798 5
= 112 10182
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
imp 10181 10187
imp 10188 89
imp 10189 2230
imp 10177 10190
= 169 4767
imp 10192 89
all 10193
imp 10194 89
* 1 4767
+ 10196 17
= 127 10197
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
imp 10195 10202
imp 10203 89
= 7 4767
imp 10205 89
all 10206
imp 10207 89
+ 10196 5
= 127 10209
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
imp 10208 10214
imp 10215 89
imp 10216 104
imp 10204 10217
all 10218
= 584 534
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
imp 532 10224
imp 10225 89
= 584 689
imp 10227 89
all 10228
imp 10229 89
imp 10230 89
imp 688 10231
imp 10232 89
imp 10233 104
imp 10226 10234
all 10235
all 10236
all 10237
spec 702 5 1890
spec 10238 1 10239
spec 700 0 10240
spec 10219 17 10241
spec 10191 51 10242
mp 939 10243 1890
mp 247 10244 1890
intro 10245
mp 939 1890 1890
intro 10247
intro 10248
mp 941 1890 10249
intro 10250
dne 10251
mp 939 10246 10252
intro 10253
mp 927 1890 1890
intro 10255
intro 10256
mp 941 1890 10257
intro 10258
dne 10259
mp 927 10254 10260
intro 10261
mp 942 1890 1890
intro 10263
intro 10264
mp 944 1890 10265
intro 10266
dne 10267
mp 942 10262 10268
intro 10269
mp 944 1890 10139
intro 10271
dne 10272
mp 247 10270 10273
intro 10274
mp 945 10275 1890
mp 10165 1890 10276
intro 10277
gen 10278
mp 947 1890 10279
intro 10280
dne 10281
mp 10164 1890 10282
intro 10283
gen 10284
mp 950 1890 10285
intro 10286
dne 10287
intro 10288
gen 10289
gen 10290
mp 955 10163 10291
intro 10292
imp 979 89
all 10294
imp 10295 89
imp 906 10296
all 10297
imp 951 89
all 10299
imp 10300 89
ind 906
spec 10299 51 1890
mp 302 10303 9457
intro 10304
mp 10301 10302 10305
imp 1181 89
all 10307
imp 10308 89
spec 10307 1541 1890
* 112 584
s 10311
+ 10312 1
= 10313 1156
imp 10314 89
all 10315
imp 10316 89
+ 1161 10311
= 17 10318
imp 10319 89
all 10320
imp 10321 89
imp 10322 89
imp 10317 10323
imp 10324 89
imp 10325 89
imp 1153 10326
imp 10327 89
imp 10328 89
imp 247 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
imp 1029 10337
= 9311 874
imp 10339 89
all 10340
imp 10341 89
+ 879 9309
= 17 10343
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
imp 10342 10348
imp 10349 89
imp 10350 89
imp 7028 10351
imp 10352 89
imp 10353 89
imp 247 10354
imp 10355 89
imp 10356 89
all 10357
imp 10358 89
imp 10359 89
all 10360
imp 10361 89
imp 1292 10362
all 10363
spec 902 17 1890
spec 10364 5 10365
spec 10338 1 10366
mp 860 10367 1890
mp 899 10310 10368
intro 10369
mp 10309 1890 10370
intro 10371
gen 10372
mp 905 1890 10373
intro 10374
dne 10375
intro 10376
gen 10377
mp 10298 10306 10378
gen 10379
mp 908 10293 10380
intro 10381
* 267 591
s 10383
+ 10384 1
= 10385 4962
imp 10386 89
all 10387
imp 10388 89
+ 4967 10383
= 17 10390
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
imp 10389 10395
imp 10396 89
imp 10397 89
imp 9221 10398
imp 10399 89
imp 10400 89
imp 247 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
= 7 453
imp 10410 89
all 10411
imp 10412 89
* 1 453
+ 10414 5
= 584 10415
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
imp 10413 10420
imp 10421 89
imp 10422 266
imp 4957 10423
all 10424
all 10425
imp 10426 89
imp 10397 10427
imp 10428 89
imp 10429 89
all 10430
imp 10431 89
imp 10432 89
all 10433
imp 600 266
imp 4903 10435
all 10436
all 10437
imp 10438 89
imp 4921 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
= 795 764
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
imp 761 10452
imp 10453 89
imp 10454 266
imp 755 10455
all 10456
all 10457
imp 10458 89
imp 751 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
all 10467
all 10468
spec 787 5 1890
spec 10469 1 10470
spec 785 371 10471
spec 10447 5491 10472
* 584 762
s 10474
+ 10475 1
= 10476 4908
imp 10477 89
all 10478
imp 10479 89
+ 4913 10474
= 17 10481
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
imp 10480 10486
imp 10487 89
imp 10488 89
imp 9261 10489
imp 10490 89
imp 10491 89
imp 247 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
imp 6156 1748
all 10501
all 10502
* 591 795
s 10504
+ 10505 1
= 10506 6162
imp 10507 89
all 10508
imp 10509 89
+ 6167 10504
= 17 10511
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
imp 10510 10516
imp 10517 89
imp 10518 89
imp 10503 10519
imp 10520 89
imp 10521 89
imp 247 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
all 10528
imp 10529 89
= 112 240
imp 10531 89
all 10532
imp 10533 89
imp 10534 89
imp 238 10535
imp 10536 89
= 267 1420
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
imp 1419 10542
imp 10543 89
imp 9731 10544
imp 4903 10545
all 10546
all 10547
= 112 10481
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
imp 10480 10553
imp 10554 89
imp 10555 89
imp 10548 10556
imp 10557 89
imp 10558 89
imp 10537 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
spec 10528 5 1890
spec 10562 1 1890
= 232 4767
imp 10567 89
all 10568
imp 10569 89
+ 10196 51
= 127 10571
imp 10572 89
all 10573
imp 10574 89
imp 10575 89
imp 10570 10576
imp 10577 89
= 304 1146
imp 10579 89
all 10580
imp 10581 89
* 51 127
s 10583
= 7 10584
imp 10585 89
all 10586
imp 10587 89
* 1 10584
+ 10589 5
= 267 10590
imp 10591 89
all 10592
imp 10593 89
imp 10594 89
imp 10588 10595
imp 10596 89
imp 10597 10189
imp 10582 10598
spec 10425 0 1890
spec 10599 51 10600
spec 308 267 1890
mp 2500 10601 10602
mp 10578 10603 1890
mp 247 1890 10604
= 5 591
imp 10606 89
* 271 267
s 10608
= 1265 10609
imp 10610 89
all 10611
imp 10612 89
* 1 10609
+ 10614 1263
= 584 10615
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
imp 10613 10620
imp 10621 89
+ 271 1
= 10623 2552
imp 10624 89
all 10625
imp 10626 89
+ 2150 1
= 10628 2606
imp 10629 89
all 10630
imp 10631 89
* 2150 584
s 10633
= 7 10634
imp 10635 89
all 10636
imp 10637 89
* 1 10634
+ 10639 5
= 591 10640
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
imp 10638 10645
imp 10646 89
* 2150 127
s 10648
= 7 10649
imp 10650 89
all 10651
imp 10652 89
* 1 10649
+ 10654 5
= 267 10655
imp 10656 89
all 10657
imp 10658 89
imp 10659 89
imp 10653 10660
imp 10661 89
imp 10647 10662
imp 10632 10663
* 1 762
imp 771 10422
imp 6156 10666
all 10667
spec 10668 6 1890
spec 10664 10665 10669
= 10628 6
imp 10671 89
all 10672
imp 10673 89
imp 4506 10674
spec 175 6 1890
spec 10675 591 10676
mp 1343 10677 1890
mp 10627 10670 10678
= 737 795
imp 10680 89
all 10681
imp 10682 89
* 371 584
s 10684
= 7 10685
imp 10686 89
all 10687
imp 10688 89
* 1 10685
+ 10690 5
= 591 10691
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
imp 10689 10696
imp 10697 89
= 1415 10634
imp 10699 89
all 10700
imp 10701 89
+ 10639 1413
= 591 10703
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
imp 10702 10708
imp 10709 89
imp 10698 10710
imp 10683 10711
* 271 591
s 10713
= 1735 10714
imp 10715 89
all 10716
imp 10717 89
* 1 10714
+ 10719 1733
= 762 10720
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
imp 10718 10725
imp 10726 89
imp 771 10727
imp 2548 10728
all 10729
spec 10730 5 1890
spec 10712 1 10731
mp 1343 10732 1890
all 10668
imp 6196 805
all 10735
all 10736
= 737 2606
imp 10738 89
all 10739
imp 10740 89
imp 696 10698
imp 10741 10742
imp 10737 10743
s 2251
= 169 10745
imp 10746 89
all 10747
imp 10748 89
* 168 795
s 10750
= 7 10751
imp 10752 89
all 10753
imp 10754 89
* 1 10751
+ 10756 5
= 1412 10757
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
imp 10755 10762
imp 10763 89
imp 10764 771
imp 10749 10765
all 10766
all 10767
imp 10422 771
imp 6156 10769
imp 10768 10770
all 10771
* 168 1412
s 10773
= 7 10774
imp 10775 89
all 10776
imp 10777 89
* 1 10774
+ 10779 5
= 1732 10780
imp 10781 89
all 10782
imp 10783 89
imp 10784 89
imp 10778 10785
imp 10786 89
imp 10787 804
imp 583 10788
all 10789
all 10790
imp 600 804
imp 812 10792
imp 10791 10793
all 10794
all 10795
* 168 1732
s 10797
= 7 10798
imp 10799 89
all 10800
imp 10801 89
* 1 10798
+ 10803 5
= 2251 10804
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
imp 10802 10809
imp 10810 89
= 1412 593
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
imp 590 10816
imp 10817 89
imp 10811 10818
imp 583 10819
all 10820
all 10821
= 762 715
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
imp 713 10827
imp 10828 89
imp 10829 10764
imp 812 10830
imp 10822 10831
all 10832
all 10833
all 10834
* 168 2251
s 10836
= 7 10837
imp 10838 89
all 10839
imp 10840 89
* 1 10837
+ 10842 5
= 2329 10843
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
imp 10841 10848
imp 10849 89
imp 10850 600
imp 583 10851
all 10852
all 10853
imp 819 10787
imp 812 10855
imp 10854 10856
all 10857
all 10858
all 10859
all 10860
= 2410 797
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
imp 794 10866
imp 10867 89
imp 10868 600
imp 583 10869
all 10870
all 10871
= 2251 593
imp 10873 89
all 10874
imp 10875 89
imp 10876 89
imp 590 10877
imp 10878 89
imp 819 10879
imp 812 10880
imp 10872 10881
all 10882
all 10883
all 10884
all 10885
all 10886
spec 828 267 1890
spec 10887 127 10888
spec 10861 112 10889
spec 10835 17 10890
spec 10796 1146 10891
spec 10772 5 10892
spec 10744 1 10893
mp 10734 10894 1890
mp 4957 10895 1890
mp 266 10896 1890
mp 10422 10733 10897
mp 10622 10679 10898
intro 10899
= 25 762
imp 10901 89
all 10902
imp 10903 89
imp 2970 89
imp 10905 4506
imp 121 10906
spec 210 5 1890
spec 10907 591 10908
spec 5395 591 5396
mp 4957 10910 1890
mp 10904 10909 10911
mp 10607 10912 1890
mp 1343 10900 10913
mp 1277 1890 10914
intro 10915
* 17 1412
s 10917
+ 10918 1
* 1991 127
s 10920
= 10919 10921
imp 10922 89
all 10923
imp 10924 89
* 1 10921
+ 10926 10917
= 267 10927
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
imp 10925 10932
imp 10933 89
subst 3782 5 591 1890 2975
* 6200 127
s 10936
= 1415 10937
imp 10938 89
all 10939
imp 10940 89
* 1 10937
+ 10942 1413
= 267 10943
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 10941 10948
imp 10949 89
* 2552 112
s 10951
= 7 10952
imp 10953 89
all 10954
imp 10955 89
* 1 10952
+ 10957 5
= 127 10958
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
imp 10956 10963
imp 10964 89
= 5727 10952
imp 10966 89
all 10967
imp 10968 89
+ 10957 591
= 127 10970
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
imp 10969 10975
imp 10976 89
+ 2552 1
* 2606 127
s 10979
= 10978 10980
imp 10981 89
all 10982
imp 10983 89
* 1 10980
+ 10985 762
= 267 10986
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
imp 10984 10991
imp 10992 89
= 7 10980
imp 10994 89
all 10995
imp 10996 89
+ 10985 5
= 267 10998
imp 10999 89
all 11000
imp 11001 89
imp 11002 89
imp 10997 11003
imp 11004 89
= 591 1
imp 11005 11006
imp 10993 11007
* 3221 267
s 11009
= 169 11010
imp 11011 89
all 11012
imp 11013 89
* 1 11010
+ 11015 17
= 584 11016
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
imp 11014 11021
imp 11022 89
= 7 11010
imp 11024 89
all 11025
imp 11026 89
+ 11015 5
= 584 11028
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
imp 11027 11033
imp 11034 89
imp 11035 104
imp 11023 11036
all 11037
= 169 10685
imp 11039 89
all 11040
imp 11041 89
+ 10690 17
= 591 11043
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
imp 11042 11048
imp 11049 89
imp 10698 104
imp 11050 11051
all 11052
all 11053
= 762 534
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
imp 532 11059
imp 11060 89
= 762 689
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
imp 688 11066
imp 11067 89
imp 11068 104
imp 11061 11069
all 11070
all 11071
all 11072
spec 702 112 1890
spec 11073 17 11074
spec 11054 591 11075
spec 11038 584 11076
spec 11008 1 11077
* 2552 267
s 11079
= 5727 11080
imp 11081 89
all 11082
imp 11083 89
* 1 11080
+ 11085 591
= 584 11086
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
imp 11084 11091
imp 11092 89
= 10978 2552
imp 11094 89
all 11095
imp 11096 89
+ 2606 1
= 11098 2606
imp 11099 89
all 11100
imp 11101 89
* 2606 584
s 11103
= 7 11104
imp 11105 89
all 11106
imp 11107 89
* 1 11104
+ 11109 5
= 591 11110
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
imp 11108 11115
imp 11116 89
imp 11117 11005
imp 11102 11118
spec 10668 591 1890
spec 11119 584 11120
spec 92 1146 1890
mp 11097 11121 11122
mp 11093 11123 1890
mp 10977 11078 11124
= 169 497
imp 11126 89
all 11127
imp 11128 89
* 1 497
+ 11130 17
= 267 11131
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
imp 11129 11136
imp 11137 89
subst 11138 5 591 1890 1890
mp 10965 11125 11139
subst 10950 584 1 11140 1890
subst 10934 591 5 10935 11141
mp 1277 1890 11142
intro 11143
mp 10607 10916 11144
intro 11145
dne 11146
intro 11147
intro 11148
gen 11149
gen 11150
mp 9221 1890 11151
mp 10397 11152 1890
intro 11153
mp 10400 10605 11154
intro 11155
mp 10403 10566 11156
intro 11157
mp 10564 10565 11158
intro 11159
intro 11160
mp 10426 1890 1890
intro 11162
intro 11163
mp 10428 1890 11164
intro 11165
dne 11166
mp 10426 11161 11167
intro 11168
mp 10397 1890 1890
intro 11170
intro 11171
mp 10428 1890 11172
intro 11173
dne 11174
mp 10397 11169 11175
intro 11176
mp 10429 11177 1890
mp 10530 1890 11178
intro 11179
gen 11180
mp 10431 1890 11181
intro 11182
dne 11183
mp 10500 1890 11184
intro 11185
gen 11186
mp 10434 10473 11187
intro 11188
dne 11189
intro 11190
mp 751 1890 1890
intro 11192
intro 11193
mp 850 1890 11194
intro 11195
dne 11196
mp 751 11191 11197
intro 11198
mp 848 1890 1890
intro 11200
intro 11201
mp 850 1890 11202
intro 11203
dne 11204
mp 848 11199 11205
intro 11206
mp 851 1890 1890
intro 11208
intro 11209
mp 853 1890 11210
intro 11211
dne 11212
mp 851 11207 11213
intro 11214
mp 853 1890 10139
intro 11216
dne 11217
mp 247 11215 11218
intro 11219
mp 854 11220 1890
mp 10409 1890 11221
intro 11222
gen 11223
mp 856 1890 11224
intro 11225
dne 11226
mp 9218 1890 11227
intro 11228
gen 11229
mp 859 1890 11230
intro 11231
dne 11232
intro 11233
gen 11234
gen 11235
gen 11236
mp 903 10382 11237
intro 11238
* 371 591
s 11240
= 7 11241
imp 11242 89
all 11243
imp 11244 89
* 1 11241
+ 11246 5
= 762 11247
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
imp 11245 11252
imp 11253 89
imp 11254 89
all 11255
imp 804 89
all 11257
imp 11258 89
= 1412 259
imp 11260 89
all 11261
imp 11262 89
imp 11263 89
imp 257 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
all 11269
spec 408 584 1890
spec 11270 267 11271
spec 11259 5 11272
= 169 11241
imp 11274 89
all 11275
imp 11276 89
+ 11246 17
= 762 11278
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
imp 11277 11283
imp 11284 89
* 633 762
s 11286
= 7 11287
imp 11288 89
all 11289
imp 11290 89
* 1 11287
+ 11292 5
= 795 11293
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
imp 11291 11298
imp 11299 89
* 633 584
s 11301
= 169 11302
imp 11303 89
all 11304
imp 11305 89
* 1 11302
+ 11307 17
= 591 11308
imp 11309 89
all 11310
imp 11311 89
imp 11312 89
imp 11306 11313
imp 11314 89
= 7 11302
imp 11316 89
all 11317
imp 11318 89
+ 11307 5
= 591 11320
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
imp 11319 11325
imp 11326 89
imp 11327 104
imp 11315 11328
* 635 591
s 11330
= 169 11331
imp 11332 89
all 11333
imp 11334 89
* 1 11331
+ 11336 17
= 762 11337
imp 11338 89
all 11339
imp 11340 89
imp 11341 89
imp 11335 11342
imp 11343 89
= 7 11331
imp 11345 89
all 11346
imp 11347 89
+ 11336 5
= 762 11349
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
imp 11348 11354
imp 11355 89
imp 11356 104
imp 11344 11357
all 11358
* 371 762
s 11360
= 169 11361
imp 11362 89
all 11363
imp 11364 89
* 1 11361
+ 11366 17
= 795 11367
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
imp 11365 11372
imp 11373 89
= 7 11361
imp 11375 89
all 11376
imp 11377 89
+ 11366 5
= 795 11379
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
imp 11378 11384
imp 11385 89
imp 11386 104
imp 11374 11387
all 11388
all 11389
= 1412 534
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
imp 532 11395
imp 11396 89
= 1412 689
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
imp 688 11402
imp 11403 89
imp 11404 104
imp 11397 11405
all 11406
all 11407
all 11408
spec 702 267 1890
spec 11409 127 11410
spec 11390 17 11411
spec 11359 1 11412
spec 11329 5 11413
= 737 127
imp 11415 89
all 11416
imp 11417 89
= 634 267
imp 11419 89
all 11420
imp 11421 89
imp 11300 11327
imp 11422 11423
imp 755 10765
all 11425
spec 11426 17 1890
spec 11424 1 11427
mp 11418 11428 1890
mp 11254 11429 1890
mp 9849 11414 11430
mp 10027 11431 1890
subst 11300 1 5 11432 1890
mp 11285 1890 11433
intro 11434
gen 11435
mp 11256 11273 11436
intro 11437
dne 11438
intro 11439
intro 11440
intro 11441
gen 11442
gen 11443
gen 11444
gen 11445
gen 11446
gen 11447
gen 11448
mp 829 11239 11449
intro 11450
imp 436 356
imp 317 11452
all 11453
= 8090 5
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
imp 11454 11459
imp 11460 89
imp 11461 89
imp 317 11462
imp 11463 89
imp 11464 89
all 11465
+ 584 112
+ 11467 1
= 11468 5
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
imp 359 11473
imp 11474 89
imp 11475 89
imp 317 11476
imp 11477 89
imp 11478 89
all 11479
imp 11480 89
spec 369 113 1890
spec 11481 5 11482
imp 804 266
imp 983 11484
all 11485
all 11486
imp 11487 89
imp 1053 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
all 11494
imp 11495 89
imp 771 722
imp 755 11497
all 11498
all 11499
imp 11500 89
all 11501
imp 3483 356
imp 317 11503
all 11504
= 1724 5
imp 11506 89
all 11507
imp 11508 89
imp 804 722
imp 983 11510
all 11511
all 11512
imp 11513 89
all 11514
imp 11515 89
imp 11509 11516
imp 11505 11517
imp 317 11518
imp 10764 722
imp 583 11520
all 11521
all 11522
imp 11523 89
all 11524
imp 11525 89
imp 3596 11526
imp 359 11527
imp 317 11528
all 11529
= 1732 593
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
imp 590 11535
imp 11536 89
imp 11537 722
imp 583 11538
all 11539
all 11540
imp 11541 89
all 11542
imp 11543 89
imp 9898 11544
imp 359 11545
imp 317 11546
all 11547
all 11548
spec 735 127 1890
spec 11549 112 11550
spec 11530 17 11551
spec 11519 1 11552
mp 317 11553 1890
mp 11454 11554 1890
= 1506 8089
imp 11556 89
all 11557
imp 11558 89
= 1724 11467
imp 11560 89
all 11561
imp 11562 89
imp 11472 11509
imp 11563 11564
imp 108 3596
imp 3560 11566
all 11567
spec 125 127 1890
spec 11568 7468 11569
spec 11565 1 11570
= 7468 7468
spec 11557 5 1890
refl 7468
law 11574
mp 11572 11573 11575
intro 11576
mp 11559 11571 11577
mp 11458 11578 1890
mp 2392 11555 11579
= 2488 1348
imp 11581 89
all 11582
imp 11583 89
+ 1353 267
= 17 11585
imp 11586 89
all 11587
imp 11588 89
imp 11589 89
imp 11584 11590
imp 11591 89
imp 10764 266
imp 1343 11593
all 11594
all 11595
imp 11596 89
imp 11592 11597
imp 11598 89
imp 11599 89
all 11600
imp 11601 89
imp 11602 89
all 11603
imp 11604 89
s 5423
= 634 11606
imp 11607 89
all 11608
imp 11609 89
* 1 11606
+ 11611 127
= 5 11612
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
imp 11610 11617
imp 11618 89
= 127 10415
imp 11620 89
all 11621
imp 11622 89
imp 11623 89
imp 10413 11624
imp 11625 89
= 112 10415
imp 11627 89
all 11628
imp 11629 89
imp 11630 89
imp 10413 11631
imp 11632 89
imp 11626 11633
imp 983 11634
all 11635
all 11636
imp 11637 89
imp 11619 11638
imp 11639 89
imp 11640 89
all 11641
imp 3483 488
imp 317 11643
all 11644
= 8 584
imp 11646 89
all 11647
imp 11648 89
imp 11649 569
imp 317 11650
all 11651
* 861 127
s 11653
= 169 11654
imp 11655 89
all 11656
imp 11657 89
* 1 11654
+ 11659 17
= 5 11660
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
imp 11658 11665
imp 11666 89
= 267 593
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
imp 590 11672
imp 11673 89
imp 11674 607
imp 1343 11675
all 11676
all 11677
imp 11678 89
imp 11667 11679
imp 11680 89
imp 11681 89
all 11682
imp 11683 89
imp 352 11684
imp 11652 11685
imp 565 11686
imp 352 440
imp 317 11688
all 11689
= 5 10020
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
imp 10019 11695
imp 11696 89
= 584 764
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
imp 761 11702
imp 11703 89
= 112 764
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
imp 761 11709
imp 11710 89
imp 11704 11711
imp 583 11712
all 11713
all 11714
imp 11715 89
imp 11697 11716
imp 11717 89
imp 11718 89
all 11719
imp 11720 89
imp 436 11721
imp 11690 11722
imp 432 11723
all 11724
spec 623 1 1890
spec 622 5 11726
spec 11725 112 11727
spec 11687 17 11728
mp 313 11729 1890
mp 11645 11730 1890
= 11468 17
imp 11732 89
all 11733
imp 11734 89
= 113 11467
imp 11736 89
all 11737
imp 11738 89
+ 591 127
= 128 11740
imp 11741 89
all 11742
imp 11743 89
+ 11740 1
= 11745 5
imp 11746 89
all 11747
imp 11748 89
imp 11749 707
imp 11744 11750
spec 3039 8089 3040
spec 11751 5 11752
+ 17 267
= 11754 8089
spec 11737 267 1890
spec 1893 267 1894
mp 11755 11756 11757
intro 11758
mp 11739 11753 11759
mp 11735 11760 1890
mp 117 11731 11761
= 2501 1460
imp 11763 89
all 11764
imp 11765 89
+ 1465 584
= 17 11767
imp 11768 89
all 11769
imp 11770 89
imp 11771 89
imp 11766 11772
imp 11773 89
imp 10787 266
imp 1455 11775
all 11776
all 11777
imp 11778 89
imp 11774 11779
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
spec 11785 1 1890
imp 804 11633
imp 983 11789
all 11790
all 11791
imp 11792 89
imp 11619 11793
imp 11794 89
spec 11600 17 1890
mp 11619 1890 1890
= 267 10691
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
imp 10689 11802
imp 11803 89
= 127 10691
imp 11805 89
all 11806
imp 11807 89
imp 11808 89
imp 10689 11809
imp 11810 89
imp 11804 11811
imp 9894 11812
= 267 764
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
imp 761 11818
imp 11819 89
imp 11704 11820
imp 1455 11821
all 11822
spec 11823 5 1890
spec 11813 1 11824
mp 983 11825 1890
* 371 795
s 11827
= 7 11828
imp 11829 89
all 11830
imp 11831 89
* 1 11828
+ 11833 5
= 1412 11834
imp 11835 89
all 11836
imp 11837 89
imp 11838 89
imp 11832 11839
imp 11840 89
imp 11841 11804
imp 9894 11842
imp 10787 11704
imp 1455 11844
all 11845
spec 11846 5 1890
spec 11843 1 11847
mp 983 11848 1890
mp 804 11849 1890
mp 11626 11826 11850
intro 11851
intro 11852
gen 11853
gen 11854
mp 11792 11797 11855
intro 11856
mp 11795 11796 11857
intro 11858
mp 11602 11788 11859
intro 11860
intro 11861
mp 11637 1890 1890
intro 11863
intro 11864
mp 11639 1890 11865
intro 11866
dne 11867
mp 11637 11862 11868
intro 11869
intro 11797
intro 11871
mp 11639 1890 11872
intro 11873
dne 11874
mp 11619 11870 11875
intro 11876
mp 11640 11877 1890
mp 11787 1890 11878
intro 11879
gen 11880
mp 11642 11762 11881
intro 11882
dne 11883
mp 11605 1890 11884
intro 11885
gen 11886
mp 11502 11580 11887
intro 11888
dne 11889
intro 11890
mp 11458 1890 1890
intro 11892
intro 11893
mp 11460 1890 11894
intro 11895
dne 11896
mp 11458 11891 11897
intro 11898
mp 11454 1890 1890
intro 11900
intro 11901
mp 11460 1890 11902
intro 11903
dne 11904
mp 11454 11899 11905
intro 11906
mp 11461 1890 1890
intro 11908
intro 11909
mp 11463 1890 11910
intro 11911
dne 11912
mp 11461 11907 11913
intro 11914
mp 317 1890 1890
intro 11916
intro 11917
mp 11463 1890 11918
intro 11919
dne 11920
mp 317 11915 11921
intro 11922
mp 11464 11923 1890
mp 11496 1890 11924
intro 11925
gen 11926
mp 11466 11483 11927
intro 11928
dne 11929
gen 11930
gen 11931
gen 11932
gen 11933
mp 788 11451 11934
intro 11935
= 169 127
imp 11937 89
all 11938
imp 11939 89
imp 771 11633
imp 11940 11941
all 11942
all 11943
imp 11944 89
all 11945
imp 11946 89
imp 352 11947
all 11948
spec 11948 5 1890
mp 2951 11950 8103
intro 11951
= 169 633
imp 11953 89
all 11954
imp 11955 89
imp 11956 11941
all 11957
all 11958
imp 11959 89
all 11960
imp 11961 89
imp 495 11962
imp 11948 11963
all 11964
= 2 17
imp 11966 89
all 11967
imp 11968 89
imp 251 723
all 11970
all 11971
imp 11972 89
all 11973
imp 11974 89
imp 11969 11975
ind 11948
= 0 259
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
imp 257 11982
imp 11983 89
imp 10422 11984
imp 251 11985
all 11986
all 11987
spec 11973 0 1890
= 169 17
imp 11990 89
all 11991
imp 11992 89
spec 181 5 1890
= 737 0
imp 11995 89
all 11996
imp 11997 89
imp 97 4506
imp 11998 11999
spec 9907 0 9908
spec 12000 5 12001
mp 251 12002 1890
spec 97 5 1890
mp 11969 12003 12004
mp 11993 11994 12005
intro 12006
dne 12007
intro 12008
intro 12009
gen 12010
gen 12011
mp 11988 11989 12012
intro 12013
intro 12014
mp 11976 11977 12015
mp 352 1890 1890
= 169 635
imp 12018 89
all 12019
imp 12020 89
imp 804 607
imp 12021 12022
all 12023
all 12024
imp 12025 89
all 12026
imp 12027 89
imp 10698 89
all 12029
imp 771 89
all 12031
imp 12032 89
= 795 259
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
imp 257 12038
imp 12039 89
imp 12040 89
all 12041
imp 12042 89
all 12043
spec 408 267 1890
spec 12044 127 12045
spec 12033 5 12046
imp 10764 11711
imp 865 12048
all 12049
all 12050
imp 12051 89
all 12052
imp 12053 89
* 633 267
s 12055
= 169 12056
imp 12057 89
all 12058
imp 12059 89
* 1 12056
+ 12061 17
= 5 12062
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
imp 12060 12067
imp 12068 89
imp 11820 11711
imp 755 12070
all 12071
all 12072
imp 12073 89
imp 12069 12074
imp 12075 89
imp 12076 89
all 12077
= 304 267
imp 12079 89
all 12080
imp 12081 89
imp 3483 2184
imp 317 12083
all 12084
* 635 584
s 12086
= 169 12087
imp 12088 89
all 12089
imp 12090 89
* 1 12087
+ 12092 17
= 5 12093
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
imp 12091 12098
imp 12099 89
= 584 797
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
imp 794 12105
imp 12106 89
= 112 797
imp 12108 89
all 12109
imp 12110 89
imp 12111 89
imp 794 12112
imp 12113 89
imp 12107 12114
imp 983 12115
all 12116
all 12117
imp 12118 89
imp 12100 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
imp 3483 12124
imp 12085 12125
imp 12082 12126
= 304 584
imp 12128 89
all 12129
imp 12130 89
imp 352 3515
imp 317 12132
all 12133
= 5 11278
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
imp 11277 12139
imp 12140 89
= 591 10757
imp 12142 89
all 12143
imp 12144 89
imp 12145 89
imp 10755 12146
imp 12147 89
= 112 10757
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
imp 10755 12153
imp 12154 89
imp 12148 12155
imp 583 12156
all 12157
all 12158
imp 12159 89
imp 12141 12160
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
imp 11649 12165
imp 12134 12166
imp 12131 12167
all 12168
= 762 593
imp 12170 89
all 12171
imp 12172 89
imp 12173 89
imp 590 12174
imp 12175 89
imp 12176 607
imp 583 12177
all 12178
all 12179
imp 12180 89
imp 579 12181
imp 12182 89
imp 12183 89
all 12184
imp 12185 89
imp 352 12186
imp 572 12187
imp 565 12188
all 12189
all 12190
spec 623 5 1890
spec 12191 112 12192
spec 12169 17 12193
spec 12127 1 12194
mp 432 12195 1890
= 8 591
imp 12197 89
all 12198
imp 12199 89
imp 12200 2184
imp 317 12201
spec 12202 1 1890
mp 317 12203 1890
= 128 584
imp 12205 89
all 12206
imp 12207 89
= 25 267
imp 12209 89
all 12210
imp 12211 89
imp 2392 108
imp 12212 12213
spec 125 1 1890
spec 124 112 12215
spec 12214 267 12216
mp 436 12217 1890
mp 12208 12218 1890
mp 11649 12204 12219
intro 12220
intro 12221
gen 12222
mp 443 12196 12223
= 2243 127
imp 12225 89
all 12226
imp 12227 89
imp 9898 108
imp 10904 12229
spec 124 584 12215
spec 12230 112 12231
* 633 591
s 12233
= 7 12234
imp 12235 89
all 12236
imp 12237 89
* 1 12234
+ 12239 5
= 762 12240
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
imp 12238 12245
imp 12246 89
= 8 762
imp 12248 89
all 12249
imp 12250 89
imp 12247 12251
= 8 795
imp 12253 89
all 12254
imp 12255 89
imp 804 12256
all 12257
= 8 1412
imp 12259 89
all 12260
imp 12261 89
imp 11266 12262
all 12263
all 12264
spec 628 584 1890
spec 12265 267 12266
spec 12258 17 12267
spec 12252 1 12268
mp 10698 12269 1890
mp 12200 12232 12270
mp 12228 12271 1890
mp 436 12224 12272
imp 10787 12114
imp 1150 12274
all 12275
all 12276
imp 12277 89
all 12278
imp 12279 89
spec 12278 1 1890
= 5 267
imp 12282 89
= 737 591
imp 12284 89
all 12285
imp 12286 89
= 584 11379
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
imp 11378 12292
imp 12293 89
= 127 11379
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
imp 11378 12299
imp 12300 89
imp 12294 12301
imp 12287 12302
= 267 10757
imp 12304 89
all 12305
imp 12306 89
imp 12307 89
imp 10755 12308
imp 12309 89
imp 12148 12310
imp 1343 12311
all 12312
spec 12313 5 1890
spec 12303 1 12314
mp 755 12315 1890
* 371 1412
s 12317
= 7 12318
imp 12319 89
all 12320
imp 12321 89
* 1 12318
+ 12323 5
= 1732 12324
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
imp 12322 12329
imp 12330 89
imp 12331 12294
imp 12287 12332
imp 10811 12148
imp 1343 12334
all 12335
spec 12336 5 1890
spec 12333 1 12337
mp 755 12338 1890
mp 10764 12339 1890
mp 11820 12316 12340
intro 12341
= 25 584
imp 12343 89
all 12344
imp 12345 89
spec 10907 267 10908
spec 5395 267 5396
mp 865 12348 1890
mp 12346 12347 12349
mp 12283 12350 1890
mp 755 12342 12351
mp 11711 1890 12352
intro 12353
* 6 762
s 12355
= 169 12356
imp 12357 89
all 12358
imp 12359 89
* 1 12356
+ 12361 17
= 127 12362
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
imp 12360 12367
imp 12368 89
subst 3782 5 267 1890 2975
* 861 795
s 12371
= 7 12372
imp 12373 89
all 12374
imp 12375 89
* 1 12372
+ 12377 5
= 1412 12378
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
imp 12376 12383
imp 12384 89
* 1146 762
s 12386
= 7 12387
imp 12388 89
all 12389
imp 12390 89
* 1 12387
+ 12392 5
= 127 12393
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
imp 12391 12398
imp 12399 89
= 634 12372
imp 12401 89
all 12402
imp 12403 89
+ 12377 127
= 1412 12405
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
imp 12404 12410
imp 12411 89
* 1146 1412
s 12413
= 2488 12414
imp 12415 89
all 12416
imp 12417 89
* 1 12414
+ 12419 267
= 1732 12420
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
imp 12418 12425
imp 12426 89
= 7 12414
imp 12428 89
all 12429
imp 12430 89
+ 12419 5
= 1732 12432
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
imp 12431 12437
imp 12438 89
imp 12439 2539
imp 12427 12440
* 2552 1732
s 12442
= 169 12443
imp 12444 89
all 12445
imp 12446 89
* 1 12443
+ 12448 17
= 2251 12449
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
imp 12447 12454
imp 12455 89
= 7 12443
imp 12457 89
all 12458
imp 12459 89
+ 12448 5
= 2251 12461
imp 12462 89
all 12463
imp 12464 89
imp 12465 89
imp 12460 12466
imp 12467 89
imp 12468 104
imp 12456 12469
all 12470
* 371 2251
s 12472
= 169 12473
imp 12474 89
all 12475
imp 12476 89
* 1 12473
+ 12478 17
= 2329 12479
imp 12480 89
all 12481
imp 12482 89
imp 12483 89
imp 12477 12484
imp 12485 89
= 7 12473
imp 12487 89
all 12488
imp 12489 89
+ 12478 5
= 2329 12491
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
imp 12490 12496
imp 12497 89
imp 12498 104
imp 12486 12499
all 12500
all 12501
= 2410 534
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
imp 532 12507
imp 12508 89
= 2410 689
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
imp 688 12514
imp 12515 89
imp 12516 104
imp 12509 12517
all 12518
all 12519
all 12520
spec 702 795 1890
spec 12521 762 12522
spec 12502 267 12523
spec 12471 112 12524
spec 12441 1 12525
mp 12412 12526 1890
mp 12385 12527 1890
subst 12400 112 1 12528 1890
intro 12529
* 6 1412
s 12531
= 169 12532
imp 12533 89
all 12534
imp 12535 89
* 1 12532
+ 12537 17
= 1732 12538
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
imp 12536 12543
imp 12544 89
= 1 584
refl 267
law 12547
subst 12546 267 5 12370 12548
subst 12545 5 267 12549 1890
mp 12385 12530 12550
subst 12369 267 5 12370 12551
mp 11711 1890 12552
intro 12553
mp 12283 12354 12554
intro 12555
dne 12556
intro 12557
intro 12558
gen 12559
gen 12560
mp 12051 12281 12561
intro 12562
intro 12563
mp 12073 1890 1890
intro 12565
intro 12566
mp 12075 1890 12567
intro 12568
dne 12569
mp 12073 12564 12570
intro 12571
mp 12069 1890 1890
intro 12573
intro 12574
mp 12075 1890 12575
intro 12576
dne 12577
mp 12069 12572 12578
intro 12579
mp 12076 12580 1890
mp 12280 1890 12581
intro 12582
gen 12583
mp 12078 12273 12584
intro 12585
dne 12586
mp 12054 1890 12587
intro 12588
gen 12589
mp 12030 12047 12590
intro 12591
dne 12592
mp 12028 1890 12593
intro 12594
gen 12595
mp 11946 12017 12596
intro 12597
dne 12598
intro 12599
= 25 168
imp 12601 89
all 12602
imp 12603 89
imp 186 108
imp 12604 12605
spec 124 193 12215
spec 12606 17 12607
spec 102 1 1890
mp 102 12608 12609
mp 495 12610 1890
mp 352 12600 12611
intro 12612
intro 12613
gen 12614
mp 11965 12016 12615
mp 11949 11952 12616
intro 12617
intro 12618
intro 12619
gen 12620
gen 12621
gen 12622
gen 12623
mp 736 11936 12624
intro 12625
+ 542 5
= 12627 267
imp 12628 89
all 12629
imp 12630 89
imp 12631 89
imp 688 12632
imp 12633 89
+ 542 17
= 12635 267
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
imp 532 12640
imp 12641 89
= 737 12056
imp 12643 89
all 12644
imp 12645 89
* 12056 1
+ 12647 112
= 12648 584
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
imp 12646 12653
imp 12654 89
= 7 12056
imp 12656 89
all 12657
imp 12658 89
+ 12647 5
= 12660 584
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
imp 12659 12665
imp 12666 89
imp 12667 2970
imp 12655 12668
* 12087 1
+ 12670 17
= 12671 591
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
imp 12091 12676
imp 12677 89
= 7 12087
imp 12679 89
all 12680
imp 12681 89
+ 12670 5
= 12683 591
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
imp 12682 12688
imp 12689 89
imp 12690 104
imp 12678 12691
all 12692
= 659 762
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
imp 658 12698
imp 12699 89
= 377 762
imp 12701 89
all 12702
imp 12703 89
imp 12704 89
imp 375 12705
imp 12706 89
imp 12707 104
imp 12700 12708
all 12709
all 12710
spec 678 127 1890
spec 12711 252 12712
spec 12693 5 12713
spec 12669 1 12714
+ 12061 5
= 584 12716
imp 12717 89
all 12718
imp 12719 89
imp 12720 89
imp 12659 12721
imp 12722 89
imp 12723 12667
* 586 1
+ 12725 5
= 12726 591
imp 12727 89
all 12728
imp 12729 89
imp 12730 89
imp 590 12731
imp 12732 89
imp 600 12733
all 12734
= 762 259
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
imp 257 12740
imp 12741 89
= 391 762
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
imp 257 12747
imp 12748 89
imp 12742 12749
all 12750
all 12751
spec 683 127 1890
spec 12752 112 12753
spec 12735 17 12754
spec 12724 5 12755
mp 541 12756 1890
mp 12642 12715 12757
spec 12724 1 12755
mp 696 12759 1890
mp 12634 12758 12760
intro 12761
intro 12762
gen 12763
gen 12764
gen 12765
gen 12766
gen 12767
mp 703 12626 12768
intro 12769
mp 257 1890 1890
intro 12771
intro 12772
mp 265 1890 12773
intro 12774
dne 12775
mp 257 1890 12776
mp 263 1890 1890
intro 12778
intro 12779
mp 265 1890 12780
intro 12781
dne 12782
spec 12637 1 1890
* 500 5
+ 12785 17
= 12786 1
refl 127
law 12788
subst 2185 127 259 1890 12789
= 12786 42
= 542 533
spec 66 253 1890
spec 12792 1 12793
refl 391
law 12795
subst 12791 390 258 12794 12796
subst 12787 259 127 12790 12797
mp 392 12784 12798
intro 12799
mp 12639 1890 12800
intro 12801
gen 12802
mp 262 12783 12803
intro 12804
dne 12805
mp 395 12777 12806
intro 12807
intro 12808
gen 12809
gen 12810
gen 12811
gen 12812
mp 684 12770 12813
intro 12814
imp 645 89
all 12816
+ 640 17
= 641 12818
= 5669 1892
imp 12820 3181
= 7418 13
imp 12822 3208
all 12823
spec 46 112 1890
spec 12824 17 12825
spec 12821 640 12826
+ 9708 127
= 12828 1
= 584 1
* 635 1
+ 12831 112
+ 9708 112
= 12832 12833
imp 352 2970
imp 121 12835
spec 214 5 1890
spec 12836 1 12837
= 737 635
imp 12839 89
all 12840
imp 12841 89
= 634 861
imp 12843 89
all 12844
imp 12845 89
+ 1003 112
= 12847 584
+ 12831 127
= 12849 584
imp 12850 204
imp 12848 12851
imp 12846 12852
= 2488 1146
imp 12854 89
all 12855
imp 12856 89
+ 1347 127
= 12858 591
* 861 1
+ 12860 267
= 12861 591
imp 12862 204
imp 12859 12863
imp 12857 12864
all 12865
= 2501 2552
imp 12867 89
all 12868
imp 12869 89
+ 1459 267
= 12871 762
* 1146 1
+ 12873 17
= 12874 762
imp 12875 204
imp 12872 12876
imp 12870 12877
all 12878
all 12879
= 634 2606
imp 12881 89
all 12882
imp 12883 89
+ 2553 112
= 12885 795
* 2552 1
+ 12887 17
= 12888 795
imp 12889 204
imp 12886 12890
imp 12884 12891
all 12892
all 12893
all 12894
= 641 1412
= 644 1412
imp 12897 204
imp 12896 12898
imp 639 12899
all 12900
all 12901
all 12902
all 12903
spec 653 267 1890
spec 12904 127 12905
spec 12895 17 12906
spec 12880 112 12907
spec 12866 1 12908
spec 12853 5 12909
mp 12842 12910 1890
mp 645 12911 1890
mp 642 12912 1890
mp 108 12838 12913
= 2488 861
imp 12915 89
all 12916
imp 12917 89
= 12828 584
= 12832 584
imp 12920 352
imp 12919 12921
imp 12918 12922
= 2501 1146
imp 12924 89
all 12925
imp 12926 89
+ 1347 267
= 12928 591
+ 12860 127
= 12930 591
imp 12931 204
imp 12929 12932
imp 12927 12933
all 12934
= 5727 2552
imp 12936 89
all 12937
imp 12938 89
+ 1459 584
= 12940 762
imp 12941 12876
imp 12939 12942
all 12943
all 12944
spec 12895 112 12906
spec 12945 17 12946
spec 12935 5 12947
spec 12923 1 12948
mp 639 12949 1890
mp 642 12950 1890
mp 645 12951 1890
mp 204 12914 12952
subst 3782 5 1 12953 2975
subst 2871 1 5 12954 2873
refl 12818
law 12956
subst 12834 5 1 12955 12957
= 1 12847
refl 644
law 12960
subst 12959 644 267 1890 12961
subst 12830 644 12818 12958 12962
subst 12829 267 12818 12963 1890
mp 12819 12827 12964
mp 3105 1890 12965
intro 12966
gen 12967
mp 12817 1890 12968
intro 12969
dne 12970
mp 37 1890 12971
intro 12972
gen 12973
mp 662 1890 12974
intro 12975
dne 12976
intro 12977
mp 670 1890 1890
intro 12979
intro 12980
mp 672 1890 12981
intro 12982
dne 12983
mp 670 12978 12984
intro 12985
mp 375 1890 1890
intro 12987
intro 12988
mp 672 1890 12989
intro 12990
dne 12991
mp 375 12986 12992
intro 12993
mp 673 12994 1890
intro 12995
mp 663 1890 1890
intro 12997
intro 12998
mp 665 1890 12999
intro 13000
dne 13001
mp 663 12996 13002
intro 13003
mp 658 1890 1890
intro 13005
intro 13006
mp 665 1890 13007
intro 13008
dne 13009
mp 658 13004 13010
intro 13011
mp 666 13012 1890
intro 13013
intro 13014
gen 13015
gen 13016
gen 13017
gen 13018
mp 679 12815 13019
intro 13020
s 12828
+ 13022 1
= 13023 12828
imp 13024 89
all 13025
imp 13026 89
spec 181 641 1890
+ 12847 1
= 13029 12828
imp 13030 89
all 13031
imp 13032 89
= 13023 12847
imp 13034 89
all 13035
imp 13036 89
+ 10065 267
s 13038
+ 13039 1
+ 5718 127
= 13040 13041
imp 13042 89
all 13043
imp 13044 89
+ 13041 1
= 13046 5
imp 13047 89
all 13048
imp 13049 89
= 13040 5
imp 13051 89
all 13052
imp 13053 89
imp 13050 13054
imp 13045 13055
* 1146 127
+ 13057 584
s 13058
+ 13059 1
= 13060 17
imp 13061 89
all 13062
imp 13063 89
= 13060 5
imp 13065 89
all 13066
imp 13067 89
imp 108 13068
imp 13064 13069
all 13070
s 641
spec 125 13072 1890
spec 13071 644 13073
spec 13056 641 13074
+ 9708 635
+ 13076 1
= 13077 12847
imp 13078 89
all 13079
imp 13080 89
= 13023 13076
imp 13082 89
all 13083
imp 13084 89
+ 10065 861
= 13040 13086
imp 13087 89
all 13088
imp 13089 89
+ 13086 1
= 13091 5
imp 13092 89
all 13093
imp 13094 89
imp 13095 13054
imp 13090 13096
+ 640 633
spec 13071 13098 13073
spec 13097 644 13099
+ 9708 633
+ 13101 1
= 13102 13076
imp 13103 89
all 13104
imp 13105 89
= 13023 13101
imp 13107 89
all 13108
imp 13109 89
+ 10065 635
= 13040 13111
imp 13112 89
all 13113
imp 13114 89
+ 13111 1
= 13116 5
imp 13117 89
all 13118
imp 13119 89
imp 13120 13054
imp 13115 13121
+ 640 371
spec 13071 13123 13073
spec 13122 13098 13124
= 13072 13123
= 13022 1
imp 13127 13054
spec 110 13072 1890
spec 13128 13123 13129
= 1 13101
addS 640 112
law 13132
refl 13123
law 13134
subst 13131 13123 13072 13133 13135
mp 13126 13130 13136
mp 13110 13125 13137
+ 9708 1
= 13139 9708
imp 13140 89
all 13141
imp 13142 89
+ 10065 1
= 13144 10065
imp 13145 89
all 13146
imp 13147 89
+ 10065 5
= 13116 13149
imp 13150 89
all 13151
imp 13152 89
imp 2961 13153
imp 13148 13154
+ 13057 1
= 13156 13057
imp 13157 89
all 13158
imp 13159 89
+ 13057 17
+ 13161 1
+ 13057 5
= 13162 13163
imp 13164 89
all 13165
imp 13166 89
imp 108 13167
imp 13160 13168
all 13169
+ 11079 1
= 13171 112
imp 13172 89
all 13173
imp 13174 89
+ 11079 17
+ 13176 1
= 13177 135
imp 13178 89
all 13179
imp 13180 89
imp 108 13181
imp 13175 13182
all 13183
all 13184
spec 144 640 1890
spec 13185 640 13186
spec 13170 371 13187
spec 13155 633 13188
spec 92 640 1890
mp 13143 13189 13190
mp 639 13191 1890
mp 13106 13138 13192
mp 13085 13100 13193
+ 1003 1
= 13195 12847
imp 13196 89
all 13197
imp 13198 89
= 13077 1003
imp 13200 89
all 13201
imp 13202 89
= 13091 5718
imp 13204 89
all 13205
imp 13206 89
= 5719 5
imp 13208 89
all 13209
imp 13210 89
imp 13211 13095
imp 13207 13212
+ 13057 1146
+ 13214 1
= 13215 17
imp 13216 89
all 13217
imp 13218 89
= 13215 5
imp 13220 89
all 13221
imp 13222 89
imp 108 13223
imp 13219 13224
all 13225
spec 125 13098 1890
spec 13226 643 13227
spec 13213 644 13228
* 635 168
+ 13230 1
= 13231 1003
imp 13232 89
all 13233
imp 13234 89
= 13077 13230
imp 13236 89
all 13237
imp 13238 89
* 861 371
= 13091 13240
imp 13241 89
all 13242
imp 13243 89
+ 13240 1
= 13245 5
imp 13246 89
all 13247
imp 13248 89
imp 13249 13095
imp 13244 13250
* 633 6
spec 13226 13252 13227
spec 13251 643 13253
= 13098 13252
= 13076 1
imp 13256 13095
spec 110 13098 1890
spec 13257 13252 13258
= 1 13230
mulS 633 5
law 13261
refl 13252
law 13263
subst 13260 13252 13098 13262 13264
mp 13255 13259 13265
mp 13239 13254 13266
= 13245 1347
imp 13268 89
all 13269
imp 13270 89
imp 4506 13271
imp 10064 13272
= 5727 1146
imp 13274 89
all 13275
imp 13276 89
= 5733 1459
imp 13278 89
all 13279
imp 13280 89
imp 108 13281
imp 13277 13282
all 13283
= 10978 112
imp 13285 89
all 13286
imp 13287 89
* 2552 17
+ 13289 1
= 13290 148
imp 13291 89
all 13292
imp 13293 89
imp 108 13294
imp 13288 13295
all 13296
all 13297
spec 157 633 1890
spec 13298 633 13299
spec 13284 6 13300
spec 13273 1 13301
mp 10060 13302 10098
mp 186 13303 1890
mp 13235 13267 13304
mp 13203 13229 13305
= 644 644
spec 13197 17 1890
mp 13307 13308 12961
intro 13309
mp 13199 13306 13310
mp 13081 13194 13311
mp 13037 13075 13312
= 644 641
= 12847 1
imp 13315 13050
spec 110 644 1890
spec 13316 641 13317
= 1 12828
refl 641
law 13320
subst 13319 641 267 1890 13321
subst 13315 267 641 13322 1890
mp 13314 13318 13323
mp 13033 13313 13324
mp 13027 13028 13325
intro 13326
imp 204 89
spec 631 1 1890
spec 630 5 13329
mp 13328 13330 1890
mp 186 13327 13331
intro 13332
dne 13333
intro 13334
intro 13335
intro 13336
gen 13337
gen 13338
gen 13339
gen 13340
gen 13341
gen 13342
mp 654 13021 13343
intro 13344
imp 2871 89
spec 210 1 1890
spec 209 5 13347
imp 360 352
spec 206 5 1890
spec 13349 1 13350
mp 200 13351 1890
mp 204 13348 13352
spec 2971 1 2972
subst 2871 1 5 1890 2873
mp 104 13354 13355
mp 108 1890 13356
intro 13357
mp 13346 13353 13358
intro 13359
gen 13360
gen 13361
mp 632 13345 13362
intro 13363
+ 5 258
= 13365 127
spec 12210 258 1890
* 5 500
+ 17 13368
= 13369 1
spec 2042 258 2043
subst 13370 259 127 12790 13371
mp 13366 13367 13372
intro 13373
mp 12212 1890 13374
intro 13375
gen 13376
mp 262 12783 13377
intro 13378
dne 13379
intro 13380
gen 13381
gen 13382
gen 13383
gen 13384
mp 629 13364 13385
intro 13386
* 6 267
s 13388
* 13389 1
* 12056 17
s 13391
= 13390 13392
imp 13393 89
all 13394
imp 13395 89
imp 5383 13396
all 13397
imp 13398 89
all 13399
imp 204 440
imp 317 13401
all 13402
* 6 584
s 13404
* 13405 1
* 10685 17
s 13407
= 13406 13408
imp 13409 89
all 13410
imp 13411 89
imp 495 13412
all 13413
imp 13414 89
all 13415
imp 13416 89
imp 13403 13417
imp 432 13418
spec 514 17 1890
spec 13419 5 13420
mp 565 13421 1890
mp 572 13422 1890
+ 12061 112
= 5 13424
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
imp 12646 13429
imp 13430 89
imp 771 11711
imp 755 13432
all 13433
all 13434
imp 13435 89
imp 13431 13436
imp 13437 89
imp 13438 89
all 13439
imp 13440 89
s 12785
* 499 267
+ 13443 17
* 13442 13444
+ 267 13445
= 13446 534
imp 13447 89
all 13448
imp 13449 89
imp 13450 89
imp 532 13451
imp 13452 89
* 12087 112
s 13454
* 12086 591
+ 13456 127
* 13455 13457
+ 591 13458
= 13459 593
imp 13460 89
all 13461
imp 13462 89
imp 13463 89
imp 590 13464
imp 13465 89
imp 600 13466
imp 583 13467
all 13468
all 13469
imp 13470 89
imp 13453 13471
imp 13472 89
s 390
* 252 127
+ 13475 5
* 13474 13476
+ 127 13477
spec 13439 13478 1890
= 25 499
imp 13480 89
all 13481
imp 13482 89
imp 121 5394
spec 175 5 1890
spec 13484 252 13485
= 128 499
imp 13487 89
all 13488
imp 13489 89
imp 2392 121
imp 3687 13491
imp 108 707
imp 1491 13493
all 13494
spec 125 5 1890
spec 13495 112 13496
spec 13492 252 13497
mp 3479 13498 1890
+ 10583 1
= 13500 499
imp 13501 89
all 13502
imp 13503 89
= 128 10583
imp 13505 89
all 13506
imp 13507 89
* 51 267
= 1506 13509
imp 13510 89
all 13511
imp 13512 89
+ 13509 1
= 13514 5
imp 13515 89
all 13516
imp 13517 89
imp 13518 2392
imp 13513 13519
imp 108 11509
imp 3542 13521
all 13522
spec 125 112 1890
spec 13523 4766 13524
spec 13520 252 13525
= 112 4766
spec 2540 4766 2541
= 1 10583
spec 56 112 1890
refl 4766
law 13531
subst 13529 4766 112 13530 13532
mp 13527 13528 13533
mp 13508 13526 13534
= 304 371
imp 13536 89
all 13537
imp 13538 89
= 304 633
imp 13540 89
all 13541
imp 13542 89
= 13514 640
imp 13544 89
all 13545
imp 13546 89
imp 2392 13547
imp 13543 13548
+ 4691 1
= 13550 1003
imp 13551 89
all 13552
imp 13553 89
imp 108 13554
imp 2496 13555
all 13556
= 13550 148
imp 13558 89
all 13559
imp 13560 89
imp 108 13561
imp 565 13562
all 13563
all 13564
spec 157 51 1890
spec 13565 168 13566
spec 13557 112 13567
spec 13549 112 13568
spec 308 17 1890
mp 13539 13569 13570
spec 92 112 1890
mp 8081 13571 13572
mp 13504 13535 13573
mp 13490 13499 13574
mp 13483 13486 13575
mp 532 1890 13576
* 1 13476
+ 13578 127
* 13579 253
+ 13580 5
= 13478 13581
spec 13448 13579 1890
s 542
* 13584 13444
+ 267 13585
* 1 13444
+ 13587 267
* 13588 500
+ 13589 17
= 13586 13590
s 12647
* 12055 584
+ 13593 5
* 13592 13594
+ 584 13595
* 1 13594
+ 13597 584
* 13598 12056
+ 13599 5
= 13596 13600
all 13601
s 12670
* 12086 17
+ 13604 5
* 13603 13605
+ 17 13606
* 1 13605
+ 13608 17
* 13609 12087
+ 13610 5
= 13607 13611
all 13612
all 13613
spec 527 252 1890
spec 13614 127 13615
spec 13602 5 13616
spec 13591 1 13617
mp 13582 13583 13618
intro 13619
mp 13450 13577 13620
intro 13621
mp 13453 1890 13622
= 12725 13458
imp 13624 89
all 13625
imp 13626 89
* 11241 1
= 13628 5
imp 13629 89
all 13630
imp 13631 89
+ 762 5
= 13633 11278
imp 13634 89
all 13635
imp 13636 89
imp 13637 89
imp 11277 13638
imp 13639 89
imp 13632 13640
imp 11285 13641
+ 13593 112
* 13392 13643
= 169 11287
imp 13645 89
all 13646
imp 13647 89
+ 11292 17
= 795 13649
imp 13650 89
all 13651
imp 13652 89
imp 13653 89
imp 13648 13654
imp 13655 89
* 11287 1
= 13657 5
imp 13658 89
all 13659
imp 13660 89
+ 795 5
= 13662 13649
imp 13663 89
all 13664
imp 13665 89
imp 13666 89
imp 13648 13667
imp 13668 89
imp 13661 13669
imp 13656 13670
all 13671
= 169 11828
imp 13673 89
all 13674
imp 13675 89
+ 11833 17
= 1412 13677
imp 13678 89
all 13679
imp 13680 89
imp 13681 89
imp 13676 13682
imp 13683 89
* 11828 1
= 13685 5
imp 13686 89
all 13687
imp 13688 89
+ 1412 5
= 13690 13677
imp 13691 89
all 13692
imp 13693 89
imp 13694 89
imp 13676 13695
imp 13696 89
imp 13689 13697
imp 13684 13698
all 13699
all 13700
= 1732 534
imp 13702 89
all 13703
imp 13704 89
imp 13705 89
imp 532 13706
imp 13707 89
+ 1732 5
= 13709 534
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
imp 532 13714
imp 13715 89
imp 546 13716
imp 13708 13717
all 13718
all 13719
all 13720
spec 560 584 1890
spec 13721 267 13722
spec 13701 5 13723
spec 13672 1 13724
spec 13642 13644 13725
mp 600 13726 1890
= 12725 13455
imp 13728 89
all 13729
imp 13730 89
* 861 591
s 13732
* 13733 127
s 13734
= 13628 13735
imp 13736 89
all 13737
imp 13738 89
* 13735 5
= 13628 13740
imp 13741 89
all 13742
imp 13743 89
imp 13739 13744
= 13657 17
imp 13746 89
all 13747
imp 13748 89
= 13657 69
imp 13750 89
all 13751
imp 13752 89
imp 13749 13753
all 13754
spec 337 13389 1890
spec 13755 13392 13756
spec 13745 13643 13757
= 7 584
imp 13759 89
all 13760
imp 13761 89
* 6 591
s 13763
* 13764 1
= 13765 13735
imp 13766 89
all 13767
imp 13768 89
imp 13762 13769
spec 13770 5 1890
mp 583 13771 1890
mp 13731 13758 13772
mp 13627 13727 13773
intro 13774
intro 13775
gen 13776
gen 13777
mp 13470 13623 13778
intro 13779
mp 13473 13479 13780
intro 13781
mp 13441 1890 13782
intro 13783
gen 13784
mp 13400 13423 13785
intro 13786
dne 13787
intro 13788
intro 13789
intro 13790
gen 13791
gen 13792
gen 13793
gen 13794
mp 624 13387 13795
intro 13796
mp 532 1890 1890
intro 13798
intro 13799
mp 540 1890 13800
intro 13801
dne 13802
mp 532 1890 13803
mp 538 1890 1890
intro 13805
intro 13806
mp 540 1890 13807
intro 13808
dne 13809
+ 584 17
= 13811 13424
imp 13812 89
all 13813
imp 13814 89
= 12647 17
imp 13816 89
all 13817
+ 591 112
+ 12092 127
= 13819 13820
imp 13821 89
all 13822
imp 13823 89
* 8 12056
+ 13825 112
= 13811 13826
spec 13822 8 1890
* 18 12087
+ 13829 127
= 1892 13830
* 5 12056
+ 13832 112
= 1 591
refl 584
law 13835
subst 13834 584 13833 1890 13836
* 17 12087
+ 13838 127
+ 13839 1
= 13840 13830
* 12087 5
= 1 13842
refl 12647
law 13844
subst 13843 12647 17 1890 13845
subst 9586 17 12647 13846 9594
+ 13839 13842
= 13848 1
* 1 6552
* 5 6552
+ 268 112
+ 13851 13852
+ 5 13853
+ 6543 13854
+ 13850 13855
+ 1 13856
= 1 13830
= 13830 1
+ 13851 268
+ 5 13860
+ 6543 13861
+ 13850 13862
+ 1 13863
+ 13864 112
* 267 584
* 5 13866
* 17 13866
+ 13868 9584
+ 17 13869
+ 909 13870
+ 13867 13871
+ 5 13872
+ 13873 127
= 13874 1
+ 13863 112
+ 1 13876
+ 13872 127
+ 5 13878
= 13879 8
= 13878 1
+ 13862 112
+ 13850 13882
+ 13871 127
+ 13867 13884
+ 13867 1
= 13885 13886
= 13884 1
+ 13861 112
+ 6543 13889
+ 13870 127
+ 909 13891
+ 909 1
= 13892 13893
= 13891 1
+ 13860 112
+ 5 13896
+ 13869 127
+ 17 13898
= 13899 25
+ 13869 1
+ 9584 1
+ 13868 13902
= 13901 13903
* 584 591
* 112 13905
+ 13906 5
+ 13907 1
+ 13906 8
= 13908 13909
all 13910
spec 23 13851 1890
spec 13911 268 13912
spec 13904 112 13913
refl 13897
law 13915
subst 13900 13896 13853 13914 13916
+ 13870 1
+ 17 13901
= 13918 13919
+ 112 8
= 159 13921
all 13922
spec 23 5 1890
spec 13923 13860 13924
spec 13920 112 13925
subst 13895 13897 13854 13917 13926
refl 13890
law 13928
subst 13894 13889 13854 13927 13929
+ 13871 1
+ 909 13918
= 13931 13932
+ 6004 5
+ 13934 1
+ 6004 8
= 13935 13936
all 13937
spec 23 6543 1890
spec 13938 13861 13939
spec 13933 112 13940
subst 13888 13890 13855 13930 13941
refl 13883
law 13943
subst 13887 13882 13855 13942 13944
+ 13872 1
+ 13867 13931
= 13946 13947
* 17 13905
+ 13949 5
+ 13950 1
+ 13949 8
= 13951 13952
all 13953
spec 23 13850 1890
spec 13954 13862 13955
spec 13948 112 13956
subst 13881 13883 13856 13945 13957
refl 13877
law 13959
subst 13880 13876 13856 13958 13960
+ 13873 1
+ 5 13946
= 13962 13963
spec 23 1 1890
spec 22 13863 13965
spec 13964 112 13966
subst 13875 13877 13857 13961 13967
= 13830 5669
= 13829 1
+ 6552 267
+ 51 13971
* 13 13972
+ 5 17
+ 13866 584
+ 51 13975
* 13974 13976
= 13977 1
+ 13850 6543
+ 1 13979
+ 13980 13861
+ 13867 909
+ 5 13982
+ 13983 13870
= 13984 1
+ 13979 13861
+ 1 13986
+ 13982 13870
+ 5 13988
= 13989 8
+ 13982 1
+ 13867 13893
= 13991 13992
spec 13954 6543 13955
spec 13993 13861 13994
refl 13987
law 13996
subst 13990 13986 13863 13995 13997
+ 13983 1
+ 5 13991
= 13999 14000
spec 22 13979 13965
spec 14001 13861 14002
subst 13985 13987 13864 13998 14003
* 1 13972
* 5 13972
+ 14005 14006
* 5 13976
* 17 13976
+ 14008 14009
= 14010 1
+ 13980 14006
+ 13983 14009
= 14013 13999
= 14009 1
* 5 13971
+ 9001 14016
* 17 51
* 17 13975
+ 14018 14019
= 14020 1
+ 5 14016
+ 17 14019
= 14023 25
+ 13866 1
* 17 14025
+ 13868 70
= 14026 14027
* 112 8
+ 148 326
= 14029 14030
all 14031
spec 74 5 1890
spec 14032 6552 14033
spec 14028 267 14034
refl 14022
law 14036
subst 14024 14016 13860 14035 14037
+ 1 14019
= 14020 14039
refl 14017
law 14041
subst 14040 9001 5 7167 14042
subst 14021 14022 13861 14038 14043
* 17 304
+ 14018 70
= 14045 14046
spec 14032 51 14033
spec 14047 13971 14048
subst 14015 14017 13861 14044 14049
refl 14012
law 14051
subst 14014 14006 13861 14050 14052
+ 1 14009
= 14010 14054
= 14008 1
* 1 13971
+ 52 14057
* 5 13975
+ 9001 14059
= 14060 1
+ 1 14057
+ 5 14059
= 14063 8
* 5 14025
+ 13867 59
= 14065 14066
spec 73 6552 9020
spec 14067 267 14068
refl 14062
law 14070
subst 14064 14057 13979 14069 14071
+ 1 14059
= 14060 14073
refl 14058
law 14075
subst 14074 52 1 9007 14076
subst 14061 14062 13980 14072 14077
spec 9019 13971 9021
subst 14056 14058 13980 14078 14079
refl 14007
law 14081
subst 14055 14005 13980 14080 14082
subst 14011 14012 13981 14053 14083
* 13974 1
+ 59 70
= 14085 14086
spec 80 1 1890
spec 79 5 14088
spec 14087 13972 14089
subst 13978 14007 13981 14084 14090
subst 13978 13981 13864 14004 14091
* 13 12056
* 13974 12087
= 14094 14085
= 12087 1
+ 13971 51
+ 13975 51
= 14098 1
+ 6552 2901
+ 13866 304
+ 51 14025
= 14101 14102
+ 13905 8
+ 13905 1
+ 5 14105
= 14104 14106
all 14107
spec 34 6552 1890
spec 14108 51 14109
spec 14103 267 14110
+ 6552 7458
+ 584 51
+ 13866 14113
= 14114 14025
+ 1 584
= 1724 14116
spec 15 267 1890
spec 14117 51 14118
refl 14112
law 14120
subst 14115 7458 2901 14119 14121
+ 13975 1
+ 13866 1724
= 14123 14124
+ 13905 5
+ 14126 1
= 14127 14104
all 14128
spec 23 6552 1890
spec 14129 267 14130
spec 14125 51 14131
subst 14099 14112 14100 14122 14132
subst 14099 14100 13972 14111 14133
s 13971
= 1 14098
+ 13971 0
s 14137
+ 13975 0
s 14139
= 14140 193
add0 13971
law 14142
refl 14138
law 14144
subst 14141 14137 13971 14143 14145
addS 13971 0
law 14147
subst 14099 14138 14135 14146 14148
refl 14097
law 14150
subst 14136 14097 14135 14149 14151
= 12087 193
= 12086 1
* 2885 267
* 2901 584
= 14156 1
+ 267 6552
spec 14117 6552 14118
+ 13509 6552
* 51 584
+ 14161 13866
+ 1 13866
= 14162 14163
spec 56 267 1890
refl 14160
law 14166
subst 14164 13509 267 14165 14167
* 2901 1
+ 55 1446
= 14169 14170
spec 5662 127 5663
spec 14171 267 14172
subst 14157 14160 14158 14168 14173
subst 14157 14158 13971 14159 14174
= 12086 5045
= 635 1
= 1 7458
= 7458 1
= 7092 193
add0 127
law 14181
refl 5677
law 14183
subst 14180 5676 127 14182 14184
addS 127 0
law 14186
subst 14179 5677 633 14185 14187
refl 5673
law 14189
subst 14178 5673 633 14188 14190
subst 14177 5673 2885 7461 14191
refl 12055
law 14193
subst 14176 633 2885 14192 14194
subst 14154 14155 13971 14175 14195
refl 12056
law 14197
subst 14153 12055 13971 14196 14198
subst 14096 14135 14097 14152 14199
subst 14096 14097 13972 14134 14200
refl 14093
law 14202
subst 14095 12056 13972 14201 14203
= 13829 12092
spec 2042 1 2043
refl 13825
law 14207
subst 14205 8 13 14206 14208
subst 13970 14093 13973 14204 14209
subst 13970 13973 13864 14092 14210
refl 13826
law 14212
subst 13969 13825 13864 14211 14213
subst 13859 13865 13857 13968 14214
subst 13858 13826 13857 14215 14213
+ 13854 13980
+ 9584 127
+ 13868 14218
+ 17 14219
+ 14220 13983
= 14221 1
+ 6543 13853
+ 13850 14223
+ 1 14224
+ 5 14225
+ 909 14219
+ 13867 14227
+ 5 14228
+ 17 14229
= 14230 1
+ 5 14224
+ 1 14232
+ 17 14228
+ 5 14234
= 14235 8
= 14234 1
+ 5 14223
+ 13850 14238
+ 17 14227
+ 13867 14240
= 14241 13886
+ 17 13893
+ 909 25
= 14243 14244
+ 5 113
= 13921 14246
all 14247
spec 34 5 1890
spec 14248 6543 14249
spec 14245 13853 14250
refl 14239
law 14252
subst 14242 14238 13855 14251 14253
+ 17 13886
+ 13867 25
= 14255 14256
spec 14248 13850 14249
spec 14257 14223 14258
subst 14237 14239 13856 14254 14259
refl 14233
law 14261
subst 14236 14232 13856 14260 14262
spec 14248 1 14249
spec 32 14224 14264
subst 14231 14233 13857 14263 14265
+ 13853 13980
+ 5 14267
+ 14219 13983
+ 17 14269
= 14270 25
= 14269 1
+ 6543 13852
+ 13850 14273
+ 1 14274
+ 13851 14275
+ 909 14218
+ 13867 14277
+ 5 14278
+ 13868 14279
= 14280 1
+ 13851 14274
+ 1 14282
+ 13868 14278
+ 5 14284
= 14285 8
= 14284 1
+ 13851 14273
+ 13850 14288
+ 13868 14277
+ 13867 14290
= 14291 13886
+ 13868 13893
+ 13868 1
+ 909 14294
= 14293 14295
+ 13906 1
+ 5 14297
= 13909 14298
all 14299
spec 34 13851 1890
spec 14300 6543 14301
spec 14296 13852 14302
refl 14289
law 14304
subst 14292 14288 14223 14303 14305
+ 13868 13886
+ 13867 14294
= 14307 14308
spec 14300 13850 14301
spec 14309 14273 14310
subst 14287 14289 14224 14306 14311
refl 14283
law 14313
subst 14286 14282 14224 14312 14314
+ 13868 8
+ 5 14294
= 14316 14317
spec 14300 1 14301
spec 14318 14274 14319
subst 14281 14283 14225 14315 14320
+ 13852 13980
+ 13851 14322
+ 14218 13983
+ 13868 14324
= 14325 14294
= 14324 1
+ 6543 112
+ 13850 14328
+ 1 14329
+ 268 14330
+ 909 127
+ 13867 14332
+ 5 14333
+ 9584 14334
= 14335 1
+ 268 14329
+ 1 14337
+ 9584 14333
+ 5 14339
= 14340 8
= 14339 1
+ 268 14328
+ 13850 14343
+ 9584 14332
+ 13867 14345
= 14346 13886
+ 9584 13893
+ 909 13902
= 14348 14349
+ 9309 8
+ 9309 1
+ 5 14352
= 14351 14353
all 14354
spec 34 268 1890
spec 14355 6543 14356
spec 14350 112 14357
refl 14344
law 14359
subst 14347 14343 14273 14358 14360
+ 9584 13886
+ 13867 13902
= 14362 14363
spec 14355 13850 14356
spec 14364 14328 14365
subst 14342 14344 14274 14361 14366
refl 14338
law 14368
subst 14341 14337 14274 14367 14369
+ 9584 8
+ 5 13902
= 14371 14372
spec 14355 1 14356
spec 14373 14329 14374
subst 14336 14338 14275 14370 14375
+ 112 13980
+ 268 14377
+ 127 13983
+ 9584 14379
= 14380 13902
= 14379 1
+ 112 13979
+ 1 14383
+ 127 13982
+ 5 14385
= 14386 8
= 14385 1
+ 112 6543
+ 13850 14389
+ 127 909
+ 13867 14391
= 14392 13886
spec 5670 6543 5671
refl 14390
law 14395
subst 14393 14389 14328 14394 14396
+ 127 13886
+ 13867 128
= 14398 14399
spec 8681 13850 8682
spec 14400 6543 14401
subst 14388 14390 14329 14397 14402
refl 14384
law 14404
subst 14387 14383 14329 14403 14405
spec 8681 1 8682
spec 7452 13979 14407
subst 14382 14384 14330 14406 14408
refl 14378
law 14410
subst 14381 14377 14330 14409 14411
+ 14218 1
+ 9584 128
= 14413 14414
+ 9309 5
+ 14416 1
= 14417 14351
all 14418
spec 23 268 1890
spec 14419 112 14420
spec 14415 13980 14421
subst 14327 14378 14331 14412 14422
subst 14327 14331 14275 14376 14423
refl 14323
law 14425
subst 14326 14322 14275 14424 14426
+ 14219 1
+ 13868 14413
= 14428 14429
spec 13911 13852 13912
spec 14430 13980 14431
subst 14272 14323 14276 14427 14432
subst 14272 14276 14225 14321 14433
refl 14268
law 14435
subst 14271 14267 14225 14434 14436
+ 14220 1
+ 17 14428
= 14438 14439
spec 13923 13853 13924
spec 14440 13980 14441
subst 14222 14268 14226 14437 14442
subst 14222 14226 13857 14266 14443
+ 13854 12647
+ 14220 13842
= 14446 14438
= 13842 1
* 13972 1
* 13976 5
= 14450 1
* 13971 1
+ 55 14452
* 13975 5
+ 233 14454
= 14455 1
+ 1 14452
+ 5 14454
= 14458 8
= 14454 1
+ 6596 1446
* 13866 5
+ 14462 4791
= 14463 1
+ 13850 1446
+ 13867 4791
= 14466 13886
= 1775 5045
spec 66 267 1890
spec 14468 1 14469
refl 14465
law 14471
subst 14467 1446 6543 14470 14472
+ 1 4791
= 14463 14474
= 14462 1
* 127 6543
* 267 909
= 14478 1
* 3184 267
* 268 1
* 5 1446
= 14481 14482
spec 85 127 5159
spec 14483 267 14484
* 1590 267
* 4783 584
= 14487 5045
spec 6544 1 6545
refl 14486
law 14490
subst 14488 1590 3184 14489 14491
= 1 14487
spec 7730 1 7731
spec 6581 267 14494
subst 14493 14486 14477 14495 14491
subst 14479 14486 14480 14492 14496
subst 14479 14480 13850 14485 14497
* 267 4791
= 14499 1446
refl 6597
law 14501
subst 14500 1446 6543 14470 14502
* 13866 1
* 267 1775
= 14504 14505
spec 7730 267 7731
spec 14506 1 14507
subst 14476 6597 14477 14503 14508
subst 14476 14477 13850 14498 14509
refl 14461
law 14511
subst 14475 6596 13850 14510 14512
subst 14464 14465 13979 14473 14513
* 13975 1
+ 14504 1775
= 14515 14516
* 14126 1
* 13905 1
+ 14519 59
= 14518 14520
all 14521
spec 80 6552 1890
spec 14522 267 14523
spec 14517 1 14524
subst 14460 14461 13979 14514 14525
refl 14457
law 14527
subst 14459 14452 13979 14526 14528
+ 1 14454
= 14455 14530
refl 14453
law 14532
subst 14531 55 1 4619 14533
subst 14456 14457 13980 14529 14534
* 13976 1
+ 55 14515
= 14536 14537
spec 5662 13971 5663
spec 14538 1 14539
subst 14451 14453 13980 14535 14540
= 13842 64
subst 14542 12056 13972 14201 13845
subst 14448 14449 13980 14541 14543
refl 14445
law 14545
subst 14447 12647 13980 14544 14546
+ 1 13842
= 13848 14548
= 13839 1
= 13839 5669
= 13838 1
= 13838 70
refl 13832
law 14554
subst 14553 12056 13972 14201 14555
subst 14552 14006 13861 14050 14556
refl 13833
law 14558
subst 14551 13832 13861 14557 14559
subst 14550 13889 13854 13927 14560
+ 13833 12647
refl 14562
law 14563
subst 14549 13833 13854 14561 14564
subst 13849 14445 14217 14547 14565
subst 13849 14217 13857 14444 14566
subst 13849 13857 13826 14216 14567
subst 13841 12647 17 13847 14568
subst 13831 13833 584 13837 14569
mp 13827 13828 14570
intro 14571
mp 13824 1890 14572
intro 14573
gen 14574
mp 13818 1890 14575
intro 14576
dne 14577
mp 13815 1890 14578
intro 14579
gen 14580
mp 537 13810 14581
intro 14582
dne 14583
mp 551 13804 14584
intro 14585
intro 14586
intro 14587
gen 14588
gen 14589
gen 14590
gen 14591
gen 14592
mp 561 13797 14593
intro 14594
+ 6538 17
* 738 14596
+ 112 14597
= 14598 1
* 1 1182
* 1 6010
* 17 1114
* 1 14602
+ 17 6010
+ 5 14604
+ 14603 14605
+ 14601 14606
+ 14600 14607
+ 64 14608
* 5 14596
+ 14610 112
* 14611 633
+ 14612 17
= 1 14613
= 14613 1
+ 14603 14604
+ 14601 14616
+ 14600 14617
+ 64 14618
+ 14619 5
* 5 5491
* 112 7909
* 5 14622
+ 112 6548
+ 14623 14624
+ 6549 14625
+ 14621 14626
+ 5134 14627
+ 14628 17
= 14629 1
+ 14618 5
+ 64 14631
+ 14627 17
+ 5134 14633
+ 5134 1
= 14634 14635
= 14633 1
+ 14617 5
+ 14600 14638
+ 14626 17
+ 14621 14640
+ 14621 1
= 14641 14642
= 14640 1
+ 14616 5
+ 14601 14645
+ 14625 17
+ 6549 14647
+ 6549 1
= 14648 14649
= 14647 1
+ 14604 5
+ 14603 14652
+ 14624 17
+ 14623 14654
+ 14623 1
= 14655 14656
= 14654 1
+ 5 6010
+ 17 14659
+ 112 25
+ 17 113
= 14661 14662
spec 7453 5 7454
spec 14663 6010 14664
+ 6010 5
+ 17 14666
+ 6548 17
+ 112 14668
= 14669 113
+ 6548 1
+ 1 6548
= 14671 14672
spec 15 6010 1890
spec 14673 5 14674
refl 14667
law 14676
subst 14670 14666 14659 14675 14677
+ 14624 1
+ 112 14671
= 14679 14680
spec 7471 6010 7472
spec 14681 5 14682
subst 14658 14667 14660 14678 14683
subst 14658 14660 14605 14665 14684
refl 14653
law 14686
subst 14657 14652 14605 14685 14687
+ 14625 1
+ 14623 14679
= 14689 14690
* 267 267
* 127 14692
* 17 14693
+ 14694 5
+ 14695 1
+ 14694 8
= 14696 14697
all 14698
spec 23 14603 1890
spec 14699 14604 14700
spec 14691 5 14701
subst 14651 14653 14606 14688 14702
refl 14646
law 14704
subst 14650 14645 14606 14703 14705
+ 14626 1
+ 6549 14689
= 14707 14708
* 17 6552
+ 14710 5
+ 14711 1
+ 14710 8
= 14712 14713
all 14714
spec 23 14601 1890
spec 14715 14616 14716
spec 14709 5 14717
subst 14644 14646 14607 14706 14718
refl 14639
law 14720
subst 14643 14638 14607 14719 14721
+ 14627 1
+ 14621 14707
= 14723 14724
* 17 869
+ 14726 5
+ 14727 1
+ 14726 8
= 14728 14729
all 14730
spec 23 14600 1890
spec 14731 14617 14732
spec 14725 5 14733
subst 14637 14639 14608 14722 14734
refl 14632
law 14736
subst 14636 14631 14608 14735 14737
+ 14628 1
+ 5134 14723
= 14739 14740
+ 14666 1
+ 6010 8
= 14742 14743
all 14744
spec 23 64 1890
spec 14745 14618 14746
spec 14741 5 14747
subst 14630 14632 14609 14738 14748
= 14613 42
= 14612 1
+ 14601 17
+ 64 14752
* 14753 2879
+ 6549 112
+ 5134 14755
* 14756 2885
= 14757 1
+ 64 14600
+ 14759 14617
+ 5134 14621
+ 14761 1
+ 5134 14642
= 14762 14763
spec 14745 14600 14746
spec 14764 14617 14765
* 64 2879
* 14752 2879
+ 14767 14768
* 5134 2885
* 14755 2885
+ 14770 14771
= 14772 1
+ 14759 14768
+ 14761 14771
= 14775 14762
= 14771 1
+ 14601 14603
+ 14778 14604
+ 6549 14623
+ 14780 1
+ 6549 14656
= 14781 14782
spec 14715 14603 14716
spec 14783 14604 14784
* 14601 2879
* 17 2879
+ 14786 14787
* 6549 2885
* 112 2885
+ 14789 14790
= 14791 1
+ 14778 14787
+ 14780 14790
= 14794 14781
= 14790 1
+ 14018 6010
* 112 51
+ 14798 6548
= 14799 14672
spec 53 17 1890
refl 14797
law 14802
subst 14800 14018 17 14801 14803
* 112 304
+ 14798 326
= 14805 14806
* 127 8
+ 4744 1590
= 14808 14809
all 14810
spec 74 17 1890
spec 14811 51 14812
spec 14807 112 14813
subst 14796 14797 14604 14804 14814
refl 14793
law 14816
subst 14795 14787 14604 14815 14817
+ 1 14790
= 14791 14819
= 14789 1
* 14601 51
* 14601 112
+ 14822 14823
* 6549 51
* 6549 127
+ 14825 14826
= 14827 1
+ 14601 14823
+ 6549 14826
= 14830 14649
= 14826 1
* 6010 112
* 1 14833
* 6548 127
* 5 14835
= 14836 59
* 6548 1
* 112 1590
= 14838 14839
all 7363
spec 86 17 1890
spec 14841 112 14842
spec 14840 112 14843
refl 14834
law 14845
subst 14837 14833 14602 14844 14846
* 6549 1
* 5 14838
= 14848 14849
spec 85 6010 5159
spec 14850 112 14851
subst 14832 14834 14603 14847 14852
refl 14829
law 14854
subst 14831 14823 14603 14853 14855
+ 1 14826
= 14827 14857
spec 53 14601 1890
refl 14824
law 14860
subst 14858 14822 14601 14859 14861
subst 14828 14829 14778 14856 14862
* 6549 304
+ 14825 14848
= 14864 14865
* 14710 8
* 14710 5
* 14710 1
+ 14868 14869
= 14867 14870
all 14871
spec 74 14601 1890
spec 14872 51 14873
spec 14866 112 14874
subst 14821 14824 14778 14863 14875
refl 14788
law 14877
subst 14820 14786 14778 14876 14878
subst 14792 14793 14779 14818 14879
* 14755 1
+ 14848 326
= 14881 14882
* 14711 1
+ 14869 59
= 14884 14885
all 14886
spec 80 14601 1890
spec 14887 17 14888
spec 14883 2879 14889
subst 14777 14788 14779 14880 14890
subst 14777 14779 14617 14785 14891
refl 14774
law 14893
subst 14776 14768 14617 14892 14894
+ 1 14771
= 14772 14896
= 14770 1
* 64 51
* 64 112
+ 14899 14900
* 5134 51
* 5134 127
+ 14902 14903
= 14904 1
+ 64 14900
+ 5134 14903
= 14907 14635
* 5134 1
* 5 70
= 14909 14910
spec 85 5 5159
spec 14911 112 14912
refl 14906
law 14914
subst 14908 14900 14600 14913 14915
+ 1 14903
= 14904 14917
spec 53 64 1890
refl 14901
law 14920
subst 14918 14899 64 14919 14921
subst 14905 14906 14759 14916 14922
* 5134 304
+ 14902 14909
= 14924 14925
* 6010 8
* 6010 5
* 6010 1
+ 14928 14929
= 14927 14930
all 14931
spec 74 64 1890
spec 14932 51 14933
spec 14926 112 14934
subst 14898 14901 14759 14923 14935
refl 14769
law 14937
subst 14897 14767 14759 14936 14938
subst 14773 14774 14760 14895 14939
* 14756 1
+ 14909 14881
= 14941 14942
* 14666 1
+ 14929 59
= 14944 14945
all 14946
spec 80 64 1890
spec 14947 14752 14948
spec 14943 2879 14949
subst 14758 14769 14760 14940 14950
subst 14758 14760 14619 14766 14951
* 14753 371
* 14756 633
= 14954 14941
refl 14953
law 14956
subst 14955 371 2879 5690 14957
* 1 633
= 14612 14959
= 14611 1
+ 64 14601
+ 14962 17
+ 5134 6549
+ 14964 1
+ 5134 14649
= 14965 14966
spec 14745 14601 14746
spec 14967 17 14968
= 14611 1892
= 14610 1
* 1 14659
* 5 25
+ 5134 59
= 14973 14974
spec 73 5 9020
spec 14975 6010 14976
= 14610 59
= 14596 1
= 14596 42
spec 5498 17 5499
refl 517
law 14982
subst 14980 421 6010 14981 14983
subst 14979 14666 14659 14675 14984
refl 520
law 14986
subst 14978 517 14659 14985 14987
subst 14971 14972 14962 14977 14988
refl 521
law 14990
subst 14970 520 14962 14989 14991
subst 14961 14963 14753 14969 14992
refl 522
law 14994
subst 14960 521 14753 14993 14995
subst 14751 14953 14754 14958 14996
subst 14751 14754 14619 14952 14997
refl 523
law 14999
subst 14750 522 14619 14998 15000
subst 14615 14620 14609 14749 15001
subst 14614 523 14609 15002 15000
+ 14603 14659
+ 14601 15004
+ 14600 15005
+ 64 15006
+ 17 15007
+ 17 6548
+ 14623 15009
+ 6549 15010
+ 14621 15011
+ 5134 15012
+ 112 15013
= 15014 1
+ 17 15006
+ 64 15016
+ 112 15012
+ 5134 15018
= 15019 14635
= 15018 1
+ 17 15005
+ 14600 15022
+ 112 15011
+ 14621 15024
= 15025 14642
= 15024 1
+ 17 15004
+ 14601 15028
+ 112 15010
+ 6549 15030
= 15031 14649
= 15030 1
+ 14603 14660
+ 112 15009
+ 14623 15035
= 15036 14656
refl 15034
law 15038
subst 15037 14660 14605 14665 15039
+ 112 14656
+ 14623 113
= 15041 15042
spec 7453 14603 7454
spec 15043 14659 15044
subst 15033 15034 14606 15040 15045
refl 15029
law 15047
subst 15032 15028 14606 15046 15048
+ 112 14649
+ 6549 113
= 15050 15051
spec 7453 14601 7454
spec 15052 15004 15053
subst 15027 15029 14607 15049 15054
refl 15023
law 15056
subst 15026 15022 14607 15055 15057
+ 112 14642
+ 14621 113
= 15059 15060
spec 7453 14600 7454
spec 15061 15005 15062
subst 15021 15023 14608 15058 15063
refl 15017
law 15065
subst 15020 15016 14608 15064 15066
+ 112 14635
+ 5134 113
= 15068 15069
spec 7453 64 7454
spec 15070 15006 15071
subst 15015 15017 14609 15067 15072
= 14598 113
= 14597 1
+ 1 1030
+ 51 15076
* 15077 14659
+ 5 6555
+ 51 15079
* 15080 15009
= 15081 1
+ 14600 14778
+ 64 15083
+ 14659 15084
+ 14621 14780
+ 5134 15086
+ 15009 15087
= 15088 1
+ 14603 6010
+ 14601 15090
+ 14600 15091
+ 64 15092
+ 5 15093
+ 14623 6548
+ 6549 15095
+ 14621 15096
+ 5134 15097
+ 17 15098
= 15099 1
+ 5 15092
+ 64 15101
+ 17 15097
+ 5134 15103
= 15104 14635
= 15103 1
+ 5 15091
+ 14600 15107
+ 17 15096
+ 14621 15109
= 15110 14642
= 15109 1
+ 5 15090
+ 14601 15113
+ 17 15095
+ 6549 15115
= 15116 14649
+ 17 14656
+ 14623 25
= 15118 15119
spec 14248 14603 14249
spec 15120 6010 15121
refl 15114
law 15123
subst 15117 15113 15004 15122 15124
+ 17 14649
+ 6549 25
= 15126 15127
spec 14248 14601 14249
spec 15128 15090 15129
subst 15112 15114 15005 15125 15130
refl 15108
law 15132
subst 15111 15107 15005 15131 15133
+ 17 14642
+ 14621 25
= 15135 15136
spec 14248 14600 14249
spec 15137 15091 15138
subst 15106 15108 15006 15134 15139
refl 15102
law 15141
subst 15105 15101 15006 15140 15142
+ 17 14635
+ 5134 25
= 15144 15145
spec 14248 64 14249
spec 15146 15092 15147
subst 15100 15102 15007 15143 15148
+ 6010 15084
+ 5 15150
+ 6548 15087
+ 17 15152
= 15153 25
= 15152 1
+ 6010 15083
+ 64 15156
+ 6548 15086
+ 5134 15158
= 15159 14635
= 15158 1
+ 6010 14778
+ 14600 15162
+ 6548 14780
+ 14621 15164
= 15165 14642
= 15164 1
+ 6010 14603
+ 14601 15168
+ 6548 14623
+ 6549 15170
= 15171 14649
spec 14673 14603 14674
refl 15169
law 15174
subst 15172 15168 15090 15173 15175
+ 6548 14649
+ 6549 14671
= 15177 15178
+ 6552 8
+ 6552 1
+ 5 15181
= 15180 15182
all 15183
spec 34 6010 1890
spec 15184 14601 15185
spec 15179 14603 15186
subst 15167 15169 15091 15176 15187
refl 15163
law 15189
subst 15166 15162 15091 15188 15190
+ 6548 14642
+ 14621 14671
= 15192 15193
spec 15184 14600 15185
spec 15194 14778 15195
subst 15161 15163 15092 15191 15196
refl 15157
law 15198
subst 15160 15156 15092 15197 15199
+ 6548 14635
+ 5134 14671
= 15201 15202
spec 15184 64 15185
spec 15203 15083 15204
subst 15155 15157 15093 15200 15205
refl 15151
law 15207
subst 15154 15150 15093 15206 15208
+ 15009 1
+ 17 14671
= 15210 15211
spec 13923 6010 13924
spec 15212 15084 15213
subst 15089 15151 15094 15209 15214
subst 15089 15094 15007 15149 15215
* 51 14659
* 15076 14659
+ 15217 15218
* 51 15009
* 15079 15009
+ 15220 15221
= 15222 1
+ 14659 15218
+ 15009 15221
= 15225 15210
= 15221 1
+ 14600 14603
+ 14962 15228
+ 14621 14623
+ 14964 15230
= 15231 1
+ 14601 15228
+ 64 15233
+ 6549 15230
+ 5134 15235
= 15236 14635
+ 6549 14642
+ 14621 14649
= 15238 15239
+ 14710 1
+ 5 15241
= 14713 15242
all 15243
spec 34 14601 1890
spec 15244 14600 15245
spec 15240 14603 15246
refl 15234
law 15248
subst 15237 15233 15083 15247 15249
spec 14967 15228 14968
subst 15232 15234 15084 15250 15251
* 1030 14659
+ 14972 15253
* 5 15009
* 6555 15009
+ 15255 15256
= 15257 1
+ 14962 15253
+ 14964 15256
= 15260 14965
= 15256 1
* 1030 5
* 1030 6010
+ 15263 15264
* 6555 17
* 6555 6548
+ 15266 15267
= 15268 1
+ 14600 15264
+ 14621 15267
= 15271 14642
= 15267 1
* 112 6010
* 1 15274
* 127 6548
* 5 15276
= 15277 59
= 15276 1
* 421 112
* 6538 127
= 15281 3184
refl 15280
law 15283
subst 15282 421 6010 14981 15284
= 1 15281
* 6538 1
* 127 326
= 15287 15288
spec 6582 17 6583
spec 15289 112 15290
subst 15286 15280 15274 15291 15284
subst 15279 15280 14833 15285 15292
subst 15279 14833 14602 14844 15293
refl 15275
law 15295
subst 15278 15274 14602 15294 15296
spec 7352 6010 7353
subst 15273 15275 14603 15297 15298
refl 15270
law 15300
subst 15272 15264 14603 15299 15301
+ 1 15267
= 15268 15303
= 15266 1
* 1 148
* 5 146
= 15307 59
refl 15306
law 15309
subst 15308 148 1182 5500 15310
spec 7352 5 7353
subst 15305 15306 14600 15311 15312
refl 15265
law 15314
subst 15304 15263 14600 15313 15315
subst 15269 15270 15228 15302 15316
* 6555 25
+ 15266 7350
= 15318 15319
* 6557 8
* 6557 5
* 6557 1
+ 15322 15323
= 15321 15324
all 15325
spec 74 1030 1890
spec 15326 5 15327
spec 15320 6010 15328
subst 15262 15265 15228 15317 15329
refl 15259
law 15331
subst 15261 15253 15228 15330 15332
+ 1 15256
= 15257 15334
refl 15254
law 15336
subst 15335 14972 14962 14977 15337
subst 15258 15259 15229 15333 15338
* 15079 1
+ 59 7350
= 15340 15341
spec 79 1030 14088
spec 15342 14659 15343
subst 15227 15254 15229 15339 15344
subst 15227 15229 15084 15252 15345
refl 15224
law 15347
subst 15226 15218 15084 15346 15348
+ 1 15221
= 15222 15350
= 15220 1
* 51 6010
+ 233 15353
* 51 6548
+ 4691 15355
= 15356 1
+ 5 15353
+ 17 15355
= 15359 25
spec 56 6010 1890
refl 15358
law 15362
subst 15360 15353 6010 15361 15363
+ 1 15355
= 15356 15365
refl 15354
law 15367
subst 15366 233 5 5651 15368
subst 15357 15358 14659 15364 15369
* 51 25
+ 4691 55
= 15371 15372
* 51 8
+ 233 55
= 15374 15375
all 15376
spec 74 51 1890
spec 15377 5 15378
spec 15373 6010 15379
subst 15352 15354 14659 15370 15380
refl 15219
law 15382
subst 15351 15217 14659 15381 15383
subst 15223 15224 15085 15349 15384
* 15080 1
+ 55 15340
= 15386 15387
spec 5662 15076 5663
spec 15388 14659 15389
subst 15082 15219 15085 15385 15390
subst 15082 15085 15007 15216 15391
* 15077 517
* 15080 14596
= 15394 15386
refl 15393
law 15396
subst 15395 517 14659 14985 15397
* 1 14596
= 14597 15399
= 738 1
+ 15076 51
+ 15079 51
= 15403 1
+ 51 1030
+ 1 15405
+ 5 304
= 15407 2005
spec 34 1 1890
spec 33 51 15409
spec 15408 1030 15410
+ 1030 51
+ 1 15412
+ 6555 51
+ 5 15414
= 15415 8
+ 1 6555
= 9032 15417
spec 15 1030 1890
spec 15418 51 15419
refl 15413
law 15421
subst 15416 15412 15405 15420 15422
+ 15079 1
+ 5 9032
= 15424 15425
spec 22 1030 13965
spec 15426 51 15427
subst 15404 15413 15406 15423 15428
subst 15404 15406 15077 15411 15429
s 15076
= 1 15403
+ 15076 0
s 15433
+ 15079 0
s 15435
= 15436 193
add0 15076
law 15438
refl 15434
law 15440
subst 15437 15433 15076 15439 15441
addS 15076 0
law 15443
subst 15404 15434 15431 15442 15444
refl 15402
law 15446
subst 15432 15402 15431 15445 15447
= 738 193
= 640 1
* 2879 1
* 2885 5
= 15452 1
+ 55 326
+ 233 4744
= 15455 1
+ 1 326
+ 5 4744
= 15458 8
refl 15457
law 15460
subst 15459 326 1030 7356 15461
+ 1 4744
= 15455 15463
refl 15454
law 15465
subst 15464 55 1 4619 15466
subst 15456 15457 15076 15462 15467
spec 5658 1 5664
subst 15453 15454 15076 15468 15469
= 640 64
refl 376
law 15472
subst 15471 371 2879 5690 15473
subst 15450 15451 15076 15470 15474
refl 516
law 15476
subst 15449 376 15076 15475 15477
subst 15401 15431 15402 15448 15478
subst 15401 15402 15077 15430 15479
refl 518
law 15481
subst 15400 516 15077 15480 15482
subst 15075 15393 15078 15398 15483
subst 15075 15078 15007 15392 15484
refl 519
law 15486
subst 15074 518 15007 15485 15487
subst 14599 15008 14609 15073 15488
subst 14599 14609 523 15003 15489
gen 15490
gen 15491
gen 15492
gen 15493
mp 528 14595 15494
intro 15495
imp 495 13396
all 15497
imp 15498 89
all 15499
imp 15500 89
imp 204 15501
all 15502
spec 15502 1 1890
mp 92 15504 4839
intro 15505
imp 375 13396
all 15507
imp 15508 89
all 15509
imp 15510 89
imp 451 15511
imp 15502 15512
all 15513
imp 4496 506
all 15515
imp 15516 89
all 15517
imp 15518 89
imp 97 15519
ind 15502
* 6 112
s 15522
* 15523 1
* 253 0
s 15525
= 15524 15526
imp 15527 89
all 15528
imp 15529 89
imp 4496 15530
all 15531
spec 15517 0 1890
mp 15532 15533 4519
intro 15534
intro 15535
mp 15520 15521 15536
spec 12606 5 12607
mp 102 15538 12609
mp 451 15539 1890
mp 204 1890 15540
= 7 633
imp 15542 89
all 15543
imp 15544 89
* 12087 17
s 15546
= 13406 15547
imp 15548 89
all 15549
imp 15550 89
imp 15545 15551
all 15552
imp 15553 89
all 15554
imp 15555 89
* 456 5
= 15557 13592
imp 15558 89
all 15559
imp 15560 89
imp 15561 89
all 15562
* 586 5
= 15564 13603
imp 15565 89
all 15566
imp 15567 89
imp 15568 89
all 15569
imp 15570 89
imp 5383 15571
imp 8081 15572
imp 12085 15573
imp 12082 15574
imp 11649 3515
imp 317 15576
all 15577
* 757 5
s 13628
= 15579 15580
imp 15581 89
all 15582
imp 15583 89
imp 15584 89
all 15585
imp 15586 89
imp 451 15587
imp 12212 15588
imp 15578 15589
imp 12131 15590
all 15591
= 304 591
imp 15593 89
all 15594
imp 15595 89
imp 436 3536
imp 317 15597
all 15598
* 790 5
* 11361 1
s 15601
= 15600 15602
imp 15603 89
all 15604
imp 15605 89
imp 15606 89
all 15607
imp 15608 89
imp 451 15609
imp 447 15610
imp 15599 15611
imp 15596 15612
all 15613
all 15614
spec 472 112 1890
spec 15615 17 15616
spec 15592 17 15617
spec 15575 5 15618
mp 432 15619 1890
mp 443 15620 1890
spec 92 17 1890
mp 8071 15621 15622
mp 812 15623 1890
= 7 635
imp 15625 89
all 15626
imp 15627 89
* 13733 17
s 15629
= 13765 15630
imp 15631 89
all 15632
imp 15633 89
imp 15628 15634
all 15635
imp 15636 89
all 15637
imp 15638 89
= 7 861
imp 15640 89
all 15641
imp 15642 89
* 12356 1
* 12387 17
s 15645
= 15644 15646
imp 15647 89
all 15648
imp 15649 89
imp 15643 15650
all 15651
imp 15652 89
all 15653
imp 15654 89
* 127 15630
+ 15656 17
* 13733 15657
s 15658
= 13765 15659
imp 15660 89
all 15661
imp 15662 89
imp 15628 15663
all 15664
* 17 13592
+ 15666 1
spec 15653 15667 1890
* 790 1
= 15669 5
imp 15670 89
all 15671
imp 15672 89
s 13842
* 13455 15674
* 112 15674
+ 15676 5
* 12087 15677
s 15678
= 1 15659
* 13733 1
s 15681
* 127 15682
+ 15683 1
* 13733 15684
s 15685
* 13735 15682
= 15686 15687
* 12387 1
s 15689
* 5 15690
+ 15691 1
* 12387 15692
s 15693
* 12387 5
s 15695
* 15696 15690
= 15694 15697
all 15698
spec 483 12087 1890
spec 15699 112 15700
spec 15688 5 15701
refl 15679
law 15703
subst 15680 15679 15675 15702 15704
imp 2526 89
* 13735 15630
= 13765 15707
imp 15708 89
all 15709
imp 15710 89
* 12387 267
s 15712
= 15669 15713
imp 15714 89
all 15715
imp 15716 89
* 15713 5
= 15669 15718
imp 15719 89
all 15720
imp 15721 89
imp 15717 15722
= 13685 17
imp 15724 89
all 15725
imp 15726 89
= 13685 69
imp 15728 89
all 15729
imp 15730 89
imp 15727 15731
all 15732
* 193 584
s 15734
spec 337 15735 1890
spec 15733 13455 15736
spec 15723 15674 15737
= 15644 15713
imp 15739 89
all 15740
imp 15741 89
imp 13762 15742
spec 15743 1 1890
spec 209 127 13347
spec 340 1 1890
spec 339 127 15746
mp 15628 15747 1890
mp 3483 15745 15748
mp 15706 15749 1890
mp 4818 15744 15750
mp 13769 15738 15751
mp 15711 1890 15752
intro 15753
* 12387 112
s 15755
* 15713 15756
= 15644 15757
imp 15758 89
all 15759
imp 15760 89
subst 2871 1 127 1890 2873
* 861 762
s 15763
* 15764 1
= 15765 5
imp 15766 89
all 15767
imp 15768 89
* 15674 13455
= 1 15707
* 13735 1
* 1 13735
= 15772 15773
spec 66 13455 1890
spec 15774 15674 15775
refl 15675
law 15777
subst 15771 15675 15770 15776 15778
* 11331 1
= 15780 15630
imp 15781 89
all 15782
imp 15783 89
= 15765 15756
imp 15785 89
all 15786
imp 15787 89
* 15756 5
= 15765 15789
imp 15790 89
all 15791
imp 15792 89
imp 15788 15793
* 1146 795
s 15795
* 15796 1
= 15797 17
imp 15798 89
all 15799
imp 15800 89
= 15797 69
imp 15802 89
all 15803
imp 15804 89
imp 15801 15805
all 15806
spec 337 11302 1890
spec 15807 15674 15808
spec 15794 13455 15809
* 11302 17
= 15811 15674
spec 15782 17 1890
mp 15812 15813 1890
intro 15814
mp 15784 15810 15815
subst 15769 15770 15675 15779 15816
subst 15761 127 1 15762 15817
mp 15711 1890 15818
intro 15819
mp 15706 15754 15820
intro 15821
dne 15822
subst 15673 15675 15679 15705 15823
intro 15824
gen 15825
mp 15665 15668 15826
intro 15827
mp 15655 1890 15828
intro 15829
gen 15830
mp 15560 1890 15831
intro 15832
dne 15833
mp 15639 1890 15834
intro 15835
gen 15836
mp 15563 15624 15837
intro 15838
dne 15839
mp 15556 1890 15840
intro 15841
gen 15842
mp 15500 15541 15843
intro 15844
dne 15845
intro 15846
intro 15847
gen 15848
mp 15514 15537 15849
mp 15503 15506 15850
intro 15851
intro 15852
gen 15853
gen 15854
mp 515 15496 15855
intro 15856
* 17 5453
+ 15858 5
* 112 15859
s 15860
= 15861 1
* 5 8029
* 1 15863
+ 1541 5134
+ 15864 15865
+ 51 15866
s 421
* 15868 5453
= 1 15869
= 15869 1
+ 51 5134
+ 51 1541
* 15872 15873
+ 51 6010
* 15875 5487
= 15876 1
+ 15864 5134
+ 15873 15878
* 5 14602
+ 15880 6010
+ 5487 15881
= 15882 1
+ 1541 15878
+ 51 15884
+ 1182 15881
+ 51 15886
= 15887 304
+ 15880 1
+ 1182 15889
+ 1182 1
+ 15880 15891
= 15890 15892
+ 5491 8
+ 5 5492
= 15894 15895
all 15896
spec 34 1541 1890
spec 15897 15864 15898
spec 15893 5134 15899
refl 15885
law 15901
subst 15888 15884 15866 15900 15902
+ 5487 1
+ 51 15891
= 15904 15905
spec 2007 1541 2008
spec 15906 15878 15907
subst 15883 15885 15867 15903 15908
* 51 15873
* 5134 15873
+ 15910 15911
* 51 5487
* 6010 5487
+ 15913 15914
= 15915 1
+ 15873 15911
+ 5487 15914
= 15918 15904
= 15914 1
+ 5134 15864
+ 6010 1
+ 1 6010
= 15922 15923
spec 15 5134 1890
spec 15924 15864 15925
* 5134 1541
+ 14902 15927
* 6010 51
* 6010 1182
+ 15929 15930
= 15931 1
+ 5134 15927
+ 6010 15930
= 15934 15922
= 15930 1
* 1 8029
* 5 15937
* 5 1114
* 17 15939
= 15940 1
* 64 8029
spec 14911 8029 14912
* 59 8029
* 69 1114
* 1 1114
= 15945 15946
= 70 1541
spec 66 5 1890
spec 15948 1 15949
refl 15944
law 15951
subst 15947 59 64 15950 15952
= 1 15945
spec 6567 1 6568
spec 84 8029 15955
subst 15954 15944 15938 15956 15952
subst 15941 15944 15942 15953 15957
subst 15941 15942 15864 15943 15958
* 17 1541
* 5 15960
* 112 1182
* 17 15962
= 15963 70
= 15962 1
* 1541 17
* 1182 1
* 5 326
= 15967 15968
spec 85 17 5159
spec 15969 17 15970
* 70 17
* 148 112
= 15973 1030
= 326 1030
spec 66 17 1890
spec 15975 1 15976
refl 15972
law 15978
subst 15974 70 1541 15977 15979
= 1 15973
spec 14841 1 14842
spec 6566 17 15982
subst 15981 15972 15960 15983 15979
subst 15965 15972 15966 15980 15984
subst 15965 15966 15937 15971 15985
refl 15961
law 15987
subst 15964 15960 15937 15986 15988
* 17 326
= 14929 15990
spec 6567 17 6568
spec 15991 1541 15992
subst 15936 15961 15938 15989 15993
subst 15936 15938 15864 15959 15994
refl 15933
law 15996
subst 15935 15927 15864 15995 15997
+ 1 15930
= 15931 15999
spec 53 5134 1890
refl 15928
law 16002
subst 16000 14902 5134 16001 16003
subst 15932 15933 15921 15998 16004
* 6010 304
+ 15929 14929
= 16006 16007
* 6548 8
+ 6551 14838
= 16009 16010
all 16011
spec 74 5134 1890
spec 16012 51 16013
spec 16008 1541 16014
subst 15920 15928 15921 16005 16015
subst 15920 15921 15878 15926 16016
refl 15917
law 16018
subst 15919 15911 15878 16017 16019
+ 1 15914
= 15915 16021
= 15913 1
* 51 51
* 51 1541
+ 16024 16025
* 51 1182
+ 16024 16027
= 16028 1
+ 51 16025
+ 51 16027
= 16031 304
spec 56 1541 1890
refl 16030
law 16034
subst 16032 16025 1541 16033 16035
+ 1 16027
= 16028 16037
spec 56 51 1890
refl 16026
law 16040
subst 16038 16024 51 16039 16041
subst 16029 16030 15873 16036 16042
* 51 304
+ 16024 55
= 16044 16045
spec 15377 51 15378
spec 16046 1541 16047
subst 16023 16026 15873 16043 16048
refl 15912
law 16050
subst 16022 15910 15873 16049 16051
subst 15916 15917 15879 16020 16052
* 15875 1
+ 55 14929
= 16054 16055
spec 5662 5134 5663
spec 16056 15873 16057
subst 15877 15912 15879 16053 16058
subst 15877 15879 15867 15909 16059
* 15872 474
* 15875 5453
= 16062 16054
= 5453 1
+ 1541 51
+ 1 1182
= 15891 16066
spec 15 1541 1890
spec 16067 51 16068
s 1541
= 1 5490
= 5490 1
+ 1541 0
s 16073
= 5511 193
add0 1541
law 16076
refl 16074
law 16078
subst 16075 16073 1541 16077 16079
addS 1541 0
law 16081
subst 16072 16074 16070 16080 16082
refl 16065
law 16084
subst 16071 16065 16070 16083 16085
= 5453 193
refl 474
law 16088
subst 16087 70 1541 15977 16089
subst 16064 16070 16065 16086 16090
subst 16064 16065 15873 16069 16091
refl 16061
law 16093
subst 16063 474 15873 16092 16094
* 1 5453
= 15869 16096
= 15868 1
+ 5134 51
spec 15924 51 15925
s 5134
+ 6010 51
= 1 16102
= 16102 1
+ 5134 0
s 16105
+ 6010 0
s 16107
= 16108 193
add0 5134
law 16110
refl 16106
law 16112
subst 16109 16105 5134 16111 16113
addS 5134 0
law 16115
subst 16104 16106 16101 16114 16116
refl 16099
law 16118
subst 16103 16099 16101 16117 16119
= 15868 193
spec 15975 5 15976
refl 479
law 16123
subst 16121 69 5134 16122 16124
subst 16098 16101 16099 16120 16125
subst 16098 16099 15872 16100 16126
refl 480
law 16128
subst 16097 479 15872 16127 16129
subst 15871 16061 15874 16095 16130
subst 15871 15874 15867 16060 16131
subst 15870 480 15867 16132 16129
+ 15866 51
+ 1182 6010
+ 15880 16135
+ 16136 51
= 16137 1
+ 51 15865
+ 15864 16139
+ 15880 304
+ 51 15889
= 16141 16142
* 17 14622
+ 16144 8
+ 16144 1
+ 5 16146
= 16145 16147
all 16148
spec 34 15864 1890
spec 16149 51 16150
spec 16143 15865 16151
+ 15865 51
+ 15864 16153
+ 16135 51
+ 15880 16155
= 16156 15889
= 16155 1
+ 1541 15872
+ 1182 304
= 16160 15905
spec 15897 51 15898
spec 16161 5134 16162
+ 1541 16099
+ 1182 16102
= 16165 15891
refl 16164
law 16167
subst 16166 16099 15872 16100 16168
+ 16135 1
+ 1182 15922
= 16170 16171
+ 5491 5
+ 16173 1
= 16174 15894
all 16175
spec 23 1541 1890
spec 16176 5134 16177
spec 16172 51 16178
subst 16158 16164 16159 16169 16179
subst 16158 16159 16139 16163 16180
refl 16154
law 16182
subst 16157 16153 16139 16181 16183
+ 16136 1
+ 15880 16170
= 16185 16186
+ 16144 5
+ 16188 1
= 16189 16145
all 16190
spec 23 15864 1890
spec 16191 15865 16192
spec 16187 51 16193
subst 16138 16154 16140 16184 16194
subst 16138 16140 15867 16152 16195
s 15866
= 1 16137
+ 15866 0
s 16199
+ 16136 0
s 16201
= 16202 193
add0 15866
law 16204
refl 16200
law 16206
subst 16203 16199 15866 16205 16207
addS 15866 0
law 16209
subst 16138 16200 16197 16208 16210
refl 16134
law 16212
subst 16198 16134 16197 16211 16213
= 15861 193
= 15860 1
* 1 5134
+ 16217 5
+ 1 16218
* 17 16219
* 5 6010
+ 16221 17
+ 5 16222
* 112 16223
= 16224 1
* 17 16218
+ 70 16226
* 112 16222
+ 148 16228
= 16229 1
+ 1541 16226
+ 1182 16228
= 16232 15891
= 16228 1
* 17 16217
+ 16235 69
* 112 16221
+ 16237 421
= 16238 1
+ 15864 69
+ 15880 421
= 16241 15889
refl 16240
law 16243
subst 16242 69 5134 16122 16244
+ 1 421
= 16238 16246
= 16237 1
* 17 5134
* 1 16249
* 5 15274
= 16251 59
= 15274 1
* 5134 17
spec 15991 17 15992
* 69 17
= 15280 1030
refl 16256
law 16258
subst 16257 69 5134 16122 16259
= 1 15280
* 112 70
= 1398 16262
spec 14841 5 14842
spec 16263 17 16264
subst 16261 16256 16249 16265 16259
subst 16253 16256 16254 16260 16266
subst 16253 16254 15863 16255 16267
refl 16250
law 16269
subst 16252 16249 15863 16268 16270
* 1541 5134
spec 15969 5134 15970
* 70 5134
* 148 6010
= 16275 14601
refl 16274
law 16277
subst 16276 70 1541 15977 16278
= 1 16275
spec 6566 5134 15982
subst 16280 16274 16235 16281 16278
subst 16248 16274 16272 16279 16282
subst 16248 16272 16250 16273 16283
subst 16248 16250 15864 16271 16284
refl 16236
law 16286
subst 16247 16235 15864 16285 16287
subst 16239 16240 15878 16245 16288
+ 16221 1
* 112 16290
+ 16237 326
= 16291 16292
spec 14811 16217 14812
spec 16293 5 16294
subst 16234 16236 15878 16289 16295
refl 16231
law 16297
subst 16233 16226 15878 16296 16298
+ 1 16228
= 16229 16300
refl 16227
law 16302
subst 16301 70 1541 15977 16303
subst 16230 16231 15884 16299 16304
spec 14811 1 14812
spec 14031 16218 16306
subst 16225 16227 15884 16305 16307
subst 16225 15884 15866 15900 16308
= 15860 326
= 15859 1
+ 16218 1
+ 16222 5
= 16313 1
+ 16217 13
+ 16221 8
+ 5 16290
= 16316 16317
* 17 6548
+ 16319 8
+ 16319 1
+ 5 16321
= 16320 16322
all 16323
spec 34 16217 1890
spec 16324 1 16325
spec 16318 5 16326
+ 16217 8
+ 16221 18
= 16329 16290
refl 16328
law 16331
subst 16330 8 13 14206 16332
+ 16222 1
+ 16221 25
= 16334 16335
+ 16319 5
+ 16337 1
= 16338 16320
all 16339
spec 23 16217 1890
spec 16340 5 16341
spec 16336 1 16342
subst 16314 16328 16315 16333 16343
subst 16314 16315 16219 16327 16344
= 15859 13
= 15858 1
* 5 15873
* 17 5487
= 16349 1
+ 5 16217
spec 2042 16217 2043
* 5 1541
+ 9001 16353
* 17 1182
+ 14018 16355
= 16356 1
+ 5 16353
+ 17 16355
= 16359 25
= 16355 1
* 64 17
spec 14911 17 14912
* 59 17
* 69 112
= 16365 1030
refl 16364
law 16367
subst 16366 59 64 15950 16368
= 1 16365
spec 84 17 15955
subst 16370 16364 16353 16371 16368
subst 16361 16364 16362 16369 16372
subst 16361 16362 16217 16363 16373
refl 16358
law 16375
subst 16360 16353 16217 16374 16376
+ 1 16355
= 16356 16378
refl 16354
law 16380
subst 16379 9001 5 7167 16381
subst 16357 16358 16351 16377 16382
spec 14047 1541 14048
subst 16350 16354 16351 16383 16384
subst 16350 16351 16218 16352 16385
= 15858 70
refl 475
law 16388
subst 16387 474 15873 16092 16389
subst 16347 16348 16218 16386 16390
refl 476
law 16392
subst 16346 475 16218 16391 16393
subst 16311 16312 16219 16345 16394
refl 477
law 16396
subst 16310 476 16219 16395 16397
subst 16216 16220 15866 16309 16398
refl 478
law 16400
subst 16215 477 15866 16399 16401
subst 15862 16197 16134 16214 16402
subst 15862 16134 15867 16196 16403
subst 15862 15867 480 16133 16404
gen 16405
gen 16406
gen 16407
mp 484 15857 16408
intro 16409
* 10685 5
* 11302 1
s 16412
= 16411 16413
imp 16414 89
all 16415
imp 16416 89
imp 16417 89
all 16418
imp 16419 89
= 58 267
imp 16421 89
all 16422
spec 12084 193 1890
spec 308 1 1890
mp 308 16424 16425
= 113 127
imp 16427 89
all 16428
imp 16429 89
imp 707 186
imp 11940 16431
spec 4509 17 4510
spec 16432 112 16433
+ 193 5
= 16435 17
spec 493 5 1890
+ 6 17
= 16438 1
+ 51 13
+ 168 5
= 1 16441
= 16441 1
+ 2034 5
= 16444 1
+ 51 18
= 16446 304
refl 2005
law 16448
subst 16447 8 13 14206 16449
spec 2050 1 2051
subst 16445 2005 16440 16450 16451
= 16441 13
refl 7
law 16454
subst 16453 6 1994 2092 16455
subst 16443 2004 16440 16452 16456
subst 16442 7 16440 16457 16455
+ 304 5
spec 2007 1 2008
spec 2006 5 16460
= 16438 42
refl 16435
law 16463
subst 16462 193 304 4740 16464
subst 16439 16459 16440 16461 16465
subst 16439 16440 7 16458 16466
subst 16439 7 17 1890 16467
mp 16436 16437 16468
intro 16469
mp 495 16434 16470
mp 16430 16471 1890
mp 5383 16426 16472
* 12234 5
s 15780
= 16474 16475
imp 16476 89
all 16477
imp 16478 89
imp 16479 89
all 16480
imp 16481 89
* 10685 1
* 10684 10684
* 10684 16484
s 16485
= 16483 16486
imp 16487 89
all 16488
= 304 10684
imp 16490 89
all 16491
imp 16492 89
spec 419 452 1890
= 304 640
imp 16495 89
all 16496
imp 16497 89
imp 317 16498
imp 13543 16499
spec 324 168 1890
spec 16500 267 16501
mp 13539 16502 13570
mp 12131 16503 1890
mp 16493 16494 16504
* 635 762
s 16506
* 16507 5
s 15765
= 16508 16509
imp 16510 89
all 16511
imp 16512 89
imp 16513 89
all 16514
imp 16515 89
* 633 12233
* 5413 16517
+ 16518 5
* 12234 16519
= 16520 16475
imp 16521 89
all 16522
imp 16523 89
* 371 10684
* 2203 16525
+ 16526 1
spec 16514 16527 1890
* 10685 16527
* 11302 16526
s 16530
= 16529 16531
spec 16522 16526 1890
= 16520 1
* 10685 16526
+ 16535 16483
* 12234 16518
+ 16537 16474
= 16538 1
+ 16535 16486
* 12233 12233
* 12233 16541
s 16542
+ 16537 16543
= 16544 1
* 585 16526
s 16546
+ 16535 16547
* 11240 16518
s 16549
+ 16537 16550
= 16551 1
+ 10685 585
* 16553 16526
s 16554
+ 12234 11240
* 16556 16518
s 16557
* 1 16518
s 16559
= 16558 16560
= 1 11331
= 11331 1
+ 371 168
* 16564 584
s 16565
+ 633 371
* 16567 591
s 16568
= 16569 1
+ 10684 585
s 16571
= 1 16556
+ 12234 1
+ 12233 1
s 16575
= 16574 16576
spec 11 10684 1890
spec 16577 585 16578
refl 16553
law 16580
subst 16573 16553 16572 16579 16581
= 16569 193
* 16567 1
+ 643 376
= 16584 16585
+ 635 5
* 16587 1
+ 12831 59
= 16588 16589
all 16590
spec 80 371 1890
spec 16591 168 16592
spec 16586 584 16593
refl 16566
law 16595
subst 16583 16565 16571 16594 16596
subst 16570 16572 16553 16582 16597
s 5149
= 11331 16599
+ 371 17
s 16601
= 1 16567
addS 371 17
law 16604
refl 16564
law 16606
subst 16603 16564 16602 16605 16607
= 635 193
+ 633 112
= 1 16610
refl 16601
law 16612
subst 16611 16601 127 1890 16613
refl 633
law 16615
subst 16609 127 16601 16614 16616
subst 14177 16602 16564 16608 16617
refl 11302
law 16619
subst 16600 633 16564 16618 16620
subst 16563 16566 16553 16598 16621
subst 16562 11302 16553 16622 16620
refl 16555
law 16624
subst 16561 16553 11302 16623 16625
+ 16535 16546
s 16627
+ 16537 16549
s 16629
= 16630 193
= 1 16557
* 16556 1
* 12234 1
* 11240 1
+ 16634 16635
= 16633 16636
+ 16507 5
* 16638 1
* 16507 1
+ 16640 59
= 16639 16641
all 16642
spec 80 10685 1890
spec 16643 585 16644
spec 16637 16526 16645
refl 16554
law 16647
subst 16632 16554 16627 16646 16648
refl 16628
law 16650
subst 16631 16627 16554 16649 16651
addS 16535 16546
law 16653
subst 16552 16628 16555 16652 16654
subst 16552 16555 16531 16626 16655
+ 16537 193
= 16544 16657
= 1 16549
= 16549 1
* 168 2203
* 584 16525
* 16661 16662
* 591 16517
* 1 16664
= 16665 16542
* 371 5413
= 1 16667
= 16667 1
* 168 5
* 371 16670
* 371 17
* 633 16672
= 16673 643
refl 16671
law 16675
subst 16674 16670 584 1890 16676
+ 16221 1182
+ 5134 16678
+ 5 16679
= 1 16673
= 16673 1
+ 5 5134
* 2879 16683
* 2885 14604
= 16685 1
+ 16683 16678
+ 14604 1
+ 17 15922
= 16688 16689
spec 13923 5134 13924
spec 16690 16678 16691
* 51 16683
* 112 16683
+ 16693 16694
* 51 14604
* 127 14604
+ 16696 16697
= 16698 1
+ 16683 16694
+ 14604 16697
= 16701 16688
= 16697 1
+ 1182 16221
spec 5494 16221 5495
* 112 5134
+ 148 16706
* 127 6010
+ 146 16708
= 16709 1
+ 1182 16706
+ 5491 16708
= 16712 5492
= 16708 1
* 5 421
* 17 6538
= 16716 70
refl 16715
law 16718
subst 16717 421 6010 14981 16719
* 1182 17
spec 6563 17 6569
* 148 17
* 146 112
= 16724 1030
refl 16723
law 16726
subst 16725 148 1182 5500 16727
= 1 16724
spec 6578 17 6584
subst 16729 16723 16706 16730 16727
subst 16714 16723 16721 16728 16731
subst 16714 16721 16715 16722 16732
subst 16714 16715 16221 16720 16733
refl 16711
law 16735
subst 16713 16706 16221 16734 16736
+ 1 16708
= 16709 16738
refl 16707
law 16740
subst 16739 148 1182 5500 16741
subst 16710 16711 16704 16737 16742
* 127 25
+ 146 1590
= 16744 16745
* 267 8
+ 4783 1446
= 16747 16748
all 16749
spec 74 112 1890
spec 16750 5 16751
spec 16746 5134 16752
subst 16703 16707 16704 16743 16753
subst 16703 16704 16678 16705 16754
refl 16700
law 16756
subst 16702 16694 16678 16755 16757
+ 1 16697
= 16698 16759
= 16696 1
* 51 5134
+ 233 16762
+ 4691 15353
= 16764 1
+ 5 16762
+ 17 15353
= 16767 25
spec 56 5134 1890
refl 16766
law 16770
subst 16768 16762 5134 16769 16771
+ 1 15353
= 16764 16773
refl 16763
law 16775
subst 16774 233 5 5651 16776
subst 16765 16766 16683 16772 16777
spec 15373 5134 15379
subst 16761 16763 16683 16778 16779
refl 16695
law 16781
subst 16760 16693 16683 16780 16782
subst 16699 16700 16687 16758 16783
spec 5658 16683 5664
subst 16686 16695 16687 16784 16785
subst 16686 16687 16680 16692 16786
* 2879 16670
* 2885 16672
= 16789 5656
= 16672 1
* 2034 5
* 2879 17
= 16793 1
+ 233 69
+ 4691 421
= 16796 1
+ 5 69
+ 17 421
= 16799 25
refl 16798
law 16801
subst 16800 69 5134 16122 16802
= 16796 16246
refl 16795
law 16805
subst 16804 233 5 5651 16806
subst 16797 16798 16683 16803 16807
= 15451 15454
spec 5662 17 5663
spec 16809 5 16810
subst 16794 16795 16683 16808 16811
= 16672 1541
refl 16670
law 16814
subst 16813 168 2034 2942 16815
subst 16791 16792 16683 16812 16816
refl 16788
law 16818
subst 16790 16670 16683 16817 16819
* 1 16672
= 16673 16821
subst 16822 371 2879 5690 16676
subst 16682 16788 16684 16820 16823
subst 16682 16684 16680 16787 16824
subst 16681 16671 16680 16825 16676
* 2034 5634
+ 17 5491
* 2879 16828
= 16829 1
+ 5134 16221
+ 5634 16831
+ 6010 16319
+ 16828 16833
= 16834 1
+ 1182 16831
+ 5 16836
+ 5491 16833
+ 17 16838
= 16839 25
= 16838 1
+ 5134 16704
+ 5491 16319
+ 6010 16843
= 16844 15922
refl 16842
law 16846
subst 16845 16704 16678 16705 16847
+ 5491 15922
+ 6010 5492
= 16849 16850
+ 869 8
+ 869 1
+ 5 16853
= 16852 16854
all 16855
spec 34 1182 1890
spec 16856 5134 16857
spec 16851 16221 16858
subst 16841 16842 16679 16848 16859
refl 16837
law 16861
subst 16840 16836 16679 16860 16862
+ 16828 1
+ 17 5492
= 16864 16865
spec 13923 1182 13924
spec 16866 16831 16867
subst 16835 16837 16680 16863 16868
* 51 5634
* 17 5634
+ 16870 16871
* 51 16828
* 112 16828
+ 16873 16874
= 16875 1
+ 5634 16871
+ 16828 16874
= 16878 16864
= 16874 1
+ 69 16355
* 112 5491
+ 421 16882
= 16883 1
+ 5134 16355
+ 6010 16882
= 16886 15922
= 16882 1
* 5134 112
spec 15991 112 15992
* 421 127
= 16891 3184
refl 16365
law 16893
subst 16892 69 5134 16122 16894
= 1 16891
spec 16263 112 16264
subst 16896 16365 16355 16897 16894
subst 16888 16365 16889 16895 16898
subst 16888 16889 16221 16890 16899
refl 16885
law 16901
subst 16887 16355 16221 16900 16902
+ 1 16882
= 16883 16904
refl 16881
law 16906
subst 16905 69 5134 16122 16907
subst 16884 16885 16831 16903 16908
* 112 25
+ 421 326
= 16910 16911
spec 14811 5 14812
spec 16912 1182 16913
subst 16880 16881 16831 16909 16914
refl 16877
law 16916
subst 16879 16871 16831 16915 16917
+ 1 16874
= 16875 16919
= 16873 1
+ 233 16027
* 51 5491
+ 4691 16923
= 16924 1
+ 5 16027
+ 17 16923
= 16927 25
spec 56 1182 1890
refl 16926
law 16930
subst 16928 16027 1182 16929 16931
+ 1 16923
= 16924 16933
refl 16922
law 16935
subst 16934 233 5 5651 16936
subst 16925 16926 5634 16932 16937
spec 15373 1182 15379
subst 16921 16922 5634 16938 16939
refl 16872
law 16941
subst 16920 16870 5634 16940 16942
subst 16876 16877 16832 16918 16943
spec 16809 5634 16810
subst 16830 16872 16832 16944 16945
subst 16830 16832 16680 16869 16946
* 2034 2203
* 2879 5413
= 16949 15451
refl 16948
law 16951
subst 16950 2203 5634 5694 16952
* 1 5413
= 16667 16954
refl 16661
law 16956
subst 16955 168 2034 2942 16957
subst 16669 16948 16827 16953 16958
subst 16669 16827 16680 16947 16959
subst 16669 16680 16671 16826 16960
subst 16669 16671 10684 16677 16961
subst 16668 16661 10684 16962 16957
* 12233 1
= 16964 16542
= 1 16664
= 16664 1
* 584 371
* 16968 10684
* 591 633
* 16970 12233
* 1 12233
= 16971 16972
spec 5150 371 5151
refl 16969
law 16975
subst 16973 16968 10684 16974 16976
= 1 16971
* 16970 1
* 591 643
= 16979 16980
spec 5178 371 5179
spec 16981 10684 16982
subst 16978 16969 16662 16983 16976
subst 16967 16969 16484 16977 16984
refl 16662
law 16986
subst 16966 16662 16484 16985 16987
refl 16485
law 16989
subst 16965 16484 16662 16988 16990
subst 16666 10684 16661 16963 16991
* 5413 1
* 11240 16993
* 16667 2294
= 16994 16995
* 11286 59
* 640 2369
= 16997 16998
all 16999
* 9708 59
* 1003 70
= 17001 17002
all 17003
all 17004
spec 427 168 1890
spec 17005 584 17006
spec 17000 2203 17007
spec 16996 16525 17008
subst 16660 16663 16485 16992 17009
refl 16546
law 17011
subst 16659 16546 16485 17010 17012
refl 16540
law 17014
subst 16658 16485 16546 17013 17015
subst 16545 16548 16531 16656 17016
+ 16537 1
= 16538 17018
refl 16536
law 17020
subst 17019 16483 16486 1890 17021
subst 16539 16540 16531 17017 17022
+ 16518 1
* 12234 17024
+ 16537 16634
= 17025 17026
* 16507 8
+ 16508 16640
= 17028 17029
all 17030
spec 74 10685 1890
spec 17031 16526 17032
spec 17027 1 17033
subst 16534 16536 16531 17023 17034
mp 16532 16533 17035
intro 17036
mp 16524 16528 17037
intro 17038
mp 16516 1890 17039
intro 17040
gen 17041
mp 16489 16505 17042
intro 17043
dne 17044
mp 16482 1890 17045
intro 17046
gen 17047
mp 16423 16473 17048
intro 17049
dne 17050
mp 16420 1890 17051
intro 17052
gen 17053
mp 450 1890 17054
intro 17055
dne 17056
intro 17057
intro 17058
intro 17059
intro 17060
gen 17061
gen 17062
gen 17063
gen 17064
mp 473 16410 17065
intro 17066
* 6538 69
= 17068 1
* 112 83
* 112 69
* 127 17071
= 17072 1
* 112 14910
* 146 148
= 1 17075
spec 6578 70 6584
refl 423
law 17078
subst 17076 423 17074 17077 17079
= 17072 1590
= 17071 1
* 17 148
= 1 17083
= 17083 1
= 17083 70
refl 14910
law 17087
subst 17086 70 1541 15977 17088
subst 17085 16353 16217 16374 17089
subst 17084 14910 16217 17090 17088
* 17 64
= 16706 1
* 1 69
= 16715 59
refl 17094
law 17096
subst 17095 69 5134 16122 17097
* 1541 5
spec 15969 5 15970
* 70 5
= 16723 1541
refl 17101
law 17103
subst 17102 70 1541 15977 17104
= 1 16723
spec 6566 5 15982
subst 17106 17101 17092 17107 17104
subst 17093 17101 17099 17105 17108
subst 17093 17099 17094 17100 17109
subst 17093 17094 16217 17098 17110
= 17071 326
refl 83
law 17113
subst 17112 59 64 15950 17114
subst 17082 17092 16217 17111 17115
subst 17082 16217 14910 17091 17116
refl 17070
law 17118
subst 17081 83 14910 17117 17119
subst 17073 17074 423 17080 17120
spec 15289 59 15290
subst 17069 17070 423 17121 17122
gen 17123
gen 17124
gen 17125
gen 17126
mp 428 17067 17127
intro 17128
spec 410 1 1890
mp 317 17130 1890
* 168 1
* 17 8029
s 17133
= 17132 17134
imp 17135 89
all 17136
imp 17137 89
s 59
* 6 17139
= 17140 414
spec 17136 17139 1890
s 64
* 193 17143
* 1 1
* 1 17145
s 17146
= 17144 17147
subst 3782 5 193 1890 2975
* 6 5
s 17150
* 1991 17151
= 17152 1
+ 17145 17146
+ 17145 17154
+ 17145 17155
+ 1 17156
+ 1 17157
+ 1 17158
+ 51 17159
+ 51 17160
* 193 193
* 193 17162
s 17163
* 6 6
* 6 17165
s 17166
= 1 17167
= 17167 1
+ 17160 51
+ 412 413
+ 412 17171
+ 412 17172
+ 5 17173
+ 5 17174
+ 5 17175
+ 51 17176
+ 17177 51
= 17178 1
+ 17159 51
+ 51 17180
+ 17176 51
+ 51 17182
= 17183 304
= 17182 1
+ 51 17158
+ 1 17186
spec 15408 17158 15410
+ 17158 51
+ 1 17189
+ 17175 51
+ 5 17191
= 17192 8
= 17191 1
+ 51 17157
+ 1 17195
spec 15408 17157 15410
+ 17157 51
+ 1 17198
+ 17174 51
+ 5 17200
= 17201 8
= 17200 1
+ 51 17156
+ 1 17204
spec 15408 17156 15410
+ 17156 51
+ 1 17207
+ 17173 51
+ 5 17209
= 17210 8
= 17209 1
+ 51 17155
+ 17145 17213
+ 412 304
+ 412 1
+ 51 17216
= 17215 17217
+ 8029 8
+ 5 8184
= 17219 17220
all 17221
spec 34 17145 1890
spec 17222 51 17223
spec 17218 17155 17224
+ 17155 51
+ 17145 17226
+ 17172 51
+ 412 17228
= 17229 17216
= 17228 1
+ 51 17154
+ 17145 17232
spec 17218 17154 17224
+ 17154 51
+ 17145 17235
+ 17171 51
+ 412 17237
= 17238 17216
= 17237 1
+ 51 17146
+ 17145 17241
spec 17218 17146 17224
+ 17146 51
+ 17145 17244
+ 413 51
+ 412 17246
= 17247 17216
+ 413 1
+ 1 413
= 17249 17250
spec 15 17146 1890
spec 17251 51 17252
refl 17245
law 17254
subst 17248 17244 17241 17253 17255
+ 17171 1
+ 412 17249
= 17257 17258
+ 8029 5
+ 17260 1
= 17261 17219
all 17262
spec 23 17145 1890
spec 17263 17146 17264
spec 17259 51 17265
subst 17240 17245 17242 17256 17266
subst 17240 17242 17232 17243 17267
refl 17236
law 17269
subst 17239 17235 17232 17268 17270
+ 17172 1
+ 412 17257
= 17272 17273
spec 17263 17154 17264
spec 17274 51 17275
subst 17231 17236 17233 17271 17276
subst 17231 17233 17213 17234 17277
refl 17227
law 17279
subst 17230 17226 17213 17278 17280
+ 17173 1
+ 412 17272
= 17282 17283
spec 17263 17155 17264
spec 17284 51 17285
subst 17212 17227 17214 17281 17286
subst 17212 17214 17204 17225 17287
refl 17208
law 17289
subst 17211 17207 17204 17288 17290
+ 17174 1
+ 5 17282
= 17292 17293
spec 22 17156 13965
spec 17294 51 17295
subst 17203 17208 17205 17291 17296
subst 17203 17205 17195 17206 17297
refl 17199
law 17299
subst 17202 17198 17195 17298 17300
+ 17175 1
+ 5 17292
= 17302 17303
spec 22 17157 13965
spec 17304 51 17305
subst 17194 17199 17196 17301 17306
subst 17194 17196 17186 17197 17307
refl 17190
law 17309
subst 17193 17189 17186 17308 17310
+ 17176 1
+ 5 17302
= 17312 17313
spec 22 17158 13965
spec 17314 51 17315
subst 17185 17190 17187 17311 17316
subst 17185 17187 17160 17188 17317
refl 17181
law 17319
subst 17184 17180 17160 17318 17320
+ 17177 1
+ 51 17312
= 17322 17323
spec 2007 17159 2008
spec 17324 51 17325
subst 17179 17181 17161 17321 17326
s 17160
= 1 17178
+ 17160 0
s 17330
+ 17177 0
s 17332
= 17333 193
add0 17160
law 17335
refl 17331
law 17337
subst 17334 17330 17160 17336 17338
addS 17160 0
law 17340
subst 17179 17331 17328 17339 17341
refl 17170
law 17343
subst 17329 17170 17328 17342 17344
= 17167 193
= 17166 1
+ 1 17145
+ 1 17348
+ 51 17349
* 304 17350
+ 5 412
+ 5 17352
+ 51 17353
* 1994 17354
= 17355 1
+ 1 17155
+ 17350 17357
+ 5 17172
+ 17354 17359
= 17360 1
+ 17349 17357
+ 51 17362
+ 17353 17359
+ 51 17364
= 17365 304
= 17364 1
+ 17348 17357
+ 1 17368
+ 17352 17359
+ 5 17370
= 17371 8
= 17370 1
+ 17145 17357
+ 1 17374
+ 412 17359
+ 5 17376
= 17377 8
+ 412 8
+ 5 17216
= 17379 17380
spec 17222 1 17223
spec 17381 17155 17382
refl 17375
law 17384
subst 17378 17374 17157 17383 17385
+ 17352 1
= 17387 17380
spec 22 17145 13965
spec 17388 17357 17389
subst 17373 17375 17158 17386 17390
refl 17369
law 17392
subst 17372 17368 17158 17391 17393
+ 17353 1
+ 5 17387
= 17395 17396
spec 22 17348 13965
spec 17397 17357 17398
subst 17367 17369 17159 17394 17399
refl 17363
law 17401
subst 17366 17362 17159 17400 17402
+ 17354 1
+ 51 17395
= 17404 17405
spec 2007 17349 2008
spec 17406 17357 17407
subst 17361 17363 17160 17403 17408
* 51 17350
* 1 17350
+ 17410 17411
* 51 17354
* 5 17354
+ 17413 17414
= 17415 1
+ 17350 17411
+ 17354 17414
= 17418 17404
= 17414 1
* 1 17349
+ 52 17421
* 5 17353
+ 9001 17423
= 17424 1
+ 1 17421
+ 5 17423
= 17427 8
= 17423 1
* 1 17348
+ 17145 17430
* 5 17352
+ 412 17432
= 17433 17216
* 5 8
+ 412 59
= 17435 17436
spec 73 1 9020
spec 17437 17145 17438
refl 17431
law 17440
subst 17434 17430 17154 17439 17441
spec 17437 17348 17438
subst 17429 17431 17155 17442 17443
refl 17426
law 17445
subst 17428 17421 17155 17444 17446
+ 1 17423
= 17424 17448
refl 17422
law 17450
subst 17449 52 1 9007 17451
subst 17425 17426 17357 17447 17452
spec 9019 17349 9021
subst 17420 17422 17357 17453 17454
refl 17417
law 17456
subst 17419 17411 17357 17455 17457
+ 1 17414
= 17415 17459
= 17413 1
* 51 17349
+ 16024 17462
* 51 17353
+ 16024 17464
= 17465 1
+ 51 17462
+ 51 17464
= 17468 304
= 17464 1
* 51 17348
+ 55 17471
* 51 17352
+ 233 17473
= 17474 1
+ 1 17471
+ 5 17473
= 17477 8
= 17473 1
* 51 17145
+ 55 17480
* 51 412
+ 233 17482
= 17483 1
+ 1 17480
+ 5 17482
= 17486 8
spec 56 17145 1890
refl 17485
law 17489
subst 17487 17480 17145 17488 17490
+ 1 17482
= 17483 17492
refl 17481
law 17494
subst 17493 55 1 4619 17495
subst 17484 17485 17348 17491 17496
spec 15377 1 15378
spec 15376 17145 17498
subst 17479 17481 17348 17497 17499
refl 17476
law 17501
subst 17478 17471 17348 17500 17502
+ 1 17473
= 17474 17504
refl 17472
law 17506
subst 17505 55 1 4619 17507
subst 17475 17476 17349 17503 17508
spec 15376 17348 17498
subst 17470 17472 17349 17509 17510
refl 17467
law 17512
subst 17469 17462 17349 17511 17513
+ 1 17464
= 17465 17515
refl 17463
law 17517
subst 17516 16024 51 16039 17518
subst 17466 17467 17350 17514 17519
spec 16046 17349 16047
subst 17461 17463 17350 17520 17521
refl 17412
law 17523
subst 17460 17410 17350 17522 17524
subst 17416 17417 17358 17458 17525
spec 5662 1 5663
spec 5661 17350 17527
subst 17356 17412 17358 17526 17528
subst 17356 17358 17160 17409 17529
* 304 17162
* 1994 17165
= 17532 5659
= 17165 1
* 304 304
* 1994 1994
= 17536 1
+ 304 17348
spec 2006 17348 16460
* 1 304
+ 16044 17540
* 51 1994
* 5 1994
+ 17542 17543
= 17544 1
+ 304 17540
+ 1994 17543
= 17547 2004
= 17543 1
+ 52 17145
+ 9001 412
+ 1 412
= 17551 17552
refl 17550
law 17554
subst 17553 52 1 9007 17555
spec 9019 1 9021
subst 17549 17550 17348 17556 17557
refl 17546
law 17559
subst 17548 17540 17348 17558 17560
+ 1 17543
= 17544 17562
= 17542 1
+ 16024 233
= 17565 1
+ 51 55
+ 51 233
= 17568 304
refl 17567
law 17570
subst 17569 55 1 4619 17571
+ 1 233
= 17565 17573
refl 16045
law 17575
subst 17574 16024 51 16039 17576
subst 17566 17567 304 17572 17577
spec 16046 1 16047
subst 17564 16045 304 17578 17579
refl 17541
law 17581
subst 17563 16044 304 17580 17582
subst 17545 17546 17538 17561 17583
spec 5661 304 17527
subst 17537 17541 17538 17584 17585
subst 17537 17538 17350 17539 17586
* 304 193
* 1994 6
= 17589 5659
refl 17588
law 17591
subst 17590 193 304 4740 17592
* 1 6
= 17165 17594
refl 17162
law 17596
subst 17595 193 304 4740 17597
subst 17534 17588 17535 17593 17598
subst 17534 17535 17350 17587 17599
refl 17531
law 17601
subst 17533 17162 17350 17600 17602
* 1 17165
= 17166 17604
refl 17163
law 17606
subst 17605 193 304 4740 17607
subst 17347 17531 17351 17603 17608
subst 17347 17351 17160 17530 17609
refl 17164
law 17611
subst 17346 17163 17160 17610 17612
subst 17169 17328 17170 17345 17613
subst 17169 17170 17161 17327 17614
subst 17168 17164 17161 17615 17612
+ 51 17348
* 2002 17617
+ 51 17352
* 1995 17619
= 17620 1
+ 1 17357
+ 51 17622
+ 17617 17623
+ 5 17359
+ 51 17625
+ 17619 17626
= 17627 1
+ 17348 17623
+ 51 17629
+ 17352 17626
+ 51 17631
= 17632 304
= 17631 1
+ 17145 17623
+ 1 17635
+ 412 17626
+ 5 17637
= 17638 8
= 17637 1
+ 17145 17622
+ 51 17641
+ 412 17625
+ 51 17643
= 17644 304
= 17643 1
spec 17381 17357 17382
subst 17646 17375 17158 17386 17647
refl 17642
law 17649
subst 17645 17641 17158 17648 17650
spec 17218 17622 17224
subst 17640 17642 17186 17651 17652
refl 17636
law 17654
subst 17639 17635 17186 17653 17655
spec 17388 17623 17389
subst 17634 17636 17187 17656 17657
subst 17634 17187 17160 17188 17658
refl 17630
law 17660
subst 17633 17629 17160 17659 17661
+ 17619 1
+ 51 17387
= 17663 17664
spec 2007 17348 2008
spec 17665 17623 17666
subst 17628 17630 17161 17662 17667
* 51 17617
* 304 17617
+ 17669 17670
* 51 17619
* 1994 17619
+ 17672 17673
= 17674 1
+ 17617 17670
+ 17619 17673
= 17677 17663
= 17673 1
+ 1 17154
+ 17617 17680
+ 5 17171
+ 17619 17682
= 17683 1
+ 17348 17680
+ 51 17685
+ 17352 17682
+ 51 17687
= 17688 304
= 17687 1
+ 17145 17680
+ 1 17691
+ 412 17682
+ 5 17693
= 17694 8
spec 17381 17154 17382
refl 17692
law 17697
subst 17695 17691 17357 17696 17698
spec 17388 17680 17389
subst 17690 17692 17622 17699 17700
refl 17686
law 17702
subst 17689 17685 17622 17701 17703
spec 17665 17680 17666
subst 17684 17686 17623 17704 17705
* 1 17617
+ 17669 17707
* 5 17619
+ 17672 17709
= 17710 1
+ 17617 17707
+ 17619 17709
= 17713 17663
= 17709 1
+ 52 17430
+ 9001 17432
= 17717 1
+ 1 17430
+ 5 17432
= 17720 8
refl 17719
law 17722
subst 17721 17430 17154 17439 17723
+ 1 17432
= 17717 17725
refl 17716
law 17727
subst 17726 52 1 9007 17728
subst 17718 17719 17680 17724 17729
spec 9019 17348 9021
subst 17715 17716 17680 17730 17731
refl 17712
law 17733
subst 17714 17707 17680 17732 17734
+ 1 17709
= 17710 17736
= 17672 1
+ 16024 17471
+ 16024 17473
= 17740 1
+ 51 17471
+ 51 17473
= 17743 304
refl 17742
law 17745
subst 17744 17471 17348 17500 17746
= 17740 17504
refl 17739
law 17749
subst 17748 16024 51 16039 17750
subst 17741 17742 17617 17747 17751
spec 16046 17348 16047
subst 17738 17739 17617 17752 17753
refl 17708
law 17755
subst 17737 17669 17617 17754 17756
subst 17711 17712 17681 17735 17757
spec 5661 17617 17527
subst 17679 17708 17681 17758 17759
subst 17679 17681 17623 17706 17760
refl 17676
law 17762
subst 17678 17670 17623 17761 17763
+ 1 17673
= 17674 17765
refl 17671
law 17767
subst 17766 17669 17617 17754 17768
subst 17675 17676 17624 17764 17769
* 1995 1
+ 55 5659
= 17771 17772
spec 5662 304 5663
spec 17773 17617 17774
subst 17621 17671 17624 17770 17775
subst 17621 17624 17161 17668 17776
* 193 1
s 17778
* 2002 17779
* 1995 17151
= 17781 17771
= 17151 1
+ 17348 51
+ 17352 51
= 17785 1
+ 51 17145
+ 1 17787
spec 15408 17145 15410
+ 17145 51
+ 1 17790
+ 412 51
+ 5 17792
= 17793 8
= 17216 17552
spec 15 17145 1890
spec 17795 51 17796
refl 17791
law 17798
subst 17794 17790 17787 17797 17799
spec 17388 51 17389
subst 17786 17791 17788 17800 17801
subst 17786 17788 17617 17789 17802
s 17348
= 1 17785
+ 17348 0
s 17806
+ 17352 0
s 17808
= 17809 193
add0 17348
law 17811
refl 17807
law 17813
subst 17810 17806 17348 17812 17814
addS 17348 0
law 17816
subst 17786 17807 17804 17815 17817
refl 17784
law 17819
subst 17805 17784 17804 17818 17820
= 17151 193
= 17150 1
* 304 1
* 1994 5
= 17825 1
+ 55 17145
+ 233 412
= 17828 17552
refl 17827
law 17830
subst 17829 55 1 4619 17831
spec 5661 1 17527
subst 17826 17827 17348 17832 17833
= 17150 64
refl 17778
law 17836
subst 17835 193 304 4740 17837
subst 17823 17824 17348 17834 17838
refl 17779
law 17840
subst 17822 17778 17348 17839 17841
subst 17783 17804 17784 17821 17842
subst 17783 17784 17617 17803 17843
refl 17780
law 17845
subst 17782 17779 17617 17844 17846
* 1 17151
= 17152 17848
s 193
= 1991 1
+ 304 51
= 2033 1
+ 51 4714
= 2038 304
refl 17854
law 17856
subst 17855 4714 304 4716 17857
spec 2006 51 16460
subst 17853 17854 2002 17858 17859
s 304
= 1 2033
+ 304 0
s 17863
= 2057 193
add0 304
law 17866
refl 17864
law 17868
subst 17865 17863 304 17867 17869
addS 304 0
law 17871
subst 17853 17864 17861 17870 17872
refl 17852
law 17874
subst 17862 17852 17861 17873 17875
= 1991 193
refl 17850
law 17878
subst 17877 193 304 4740 17879
subst 17851 17861 17852 17876 17880
subst 17851 17852 2002 17860 17881
* 17850 17779
refl 17883
law 17884
subst 17849 17850 2002 17882 17885
subst 17153 17780 17618 17847 17886
subst 17153 17618 17161 17777 17887
subst 17153 17161 17164 17616 17888
subst 17148 193 5 17149 17889
mp 17141 17142 17890
intro 17891
mp 17138 1890 17892
intro 17893
gen 17894
mp 196 17131 17895
intro 17896
dne 17897
intro 17898
gen 17899
mp 420 17129 17900
intro 17901
spec 198 1 1890
spec 2485 1 2486
mp 317 17904 1890
mp 1902 17905 2987
intro 17906
mp 192 17903 17907
intro 17908
gen 17909
mp 411 17902 17910
intro 17911
imp 398 89
all 17913
= 12627 17
imp 17915 89
all 17916
imp 17917 89
imp 17918 89
imp 688 17919
imp 17920 89
imp 17921 89
all 17922
imp 17923 89
* 193 5
spec 388 17925 1890
spec 17924 17 17926
imp 696 89
all 17928
imp 17929 89
spec 17928 1 1890
imp 12634 696
* 453 1
+ 17933 5
= 17934 584
imp 17935 89
all 17936
imp 17937 89
imp 17938 89
imp 10413 17939
imp 17940 89
imp 17941 10422
all 17942
= 391 591
imp 17944 89
all 17945
imp 17946 89
imp 17947 89
imp 257 17948
imp 17949 89
= 591 259
imp 17951 89
all 17952
imp 17953 89
imp 17954 89
imp 257 17955
imp 17956 89
imp 17950 17957
all 17958
all 17959
spec 402 112 1890
spec 17960 17 17961
spec 17943 5 17962
spec 17932 1 17963
mp 398 17964 1890
mp 266 17931 17965
intro 17966
mp 17930 1890 17967
intro 17968
gen 17969
mp 17914 17927 17970
intro 17971
dne 17972
gen 17973
gen 17974
gen 17975
mp 409 17912 17976
intro 17977
mp 397 1890 12773
intro 17979
dne 17980
mp 257 1890 17981
mp 395 1890 1890
intro 17983
intro 17984
mp 397 1890 17985
intro 17986
dne 17987
spec 536 1 1890
= 1 12786
subst 17990 391 127 1890 12796
subst 5196 391 259 12797 17991
mp 260 17989 17992
intro 17993
mp 538 1890 17994
intro 17995
gen 17996
mp 394 17988 17997
intro 17998
dne 17999
mp 263 17982 18000
intro 18001
intro 18002
gen 18003
gen 18004
gen 18005
gen 18006
mp 403 17978 18007
intro 18008
= 377 168
imp 18010 89
all 18011
imp 18012 89
imp 18013 89
imp 375 18014
imp 18015 89
imp 18016 89
all 18017
imp 18018 89
imp 387 18019
all 18020
+ 17132 5
= 18022 0
imp 18023 89
all 18024
imp 18025 89
imp 18026 89
imp 4480 18027
imp 18028 89
imp 18029 89
all 18030
imp 18031 89
ind 387
+ 58 0
= 18034 0
imp 18035 89
all 18036
imp 18037 89
imp 18038 89
imp 308 18039
imp 18040 89
spec 18030 0 1890
mp 308 1890 16425
* 193 0
+ 18044 0
= 18045 0
spec 18036 0 1890
* 6 0
+ 18048 0
= 18049 1
mul0 193
law 18051
add0 18044
law 18053
subst 18050 18044 0 18052 18054
mp 18046 18047 18055
intro 18056
mp 18038 18043 18057
intro 18058
mp 18041 18042 18059
intro 18060
mp 18032 18033 18061
+ 643 5
= 18063 371
imp 18064 89
all 18065
imp 18066 89
imp 18067 89
imp 15545 18068
imp 18069 89
imp 18070 89
all 18071
imp 18072 89
mp 381 1890 1890
intro 18074
intro 18075
mp 383 1890 18076
intro 18077
dne 18078
+ 12831 5
= 18080 633
imp 18081 89
all 18082
imp 18083 89
imp 18084 89
imp 15628 18085
imp 18086 89
imp 18087 89
all 18088
imp 18089 89
= 6 371
imp 18091 89
= 10623 633
imp 18093 89
all 18094
imp 18095 89
+ 643 168
= 18097 371
imp 18098 89
all 18099
imp 18100 89
imp 18101 89
imp 18096 18102
imp 18103 89
spec 18088 6 1890
imp 2073 89
= 10628 5
imp 18107 89
all 18108
imp 18109 89
imp 18106 18110
imp 4506 18111
spec 210 6 1890
spec 18112 371 18113
mp 11956 18114 1890
mp 18092 18115 1890
mp 18096 1890 18116
+ 376 6
= 18118 168
spec 18099 1 1890
+ 640 168
= 18121 1
s 377
s 12818
= 18124 193
refl 18123
law 18126
subst 18125 377 17 1890 18127
addS 376 5
law 18129
subst 18122 18123 168 18128 18130
mp 18119 18120 18131
intro 18132
mp 18101 18117 18133
intro 18134
mp 18104 18105 18135
intro 18136
mp 18090 1890 18137
intro 18138
+ 643 0
= 18140 371
imp 18141 89
all 18142
imp 18143 89
imp 18144 89
imp 13543 18145
imp 18146 89
spec 18088 0 1890
spec 308 112 1890
mp 13543 1890 18149
* 371 193
+ 18151 0
= 18152 168
spec 18142 193 1890
+ 13252 0
= 18155 1
+ 376 371
= 13098 1
+ 64 1
+ 64 168
= 18159 18160
= 1 633
= 1 168
refl 6
law 18164
subst 18163 6 371 1890 18165
refl 371
law 18167
subst 18162 371 6 18166 18168
+ 58 6
refl 18170
law 18171
subst 18161 6 371 18169 18172
subst 18158 18118 168 18131 18173
mulS 371 1
law 18175
add0 18151
law 18177
subst 18156 18151 18157 18176 18178
subst 18156 18157 168 18174 18179
mp 18153 18154 18180
intro 18181
mp 18144 18150 18182
intro 18183
mp 18147 18148 18184
intro 18185
mp 18090 1890 18186
intro 18187
mp 18092 18139 18188
intro 18189
dne 18190
mp 18090 1890 18191
intro 18192
gen 18193
mp 380 18079 18194
intro 18195
dne 18196
intro 18197
mp 383 1890 12989
intro 18199
dne 18200
mp 375 18198 18201
mp 18073 1890 18202
intro 18203
gen 18204
mp 386 1890 18205
intro 18206
dne 18207
intro 18208
gen 18209
mp 18021 18062 18210
gen 18211
mp 389 18009 18212
intro 18213
= 8 371
imp 18215 89
all 18216
imp 18217 89
imp 18218 356
imp 317 18219
all 18220
imp 18221 360
imp 18222 89
imp 18223 89
imp 317 18224
imp 18225 89
imp 18226 89
all 18227
imp 18228 89
imp 368 18229
all 18230
imp 216 89
all 18232
imp 18233 89
imp 18234 356
imp 317 18235
all 18236
imp 18237 200
imp 18238 89
imp 18239 89
imp 317 18240
imp 18241 89
imp 18242 89
all 18243
imp 18244 89
ind 368
= 59 168
imp 18247 89
all 18248
imp 18249 89
imp 18234 18250
imp 317 18251
all 18252
imp 102 89
imp 18253 18254
imp 18255 89
imp 18256 89
imp 308 18257
imp 18258 89
spec 18243 193 1890
= 304 0
imp 18261 89
all 18262
imp 18263 89
spec 181 0 1890
spec 2510 1 2511
spec 2509 0 18266
mp 317 18267 1890
mp 18234 18268 1890
mp 18264 18265 18269
intro 18270
dne 18271
intro 18272
intro 18273
gen 18274
mp 18253 1890 18275
mp 102 18276 12609
intro 18277
mp 18256 18043 18278
intro 18279
mp 18259 18260 18280
intro 18281
mp 18245 18246 18282
= 8 633
imp 18284 89
all 18285
imp 18286 89
imp 18287 356
imp 317 18288
all 18289
imp 707 89
imp 18290 18291
imp 18292 89
imp 18293 89
imp 317 18294
imp 18295 89
imp 18296 89
all 18297
imp 18298 89
* 5 168
= 304 18300
imp 18301 89
all 18302
imp 18303 89
* 17 371
= 59 18305
imp 18306 89
all 18307
imp 18308 89
imp 18218 18309
imp 317 18310
all 18311
= 113 18300
imp 18313 89
all 18314
imp 18315 89
imp 18316 89
imp 18312 18317
imp 18318 89
imp 18319 89
imp 18304 18320
imp 18321 89
spec 18297 17594 1890
= 304 168
imp 18324 89
all 18325
imp 18326 89
spec 323 6 9163
mp 317 18328 1890
spec 308 5 1890
mp 18327 18329 18330
mp 18304 1890 18331
imp 18163 89
= 70 112
imp 18334 89
all 18335
imp 18336 89
= 70 148
imp 18338 89
all 18339
imp 18340 89
imp 18337 18341
spec 337 1 1890
spec 336 5 18343
spec 18342 168 18344
imp 436 488
imp 317 18346
spec 18347 1 1890
mp 317 18348 1890
spec 339 17 15746
spec 209 168 13347
mp 18218 18351 1890
mp 18333 18352 1890
mp 375 18350 18353
mp 352 18349 18354
mp 356 18345 18355
mp 18309 1890 18356
intro 18357
= 64 18300
spec 18307 5 1890
= 1541 18305
subst 2871 1 168 1890 2873
* 1 371
= 376 18363
spec 66 168 1890
spec 18364 5 18365
subst 18361 168 1 18362 18366
mp 18359 18360 18367
intro 18368
mp 18309 1890 18369
intro 18370
mp 18333 18358 18371
intro 18372
dne 18373
intro 18374
intro 18375
gen 18376
mp 18312 1890 18377
= 8 18300
imp 18379 89
all 18380
imp 18381 89
spec 3039 1 3040
spec 13494 17594 18383
mp 121 18384 1890
spec 347 1 1890
spec 346 6 18386
mp 18327 18387 18330
mp 18382 18385 18388
mp 18316 18378 18389
intro 18390
mp 18319 18332 18391
intro 18392
mp 18322 18323 18393
intro 18394
intro 18395
mp 121 1890 1890
intro 18397
intro 18398
mp 361 1890 18399
intro 18400
dne 18401
mp 121 18396 18402
intro 18403
mp 359 1890 1890
intro 18405
intro 18406
mp 361 1890 18407
intro 18408
dne 18409
mp 359 18404 18410
intro 18411
mp 362 1890 1890
intro 18413
intro 18414
mp 364 1890 18415
intro 18416
dne 18417
mp 362 18412 18418
intro 18419
mp 364 1890 11918
intro 18421
dne 18422
mp 317 18420 18423
intro 18424
mp 365 18425 1890
mp 18299 1890 18426
intro 18427
gen 18428
mp 367 1890 18429
intro 18430
dne 18431
intro 18432
gen 18433
mp 18231 18283 18434
gen 18435
mp 370 18214 18436
intro 18437
+ 14018 1
= 18439 69
imp 18440 89
all 18441
imp 18442 89
= 25 14018
imp 18444 89
all 18445
imp 18446 89
= 113 14798
imp 18448 89
all 18449
imp 18450 89
+ 14798 1
= 18452 5
imp 18453 89
all 18454
imp 18455 89
imp 18456 121
imp 18451 18457
spec 13495 9001 13496
spec 18458 59 18459
= 5 9001
spec 2971 9001 2972
= 1 14018
refl 9001
law 18464
subst 18463 9001 5 7167 18465
mp 18461 18462 18466
mp 18447 18460 18467
= 18452 148
imp 18469 89
all 18470
imp 18471 89
imp 317 18472
imp 8071 18473
= 147 4744
imp 18475 89
all 18476
imp 18477 89
imp 108 18478
imp 8081 18479
all 18480
= 4759 148
imp 18482 89
all 18483
imp 18484 89
imp 108 18485
imp 3521 18486
all 18487
all 18488
spec 157 5 1890
spec 18489 5 18490
spec 18481 51 18491
spec 18474 1 18492
mp 2951 18493 8103
mp 317 18494 1890
mp 18443 18468 18495
intro 18496
gen 18497
gen 18498
mp 348 18438 18499
intro 18500
= 8523 2037
imp 18502 89
all 18503
imp 18504 89
= 7469 18
imp 18506 89
all 18507
imp 18508 89
imp 18509 1491
all 18510
spec 166 5 1890
spec 18511 1 18512
spec 164 51 18513
= 169 2037
imp 18515 89
all 18516
imp 18517 89
= 8523 168
imp 18519 89
all 18520
imp 18521 89
= 8901 371
imp 18523 89
all 18524
imp 18525 89
imp 4506 8909
imp 18526 18527
+ 5673 1
= 18529 17
imp 18530 89
all 18531
imp 18532 89
= 18529 5
imp 18534 89
all 18535
imp 18536 89
imp 108 18537
imp 18533 18538
all 18539
spec 125 2037 1890
spec 18540 6 18541
spec 18528 4714 18542
= 2037 6
imp 2075 8909
spec 110 2037 1890
spec 18545 6 18546
subst 18163 6 1994 2092 18165
subst 2075 1994 6 18548 2044
mp 18544 18547 18549
mp 18522 18543 18550
= 737 168
imp 18552 89
all 18553
imp 18554 89
imp 186 4506
imp 18555 18556
spec 9907 193 9908
spec 18557 4714 18558
mp 173 18559 1890
mp 8800 18560 8878
mp 18518 18551 18561
mp 18505 18514 18562
intro 18563
gen 18564
gen 18565
mp 341 18501 18566
intro 18567
= 1590 421
imp 18569 89
all 18570
imp 18571 89
* 112 64
= 18573 69
spec 18570 64 1890
* 127 5134
= 18576 1
* 326 5
* 4744 17
= 18579 1541
refl 18578
law 18581
subst 18580 326 17 1890 18582
= 1 18579
spec 7363 5 7364
subst 18584 18578 18573 18585 18582
subst 18577 18578 69 18583 18586
mp 18574 18575 18587
intro 18588
mp 18572 1890 18589
intro 18590
gen 18591
mp 329 1890 18592
intro 18593
dne 18594
intro 18595
gen 18596
gen 18597
gen 18598
mp 338 18568 18599
intro 18600
+ 16024 1
= 18602 69
imp 18603 89
all 18604
imp 18605 89
= 304 16024
imp 18607 89
all 18608
imp 18609 89
= 18602 5
imp 18611 89
all 18612
imp 18613 89
imp 18614 317
imp 18610 18615
spec 2510 16024 2511
spec 18616 59 18617
= 51 16024
imp 1896 317
spec 110 51 1890
spec 18620 16024 18621
= 1 16024
refl 16024
law 18624
subst 18623 16024 51 16039 18625
mp 18619 18622 18626
mp 18610 18618 18627
= 18602 148
imp 18629 89
all 18630
imp 18631 89
imp 317 18632
imp 565 18633
= 13550 4744
imp 18635 89
all 18636
imp 18637 89
imp 108 18638
imp 432 18639
all 18640
spec 13565 5 13566
spec 18641 51 18642
spec 18634 1 18643
mp 313 18644 1890
mp 317 18645 1890
mp 18606 18628 18646
intro 18647
intro 18648
gen 18649
gen 18650
mp 325 18601 18651
intro 18652
spec 2518 1 2519
mp 97 18654 1908
gen 18655
mp 309 18653 18656
intro 18657
= 51 240
imp 18659 89
all 18660
imp 18661 89
imp 18662 89
imp 238 18663
imp 18664 89
= 51 259
imp 18666 89
all 18667
imp 18668 89
imp 18669 89
imp 257 18670
imp 18671 89
s 6555
+ 18673 1
= 18674 273
imp 18675 89
all 18676
imp 18677 89
+ 278 6555
= 51 18679
imp 18680 89
all 18681
imp 18682 89
imp 18683 89
imp 18678 18684
imp 18685 89
imp 18672 18686
imp 251 18687
all 18688
all 18689
imp 18665 89
imp 18690 18691
imp 18692 89
imp 18693 89
imp 18665 18694
imp 18695 89
imp 18696 89
all 18697
imp 18698 89
spec 300 51 1890
s 16024
= 232 18701
imp 18702 89
all 18703
imp 18704 89
* 1 18701
+ 18706 51
= 51 18707
imp 18708 89
all 18709
imp 18710 89
imp 18711 89
imp 18705 18712
imp 18713 89
* 168 51
s 18715
= 7 18716
imp 18717 89
all 18718
imp 18719 89
* 1 18716
+ 18721 5
= 51 18722
imp 18723 89
all 18724
imp 18725 89
imp 18726 89
imp 18720 18727
imp 18728 89
+ 5506 1
* 271 51
s 18731
= 18730 18732
imp 18733 89
all 18734
imp 18735 89
* 1 18732
+ 18737 1182
= 51 18738
imp 18739 89
all 18740
imp 18741 89
imp 18742 89
imp 18736 18743
imp 18744 89
imp 18729 18745
imp 251 18746
all 18747
all 18748
imp 18714 89
imp 18749 18750
imp 18751 89
imp 18752 89
imp 18714 18753
imp 18754 89
spec 18697 51 1890
+ 231 0
= 18757 18701
spec 18703 0 1890
= 18757 1
= 1 18701
= 18701 1
= 18701 193
refl 18701
law 18764
subst 18763 16024 51 16039 18765
subst 18762 231 1999 2027 18766
subst 18761 18701 1999 18767 18765
+ 1999 0
add0 1999
law 18770
= 18757 4719
refl 18757
law 18773
subst 18772 231 1999 2027 18774
subst 18760 18769 1999 18771 18775
subst 18760 1999 18701 18768 18776
mp 18758 18759 18777
intro 18778
mp 18705 1890 18779
* 0 18701
+ 18781 51
= 51 18782
spec 18709 0 1890
= 1 18782
= 18782 1
+ 0 51
spec 3 51 1890
= 18782 4714
= 18781 1
* 0 1999
spec 49 1999 1890
= 18781 48
refl 18781
law 18794
subst 18793 18701 1999 18767 18795
subst 18790 18791 0 18792 18796
refl 18782
law 18798
subst 18789 18781 0 18797 18799
subst 18786 18787 51 18788 18800
subst 18785 18782 51 18801 18799
mp 18783 18784 18802
intro 18803
mp 18711 18780 18804
intro 18805
mp 18714 1890 18806
mp 18749 1890 12012
mp 18714 18808 18806
intro 18809
mp 18752 18807 18810
intro 18811
mp 18755 18756 18812
intro 18813
mp 18699 18700 18814
intro 18815
gen 18816
mp 303 18658 18817
intro 18818
imp 117 89
= 221 220
= 220 6523
= 17 112
imp 18822 18823
imp 16430 18824
= 6523 221
imp 18826 1831
imp 1491 18827
all 18828
spec 226 5 1890
spec 18829 17 18830
spec 18825 1 18831
imp 18291 436
spec 206 17 1890
spec 18833 5 18834
mp 18820 18835 1890
mp 447 18832 18836
* 112 6
= 1 18838
refl 220
law 18840
subst 18839 220 221 1890 18841
mp 18821 18837 18842
subst 3782 5 17 18843 2975
mp 37 1890 18844
intro 18845
= 6523 220
imp 18847 3105
imp 132 18848
* 127 193
= 18850 221
= 127 5
imp 18851 18852
imp 3036 18853
all 18854
spec 226 17 1890
spec 18855 5 18856
spec 18849 1 18857
mp 117 18858 1890
mp 222 18859 1890
mp 37 1890 18860
intro 18861
mp 18820 18846 18862
intro 18863
dne 18864
intro 18865
gen 18866
gen 18867
gen 18868
mp 230 18819 18869
intro 18870
= 17594 0
= 127 128
= 1 5676
refl 2928
law 18875
subst 18874 2928 112 5680 18876
subst 18873 0 1 2987 18877
subst 2539 113 17 1890 18878
intro 18879
= 18159 0
= 14635 0
imp 18882 191
spec 218 64 1890
spec 18883 1 18884
+ 5134 5
= 18886 1
= 1 18300
mulS 1 5
law 18889
refl 17594
law 18891
subst 18888 17594 18159 18890 18892
subst 18887 17594 0 1890 18893
mp 18881 18885 18894
mp 191 18880 18895
intro 18896
+ 18838 17594
+ 18838 0
= 18898 18899
+ 1 18300
= 18901 4719
= 18300 0
imp 18902 18903
+ 1 18305
= 18905 13
= 18305 5
imp 18906 18907
all 18908
spec 46 17594 1890
spec 18909 0 18910
spec 18904 18838 18911
* 127 168
+ 18913 18300
= 18914 1
* 113 6
* 7468 168
= 18917 1
* 17 6
* 112 168
= 18920 1
+ 18913 0
= 1 18922
add0 18838
law 18924
refl 18899
law 18926
subst 18923 18899 18838 18925 18927
= 1 18913
refl 18838
law 18930
subst 18929 18838 18919 1890 18931
subst 18921 18838 18899 18928 18932
* 1 168
= 18917 18934
refl 18916
law 18936
subst 18935 113 17 1890 18937
subst 18918 18919 18899 18933 18938
+ 1182 112
+ 64 18940
+ 1 18941
= 1 18917
* 1892 1994
* 2865 2034
= 18945 1
+ 1 64
+ 18947 18940
+ 16683 1
+ 5 14635
= 18949 18950
spec 22 64 13965
spec 18951 18940 18952
* 1 1994
* 112 1994
+ 18954 18955
* 5 2034
* 127 2034
+ 18957 18958
= 18959 1
+ 18947 18955
+ 16683 18958
= 18962 18949
= 18958 1
+ 112 1182
spec 5670 1182 5671
+ 14798 148
* 127 51
+ 18968 146
= 18969 1
+ 112 148
+ 127 146
= 18972 128
refl 18971
law 18974
subst 18973 148 1182 5500 18975
= 18969 5649
spec 53 112 1890
refl 18967
law 18979
subst 18977 14798 112 18978 18980
subst 18970 18971 18965 18976 18981
* 127 304
+ 18968 1590
= 18983 18984
spec 16750 51 16751
spec 18985 5 18986
subst 18964 18967 18965 18982 18987
subst 18964 18965 18940 18966 18988
refl 18961
law 18990
subst 18963 18955 18940 18989 18991
+ 1 18958
= 18959 18993
= 18957 1
+ 52 64
+ 9001 5134
+ 1 5134
= 18997 18998
refl 18996
law 19000
subst 18999 52 1 9007 19001
spec 9019 5 9021
subst 18995 18996 18947 19002 19003
refl 18956
law 19005
subst 18994 18954 18947 19004 19006
subst 18960 18961 18948 18992 19007
* 2865 1
+ 59 1590
= 19009 19010
spec 79 112 14088
spec 19011 1994 19012
subst 18946 18956 18948 19008 19013
subst 18946 18948 18942 18953 19014
* 1892 6
* 2865 168
= 19017 19009
refl 19016
law 19019
subst 19018 6 1994 2092 19020
spec 5670 1 5671
subst 18935 113 1892 19022 18937
subst 18918 19016 18944 19021 19023
subst 18918 18944 18942 19015 19024
subst 18943 18916 18942 19025 18937
+ 18940 18947
+ 5491 127
+ 19028 16683
= 19029 1
+ 64 112
+ 1 19031
+ 1182 19032
+ 5134 127
+ 5 19034
+ 5491 19035
= 19036 1
+ 1182 19031
+ 1 19038
+ 5491 19034
+ 5 19040
= 19041 8
+ 5491 14635
+ 5134 5492
= 19043 19044
spec 16856 64 16857
spec 19045 112 19046
refl 19039
law 19048
subst 19042 19038 18941 19047 19049
spec 16856 1 16857
spec 15896 19031 19051
subst 19037 19039 18942 19050 19052
+ 112 18947
+ 1182 19054
+ 127 16683
+ 5491 19056
= 19057 5492
= 19056 1
+ 112 64
+ 1 19060
+ 127 5134
+ 5 19062
= 19063 8
spec 5670 64 5671
refl 19061
law 19066
subst 19064 19060 19031 19065 19067
spec 7452 64 14407
subst 19059 19061 19032 19068 19069
refl 19055
law 19071
subst 19058 19054 19032 19070 19072
+ 19028 1
+ 5491 128
= 19074 19075
+ 869 5
+ 19077 1
= 19078 16852
all 19079
spec 23 1182 1890
spec 19080 112 19081
spec 19076 18947 19082
subst 19030 19055 19033 19073 19083
subst 19030 19033 18942 19053 19084
+ 18940 17594
+ 19028 18300
= 19087 19074
= 18300 1
= 18300 59
subst 19090 6 1994 2092 18892
subst 19089 18954 18947 19004 19091
refl 19086
law 19093
subst 19088 17594 18947 19092 19094
= 18914 18901
= 18913 1
= 18913 1590
subst 19098 6 1994 2092 18931
subst 19097 18955 18940 18989 19099
refl 18898
law 19101
subst 19096 18838 18940 19100 19102
subst 18915 19086 19027 19095 19103
subst 18915 19027 18942 19085 19104
subst 18915 18942 18916 19026 19105
subst 18915 18916 18899 18939 19106
mp 18900 18912 19107
mp 18872 18897 19108
mp 3105 1890 19109
intro 19110
gen 19111
mp 116 1890 19112
intro 19113
dne 19114
intro 19115
intro 19116
gen 19117
gen 19118
gen 19119
mp 227 18871 19120
intro 19121
+ 5 193
= 19123 0
= 193 0
imp 19124 19125
imp 217 19126
all 19127
= 4719 0
imp 19129 1693
ind 217
mp 19130 19131 4596
= 9 0
nz 8
law 19134
s 18
= 19136 1
+ 17 6
= 1 19138
addS 5 1
law 19140
refl 19123
law 19142
subst 19139 19123 9 19141 19143
subst 19137 19123 0 1890 19144
mp 19133 19135 19145
intro 19146
dne 19147
intro 19148
intro 19149
gen 19150
mp 19128 19132 19151
gen 19152
mp 219 19122 19153
intro 19154
spec 9907 1 9908
spec 4508 5 19156
spec 10907 1 10908
mp 108 19158 1890
mp 187 19159 1890
mp 186 19157 19160
mp 204 19161 1890
mp 11993 11994 19162
intro 19163
dne 19164
intro 19165
intro 19166
gen 19167
gen 19168
mp 215 19155 19169
intro 19170
mp 192 17903 1890
spec 1619 1 1890
+ 633 5
= 19174 1
= 1 133
refl 135
law 19177
subst 19176 135 17 1890 19178
subst 9586 17 135 19179 9594
= 19174 128
+ 51 1892
+ 112 193
+ 127 6
= 1 19184
= 19184 1
+ 127 1994
= 19187 1
+ 51 7468
= 19189 304
refl 7448
law 19191
subst 19190 113 1892 19022 19192
spec 8677 1 8683
subst 19188 7448 19182 19193 19194
= 19184 128
refl 19183
law 19197
subst 19196 193 304 4740 19198
subst 19186 7447 19182 19195 19199
subst 19185 19183 19182 19200 19198
+ 2885 5
= 19202 1
= 2886 8676
spec 2007 112 2008
spec 19204 1 19205
subst 19203 7448 19182 19193 19206
= 19174 13
refl 737
law 19209
subst 19208 371 2879 5690 19210
subst 19175 2880 19182 19207 19211
subst 19175 19182 19183 19201 19212
subst 19181 193 5 17149 19213
subst 19175 135 17 19180 19214
mp 2875 19173 19215
intro 19216
mp 1621 1890 19217
intro 19218
gen 19219
mp 196 19172 19220
intro 19221
dne 19222
mp 2878 1890 19223
intro 19224
= 112 113
subst 19226 0 1 2987 7202
subst 2230 25 5 1890 19227
mp 37 1890 19228
intro 19229
dne 19230
mp 2878 1890 19231
intro 19232
mp 192 19225 19233
intro 19234
dne 19235
mp 2878 1890 19236
intro 19237
gen 19238
mp 107 1890 19239
intro 19240
dne 19241
intro 19242
intro 19243
gen 19244
gen 19245
mp 211 19171 19246
intro 19247
imp 186 89
= 8 168
imp 19250 89
all 19251
imp 19252 89
imp 19249 19253
all 19254
imp 206 19255
all 19256
imp 97 89
imp 19258 18234
all 19259
ind 206
mp 97 1890 1908
intro 19262
dne 19263
intro 19264
gen 19265
mp 19260 19261 19266
= 25 371
imp 19268 89
all 19269
imp 19270 89
spec 175 1 1890
spec 174 17 19272
spec 18833 1 1890
= 634 6
imp 19275 89
all 19276
imp 19277 89
imp 707 19278
spec 175 17 1890
spec 19279 1 19280
mp 121 19281 1890
subst 2894 193 5 17149 19282
mp 2878 1890 19283
intro 19284
mp 360 19274 19285
mp 352 19273 19286
subst 18287 193 5 17149 19287
mp 19271 1890 19288
intro 19289
gen 19290
mp 196 19172 19291
intro 19292
dne 19293
mp 19253 1890 19294
intro 19295
spec 97 6 1890
subst 18218 0 1 2987 19297
mp 19253 1890 19298
intro 19299
mp 192 19296 19300
intro 19301
dne 19302
intro 19303
gen 19304
intro 19305
gen 19306
mp 19257 19267 19307
mp 207 19248 19308
intro 19309
imp 19125 89
= 6 193
imp 19312 89
all 19313
imp 19314 89
imp 19311 19315
imp 198 19316
all 19317
= 0 193
imp 19319 89
all 19320
imp 19321 89
imp 1702 19322
ind 198
dne 4029
intro 19325
mp 19323 19324 19326
= 193 193
spec 19313 1 1890
refl 193
law 19330
mp 19328 19329 19331
intro 19332
intro 19333
intro 19334
gen 19335
mp 19318 19327 19336
mp 199 19310 19337
intro 19338
mp 186 19157 1890
spec 110 1 1890
spec 109 5 19341
subst 3782 5 1 1890 2975
mp 2871 19342 19343
mp 204 19340 19344
mp 11993 11994 19345
intro 19346
intro 19347
gen 19348
gen 19349
mp 190 19339 19350
intro 19351
nz 1
law 19353
= 19123 2076
+ 1 6
= 19356 4719
= 6 0
imp 19357 19358
+ 1 168
= 19360 13
= 168 5
imp 19361 19362
all 19363
spec 46 193 1890
spec 19364 0 19365
spec 19359 5 19366
= 19138 1
= 1 2078
refl 2076
law 19370
subst 19369 2076 5 2082 19371
subst 16443 5 2076 19372 1890
+ 17 1994
= 19374 1
+ 17 304
= 19376 2049
spec 14248 51 14249
spec 19377 1 19378
subst 19375 2005 16440 16450 19379
= 19138 25
subst 19381 193 304 4740 19143
subst 19368 15407 16440 19380 19382
subst 19368 16440 7 16458 19383
subst 19368 7 2076 19373 19384
mp 19355 19367 19385
mp 19125 19354 19386
mp 89 1890 19387
intro 19388
gen 19389
mp 179 1890 19390
intro 19391
dne 19392
intro 19393
gen 19394
mp 182 19352 19395
intro 19396
spec 18553 1 1890
+ 371 5
= 19399 193
= 1 135
refl 25
law 19402
subst 19401 25 5 1890 19403
subst 3782 5 25 19404 2975
= 19399 1
+ 51 42
s 25
s 135
= 1 19409
= 19409 1
+ 42 51
+ 1884 51
= 19413 1
+ 1 2034
spec 15408 17 15410
+ 1 2039
+ 5 2925
= 19418 8
refl 19417
law 19420
subst 19419 2039 2034 2924 19421
= 1885 14246
spec 22 17 13965
spec 19423 51 19424
subst 19414 19417 19415 19422 19425
subst 19414 19415 19407 19416 19426
s 42
= 1 19413
+ 42 0
s 19430
+ 1884 0
s 19432
= 19433 193
add0 42
law 19435
refl 19431
law 19437
subst 19434 19430 42 19436 19438
addS 42 0
law 19440
subst 19414 19431 19428 19439 19441
refl 19412
law 19443
subst 19429 19412 19428 19442 19444
= 19409 193
refl 19408
law 19447
subst 19446 25 42 1895 19448
subst 19411 19428 19412 19445 19449
subst 19411 19412 19407 19427 19450
subst 19410 19408 19407 19451 19448
+ 2879 5
= 19453 1
+ 51 135
= 19455 304
refl 2049
law 19457
subst 19456 25 42 1895 19458
spec 8700 1 8701
subst 19454 2049 19407 19459 19460
= 19399 13
refl 169
law 19463
subst 19462 168 2034 2942 19464
subst 19406 2048 19407 19461 19465
subst 19406 19407 19408 19452 19466
subst 19400 25 5 19405 19467
mp 170 19398 19468
intro 19469
mp 18555 1890 19470
intro 19471
gen 19472
mp 107 1890 19473
intro 19474
dne 19475
intro 19476
gen 19477
gen 19478
mp 176 19397 19479
intro 19480
spec 130 1 1890
+ 113 5
= 19483 18
= 7469 113
= 7468 112
imp 19485 19486
= 8090 8
= 8089 5
imp 19488 19489
all 19490
spec 40 113 1890
spec 19491 17 19492
spec 19487 5 19493
+ 7468 17
= 19495 1
+ 1 1884
+ 133 5
= 1 19498
= 19498 1
+ 7407 5
= 19501 1
+ 5 1892
spec 32 112 14264
+ 17 7468
= 19505 25
refl 14246
law 19507
subst 19506 113 1892 19022 19508
+ 7407 1
+ 17 128
= 19510 19511
spec 13923 112 13924
spec 19512 1 19513
subst 19502 14246 19503 19509 19514
subst 19502 19503 19497 19504 19515
= 19498 13
spec 5670 5 5671
refl 159
law 19519
subst 19517 135 1884 19518 19520
subst 19500 1885 19497 19516 19521
subst 19499 159 19497 19522 19520
+ 1892 5
+ 2865 17
= 19525 1
+ 1 135
+ 5 133
= 19528 8
refl 19527
law 19530
subst 19529 135 1884 19518 19531
= 2866 7451
spec 22 112 13965
spec 19533 5 19534
subst 19526 19527 19497 19532 19535
= 19495 42
refl 19483
law 19538
subst 19537 113 1892 19022 19539
subst 19496 19524 19497 19536 19540
subst 19496 19497 159 19523 19541
subst 19496 159 18 1890 19542
mp 19484 19494 19543
mp 114 19482 19544
intro 19545
mp 132 1890 19546
intro 19547
gen 19548
mp 162 1890 19549
intro 19550
dne 19551
intro 19552
gen 19553
gen 19554
gen 19555
mp 167 19481 19556
intro 19557
= 5578 146
imp 19559 89
all 19560
imp 19561 89
= 5590 1301
imp 19563 89
all 19564
imp 19565 89
+ 1182 1590
+ 1301 19567
= 19568 146
spec 19564 19567 1890
+ 5491 64
+ 5439 19571
= 19572 1030
= 1 13811
refl 547
law 19575
subst 19574 547 127 1890 19576
subst 2185 127 547 19577 12789
* 13811 5
+ 5491 19579
+ 5439 19580
* 13811 1
= 19581 19582
= 1 7468
refl 113
law 19585
subst 19584 113 17 1890 19586
subst 9586 17 113 19587 9594
= 19581 1
+ 1182 869
+ 6543 19590
+ 64 19591
* 547 113
* 13811 7468
= 1 19594
= 19594 1
+ 5 267
* 19597 1892
+ 17 584
* 19599 2865
= 19600 1
+ 64 1182
+ 6543 869
+ 19602 19603
+ 5134 5491
+ 909 9192
+ 19605 19606
= 19607 1
+ 1182 19603
+ 64 19609
+ 5491 19606
+ 5134 19611
= 19612 14635
+ 5491 13893
+ 909 5492
= 19614 19615
spec 16856 6543 16857
spec 19616 869 19617
refl 19610
law 19619
subst 19613 19609 19591 19618 19620
+ 19605 1
= 19622 19044
spec 14745 1182 14746
spec 19623 19603 19624
subst 19608 19610 19592 19621 19625
* 5 1892
* 267 1892
+ 19627 19628
* 17 2865
* 584 2865
+ 19630 19631
= 19632 1
+ 19602 19628
+ 19605 19631
= 19635 19622
= 19631 1
+ 1446 1301
+ 4791 5439
= 19639 1
+ 6543 1301
+ 909 5439
= 19642 13893
spec 14468 112 14469
refl 19641
law 19645
subst 19643 1301 869 19644 19646
+ 1 5439
= 19639 19648
refl 19638
law 19650
subst 19649 1446 6543 14470 19651
subst 19640 19641 19603 19647 19652
* 584 8
+ 4791 1775
= 19654 19655
* 591 8
+ 5163 2294
= 19657 19658
all 19659
spec 74 267 1890
spec 19660 1 19661
spec 19656 112 19662
subst 19637 19638 19603 19653 19663
refl 19634
law 19665
subst 19636 19628 19603 19664 19666
+ 1 19631
= 19632 19668
= 19630 1
+ 59 1182
+ 69 5491
= 19672 5493
refl 19671
law 19674
subst 19673 59 64 15950 19675
spec 14032 1 14033
spec 72 112 19677
subst 19670 19671 19602 19676 19678
refl 19629
law 19680
subst 19669 19627 19602 19679 19681
subst 19633 19634 19604 19667 19682
* 19599 1
+ 70 1775
= 19684 19685
* 135 1
+ 326 59
= 19687 19688
all 19689
spec 80 5 1890
spec 19690 267 19691
spec 19686 1892 19692
subst 19601 19629 19604 19683 19693
subst 19601 19604 19592 19626 19694
* 19597 113
* 19599 7468
= 19697 19684
refl 19696
law 19699
subst 19698 113 1892 19022 19700
* 1 7468
= 19594 19702
spec 14117 5 14118
refl 19593
law 19705
subst 19703 547 19597 19704 19706
subst 19596 19696 19598 19701 19707
subst 19596 19598 19592 19695 19708
subst 19595 19593 19592 19709 19706
+ 6543 1182
+ 64 19711
+ 869 19712
+ 909 5491
+ 5134 19714
+ 9192 19715
= 19716 1
+ 869 19711
+ 64 19718
+ 9192 19714
+ 5134 19720
= 19721 14635
= 19720 1
+ 869 1182
+ 6543 19724
+ 9192 5491
+ 909 19726
= 19727 13893
+ 9192 1
+ 1 9192
= 19729 19730
spec 15 869 1890
spec 19731 1182 19732
refl 19725
law 19734
subst 19728 19724 19590 19733 19735
+ 9192 13893
+ 909 19729
= 19737 19738
+ 10383 8
+ 10383 1
+ 5 19741
= 19740 19742
all 19743
spec 34 869 1890
spec 19744 6543 19745
spec 19739 1182 19746
subst 19723 19725 19591 19736 19747
refl 19719
law 19749
subst 19722 19718 19591 19748 19750
+ 9192 14635
+ 5134 19729
= 19752 19753
spec 19744 64 19745
spec 19754 19711 19755
subst 19717 19719 19592 19751 19756
* 547 1
+ 1182 19758
+ 869 19759
+ 9192 19580
= 19761 19729
= 19580 1
+ 64 6543
+ 1182 19764
+ 5134 909
+ 5491 19766
= 19767 1
+ 1182 6543
+ 64 19769
+ 5491 909
+ 5134 19771
= 19772 14635
spec 5494 6543 5495
refl 19770
law 19775
subst 19773 19769 19711 19774 19776
spec 19045 6543 19046
subst 19768 19770 19712 19777 19778
= 19580 5492
= 19579 1
* 19597 1
* 19599 5
= 19783 1
+ 59 1446
+ 69 4791
= 19786 1
+ 64 1446
+ 5134 4791
= 19789 14635
refl 19788
law 19791
subst 19790 1446 6543 14470 19792
= 19786 14474
refl 19785
law 19795
subst 19794 59 64 15950 19796
subst 19787 19788 19764 19793 19797
spec 19686 1 19692
subst 19784 19785 19764 19798 19799
= 19579 64
refl 19758
law 19802
subst 19801 547 19597 19704 19803
subst 19781 19782 19764 19800 19804
refl 19759
law 19806
subst 19780 19758 19764 19805 19807
subst 19763 19765 19712 19779 19808
refl 19760
law 19810
subst 19762 19759 19712 19809 19811
+ 1 19580
= 19581 19813
+ 1301 19759
refl 19815
law 19816
subst 19814 1301 869 19644 19817
subst 19589 19760 19713 19812 19818
subst 19589 19713 19592 19757 19819
subst 19589 19592 19593 19710 19820
subst 19583 113 17 19588 19821
subst 19573 547 127 19578 19822
mp 19569 19570 19823
intro 19824
mp 19566 1890 19825
intro 19826
gen 19827
mp 116 1890 19828
intro 19829
dne 19830
mp 19562 1890 19831
intro 19832
gen 19833
mp 131 1890 19834
intro 19835
dne 19836
intro 19837
intro 19838
gen 19839
gen 19840
gen 19841
gen 19842
mp 158 19558 19843
intro 19844
= 1949 133
imp 19846 89
all 19847
imp 19848 89
= 1958 1948
imp 19850 89
all 19851
imp 19852 89
+ 1948 8
= 19854 133
spec 19851 8 1890
+ 1304 18
= 19857 1892
+ 13811 1
= 19857 19859
= 19857 1
+ 5 7443
+ 1 19862
+ 547 113
+ 13811 7468
= 1 19865
= 19865 1
+ 19597 1892
+ 19599 2865
= 19869 1
+ 1 7443
+ 5 19871
spec 32 7443 14264
+ 267 1892
+ 5 19874
+ 584 2865
+ 17 19876
= 19877 25
= 19876 1
+ 1 1948
+ 5 1304
= 19881 8
spec 14117 112 14118
refl 19880
law 19884
subst 19882 1948 7443 19883 19885
+ 591 8
+ 5 2243
= 19887 19888
all 19889
spec 34 267 1890
spec 19890 1 19891
spec 7430 112 19892
subst 19879 19880 19871 19886 19893
refl 19875
law 19895
subst 19878 19874 19871 19894 19896
+ 19599 1
+ 17 1724
= 19898 19899
spec 13923 267 13924
spec 19900 1892 19901
subst 19870 19875 19872 19897 19902
subst 19870 19872 19863 19873 19903
+ 19597 113
+ 19599 7468
= 19906 19898
refl 19905
law 19908
subst 19907 113 1892 19022 19909
+ 1 7468
= 19865 19911
refl 19864
law 19913
subst 19912 547 19597 19704 19914
subst 19867 19905 19868 19910 19915
subst 19867 19868 19863 19904 19916
subst 19866 19864 19863 19917 19914
+ 7443 13
+ 127 584
+ 19920 13974
= 19921 1
+ 1 19597
+ 112 19923
+ 5 19599
+ 127 19925
= 19926 1
+ 112 19597
+ 1 19928
+ 127 19599
+ 5 19930
= 19931 8
+ 127 25
= 19933 19511
spec 8681 5 8682
spec 19934 267 19935
refl 19929
law 19937
subst 19932 19928 19862 19936 19938
spec 7452 19597 14407
subst 19927 19929 19863 19939 19940
+ 267 13
+ 112 19942
+ 584 13974
+ 127 19944
= 19945 128
= 19944 1
+ 1 547
+ 5 13811
= 19949 8
refl 19948
law 19951
subst 19950 547 19597 19704 19952
spec 7430 5 19892
subst 19947 19948 19923 19953 19954
refl 19943
law 19956
subst 19946 19942 19923 19955 19957
+ 19920 1
+ 127 1724
= 19959 19960
+ 547 1
= 19962 8678
all 19963
spec 23 112 1890
spec 19964 267 19965
spec 19961 13 19966
subst 19922 19943 19924 19958 19967
subst 19922 19924 19863 19941 19968
+ 7443 8
+ 19920 18
= 19971 19959
refl 19970
law 19973
subst 19972 8 13 14206 19974
+ 1 18
= 19857 19976
refl 19854
law 19978
subst 19977 1948 7443 19883 19979
subst 19861 19970 19919 19975 19980
subst 19861 19919 19863 19969 19981
subst 19861 19863 19864 19918 19982
subst 19860 113 17 19588 19983
subst 19858 547 127 19578 19984
mp 19855 19856 19985
intro 19986
mp 19853 1890 19987
intro 19988
gen 19989
mp 116 1890 19990
intro 19991
dne 19992
mp 19849 1890 19993
intro 19994
gen 19995
mp 131 1890 19996
intro 19997
dne 19998
intro 19999
intro 20000
gen 20001
gen 20002
gen 20003
gen 20004
mp 145 19845 20005
intro 20006
= 7450 17
spec 3519 8 1890
+ 267 18
= 20010 1
= 20010 13
= 1 8089
subst 20013 7468 112 1890 11575
subst 2526 112 7468 20014 2528
+ 1 2865
+ 8089 5
= 1 20017
= 20017 1
+ 11754 5
= 20020 1
+ 5 5669
spec 32 127 14264
+ 17 547
= 20024 25
spec 7419 1 7420
refl 7451
law 20027
subst 20025 128 5669 20026 20028
+ 11754 1
+ 17 1506
= 20030 20031
spec 13923 127 13924
spec 20032 1 20033
subst 20021 7451 20022 20029 20034
subst 20021 20022 20016 20023 20035
= 20017 13
spec 7419 5 7420
refl 7469
law 20039
subst 20037 7468 2865 20038 20040
subst 20019 2866 20016 20036 20041
subst 20018 7469 20016 20042 20040
+ 127 13
+ 267 13974
= 20045 1
+ 5 8089
= 20047 8
refl 19911
law 20049
subst 20048 7468 2865 20038 20050
spec 7431 1 7432
spec 8680 5 20052
subst 20046 19911 20016 20051 20053
= 20010 1506
refl 7450
law 20056
subst 20055 8 13 14206 20057
subst 20011 20044 20016 20054 20058
subst 20011 20016 7469 20043 20059
subst 20012 7468 112 20015 20060
subst 20011 113 17 19588 20061
mp 20008 20009 20062
intro 20063
mp 3521 1890 20064
intro 20065
gen 20066
mp 116 1890 20067
intro 20068
dne 20069
mp 1491 1890 20070
intro 20071
gen 20072
mp 116 1890 20073
intro 20074
dne 20075
intro 20076
intro 20077
gen 20078
gen 20079
gen 20080
mp 126 20007 20081
intro 20082
= 2076 1
spec 106 0 1890
= 2078 1
subst 20086 5 1 1890 2082
mp 20084 20085 20087
intro 20088
intro 20089
gen 20090
gen 20091
mp 111 20083 20092
intro 20093
= 4714 193
spec 100 51 1890
= 1 6
subst 20097 193 304 4740 19331
subst 4718 304 193 20098 4716
mp 20095 20096 20099
intro 20100
gen 20101
mp 103 20094 20102
intro 20103
spec 95 1 1890
spec 3 1 1890
mp 3 20105 20106
intro 20107
gen 20108
mp 98 20104 20109
intro 20110
= 4719 1
spec 90 0 1890
mp 20112 20113 4723
intro 20114
gen 20115
mp 93 20111 20116
intro 20117
* 69 193
* 17 221
= 20119 20120
imp 84 20121
all 20122
* 59 0
* 1 0
* 5 20125
= 20124 20126
ind 84
* 69 0
= 20129 1
* 5 0
= 7794 70
= 1 20131
mul0 1
law 20134
refl 20125
law 20136
subst 20133 20125 0 20135 20137
refl 20131
law 20139
subst 20132 0 20125 20138 20140
= 1 7794
mul0 5
law 20143
subst 20142 20131 0 20144 20140
subst 1902 20131 20126 20141 20145
mul0 59
law 20147
subst 20130 0 20126 20146 20148
mp 20127 20128 20149
* 421 6
= 20151 1
+ 82 69
* 421 5
+ 20154 421
= 20155 1
+ 83 69
+ 17071 421
= 20158 1
+ 59 5
* 17 20160
+ 69 17
* 112 20162
= 20163 326
= 1 18919
mulS 5 1
law 20166
refl 221
law 20168
subst 20165 221 20160 20167 20169
refl 20161
law 20171
subst 20164 20160 221 20170 20172
= 1 20163
+ 69 1
* 112 20175
+ 17071 326
= 20176 20177
spec 14811 59 14812
spec 20178 5 20179
subst 20174 20161 20157 20180 20172
subst 20159 20161 20120 20173 20181
= 20155 16246
refl 20153
law 20184
subst 20183 82 83 1890 20185
subst 20156 20157 20120 20182 20186
mulS 69 1
law 20188
subst 20152 20153 20120 20187 20189
intro 20190
gen 20191
mp 20123 20150 20192
gen 20193
gen 20194
mp 87 20118 20195
intro 20196
* 8666 5
= 20198 1
* 1 18
* 5 8666
= 20201 1
+ 1541 64
+ 1182 5134
= 20204 1
+ 70 64
+ 148 5134
= 20207 7757
spec 66 1 1890
spec 65 5 20209
refl 20206
law 20211
subst 20208 64 59 20210 20212
= 20204 18998
spec 65 17 20209
refl 20203
law 20216
subst 20214 1541 70 20215 20217
subst 20205 20206 77 20213 20218
* 5 113
+ 1182 59
= 20220 20221
spec 73 17 9020
spec 20222 5 20223
subst 20202 20203 77 20219 20224
* 8666 1
* 1 8666
= 20226 20227
spec 66 18 1890
spec 20228 1 20229
subst 20199 20200 77 20225 20230
gen 20231
gen 20232
gen 20233
mp 81 20197 20234
intro 20235
* 17 19123
+ 69 220
= 20237 20238
imp 72 20239
all 20240
* 5 4719
+ 59 20131
= 20242 20243
ind 72
* 17 2076
= 20246 1
= 69 1
+ 59 0
+ 69 0
= 20250 20175
refl 20249
law 20252
subst 20251 0 20131 20145 20253
= 1 20250
add0 59
law 20256
subst 20255 20249 59 20257 20253
subst 20248 20249 20243 20254 20258
= 20246 70
refl 20242
law 20261
subst 20260 4719 1 4723 20262
subst 20247 59 20243 20259 20263
mp 20244 20245 20264
* 112 19138
= 20266 1
* 17 9
* 112 19136
= 20269 1
+ 68 17
* 112 18
+ 20272 112
= 20273 1
+ 71 17
+ 421 148
+ 20276 112
= 20277 1
+ 70 17
+ 69 20279
+ 148 112
+ 421 20281
= 20282 9070
mulS 17 1
law 20284
subst 18839 220 20279 20285 18841
refl 20280
law 20287
subst 20283 20279 220 20286 20288
+ 20276 1
+ 421 7757
= 20290 20291
+ 6538 5
+ 20293 1
+ 6538 8
= 20294 20295
all 20296
spec 23 69 1890
spec 20297 70 20298
spec 20292 17 20299
subst 20278 20280 20238 20289 20300
= 20273 1892
refl 20271
law 20303
subst 20302 68 71 1890 20304
subst 20274 20275 20238 20301 20305
mulS 17 8
law 20307
subst 20270 20271 20238 20306 20308
= 20266 326
refl 20237
law 20311
subst 20310 19123 9 19141 20312
subst 20267 20268 20238 20309 20313
intro 20314
gen 20315
mp 20241 20265 20316
gen 20317
gen 20318
mp 75 20236 20319
intro 20320
= 221 17925
imp 65 20322
all 20323
= 20125 48
ind 65
= 20131 1
* 0 5
= 1 20328
spec 49 1 1890
refl 48
law 20331
subst 20329 48 0 20330 20332
subst 20327 0 48 20333 20135
mp 20325 20326 20334
= 18919 1
= 20162 1
+ 64 5
* 6 17
= 1 20339
spec 62 1 1890
spec 61 5 20341
refl 17925
law 20343
subst 20340 17925 20338 20342 20344
= 20162 42
refl 20160
law 20347
subst 20346 59 64 1890 20348
subst 20337 20338 17925 20345 20349
subst 20336 20160 17925 20350 20167
intro 20351
gen 20352
mp 20324 20335 20353
gen 20354
mp 67 20321 20355
intro 20356
* 6 193
+ 221 193
= 20358 20359
imp 61 20360
all 20361
+ 20125 0
= 18044 20363
ind 61
= 18048 1
+ 20131 0
= 1 20367
add0 20125
law 20369
refl 20363
law 20371
subst 20368 20363 20125 20370 20372
subst 1902 20125 20363 20373 20138
subst 20366 0 20363 20374 18052
mp 20364 20365 20375
* 168 6
= 20377 1
+ 16670 168
= 20379 1
+ 60 6
+ 69 5
+ 20382 168
= 20383 1
+ 60 5
s 20385
+ 20382 17
s 20387
= 20388 1
+ 20160 1
s 20390
+ 20162 5
s 20392
= 20393 1
+ 20160 193
+ 20162 6
= 20396 19356
refl 20395
law 20398
subst 20397 20160 221 20170 20399
= 1 20396
addS 20160 1
law 20402
subst 20401 20395 20391 20403 20399
subst 20394 20395 20359 20400 20404
= 20388 193
+ 20382 1
+ 20175 5
= 20407 20408
+ 517 1
+ 9070 5
= 20410 20411
all 20412
spec 29 59 1890
spec 20413 1 20414
spec 20409 5 20415
refl 20386
law 20417
subst 20406 20385 20390 20416 20418
subst 20389 20391 20359 20405 20419
addS 60 5
law 20421
subst 20384 20386 20359 20420 20422
= 20379 19360
subst 20424 58 60 1890 18172
subst 20380 20381 20359 20423 20425
mulS 6 1
law 20427
subst 20378 18170 20359 20426 20428
intro 20429
gen 20430
mp 20362 20376 20431
gen 20432
mp 63 20357 20433
intro 20434
* 51 193
= 20436 193
imp 56 20437
all 20438
* 51 0
= 20440 0
ind 56
mul0 51
law 20443
mp 20441 20442 20444
* 51 6
= 20446 1
+ 55 51
+ 233 51
= 20449 1
+ 55 0
s 20451
+ 233 0
s 20453
= 20454 1
subst 4733 55 1 1890 4735
= 20454 193
add0 55
law 20458
refl 20452
law 20460
subst 20457 20451 55 20459 20461
subst 20455 4704 193 20456 20462
addS 55 0
law 20464
subst 20450 20452 193 20463 20465
mulS 51 1
law 20467
subst 20447 20448 193 20466 20468
intro 20469
gen 20470
mp 20439 20445 20471
mp 57 20435 20472
intro 20473
= 9001 1
+ 20125 1
+ 20131 5
= 20477 1
= 20477 13
refl 20476
law 20480
subst 20479 20125 0 20135 20481
subst 20478 2 1 20106 20482
mulS 1 0
law 20484
subst 20475 20476 1 20483 20485
gen 20486
mp 54 20474 20487
intro 20488
* 0 193
= 20490 0
imp 49 20491
all 20492
* 0 0
= 20494 0
ind 49
mul0 0
law 20497
mp 20495 20496 20498
* 0 6
= 20500 1
+ 48 0
+ 20328 0
= 20503 1
add0 48
law 20505
subst 20504 48 0 1890 20506
mulS 0 1
law 20508
subst 20501 20502 0 20507 20509
intro 20510
gen 20511
mp 20493 20499 20512
mp 50 20489 20513
intro 20514
= 113 25
imp 20516 3105
= 128 8
imp 20518 18852
all 20519
spec 40 17 1890
spec 20520 5 20521
spec 20517 1 20522
= 135 1
= 1884 1
spec 14 5 4715
subst 20525 13 8 20526 1890
subst 20524 42 8 20527 1895
mp 36 20523 20528
intro 20529
gen 20530
gen 20531
gen 20532
mp 47 20515 20533
intro 20534
+ 17 193
= 20536 19123
imp 20537 37
imp 38 20538
all 20539
= 2076 4719
imp 20541 104
ind 38
subst 20086 4719 1 4723 1890
subst 2970 2076 1 20544 19372
intro 20545
mp 20542 20543 20546
= 19408 9
inj 25 8
law 20549
+ 112 6
= 20551 1
subst 20552 19123 9 19141 1890
= 1 20551
addS 17 1
law 20555
refl 20536
law 20557
subst 20554 20536 19408 20556 20558
subst 19411 20536 9 20553 20559
mp 20548 20550 20560
mp 36 1890 20561
intro 20562
intro 20563
gen 20564
mp 20540 20547 20565
gen 20566
gen 20567
mp 41 20535 20568
intro 20569
+ 112 18
= 20571 1
+ 8666 5
= 20573 1
+ 13974 1
+ 8578 1
= 20576 14662
spec 13923 17 13924
spec 20577 1 20578
= 20573 13
spec 1893 5 1894
refl 19
law 20582
subst 20580 18 13974 20581 20583
subst 20574 20575 31 20579 20584
= 1 20573
= 8923 14661
spec 7471 5 7472
spec 20587 1 20588
subst 20586 19 20 20589 20583
subst 20572 19 31 20585 20590
gen 20591
gen 20592
gen 20593
mp 35 20570 20594
intro 20595
+ 17 13
+ 135 17
= 1 20598
spec 7471 1 7472
spec 13922 5 20600
refl 26
law 20602
subst 20599 26 20597 20601 20603
= 20571 113
refl 20
law 20606
subst 20605 8 13 14206 20607
subst 20572 20597 26 20604 20608
subst 20574 20 26 20609 20589
gen 20610
gen 20611
gen 20612
mp 30 20596 20613
intro 20614
+ 18 193
+ 17 19123
= 20616 20617
imp 21 20618
all 20619
+ 8 0
+ 5 4719
= 20621 20622
ind 21
+ 18 0
= 20625 1
= 18 25
= 1 2076
refl 4719
law 20629
subst 20628 4719 1 4723 20630
refl 8
law 20632
subst 20627 1 4719 20631 20633
add0 8
law 20635
subst 20626 8 20622 20634 20636
mp 20623 20624 20637
+ 8666 6
= 20639 1
s 19
s 20573
= 20642 1
s 20
s 20571
= 20645 1
+ 17 9
+ 112 19136
= 20648 113
refl 20647
law 20650
subst 20649 9 19123 19144 20651
= 1 20648
addS 17 8
law 20654
subst 20653 20647 20644 20655 20651
subst 20646 20647 20617 20652 20656
= 20642 193
refl 20641
law 20659
subst 20658 19 20 1890 20660
subst 20643 20644 20617 20657 20661
addS 18 1
law 20663
subst 20640 20641 20617 20662 20664
intro 20665
gen 20666
mp 20620 20638 20667
gen 20668
gen 20669
mp 24 20615 20670
intro 20671
= 19123 16435
imp 14 20673
all 20674
= 4719 2
ind 14
+ 0 5
= 1 20678
refl 2
law 20680
subst 20679 2 1 20106 20681
subst 20084 1 2 20682 4723
mp 20676 20677 20683
s 13
= 1 16438
spec 11 1 1890
spec 10 5 20687
subst 20686 16435 20685 20688 16464
= 19136 193
refl 9
law 20691
subst 20690 8 13 1890 20692
subst 19137 20685 16435 20689 20693
subst 19368 9 16435 20694 19141
intro 20695
gen 20696
mp 20675 20684 20697
gen 20698
mp 16 20672 20699
intro 20700
+ 6 193
s 19123
= 20702 20703
imp 10 20704
all 20705
+ 193 0
= 20707 4720
ind 10
+ 6 0
= 20710 1
subst 19312 1 4719 20631 19331
add0 193
law 20713
subst 20711 193 4720 20712 20714
mp 20708 20709 20715
+ 168 6
= 20717 1
s 7
s 16441
= 20720 1
s 9
s 19136
= 20723 193
refl 20722
law 20725
subst 20724 9 19123 19144 20726
= 20720 193
refl 20719
law 20729
subst 20728 7 9 1890 20730
subst 20721 20722 20703 20727 20731
addS 6 1
law 20733
subst 20718 20719 20703 20732 20734
intro 20735
gen 20736
mp 20706 20716 20737
gen 20738
mp 12 20701 20739
intro 20740
+ 0 193
= 20742 193
imp 3 20743
all 20744
+ 0 0
= 20746 0
ind 3
add0 0
law 20749
mp 20747 20748 20750
+ 0 6
= 20752 1
s 2
s 20678
= 20755 193
refl 20754
law 20757
subst 20756 2 1 1890 20758
addS 0 1
law 20760
subst 20753 20754 193 20759 20761
intro 20762
gen 20763
mp 20745 20751 20764
mp 4 20741 20765"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 3
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 4 result11
    (link Peanis.Theory.pa target part11.rest 3 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((n2 + n0) + n3) = n1) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∀ n2 : Nat, ((∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → False))))))) → (∃ n3 : Nat, (((n2 + n0) + n3) = n1)))))))) :=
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
