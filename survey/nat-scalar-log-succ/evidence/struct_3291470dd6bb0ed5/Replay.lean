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
v n6
+ 27 3
= 28 1
imp 29 7
all 30
imp 31 7
= 13 0
imp 32 33
v n4
= 35 0
imp 36 33
= 4 27
imp 38 7
all 39
imp 40 7
+ 1 3
v n5
= 42 43
imp 44 7
all 45
imp 46 7
* 1 11
s 48
= 4 49
imp 50 7
all 51
imp 52 7
* 3 49
+ 54 1
= 5 55
imp 56 7
all 57
imp 58 7
imp 59 7
imp 53 60
imp 61 7
s 5
+ 63 3
v n9
= 64 65
imp 66 7
all 67
imp 68 7
s 11
+ 70 3
* 63 13
s 72
= 71 73
imp 74 7
all 75
imp 76 7
* 3 73
+ 78 11
= 35 79
imp 80 7
all 81
imp 82 7
imp 83 7
imp 77 84
imp 85 7
v n11
* 11 87
s 88
+ 89 3
s 63
* 91 13
s 92
= 90 93
imp 94 7
all 95
imp 96 7
* 3 93
+ 98 88
= 35 99
imp 100 7
all 101
imp 102 7
imp 103 7
imp 97 104
imp 105 7
imp 86 106
imp 69 107
all 108
all 109
s 13
+ 111 3
v n7
s 113
* 114 11
s 115
= 112 116
imp 117 7
all 118
imp 119 7
* 3 116
+ 121 13
= 5 122
imp 123 7
all 124
imp 125 7
imp 126 7
imp 120 127
imp 128 7
imp 129 7
imp 110 130
imp 131 7
imp 132 7
imp 62 133
imp 134 7
imp 135 7
all 136
imp 137 7
imp 138 7
all 139
imp 140 7
+ 11 3
= 142 27
imp 143 7
all 144
imp 145 7
s 27
+ 147 3
* 11 113
= 148 149
imp 150 7
all 151
imp 152 7
imp 153 7
imp 146 154
imp 155 7
imp 156 7
imp 141 157
imp 158 7
imp 159 7
all 160
imp 161 7
imp 47 162
imp 41 163
imp 164 7
imp 37 165
imp 166 7
imp 167 7
imp 34 168
imp 169 7
+ 113 3
= 171 1
imp 172 7
all 173
imp 174 7
imp 175 33
+ 43 1
= 177 0
imp 178 33
v n12
* 11 180
s 181
+ 182 3
= 183 93
imp 184 7
all 185
imp 186 7
+ 98 181
= 35 188
imp 189 7
all 190
imp 191 7
imp 192 7
imp 187 193
imp 194 7
imp 86 195
imp 69 196
all 197
all 198
imp 199 130
imp 200 7
imp 201 7
imp 62 202
imp 203 7
imp 204 7
all 205
imp 206 7
imp 207 7
all 208
imp 209 7
* 3 11
+ 27 1
= 211 212
imp 213 7
imp 210 214
imp 215 7
imp 216 7
all 217
imp 218 7
= 4 113
imp 220 7
all 221
imp 222 7
imp 178 7
* 113 3
= 225 11
imp 226 7
all 227
imp 228 7
imp 229 7
imp 224 230
imp 223 231
imp 232 7
imp 219 233
imp 234 7
imp 235 7
imp 179 236
imp 237 7
imp 238 7
imp 176 239
imp 240 7
imp 241 7
all 242
imp 243 7
+ 35 3
= 245 13
imp 246 7
all 247
imp 248 7
= 11 5
imp 249 250
+ 13 3
= 252 35
imp 253 7
all 254
imp 255 7
= 11 13
imp 256 257
imp 258 7
imp 251 259
imp 260 7
= 3 0
imp 32 262
+ 35 1
= 264 0
imp 265 262
= 42 177
imp 267 7
all 268
imp 269 7
= 64 27
imp 271 7
all 272
imp 273 7
imp 274 107
all 275
all 276
s 35
* 278 11
s 279
= 112 280
imp 281 7
all 282
imp 283 7
* 3 280
+ 285 13
= 5 286
imp 287 7
all 288
imp 289 7
imp 290 7
imp 284 291
imp 292 7
imp 293 7
imp 277 294
imp 295 7
imp 296 7
imp 62 297
imp 298 7
imp 299 7
all 300
imp 301 7
imp 302 7
all 303
imp 304 7
= 142 212
imp 306 7
all 307
imp 308 7
s 212
+ 310 3
= 311 149
imp 312 7
all 313
imp 314 7
imp 315 7
imp 309 316
imp 317 7
imp 318 7
imp 305 319
imp 320 7
imp 321 7
all 322
imp 323 7
imp 270 324
imp 41 325
imp 326 7
imp 266 327
imp 328 7
imp 329 7
imp 263 330
imp 331 7
= 11 3
imp 332 333
imp 261 334
imp 244 335
imp 170 336
all 337
all 338
all 339
all 340
imp 26 341
all 342
all 343"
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
= 55 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
s 51
+ 236 1
* 51 5
s 238
= 237 239
imp 240 89
all 241
imp 242 89
* 1 239
+ 244 51
= 17 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
= 174 0
imp 253 89
all 254
imp 255 89
* 173 117
s 257
= 7 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 5
= 132 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
v n5
* 5 272
s 273
+ 274 1
s 173
* 276 117
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 132 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 271 291
imp 256 292
all 293
all 294
imp 252 89
imp 295 296
imp 297 89
imp 298 89
imp 252 299
imp 300 89
imp 301 89
all 302
imp 303 89
imp 304 89
all 305
imp 306 89
all 307
+ 51 1
= 309 6
imp 310 89
all 311
imp 312 89
all 313
= 309 17
imp 315 89
all 316
imp 317 89
= 309 5
imp 319 89
all 320
imp 321 89
= 309 69
imp 323 89
all 324
imp 325 89
imp 322 326
imp 318 327
all 328
all 329
* 117 1
= 331 17
imp 332 89
all 333
imp 334 89
= 331 69
imp 336 89
all 337
imp 338 89
imp 335 339
all 340
all 341
all 342
imp 178 113
all 344
all 345
= 25 69
imp 347 89
all 348
imp 349 89
imp 322 350
all 351
all 352
= 8 117
imp 354 89
all 355
imp 356 89
= 59 17
imp 358 89
all 359
imp 360 89
imp 357 361
imp 322 362
all 363
imp 126 89
imp 364 365
imp 366 89
imp 367 89
imp 322 368
imp 369 89
imp 370 89
all 371
imp 372 89
all 373
all 374
s 117
= 7 376
imp 377 89
all 378
imp 379 89
* 376 1
+ 381 5
= 382 17
imp 383 89
all 384
imp 385 89
imp 386 89
imp 380 387
imp 388 89
imp 389 89
all 390
imp 391 89
all 392
all 393
* 258 1
+ 395 5
= 396 132
imp 397 89
all 398
imp 399 89
imp 400 89
imp 262 401
imp 402 89
imp 403 271
all 404
all 405
all 406
all 407
imp 271 89
all 409
imp 410 89
all 411
all 412
all 413
imp 322 202
all 415
* 5 5
* 5 417
s 418
= 58 419
imp 420 89
all 421
imp 422 89
imp 322 423
all 424
* 117 17
* 426 59
* 153 70
= 427 428
all 429
all 430
all 431
all 432
= 309 132
imp 434 89
all 435
imp 436 89
= 8 132
imp 438 89
all 439
imp 440 89
= 59 272
imp 442 89
all 443
imp 444 89
imp 441 445
imp 322 446
all 447
= 25 117
imp 449 89
all 450
imp 451 89
= 7 17
imp 453 89
all 454
imp 455 89
* 173 272
s 457
* 458 5
* 376 272
s 460
* 461 1
s 462
= 459 463
imp 464 89
all 465
imp 466 89
imp 467 89
all 468
imp 469 89
imp 456 470
imp 452 471
imp 448 472
imp 437 473
all 474
all 475
all 476
all 477
s 70
* 5 479
+ 480 1
* 17 481
s 482
s 69
* 484 479
= 483 485
all 486
all 487
all 488
= 59 117
imp 490 89
all 491
imp 492 89
imp 209 493
imp 322 494
all 495
= 7 117
imp 497 89
all 498
imp 499 89
* 6 132
s 501
* 502 1
* 376 132
s 504
* 505 17
s 506
= 503 507
imp 508 89
all 509
imp 510 89
imp 500 511
all 512
imp 513 89
all 514
imp 515 89
imp 496 516
imp 318 517
all 518
all 519
s 381
+ 426 5
* 521 522
+ 17 523
* 1 522
+ 525 17
* 526 376
+ 527 5
= 524 528
all 529
all 530
all 531
all 532
= 174 505
imp 534 89
all 535
imp 536 89
* 1 505
+ 538 17
= 272 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
* 505 1
= 547 5
imp 548 89
all 549
imp 550 89
+ 272 5
= 552 539
imp 553 89
all 554
imp 555 89
imp 556 89
imp 537 557
imp 558 89
imp 551 559
imp 546 560
all 561
all 562
all 563
all 564
all 565
= 309 117
imp 567 89
all 568
imp 569 89
= 59 132
imp 571 89
all 572
imp 573 89
imp 357 574
imp 322 575
all 576
= 5 539
imp 578 89
all 579
imp 580 89
imp 581 89
imp 537 582
imp 583 89
= 174 272
imp 585 89
all 586
imp 587 89
v n6
* 173 589
s 590
= 7 591
imp 592 89
all 593
imp 594 89
v n7
* 1 591
+ 597 5
= 596 598
imp 599 89
all 600
imp 601 89
imp 602 89
imp 595 603
imp 604 89
= 117 598
imp 606 89
all 607
imp 608 89
imp 609 89
imp 595 610
imp 611 89
imp 605 612
imp 588 613
all 614
all 615
imp 616 89
imp 584 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 357 622
imp 577 623
imp 570 624
all 625
all 626
all 627
all 628
imp 271 441
all 630
all 631
all 632
all 633
imp 205 456
all 635
all 636
s 132
+ 638 1
s 272
= 639 640
imp 641 89
all 642
imp 643 89
* 638 5
+ 645 117
= 646 272
* 638 1
+ 648 17
= 649 272
imp 650 209
imp 647 651
imp 644 652
all 653
all 654
all 655
all 656
all 657
all 658
= 174 376
imp 660 89
all 661
imp 662 89
+ 381 17
= 664 132
imp 665 89
all 666
imp 667 89
imp 668 89
imp 663 669
imp 670 89
= 382 132
imp 672 89
all 673
imp 674 89
imp 675 89
imp 380 676
imp 677 89
imp 678 109
imp 671 679
all 680
all 681
all 682
all 683
imp 271 403
all 685
all 686
all 687
all 688
= 7 505
imp 690 89
all 691
imp 692 89
+ 538 5
= 272 694
imp 695 89
all 696
imp 697 89
imp 698 89
imp 693 699
imp 700 89
imp 701 109
imp 546 702
all 703
all 704
all 705
all 706
all 707
= 133 5
imp 709 89
all 710
imp 711 89
* 173 132
s 713
= 7 714
imp 715 89
all 716
imp 717 89
* 1 714
+ 719 5
= 117 720
imp 721 89
all 722
imp 723 89
imp 724 89
imp 718 725
imp 726 89
imp 605 727
imp 588 728
all 729
all 730
imp 731 89
all 732
imp 733 89
imp 712 734
imp 364 735
imp 322 736
all 737
all 738
all 739
all 740
+ 376 1
s 645
= 742 743
imp 744 89
all 745
imp 746 89
* 1 743
+ 748 117
= 17 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 747 754
imp 755 89
= 174 589
imp 757 89
all 758
imp 759 89
* 173 596
s 761
= 7 762
imp 763 89
all 764
imp 765 89
v n8
* 1 762
+ 768 5
= 767 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 766 774
imp 775 89
imp 776 271
imp 760 777
all 778
all 779
imp 780 89
imp 756 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
all 789
all 790
all 791
all 792
* 173 767
s 794
= 7 795
imp 796 89
all 797
imp 798 89
v n9
* 1 795
+ 801 5
= 800 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 799 807
imp 808 89
imp 809 605
imp 588 810
all 811
all 812
= 174 117
imp 814 89
all 815
imp 816 89
= 272 720
imp 818 89
all 819
imp 820 89
imp 821 89
imp 718 822
imp 823 89
imp 824 605
imp 817 825
imp 813 826
all 827
all 828
all 829
all 830
all 831
all 832
all 833
* 5 596
s 835
+ 836 1
= 837 278
imp 838 89
all 839
imp 840 89
+ 283 835
= 132 842
imp 843 89
all 844
imp 845 89
imp 846 89
imp 841 847
imp 848 89
imp 271 849
imp 760 850
all 851
all 852
imp 756 89
imp 853 854
imp 855 89
imp 856 89
imp 252 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
s 589
= 174 866
imp 867 89
all 868
imp 869 89
imp 870 850
all 871
all 872
* 117 272
s 874
+ 875 1
s 638
* 877 5
s 878
= 876 879
imp 880 89
all 881
imp 882 89
* 1 879
+ 884 874
= 17 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
imp 892 89
imp 873 893
imp 894 89
imp 895 89
imp 252 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 865 904
all 905
all 906
all 907
imp 865 89
all 909
imp 910 89
all 911
all 912
= 70 5
imp 914 89
all 915
imp 916 89
= 331 5
imp 918 89
all 919
imp 920 89
imp 917 921
imp 335 922
all 923
all 924
all 925
* 5 589
s 927
+ 928 1
= 929 278
imp 930 89
all 931
imp 932 89
+ 283 927
= 132 934
imp 935 89
all 936
imp 937 89
imp 938 89
imp 933 939
imp 940 89
imp 271 941
imp 256 942
all 943
all 944
= 742 239
imp 946 89
all 947
imp 948 89
+ 244 117
= 17 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 949 955
imp 956 89
imp 957 89
imp 945 958
imp 959 89
imp 960 89
imp 252 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
= 1 51
imp 969 970
all 971
all 972
= 742 879
imp 974 89
all 975
imp 976 89
+ 884 117
= 17 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 985 89
imp 873 986
imp 987 89
imp 988 89
imp 252 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
= 174 596
imp 998 89
all 999
imp 1000 89
* 5 767
s 1002
+ 1003 1
= 1004 278
imp 1005 89
all 1006
imp 1007 89
+ 283 1002
= 132 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1008 1014
imp 1015 89
imp 271 1016
imp 1001 1017
all 1018
all 1019
* 640 5
s 1021
= 742 1022
imp 1023 89
all 1024
imp 1025 89
* 1 1022
+ 1027 117
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1026 1033
imp 1034 89
imp 1035 89
imp 1020 1036
imp 1037 89
imp 1038 89
imp 252 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
* 1 117
= 5 1048
imp 1049 89
imp 1047 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 997 1055
all 1056
all 1057
all 1058
= 639 1022
imp 1060 89
all 1061
imp 1062 89
+ 1027 132
= 17 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1063 1069
imp 1070 89
imp 1071 89
imp 1020 1072
imp 1073 89
imp 1074 89
imp 252 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1047 109
imp 1083 1084
all 1085
all 1086
all 1087
all 1088
* 5 800
s 1090
+ 1091 1
= 1092 278
imp 1093 89
all 1094
imp 1095 89
+ 283 1090
= 132 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1096 1102
imp 1103 89
imp 271 1104
imp 760 1105
all 1106
all 1107
imp 1108 854
imp 1109 89
imp 1110 89
imp 252 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
+ 767 589
= 174 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 1105
all 1125
all 1126
* 272 117
s 1128
+ 1129 1
+ 589 132
s 1131
* 1132 5
s 1133
= 1130 1134
imp 1135 89
all 1136
imp 1137 89
* 1 1134
+ 1139 1128
= 17 1140
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
imp 1138 1145
imp 1146 89
imp 1147 89
imp 1127 1148
imp 1149 89
imp 1150 89
imp 252 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1119 1159
all 1160
all 1161
imp 865 1162
all 1163
all 1164
all 1165
= 174 767
imp 1167 89
all 1168
imp 1169 89
imp 1170 1105
all 1171
all 1172
* 866 5
s 1174
= 639 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 132
= 17 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1188 89
imp 1173 1189
imp 1190 89
imp 1191 89
imp 252 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1001 1105
all 1201
all 1202
imp 1203 1036
imp 1204 89
imp 1205 89
imp 252 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 917
imp 1200 1215
imp 137 1216
all 1217
all 1218
all 1219
all 1220
all 1221
= 17 0
imp 1223 89
* 426 1
= 1225 153
imp 1226 89
all 1227
imp 1228 89
imp 1229 917
imp 1224 1230
all 1231
all 1232
all 1233
= 237 272
imp 1235 89
all 1236
imp 1237 89
v n10
* 5 1239
s 1240
+ 1241 1
= 1242 278
imp 1243 89
all 1244
imp 1245 89
+ 283 1240
= 132 1247
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
imp 1246 1252
imp 1253 89
imp 271 1254
imp 1001 1255
all 1256
all 1257
imp 1258 1036
imp 1259 89
imp 1260 89
imp 252 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
= 64 117
imp 1269 1270
all 1271
* 272 1
= 1273 5
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
= 174 800
imp 1279 89
all 1280
imp 1281 89
imp 1282 1255
all 1283
all 1284
s 596
* 1286 5
s 1287
= 742 1288
imp 1289 89
all 1290
imp 1291 89
* 1 1288
+ 1293 117
= 17 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1292 1299
imp 1300 89
imp 1301 89
imp 1285 1302
imp 1303 89
imp 1304 89
imp 252 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1313 574
all 1314
= 133 17
imp 1316 89
all 1317
imp 1318 89
imp 1315 1319
imp 1319 1315
imp 1321 89
imp 1320 1322
imp 1323 89
imp 1278 1324
imp 1272 1325
imp 1224 1326
imp 1238 1327
all 1328
all 1329
all 1330
all 1331
all 1332
+ 272 1
= 1334 51
imp 1335 89
all 1336
imp 1337 89
imp 1338 1223
= 117 0
imp 1340 1223
imp 1170 1255
all 1342
all 1343
= 742 1175
imp 1345 89
all 1346
imp 1347 89
+ 1180 117
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 1344 1357
imp 1358 89
imp 1359 89
imp 252 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
* 1 17
= 1369 132
imp 1370 89
imp 1368 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1340 89
= 1273 17
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1377 1382
imp 1238 1383
imp 1384 89
imp 1376 1385
imp 1386 89
imp 1387 89
imp 1341 1388
imp 1389 89
imp 1390 89
imp 1339 1391
imp 1392 89
imp 1214 1270
imp 1393 1394
all 1395
all 1396
all 1397
all 1398
all 1399
= 133 51
imp 1401 89
all 1402
imp 1403 89
= 5 0
imp 1404 1405
imp 1223 1405
imp 1270 89
imp 1214 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
= 237 132
imp 1414 89
all 1415
imp 1416 89
* 132 1
= 1418 5
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1224 1423
imp 1417 1424
imp 1425 89
imp 1413 1426
imp 1427 89
imp 1428 89
imp 1407 1429
imp 1430 89
imp 1431 89
imp 1406 1432
imp 1433 89
all 1394
imp 1434 1435
all 1436
all 1437
all 1438
all 1439
imp 1434 1425
all 1441
all 1442
all 1443
all 1444
imp 1214 574
all 1446
imp 1434 1447
all 1448
all 1449
all 1450
all 1451
= 118 51
imp 1453 89
all 1454
imp 1455 89
imp 1456 1405
= 0 0
imp 1458 1405
= 64 0
imp 1460 89
imp 1047 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
= 237 117
imp 1467 89
all 1468
imp 1469 89
imp 1458 89
imp 921 89
imp 1471 1472
imp 1470 1473
imp 1474 89
imp 1466 1475
imp 1476 89
imp 1477 89
imp 1459 1478
imp 1479 89
imp 1480 89
imp 1457 1481
imp 1482 89
imp 1483 1405
all 1484
all 1485
all 1486
imp 1434 1406
all 1488
all 1489
all 1490
all 1491
+ 589 1
= 1493 51
imp 1494 89
all 1495
imp 1496 89
imp 1497 1340
= 132 0
imp 1499 1340
v n11
* 5 1501
s 1502
+ 1503 1
= 1504 278
imp 1505 89
all 1506
imp 1507 89
+ 283 1502
= 132 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1508 1514
imp 1515 89
imp 271 1516
imp 1282 1517
all 1518
all 1519
imp 1520 1302
imp 1521 89
imp 1522 89
imp 252 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
= 1048 272
imp 1532 89
imp 1531 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
= 237 589
imp 1539 89
all 1540
imp 1541 89
imp 1499 89
* 589 1
= 1544 117
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1543 1549
imp 1542 1550
imp 1551 89
imp 1538 1552
imp 1553 89
imp 1554 89
imp 1500 1555
imp 1556 89
imp 1557 89
imp 1498 1558
imp 1559 89
imp 1497 1405
imp 1499 1405
imp 1001 1517
all 1563
all 1564
imp 1565 1036
imp 1566 89
imp 1567 89
imp 252 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
= 64 272
imp 1577 89
imp 1576 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
= 1544 5
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1543 1588
imp 1542 1589
imp 1590 89
imp 1583 1591
imp 1592 89
imp 1593 89
imp 1562 1594
imp 1595 89
imp 1596 89
imp 1561 1597
imp 1598 89
= 117 5
imp 1599 1600
imp 1560 1601
all 1602
all 1603
all 1604
all 1605
all 1606
all 1607
imp 1599 89
all 1609
imp 1610 89
= 1 17
imp 1611 1612
all 1613
imp 1434 1614
all 1615
all 1616
all 1617
all 1618
imp 865 322
all 1620
all 1621
imp 322 1622
all 1623
imp 197 113
imp 917 1625
all 1626
all 1627
= 48 5
imp 1629 89
all 1630
imp 1631 89
imp 1632 196
all 1633
imp 361 109
imp 917 1635
all 1636
all 1637
= 59 51
imp 1639 89
all 1640
imp 1641 89
imp 1642 970
all 1643
imp 196 1405
= 52 5
imp 1646 89
imp 1047 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
= 331 51
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 197 1657
imp 1470 1658
imp 1659 89
imp 1652 1660
imp 1661 89
imp 1662 89
imp 1645 1663
imp 1664 89
imp 1665 89
imp 1457 1666
imp 1667 89
imp 865 1668
imp 1470 1669
all 1670
all 1671
all 1672
= 237 17
imp 1674 89
all 1675
imp 1676 89
imp 1338 1405
imp 1269 1408
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1224 1278
imp 1238 1684
imp 1685 89
imp 1683 1686
imp 1687 89
imp 1688 89
imp 1407 1689
imp 1690 89
imp 1691 89
imp 1678 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 1612
imp 1083 1698
all 1699
all 1700
imp 1677 1701
all 1702
all 1703
imp 1456 196
imp 1405 196
imp 760 1017
all 1707
all 1708
imp 1709 854
imp 1710 89
imp 1711 89
imp 252 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
* 5 132
= 742 1721
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 357 1726
imp 1727 89
imp 1728 89
imp 1720 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 318 1734
imp 1470 1735
imp 1736 89
imp 1706 1737
imp 1738 89
imp 1739 89
imp 1705 1740
imp 1741 89
imp 1742 1734
imp 318 1743
imp 1470 1744
all 1745
all 1746
all 1747
= 309 272
imp 1749 89
all 1750
imp 1751 89
imp 1214 113
imp 1200 1753
imp 137 1754
imp 1752 1755
all 1756
all 1757
all 1758
all 1759
all 1760
= 8 272
imp 1762 89
all 1763
imp 1764 89
+ 640 1
= 1766 927
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 1765 1771
imp 1772 89
imp 1773 89
imp 1368 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 437 1779
imp 1238 1780
imp 1781 89
imp 1341 1782
imp 1783 89
imp 1784 89
imp 1339 1785
imp 1786 89
imp 1119 441
imp 452 1788
imp 1787 1789
imp 437 1790
imp 1238 1791
all 1792
all 1793
all 1794
all 1795
all 1796
imp 221 89
all 1798
imp 1799 89
imp 1800 196
all 1801
imp 1742 196
imp 1456 1803
all 1804
all 1805
all 1806
all 1791
all 1808
all 1809
all 1810
all 1811
imp 191 89
imp 1813 209
all 1814
all 1815
= 742 17
imp 1817 89
all 1818
imp 1819 89
= 639 5
imp 1821 89
all 1822
imp 1823 89
imp 1119 1824
imp 1820 1825
imp 1787 1826
imp 437 1827
imp 1238 1828
all 1829
all 1830
all 1831
all 1832
all 1833
imp 441 452
imp 1119 1835
imp 1787 1836
imp 1238 1837
all 1838
all 1839
all 1840
all 1841
all 1842
imp 1238 1827
all 1844
all 1845
all 1846
all 1847
all 1848
= 25 51
imp 1850 89
all 1851
imp 1852 89
imp 1853 196
imp 1458 196
= 309 0
imp 1856 89
all 1857
imp 1858 89
* 5 117
= 309 1860
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 1800 1865
imp 1866 89
imp 1867 89
imp 865 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1859 1873
imp 1677 1874
imp 1875 89
imp 1855 1876
imp 1877 89
imp 1878 89
imp 1854 1879
imp 1880 89
imp 1881 196
all 1882
all 1883
imp 1340 1405
imp 1269 1774
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 437 1890
imp 1238 1891
imp 1892 89
imp 1885 1893
imp 1894 89
imp 1895 89
imp 1678 1896
imp 1897 89
imp 1338 196
imp 1223 196
imp 760 1255
all 1901
all 1902
imp 1903 854
imp 1904 89
imp 1905 89
imp 252 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
= 639 927
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
imp 441 1919
imp 1920 89
imp 1921 89
imp 1914 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 570 1927
imp 1238 1928
imp 1929 89
imp 1900 1930
imp 1931 89
imp 1932 89
imp 1899 1933
imp 1934 89
imp 1935 113
imp 1898 1936
imp 137 1937
all 1938
all 1939
all 1940
all 1941
all 1942
= 1 5
imp 122 1944
imp 452 1612
imp 1946 89
imp 1945 1947
imp 1948 89
imp 1949 1945
all 1950
all 1951
all 1952
imp 1949 1946
all 1954
all 1955
all 1956
= 64 132
imp 1958 89
imp 1368 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1377 1278
imp 1238 1965
imp 1966 89
imp 1964 1967
imp 1968 89
imp 1969 89
imp 1341 1970
imp 1971 89
imp 1972 89
imp 1339 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1404 196
= 639 273
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
imp 441 1984
imp 1985 89
imp 1986 89
imp 1119 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 570 1992
imp 1417 1993
imp 1994 89
imp 1900 1995
imp 1996 89
imp 1997 89
imp 1979 1998
imp 1999 89
imp 2000 113
imp 1978 2001
all 2002
all 2003
all 2004
all 2005
= 117 1
imp 2007 89
hyp
= 17 1
= 5 17
imp 137 2011
= 118 132
imp 2013 89
all 2014
imp 2015 89
= 5 117
imp 2016 2017
imp 2018 89
imp 2012 2019
imp 2020 89
= 1334 132
imp 2022 89
all 2023
imp 2024 89
= 1 117
imp 2025 2026
= 133 272
imp 2028 89
all 2029
imp 2030 89
= 1 132
imp 2031 2032
imp 2033 89
imp 2027 2034
imp 2035 89
imp 2036 2027
= 1493 17
imp 2038 89
all 2039
imp 2040 89
imp 2041 1944
= 25 589
imp 2043 89
all 2044
imp 2045 89
= 1 272
imp 2046 2047
imp 2048 89
imp 2042 2049
imp 2050 89
imp 2051 2042
all 2052
spec 1952 117 2009
spec 2053 17 2054
spec 2037 5 2055
mp 2021 2056 2009
= 1334 5
imp 2058 89
all 2059
imp 2060 89
refl 17
law 2062
subst 2026 17 1 2009 2063
imp 1497 196
+ 132 51
= 2066 0
imp 2067 196
+ 272 51
= 309 2069
imp 2070 89
all 2071
imp 2072 89
imp 760 1517
all 2074
all 2075
imp 2076 854
imp 2077 89
imp 2078 89
imp 252 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
+ 589 51
= 8 2088
imp 2089 89
all 2090
imp 2091 89
s 2088
+ 2093 1
= 2094 835
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 2092 2099
imp 2100 89
imp 2101 89
imp 2087 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2073 2107
imp 1542 2108
imp 2109 89
imp 2068 2110
imp 2111 89
imp 2112 89
imp 2065 2113
imp 2114 89
= 8 589
imp 2116 89
all 2117
imp 2118 89
+ 866 1
= 2120 835
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
imp 2119 2125
imp 2126 89
imp 2127 89
imp 1531 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 1752 2133
imp 1542 2134
imp 2135 89
imp 1500 2136
imp 2137 89
imp 2138 89
imp 1498 2139
imp 2140 89
= 1334 2069
imp 2142 89
all 2143
imp 2144 89
= 1493 2088
imp 2146 89
all 2147
imp 2148 89
+ 596 1
= 2150 51
imp 2151 89
all 2152
imp 2153 89
imp 2154 1499
= 272 0
imp 2156 1499
= 237 596
imp 2158 89
all 2159
imp 2160 89
= 309 589
imp 2162 89
all 2163
imp 2164 89
= 174 1239
imp 2166 89
all 2167
imp 2168 89
v n12
* 5 2170
s 2171
+ 2172 1
= 2173 278
imp 2174 89
all 2175
imp 2176 89
+ 283 2171
= 132 2178
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
imp 2177 2183
imp 2184 89
imp 271 2185
imp 2169 2186
all 2187
all 2188
s 767
* 2190 5
s 2191
= 742 2192
imp 2193 89
all 2194
imp 2195 89
* 1 2192
+ 2197 117
= 17 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 2196 2203
imp 2204 89
imp 2205 89
imp 2189 2206
imp 2207 89
imp 2208 89
imp 252 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
= 8 596
imp 2218 89
all 2219
imp 2220 89
+ 1286 1
= 2222 1002
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 2221 2227
imp 2228 89
imp 2229 89
imp 2217 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2165 2235
imp 2161 2236
imp 2237 89
imp 2157 2238
imp 2239 89
imp 2240 89
imp 2155 2241
imp 2242 89
imp 2154 196
= 2069 0
imp 2245 196
= 309 2088
imp 2247 89
all 2248
imp 2249 89
imp 760 2186
all 2251
all 2252
imp 2253 854
imp 2254 89
imp 2255 89
imp 252 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
+ 596 51
= 8 2265
imp 2266 89
all 2267
imp 2268 89
s 2265
+ 2270 1
= 2271 1002
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2269 2276
imp 2277 89
imp 2278 89
imp 2264 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2250 2284
imp 2161 2285
imp 2286 89
imp 2246 2287
imp 2288 89
imp 2289 89
imp 2244 2290
imp 2291 89
imp 2292 2061
imp 2243 2293
imp 2149 2294
= 2150 2265
imp 2296 89
all 2297
imp 2298 89
+ 767 1
= 2300 51
imp 2301 89
all 2302
imp 2303 89
imp 2304 1405
= 589 0
imp 2306 1405
= 237 767
imp 2308 89
all 2309
imp 2310 89
= 309 596
imp 2312 89
all 2313
imp 2314 89
v n13
* 5 2316
s 2317
+ 2318 1
= 2319 278
imp 2320 89
all 2321
imp 2322 89
+ 283 2317
= 132 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2323 2329
imp 2330 89
imp 271 2331
imp 1001 2332
all 2333
all 2334
imp 2335 1036
imp 2336 89
imp 2337 89
imp 252 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
= 8 767
imp 2347 89
all 2348
imp 2349 89
+ 2190 1
= 2351 1090
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
imp 2350 2356
imp 2357 89
imp 2358 89
imp 2346 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2315 2364
imp 2311 2365
imp 2366 89
imp 2307 2367
imp 2368 89
imp 2369 89
imp 2305 2370
imp 2371 89
imp 2304 196
= 2088 0
imp 2374 196
= 309 2265
imp 2376 89
all 2377
imp 2378 89
imp 760 2332
all 2380
all 2381
imp 2382 854
imp 2383 89
imp 2384 89
imp 252 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
+ 767 51
= 8 2394
imp 2395 89
all 2396
imp 2397 89
s 2394
+ 2399 1
= 2400 1090
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
imp 2398 2405
imp 2406 89
imp 2407 89
imp 2393 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2379 2413
imp 2311 2414
imp 2415 89
imp 2375 2416
imp 2417 89
imp 2418 89
imp 2373 2419
imp 2420 89
imp 2421 113
imp 2372 2422
imp 2299 2423
all 2424
= 2300 117
imp 2426 89
all 2427
imp 2428 89
+ 800 1
= 2430 51
imp 2431 89
all 2432
imp 2433 89
imp 2434 1405
= 596 0
imp 2436 1405
= 237 800
imp 2438 89
all 2439
imp 2440 89
= 309 767
imp 2442 89
all 2443
imp 2444 89
v n14
* 5 2446
s 2447
+ 2448 1
= 2449 278
imp 2450 89
all 2451
imp 2452 89
+ 283 2447
= 132 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2453 2459
imp 2460 89
imp 271 2461
imp 1001 2462
all 2463
all 2464
imp 2465 1036
imp 2466 89
imp 2467 89
imp 252 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
= 8 800
imp 2477 89
all 2478
imp 2479 89
s 800
+ 2481 1
= 2482 1240
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 2480 2487
imp 2488 89
imp 2489 89
imp 2476 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2445 2495
imp 2441 2496
imp 2497 89
imp 2437 2498
imp 2499 89
imp 2500 89
imp 2435 2501
imp 2502 89
imp 2434 196
imp 760 2462
all 2505
all 2506
imp 2507 854
imp 2508 89
imp 2509 89
imp 252 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
= 639 1240
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 441 2523
imp 2524 89
imp 2525 89
imp 2518 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 570 2531
imp 2441 2532
imp 2533 89
imp 1900 2534
imp 2535 89
imp 2536 89
imp 2504 2537
imp 2538 89
imp 2539 113
imp 2503 2540
imp 2429 2541
all 2542
all 2543
+ 1239 1
= 2545 51
imp 2546 89
all 2547
imp 2548 89
imp 2549 1405
= 237 1239
imp 2551 89
all 2552
imp 2553 89
v n15
* 5 2555
s 2556
+ 2557 1
= 2558 278
imp 2559 89
all 2560
imp 2561 89
+ 283 2556
= 132 2563
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
imp 2562 2568
imp 2569 89
imp 271 2570
imp 1001 2571
all 2572
all 2573
imp 2574 1036
imp 2575 89
imp 2576 89
imp 252 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
= 1766 1502
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 1765 2590
imp 2591 89
imp 2592 89
imp 2585 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 437 2598
imp 2554 2599
imp 2600 89
imp 1885 2601
imp 2602 89
imp 2603 89
imp 2550 2604
imp 2605 89
imp 2549 196
imp 760 2571
all 2608
all 2609
imp 2610 854
imp 2611 89
imp 2612 89
imp 252 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
= 639 1502
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
imp 441 2626
imp 2627 89
imp 2628 89
imp 2621 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 570 2634
imp 2554 2635
imp 2636 89
imp 1900 2637
imp 2638 89
imp 2639 89
imp 2607 2640
imp 2641 89
imp 2642 113
imp 2606 2643
imp 137 2644
all 2645
all 2646
all 2647
spec 1942 272 2009
spec 2648 132 2649
spec 2544 2066 2650
spec 2425 117 2651
spec 2295 1 2652
= 1493 5
imp 2654 89
all 2655
imp 2656 89
= 640 1
+ 51 132
= 1 2069
+ 1 272
= 1334 2661
spec 15 132 2009
spec 2662 51 2663
refl 2066
law 2665
subst 2660 2066 2659 2664 2666
= 2069 1
+ 132 0
s 2669
+ 272 0
s 2671
= 2672 198
add0 132
law 2674
refl 2670
law 2676
subst 2673 2669 132 2675 2677
addS 132 0
law 2679
subst 2668 2670 638 2678 2680
subst 2660 2066 638 2681 2666
subst 2658 2066 2659 2664 2682
subst 2658 2659 2066 2667 2683
spec 107 132 2009
subst 2657 638 2066 2684 2685
mp 2145 2653 2686
mp 2141 2687 2009
mp 2115 2688 2009
subst 2061 1 17 2064 2689
mp 137 2057 2690
subst 2010 17 1 2009 2691
intro 2692
imp 2087 89
all 2694
imp 2264 89
all 2696
imp 2697 89
spec 912 272 2009
spec 2698 1 2699
imp 2304 1499
imp 1405 1499
imp 2169 2332
all 2703
all 2704
imp 2705 2206
imp 2706 89
imp 2707 89
imp 252 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
= 64 17
imp 2717 89
imp 2716 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 1405 89
* 767 1
= 2725 5
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2724 2730
imp 2311 2731
imp 2732 89
imp 2723 2733
imp 2734 89
imp 2735 89
imp 2702 2736
imp 2737 89
imp 2738 89
imp 2701 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 1001 2186
all 2745
all 2746
imp 2747 1072
imp 2748 89
imp 2749 89
imp 252 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2476 1408
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
* 800 1
= 2764 5
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
imp 1224 2769
imp 2441 2770
imp 2771 89
imp 2763 2772
imp 2773 89
imp 2774 89
imp 1407 2775
imp 2776 89
imp 2777 89
imp 2435 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 1612
imp 2758 2784
imp 1170 2332
all 2786
all 2787
imp 2788 1189
imp 2789 89
imp 2790 89
imp 252 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2585 1408
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
* 1239 1
= 2805 5
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 1224 2810
imp 2554 2811
imp 2812 89
imp 2804 2813
imp 2814 89
imp 2815 89
imp 1407 2816
imp 2817 89
imp 2818 89
imp 2550 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 2026
imp 2799 2825
all 2826
imp 2465 1072
imp 2828 89
imp 2829 89
imp 252 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
+ 1501 1
= 2839 51
imp 2840 89
all 2841
imp 2842 89
imp 2843 1405
v n16
* 5 2845
s 2846
+ 2847 1
= 2848 278
imp 2849 89
all 2850
imp 2851 89
+ 283 2846
= 132 2853
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 2852 2858
imp 2859 89
imp 271 2860
imp 1001 2861
all 2862
all 2863
imp 2864 1036
imp 2865 89
imp 2866 89
imp 252 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 1408
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
= 237 1501
imp 2881 89
all 2882
imp 2883 89
* 1501 1
= 2885 5
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 1224 2890
imp 2884 2891
imp 2892 89
imp 2880 2893
imp 2894 89
imp 2895 89
imp 1407 2896
imp 2897 89
imp 2898 89
imp 2844 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 1612
imp 2838 2905
all 2906
all 2907
imp 2311 2908
spec 1703 589 2009
spec 2909 5 2910
= 59 767
imp 2912 89
all 2913
imp 2914 89
imp 970 89
= 1 596
imp 2916 2917
imp 2915 2918
all 2919
imp 2920 89
imp 2161 2921
mp 2161 2009 2009
intro 2923
intro 2924
mp 2922 2009 2925
intro 2926
dne 2927
mp 2161 2911 2928
spec 2827 1 2929
spec 2785 117 2930
mp 2087 2931 2009
imp 2434 2156
imp 1405 2156
= 174 1501
imp 2935 89
all 2936
imp 2937 89
imp 2938 2462
all 2939
all 2940
* 2481 5
s 2942
= 742 2943
imp 2944 89
all 2945
imp 2946 89
* 1 2943
+ 2948 117
= 17 2949
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
imp 2947 2954
imp 2955 89
imp 2956 89
imp 2941 2957
imp 2958 89
imp 2959 89
imp 252 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2968 2718
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2724 2769
imp 2441 2974
imp 2975 89
imp 2973 2976
imp 2977 89
imp 2978 89
imp 2934 2979
imp 2980 89
imp 2981 89
imp 2933 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
+ 2088 1
= 2988 5
imp 2989 89
all 2990
imp 2991 89
spec 219 1 2009
spec 218 2069 2993
= 25 17
imp 2995 89
all 2996
imp 2997 89
imp 2154 1405
imp 2245 1405
imp 2747 1036
imp 3001 89
imp 3002 89
imp 252 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 2279
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 2250 3016
imp 2161 3017
imp 3018 89
imp 3000 3019
imp 3020 89
imp 3021 89
imp 2999 3022
imp 3023 89
imp 2304 1223
imp 2374 1223
imp 2788 1357
imp 3027 89
imp 3028 89
imp 252 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 2408
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 2379 3042
imp 2311 3043
imp 3044 89
imp 3026 3045
imp 3046 89
imp 3047 89
imp 3025 3048
imp 3049 89
= 118 117
imp 3051 89
all 3052
imp 3053 89
imp 3011 2269
imp 3054 3055
imp 3050 3056
imp 2379 3057
= 309 2394
imp 3059 89
all 3060
imp 3061 89
imp 2434 1340
= 2265 0
imp 3064 1340
imp 1282 2462
all 3066
all 3067
imp 3068 1302
imp 3069 89
imp 3070 89
imp 252 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
+ 800 51
= 8 3080
imp 3081 89
all 3082
imp 3083 89
s 3080
+ 3085 1
= 3086 1240
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 3084 3091
imp 3092 89
imp 3093 89
imp 3079 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3062 3099
imp 2441 3100
imp 3101 89
imp 3065 3102
imp 3103 89
imp 3104 89
imp 3063 3105
imp 3106 89
= 25 132
imp 3108 89
all 3109
imp 3110 89
imp 2393 2398
imp 3111 3112
imp 3107 3113
imp 3062 3114
all 3115
= 309 3080
imp 3117 89
all 3118
imp 3119 89
imp 2549 1223
= 2394 0
imp 3122 1223
imp 1170 2571
all 3124
all 3125
imp 3126 1357
imp 3127 89
imp 3128 89
imp 252 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
+ 1239 51
= 8 3138
imp 3139 89
all 3140
imp 3141 89
s 3138
+ 3143 1
= 3144 1502
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 3142 3149
imp 3150 89
imp 3151 89
imp 3137 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3120 3157
imp 2554 3158
imp 3159 89
imp 3123 3160
imp 3161 89
imp 3162 89
imp 3121 3163
imp 3164 89
imp 2518 3084
imp 452 3166
imp 3165 3167
imp 3120 3168
all 3169
all 3170
imp 2843 1223
imp 1170 2861
all 3173
all 3174
imp 3175 1357
imp 3176 89
imp 3177 89
imp 252 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
= 1766 2171
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 1765 3191
imp 3192 89
imp 3193 89
imp 3186 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 437 3199
imp 2884 3200
imp 3201 89
imp 1341 3202
imp 3203 89
imp 3204 89
imp 3172 3205
imp 3206 89
imp 2621 441
imp 452 3208
imp 3207 3209
imp 437 3210
all 3211
all 3212
all 3213
spec 1811 589 2009
spec 3214 2069 3215
spec 3171 5 3216
spec 3116 5 3217
spec 3058 1 3218
= 0 2069
imp 3220 89
= 2 2088
imp 3222 89
all 3223
imp 3224 89
= 0 1
imp 3226 89
imp 3227 322
imp 102 3228
spec 215 0 2009
spec 3229 2069 3230
spec 102 2069 2009
mp 3225 3231 3232
imp 322 3227
spec 194 0 2009
spec 3234 2069 3235
= 866 1
+ 51 272
= 1 2088
+ 1 589
= 1493 3240
spec 15 272 2009
spec 3241 51 3242
refl 2069
law 3244
subst 3239 2069 3238 3243 3245
= 2088 1
+ 589 0
s 3248
= 3249 198
add0 272
law 3251
refl 2672
law 3253
subst 3250 2671 272 3252 3254
addS 272 0
law 3256
subst 3247 2672 640 3255 3257
subst 3239 2069 640 3258 3245
subst 3237 2069 3238 3243 3259
subst 3237 3238 2069 3246 3260
spec 313 272 2009
subst 322 640 2069 3261 3262
mp 2250 3236 3263
subst 3239 2069 0 2009 3245
mp 3220 3264 3265
intro 3266
refl 0
law 3268
subst 196 0 2069 2009 3269
mp 2245 3267 3270
intro 3271
mp 3221 3233 3272
mp 2250 3219 3273
mp 3024 3274 2009
spec 97 5 2009
mp 2998 3275 3276
mp 2087 3277 2009
mp 2092 2994 3278
= 1766 17
imp 3280 89
all 3281
imp 3282 89
imp 2304 2156
imp 2306 2156
imp 2938 2332
all 3286
all 3287
imp 3288 2957
imp 3289 89
imp 3290 89
imp 252 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 2359
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 2315 3304
imp 2311 3305
imp 3306 89
imp 3285 3307
imp 3308 89
imp 3309 89
imp 3284 3310
imp 3311 89
= 2120 117
imp 3313 89
all 3314
imp 3315 89
= 2222 5
imp 3317 89
all 3318
imp 3319 89
imp 3011 3320
imp 3316 3321
imp 3312 3322
imp 2311 3323
imp 2434 2306
imp 2436 2306
= 174 2170
imp 3327 89
all 3328
imp 3329 89
imp 3330 2462
all 3331
all 3332
s 1239
* 3334 5
s 3335
= 742 3336
imp 3337 89
all 3338
imp 3339 89
* 1 3336
+ 3341 117
= 17 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3340 3347
imp 3348 89
imp 3349 89
imp 3333 3350
imp 3351 89
imp 3352 89
imp 252 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 2490
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 2445 3366
imp 2441 3367
imp 3368 89
imp 3326 3369
imp 3370 89
imp 3371 89
imp 3325 3372
imp 3373 89
= 2222 17
imp 3375 89
all 3376
imp 3377 89
= 2351 5
imp 3379 89
all 3380
imp 3381 89
imp 2393 3382
imp 3378 3383
imp 3374 3384
imp 2441 3385
all 3386
= 767 0
imp 3388 1223
= 309 800
imp 3390 89
all 3391
imp 3392 89
= 8 1239
imp 3394 89
all 3395
imp 3396 89
+ 3334 1
= 3398 1502
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 3397 3403
imp 3404 89
imp 3405 89
imp 3137 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3393 3411
imp 2554 3412
imp 3413 89
imp 3389 3414
imp 3415 89
imp 3416 89
imp 3121 3417
imp 3418 89
= 2482 5
imp 3420 89
all 3421
imp 3422 89
imp 2518 3423
imp 1820 3424
imp 3419 3425
imp 2554 3426
all 3427
all 3428
imp 2621 1824
imp 1820 3430
imp 3207 3431
imp 2884 3432
all 3433
all 3434
all 3435
spec 1848 589 2009
spec 3436 272 3437
spec 3429 132 3438
spec 3387 5 3439
spec 3324 1 3440
mp 2161 3441 2928
mp 2243 3442 2009
= 132 5
imp 3444 89
= 1334 17
imp 3446 89
all 3447
imp 3448 89
= 272 1
imp 3450 89
= 2120 5
imp 3452 89
all 3453
imp 3454 89
imp 3451 3455
imp 2657 3456
spec 215 132 2009
spec 3457 5 3458
imp 2421 2657
imp 3312 3460
imp 2299 3461
= 2300 2394
imp 3463 89
all 3464
imp 3465 89
imp 3064 196
imp 2518 3094
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3062 3472
imp 2441 3473
imp 3474 89
imp 3467 3475
imp 3476 89
imp 3477 89
imp 2504 3478
imp 3479 89
imp 3480 113
imp 2503 3481
imp 3466 3482
all 3483
= 2430 117
imp 3485 89
all 3486
imp 3487 89
imp 3388 1405
imp 2585 3406
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3393 3494
imp 2554 3495
imp 3496 89
imp 3489 3497
imp 3498 89
imp 3499 89
imp 2550 3500
imp 3501 89
imp 3502 2643
imp 3488 3503
all 3504
all 3505
imp 2875 3194
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 437 3511
imp 2884 3512
imp 3513 89
imp 1885 3514
imp 3515 89
imp 3516 89
imp 2844 3517
imp 3518 89
imp 2843 196
imp 760 2861
all 3521
all 3522
imp 3523 854
imp 3524 89
imp 3525 89
imp 252 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
= 639 2171
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 441 3539
imp 3540 89
imp 3541 89
imp 3534 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 570 3547
imp 2884 3548
imp 3549 89
imp 1900 3550
imp 3551 89
imp 3552 89
imp 3520 3553
imp 3554 89
imp 3555 113
imp 3519 3556
imp 137 3557
all 3558
all 3559
all 3560
spec 1942 589 2009
spec 3561 272 3562
spec 3506 2069 3563
spec 3484 132 3564
spec 3462 5 3565
= 2150 5
imp 3567 89
all 3568
imp 3569 89
spec 107 272 2009
subst 3570 640 2069 3261 3571
mp 2149 3566 3572
mp 2243 3573 2009
mp 3024 3574 2009
mp 3449 3459 3575
mp 3445 3576 2009
mp 3283 3443 3577
mp 2087 3578 2009
subst 209 640 2069 3261 3579
mp 2992 3279 3580
refl 1
law 3582
subst 1944 1 2069 3581 3583
subst 2987 2069 1 3584 2009
mp 2744 2932 3585
mp 1600 2009 3586
intro 3587
gen 3588
mp 2695 2700 3589
intro 3590
dne 3591
mp 2010 2693 3592
mp 109 2009 3593
intro 3594
imp 2036 2033
imp 2051 2048
all 3597
spec 1956 117 2009
spec 3598 17 3599
spec 3596 5 3600
mp 2021 3601 2009
refl 117
law 3603
subst 2032 117 1 2009 3604
imp 2154 1340
imp 2245 1340
imp 1282 2186
all 3608
all 3609
imp 3610 1302
imp 3611 89
imp 3612 89
imp 252 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
= 64 2088
imp 3622 89
imp 3621 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 2245 89
* 596 1
= 3630 5
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
imp 3629 3635
imp 2161 3636
imp 3637 89
imp 3628 3638
imp 3639 89
imp 3640 89
imp 3607 3641
imp 3642 89
imp 3643 89
imp 3606 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 2374 1499
= 64 2265
imp 3651 89
imp 2716 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 2374 89
imp 3658 2730
imp 2311 3659
imp 3660 89
imp 3657 3661
imp 3662 89
imp 3663 89
imp 3650 3664
imp 3665 89
imp 3666 89
imp 2701 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 2292 712
imp 3672 3673
imp 2434 1223
imp 3064 1223
imp 1170 2462
all 3677
all 3678
imp 3679 1357
imp 3680 89
imp 3681 89
imp 252 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
= 64 2394
imp 3691 89
imp 3690 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3064 89
imp 3698 2769
imp 2441 3699
imp 3700 89
imp 3697 3701
imp 3702 89
imp 3703 89
imp 3676 3704
imp 3705 89
imp 3706 89
imp 3675 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 2422
all 3713
imp 3137 1959
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 1377 2810
imp 2554 3720
imp 3721 89
imp 3719 3722
imp 3723 89
imp 3724 89
imp 1341 3725
imp 3726 89
imp 3727 89
imp 3121 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 2540
all 3734
all 3735
spec 2005 272 2009
spec 3736 2066 3737
spec 3714 17 3738
spec 3674 1 3739
mp 3649 3740 2009
mp 2115 3741 2009
subst 712 1 117 3605 3742
mp 2016 3602 3743
subst 2010 117 1 2009 3744
mp 109 2009 3745
intro 3746
mp 2008 3595 3747
intro 3748
dne 3749
intro 3750
intro 3751
intro 3752
intro 3753
gen 3754
gen 3755
gen 3756
gen 3757
intro 3758
gen 3759
gen 3760
intro 3761
imp 1338 89
imp 1368 89
all 3764
imp 2695 89
spec 912 132 2009
spec 3766 17 3767
imp 1497 1223
imp 1499 1223
imp 1170 1517
all 3771
all 3772
imp 3773 1357
imp 3774 89
imp 3775 89
imp 252 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 2128
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 1752 3789
imp 1542 3790
imp 3791 89
imp 3770 3792
imp 3793 89
imp 3794 89
imp 3769 3795
imp 3796 89
imp 2156 1340
imp 3621 2230
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 2165 3803
imp 2161 3804
imp 3805 89
imp 3798 3806
imp 3807 89
imp 3808 89
imp 3606 3809
imp 3810 89
imp 2119 2025
imp 1531 3812
imp 3811 3813
imp 2161 3814
imp 2306 1499
imp 2716 2359
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 2315 3821
imp 2311 3822
imp 3823 89
imp 3816 3824
imp 3825 89
imp 3826 89
imp 2701 3827
imp 3828 89
= 25 272
imp 3830 89
all 3831
imp 3832 89
imp 2221 3833
imp 2264 3834
imp 3829 3835
imp 2311 3836
all 3837
imp 2436 1223
imp 3690 2490
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 2445 3844
imp 2441 3845
imp 3846 89
imp 3839 3847
imp 3848 89
imp 3849 89
imp 3675 3850
imp 3851 89
imp 2350 452
imp 2393 3853
imp 3852 3854
imp 2441 3855
all 3856
all 3857
imp 3137 2593
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 437 3863
imp 2554 3864
imp 3865 89
imp 1341 3866
imp 3867 89
imp 3868 89
imp 3121 3869
imp 3870 89
imp 2518 1835
imp 3871 3872
imp 2554 3873
all 3874
all 3875
all 3876
spec 1842 272 2009
spec 3877 132 3878
spec 3858 17 3879
spec 3838 117 3880
spec 3815 1 3881
imp 1497 89
imp 3570 89
= 7 596
imp 3885 89
all 3886
imp 3887 89
imp 3884 3888
spec 636 272 2009
spec 3889 51 3890
mp 3883 3891 2009
mp 1542 3882 3892
mp 3797 3893 2009
mp 1368 3894 2009
spec 1627 1 2009
spec 1626 132 3896
spec 443 5 2009
= 1369 272
imp 3899 89
imp 1531 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
= 1544 17
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
imp 1543 3910
imp 1542 3911
imp 3912 89
imp 3905 3913
imp 3914 89
imp 3915 89
imp 1500 3916
imp 3917 89
imp 3918 89
imp 1498 3919
imp 3920 89
= 1048 589
imp 3922 89
imp 2217 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 2156 89
= 3630 117
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 3929 3934
imp 2161 3935
imp 3936 89
imp 3928 3937
imp 3938 89
imp 3939 89
imp 2157 3940
imp 3941 89
imp 3942 89
imp 2155 3943
imp 3944 89
imp 1531 3899
imp 3945 3946
= 1369 596
imp 3948 89
imp 3299 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 2306 89
= 2725 17
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
imp 3955 3960
imp 2311 3961
imp 3962 89
imp 3954 3963
imp 3964 89
imp 3965 89
imp 3285 3966
imp 3967 89
imp 3968 89
imp 3284 3969
imp 3970 89
= 64 589
imp 2217 3972
imp 3971 3973
all 3974
= 1369 767
imp 3976 89
imp 3690 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 2436 89
= 2764 17
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
imp 3983 3988
imp 2441 3989
imp 3990 89
imp 3982 3991
imp 3992 89
imp 3993 89
imp 3839 3994
imp 3995 89
imp 3996 89
imp 3675 3997
imp 3998 89
= 64 596
imp 2346 4000
imp 3999 4001
all 4002
all 4003
imp 3137 1371
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
= 2805 17
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 1377 4014
imp 2554 4015
imp 4016 89
imp 4009 4017
imp 4018 89
imp 4019 89
imp 1341 4020
imp 4021 89
imp 4022 89
imp 3121 4023
imp 4024 89
imp 2476 1270
imp 4025 4026
all 4027
all 4028
all 4029
spec 1399 272 2009
spec 4030 132 4031
spec 4004 117 4032
spec 3975 5 4033
spec 3947 1 4034
mp 3921 4035 2009
mp 1368 4036 2009
mp 1958 3898 4037
intro 4038
mp 445 3897 4039
mp 1543 4040 2009
mp 1765 3895 4041
mp 137 2009 4042
intro 4043
gen 4044
mp 3765 3768 4045
intro 4046
dne 4047
mp 122 2009 4048
intro 4049
imp 1458 1223
imp 1368 1461
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 1471 1278
imp 1238 4057
imp 4058 89
imp 4056 4059
imp 4060 89
imp 4061 89
imp 4051 4062
imp 4063 89
imp 4064 89
imp 1339 4065
imp 4066 89
imp 1458 1340
imp 1531 1461
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 1471 1588
imp 1542 4074
imp 4075 89
imp 4073 4076
imp 4077 89
imp 4078 89
imp 4068 4079
imp 4080 89
imp 4081 89
imp 1498 4082
imp 4083 89
imp 4084 1340
imp 3011 1461
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 1471 3635
imp 2161 4091
imp 4092 89
imp 4090 4093
imp 4094 89
imp 4095 89
imp 1459 4096
imp 4097 89
imp 4098 89
imp 2999 4099
imp 4100 89
imp 4101 1405
all 4102
spec 1486 132 2009
spec 4103 17 4104
spec 4085 1 4105
imp 196 1340
= 1369 5
imp 4108 89
imp 1531 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 197 3910
imp 1542 4115
imp 4116 89
imp 4114 4117
imp 4118 89
imp 4119 89
imp 4107 4120
imp 4121 89
imp 4122 89
imp 1498 4123
imp 4124 89
subst 4125 117 0 2009 2009
mp 4067 4106 4126
subst 2026 17 0 4127 2063
spec 102 5 2009
subst 357 0 17 4128 4129
mp 122 2009 4130
intro 4131
mp 1377 4050 4132
intro 4133
dne 4134
mp 122 2009 4135
intro 4136
imp 1531 1578
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 1591
imp 4143 89
imp 4144 89
imp 1500 4145
imp 4146 89
imp 4147 89
imp 1498 4148
imp 4149 89
imp 4150 1498
imp 2156 1405
imp 3972 89
imp 3011 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 3929 3635
imp 2161 4159
imp 4160 89
imp 4158 4161
imp 4162 89
imp 4163 89
imp 4152 4164
imp 4165 89
imp 4166 89
imp 2999 4167
imp 4168 89
imp 4169 2999
all 4170
imp 2346 1408
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 1224 2730
imp 2311 4177
imp 4178 89
imp 4176 4179
imp 4180 89
imp 4181 89
imp 1407 4182
imp 4183 89
imp 4184 89
imp 2305 4185
imp 4186 89
imp 4187 2305
all 4188
all 4189
spec 1491 132 2009
spec 4190 117 4191
spec 4171 17 4192
spec 4151 1 4193
mp 1975 4194 2009
mp 1338 4195 2009
subst 2026 17 0 4196 2063
subst 357 0 17 4197 4129
mp 122 2009 4198
intro 4199
mp 3763 4137 4200
intro 4201
dne 4202
mp 122 2009 4203
intro 4204
gen 4205
mp 1977 2009 4206
intro 4207
dne 4208
intro 4209
intro 4210
gen 4211
gen 4212
gen 4213
gen 4214
mp 2006 3762 4215
intro 4216
mp 1946 2009 2009
intro 4218
intro 4219
mp 1948 2009 4220
intro 4221
dne 4222
mp 452 4223 2009
intro 4224
intro 4225
gen 4226
gen 4227
gen 4228
mp 1957 4217 4229
intro 4230
mp 1945 2009 2009
intro 4232
intro 4233
mp 1948 2009 4234
intro 4235
dne 4236
mp 122 4237 2009
intro 4238
intro 4239
gen 4240
gen 4241
gen 4242
mp 1953 4231 4243
intro 4244
imp 1269 89
all 4246
spec 3766 5 3767
= 1766 835
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
imp 1765 4253
imp 4254 89
imp 4255 89
imp 1576 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 437 4261
imp 1542 4262
imp 4263 89
imp 1885 4264
imp 4265 89
imp 4266 89
imp 1561 4267
imp 4268 89
imp 2154 1223
imp 1170 2186
all 4271
all 4272
imp 4273 1357
imp 4274 89
imp 4275 89
imp 252 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
= 2120 1002
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 2119 4289
imp 4290 89
imp 4291 89
imp 4284 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 1752 4297
imp 2161 4298
imp 4299 89
imp 3770 4300
imp 4301 89
imp 4302 89
imp 4270 4303
imp 4304 89
imp 1765 137
imp 3784 4306
imp 4305 4307
imp 2161 4308
imp 2304 1340
imp 1282 2332
all 4311
all 4312
imp 4313 1302
imp 4314 89
imp 4315 89
imp 252 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
= 2222 1090
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
imp 2221 4329
imp 4330 89
imp 4331 89
imp 4324 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 2165 4337
imp 2311 4338
imp 4339 89
imp 3798 4340
imp 4341 89
imp 4342 89
imp 4310 4343
imp 4344 89
imp 2119 3111
imp 2264 4346
imp 4345 4347
imp 2311 4348
all 4349
imp 2306 1223
= 2351 1240
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
imp 2350 4356
imp 4357 89
imp 4358 89
imp 3690 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 2315 4364
imp 2441 4365
imp 4366 89
imp 4351 4367
imp 4368 89
imp 4369 89
imp 3675 4370
imp 4371 89
imp 2221 452
imp 2393 4373
imp 4372 4374
imp 2441 4375
all 4376
all 4377
spec 3877 117 3878
spec 4378 5 4379
spec 4350 17 4380
spec 4309 1 4381
mp 1542 4382 3892
mp 4269 4383 2009
mp 1269 4384 2009
imp 2657 113
imp 2046 4386
spec 130 1 2009
spec 129 132 4388
spec 4387 117 4389
= 133 132
imp 4391 89
all 4392
imp 4393 89
imp 3784 2119
imp 4394 4395
imp 3811 4396
imp 2165 4397
imp 2264 2221
imp 3833 4399
imp 3829 4400
imp 2315 4401
all 4402
imp 2393 2350
imp 452 4404
imp 3852 4405
imp 2445 4406
all 4407
all 4408
imp 2518 441
imp 452 4410
imp 3871 4411
imp 437 4412
all 4413
all 4414
all 4415
spec 1811 272 2009
spec 4416 132 4417
spec 4409 17 4418
spec 4403 17 4419
spec 4398 1 4420
= 0 132
imp 4422 89
= 2 272
imp 4424 89
all 4425
imp 4426 89
spec 3229 132 3230
spec 102 132 2009
mp 4427 4428 4429
subst 196 0 132 2009 3269
mp 1499 2009 4431
intro 4432
mp 4423 4430 4433
mp 1752 4421 4434
mp 3797 4435 2009
spec 97 17 2009
mp 3054 4436 4437
mp 1269 4438 2009
mp 1765 4390 4439
mp 2025 4440 2009
mp 441 4385 4441
mp 122 2009 4442
intro 4443
gen 4444
mp 4247 4248 4445
intro 4446
dne 4447
mp 113 2009 4448
intro 4449
imp 1499 196
imp 2087 2128
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 1752 4456
imp 1542 4457
imp 4458 89
imp 4451 4459
imp 4460 89
imp 4461 89
imp 2065 4462
imp 4463 89
imp 4464 196
imp 1497 4465
= 742 1002
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 357 4471
imp 4472 89
imp 4473 89
imp 2264 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 318 4479
imp 2161 4480
imp 4481 89
imp 1706 4482
imp 4483 89
imp 4484 89
imp 2244 4485
imp 4486 89
imp 4487 196
imp 2154 4488
all 4489
spec 1806 132 2009
spec 4490 117 4491
spec 4466 5 4492
mp 1338 4493 2009
mp 1898 4494 2009
refl 5
law 4496
subst 1612 5 0 4495 4497
spec 102 1 2009
subst 209 0 5 4498 4499
mp 113 2009 4500
intro 4501
mp 3763 4450 4502
intro 4503
dne 4504
mp 113 2009 4505
intro 4506
= 309 927
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 1800 4512
imp 4513 89
imp 4514 89
imp 1269 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 1859 4520
imp 1238 4521
imp 4522 89
imp 1459 4523
imp 4524 89
imp 4525 89
imp 1678 4526
imp 4527 89
= 309 835
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
imp 1800 4533
imp 4534 89
imp 4535 89
imp 2087 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 1859 4541
imp 1542 4542
imp 4543 89
imp 1855 4544
imp 4545 89
imp 4546 89
imp 2065 4547
imp 4548 89
imp 4549 196
spec 1883 132 2009
spec 4550 5 4551
imp 196 1223
= 174 835
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
imp 209 4558
imp 4559 89
imp 4560 89
imp 3784 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 322 4566
imp 1542 4567
imp 4568 89
imp 4553 4569
imp 4570 89
imp 4571 89
imp 3769 4572
imp 4573 89
subst 4574 117 0 2009 2009
mp 4528 4552 4575
subst 1612 5 0 4576 4497
subst 209 0 5 4577 4499
mp 113 2009 4578
intro 4579
mp 1377 4507 4580
intro 4581
dne 4582
intro 4583
intro 4584
intro 4585
gen 4586
gen 4587
gen 4588
gen 4589
gen 4590
mp 1943 4245 4591
intro 4592
mp 1878 2009 2009
intro 4594
intro 4595
mp 1880 2009 4596
intro 4597
dne 4598
mp 1855 2009 2009
intro 4600
intro 4601
mp 1877 4599 4602
intro 4603
dne 4604
mp 1458 4605 3269
intro 4606
gen 4607
gen 4608
mp 1884 4593 4609
intro 4610
imp 441 89
spec 636 1 2009
spec 635 117 4613
= 742 117
imp 4615 89
all 4616
imp 4617 89
spec 186 17 2009
= 639 117
imp 4620 89
all 4621
imp 4622 89
imp 126 1824
imp 4623 4624
= 1766 5
imp 4626 89
all 4627
imp 4628 89
imp 113 4629
imp 3283 4630
all 4631
spec 130 173 2009
spec 4632 5 4633
spec 4625 17 4634
mp 1820 4635 2009
imp 1765 2016
imp 1269 4637
imp 2141 4638
imp 1542 4639
imp 2119 3833
imp 2087 4641
imp 2243 4642
imp 2161 4643
all 4644
imp 3037 2359
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 2315 4650
imp 2311 4651
imp 4652 89
imp 4351 4653
imp 4654 89
imp 4655 89
imp 3025 4656
imp 4657 89
imp 2264 4373
imp 4658 4659
imp 2311 4660
all 4661
all 4662
= 1766 1240
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
imp 1765 4668
imp 4669 89
imp 4670 89
imp 3690 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 437 4676
imp 2441 4677
imp 4678 89
imp 1341 4679
imp 4680 89
imp 4681 89
imp 3675 4682
imp 4683 89
imp 2393 1835
imp 4684 4685
imp 2441 4686
all 4687
all 4688
all 4689
spec 1842 132 2009
spec 4690 117 4691
spec 4663 17 4692
spec 4645 5 4693
spec 4640 1 4694
mp 1238 4695 2009
mp 1787 4696 2009
mp 1119 4697 2009
mp 441 4698 2009
mp 452 4636 4699
mp 4618 4619 4700
intro 4701
mp 4612 4614 4702
intro 4703
intro 4704
intro 4705
intro 4706
gen 4707
gen 4708
gen 4709
gen 4710
gen 4711
mp 1849 4611 4712
intro 4713
imp 1820 89
imp 1824 89
imp 4716 441
spec 1815 17 2009
spec 4717 5 4718
= 639 132
imp 4720 89
all 4721
imp 4722 89
spec 186 117 2009
= 2120 17
imp 4725 89
all 4726
imp 4727 89
imp 113 3455
imp 4728 4729
all 4730
spec 130 376 2009
spec 4731 1 4732
spec 4631 117 4733
imp 1269 4629
imp 4623 4735
imp 2141 4736
imp 1752 4737
imp 1542 4738
imp 2087 3455
imp 3283 4740
imp 2243 4741
imp 2165 4742
imp 2161 4743
all 4744
imp 2264 3320
imp 1820 4746
imp 4658 4747
imp 2315 4748
imp 2311 4749
all 4750
all 4751
imp 2393 1824
imp 1820 4753
imp 4684 4754
imp 437 4755
imp 2441 4756
all 4757
all 4758
all 4759
spec 1833 132 2009
spec 4760 117 4761
spec 4752 17 4762
spec 4745 5 4763
spec 4739 1 4764
mp 1238 4765 2009
imp 113 322
imp 318 4767
all 4768
spec 130 51 2009
spec 4769 1 4770
spec 4768 117 4771
imp 1269 322
imp 2087 322
all 4774
spec 1623 132 2009
= 309 236
imp 4777 89
all 4778
imp 4779 89
= 237 5
imp 4781 89
all 4782
imp 4783 89
imp 4784 322
imp 4780 4785
spec 4769 236 4770
spec 4786 132 4787
spec 107 51 2009
mp 4780 4788 4789
mp 1238 4790 2009
mp 1752 4776 4791
spec 4775 5 4792
spec 4773 1 4793
mp 1119 4794 2009
mp 322 4772 4795
mp 441 4796 2009
mp 437 4766 4797
mp 1787 4798 2009
mp 1820 4799 2009
mp 1119 4800 2009
mp 1824 4734 4801
mp 441 4802 2009
mp 4723 4724 4803
intro 4804
mp 4715 4719 4805
intro 4806
intro 4807
intro 4808
intro 4809
gen 4810
gen 4811
gen 4812
gen 4813
gen 4814
mp 1843 4714 4815
intro 4816
imp 4464 4456
imp 1752 4818
imp 1542 4819
imp 4487 4479
imp 318 4821
imp 2161 4822
all 4823
spec 1747 132 2009
spec 4824 117 4825
spec 4820 17 4826
mp 1238 4827 2009
mp 437 4828 2009
mp 1787 4829 2009
+ 927 1
= 4831 17
imp 4832 89
all 4833
imp 4834 89
* 17 596
= 2120 4836
imp 4837 89
all 4838
imp 4839 89
+ 4836 1
= 4841 5
imp 4842 89
all 4843
imp 4844 89
imp 4845 3455
imp 4840 4846
imp 113 3320
imp 3378 4848
all 4849
* 1 272
spec 130 638 2009
spec 4850 4851 4852
spec 4847 5 4853
mp 1770 4854 2009
imp 1258 1072
imp 4856 89
imp 4857 89
imp 252 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
= 174 2190
imp 4867 89
all 4868
imp 4869 89
imp 4870 1255
all 4871
all 4872
* 117 767
s 4874
+ 4875 1
s 866
* 4877 5
s 4878
= 4876 4879
imp 4880 89
all 4881
imp 4882 89
* 1 4879
+ 4884 4874
= 17 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4883 4890
imp 4891 89
imp 4892 89
imp 4873 4893
imp 4894 89
imp 4895 89
imp 252 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
= 1766 132
imp 4905 89
all 4906
imp 4907 89
= 174 2481
imp 4909 89
all 4910
imp 4911 89
imp 4912 1517
all 4913
all 4914
* 132 800
s 4916
+ 4917 1
s 1286
* 4919 5
s 4920
= 4918 4921
imp 4922 89
all 4923
imp 4924 89
* 1 4921
+ 4926 4916
= 17 4927
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
imp 4925 4932
imp 4933 89
imp 4934 89
imp 4915 4935
imp 4936 89
imp 4937 89
imp 252 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 3784 4845
imp 4946 4947
imp 4908 4948
imp 2315 4949
= 2120 272
imp 4951 89
all 4952
imp 4953 89
= 174 3334
imp 4955 89
all 4956
imp 4957 89
imp 4958 2186
all 4959
all 4960
s 2190
* 4962 5
s 4963
= 639 4964
imp 4965 89
all 4966
imp 4967 89
* 1 4964
+ 4969 132
= 17 4970
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
imp 4968 4975
imp 4976 89
imp 4977 89
imp 4961 4978
imp 4979 89
imp 4980 89
imp 252 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 3621 113
imp 4989 4990
imp 4954 4991
imp 2445 4992
all 4993
= 2222 117
imp 4995 89
all 4996
imp 4997 89
s 1501
= 174 4999
imp 5000 89
all 5001
imp 5002 89
imp 5003 2332
all 5004
all 5005
s 2481
* 5007 5
s 5008
= 639 5009
imp 5010 89
all 5011
imp 5012 89
* 1 5009
+ 5014 132
= 17 5015
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
imp 5013 5020
imp 5021 89
imp 5022 89
imp 5006 5023
imp 5024 89
imp 5025 89
imp 252 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 2346 113
imp 5034 5035
imp 4998 5036
imp 3393 5037
all 5038
all 5039
= 309 1239
imp 5041 89
all 5042
imp 5043 89
imp 3679 1189
imp 5045 89
imp 5046 89
imp 252 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 2476 113
imp 5055 5056
imp 137 5057
imp 5044 5058
all 5059
all 5060
all 5061
spec 1760 272 2009
spec 5062 376 5063
spec 5040 17 5064
spec 4994 4851 5065
spec 4950 5 5066
spec 4786 272 4787
mp 4780 5068 4789
mp 1542 5069 2009
mp 2165 5067 5070
mp 4623 5071 2009
* 117 800
s 5073
+ 5074 1
= 5075 4921
imp 5076 89
all 5077
imp 5078 89
+ 4926 5073
= 17 5080
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
imp 5079 5085
imp 5086 89
imp 5087 89
imp 4915 5088
imp 5089 89
imp 5090 89
imp 252 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 1531 5099
imp 870 2186
all 5101
all 5102
* 117 1239
s 5104
+ 5105 1
= 5106 879
imp 5107 89
all 5108
imp 5109 89
+ 884 5104
= 17 5111
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
imp 5110 5116
imp 5117 89
imp 5118 89
imp 5103 5119
imp 5120 89
imp 5121 89
imp 252 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 2264 5130
all 5131
spec 907 272 2009
spec 5132 117 5133
spec 5100 1 5134
mp 1368 5135 2009
mp 4904 5072 5136
mp 4866 5137 2009
mp 4835 4855 5138
intro 5139
mp 1770 2009 2009
intro 5141
intro 5142
mp 1772 2009 5143
intro 5144
dne 5145
mp 1770 5140 5146
intro 5147
mp 1765 2009 2009
intro 5149
intro 5150
mp 1772 2009 5151
intro 5152
dne 5153
mp 1765 5148 5154
intro 5155
mp 1773 2009 2009
intro 5157
intro 5158
mp 1775 2009 5159
intro 5160
dne 5161
mp 1773 5156 5162
intro 5163
mp 1368 2009 2009
intro 5165
intro 5166
mp 1775 2009 5167
intro 5168
dne 5169
mp 1368 5164 5170
intro 5171
mp 1776 5172 2009
mp 3283 2009 5173
intro 5174
gen 5175
mp 1778 4830 5176
intro 5177
dne 5178
intro 5179
intro 5180
intro 5181
intro 5182
intro 5183
gen 5184
gen 5185
gen 5186
gen 5187
gen 5188
mp 1834 4817 5189
intro 5190
imp 209 89
spec 635 5 4613
mp 5192 5193 2009
mp 191 2009 5194
intro 5195
dne 5196
intro 5197
gen 5198
gen 5199
mp 1816 5191 5200
intro 5201
imp 1269 1765
imp 2016 5203
imp 2141 5204
imp 1752 5205
imp 1542 5206
imp 2087 2119
imp 3833 5208
imp 2243 5209
imp 2165 5210
imp 2161 5211
all 5212
imp 452 4399
imp 4658 5214
imp 2315 5215
imp 2311 5216
all 5217
all 5218
imp 2393 441
imp 452 5220
imp 4684 5221
imp 437 5222
imp 2441 5223
all 5224
all 5225
all 5226
spec 1796 132 2009
spec 5227 117 5228
spec 5219 17 5229
spec 5213 5 5230
spec 5207 1 5231
imp 2657 89
= 7 589
imp 5234 89
all 5235
imp 5236 89
imp 5233 5237
spec 636 132 2009
spec 5238 51 5239
mp 3763 5240 2009
mp 1238 5232 5241
mp 437 5242 2009
mp 1787 5243 2009
mp 452 5244 2009
mp 1119 5245 2009
mp 441 2009 5246
intro 5247
imp 256 1105
all 5249
all 5250
imp 5251 958
imp 5252 89
imp 5253 89
imp 252 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 256 1255
all 5263
all 5264
imp 5265 958
imp 5266 89
imp 5267 89
imp 252 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 970
spec 972 132 2009
spec 5277 1 5278
imp 588 1255
all 5280
all 5281
* 376 5
s 5283
= 639 5284
imp 5285 89
all 5286
imp 5287 89
* 1 5284
+ 5289 132
= 17 5290
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 5288 5295
imp 5296 89
imp 5297 89
imp 5282 5298
imp 5299 89
imp 5300 89
imp 252 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
= 25 0
imp 5310 89
all 5311
imp 5312 89
spec 1801 5 2009
spec 4466 17 4492
mp 1338 5315 2009
mp 1787 5316 2009
subst 126 17 0 5317 2009
mp 5313 5314 5318
subst 5309 5 0 5319 2009
mp 5262 5279 5320
subst 1944 1 51 5321 3583
subst 1765 51 1 5322 2009
mp 441 2009 5323
intro 5324
mp 3763 5248 5325
intro 5326
dne 5327
intro 5328
intro 5329
intro 5330
intro 5331
gen 5332
gen 5333
gen 5334
gen 5335
gen 5336
mp 1812 5202 5337
intro 5338
mp 1705 2009 2009
intro 5340
intro 5341
mp 1741 2009 5342
intro 5343
dne 5344
mp 1456 5345 2009
intro 5346
intro 5347
gen 5348
gen 5349
gen 5350
mp 1807 5339 5351
intro 5352
spec 218 0 2993
mp 1800 5354 2009
mp 102 5355 4499
intro 5356
gen 5357
mp 1802 5353 5358
intro 5359
imp 113 712
imp 1319 5361
all 5362
spec 130 5 2009
spec 5363 1 5364
spec 128 132 5365
= 1766 1175
imp 5367 89
all 5368
imp 5369 89
+ 1180 272
= 17 5371
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 5370 5376
imp 5377 89
imp 5378 89
imp 3773 5379
imp 5380 89
imp 5381 89
imp 252 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 1531 126
imp 5390 5391
imp 2031 5392
imp 2315 5393
= 1334 589
imp 5395 89
all 5396
imp 5397 89
= 639 1288
imp 5399 89
all 5400
imp 5401 89
+ 1293 132
= 17 5403
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
imp 5402 5408
imp 5409 89
imp 5410 89
imp 3610 5411
imp 5412 89
imp 5413 89
imp 252 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
imp 2217 113
imp 5422 5423
imp 5398 5424
imp 2445 5425
all 5426
= 1493 117
imp 5428 89
all 5429
imp 5430 89
= 639 2192
imp 5432 89
all 5433
imp 5434 89
+ 2197 132
= 17 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 5435 5441
imp 5442 89
imp 5443 89
imp 2705 5444
imp 5445 89
imp 5446 89
imp 252 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5455 5035
imp 5431 5456
imp 3393 5457
all 5458
all 5459
spec 5062 17 5063
spec 5460 117 5461
spec 5427 5 5462
spec 5394 1 5463
mp 2165 5464 5070
mp 2016 5465 2009
mp 4866 5466 2009
mp 1368 5467 2009
mp 113 5366 5468
mp 1765 5469 2009
intro 5470
mp 1770 5471 5146
intro 5472
mp 1765 5473 5154
intro 5474
mp 1773 5475 5162
intro 5476
mp 1368 5477 5170
intro 5478
mp 1776 5479 2009
mp 3833 2009 5480
intro 5481
gen 5482
mp 1778 4830 5483
intro 5484
dne 5485
intro 5486
intro 5487
intro 5488
intro 5489
intro 5490
gen 5491
gen 5492
gen 5493
gen 5494
gen 5495
mp 1797 5360 5496
intro 5497
imp 197 126
imp 921 5499
spec 1627 5 2009
spec 5500 1 5501
= 1766 1288
imp 5503 89
all 5504
imp 5505 89
+ 1293 272
= 17 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5506 5512
imp 5513 89
imp 5514 89
imp 1285 5515
imp 5516 89
imp 5517 89
imp 252 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 1368 921
imp 5526 5527
imp 2025 5528
= 1493 272
imp 5530 89
all 5531
imp 5532 89
imp 2169 1517
all 5534
all 5535
imp 5536 5444
imp 5537 89
imp 5538 89
imp 252 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 1531 917
imp 5547 5548
imp 5533 5549
all 5550
= 2150 117
imp 5552 89
all 5553
imp 5554 89
imp 2938 2186
all 5556
all 5557
= 639 2943
imp 5559 89
all 5560
imp 5561 89
+ 2948 132
= 17 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 5562 5568
imp 5569 89
imp 5570 89
imp 5558 5571
imp 5572 89
imp 5573 89
imp 252 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 3011 917
imp 5582 5583
imp 5555 5584
all 5585
all 5586
imp 2346 917
imp 2799 5588
imp 137 5589
all 5590
all 5591
all 5592
spec 1221 132 2009
spec 5593 117 5594
spec 5587 17 5595
spec 5551 5 5596
spec 5529 1 5597
mp 137 5598 2009
mp 1200 5599 2009
mp 1214 5600 2009
mp 917 5502 5601
spec 3234 1 3235
imp 1368 322
mp 1752 4776 2009
spec 4775 17 5605
spec 5604 1 5606
mp 1214 5607 2009
mp 322 5603 5608
subst 1944 1 0 2009 3583
mp 3226 5609 5610
intro 5611
mp 197 5602 5612
intro 5613
intro 5614
intro 5615
intro 5616
gen 5617
gen 5618
gen 5619
gen 5620
gen 5621
mp 1761 5498 5622
intro 5623
mp 1739 2009 2009
intro 5625
intro 5626
mp 1741 2009 5627
intro 5628
dne 5629
mp 1736 2009 2009
intro 5631
intro 5632
mp 1738 5630 5633
intro 5634
dne 5635
mp 1470 5636 2009
mp 318 5637 2009
intro 5638
intro 5639
intro 5640
gen 5641
gen 5642
gen 5643
mp 1748 5624 5644
intro 5645
imp 1576 1959
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 1377 1588
imp 1542 5652
imp 5653 89
imp 5651 5654
imp 5655 89
imp 5656 89
imp 1885 5657
imp 5658 89
imp 5659 89
imp 1561 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 2026
imp 1404 1223
imp 1405 1223
imp 1173 1357
imp 5669 89
imp 5670 89
imp 252 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
= 52 17
imp 5680 89
imp 5679 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
= 1418 51
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 2724 5691
imp 1417 5692
imp 5693 89
imp 5686 5694
imp 5695 89
imp 5696 89
imp 5668 5697
imp 5698 89
imp 5699 89
imp 5667 5700
imp 5701 89
imp 1338 1340
imp 1223 1340
imp 1313 1408
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5709 1686
imp 5710 89
imp 5711 89
imp 5704 5712
imp 5713 89
imp 5714 89
imp 5703 5715
imp 5716 89
imp 3011 1578
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 1543 3635
imp 2161 5723
imp 5724 89
imp 5722 5725
imp 5726 89
imp 5727 89
imp 1562 5728
imp 5729 89
imp 5730 89
imp 2999 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 2032
all 5737
imp 5717 5738
imp 2346 4153
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 3929 2730
imp 2311 5745
imp 5746 89
imp 5744 5747
imp 5748 89
imp 5749 89
imp 4152 5750
imp 5751 89
imp 5752 89
imp 2305 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5758 1612
all 5759
imp 5662 5760
all 5761
imp 3011 1408
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 1224 3635
imp 2161 5768
imp 5769 89
imp 5767 5770
imp 5771 89
imp 5772 89
imp 1407 5773
imp 5774 89
imp 5775 89
imp 2999 5776
imp 5777 89
imp 2476 1578
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 1543 2769
imp 2441 5784
imp 5785 89
imp 5783 5786
imp 5787 89
imp 5788 89
imp 1562 5789
imp 5790 89
imp 5791 89
imp 2435 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
imp 5797 1612
all 5798
imp 5778 5799
all 5800
all 5801
spec 1618 117 2009
spec 5802 5 5803
spec 5762 17 5804
spec 5739 51 5805
imp 1313 1647
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
= 1273 51
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
imp 197 5816
imp 1238 5817
imp 5818 89
imp 5811 5819
imp 5820 89
imp 5821 89
imp 4107 5822
imp 5823 89
imp 5824 89
imp 5703 5825
imp 5826 89
imp 5679 5827
imp 1238 5828
imp 1576 1647
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
= 1544 51
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 197 5839
imp 1542 5840
imp 5841 89
imp 5834 5842
imp 5843 89
imp 5844 89
imp 1645 5845
imp 5846 89
imp 5847 89
imp 1561 5848
imp 5849 89
imp 1914 5850
imp 1542 5851
all 5852
spec 1672 117 2009
spec 5853 17 5854
spec 5829 5 5855
mp 1417 5856 2009
mp 1083 5857 2009
mp 5702 5806 5858
spec 5666 1 5859
mp 1697 5860 2009
intro 5861
intro 5862
gen 5863
gen 5864
intro 5865
gen 5866
gen 5867
mp 1704 5646 5868
intro 5869
= 237 51
imp 5871 89
all 5872
imp 5873 89
spec 186 51 2009
imp 712 4784
imp 1417 5876
imp 113 4784
imp 1677 5878
all 5879
spec 130 236 2009
spec 5880 17 5881
spec 5877 51 5882
mp 1470 5883 2009
mp 1456 5884 2009
mp 5874 5875 5885
intro 5886
dne 5887
intro 5888
mp 1457 2009 5889
imp 1047 322
imp 1119 322
all 5892
spec 1623 17 2009
spec 4786 17 4787
mp 4780 5895 4789
mp 1470 5896 2009
mp 570 5894 5897
spec 5893 5 5898
spec 5891 1 5899
mp 865 5900 2009
mp 322 5603 5901
mp 3226 5902 5610
intro 5903
mp 196 5904 2009
intro 5905
dne 5906
intro 5907
mp 1645 2009 5908
imp 53 89
imp 865 5910
imp 5911 89
spec 1650 1 2009
mp 865 2009 2009
spec 53 1 2009
mp 53 5914 5915
intro 5916
mp 5912 5913 5917
intro 5918
mp 1652 2009 5919
= 17 51
= 51 17
= 51 1
imp 5923 89
imp 4784 5924
spec 194 51 2009
spec 5925 17 5926
mp 1470 5927 2009
subst 2026 17 51 2009 2063
mp 5922 5928 5929
intro 5930
spec 1643 17 2009
mp 1656 5932 2009
mp 5921 5931 5933
intro 5934
intro 5935
intro 5936
mp 1659 5920 5937
intro 5938
mp 1662 5909 5939
intro 5940
mp 1665 5890 5941
intro 5942
intro 5943
intro 5944
gen 5945
gen 5946
gen 5947
mp 1673 5870 5948
intro 5949
spec 1637 1 2009
spec 1636 51 5951
mp 1642 5952 2009
spec 92 1 2009
mp 92 5953 5954
intro 5955
gen 5956
mp 1644 5950 5957
intro 5958
imp 357 2010
imp 126 5960
spec 219 5 2009
spec 5961 1 5962
mp 917 5502 2009
mp 197 5964 2009
mp 113 5963 5965
spec 1626 5 3896
mp 361 5967 2009
mp 2724 5968 2009
mp 209 5966 5969
mp 109 2009 5970
intro 5971
subst 1612 5 0 2009 4497
subst 109 0 5 5973 2009
intro 5974
= 48 17
imp 5976 89
all 5977
imp 5978 89
spec 1633 5 2009
subst 493 1 0 2009 2009
mp 5979 5980 5981
mp 1405 5975 5982
subst 1944 1 5 5983 3583
mp 109 2009 5984
intro 5985
mp 197 5972 5986
intro 5987
dne 5988
mp 109 2009 5989
intro 5990
subst 2010 0 1 5610 2009
intro 5992
spec 1633 1 2009
subst 361 5 0 2009 2009
mp 1632 5994 5995
mp 196 5993 5996
mp 109 2009 5997
intro 5998
mp 2724 5991 5999
intro 6000
dne 6001
intro 6002
intro 6003
gen 6004
gen 6005
mp 1638 5959 6006
intro 6007
spec 49 1 2009
* 0 5
= 1 6010
refl 48
law 6012
subst 6011 48 5 2009 6013
subst 2010 48 0 6009 6014
mp 1405 2009 6015
intro 6016
gen 6017
mp 1631 2009 6018
intro 6019
dne 6020
intro 6021
gen 6022
mp 1634 6008 6023
intro 6024
+ 153 1
= 6026 17
imp 6027 89
all 6028
imp 6029 89
= 118 153
imp 6031 89
all 6032
imp 6033 89
= 133 151
imp 6035 89
all 6036
imp 6037 89
= 152 5
imp 6039 89
all 6040
imp 6041 89
imp 6042 712
imp 6038 6043
imp 113 2061
imp 3449 6045
all 6046
spec 130 17 2009
spec 6047 70 6048
spec 6044 5 6049
* 132 5
= 133 6051
imp 6052 89
all 6053
imp 6054 89
imp 322 6055
spec 352 17 2009
spec 6056 1 6057
spec 3229 1 3230
mp 102 6059 4499
subst 196 0 1 2009 3269
mp 196 2009 6061
intro 6062
mp 3227 6060 6063
mp 322 6058 6064
mp 6034 6050 6065
= 153 1
imp 6067 6042
spec 115 70 2009
spec 6068 5 6069
mp 914 6070 2009
mp 6030 6066 6071
intro 6072
* 17 0
mul0 17
law 6075
= 153 331
refl 70
law 6078
subst 6077 1 0 2009 6079
subst 6067 6074 0 6076 6080
= 1 153
subst 6082 70 5 2009 6079
subst 2010 70 0 6081 6083
mp 1405 2009 6084
intro 6085
mp 197 6073 6086
mp 122 2009 6087
intro 6088
gen 6089
mp 916 2009 6090
intro 6091
dne 6092
intro 6093
intro 6094
gen 6095
gen 6096
mp 1628 6025 6097
intro 6098
imp 997 322
all 6100
imp 1621 6101
all 6102
imp 969 322
all 6104
ind 1621
imp 256 850
all 6107
all 6108
imp 6109 958
imp 6110 89
imp 6111 89
imp 252 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 6120 970
spec 972 5 2009
spec 6121 1 6122
mp 969 6123 2009
subst 1944 1 51 6124 3583
spec 97 51 2009
subst 322 51 1 6125 6126
intro 6127
gen 6128
mp 6105 6106 6129
= 174 1286
imp 6131 89
all 6132
imp 6133 89
imp 6134 1017
all 6135
all 6136
s 640
* 6138 5
s 6139
= 742 6140
imp 6141 89
all 6142
imp 6143 89
* 1 6140
+ 6145 117
= 17 6146
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
imp 6144 6151
imp 6152 89
imp 6153 89
imp 6137 6154
imp 6155 89
imp 6156 89
imp 252 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
* 1 132
= 5 6166
imp 6167 89
imp 5679 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6165 6173
imp 870 1105
all 6175
all 6176
imp 6177 986
imp 6178 89
imp 6179 89
imp 252 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
= 5 4851
imp 6189 89
imp 1269 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6188 6195
all 6196
spec 1058 17 2009
spec 6197 5 6198
spec 6174 1 6199
mp 997 6200 2009
mp 1049 2009 2009
intro 6202
intro 6203
mp 1051 2009 6204
intro 6205
dne 6206
subst 1612 5 1048 6207 4497
spec 329 1 2009
spec 328 117 6209
imp 5679 322
spec 6211 1 2009
mp 1047 2009 2009
intro 6213
intro 6214
mp 1051 2009 6215
intro 6216
dne 6217
mp 1047 6212 6218
mp 322 6210 6219
mp 437 6220 2009
subst 322 1048 5 6208 6221
mp 318 2009 6222
intro 6223
gen 6224
mp 1054 6201 6225
intro 6226
dne 6227
intro 6228
gen 6229
intro 6230
gen 6231
mp 6103 6130 6232
intro 6233
gen 6234
mp 1624 6099 6235
intro 6236
imp 2156 1223
= 1369 589
imp 6239 89
imp 4284 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
= 3630 17
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
imp 3929 6250
imp 2161 6251
imp 6252 89
imp 6245 6253
imp 6254 89
imp 6255 89
imp 6238 6256
imp 6257 89
imp 6258 89
imp 4270 6259
imp 6260 89
imp 2217 4153
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 4161
imp 6267 89
imp 6268 89
imp 2157 6269
imp 6270 89
imp 6271 89
imp 2155 6272
imp 6273 89
= 17 132
imp 6274 6275
imp 6261 6276
imp 2306 1340
= 1048 596
imp 6279 89
imp 4324 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
= 2725 117
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
imp 3955 6290
imp 2311 6291
imp 6292 89
imp 6285 6293
imp 6294 89
imp 6295 89
imp 6278 6296
imp 6297 89
imp 6298 89
imp 4310 6299
imp 6300 89
imp 4000 89
imp 2346 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 3955 2730
imp 2311 6308
imp 6309 89
imp 6307 6310
imp 6311 89
imp 6312 89
imp 2307 6313
imp 6314 89
imp 6315 89
imp 2305 6316
imp 6317 89
imp 6318 1600
imp 6301 6319
all 6320
imp 2434 1499
imp 2436 1499
imp 2169 2462
all 6324
all 6325
imp 6326 2206
imp 6327 89
imp 6328 89
imp 252 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
= 1048 767
imp 6338 89
imp 6337 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
= 2764 117
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 3983 6349
imp 2441 6350
imp 6351 89
imp 6344 6352
imp 6353 89
imp 6354 89
imp 6323 6355
imp 6356 89
imp 6357 89
imp 6322 6358
imp 6359 89
= 64 767
imp 6361 89
imp 2476 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 3983 2769
imp 2441 6368
imp 6369 89
imp 6367 6370
imp 6371 89
imp 6372 89
imp 2437 6373
imp 6374 89
imp 6375 89
imp 2435 6376
imp 6377 89
imp 6378 3444
imp 6360 6379
all 6380
all 6381
imp 2549 1340
imp 3388 1340
imp 1282 2571
all 6385
all 6386
imp 6387 1302
imp 6388 89
imp 6389 89
imp 252 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
= 1048 800
imp 6399 89
imp 6398 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 3388 89
= 2805 117
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
imp 6406 6411
imp 2554 6412
imp 6413 89
imp 6405 6414
imp 6415 89
imp 6416 89
imp 6384 6417
imp 6418 89
imp 6419 89
imp 6383 6420
imp 6421 89
= 64 800
imp 6423 89
imp 2585 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6406 2810
imp 2554 6430
imp 6431 89
imp 6429 6432
imp 6433 89
imp 6434 89
imp 3489 6435
imp 6436 89
imp 6437 89
imp 2550 6438
imp 6439 89
imp 6440 1600
imp 6422 6441
all 6442
all 6443
all 6444
imp 2843 1340
imp 1282 2861
all 6447
all 6448
imp 6449 1302
imp 6450 89
imp 6451 89
imp 252 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 6460 1533
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
= 2885 117
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 1543 6470
imp 2884 6471
imp 6472 89
imp 6465 6473
imp 6474 89
imp 6475 89
imp 1500 6476
imp 6477 89
imp 6478 89
imp 6446 6479
imp 6480 89
imp 2875 1578
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 1543 2890
imp 2884 6487
imp 6488 89
imp 6486 6489
imp 6490 89
imp 6491 89
imp 1562 6492
imp 6493 89
imp 6494 89
imp 2844 6495
imp 6496 89
imp 6497 1600
imp 6481 6498
all 6499
all 6500
all 6501
all 6502
spec 1607 272 2009
spec 6503 132 6504
spec 6445 5 6505
spec 6382 1 6506
spec 6321 117 6507
spec 6277 17 6508
mp 1599 6509 2009
mp 1560 6510 2009
mp 2017 2009 6511
intro 6512
gen 6513
mp 1610 2009 6514
intro 6515
dne 6516
intro 6517
gen 6518
intro 6519
gen 6520
gen 6521
gen 6522
gen 6523
mp 1619 6237 6524
intro 6525
= 132 1
imp 1765 6527
imp 2061 6528
spec 219 117 2009
spec 6529 5 6530
= 59 589
imp 6532 89
all 6533
imp 6534 89
imp 1531 6535
all 6536
imp 6537 1319
imp 1319 6537
imp 6539 89
imp 6538 6540
imp 1576 1577
all 6542
imp 4284 3972
all 6544
= 59 596
imp 6546 89
all 6547
imp 6548 89
imp 2217 6549
all 6550
= 1334 117
imp 6552 89
all 6553
imp 6554 89
imp 6551 6555
imp 6555 6551
imp 6557 89
imp 6556 6558
imp 6559 89
imp 3635 6560
imp 6545 6561
imp 3929 6562
imp 2161 6563
all 4001
imp 3299 2915
all 6566
imp 6567 2041
imp 2041 6567
imp 6569 89
imp 6568 6570
imp 6571 89
imp 2730 6572
imp 6565 6573
imp 3955 6574
imp 2311 6575
all 6576
all 4026
imp 3361 574
all 6579
= 2150 17
imp 6581 89
all 6582
imp 6583 89
imp 6580 6584
imp 6584 6580
imp 6586 89
imp 6585 6587
imp 6588 89
imp 2769 6589
imp 6578 6590
imp 1224 6591
imp 2441 6592
all 6593
all 6594
imp 2585 1270
all 6596
imp 6398 574
all 6598
imp 6599 1319
imp 1319 6599
imp 6601 89
imp 6600 6602
imp 6603 89
imp 2810 6604
imp 6597 6605
imp 1224 6606
imp 2554 6607
all 6608
all 6609
all 6610
spec 1332 272 2009
spec 6611 117 6612
spec 6595 132 6613
spec 6577 5 6614
spec 6564 1 6615
mp 1542 6616 3892
mp 1543 6617 2009
imp 4284 4153
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6623 4161
imp 6624 89
imp 6625 89
imp 6238 6626
imp 6627 89
imp 6628 89
imp 4270 6629
imp 6630 89
imp 6631 6545
imp 6318 6565
all 6633
imp 2780 6578
all 6635
all 6636
spec 1439 272 2009
spec 6637 132 6638
spec 6634 5 6639
spec 6632 1 6640
mp 1599 6641 2009
mp 6543 6618 6642
imp 6631 4160
imp 6318 6309
all 6645
imp 2780 2771
all 6647
all 6648
spec 1444 272 2009
spec 6649 132 6650
spec 6646 5 6651
spec 6644 1 6652
mp 1599 6653 2009
mp 1542 6654 3892
mp 1543 6655 2009
mp 1588 6643 6656
mp 6538 2009 2009
intro 6658
intro 6659
mp 6541 6657 6660
intro 6661
dne 6662
imp 6274 6551
imp 2346 2915
all 6665
imp 6318 6666
all 6667
imp 2476 574
all 6669
imp 2780 6670
all 6671
all 6672
spec 1451 272 2009
spec 6673 132 6674
spec 6668 117 6675
spec 6664 17 6676
mp 1560 6677 2009
mp 6537 6663 6678
mp 1319 6531 6679
imp 1576 6535
all 6681
imp 6682 3111
imp 3111 6682
imp 6684 89
imp 6683 6685
imp 1531 1532
all 6687
all 3973
imp 4284 6549
all 6690
= 118 272
imp 6692 89
all 6693
imp 6694 89
imp 6691 6695
imp 6695 6691
imp 6697 89
imp 6696 6698
imp 6699 89
imp 3635 6700
imp 6689 6701
imp 3929 6702
imp 2161 6703
imp 4324 2915
all 6705
imp 6706 1319
imp 1319 6706
imp 6708 89
imp 6707 6709
imp 6710 89
imp 2730 6711
imp 6565 6712
imp 3955 6713
imp 2311 6714
all 6715
imp 6337 574
all 6717
imp 6718 3449
imp 3449 6718
imp 6720 89
imp 6719 6721
imp 6722 89
imp 2769 6723
imp 6578 6724
imp 1224 6725
imp 2441 6726
all 6727
all 6728
spec 6611 5 6612
spec 6729 132 6730
spec 6716 117 6731
spec 6704 17 6732
mp 1542 6733 3892
mp 1543 6734 2009
imp 6274 6689
spec 6634 117 6639
spec 6736 17 6737
mp 1560 6738 2009
mp 6688 6735 6739
imp 6274 4160
spec 6646 117 6651
spec 6741 17 6742
mp 1560 6743 2009
mp 1542 6744 3892
mp 1543 6745 2009
mp 1549 6740 6746
mp 6683 2009 2009
intro 6748
intro 6749
mp 6686 6747 6750
intro 6751
dne 6752
imp 6631 6691
spec 6668 5 6675
spec 6754 1 6755
mp 1599 6756 2009
mp 6682 6753 6757
mp 3111 6680 6758
mp 1600 2009 6759
intro 6760
imp 1576 1461
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 4076
imp 6767 89
imp 6768 89
imp 1459 6769
imp 6770 89
imp 6771 89
imp 1561 6772
imp 6773 89
imp 4284 1461
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 6779 4093
imp 6780 89
imp 6781 89
imp 4051 6782
imp 6783 89
imp 6784 89
imp 4270 6785
imp 6786 89
imp 6787 1223
imp 2346 1461
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 1471 2730
imp 2311 6794
imp 6795 89
imp 6793 6796
imp 6797 89
imp 6798 89
imp 1459 6799
imp 6800 89
imp 6801 89
imp 2305 6802
imp 6803 89
imp 6804 1405
all 6805
spec 1486 272 2009
spec 6806 5 6807
spec 6788 1 6808
imp 4284 4109
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 197 6250
imp 2161 6815
imp 6816 89
imp 6814 6817
imp 6818 89
imp 6819 89
imp 4553 6820
imp 6821 89
imp 6822 89
imp 4270 6823
imp 6824 89
subst 6825 132 0 2009 2009
mp 6774 6809 6826
subst 1612 5 0 6827 4497
= 1048 0
imp 6829 89
imp 1531 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 1471 1549
imp 1542 6836
imp 6837 89
imp 6835 6838
imp 6839 89
imp 6840 89
imp 4068 6841
imp 6842 89
imp 6843 89
imp 1498 6844
imp 6845 89
imp 1458 1499
imp 2217 1461
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 6852 4093
imp 6853 89
imp 6854 89
imp 6847 6855
imp 6856 89
imp 6857 89
imp 2155 6858
imp 6859 89
imp 6860 1499
spec 6806 117 6807
spec 6861 17 6862
imp 196 1499
= 6166 5
imp 6865 89
imp 2217 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
= 3630 132
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
imp 197 6876
imp 2161 6877
imp 6878 89
imp 6871 6879
imp 6880 89
imp 6881 89
imp 6864 6882
imp 6883 89
imp 6884 89
imp 2155 6885
imp 6886 89
subst 6887 132 0 2009 2009
mp 6846 6863 6888
subst 6527 0 5 6828 6889
mp 1600 2009 6890
intro 6891
mp 1543 6761 6892
intro 6893
dne 6894
mp 1600 2009 6895
intro 6896
imp 6631 4270
imp 6318 2305
all 6899
imp 2780 2435
all 6901
all 6902
spec 1491 272 2009
spec 6903 132 6904
spec 6900 5 6905
spec 6898 1 6906
mp 1599 6907 2009
mp 1497 6908 2009
subst 1612 5 0 6909 4497
imp 6274 2155
spec 6900 117 6905
spec 6911 17 6912
mp 1560 6913 2009
mp 1497 6914 2009
subst 6527 0 5 6910 6915
mp 1600 2009 6916
intro 6917
mp 3883 6897 6918
intro 6919
dne 6920
intro 6921
intro 6922
gen 6923
gen 6924
gen 6925
gen 6926
gen 6927
gen 6928
mp 1608 6526 6929
intro 6930
mp 1404 2009 2009
intro 6932
mp 1425 2009 2009
intro 6934
intro 6935
mp 1427 2009 6936
intro 6937
dne 6938
mp 1425 6933 6939
intro 6940
mp 1413 2009 2009
intro 6942
intro 6943
mp 1427 2009 6944
intro 6945
dne 6946
mp 1413 6941 6947
intro 6948
mp 1428 2009 2009
intro 6950
intro 6951
mp 1430 2009 6952
intro 6953
dne 6954
mp 1428 6949 6955
intro 6956
mp 1407 2009 2009
intro 6958
intro 6959
mp 1430 2009 6960
intro 6961
dne 6962
mp 1407 6957 6963
intro 6964
mp 1431 2009 2009
intro 6966
intro 6967
mp 1433 2009 6968
intro 6969
dne 6970
mp 1431 6965 6971
intro 6972
mp 1406 2009 2009
intro 6974
intro 6975
mp 1433 2009 6976
intro 6977
dne 6978
mp 1406 6973 6979
intro 6980
mp 1434 6981 2009
intro 6982
intro 6983
gen 6984
gen 6985
gen 6986
gen 6987
mp 1492 6931 6988
intro 6989
mp 1458 2009 3269
intro 6991
mp 1474 2009 2009
intro 6993
intro 6994
mp 1476 2009 6995
intro 6996
dne 6997
mp 1474 6992 6998
intro 6999
mp 1466 2009 2009
intro 7001
intro 7002
mp 1476 2009 7003
intro 7004
dne 7005
mp 1466 7000 7006
intro 7007
mp 1477 2009 2009
intro 7009
intro 7010
mp 1479 2009 7011
intro 7012
dne 7013
mp 1477 7008 7014
intro 7015
mp 1459 2009 2009
intro 7017
intro 7018
mp 1479 2009 7019
intro 7020
dne 7021
mp 1459 7016 7022
intro 7023
mp 1480 2009 2009
intro 7025
intro 7026
mp 1482 2009 7027
intro 7028
dne 7029
mp 1480 7024 7030
intro 7031
mp 1457 2009 2009
intro 7033
intro 7034
mp 1482 2009 7035
intro 7036
dne 7037
mp 1457 7032 7038
intro 7039
mp 1483 7040 2009
intro 7041
gen 7042
gen 7043
gen 7044
mp 1487 6990 7045
intro 7046
spec 572 5 2009
imp 1368 1370
imp 1560 7049
imp 2217 6240
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 6253
imp 7056 89
imp 7057 89
imp 2157 7058
imp 7059 89
imp 7060 89
imp 2155 7061
imp 7062 89
imp 1531 1577
imp 7063 7064
all 7065
imp 3037 3949
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 7071 3963
imp 7072 89
imp 7073 89
imp 4351 7074
imp 7075 89
imp 7076 89
imp 3025 7077
imp 7078 89
imp 3011 3972
imp 7079 7080
all 7081
all 7082
imp 3690 1371
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 1377 3988
imp 2441 7089
imp 7090 89
imp 7088 7091
imp 7092 89
imp 7093 89
imp 1341 7094
imp 7095 89
imp 7096 89
imp 3675 7097
imp 7098 89
imp 2346 1270
imp 7099 7100
all 7101
all 7102
all 7103
spec 1399 132 2009
spec 7104 117 7105
spec 7083 17 7106
spec 7066 5 7107
spec 7050 1 7108
mp 1393 7109 2009
mp 1214 7110 2009
mp 1270 7048 7111
intro 7112
intro 7113
gen 7114
intro 7115
gen 7116
gen 7117
gen 7118
gen 7119
mp 1452 7047 7120
intro 7121
mp 1417 2009 2009
mp 1224 7123 2009
intro 7124
mp 1425 7125 6939
intro 7126
mp 1413 7127 6947
intro 7128
mp 1428 7129 6955
intro 7130
mp 1407 7131 6963
intro 7132
mp 1431 7133 6971
intro 7134
mp 1406 7135 6979
intro 7136
mp 1434 7137 2009
intro 7138
intro 7139
intro 7140
gen 7141
gen 7142
gen 7143
gen 7144
mp 1445 7122 7145
intro 7146
intro 7111
gen 7148
intro 7149
gen 7150
gen 7151
gen 7152
gen 7153
mp 1440 7147 7154
intro 7155
* 5 17
= 7157 132
imp 1344 1189
imp 7159 89
imp 7160 89
imp 252 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
imp 1520 5411
imp 7170 89
imp 7171 89
imp 252 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 1531 109
imp 7180 7181
imp 2189 5444
imp 7183 89
imp 7184 89
imp 252 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 2217 109
imp 7193 7194
all 7195
imp 2335 1072
imp 7197 89
imp 7198 89
imp 252 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 2346 109
imp 7207 7208
all 7209
all 7210
spec 1088 272 2009
spec 7211 117 7212
spec 7196 1 7213
spec 7182 5 7214
mp 1368 7215 2009
mp 7169 7216 2009
subst 1532 1 5 7217 2009
intro 7218
mp 1370 2009 2009
intro 7220
intro 7221
mp 1372 2009 7222
intro 7223
dne 7224
mp 1370 7219 7225
intro 7226
mp 1372 2009 5167
intro 7228
dne 7229
mp 1368 7227 7230
intro 7231
mp 1373 7232 2009
mp 7158 2009 7233
intro 7234
gen 7235
mp 1375 2009 7236
intro 7237
dne 7238
intro 7239
mp 1384 2009 2009
intro 7241
intro 7242
mp 1386 2009 7243
intro 7244
dne 7245
mp 1384 7240 7246
intro 7247
mp 1376 2009 2009
intro 7249
intro 7250
mp 1386 2009 7251
intro 7252
dne 7253
mp 1376 7248 7254
intro 7255
mp 1387 2009 2009
intro 7257
intro 7258
mp 1389 2009 7259
intro 7260
dne 7261
mp 1387 7256 7262
intro 7263
mp 1341 2009 2009
intro 7265
intro 7266
mp 1389 2009 7267
intro 7268
dne 7269
mp 1341 7264 7270
intro 7271
mp 1390 2009 2009
intro 7273
intro 7274
mp 1392 2009 7275
intro 7276
dne 7277
mp 1390 7272 7278
intro 7279
mp 1339 2009 2009
intro 7281
intro 7282
mp 1392 2009 7283
intro 7284
dne 7285
mp 1339 7280 7286
intro 7287
mp 1393 7288 2009
intro 7289
intro 7290
gen 7291
gen 7292
gen 7293
gen 7294
gen 7295
mp 1400 7156 7296
intro 7297
imp 5536 2206
imp 7299 89
imp 7300 89
imp 252 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
all 7310
spec 2698 132 2699
* 4836 1
= 7313 272
imp 7314 89
all 7315
imp 7316 89
* 17 117
= 7313 7318
imp 7319 89
all 7320
imp 7321 89
* 4874 1
= 7323 153
imp 7324 89
all 7325
imp 7326 89
imp 7327 2729
imp 1224 7328
* 151 1
= 7330 6051
imp 7331 89
all 7332
imp 7333 89
imp 7334 917
imp 1377 7335
all 7336
spec 1233 5 2009
spec 7337 589 7338
spec 7329 17 7339
spec 49 17 2009
subst 6829 0 5 5973 7341
= 1 7318
refl 7157
law 7344
subst 7343 7157 132 2009 7345
subst 3450 7157 0 7342 7346
mp 1499 2009 7347
intro 7348
mp 2724 7340 7349
= 7323 5
imp 7351 89
all 7352
imp 7353 89
subst 7354 132 7157 7346 2009
mp 7322 7350 7355
mp 3933 2009 7356
intro 7357
= 7313 5
imp 7359 89
all 7360
imp 7361 89
= 7323 17
imp 7363 89
all 7364
imp 7365 89
imp 917 7354
imp 7366 7367
* 4916 1
= 7369 17
imp 7370 89
all 7371
imp 7372 89
= 7369 5
imp 7374 89
all 7375
imp 7376 89
imp 917 7377
imp 7373 7378
all 7379
spec 925 927 2009
spec 7380 1 7381
spec 7368 132 7382
imp 4870 1517
all 7384
all 7385
= 4918 4879
imp 7387 89
all 7388
imp 7389 89
+ 4884 4916
= 17 7391
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
imp 7390 7396
imp 7397 89
imp 7398 89
imp 7386 7399
imp 7400 89
imp 7401 89
imp 252 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
= 639 589
imp 7411 89
all 7412
imp 7413 89
= 1766 596
imp 7415 89
all 7416
imp 7417 89
imp 4912 2186
all 7419
all 7420
* 272 1239
s 7422
+ 7423 1
= 7424 4921
imp 7425 89
all 7426
imp 7427 89
+ 4926 7422
= 17 7429
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
imp 7428 7434
imp 7435 89
imp 7436 89
imp 7421 7437
imp 7438 89
imp 7439 89
imp 252 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 5558 2957
imp 7449 89
imp 7450 89
imp 252 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 7459 7354
imp 7448 7460
imp 7418 7461
= 2120 767
imp 7463 89
all 7464
imp 7465 89
imp 4958 2332
all 7467
all 7468
imp 7469 4978
imp 7470 89
imp 7471 89
imp 252 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 3330 2332
all 7481
all 7482
imp 7483 3350
imp 7484 89
imp 7485 89
imp 252 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 7494 917
imp 7480 7495
imp 7466 7496
all 7497
imp 5003 2462
all 7499
all 7500
imp 7501 5023
imp 7502 89
imp 7503 89
imp 252 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 2476 917
imp 7512 7513
imp 4998 7514
all 7515
all 7516
imp 3126 1189
imp 7518 89
imp 7519 89
imp 252 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
imp 2585 917
imp 7528 7529
imp 137 7530
all 7531
all 7532
all 7533
spec 1221 589 2009
spec 7534 376 7535
spec 7517 272 7536
spec 7498 927 7537
spec 7462 1 7538
= 1493 132
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
spec 3889 117 3890
mp 7544 7545 2009
mp 7414 7539 7546
imp 3773 1189
imp 7548 89
imp 7549 89
imp 252 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
= 5106 4921
imp 7559 89
all 7560
imp 7561 89
+ 4926 5104
= 17 7563
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
imp 7562 7568
imp 7569 89
imp 7570 89
imp 7421 7571
imp 7572 89
imp 7573 89
imp 252 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 3621 7582
imp 870 2332
all 7584
all 7585
* 117 1501
s 7587
+ 7588 1
= 7589 879
imp 7590 89
all 7591
imp 7592 89
+ 884 7587
= 17 7594
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 7593 7599
imp 7600 89
imp 7601 89
imp 7586 7602
imp 7603 89
imp 7604 89
imp 252 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 2393 7613
all 7614
spec 907 589 2009
spec 7615 117 7616
spec 7583 5 7617
mp 7558 7618 2009
mp 7410 7547 7619
mp 7309 7620 2009
mp 7362 7383 7621
imp 7459 6535
spec 7623 1 2009
mp 7309 7624 2009
mp 445 7622 7625
mp 7317 7358 7626
intro 7627
imp 3621 1532
spec 7629 5 2009
mp 7558 7630 2009
mp 7158 7628 7631
mp 89 2009 7632
intro 7633
gen 7634
mp 7311 7312 7635
intro 7636
dne 7637
mp 89 2009 7638
intro 7639
gen 7640
mp 4247 4248 7641
intro 7642
dne 7643
intro 7644
dne 7645
intro 7646
mp 1320 2009 7647
imp 3784 89
all 7649
spec 2698 17 2699
= 70 272
imp 7652 89
all 7653
imp 7654 89
= 1418 17
imp 7656 89
all 7657
imp 7658 89
imp 917 1422
imp 7659 7660
all 7661
spec 925 5 2009
spec 7662 1 7663
spec 923 132 7664
= 2150 272
imp 7666 89
all 7667
imp 7668 89
= 1766 2943
imp 7670 89
all 7671
imp 7672 89
+ 2948 272
= 17 7674
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 7673 7679
imp 7680 89
imp 7681 89
imp 5558 7682
imp 7683 89
imp 7684 89
imp 252 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 3621 921
imp 7693 7694
imp 7669 7695
= 2300 589
imp 7697 89
all 7698
imp 7699 89
= 639 3336
imp 7701 89
all 7702
imp 7703 89
+ 3341 132
= 17 7705
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
imp 7704 7710
imp 7711 89
imp 7712 89
imp 7483 7713
imp 7714 89
imp 7715 89
imp 252 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 2716 917
imp 7724 7725
imp 7700 7726
all 7727
= 174 2316
imp 7729 89
all 7730
imp 7731 89
imp 7732 2462
all 7733
all 7734
* 4999 5
s 7736
= 639 7737
imp 7738 89
all 7739
imp 7740 89
* 1 7737
+ 7742 132
= 17 7743
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
imp 7741 7748
imp 7749 89
imp 7750 89
imp 7735 7751
imp 7752 89
imp 7753 89
imp 252 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
imp 7762 7513
imp 3488 7763
all 7764
all 7765
spec 7534 272 7535
spec 7766 117 7767
spec 7728 5 7768
spec 7696 1 7769
mp 7543 7770 2009
mp 5547 7771 2009
mp 3784 7772 2009
mp 917 7665 7773
spec 443 17 2009
spec 7629 1 2009
mp 3784 7776 2009
mp 1370 7775 7777
intro 7778
mp 445 7774 7779
mp 7655 2009 7780
intro 7781
gen 7782
mp 7650 7651 7783
intro 7784
dne 7785
intro 7786
gen 7787
intro 7788
mp 1321 7648 7789
intro 7790
intro 7791
intro 7792
intro 7793
intro 7794
gen 7795
gen 7796
gen 7797
gen 7798
gen 7799
mp 1333 7298 7800
intro 7801
spec 333 1 2009
= 132 198
imp 7804 89
all 7805
spec 203 117 2009
mp 1377 7807 2009
= 153 17
* 153 198
= 7810 225
* 151 198
* 117 198
= 7812 7813
= 151 117
imp 7814 7815
* 1128 198
= 7817 226
= 1128 5
imp 7818 7819
all 7820
spec 234 153 2009
spec 7821 17 7822
spec 7816 1 7823
= 7330 331
* 151 272
= 7826 1
* 132 117
* 7828 5
* 17 132
* 272 132
* 7831 17
= 7832 1
= 1273 4851
spec 66 132 2009
spec 7834 17 7835
subst 7833 151 7830 7836 2009
* 117 132
* 5 7838
= 1 7832
* 7838 5
* 132 272
* 7842 17
= 7843 1
* 117 1721
* 17 272
* 132 7846
= 7847 1
* 1860 132
* 7830 1
* 17 1418
= 7850 7851
* 153 1
* 117 59
= 7853 7854
all 7855
spec 86 5 2009
spec 7856 117 7857
spec 7852 132 7858
* 153 132
= 7826 4851
= 1418 6166
spec 66 117 2009
spec 7862 5 7863
refl 7860
law 7865
subst 7861 153 1860 7864 7866
= 1 7826
* 132 70
= 7330 7869
* 272 5
* 7871 1
* 272 59
= 7872 7873
all 7874
spec 86 117 2009
spec 7875 5 7876
spec 7870 132 7877
subst 7868 7860 7845 7878 7866
subst 7848 7860 7849 7867 7879
subst 7848 7849 7839 7859 7880
* 117 6051
* 272 17
* 132 7883
= 7884 1418
spec 7834 5 7835
refl 7882
law 7887
subst 7885 6051 1721 7886 7888
* 7842 1
* 132 1273
= 7890 7891
spec 7875 132 7876
spec 7892 5 7893
subst 7844 7882 7845 7889 7894
subst 7844 7845 7839 7881 7895
= 7832 1369
spec 7834 117 7835
refl 7829
law 7899
subst 7897 7828 7838 7898 7900
subst 7833 7841 7839 7896 7901
subst 7840 7829 7839 7902 7900
subst 7827 7849 7839 7859 7867
subst 7827 7839 7829 7903 7904
subst 7827 7829 7830 7837 7905
subst 7825 132 198 2009 7906
mp 7811 7824 7907
mp 7809 2009 7908
intro 7909
gen 7910
mp 7806 7808 7911
intro 7912
dne 7913
mp 914 7803 7914
intro 7915
mp 335 2009 7916
intro 7917
gen 7918
mp 1228 2009 7919
intro 7920
dne 7921
intro 7922
intro 7923
gen 7924
gen 7925
gen 7926
mp 1234 7802 7927
intro 7928
= 1418 117
imp 7930 89
all 7931
imp 7932 89
imp 1520 5515
imp 7934 89
imp 7935 89
imp 252 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
* 589 117
s 7945
+ 7946 1
= 7947 1288
imp 7948 89
all 7949
imp 7950 89
+ 1293 7945
= 17 7952
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
imp 7951 7957
imp 7958 89
imp 7959 89
imp 1520 7960
imp 7961 89
imp 7962 89
imp 252 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
* 596 132
s 7972
+ 7973 1
= 7974 2192
imp 7975 89
all 7976
imp 7977 89
+ 2197 7972
= 17 7979
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
imp 7978 7984
imp 7985 89
imp 7986 89
imp 2189 7987
imp 7988 89
imp 7989 89
imp 252 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
= 6051 1
imp 2217 7999
imp 7998 8000
imp 3288 5571
imp 8002 89
imp 8003 89
imp 252 8004
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
imp 3299 109
imp 8012 8013
all 8014
imp 2476 109
imp 2838 8016
all 8017
all 8018
spec 1088 589 2009
spec 8019 132 8020
spec 8015 331 8021
spec 8001 17 8022
imp 588 2186
all 8024
all 8025
= 7974 5284
imp 8027 89
all 8028
imp 8029 89
+ 5289 7972
= 17 8031
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
imp 8030 8036
imp 8037 89
imp 8038 89
imp 8026 8039
imp 8040 89
imp 8041 89
imp 252 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
+ 1501 596
= 174 8051
imp 8052 89
all 8053
imp 8054 89
imp 8055 2186
all 8056
all 8057
* 596 117
s 8059
+ 8060 1
+ 800 272
s 8062
* 8063 5
s 8064
= 8061 8065
imp 8066 89
all 8067
imp 8068 89
* 1 8065
+ 8070 8059
= 17 8071
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
imp 8069 8076
imp 8077 89
imp 8078 89
imp 8058 8079
imp 8080 89
imp 8081 89
imp 252 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 3011 8090
+ 2170 589
= 174 8092
imp 8093 89
all 8094
imp 8095 89
imp 8096 2332
all 8097
all 8098
* 767 117
s 8100
+ 8101 1
+ 1239 132
s 8103
* 8104 5
s 8105
= 8102 8106
imp 8107 89
all 8108
imp 8109 89
* 1 8106
+ 8111 8100
= 17 8112
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
imp 8110 8117
imp 8118 89
imp 8119 89
imp 8099 8120
imp 8121 89
imp 8122 89
imp 252 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 2393 8131
all 8132
= 2120 2192
imp 8134 89
all 8135
imp 8136 89
+ 2197 589
= 17 8138
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 8137 8143
imp 8144 89
imp 8145 89
imp 5536 8146
imp 8147 89
imp 8148 89
imp 252 8149
imp 8150 89
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
+ 2316 589
= 174 8158
imp 8159 89
all 8160
imp 8161 89
imp 8162 2462
all 8163
all 8164
+ 1501 132
s 8166
* 8167 5
s 8168
= 1130 8169
imp 8170 89
all 8171
imp 8172 89
* 1 8169
+ 8174 1128
= 17 8175
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
imp 8173 8180
imp 8181 89
imp 8182 89
imp 8165 8183
imp 8184 89
imp 8185 89
imp 252 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
imp 2518 8194
all 8195
all 8196
imp 7459 8197
imp 1124 2571
all 8199
all 8200
imp 8201 1148
imp 8202 89
imp 8203 89
imp 252 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
imp 2621 8212
all 8213
all 8214
imp 2393 8215
all 8216
spec 1165 589 2009
spec 8217 272 8218
spec 8198 117 8219
mp 8157 8220 2009
spec 8133 5 8221
spec 8091 1 8222
mp 2087 8223 2009
subst 8050 552 132 2009 8224
mp 7971 8023 8225
mp 7944 8226 2009
= 331 331
= 1418 6051
imp 8229 89
spec 8230 1 2009
refl 331
law 8232
mp 8228 8231 8233
intro 8234
subst 1277 331 17 8227 8235
mp 7933 2009 8236
intro 8237
gen 8238
mp 2695 2700 8239
intro 8240
dne 8241
mp 335 2009 8242
intro 8243
gen 8244
mp 136 2009 8245
intro 8246
dne 8247
intro 8248
intro 8249
intro 8250
gen 8251
gen 8252
gen 8253
gen 8254
gen 8255
mp 1222 7929 8256
intro 8257
+ 767 866
= 174 8259
imp 8260 89
all 8261
imp 8262 89
imp 8263 1105
all 8264
all 8265
+ 589 638
s 8267
* 8268 5
s 8269
= 1130 8270
imp 8271 89
all 8272
imp 8273 89
* 1 8270
+ 8275 1128
= 17 8276
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
imp 8274 8281
imp 8282 89
imp 8283 89
imp 8266 8284
imp 8285 89
imp 8286 89
imp 252 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 6188 8295
all 8296
imp 1161 8297
all 8298
imp 256 1017
all 8300
all 8301
imp 8302 958
imp 8303 89
imp 8304 89
imp 252 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
+ 596 0
= 174 8314
imp 8315 89
all 8316
imp 8317 89
imp 8318 1017
all 8319
all 8320
s 7828
+ 8322 1
* 2672 5
s 8324
= 8323 8325
imp 8326 89
all 8327
imp 8328 89
* 1 8325
+ 8330 7828
= 17 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 8329 8336
imp 8337 89
imp 8338 89
imp 8321 8339
imp 8340 89
imp 8341 89
imp 252 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8313 8350
all 8351
ind 1161
+ 767 0
= 174 8354
imp 8355 89
all 8356
imp 8357 89
imp 8358 1105
all 8359
all 8360
* 3249 5
s 8362
= 742 8363
imp 8364 89
all 8365
imp 8366 89
* 1 8363
+ 8368 117
= 17 8369
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
imp 8367 8374
imp 8375 89
imp 8376 89
imp 8361 8377
imp 8378 89
imp 8379 89
imp 252 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
= 1 69
= 70 17
imp 5262 970
spec 972 117 2009
spec 8391 1 8392
mp 8313 8393 2009
subst 1944 1 51 8394 3583
spec 53 5 2009
subst 8390 51 1 8395 8396
refl 59
law 8398
subst 8389 59 5 8397 8399
imp 588 1105
all 8401
all 8402
= 1766 5284
imp 8404 89
all 8405
imp 8406 89
+ 5289 272
= 17 8408
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
imp 8407 8413
imp 8414 89
imp 8415 89
imp 8403 8416
imp 8417 89
imp 8418 89
imp 252 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
all 8425
imp 8426 89
+ 17 0
+ 117 0
= 1 8429
add0 17
law 8431
refl 8428
law 8433
subst 8430 8428 17 8432 8434
subst 8427 17 8428 8435 2009
subst 8388 5 59 8400 8436
intro 8437
gen 8438
mp 8352 8353 8439
imp 6134 1255
all 8441
all 8442
imp 8443 6154
imp 8444 89
imp 8445 89
imp 252 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
* 1 589
= 5 8455
imp 8456 89
imp 3784 8457
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
imp 8454 8462
imp 870 1517
all 8464
all 8465
imp 8466 986
imp 8467 89
imp 8468 89
imp 252 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
* 1 596
= 5 8478
imp 8479 89
imp 3011 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8477 8485
all 8486
spec 1058 132 2009
spec 8487 5 8488
spec 8463 1 8489
mp 6188 8490 2009
+ 800 1286
= 174 8492
imp 8493 89
all 8494
imp 8495 89
imp 8496 1255
all 8497
all 8498
* 589 132
s 8500
+ 8501 1
+ 596 640
s 8503
* 8504 5
s 8505
= 8502 8506
imp 8507 89
all 8508
imp 8509 89
* 1 8506
+ 8511 8500
= 17 8512
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
imp 8510 8517
imp 8518 89
imp 8519 89
imp 8499 8520
imp 8521 89
imp 8522 89
imp 252 8523
imp 8524 89
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
all 8529
imp 8530 89
+ 1239 2190
= 174 8532
imp 8533 89
all 8534
imp 8535 89
imp 8536 1517
all 8537
all 8538
s 8259
* 8540 5
s 8541
= 742 8542
imp 8543 89
all 8544
imp 8545 89
* 1 8542
+ 8547 117
= 17 8548
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
imp 8546 8553
imp 8554 89
imp 8555 89
imp 8539 8556
imp 8557 89
imp 8558 89
imp 252 8559
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
* 331 272
* 6051 589
= 8569 1
* 117 4851
* 132 927
= 8572 1418
subst 1612 5 4851 2009 4497
refl 8571
law 8575
subst 8573 4851 5 8574 8576
* 1 874
= 1 8572
= 8572 1
* 1048 272
* 1721 1
* 5 1418
= 8582 8583
spec 86 1 2009
spec 85 117 8585
spec 8584 272 8586
= 8569 8455
spec 7862 1 7863
refl 8568
law 8590
subst 8588 331 1048 8589 8591
= 1 8569
* 6051 1
* 132 59
= 8594 8595
spec 7875 1 7876
spec 8596 272 8597
subst 8593 8568 8571 8598 8591
subst 8580 8568 8581 8592 8599
subst 8580 8581 8578 8587 8600
subst 8579 8571 8578 8601 8576
subst 8570 8581 8578 8587 8592
subst 8570 8578 8571 8602 8603
subst 8570 8571 153 8577 8604
imp 588 1517
all 8606
all 8607
* 7972 800
s 8609
+ 8610 1
= 8611 5284
imp 8612 89
all 8613
imp 8614 89
+ 5289 8609
= 17 8616
imp 8617 89
all 8618
imp 8619 89
imp 8620 89
imp 8615 8621
imp 8622 89
imp 8623 89
imp 8608 8624
imp 8625 89
imp 8626 89
imp 252 8627
imp 8628 89
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
all 8633
imp 8634 89
s 138
+ 132 173
+ 272 117
s 8638
= 8639 1
+ 17 132
+ 51 8641
+ 272 376
= 1 8643
= 8643 1
+ 51 17
+ 132 8646
+ 51 117
+ 272 8648
= 8649 1
+ 51 138
+ 51 8638
= 8652 309
spec 2662 17 2663
refl 8651
law 8655
subst 8653 138 8641 8654 8656
+ 272 309
+ 51 1334
= 8658 8659
+ 589 8
+ 5 1493
= 8661 8662
all 8663
spec 34 132 2009
spec 8664 51 8665
spec 8660 17 8666
subst 8650 8651 8642 8657 8667
= 8643 1334
= 376 1
+ 17 51
+ 1 117
= 118 8672
spec 15 17 2009
spec 8673 51 8674
+ 117 51
= 1 8676
= 8676 1
s 8428
s 8429
= 8680 198
refl 8679
law 8682
subst 8681 8428 17 8432 8683
addS 17 0
law 8685
subst 8678 8679 173 8684 8686
refl 8671
law 8688
subst 8677 8671 173 8687 8689
subst 8670 8671 8646 8675 8690
refl 8637
law 8692
subst 8669 173 8646 8691 8693
subst 8645 8647 8642 8668 8694
subst 8644 8637 8642 8695 8693
+ 8641 51
+ 117 272
+ 8698 51
= 8699 1
+ 17 2659
+ 117 309
+ 51 118
= 8702 8703
+ 132 8
+ 5 133
= 8705 8706
all 8707
spec 34 17 2009
spec 8708 51 8709
spec 8704 132 8710
+ 17 2066
+ 117 2069
= 8713 118
refl 8712
law 8715
subst 8714 2066 2659 2664 8716
+ 8698 1
+ 117 1334
= 8718 8719
+ 132 5
+ 8721 1
= 8722 8705
all 8723
spec 23 17 2009
spec 8724 132 8725
spec 8720 51 8726
subst 8700 8712 8701 8717 8727
subst 8700 8701 8642 8711 8728
s 8641
= 1 8699
+ 8641 0
s 8732
+ 8698 0
s 8734
= 8735 198
add0 8641
law 8737
refl 8733
law 8739
subst 8736 8732 8641 8738 8740
addS 8641 0
law 8742
subst 8700 8733 8730 8741 8743
refl 8697
law 8745
subst 8731 8697 8730 8744 8746
= 8639 198
refl 8636
law 8749
subst 8748 138 8641 8654 8750
subst 8640 8730 8697 8747 8751
subst 8640 8697 8642 8729 8752
subst 8640 8642 8637 8696 8753
+ 800 596
= 174 8755
imp 8756 89
all 8757
imp 8758 89
imp 8759 1255
all 8760
all 8761
+ 596 272
s 8763
* 8764 5
s 8765
= 7947 8766
imp 8767 89
all 8768
imp 8769 89
* 1 8766
+ 8771 7945
= 17 8772
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
imp 8770 8777
imp 8778 89
imp 8779 89
imp 8762 8780
imp 8781 89
imp 8782 89
imp 252 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
+ 1239 767
= 174 8792
imp 8793 89
all 8794
imp 8795 89
imp 8796 1517
all 8797
all 8798
s 1120
* 8800 5
s 8801
= 742 8802
imp 8803 89
all 8804
imp 8805 89
* 1 8802
+ 8807 117
= 17 8808
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 8806 8813
imp 8814 89
imp 8815 89
imp 8799 8816
imp 8817 89
imp 8818 89
imp 252 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
s 8792
= 174 8828
imp 8829 89
all 8830
imp 8831 89
imp 8832 1517
all 8833
all 8834
s 8800
* 8836 5
s 8837
= 5075 8838
imp 8839 89
all 8840
imp 8841 89
* 1 8838
+ 8843 5073
= 17 8844
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
imp 8842 8849
imp 8850 89
imp 8851 89
imp 8835 8852
imp 8853 89
imp 8854 89
imp 252 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
imp 8827 8863
spec 5132 138 5133
spec 8864 331 8865
= 8061 8802
imp 8867 89
all 8868
imp 8869 89
+ 8807 8059
= 17 8871
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
imp 8870 8876
imp 8877 89
imp 8878 89
imp 8799 8879
imp 8880 89
imp 8881 89
imp 252 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
imp 3784 8890
spec 8891 1 2009
mp 1269 8892 2009
mp 8791 8866 8893
subst 8635 8636 8637 8754 8894
subst 8567 8568 153 8605 8895
intro 8896
mp 6189 2009 2009
intro 8898
intro 8899
mp 6191 2009 8900
intro 8901
dne 8902
mp 6189 8897 8903
intro 8904
mp 1269 2009 2009
intro 8906
intro 8907
mp 6191 2009 8908
intro 8909
dne 8910
mp 1269 8905 8911
intro 8912
mp 6192 8913 2009
mp 8531 2009 8914
intro 8915
gen 8916
mp 6194 8491 8917
intro 8918
dne 8919
intro 8920
gen 8921
intro 8922
gen 8923
mp 8299 8440 8924
intro 8925
gen 8926
gen 8927
gen 8928
mp 1166 8258 8929
intro 8930
= 639 6140
imp 8932 89
all 8933
imp 8934 89
+ 6145 132
= 17 8936
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
imp 8935 8941
imp 8942 89
imp 8943 89
imp 6137 8944
imp 8945 89
imp 8946 89
imp 252 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
all 8953
imp 8954 89
imp 6165 109
imp 8955 8956
all 8957
all 8958
imp 1087 8959
all 8960
= 639 239
imp 8962 89
all 8963
imp 8964 89
+ 244 132
= 17 8966
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
imp 8965 8971
imp 8972 89
imp 8973 89
imp 6109 8974
imp 8975 89
imp 8976 89
imp 252 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
imp 6120 109
imp 8985 8986
all 8987
all 8988
ind 1087
imp 8313 970
spec 972 17 2009
spec 8991 1 8992
mp 6120 8993 2009
subst 1944 1 51 8994 3583
spec 8991 5 8992
mp 8985 8996 2009
subst 2010 51 1 8995 8997
intro 8998
intro 8999
gen 9000
gen 9001
mp 8989 8990 9002
= 17 6166
imp 9004 89
imp 5679 9005
imp 9006 89
imp 9007 89
all 9008
imp 4870 1105
all 9010
all 9011
= 742 4879
imp 9013 89
all 9014
imp 9015 89
+ 4884 117
= 17 9017
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
imp 9016 9022
imp 9023 89
imp 9024 89
imp 9012 9025
imp 9026 89
imp 9027 89
imp 252 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 1313 6190
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
imp 9036 9041
imp 870 1255
all 9043
all 9044
imp 9045 986
imp 9046 89
imp 9047 89
imp 252 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 1576 8457
imp 9057 89
imp 9058 89
all 9059
imp 9060 89
imp 9056 9061
all 9062
spec 1058 117 2009
spec 9063 17 9064
spec 9042 5 9065
mp 8955 9066 2009
= 17 4851
imp 9068 89
imp 1313 9069
imp 9070 89
imp 9071 89
all 9072
= 639 4879
imp 9074 89
all 9075
imp 9076 89
+ 4884 132
= 17 9078
imp 9079 89
all 9080
imp 9081 89
imp 9082 89
imp 9077 9083
imp 9084 89
imp 9085 89
imp 9012 9086
imp 9087 89
imp 9088 89
imp 252 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
imp 4912 1255
all 9098
all 9099
= 742 4921
imp 9101 89
all 9102
imp 9103 89
+ 4926 117
= 17 9105
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
imp 9104 9110
imp 9111 89
imp 9112 89
imp 9100 9113
imp 9114 89
imp 9115 89
imp 252 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
imp 7309 8457
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
imp 9124 9129
spec 8487 117 8488
spec 9130 5 9131
mp 9097 9132 2009
= 117 17
* 17 589
= 9135 1
mp 9068 2009 2009
intro 9137
intro 9138
mp 9070 2009 9139
intro 9140
dne 9141
subst 2026 17 4851 9142 2063
= 9135 8455
imp 1285 5411
imp 9145 89
imp 9146 89
imp 252 9147
imp 9148 89
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
= 1766 2192
imp 9156 89
all 9157
imp 9158 89
+ 2197 272
= 17 9160
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
imp 9159 9165
imp 9166 89
imp 9167 89
imp 5536 9168
imp 9169 89
imp 9170 89
imp 252 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 7309 2010
imp 9179 9180
imp 7459 109
imp 5582 9182
all 9183
spec 9184 5 2009
spec 9181 1 9185
= 117 273
imp 9187 89
imp 9155 9188
mp 9155 2009 2009
intro 9190
intro 9191
mp 9189 2009 9192
intro 9193
dne 9194
mp 9155 9186 9195
mp 1313 2009 2009
intro 9197
intro 9198
mp 9070 2009 9199
intro 9200
dne 9201
mp 1313 9196 9202
refl 273
law 9204
subst 9144 5 1 9203 9205
subst 9136 4851 17 9143 9206
mp 9187 2009 2009
intro 9208
intro 9209
mp 9189 2009 9210
intro 9211
dne 9212
subst 6527 273 17 9207 9213
mp 9134 2009 9214
intro 9215
gen 9216
mp 9073 9133 9217
intro 9218
dne 9219
mp 37 2009 9220
intro 9221
gen 9222
mp 9009 9067 9223
intro 9224
dne 9225
intro 9226
intro 9227
gen 9228
gen 9229
intro 9230
gen 9231
mp 8961 9003 9232
gen 9233
mp 1089 8931 9234
intro 9235
imp 9009 89
= 117 4851
imp 9238 89
imp 1313 9239
imp 9240 89
imp 9241 89
all 9242
imp 9243 89
* 640 17
s 9245
= 7 9246
imp 9247 89
all 9248
imp 9249 89
* 1 9246
+ 9251 5
= 117 9252
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 9250 9257
imp 9258 89
imp 9259 89
all 9260
= 272 264
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
imp 262 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
all 9271
spec 413 5 2009
spec 9272 1 9273
spec 411 117 9274
= 132 8455
imp 9276 89
imp 7309 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
spec 9280 1 2009
= 132 245
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
imp 243 9288
imp 9289 89
= 589 264
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
imp 262 9295
imp 9296 89
= 589 1097
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
imp 1096 9302
imp 9303 89
imp 9297 9304
imp 1170 9305
all 9306
all 9307
= 174 1175
imp 9309 89
all 9310
imp 9311 89
+ 1180 17
= 132 9313
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
imp 9312 9318
imp 9319 89
imp 9320 89
imp 9308 9321
imp 9322 89
imp 9323 89
imp 9290 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
spec 1311 17 2009
* 51 17
s 9331
= 237 9332
imp 9333 89
all 9334
imp 9335 89
* 1 9332
+ 9337 51
= 117 9338
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
imp 9336 9343
imp 9344 89
* 276 132
s 9346
= 1004 9347
imp 9348 89
all 9349
imp 9350 89
* 1 9347
+ 9352 1002
= 272 9353
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
imp 9351 9358
imp 9359 89
imp 824 9360
imp 1001 9361
all 9362
all 9363
imp 9364 9260
imp 9365 89
imp 9366 89
imp 9345 9367
imp 9368 89
spec 9327 5 2009
mp 9345 2009 2009
= 742 2190
imp 9372 89
all 9373
imp 9374 89
= 7 461
imp 9376 89
all 9377
imp 9378 89
* 1 461
+ 9380 5
= 589 9381
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
imp 9379 9386
imp 9387 89
s 376
* 9389 272
s 9390
= 1092 9391
imp 9392 89
all 9393
imp 9394 89
* 1 9391
+ 9396 1090
= 589 9397
imp 9398 89
all 9399
imp 9400 89
imp 9401 89
imp 9395 9402
imp 9403 89
imp 9388 9404
imp 9375 9405
* 276 589
s 9407
= 1242 9408
imp 9409 89
all 9410
imp 9411 89
* 1 9408
+ 9413 1240
= 596 9414
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
imp 9412 9419
imp 9420 89
imp 605 9421
imp 4912 9422
all 9423
spec 9424 5 2009
spec 9406 1 9425
= 2150 1286
imp 9427 89
all 9428
imp 9429 89
= 742 767
imp 9431 89
all 9432
imp 9433 89
= 2300 5
imp 9435 89
all 9436
imp 9437 89
= 742 5
imp 9439 89
all 9440
imp 9441 89
imp 9438 9442
imp 9434 9443
= 639 17
imp 9445 89
all 9446
imp 9447 89
imp 113 1824
imp 9448 9449
all 9450
spec 130 6 2009
spec 9451 589 9452
spec 9444 866 9453
mp 1001 9454 2009
spec 107 589 2009
mp 9430 9455 9456
mp 6134 9426 9457
mp 824 9458 2009
intro 9459
intro 9460
gen 9461
gen 9462
mp 9364 2009 9463
mp 9259 9464 2009
intro 9465
mp 9366 9371 9466
intro 9467
mp 9369 9370 9468
intro 9469
mp 9329 9330 9470
intro 9471
mp 1313 2009 9472
* 6138 17
s 9474
= 929 9475
imp 9476 89
all 9477
imp 9478 89
* 1 9475
+ 9480 927
= 117 9481
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
imp 9479 9486
imp 9487 89
= 639 9475
imp 9489 89
all 9490
imp 9491 89
+ 9480 132
= 117 9493
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
imp 9492 9498
imp 9499 89
* 4877 117
s 9501
= 1766 9502
imp 9503 89
all 9504
imp 9505 89
* 1 9502
+ 9507 272
= 132 9508
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
imp 9506 9513
imp 9514 89
= 7 9502
imp 9516 89
all 9517
imp 9518 89
+ 9507 5
= 132 9520
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
imp 9519 9525
imp 9526 89
imp 9527 6527
imp 9515 9528
* 4919 132
s 9530
= 174 9531
imp 9532 89
all 9533
imp 9534 89
* 1 9531
+ 9536 17
= 272 9537
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
imp 9535 9542
imp 9543 89
= 7 9531
imp 9545 89
all 9546
imp 9547 89
+ 9536 5
= 272 9549
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
imp 9548 9554
imp 9555 89
imp 9556 109
imp 9544 9557
all 9558
= 174 461
imp 9560 89
all 9561
imp 9562 89
+ 9380 17
= 589 9564
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
imp 9563 9569
imp 9570 89
imp 9388 109
imp 9571 9572
all 9573
all 9574
= 596 539
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
imp 537 9580
imp 9581 89
= 596 694
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
imp 693 9587
imp 9588 89
imp 9589 109
imp 9582 9590
all 9591
all 9592
all 9593
spec 707 17 2009
spec 9594 5 9595
spec 9575 638 9596
spec 9559 117 9597
spec 9529 4851 9598
mp 9500 9599 2009
= 1766 640
imp 9601 89
all 9602
imp 9603 89
= 2120 866
imp 9605 89
all 9606
imp 9607 89
* 866 117
s 9609
= 7 9610
imp 9611 89
all 9612
imp 9613 89
* 1 9610
+ 9615 5
= 132 9616
imp 9617 89
all 9618
imp 9619 89
imp 9620 89
imp 9614 9621
imp 9622 89
= 837 9502
imp 9624 89
all 9625
imp 9626 89
+ 9507 835
= 132 9628
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
imp 9627 9633
imp 9634 89
imp 9623 9635
imp 9608 9636
imp 6134 9361
all 9638
spec 9639 132 2009
spec 9637 1 9640
spec 97 638 2009
mp 9604 9641 9642
mp 9259 9643 2009
mp 9488 9600 9644
mp 9238 9473 9645
intro 9646
mp 9241 9283 9647
intro 9648
mp 9282 2009 9649
intro 9650
gen 9651
mp 9261 9275 9652
intro 9653
dne 9654
intro 9655
mp 985 2009 2009
intro 9657
intro 9658
mp 987 2009 9659
intro 9660
dne 9661
mp 985 9656 9662
intro 9663
mp 873 2009 2009
intro 9665
intro 9666
mp 987 2009 9667
intro 9668
dne 9669
mp 873 9664 9670
intro 9671
mp 988 2009 2009
intro 9673
intro 9674
mp 990 2009 9675
intro 9676
dne 9677
mp 988 9672 9678
intro 9679
mp 252 2009 2009
intro 9681
intro 9682
mp 990 2009 9683
intro 9684
dne 9685
mp 252 9680 9686
intro 9687
mp 991 9688 2009
mp 9244 2009 9689
intro 9690
gen 9691
mp 993 2009 9692
intro 9693
dne 9694
mp 9237 2009 9695
intro 9696
gen 9697
mp 996 2009 9698
intro 9699
dne 9700
intro 9701
gen 9702
gen 9703
gen 9704
mp 1059 9236 9705
intro 9706
= 5 51
= 639 9332
imp 9709 89
all 9710
imp 9711 89
+ 9337 132
= 117 9713
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
imp 9712 9718
imp 9719 89
= 7 9332
imp 9721 89
all 9722
imp 9723 89
+ 9337 5
= 117 9725
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
imp 9724 9730
imp 9731 89
imp 9732 2007
imp 9720 9733
* 51 117
s 9735
= 174 9736
imp 9737 89
all 9738
imp 9739 89
* 1 9736
+ 9741 17
= 132 9742
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
imp 9740 9747
imp 9748 89
= 7 9736
imp 9750 89
all 9751
imp 9752 89
+ 9741 5
= 132 9754
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
imp 9753 9759
imp 9760 89
imp 9761 109
imp 9749 9762
all 9763
= 589 539
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
imp 537 9769
imp 9770 89
= 589 694
imp 9772 89
all 9773
imp 9774 89
imp 9775 89
imp 693 9776
imp 9777 89
imp 9778 109
imp 9771 9779
all 9780
all 9781
all 9782
spec 707 5 2009
spec 9783 1 9784
spec 705 0 9785
spec 9764 17 9786
spec 9734 51 9787
mp 957 9788 2009
mp 252 9789 2009
intro 9790
mp 957 2009 2009
intro 9792
intro 9793
mp 959 2009 9794
intro 9795
dne 9796
mp 957 9791 9797
intro 9798
mp 945 2009 2009
intro 9800
intro 9801
mp 959 2009 9802
intro 9803
dne 9804
mp 945 9799 9805
intro 9806
mp 960 2009 2009
intro 9808
intro 9809
mp 962 2009 9810
intro 9811
dne 9812
mp 960 9807 9813
intro 9814
mp 962 2009 9683
intro 9816
dne 9817
mp 252 9815 9818
intro 9819
mp 963 9820 2009
mp 5921 2009 9821
intro 9822
gen 9823
mp 965 2009 9824
intro 9825
dne 9826
mp 9708 2009 9827
intro 9828
gen 9829
mp 968 2009 9830
intro 9831
dne 9832
intro 9833
gen 9834
gen 9835
mp 973 9707 9836
intro 9837
= 1273 117
imp 9839 89
all 9840
imp 9841 89
= 8595 17
spec 9840 59 2009
* 272 69
= 9845 1
* 7883 5
= 9847 1
= 9847 64
refl 8594
law 9850
subst 9849 6051 117 2009 9851
subst 9848 331 17 2009 9852
= 1 9847
* 7883 1
* 272 70
= 9855 9856
* 589 5
* 9858 1
* 589 59
= 9859 9860
all 9861
spec 86 132 2009
spec 9862 5 9863
spec 9857 1 9864
subst 9854 8594 8595 9865 9851
subst 9846 8594 17 9853 9866
mp 9843 9844 9867
intro 9868
mp 9842 2009 9869
intro 9870
gen 9871
mp 334 2009 9872
intro 9873
dne 9874
mp 7659 2009 9875
intro 9876
gen 9877
mp 334 2009 9878
intro 9879
dne 9880
intro 9881
intro 9882
gen 9883
gen 9884
gen 9885
mp 926 9838 9886
intro 9887
imp 997 89
all 9889
imp 9890 89
imp 911 9891
all 9892
imp 969 89
all 9894
imp 9895 89
ind 911
spec 9894 51 2009
spec 307 1 2009
mp 307 9898 9899
intro 9900
mp 9896 9897 9901
imp 6165 89
all 9903
imp 9904 89
spec 9903 1369 2009
* 117 589
s 9907
+ 9908 1
= 9909 6140
imp 9910 89
all 9911
imp 9912 89
+ 6145 9907
= 17 9914
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
imp 9913 9919
imp 9920 89
imp 9921 89
imp 6137 9922
imp 9923 89
imp 9924 89
imp 252 9925
imp 9926 89
imp 9927 89
all 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 1047 9933
* 117 596
s 9935
+ 9936 1
= 9937 879
imp 9938 89
all 9939
imp 9940 89
+ 884 9935
= 17 9942
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
imp 9941 9947
imp 9948 89
imp 9949 89
imp 6177 9950
imp 9951 89
imp 9952 89
imp 252 9953
imp 9954 89
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
imp 1119 9961
all 9962
spec 907 17 2009
spec 9963 5 9964
spec 9934 1 9965
mp 865 9966 2009
mp 904 9906 9967
intro 9968
mp 9905 2009 9969
intro 9970
gen 9971
mp 910 2009 9972
intro 9973
dne 9974
intro 9975
gen 9976
mp 9893 9902 9977
gen 9978
mp 913 9888 9979
intro 9980
* 132 589
s 9982
+ 9983 1
= 9984 6140
imp 9985 89
all 9986
imp 9987 89
+ 6145 9982
= 17 9989
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
imp 9988 9994
imp 9995 89
imp 9996 89
imp 6137 9997
imp 9998 89
imp 9999 89
imp 252 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
imp 10005 89
all 10006
imp 10007 89
* 272 596
s 10009
+ 10010 1
= 10011 4879
imp 10012 89
all 10013
imp 10014 89
+ 4884 10009
= 17 10016
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
imp 10015 10021
imp 10022 89
imp 10023 89
imp 9012 10024
imp 10025 89
imp 10026 89
imp 252 10027
imp 10028 89
imp 10029 89
all 10030
imp 10031 89
imp 10032 89
all 10033
imp 10034 89
= 7 458
imp 10036 89
all 10037
imp 10038 89
* 1 458
+ 10040 5
= 589 10041
imp 10042 89
all 10043
imp 10044 89
imp 10045 89
imp 10039 10046
imp 10047 89
imp 10048 271
imp 4870 10049
all 10050
all 10051
imp 10052 89
imp 10023 10053
imp 10054 89
imp 10055 89
all 10056
imp 10057 89
imp 10058 89
all 10059
imp 605 271
imp 4912 10061
all 10062
all 10063
imp 10064 89
imp 9112 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
imp 10070 89
all 10071
imp 10072 89
= 800 769
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
imp 766 10078
imp 10079 89
imp 10080 271
imp 760 10081
all 10082
all 10083
imp 10084 89
imp 756 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
all 10093
all 10094
spec 792 5 2009
spec 10095 1 10096
spec 790 376 10097
spec 10073 7830 10098
* 589 767
s 10100
+ 10101 1
= 10102 4921
imp 10103 89
all 10104
imp 10105 89
+ 4926 10100
= 17 10107
imp 10108 89
all 10109
imp 10110 89
imp 10111 89
imp 10106 10112
imp 10113 89
imp 10114 89
imp 9100 10115
imp 10116 89
imp 10117 89
imp 252 10118
imp 10119 89
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
all 10124
imp 10125 89
imp 4958 1517
all 10127
all 10128
* 596 800
s 10130
+ 10131 1
= 10132 4964
imp 10133 89
all 10134
imp 10135 89
+ 4969 10130
= 17 10137
imp 10138 89
all 10139
imp 10140 89
imp 10141 89
imp 10136 10142
imp 10143 89
imp 10144 89
imp 10129 10145
imp 10146 89
imp 10147 89
imp 252 10148
imp 10149 89
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
= 117 245
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
imp 243 10161
imp 10162 89
= 272 1247
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
imp 1246 10168
imp 10169 89
imp 9268 10170
imp 4912 10171
all 10172
all 10173
= 117 10107
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
imp 10106 10179
imp 10180 89
imp 10181 89
imp 10174 10182
imp 10183 89
imp 10184 89
imp 10163 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
spec 10154 5 2009
spec 10188 1 2009
= 237 9736
imp 10193 89
all 10194
imp 10195 89
+ 9741 51
= 132 10197
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
imp 10196 10202
imp 10203 89
= 309 866
imp 10205 89
all 10206
imp 10207 89
= 309 1286
imp 10209 89
all 10210
imp 10211 89
* 51 132
s 10213
= 7 10214
imp 10215 89
all 10216
imp 10217 89
* 1 10214
+ 10219 5
= 272 10220
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
imp 10218 10225
imp 10226 89
imp 10227 9732
imp 10212 10228
spec 10051 0 2009
spec 10229 51 10230
mp 10208 10231 3262
mp 10204 10232 2009
mp 252 2009 10233
= 5 596
imp 10235 89
* 276 272
s 10237
= 1092 10238
imp 10239 89
all 10240
imp 10241 89
* 1 10238
+ 10243 1090
= 589 10244
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
imp 10242 10249
imp 10250 89
+ 276 1
= 10252 2190
imp 10253 89
all 10254
imp 10255 89
+ 9389 1
= 10257 2481
imp 10258 89
all 10259
imp 10260 89
* 9389 589
s 10262
= 7 10263
imp 10264 89
all 10265
imp 10266 89
* 1 10263
+ 10268 5
= 596 10269
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
imp 10267 10274
imp 10275 89
* 9389 132
s 10277
= 7 10278
imp 10279 89
all 10280
imp 10281 89
* 1 10278
+ 10283 5
= 272 10284
imp 10285 89
all 10286
imp 10287 89
imp 10288 89
imp 10282 10289
imp 10290 89
imp 10276 10291
imp 10261 10292
* 1 767
imp 776 10048
imp 4958 10295
all 10296
spec 10297 6 2009
spec 10293 10294 10298
= 10257 6
imp 10300 89
all 10301
imp 10302 89
imp 9442 10303
spec 180 6 2009
spec 10304 596 10305
mp 1170 10306 2009
mp 10256 10299 10307
= 742 800
imp 10309 89
all 10310
imp 10311 89
* 376 589
s 10313
= 7 10314
imp 10315 89
all 10316
imp 10317 89
* 1 10314
+ 10319 5
= 596 10320
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
imp 10318 10325
imp 10326 89
= 1242 10263
imp 10328 89
all 10329
imp 10330 89
+ 10268 1240
= 596 10332
imp 10333 89
all 10334
imp 10335 89
imp 10336 89
imp 10331 10337
imp 10338 89
imp 10327 10339
imp 10312 10340
* 276 596
s 10342
= 1504 10343
imp 10344 89
all 10345
imp 10346 89
* 1 10343
+ 10348 1502
= 767 10349
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
imp 10347 10354
imp 10355 89
imp 776 10356
imp 2169 10357
all 10358
spec 10359 5 2009
spec 10341 1 10360
mp 1170 10361 2009
all 10297
imp 5003 810
all 10364
all 10365
= 742 2481
imp 10367 89
all 10368
imp 10369 89
imp 701 10327
imp 10370 10371
imp 10366 10372
s 2170
= 174 10374
imp 10375 89
all 10376
imp 10377 89
* 173 800
s 10379
= 7 10380
imp 10381 89
all 10382
imp 10383 89
* 1 10380
+ 10385 5
= 1239 10386
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
imp 10384 10391
imp 10392 89
imp 10393 776
imp 10378 10394
all 10395
all 10396
imp 10048 776
imp 4958 10398
imp 10397 10399
all 10400
* 173 1239
s 10402
= 7 10403
imp 10404 89
all 10405
imp 10406 89
* 1 10403
+ 10408 5
= 1501 10409
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
imp 10407 10414
imp 10415 89
imp 10416 809
imp 588 10417
all 10418
all 10419
imp 605 809
imp 817 10421
imp 10420 10422
all 10423
all 10424
* 173 1501
s 10426
= 7 10427
imp 10428 89
all 10429
imp 10430 89
* 1 10427
+ 10432 5
= 2170 10433
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
imp 10431 10438
imp 10439 89
= 1239 598
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
imp 595 10445
imp 10446 89
imp 10440 10447
imp 588 10448
all 10449
all 10450
= 767 720
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
imp 718 10456
imp 10457 89
imp 10458 10393
imp 817 10459
imp 10451 10460
all 10461
all 10462
all 10463
* 173 2170
s 10465
= 7 10466
imp 10467 89
all 10468
imp 10469 89
* 1 10466
+ 10471 5
= 2316 10472
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
imp 10470 10477
imp 10478 89
imp 10479 605
imp 588 10480
all 10481
all 10482
imp 824 10416
imp 817 10484
imp 10483 10485
all 10486
all 10487
all 10488
all 10489
= 2446 802
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
imp 799 10495
imp 10496 89
imp 10497 605
imp 588 10498
all 10499
all 10500
= 2170 598
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
imp 595 10506
imp 10507 89
imp 824 10508
imp 817 10509
imp 10501 10510
all 10511
all 10512
all 10513
all 10514
all 10515
spec 833 272 2009
spec 10516 132 10517
spec 10490 117 10518
spec 10464 17 10519
spec 10425 1286 10520
spec 10401 5 10521
spec 10373 1 10522
mp 10363 10523 2009
mp 4870 10524 2009
mp 271 10525 2009
mp 10048 10362 10526
mp 10251 10308 10527
intro 10528
= 25 767
imp 10530 89
all 10531
imp 10532 89
imp 2010 89
imp 10534 9442
imp 126 10535
spec 215 5 2009
spec 10536 596 10537
= 742 6
imp 10539 89
all 10540
imp 10541 89
imp 10542 126
spec 345 5 2009
spec 10543 596 10544
mp 4870 10545 2009
mp 10533 10538 10546
mp 10236 10547 2009
mp 1170 10529 10548
mp 1104 2009 10549
intro 10550
* 17 1239
s 10552
+ 10553 1
s 6
* 10555 132
s 10556
= 10554 10557
imp 10558 89
all 10559
imp 10560 89
* 1 10557
+ 10562 10552
= 272 10563
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
imp 10561 10568
imp 10569 89
subst 1612 5 596 2009 4497
* 5007 132
s 10572
= 1242 10573
imp 10574 89
all 10575
imp 10576 89
* 1 10573
+ 10578 1240
= 272 10579
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
imp 10577 10584
imp 10585 89
* 2190 117
s 10587
= 7 10588
imp 10589 89
all 10590
imp 10591 89
* 1 10588
+ 10593 5
= 132 10594
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
imp 10592 10599
imp 10600 89
= 2222 10588
imp 10602 89
all 10603
imp 10604 89
+ 10593 596
= 132 10606
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
imp 10605 10611
imp 10612 89
* 2481 132
s 10614
= 2351 10615
imp 10616 89
all 10617
imp 10618 89
* 1 10615
+ 10620 767
= 272 10621
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
imp 10619 10626
imp 10627 89
= 7 10615
imp 10629 89
all 10630
imp 10631 89
+ 10620 5
= 272 10633
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
imp 10632 10638
imp 10639 89
= 596 1
imp 10640 10641
imp 10628 10642
* 3334 272
s 10644
= 174 10645
imp 10646 89
all 10647
imp 10648 89
* 1 10645
+ 10650 17
= 589 10651
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
imp 10649 10656
imp 10657 89
= 7 10645
imp 10659 89
all 10660
imp 10661 89
+ 10650 5
= 589 10663
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
imp 10662 10668
imp 10669 89
imp 10670 109
imp 10658 10671
all 10672
= 174 10314
imp 10674 89
all 10675
imp 10676 89
+ 10319 17
= 596 10678
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
imp 10677 10683
imp 10684 89
imp 10327 109
imp 10685 10686
all 10687
all 10688
= 767 539
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
imp 537 10694
imp 10695 89
= 767 694
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
imp 693 10701
imp 10702 89
imp 10703 109
imp 10696 10704
all 10705
all 10706
all 10707
spec 707 117 2009
spec 10708 17 10709
spec 10689 596 10710
spec 10673 589 10711
spec 10643 1 10712
* 2190 272
s 10714
= 2222 10715
imp 10716 89
all 10717
imp 10718 89
* 1 10715
+ 10720 596
= 589 10721
imp 10722 89
all 10723
imp 10724 89
imp 10725 89
imp 10719 10726
imp 10727 89
= 2351 2190
imp 10729 89
all 10730
imp 10731 89
= 2482 2481
imp 10733 89
all 10734
imp 10735 89
* 2481 589
s 10737
= 7 10738
imp 10739 89
all 10740
imp 10741 89
* 1 10738
+ 10743 5
= 596 10744
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
imp 10742 10749
imp 10750 89
imp 10751 10640
imp 10736 10752
spec 10297 596 2009
spec 10753 589 10754
spec 97 1286 2009
mp 10732 10755 10756
mp 10728 10757 2009
mp 10613 10713 10758
= 174 502
imp 10760 89
all 10761
imp 10762 89
* 1 502
+ 10764 17
= 272 10765
imp 10766 89
all 10767
imp 10768 89
imp 10769 89
imp 10763 10770
imp 10771 89
subst 10772 5 596 2009 2009
mp 10601 10759 10773
subst 10586 589 1 10774 2009
subst 10570 596 5 10571 10775
mp 1104 2009 10776
intro 10777
mp 10236 10551 10778
intro 10779
dne 10780
intro 10781
intro 10782
gen 10783
gen 10784
mp 9012 2009 10785
mp 10023 10786 2009
intro 10787
mp 10026 10234 10788
intro 10789
mp 10029 10192 10790
intro 10791
mp 10190 10191 10792
intro 10793
intro 10794
mp 10052 2009 2009
intro 10796
intro 10797
mp 10054 2009 10798
intro 10799
dne 10800
mp 10052 10795 10801
intro 10802
mp 10023 2009 2009
intro 10804
intro 10805
mp 10054 2009 10806
intro 10807
dne 10808
mp 10023 10803 10809
intro 10810
mp 10055 10811 2009
mp 10156 2009 10812
intro 10813
gen 10814
mp 10057 2009 10815
intro 10816
dne 10817
mp 10126 2009 10818
intro 10819
gen 10820
mp 10060 10099 10821
intro 10822
dne 10823
intro 10824
mp 756 2009 2009
intro 10826
intro 10827
mp 855 2009 10828
intro 10829
dne 10830
mp 756 10825 10831
intro 10832
mp 853 2009 2009
intro 10834
intro 10835
mp 855 2009 10836
intro 10837
dne 10838
mp 853 10833 10839
intro 10840
mp 856 2009 2009
intro 10842
intro 10843
mp 858 2009 10844
intro 10845
dne 10846
mp 856 10841 10847
intro 10848
mp 858 2009 9683
intro 10850
dne 10851
mp 252 10849 10852
intro 10853
mp 859 10854 2009
mp 10035 2009 10855
intro 10856
gen 10857
mp 861 2009 10858
intro 10859
dne 10860
mp 10008 2009 10861
intro 10862
gen 10863
mp 864 2009 10864
intro 10865
dne 10866
intro 10867
gen 10868
gen 10869
gen 10870
mp 908 9981 10871
intro 10872
* 376 596
s 10874
= 7 10875
imp 10876 89
all 10877
imp 10878 89
* 1 10875
+ 10880 5
= 767 10881
imp 10882 89
all 10883
imp 10884 89
imp 10885 89
imp 10879 10886
imp 10887 89
imp 10888 89
all 10889
imp 809 89
all 10891
imp 10892 89
= 1239 264
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
imp 262 10898
imp 10899 89
imp 10900 89
all 10901
imp 10902 89
all 10903
spec 413 589 2009
spec 10904 272 10905
spec 10893 5 10906
= 174 10875
imp 10908 89
all 10909
imp 10910 89
+ 10880 17
= 767 10912
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
imp 10911 10917
imp 10918 89
* 638 767
s 10920
= 7 10921
imp 10922 89
all 10923
imp 10924 89
* 1 10921
+ 10926 5
= 800 10927
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
imp 10925 10932
imp 10933 89
* 638 589
s 10935
= 174 10936
imp 10937 89
all 10938
imp 10939 89
* 1 10936
+ 10941 17
= 596 10942
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
imp 10940 10947
imp 10948 89
= 7 10936
imp 10950 89
all 10951
imp 10952 89
+ 10941 5
= 596 10954
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
imp 10953 10959
imp 10960 89
imp 10961 109
imp 10949 10962
* 640 596
s 10964
= 174 10965
imp 10966 89
all 10967
imp 10968 89
* 1 10965
+ 10970 17
= 767 10971
imp 10972 89
all 10973
imp 10974 89
imp 10975 89
imp 10969 10976
imp 10977 89
= 7 10965
imp 10979 89
all 10980
imp 10981 89
+ 10970 5
= 767 10983
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
imp 10982 10988
imp 10989 89
imp 10990 109
imp 10978 10991
all 10992
* 376 767
s 10994
= 174 10995
imp 10996 89
all 10997
imp 10998 89
* 1 10995
+ 11000 17
= 800 11001
imp 11002 89
all 11003
imp 11004 89
imp 11005 89
imp 10999 11006
imp 11007 89
= 7 10995
imp 11009 89
all 11010
imp 11011 89
+ 11000 5
= 800 11013
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
imp 11012 11018
imp 11019 89
imp 11020 109
imp 11008 11021
all 11022
all 11023
= 1239 539
imp 11025 89
all 11026
imp 11027 89
imp 11028 89
imp 537 11029
imp 11030 89
= 1239 694
imp 11032 89
all 11033
imp 11034 89
imp 11035 89
imp 693 11036
imp 11037 89
imp 11038 109
imp 11031 11039
all 11040
all 11041
all 11042
spec 707 272 2009
spec 11043 132 11044
spec 11024 17 11045
spec 10993 1 11046
spec 10963 5 11047
= 742 132
imp 11049 89
all 11050
imp 11051 89
= 639 272
imp 11053 89
all 11054
imp 11055 89
imp 10934 10961
imp 11056 11057
imp 760 10394
all 11059
spec 11060 17 2009
spec 11058 1 11061
mp 11052 11062 2009
mp 10888 11063 2009
mp 9388 11048 11064
mp 9571 11065 2009
subst 10934 1 5 11066 2009
mp 10919 2009 11067
intro 11068
gen 11069
mp 10890 10907 11070
intro 11071
dne 11072
intro 11073
intro 11074
intro 11075
gen 11076
gen 11077
gen 11078
gen 11079
gen 11080
gen 11081
gen 11082
mp 834 10873 11083
intro 11084
imp 441 361
imp 322 11086
all 11087
+ 272 17
+ 11089 1
= 11090 5
imp 11091 89
all 11092
imp 11093 89
imp 11094 89
imp 11088 11095
imp 11096 89
imp 11097 89
imp 322 11098
imp 11099 89
imp 11100 89
all 11101
+ 589 117
+ 11103 1
= 11104 5
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
imp 364 11109
imp 11110 89
imp 11111 89
imp 322 11112
imp 11113 89
imp 11114 89
all 11115
imp 11116 89
spec 374 118 2009
spec 11117 5 11118
imp 809 271
imp 1001 11120
all 11121
all 11122
imp 11123 89
imp 1071 11124
imp 11125 89
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
all 11130
imp 11131 89
imp 776 727
imp 760 11133
all 11134
all 11135
imp 11136 89
all 11137
imp 1765 361
imp 322 11139
all 11140
imp 809 727
imp 1001 11142
all 11143
all 11144
imp 11145 89
all 11146
imp 11147 89
imp 2657 11148
imp 11141 11149
imp 322 11150
imp 10393 727
imp 588 11152
all 11153
all 11154
imp 11155 89
all 11156
imp 11157 89
imp 3570 11158
imp 364 11159
imp 322 11160
all 11161
= 1501 598
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
imp 595 11167
imp 11168 89
imp 11169 727
imp 588 11170
all 11171
all 11172
imp 11173 89
all 11174
imp 11175 89
imp 9438 11176
imp 364 11177
imp 322 11178
all 11179
all 11180
spec 740 132 2009
spec 11181 117 11182
spec 11162 17 11183
spec 11151 1 11184
mp 322 11185 2009
mp 11088 11186 2009
= 1334 11089
imp 11188 89
all 11189
imp 11190 89
= 1493 11103
imp 11192 89
all 11193
imp 11194 89
imp 11108 2657
imp 11195 11196
imp 113 3570
imp 6584 11198
all 11199
spec 130 132 2009
spec 11200 8721 11201
spec 11197 1 11202
= 8721 8721
spec 11189 5 2009
refl 8721
law 11206
mp 11204 11205 11207
intro 11208
mp 11191 11203 11209
mp 11094 11210 2009
mp 2061 11187 11211
imp 10393 271
imp 1170 11213
all 11214
all 11215
imp 11216 89
imp 5378 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
* 640 117
s 11226
= 639 11227
imp 11228 89
all 11229
imp 11230 89
* 1 11227
+ 11232 132
= 5 11233
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
imp 11231 11238
imp 11239 89
= 132 10041
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
imp 10039 11245
imp 11246 89
= 117 10041
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
imp 10039 11252
imp 11253 89
imp 11247 11254
imp 1001 11255
all 11256
all 11257
imp 11258 89
imp 11240 11259
imp 11260 89
imp 11261 89
all 11262
imp 1765 493
imp 322 11264
all 11265
imp 2119 574
imp 322 11267
all 11268
* 866 132
s 11270
= 174 11271
imp 11272 89
all 11273
imp 11274 89
* 1 11271
+ 11276 17
= 5 11277
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
imp 11275 11282
imp 11283 89
= 272 598
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
imp 595 11289
imp 11290 89
imp 11291 612
imp 1170 11292
all 11293
all 11294
imp 11295 89
imp 11284 11296
imp 11297 89
imp 11298 89
all 11299
imp 11300 89
imp 357 11301
imp 11269 11302
imp 570 11303
imp 357 445
imp 322 11305
all 11306
= 5 9564
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
imp 9563 11312
imp 11313 89
= 589 769
imp 11315 89
all 11316
imp 11317 89
imp 11318 89
imp 766 11319
imp 11320 89
= 117 769
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
imp 766 11326
imp 11327 89
imp 11321 11328
imp 588 11329
all 11330
all 11331
imp 11332 89
imp 11314 11333
imp 11334 89
imp 11335 89
all 11336
imp 11337 89
imp 441 11338
imp 11307 11339
imp 437 11340
all 11341
spec 628 1 2009
spec 627 5 11343
spec 11342 117 11344
spec 11304 17 11345
mp 318 11346 2009
mp 11266 11347 2009
= 11104 17
imp 11349 89
all 11350
imp 11351 89
= 118 11103
imp 11353 89
all 11354
imp 11355 89
+ 596 132
= 133 11357
imp 11358 89
all 11359
imp 11360 89
+ 11357 1
= 11362 5
imp 11363 89
all 11364
imp 11365 89
imp 11366 712
imp 11361 11367
spec 6047 11089 6048
spec 11368 5 11369
+ 17 272
= 11371 11089
spec 11354 272 2009
spec 8673 272 8674
mp 11372 11373 11374
intro 11375
mp 11356 11370 11376
mp 11352 11377 2009
mp 122 11348 11378
= 2120 1288
imp 11380 89
all 11381
imp 11382 89
+ 1293 589
= 17 11384
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
imp 11383 11389
imp 11390 89
imp 10416 271
imp 1282 11392
all 11393
all 11394
imp 11395 89
imp 11391 11396
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
all 11402
imp 11403 89
spec 11402 1 2009
imp 809 11254
imp 1001 11406
all 11407
all 11408
imp 11409 89
imp 11240 11410
imp 11411 89
spec 11220 17 2009
mp 11240 2009 2009
= 272 10320
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
imp 10318 11419
imp 11420 89
= 132 10320
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
imp 10318 11426
imp 11427 89
imp 11421 11428
imp 9434 11429
= 272 769
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
imp 766 11435
imp 11436 89
imp 11321 11437
imp 1282 11438
all 11439
spec 11440 5 2009
spec 11430 1 11441
mp 1001 11442 2009
* 376 800
s 11444
= 7 11445
imp 11446 89
all 11447
imp 11448 89
* 1 11445
+ 11450 5
= 1239 11451
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
imp 11449 11456
imp 11457 89
imp 11458 11421
imp 9434 11459
imp 10416 11321
imp 1282 11461
all 11462
spec 11463 5 2009
spec 11460 1 11464
mp 1001 11465 2009
mp 809 11466 2009
mp 11247 11443 11467
intro 11468
intro 11469
gen 11470
gen 11471
mp 11409 11414 11472
intro 11473
mp 11412 11413 11474
intro 11475
mp 11222 11405 11476
intro 11477
intro 11478
mp 11258 2009 2009
intro 11480
intro 11481
mp 11260 2009 11482
intro 11483
dne 11484
mp 11258 11479 11485
intro 11486
intro 11414
intro 11488
mp 11260 2009 11489
intro 11490
dne 11491
mp 11240 11487 11492
intro 11493
mp 11261 11494 2009
mp 11404 2009 11495
intro 11496
gen 11497
mp 11263 11379 11498
intro 11499
dne 11500
mp 11225 2009 11501
intro 11502
gen 11503
mp 11138 11212 11504
intro 11505
dne 11506
intro 11507
mp 11094 2009 2009
intro 11509
intro 11510
mp 11096 2009 11511
intro 11512
dne 11513
mp 11094 11508 11514
intro 11515
mp 11088 2009 2009
intro 11517
intro 11518
mp 11096 2009 11519
intro 11520
dne 11521
mp 11088 11516 11522
intro 11523
mp 11097 2009 2009
intro 11525
intro 11526
mp 11099 2009 11527
intro 11528
dne 11529
mp 11097 11524 11530
intro 11531
mp 322 2009 2009
intro 11533
intro 11534
mp 11099 2009 11535
intro 11536
dne 11537
mp 322 11532 11538
intro 11539
mp 11100 11540 2009
mp 11132 2009 11541
intro 11542
gen 11543
mp 11102 11119 11544
intro 11545
dne 11546
gen 11547
gen 11548
gen 11549
gen 11550
mp 793 11085 11551
intro 11552
= 174 132
imp 11554 89
all 11555
imp 11556 89
imp 776 11254
imp 11557 11558
all 11559
all 11560
imp 11561 89
all 11562
imp 11563 89
imp 357 11564
all 11565
spec 11565 5 2009
mp 2998 11567 3276
intro 11568
= 174 638
imp 11570 89
all 11571
imp 11572 89
imp 11573 11558
all 11574
all 11575
imp 11576 89
all 11577
imp 11578 89
imp 500 11579
imp 11565 11580
all 11581
= 2 17
imp 11583 89
all 11584
imp 11585 89
imp 256 728
all 11587
all 11588
imp 11589 89
all 11590
imp 11591 89
imp 11586 11592
ind 11565
= 0 264
imp 11595 89
all 11596
imp 11597 89
imp 11598 89
imp 262 11599
imp 11600 89
imp 10048 11601
imp 256 11602
all 11603
all 11604
spec 11590 0 2009
= 174 17
imp 11607 89
all 11608
imp 11609 89
spec 186 5 2009
= 742 0
imp 11612 89
all 11613
imp 11614 89
imp 102 9442
imp 11615 11616
spec 9451 0 9452
spec 11617 5 11618
mp 256 11619 2009
mp 11586 11620 4129
mp 11610 11611 11621
intro 11622
dne 11623
intro 11624
intro 11625
gen 11626
gen 11627
mp 11605 11606 11628
intro 11629
intro 11630
mp 11593 11594 11631
mp 357 2009 2009
= 174 640
imp 11634 89
all 11635
imp 11636 89
imp 809 612
imp 11637 11638
all 11639
all 11640
imp 11641 89
all 11642
imp 11643 89
imp 10327 89
all 11645
imp 776 89
all 11647
imp 11648 89
= 800 264
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
imp 262 11654
imp 11655 89
imp 11656 89
all 11657
imp 11658 89
all 11659
spec 413 272 2009
spec 11660 132 11661
spec 11649 5 11662
imp 10393 11328
imp 870 11664
all 11665
all 11666
imp 11667 89
all 11668
imp 11669 89
* 638 272
s 11671
= 174 11672
imp 11673 89
all 11674
imp 11675 89
* 1 11672
+ 11677 17
= 5 11678
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
imp 11676 11683
imp 11684 89
imp 11437 11328
imp 760 11686
all 11687
all 11688
imp 11689 89
imp 11685 11690
imp 11691 89
imp 11692 89
all 11693
imp 1765 6535
imp 322 11695
all 11696
* 640 589
s 11698
= 174 11699
imp 11700 89
all 11701
imp 11702 89
* 1 11699
+ 11704 17
= 5 11705
imp 11706 89
all 11707
imp 11708 89
imp 11709 89
imp 11703 11710
imp 11711 89
= 589 802
imp 11713 89
all 11714
imp 11715 89
imp 11716 89
imp 799 11717
imp 11718 89
= 117 802
imp 11720 89
all 11721
imp 11722 89
imp 11723 89
imp 799 11724
imp 11725 89
imp 11719 11726
imp 1001 11727
all 11728
all 11729
imp 11730 89
imp 11712 11731
imp 11732 89
imp 11733 89
all 11734
imp 11735 89
imp 1765 11736
imp 11697 11737
imp 1752 11738
imp 357 6549
imp 322 11740
all 11741
= 5 10912
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
imp 10911 11747
imp 11748 89
= 596 10386
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
imp 10384 11754
imp 11755 89
= 117 10386
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
imp 10384 11761
imp 11762 89
imp 11756 11763
imp 588 11764
all 11765
all 11766
imp 11767 89
imp 11749 11768
imp 11769 89
imp 11770 89
all 11771
imp 11772 89
imp 2119 11773
imp 11742 11774
imp 2165 11775
all 11776
= 767 598
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
imp 595 11782
imp 11783 89
imp 11784 612
imp 588 11785
all 11786
all 11787
imp 11788 89
imp 584 11789
imp 11790 89
imp 11791 89
all 11792
imp 11793 89
imp 357 11794
imp 577 11795
imp 570 11796
all 11797
all 11798
spec 628 5 2009
spec 11799 117 11800
spec 11777 17 11801
spec 11739 1 11802
mp 437 11803 2009
imp 2221 6535
imp 322 11805
spec 11806 1 2009
mp 322 11807 2009
= 133 589
imp 11809 89
all 11810
imp 11811 89
imp 2061 113
imp 3833 11813
spec 129 117 4388
spec 11814 272 11815
mp 441 11816 2009
mp 11812 11817 2009
mp 2119 11808 11818
intro 11819
intro 11820
gen 11821
mp 448 11804 11822
= 2150 132
imp 11824 89
all 11825
imp 11826 89
imp 9438 113
imp 10533 11828
spec 129 589 4388
spec 11829 117 11830
* 638 596
s 11832
= 7 11833
imp 11834 89
all 11835
imp 11836 89
* 1 11833
+ 11838 5
= 767 11839
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
imp 11837 11844
imp 11845 89
imp 11846 2350
imp 809 2480
all 11848
imp 10900 3397
all 11850
all 11851
spec 633 589 2009
spec 11852 272 11853
spec 11849 17 11854
spec 11847 1 11855
mp 10327 11856 2009
mp 2221 11831 11857
mp 11827 11858 2009
mp 441 11823 11859
imp 10416 11726
imp 6134 11861
all 11862
all 11863
imp 11864 89
all 11865
imp 11866 89
spec 11865 1 2009
= 5 272
imp 11869 89
= 742 596
imp 11871 89
all 11872
imp 11873 89
= 589 11013
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
imp 11012 11879
imp 11880 89
= 132 11013
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
imp 11012 11886
imp 11887 89
imp 11881 11888
imp 11874 11889
= 272 10386
imp 11891 89
all 11892
imp 11893 89
imp 11894 89
imp 10384 11895
imp 11896 89
imp 11756 11897
imp 1170 11898
all 11899
spec 11900 5 2009
spec 11890 1 11901
mp 760 11902 2009
* 376 1239
s 11904
= 7 11905
imp 11906 89
all 11907
imp 11908 89
* 1 11905
+ 11910 5
= 1501 11911
imp 11912 89
all 11913
imp 11914 89
imp 11915 89
imp 11909 11916
imp 11917 89
imp 11918 11881
imp 11874 11919
imp 10440 11756
imp 1170 11921
all 11922
spec 11923 5 2009
spec 11920 1 11924
mp 760 11925 2009
mp 10393 11926 2009
mp 11437 11903 11927
intro 11928
spec 10536 272 10537
spec 10543 272 10544
mp 870 11931 2009
mp 2046 11930 11932
mp 11870 11933 2009
mp 760 11929 11934
mp 11328 2009 11935
intro 11936
* 6 767
s 11938
= 174 11939
imp 11940 89
all 11941
imp 11942 89
* 1 11939
+ 11944 17
= 132 11945
imp 11946 89
all 11947
imp 11948 89
imp 11949 89
imp 11943 11950
imp 11951 89
subst 1612 5 272 2009 4497
* 866 800
s 11954
= 7 11955
imp 11956 89
all 11957
imp 11958 89
* 1 11955
+ 11960 5
= 1239 11961
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
imp 11959 11966
imp 11967 89
* 1286 767
s 11969
= 7 11970
imp 11971 89
all 11972
imp 11973 89
* 1 11970
+ 11975 5
= 132 11976
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
imp 11974 11981
imp 11982 89
= 639 11955
imp 11984 89
all 11985
imp 11986 89
+ 11960 132
= 1239 11988
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
imp 11987 11993
imp 11994 89
* 1286 1239
s 11996
= 1766 11997
imp 11998 89
all 11999
imp 12000 89
* 1 11997
+ 12002 272
= 1501 12003
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
imp 12001 12008
imp 12009 89
= 7 11997
imp 12011 89
all 12012
imp 12013 89
+ 12002 5
= 1501 12015
imp 12016 89
all 12017
imp 12018 89
imp 12019 89
imp 12014 12020
imp 12021 89
imp 12022 6527
imp 12010 12023
* 2190 1501
s 12025
= 174 12026
imp 12027 89
all 12028
imp 12029 89
* 1 12026
+ 12031 17
= 2170 12032
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
imp 12030 12037
imp 12038 89
= 7 12026
imp 12040 89
all 12041
imp 12042 89
+ 12031 5
= 2170 12044
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
imp 12043 12049
imp 12050 89
imp 12051 109
imp 12039 12052
all 12053
* 376 2170
s 12055
= 174 12056
imp 12057 89
all 12058
imp 12059 89
* 1 12056
+ 12061 17
= 2316 12062
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
imp 12060 12067
imp 12068 89
= 7 12056
imp 12070 89
all 12071
imp 12072 89
+ 12061 5
= 2316 12074
imp 12075 89
all 12076
imp 12077 89
imp 12078 89
imp 12073 12079
imp 12080 89
imp 12081 109
imp 12069 12082
all 12083
all 12084
= 2446 539
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
imp 537 12090
imp 12091 89
= 2446 694
imp 12093 89
all 12094
imp 12095 89
imp 12096 89
imp 693 12097
imp 12098 89
imp 12099 109
imp 12092 12100
all 12101
all 12102
all 12103
spec 707 800 2009
spec 12104 767 12105
spec 12085 272 12106
spec 12054 117 12107
spec 12024 1 12108
mp 11995 12109 2009
mp 11968 12110 2009
subst 11983 117 1 12111 2009
intro 12112
* 6 1239
s 12114
= 174 12115
imp 12116 89
all 12117
imp 12118 89
* 1 12115
+ 12120 17
= 1501 12121
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
imp 12119 12126
imp 12127 89
= 1 589
refl 272
law 12130
subst 12129 272 5 11953 12131
subst 12128 5 272 12132 2009
mp 11968 12113 12133
subst 11952 272 5 11953 12134
mp 11328 2009 12135
intro 12136
mp 11870 11937 12137
intro 12138
dne 12139
intro 12140
intro 12141
gen 12142
gen 12143
mp 11667 11868 12144
intro 12145
intro 12146
mp 11689 2009 2009
intro 12148
intro 12149
mp 11691 2009 12150
intro 12151
dne 12152
mp 11689 12147 12153
intro 12154
mp 11685 2009 2009
intro 12156
intro 12157
mp 11691 2009 12158
intro 12159
dne 12160
mp 11685 12155 12161
intro 12162
mp 11692 12163 2009
mp 11867 2009 12164
intro 12165
gen 12166
mp 11694 11860 12167
intro 12168
dne 12169
mp 11670 2009 12170
intro 12171
gen 12172
mp 11646 11663 12173
intro 12174
dne 12175
mp 11644 2009 12176
intro 12177
gen 12178
mp 11563 11633 12179
intro 12180
dne 12181
intro 12182
= 25 173
imp 12184 89
all 12185
imp 12186 89
imp 191 113
imp 12187 12188
spec 129 198 4388
spec 12189 17 12190
spec 107 1 2009
mp 107 12191 12192
mp 500 12193 2009
mp 357 12183 12194
intro 12195
intro 12196
gen 12197
mp 11582 11632 12198
mp 11566 11569 12199
intro 12200
intro 12201
intro 12202
gen 12203
gen 12204
gen 12205
gen 12206
mp 741 11553 12207
intro 12208
+ 547 5
= 12210 272
imp 12211 89
all 12212
imp 12213 89
imp 12214 89
imp 693 12215
imp 12216 89
+ 547 17
= 12218 272
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
imp 537 12223
imp 12224 89
= 742 11672
imp 12226 89
all 12227
imp 12228 89
* 11672 1
+ 12230 117
= 12231 589
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
imp 12229 12236
imp 12237 89
= 7 11672
imp 12239 89
all 12240
imp 12241 89
+ 12230 5
= 12243 589
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
imp 12242 12248
imp 12249 89
imp 12250 2010
imp 12238 12251
* 11699 1
+ 12253 17
= 12254 596
imp 12255 89
all 12256
imp 12257 89
imp 12258 89
imp 11703 12259
imp 12260 89
= 7 11699
imp 12262 89
all 12263
imp 12264 89
+ 12253 5
= 12266 596
imp 12267 89
all 12268
imp 12269 89
imp 12270 89
imp 12265 12271
imp 12272 89
imp 12273 109
imp 12261 12274
all 12275
= 664 767
imp 12277 89
all 12278
imp 12279 89
imp 12280 89
imp 663 12281
imp 12282 89
= 382 767
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
imp 380 12288
imp 12289 89
imp 12290 109
imp 12283 12291
all 12292
all 12293
spec 683 132 2009
spec 12294 257 12295
spec 12276 5 12296
spec 12252 1 12297
+ 11677 5
= 589 12299
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
imp 12242 12304
imp 12305 89
imp 12306 12250
* 591 1
+ 12308 5
= 12309 596
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
imp 595 12314
imp 12315 89
imp 605 12316
all 12317
= 767 264
imp 12319 89
all 12320
imp 12321 89
imp 12322 89
imp 262 12323
imp 12324 89
= 396 767
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
imp 262 12330
imp 12331 89
imp 12325 12332
all 12333
all 12334
spec 688 132 2009
spec 12335 117 12336
spec 12318 17 12337
spec 12307 5 12338
mp 546 12339 2009
mp 12225 12298 12340
spec 12307 1 12338
mp 701 12342 2009
mp 12217 12341 12343
intro 12344
intro 12345
gen 12346
gen 12347
gen 12348
gen 12349
gen 12350
mp 708 12209 12351
intro 12352
mp 262 2009 2009
intro 12354
intro 12355
mp 270 2009 12356
intro 12357
dne 12358
mp 262 2009 12359
mp 268 2009 2009
intro 12361
intro 12362
mp 270 2009 12363
intro 12364
dne 12365
spec 12220 1 2009
* 505 5
+ 12368 17
= 12369 1
refl 132
law 12371
subst 2047 132 264 2009 12372
= 12369 42
= 547 538
spec 66 258 2009
spec 12375 1 12376
refl 396
law 12378
subst 12374 395 263 12377 12379
subst 12370 264 132 12373 12380
mp 397 12367 12381
intro 12382
mp 12222 2009 12383
intro 12384
gen 12385
mp 267 12366 12386
intro 12387
dne 12388
mp 400 12360 12389
intro 12390
intro 12391
gen 12392
gen 12393
gen 12394
gen 12395
mp 689 12353 12396
intro 12397
imp 650 89
all 12399
+ 645 17
= 646 12401
+ 1 132
= 12403 8672
= 132 117
imp 12404 12405
= 2661 13
= 272 5
imp 12407 12408
all 12409
spec 46 117 2009
spec 12410 17 12411
spec 12406 645 12412
+ 9245 132
= 12414 1
= 589 1
* 640 1
+ 12417 117
+ 9245 117
= 12418 12419
= 742 640
imp 12421 89
all 12422
imp 12423 89
= 639 866
imp 12425 89
all 12426
imp 12427 89
+ 1021 117
= 12429 589
+ 12417 132
= 12431 589
imp 12432 209
imp 12430 12433
imp 12428 12434
= 1766 1286
imp 12436 89
all 12437
imp 12438 89
+ 1174 132
= 12440 596
* 866 1
+ 12442 272
= 12443 596
imp 12444 209
imp 12441 12445
imp 12439 12446
all 12447
= 2120 2190
imp 12449 89
all 12450
imp 12451 89
+ 1287 272
= 12453 767
* 1286 1
+ 12455 17
= 12456 767
imp 12457 209
imp 12454 12458
imp 12452 12459
all 12460
all 12461
= 639 2481
imp 12463 89
all 12464
imp 12465 89
+ 2191 117
= 12467 800
* 2190 1
+ 12469 17
= 12470 800
imp 12471 209
imp 12468 12472
imp 12466 12473
all 12474
all 12475
all 12476
= 646 1239
= 649 1239
imp 12479 209
imp 12478 12480
imp 644 12481
all 12482
all 12483
all 12484
all 12485
spec 658 272 2009
spec 12486 132 12487
spec 12477 17 12488
spec 12462 117 12489
spec 12448 1 12490
spec 12435 5 12491
mp 12424 12492 2009
mp 650 12493 2009
mp 647 12494 2009
mp 113 5963 12495
= 1766 866
imp 12497 89
all 12498
imp 12499 89
= 12414 589
= 12418 589
imp 12502 357
imp 12501 12503
imp 12500 12504
= 2120 1286
imp 12506 89
all 12507
imp 12508 89
+ 1174 272
= 12510 596
+ 12442 132
= 12512 596
imp 12513 209
imp 12511 12514
imp 12509 12515
all 12516
= 2222 2190
imp 12518 89
all 12519
imp 12520 89
+ 1287 589
= 12522 767
imp 12523 12458
imp 12521 12524
all 12525
all 12526
spec 12477 117 12488
spec 12527 17 12528
spec 12517 5 12529
spec 12505 1 12530
mp 644 12531 2009
mp 647 12532 2009
mp 650 12533 2009
mp 209 12496 12534
subst 1612 5 1 12535 4497
subst 1944 1 5 12536 3583
refl 12401
law 12538
subst 12420 5 1 12537 12539
= 1 12429
refl 649
law 12542
subst 12541 649 272 2009 12543
subst 12416 649 12401 12540 12544
subst 12415 272 12401 12545 2009
mp 12402 12413 12546
mp 9134 2009 12547
intro 12548
gen 12549
mp 12400 2009 12550
intro 12551
dne 12552
mp 37 2009 12553
intro 12554
gen 12555
mp 667 2009 12556
intro 12557
dne 12558
intro 12559
mp 675 2009 2009
intro 12561
intro 12562
mp 677 2009 12563
intro 12564
dne 12565
mp 675 12560 12566
intro 12567
mp 380 2009 2009
intro 12569
intro 12570
mp 677 2009 12571
intro 12572
dne 12573
mp 380 12568 12574
intro 12575
mp 678 12576 2009
intro 12577
mp 668 2009 2009
intro 12579
intro 12580
mp 670 2009 12581
intro 12582
dne 12583
mp 668 12578 12584
intro 12585
mp 663 2009 2009
intro 12587
intro 12588
mp 670 2009 12589
intro 12590
dne 12591
mp 663 12586 12592
intro 12593
mp 671 12594 2009
intro 12595
intro 12596
gen 12597
gen 12598
gen 12599
gen 12600
mp 684 12398 12601
intro 12602
s 12414
+ 12604 1
= 12605 12414
imp 12606 89
all 12607
imp 12608 89
spec 186 646 2009
+ 12429 1
= 12611 12414
imp 12612 89
all 12613
imp 12614 89
= 12605 12429
imp 12616 89
all 12617
imp 12618 89
+ 9609 272
s 12620
+ 12621 1
* 866 17
+ 12623 132
= 12622 12624
imp 12625 89
all 12626
imp 12627 89
+ 12624 1
= 12629 5
imp 12630 89
all 12631
imp 12632 89
= 12622 5
imp 12634 89
all 12635
imp 12636 89
imp 12633 12637
imp 12628 12638
* 1286 132
+ 12640 589
s 12641
+ 12642 1
= 12643 17
imp 12644 89
all 12645
imp 12646 89
= 12643 5
imp 12648 89
all 12649
imp 12650 89
imp 113 12651
imp 12647 12652
all 12653
s 646
spec 130 12655 2009
spec 12654 649 12656
spec 12639 646 12657
+ 9245 640
+ 12659 1
= 12660 12429
imp 12661 89
all 12662
imp 12663 89
= 12605 12659
imp 12665 89
all 12666
imp 12667 89
+ 9609 866
= 12622 12669
imp 12670 89
all 12671
imp 12672 89
+ 12669 1
= 12674 5
imp 12675 89
all 12676
imp 12677 89
imp 12678 12637
imp 12673 12679
+ 645 638
spec 12654 12681 12656
spec 12680 649 12682
+ 9245 638
+ 12684 1
= 12685 12659
imp 12686 89
all 12687
imp 12688 89
= 12605 12684
imp 12690 89
all 12691
imp 12692 89
+ 9609 640
= 12622 12694
imp 12695 89
all 12696
imp 12697 89
+ 12694 1
= 12699 5
imp 12700 89
all 12701
imp 12702 89
imp 12703 12637
imp 12698 12704
+ 645 376
spec 12654 12706 12656
spec 12705 12681 12707
= 12655 12706
= 12604 1
imp 12710 12637
spec 115 12655 2009
spec 12711 12706 12712
= 1 12684
addS 645 117
law 12715
refl 12706
law 12717
subst 12714 12706 12655 12716 12718
mp 12709 12713 12719
mp 12693 12708 12720
+ 9245 1
= 12722 9245
imp 12723 89
all 12724
imp 12725 89
+ 9609 1
= 12727 9609
imp 12728 89
all 12729
imp 12730 89
+ 9609 5
= 12699 12732
imp 12733 89
all 12734
imp 12735 89
imp 4629 12736
imp 12731 12737
+ 12640 1
= 12739 12640
imp 12740 89
all 12741
imp 12742 89
+ 12640 17
+ 12744 1
+ 12640 5
= 12745 12746
imp 12747 89
all 12748
imp 12749 89
imp 113 12750
imp 12743 12751
all 12752
+ 10714 1
= 12754 117
imp 12755 89
all 12756
imp 12757 89
+ 10714 17
+ 12759 1
= 12760 140
imp 12761 89
all 12762
imp 12763 89
imp 113 12764
imp 12758 12765
all 12766
all 12767
spec 149 645 2009
spec 12768 645 12769
spec 12753 376 12770
spec 12738 638 12771
spec 97 645 2009
mp 12726 12772 12773
mp 644 12774 2009
mp 12689 12721 12775
mp 12668 12683 12776
+ 1021 1
= 12778 12429
imp 12779 89
all 12780
imp 12781 89
= 12660 1021
imp 12783 89
all 12784
imp 12785 89
= 12674 12623
imp 12787 89
all 12788
imp 12789 89
+ 12623 1
= 12791 5
imp 12792 89
all 12793
imp 12794 89
imp 12795 12678
imp 12790 12796
+ 12640 1286
+ 12798 1
= 12799 17
imp 12800 89
all 12801
imp 12802 89
= 12799 5
imp 12804 89
all 12805
imp 12806 89
imp 113 12807
imp 12803 12808
all 12809
spec 130 12681 2009
spec 12810 648 12811
spec 12797 649 12812
* 640 173
+ 12814 1
= 12815 1021
imp 12816 89
all 12817
imp 12818 89
= 12660 12814
imp 12820 89
all 12821
imp 12822 89
* 866 376
= 12674 12824
imp 12825 89
all 12826
imp 12827 89
+ 12824 1
= 12829 5
imp 12830 89
all 12831
imp 12832 89
imp 12833 12678
imp 12828 12834
* 638 6
spec 12810 12836 12811
spec 12835 648 12837
= 12681 12836
= 12659 1
imp 12840 12678
spec 115 12681 2009
spec 12841 12836 12842
= 1 12814
mulS 638 5
law 12845
refl 12836
law 12847
subst 12844 12836 12681 12846 12848
mp 12839 12843 12849
mp 12823 12838 12850
= 12829 1174
imp 12852 89
all 12853
imp 12854 89
imp 9442 12855
imp 9608 12856
= 2222 1286
imp 12858 89
all 12859
imp 12860 89
* 1286 17
+ 12862 1
= 12863 1287
imp 12864 89
all 12865
imp 12866 89
imp 113 12867
imp 12861 12868
all 12869
= 2351 117
imp 12871 89
all 12872
imp 12873 89
* 2190 17
+ 12875 1
= 12876 153
imp 12877 89
all 12878
imp 12879 89
imp 113 12880
imp 12874 12881
all 12882
all 12883
spec 162 638 2009
spec 12884 638 12885
spec 12870 6 12886
spec 12857 1 12887
mp 9604 12888 9642
mp 191 12889 2009
mp 12819 12851 12890
mp 12786 12813 12891
= 649 649
spec 12780 17 2009
mp 12893 12894 12543
intro 12895
mp 12782 12892 12896
mp 12664 12777 12897
mp 12619 12658 12898
= 649 646
= 12429 1
imp 12901 12633
spec 115 649 2009
spec 12902 646 12903
= 1 12414
refl 646
law 12906
subst 12905 646 272 2009 12907
subst 12901 272 646 12908 2009
mp 12900 12904 12909
mp 12615 12899 12910
mp 12609 12610 12911
intro 12912
mp 191 12913 5194
intro 12914
dne 12915
intro 12916
intro 12917
intro 12918
gen 12919
gen 12920
gen 12921
gen 12922
gen 12923
gen 12924
mp 659 12603 12925
intro 12926
imp 1944 89
spec 215 1 2009
spec 214 5 12929
imp 365 357
spec 211 5 2009
spec 12931 1 12932
mp 205 12933 2009
mp 209 12930 12934
imp 2010 126
spec 115 5 2009
spec 12936 1 12937
subst 1944 1 5 2009 3583
mp 109 12938 12939
mp 113 2009 12940
intro 12941
mp 12928 12935 12942
intro 12943
gen 12944
gen 12945
mp 637 12927 12946
intro 12947
+ 5 263
= 12949 132
spec 3831 263 2009
* 5 505
+ 17 12952
= 12953 1
= 25 42
spec 15 5 2009
spec 12955 263 12956
subst 12954 264 132 12373 12957
mp 12950 12951 12958
intro 12959
mp 3833 2009 12960
intro 12961
gen 12962
mp 267 12366 12963
intro 12964
dne 12965
intro 12966
gen 12967
gen 12968
gen 12969
gen 12970
mp 634 12948 12971
intro 12972
= 7 132
imp 12974 89
all 12975
imp 12976 89
* 6 272
s 12978
* 12979 1
* 11672 17
s 12981
= 12980 12982
imp 12983 89
all 12984
imp 12985 89
imp 12977 12986
all 12987
imp 12988 89
all 12989
imp 209 445
imp 322 12991
all 12992
* 6 589
s 12994
* 12995 1
* 10314 17
s 12997
= 12996 12998
imp 12999 89
all 13000
imp 13001 89
imp 500 13002
all 13003
imp 13004 89
all 13005
imp 13006 89
imp 12993 13007
imp 437 13008
spec 519 17 2009
spec 13009 5 13010
mp 570 13011 2009
mp 577 13012 2009
+ 11677 117
= 5 13014
imp 13015 89
all 13016
imp 13017 89
imp 13018 89
imp 12229 13019
imp 13020 89
imp 776 11328
imp 760 13022
all 13023
all 13024
imp 13025 89
imp 13021 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
s 12368
* 504 272
+ 13033 17
* 13032 13034
+ 272 13035
= 13036 539
imp 13037 89
all 13038
imp 13039 89
imp 13040 89
imp 537 13041
imp 13042 89
* 11699 117
s 13044
* 11698 596
+ 13046 132
* 13045 13047
+ 596 13048
= 13049 598
imp 13050 89
all 13051
imp 13052 89
imp 13053 89
imp 595 13054
imp 13055 89
imp 605 13056
imp 588 13057
all 13058
all 13059
imp 13060 89
imp 13043 13061
imp 13062 89
s 395
* 257 132
+ 13065 5
* 13064 13066
+ 132 13067
spec 13029 13068 2009
= 25 504
imp 13070 89
all 13071
imp 13072 89
imp 126 10542
spec 180 5 2009
spec 13074 257 13075
= 133 504
imp 13077 89
all 13078
imp 13079 89
imp 2061 126
imp 6695 13081
spec 5363 117 5364
spec 13082 257 13083
mp 3111 13084 2009
+ 10213 1
= 13086 504
imp 13087 89
all 13088
imp 13089 89
= 133 10213
imp 13091 89
all 13092
imp 13093 89
* 51 272
= 1334 13095
imp 13096 89
all 13097
imp 13098 89
+ 13095 1
= 13100 5
imp 13101 89
all 13102
imp 13103 89
imp 13104 2061
imp 13099 13105
imp 113 2657
imp 2041 13107
all 13108
spec 130 117 2009
spec 13109 9735 13110
spec 13106 257 13111
= 117 9735
imp 6527 2061
spec 115 117 2009
spec 13114 9735 13115
= 1 10213
spec 56 117 2009
refl 9735
law 13119
subst 13117 9735 117 13118 13120
mp 13113 13116 13121
mp 13094 13112 13122
= 309 376
imp 13124 89
all 13125
imp 13126 89
= 309 638
imp 13128 89
all 13129
imp 13130 89
= 13100 645
imp 13132 89
all 13133
imp 13134 89
imp 2061 13135
imp 13131 13136
= 309 640
imp 13138 89
all 13139
imp 13140 89
+ 9331 1
= 13142 1021
imp 13143 89
all 13144
imp 13145 89
imp 113 13146
imp 13141 13147
all 13148
= 13142 153
imp 13150 89
all 13151
imp 13152 89
imp 113 13153
imp 570 13154
all 13155
all 13156
spec 162 51 2009
spec 13157 173 13158
spec 13149 117 13159
spec 13137 117 13160
spec 313 17 2009
mp 13127 13161 13162
spec 97 117 2009
mp 4394 13163 13164
mp 13090 13123 13165
mp 13080 13085 13166
mp 13073 13076 13167
mp 537 2009 13168
* 1 13066
+ 13170 132
* 13171 258
+ 13172 5
= 13068 13173
spec 13038 13171 2009
s 547
* 13176 13034
+ 272 13177
* 1 13034
+ 13179 272
* 13180 505
+ 13181 17
= 13178 13182
s 12230
* 11671 589
+ 13185 5
* 13184 13186
+ 589 13187
* 1 13186
+ 13189 589
* 13190 11672
+ 13191 5
= 13188 13192
all 13193
s 12253
* 11698 17
+ 13196 5
* 13195 13197
+ 17 13198
* 1 13197
+ 13200 17
* 13201 11699
+ 13202 5
= 13199 13203
all 13204
all 13205
spec 532 257 2009
spec 13206 132 13207
spec 13194 5 13208
spec 13183 1 13209
mp 13174 13175 13210
intro 13211
mp 13040 13169 13212
intro 13213
mp 13043 2009 13214
= 12308 13048
imp 13216 89
all 13217
imp 13218 89
* 10875 1
= 13220 5
imp 13221 89
all 13222
imp 13223 89
+ 767 5
= 13225 10912
imp 13226 89
all 13227
imp 13228 89
imp 13229 89
imp 10911 13230
imp 13231 89
imp 13224 13232
imp 10919 13233
+ 13185 117
* 12982 13235
= 174 10921
imp 13237 89
all 13238
imp 13239 89
+ 10926 17
= 800 13241
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
imp 13240 13246
imp 13247 89
* 10921 1
= 13249 5
imp 13250 89
all 13251
imp 13252 89
+ 800 5
= 13254 13241
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
imp 13240 13259
imp 13260 89
imp 13253 13261
imp 13248 13262
all 13263
= 174 11445
imp 13265 89
all 13266
imp 13267 89
+ 11450 17
= 1239 13269
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
imp 13268 13274
imp 13275 89
* 11445 1
= 13277 5
imp 13278 89
all 13279
imp 13280 89
+ 1239 5
= 13282 13269
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
imp 13268 13287
imp 13288 89
imp 13281 13289
imp 13276 13290
all 13291
all 13292
= 1501 539
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
imp 537 13298
imp 13299 89
+ 1501 5
= 13301 539
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
imp 537 13306
imp 13307 89
imp 551 13308
imp 13300 13309
all 13310
all 13311
all 13312
spec 565 589 2009
spec 13313 272 13314
spec 13293 5 13315
spec 13264 1 13316
spec 13234 13236 13317
mp 605 13318 2009
= 12308 13045
imp 13320 89
all 13321
imp 13322 89
* 866 596
s 13324
* 13325 132
s 13326
= 13220 13327
imp 13328 89
all 13329
imp 13330 89
* 13327 5
= 13220 13332
imp 13333 89
all 13334
imp 13335 89
imp 13331 13336
= 13249 17
imp 13338 89
all 13339
imp 13340 89
= 13249 69
imp 13342 89
all 13343
imp 13344 89
imp 13341 13345
all 13346
spec 342 12979 2009
spec 13347 12982 13348
spec 13337 13235 13349
* 6 596
s 13351
* 13352 1
= 13353 13327
imp 13354 89
all 13355
imp 13356 89
imp 5237 13357
spec 13358 5 2009
mp 588 13359 2009
mp 13323 13350 13360
mp 13219 13319 13361
intro 13362
intro 13363
gen 13364
gen 13365
mp 13060 13215 13366
intro 13367
mp 13063 13069 13368
intro 13369
mp 13031 2009 13370
intro 13371
gen 13372
mp 12990 13013 13373
intro 13374
dne 13375
intro 13376
intro 13377
intro 13378
gen 13379
gen 13380
gen 13381
gen 13382
mp 629 12973 13383
intro 13384
mp 537 2009 2009
intro 13386
intro 13387
mp 545 2009 13388
intro 13389
dne 13390
mp 537 2009 13391
mp 543 2009 2009
intro 13393
intro 13394
mp 545 2009 13395
intro 13396
dne 13397
+ 589 17
= 13399 13014
imp 13400 89
all 13401
imp 13402 89
= 12230 17
imp 13404 89
all 13405
+ 596 117
+ 11704 132
= 13407 13408
imp 13409 89
all 13410
imp 13411 89
* 8 11672
+ 13413 117
= 13399 13414
spec 13410 8 2009
* 18 11699
+ 13417 132
= 8672 13418
* 5 11672
+ 13420 117
refl 589
law 13422
subst 2917 589 13421 2009 13423
* 17 11699
+ 13425 132
+ 13426 1
= 13427 13418
* 11699 5
= 1 13429
refl 12230
law 13431
subst 13430 12230 17 2009 13432
subst 2026 17 12230 13433 2063
+ 13426 13429
= 13435 1
* 1 7842
* 5 7842
+ 273 117
+ 13438 13439
+ 5 13440
+ 4851 13441
+ 13437 13442
+ 1 13443
= 1 13418
= 13418 1
+ 13438 273
+ 5 13447
+ 4851 13448
+ 13437 13449
+ 1 13450
+ 13451 117
* 272 589
* 5 13453
* 17 13453
+ 13455 9135
+ 17 13456
+ 927 13457
+ 13454 13458
+ 5 13459
+ 13460 132
= 13461 1
+ 13450 117
+ 1 13463
+ 13459 132
+ 5 13465
= 13466 8
= 13465 1
+ 13449 117
+ 13437 13469
+ 13458 132
+ 13454 13471
+ 13454 1
= 13472 13473
= 13471 1
+ 13448 117
+ 4851 13476
+ 13457 132
+ 927 13478
= 13479 4831
= 13478 1
+ 13447 117
+ 5 13482
+ 13456 132
+ 17 13484
= 13485 25
+ 13456 1
+ 9135 1
+ 13455 13488
= 13487 13489
* 589 596
* 117 13491
+ 13492 5
+ 13493 1
+ 13492 8
= 13494 13495
all 13496
spec 23 13438 2009
spec 13497 273 13498
spec 13490 117 13499
refl 13483
law 13501
subst 13486 13482 13440 13500 13502
+ 13457 1
+ 17 13487
= 13504 13505
+ 117 8
= 164 13507
all 13508
spec 23 5 2009
spec 13509 13447 13510
spec 13506 117 13511
subst 13481 13483 13441 13503 13512
refl 13477
law 13514
subst 13480 13476 13441 13513 13515
+ 13458 1
+ 927 13504
= 13517 13518
+ 4836 5
+ 13520 1
+ 4836 8
= 13521 13522
all 13523
spec 23 4851 2009
spec 13524 13448 13525
spec 13519 117 13526
subst 13475 13477 13442 13516 13527
refl 13470
law 13529
subst 13474 13469 13442 13528 13530
+ 13459 1
+ 13454 13517
= 13532 13533
* 17 13491
+ 13535 5
+ 13536 1
+ 13535 8
= 13537 13538
all 13539
spec 23 13437 2009
spec 13540 13449 13541
spec 13534 117 13542
subst 13468 13470 13443 13531 13543
refl 13464
law 13545
subst 13467 13463 13443 13544 13546
+ 13460 1
+ 5 13532
= 13548 13549
spec 23 1 2009
spec 22 13450 13551
spec 13550 117 13552
subst 13462 13464 13444 13547 13553
= 13418 12403
= 13417 1
+ 7842 272
+ 51 13557
* 13 13558
+ 5 17
+ 13453 589
+ 51 13561
* 13560 13562
= 13563 1
+ 13437 4851
+ 1 13565
+ 13566 13448
+ 13454 927
+ 5 13568
+ 13569 13457
= 13570 1
+ 13565 13448
+ 1 13572
+ 13568 13457
+ 5 13574
= 13575 8
+ 13568 1
+ 13454 4831
= 13577 13578
spec 13540 4851 13541
spec 13579 13448 13580
refl 13573
law 13582
subst 13576 13572 13450 13581 13583
+ 13569 1
+ 5 13577
= 13585 13586
spec 22 13565 13551
spec 13587 13448 13588
subst 13571 13573 13451 13584 13589
* 1 13558
* 5 13558
+ 13591 13592
* 5 13562
* 17 13562
+ 13594 13595
= 13596 1
+ 13566 13592
+ 13569 13595
= 13599 13585
= 13595 1
* 5 51
* 5 13557
+ 13602 13603
* 17 51
* 17 13561
+ 13605 13606
= 13607 1
+ 5 13603
+ 17 13606
= 13610 25
+ 13453 1
* 17 13612
+ 13455 70
= 13613 13614
* 117 8
+ 153 331
= 13616 13617
all 13618
spec 74 5 2009
spec 13619 7842 13620
spec 13615 272 13621
refl 13609
law 13623
subst 13611 13603 13447 13622 13624
+ 1 13606
= 13607 13626
refl 13604
law 13628
subst 13627 13602 5 8396 13629
subst 13608 13609 13448 13625 13630
* 17 309
+ 13605 70
= 13632 13633
spec 13619 51 13620
spec 13634 13557 13635
subst 13601 13604 13448 13631 13636
refl 13598
law 13638
subst 13600 13592 13448 13637 13639
+ 1 13595
= 13596 13641
= 13594 1
* 1 13557
+ 52 13644
* 5 13561
+ 13602 13646
= 13647 1
+ 1 13644
+ 5 13646
= 13650 8
* 5 13612
+ 13454 59
= 13652 13653
spec 74 1 2009
spec 73 7842 13655
spec 13654 272 13656
refl 13649
law 13658
subst 13651 13644 13565 13657 13659
+ 1 13646
= 13647 13661
refl 13645
law 13663
subst 13662 52 1 5915 13664
subst 13648 13649 13566 13660 13665
* 5 309
+ 13602 59
= 13667 13668
spec 73 51 13655
spec 13669 13557 13670
subst 13643 13645 13566 13666 13671
refl 13593
law 13673
subst 13642 13591 13566 13672 13674
subst 13597 13598 13567 13640 13675
* 13560 1
+ 59 70
= 13677 13678
spec 80 1 2009
spec 79 5 13680
spec 13679 13558 13681
subst 13564 13593 13567 13676 13682
subst 13564 13567 13451 13590 13683
* 13 11672
* 13560 11699
= 13686 13677
= 11699 1
+ 13557 51
+ 13561 51
= 13690 1
+ 7842 3238
+ 13453 309
+ 51 13612
= 13693 13694
+ 13491 8
+ 13491 1
+ 5 13697
= 13696 13698
all 13699
spec 34 7842 2009
spec 13700 51 13701
spec 13695 272 13702
+ 7842 2069
+ 13453 2088
= 13705 13612
refl 13704
law 13707
subst 13706 2069 3238 3243 13708
+ 13561 1
+ 13453 1493
= 13710 13711
+ 13491 5
+ 13713 1
= 13714 13696
all 13715
spec 23 7842 2009
spec 13716 272 13717
spec 13712 51 13718
subst 13691 13704 13692 13709 13719
subst 13691 13692 13558 13703 13720
s 13557
= 1 13690
+ 13557 0
s 13724
+ 13561 0
s 13726
= 13727 198
add0 13557
law 13729
refl 13725
law 13731
subst 13728 13724 13557 13730 13732
addS 13557 0
law 13734
subst 13691 13725 13722 13733 13735
refl 13689
law 13737
subst 13723 13689 13722 13736 13738
= 11699 198
= 11698 1
* 2659 272
* 3238 589
= 13743 1
+ 272 7842
spec 3241 7842 3242
+ 13095 7842
* 51 589
+ 13748 13453
+ 1 13453
= 13749 13750
spec 56 272 2009
refl 13747
law 13753
subst 13751 13095 272 13752 13754
* 3238 1
+ 55 1273
= 13756 13757
+ 51 5
* 13759 1
+ 55 59
= 13760 13761
all 13762
spec 80 51 2009
spec 13763 132 13764
spec 13758 272 13765
subst 13744 13747 13745 13755 13766
subst 13744 13745 13557 13746 13767
= 11698 8455
refl 11671
law 13770
subst 13769 638 2659 2683 13771
subst 13741 13742 13557 13768 13772
refl 11672
law 13774
subst 13740 11671 13557 13773 13775
subst 13688 13722 13689 13739 13776
subst 13688 13689 13558 13721 13777
refl 13685
law 13779
subst 13687 11672 13558 13778 13780
= 13417 11704
spec 12955 1 12956
refl 13413
law 13784
subst 13782 8 13 13783 13785
subst 13556 13685 13559 13781 13786
subst 13556 13559 13451 13684 13787
refl 13414
law 13789
subst 13555 13413 13451 13788 13790
subst 13446 13452 13444 13554 13791
subst 13445 13414 13444 13792 13790
+ 13441 13566
+ 9135 132
+ 13455 13795
+ 17 13796
+ 13797 13569
= 13798 1
+ 4851 13440
+ 13437 13800
+ 1 13801
+ 5 13802
+ 927 13796
+ 13454 13804
+ 5 13805
+ 17 13806
= 13807 1
+ 5 13801
+ 1 13809
+ 17 13805
+ 5 13811
= 13812 8
= 13811 1
+ 5 13800
+ 13437 13815
+ 17 13804
+ 13454 13817
= 13818 13473
+ 17 4831
+ 927 25
= 13820 13821
+ 5 118
= 13507 13823
all 13824
spec 34 5 2009
spec 13825 4851 13826
spec 13822 13440 13827
refl 13816
law 13829
subst 13819 13815 13442 13828 13830
+ 17 13473
+ 13454 25
= 13832 13833
spec 13825 13437 13826
spec 13834 13800 13835
subst 13814 13816 13443 13831 13836
refl 13810
law 13838
subst 13813 13809 13443 13837 13839
spec 13825 1 13826
spec 32 13801 13841
subst 13808 13810 13444 13840 13842
+ 13440 13566
+ 5 13844
+ 13796 13569
+ 17 13846
= 13847 25
= 13846 1
+ 4851 13439
+ 13437 13850
+ 1 13851
+ 13438 13852
+ 927 13795
+ 13454 13854
+ 5 13855
+ 13455 13856
= 13857 1
+ 13438 13851
+ 1 13859
+ 13455 13855
+ 5 13861
= 13862 8
= 13861 1
+ 13438 13850
+ 13437 13865
+ 13455 13854
+ 13454 13867
= 13868 13473
+ 13455 4831
+ 13455 1
+ 927 13871
= 13870 13872
+ 13492 1
+ 5 13874
= 13495 13875
all 13876
spec 34 13438 2009
spec 13877 4851 13878
spec 13873 13439 13879
refl 13866
law 13881
subst 13869 13865 13800 13880 13882
+ 13455 13473
+ 13454 13871
= 13884 13885
spec 13877 13437 13878
spec 13886 13850 13887
subst 13864 13866 13801 13883 13888
refl 13860
law 13890
subst 13863 13859 13801 13889 13891
+ 13455 8
+ 5 13871
= 13893 13894
spec 13877 1 13878
spec 13895 13851 13896
subst 13858 13860 13802 13892 13897
+ 13439 13566
+ 13438 13899
+ 13795 13569
+ 13455 13901
= 13902 13871
= 13901 1
+ 4851 117
+ 13437 13905
+ 1 13906
+ 273 13907
+ 927 132
+ 13454 13909
+ 5 13910
+ 9135 13911
= 13912 1
+ 273 13906
+ 1 13914
+ 9135 13910
+ 5 13916
= 13917 8
= 13916 1
+ 273 13905
+ 13437 13920
+ 9135 13909
+ 13454 13922
= 13923 13473
+ 9135 4831
+ 927 13488
= 13925 13926
+ 9935 8
+ 9935 1
+ 5 13929
= 13928 13930
all 13931
spec 34 273 2009
spec 13932 4851 13933
spec 13927 117 13934
refl 13921
law 13936
subst 13924 13920 13850 13935 13937
+ 9135 13473
+ 13454 13488
= 13939 13940
spec 13932 13437 13933
spec 13941 13905 13942
subst 13919 13921 13851 13938 13943
refl 13915
law 13945
subst 13918 13914 13851 13944 13946
+ 9135 8
+ 5 13488
= 13948 13949
spec 13932 1 13933
spec 13950 13906 13951
subst 13913 13915 13852 13947 13952
+ 117 13566
+ 273 13954
+ 132 13569
+ 9135 13956
= 13957 13488
= 13956 1
+ 117 13565
+ 1 13960
+ 132 13568
+ 5 13962
= 13963 8
= 13962 1
+ 117 4851
+ 13437 13966
+ 132 927
+ 13454 13968
= 13969 13473
= 133 12403
spec 15 117 2009
spec 13971 4851 13972
refl 13967
law 13974
subst 13970 13966 13905 13973 13975
+ 132 13473
+ 13454 133
= 13977 13978
+ 272 8
+ 5 1334
= 13980 13981
all 13982
spec 34 117 2009
spec 13983 13437 13984
spec 13979 4851 13985
subst 13965 13967 13906 13976 13986
refl 13961
law 13988
subst 13964 13960 13906 13987 13989
spec 13983 1 13984
spec 8707 13565 13991
subst 13959 13961 13907 13990 13992
refl 13955
law 13994
subst 13958 13954 13907 13993 13995
+ 13795 1
+ 9135 133
= 13997 13998
+ 9935 5
+ 14000 1
= 14001 13928
all 14002
spec 23 273 2009
spec 14003 117 14004
spec 13999 13566 14005
subst 13904 13955 13908 13996 14006
subst 13904 13908 13852 13953 14007
refl 13900
law 14009
subst 13903 13899 13852 14008 14010
+ 13796 1
+ 13455 13997
= 14012 14013
spec 13497 13439 13498
spec 14014 13566 14015
subst 13849 13900 13853 14011 14016
subst 13849 13853 13802 13898 14017
refl 13845
law 14019
subst 13848 13844 13802 14018 14020
+ 13797 1
+ 17 14012
= 14022 14023
spec 13509 13440 13510
spec 14024 13566 14025
subst 13799 13845 13803 14021 14026
subst 13799 13803 13444 13843 14027
+ 13441 12230
+ 13797 13429
= 14030 14022
= 13429 1
* 13558 1
* 13562 5
= 14034 1
* 13557 1
+ 55 14036
* 13561 5
+ 238 14038
= 14039 1
+ 1 14036
+ 5 14038
= 14042 8
= 14038 1
+ 7890 1273
* 13453 5
+ 14046 9858
= 14047 1
+ 13437 1273
+ 13454 9858
= 14050 13473
= 1544 8455
spec 66 272 2009
spec 14052 1 14053
refl 14049
law 14055
subst 14051 1273 4851 14054 14056
+ 1 9858
= 14047 14058
= 14046 1
* 132 4851
* 272 927
= 14062 1
* 6166 272
* 273 1
* 5 1273
= 14065 14066
spec 85 132 8585
spec 14067 272 14068
* 1418 272
* 7871 589
= 14071 8455
spec 7834 1 7835
refl 14070
law 14074
subst 14072 1418 6166 14073 14075
= 1 14071
spec 9862 1 9863
spec 7874 272 14078
subst 14077 14070 14061 14079 14075
subst 14063 14070 14064 14076 14080
subst 14063 14064 13437 14069 14081
* 272 9858
= 14083 1273
refl 7891
law 14085
subst 14084 1273 4851 14054 14086
* 13453 1
* 272 1544
= 14088 14089
spec 9862 272 9863
spec 14090 1 14091
subst 14060 7891 14061 14087 14092
subst 14060 14061 13437 14082 14093
refl 14045
law 14095
subst 14059 7890 13437 14094 14096
subst 14048 14049 13565 14057 14097
* 13561 1
+ 14088 1544
= 14099 14100
* 13713 1
* 13491 1
+ 14103 59
= 14102 14104
all 14105
spec 80 7842 2009
spec 14106 272 14107
spec 14101 1 14108
subst 14044 14045 13565 14098 14109
refl 14041
law 14111
subst 14043 14036 13565 14110 14112
+ 1 14038
= 14039 14114
spec 56 1 2009
refl 14037
law 14117
subst 14115 55 1 14116 14118
subst 14040 14041 13566 14113 14119
* 13562 1
+ 55 14099
= 14121 14122
spec 13763 13557 13764
spec 14123 1 14124
subst 14035 14037 13566 14120 14125
= 13429 64
subst 14127 11672 13558 13778 13432
subst 14032 14033 13566 14126 14128
refl 14029
law 14130
subst 14031 12230 13566 14129 14131
+ 1 13429
= 13435 14133
= 13426 1
= 13426 12403
= 13425 1
= 13425 70
refl 13420
law 14139
subst 14138 11672 13558 13778 14140
subst 14137 13592 13448 13637 14141
refl 13421
law 14143
subst 14136 13420 13448 14142 14144
subst 14135 13476 13441 13513 14145
+ 13421 12230
refl 14147
law 14148
subst 14134 13421 13441 14146 14149
subst 13436 14029 13794 14132 14150
subst 13436 13794 13444 14028 14151
subst 13436 13444 13414 13793 14152
subst 13428 12230 17 13434 14153
subst 13419 13421 589 13424 14154
mp 13415 13416 14155
intro 14156
mp 13412 2009 14157
intro 14158
gen 14159
mp 13406 2009 14160
intro 14161
dne 14162
mp 13403 2009 14163
intro 14164
gen 14165
mp 542 13398 14166
intro 14167
dne 14168
mp 556 13392 14169
intro 14170
intro 14171
intro 14172
gen 14173
gen 14174
gen 14175
gen 14176
gen 14177
mp 566 13385 14178
intro 14179
+ 7828 17
* 743 14181
+ 117 14182
= 14183 1
* 1 1860
* 1 7318
* 117 117
* 17 14187
* 1 14188
+ 17 7318
+ 5 14190
+ 14189 14191
+ 14186 14192
+ 14185 14193
+ 64 14194
* 5 14181
+ 14196 117
* 14197 638
+ 14198 17
= 1 14199
= 14199 1
+ 14189 14190
+ 14186 14202
+ 14185 14203
+ 64 14204
+ 14205 5
* 5 7830
* 132 132
* 117 14208
* 5 14209
+ 117 7838
+ 14210 14211
+ 7839 14212
+ 14207 14213
+ 7157 14214
+ 14215 17
= 14216 1
+ 14204 5
+ 64 14218
+ 14214 17
+ 7157 14220
+ 7157 1
= 14221 14222
= 14220 1
+ 14203 5
+ 14185 14225
+ 14213 17
+ 14207 14227
+ 14207 1
= 14228 14229
= 14227 1
+ 14202 5
+ 14186 14232
+ 14212 17
+ 7839 14234
+ 7839 1
= 14235 14236
= 14234 1
+ 14190 5
+ 14189 14239
+ 14211 17
+ 14210 14241
+ 14210 1
= 14242 14243
= 14241 1
+ 5 7318
+ 17 14246
+ 117 25
+ 17 118
= 14248 14249
spec 8708 5 8709
spec 14250 7318 14251
+ 7318 5
+ 17 14253
+ 7838 17
+ 117 14255
= 14256 118
+ 7838 1
+ 1 7838
= 14258 14259
spec 15 7318 2009
spec 14260 5 14261
refl 14254
law 14263
subst 14257 14253 14246 14262 14264
+ 14211 1
+ 117 14258
= 14266 14267
spec 8724 7318 8725
spec 14268 5 14269
subst 14245 14254 14247 14265 14270
subst 14245 14247 14191 14252 14271
refl 14240
law 14273
subst 14244 14239 14191 14272 14274
+ 14212 1
+ 14210 14266
= 14276 14277
* 272 272
* 132 14279
* 17 14280
+ 14281 5
+ 14282 1
+ 14281 8
= 14283 14284
all 14285
spec 23 14189 2009
spec 14286 14190 14287
spec 14278 5 14288
subst 14238 14240 14192 14275 14289
refl 14233
law 14291
subst 14237 14232 14192 14290 14292
+ 14213 1
+ 7839 14276
= 14294 14295
* 17 7842
+ 14297 5
+ 14298 1
+ 14297 8
= 14299 14300
all 14301
spec 23 14186 2009
spec 14302 14202 14303
spec 14296 5 14304
subst 14231 14233 14193 14293 14305
refl 14226
law 14307
subst 14230 14225 14193 14306 14308
+ 14214 1
+ 14207 14294
= 14310 14311
* 17 874
+ 14313 5
+ 14314 1
+ 14313 8
= 14315 14316
all 14317
spec 23 14185 2009
spec 14318 14203 14319
spec 14312 5 14320
subst 14224 14226 14194 14309 14321
refl 14219
law 14323
subst 14223 14218 14194 14322 14324
+ 14215 1
+ 7157 14310
= 14326 14327
+ 14253 1
+ 7318 8
= 14329 14330
all 14331
spec 23 64 2009
spec 14332 14204 14333
spec 14328 5 14334
subst 14217 14219 14195 14325 14335
= 14199 42
= 14198 1
+ 14186 17
+ 64 14339
* 14340 8648
+ 7839 117
+ 7157 14342
* 14343 2659
= 14344 1
+ 64 14185
+ 14346 14203
+ 7157 14207
+ 14348 1
+ 7157 14229
= 14349 14350
spec 14332 14185 14333
spec 14351 14203 14352
* 64 8648
* 14339 8648
+ 14354 14355
* 7157 2659
* 14342 2659
+ 14357 14358
= 14359 1
+ 14346 14355
+ 14348 14358
= 14362 14349
= 14358 1
+ 14186 14189
+ 14365 14190
+ 7839 14210
+ 14367 1
+ 7839 14243
= 14368 14369
spec 14302 14189 14303
spec 14370 14190 14371
* 14186 8648
* 17 8648
+ 14373 14374
* 7839 2659
* 117 2659
+ 14376 14377
= 14378 1
+ 14365 14374
+ 14367 14377
= 14381 14368
= 14377 1
+ 13605 7318
* 117 51
+ 14385 7838
= 14386 14259
spec 53 17 2009
refl 14384
law 14389
subst 14387 13605 17 14388 14390
* 117 309
+ 14385 331
= 14392 14393
* 132 8
+ 6051 1418
= 14395 14396
all 14397
spec 74 17 2009
spec 14398 51 14399
spec 14394 117 14400
subst 14383 14384 14190 14391 14401
refl 14380
law 14403
subst 14382 14374 14190 14402 14404
+ 1 14377
= 14378 14406
= 14376 1
* 14186 51
* 14186 117
+ 14409 14410
* 7839 51
* 7839 132
+ 14412 14413
= 14414 1
+ 14186 14410
+ 7839 14413
= 14417 14236
= 14413 1
* 7318 117
* 1 14420
* 7838 132
* 5 14422
= 14423 59
* 7838 1
* 117 1418
= 14425 14426
all 8596
spec 86 17 2009
spec 14428 117 14429
spec 14427 117 14430
refl 14421
law 14432
subst 14424 14420 14188 14431 14433
* 7839 1
* 5 14425
= 14435 14436
spec 85 7318 8585
spec 14437 117 14438
subst 14419 14421 14189 14434 14439
refl 14416
law 14441
subst 14418 14410 14189 14440 14442
+ 1 14413
= 14414 14444
spec 53 14186 2009
refl 14411
law 14447
subst 14445 14409 14186 14446 14448
subst 14415 14416 14365 14443 14449
* 7839 309
+ 14412 14435
= 14451 14452
* 14297 8
* 14297 5
* 14297 1
+ 14455 14456
= 14454 14457
all 14458
spec 74 14186 2009
spec 14459 51 14460
spec 14453 117 14461
subst 14408 14411 14365 14450 14462
refl 14375
law 14464
subst 14407 14373 14365 14463 14465
subst 14379 14380 14366 14405 14466
* 14342 1
+ 14435 331
= 14468 14469
* 14298 1
+ 14456 59
= 14471 14472
all 14473
spec 80 14186 2009
spec 14474 17 14475
spec 14470 8648 14476
subst 14364 14375 14366 14467 14477
subst 14364 14366 14203 14372 14478
refl 14361
law 14480
subst 14363 14355 14203 14479 14481
+ 1 14358
= 14359 14483
= 14357 1
* 64 51
* 64 117
+ 14486 14487
* 7157 51
* 7157 132
+ 14489 14490
= 14491 1
+ 64 14487
+ 7157 14490
= 14494 14222
* 7157 1
* 5 70
= 14496 14497
spec 85 5 8585
spec 14498 117 14499
refl 14493
law 14501
subst 14495 14487 14185 14500 14502
+ 1 14490
= 14491 14504
spec 53 64 2009
refl 14488
law 14507
subst 14505 14486 64 14506 14508
subst 14492 14493 14346 14503 14509
* 7157 309
+ 14489 14496
= 14511 14512
* 7318 8
* 7318 5
* 7318 1
+ 14515 14516
= 14514 14517
all 14518
spec 74 64 2009
spec 14519 51 14520
spec 14513 117 14521
subst 14485 14488 14346 14510 14522
refl 14356
law 14524
subst 14484 14354 14346 14523 14525
subst 14360 14361 14347 14482 14526
* 14343 1
+ 14496 14468
= 14528 14529
* 14253 1
+ 14516 59
= 14531 14532
all 14533
spec 80 64 2009
spec 14534 14339 14535
spec 14530 8648 14536
subst 14345 14356 14347 14527 14537
subst 14345 14347 14205 14353 14538
* 14340 376
* 14343 638
= 14541 14528
= 638 1
spec 13971 51 13972
= 1 2066
= 2066 1
= 2670 198
add0 117
law 14548
refl 8680
law 14550
subst 14547 8429 117 14549 14551
addS 117 0
law 14553
subst 14546 8680 376 14552 14554
refl 8676
law 14556
subst 14545 8676 376 14555 14557
subst 14543 8676 8648 14544 14558
refl 14540
law 14560
subst 14542 376 8648 14559 14561
* 1 638
= 14198 14563
= 14197 1
+ 64 14186
+ 14566 17
+ 7157 7839
+ 14568 1
+ 7157 14236
= 14569 14570
spec 14332 14186 14333
spec 14571 17 14572
= 14197 8672
= 14196 1
* 1 14246
* 5 25
+ 7157 59
= 14577 14578
spec 73 5 13655
spec 14579 7318 14580
= 14196 59
= 14181 1
= 14181 42
spec 7862 17 7863
refl 522
law 14586
subst 14584 426 7318 14585 14587
subst 14583 14253 14246 14262 14588
refl 525
law 14590
subst 14582 522 14246 14589 14591
subst 14575 14576 14566 14581 14592
refl 526
law 14594
subst 14574 525 14566 14593 14595
subst 14565 14567 14340 14573 14596
refl 527
law 14598
subst 14564 526 14340 14597 14599
subst 14338 14540 14341 14562 14600
subst 14338 14341 14205 14539 14601
refl 528
law 14603
subst 14337 527 14205 14602 14604
subst 14201 14206 14195 14336 14605
subst 14200 528 14195 14606 14604
+ 14189 14246
+ 14186 14608
+ 14185 14609
+ 64 14610
+ 17 14611
+ 17 7838
+ 14210 14613
+ 7839 14614
+ 14207 14615
+ 7157 14616
+ 117 14617
= 14618 1
+ 17 14610
+ 64 14620
+ 117 14616
+ 7157 14622
= 14623 14222
= 14622 1
+ 17 14609
+ 14185 14626
+ 117 14615
+ 14207 14628
= 14629 14229
= 14628 1
+ 17 14608
+ 14186 14632
+ 117 14614
+ 7839 14634
= 14635 14236
= 14634 1
+ 14189 14247
+ 117 14613
+ 14210 14639
= 14640 14243
refl 14638
law 14642
subst 14641 14247 14191 14252 14643
+ 117 14243
+ 14210 118
= 14645 14646
spec 8708 14189 8709
spec 14647 14246 14648
subst 14637 14638 14192 14644 14649
refl 14633
law 14651
subst 14636 14632 14192 14650 14652
+ 117 14236
+ 7839 118
= 14654 14655
spec 8708 14186 8709
spec 14656 14608 14657
subst 14631 14633 14193 14653 14658
refl 14627
law 14660
subst 14630 14626 14193 14659 14661
+ 117 14229
+ 14207 118
= 14663 14664
spec 8708 14185 8709
spec 14665 14609 14666
subst 14625 14627 14194 14662 14667
refl 14621
law 14669
subst 14624 14620 14194 14668 14670
+ 117 14222
+ 7157 118
= 14672 14673
spec 8708 64 8709
spec 14674 14610 14675
subst 14619 14621 14195 14671 14676
= 14183 118
= 14182 1
+ 1 1048
+ 51 14680
* 14681 14246
+ 5 1721
+ 51 14683
* 14684 14613
= 14685 1
+ 14185 14365
+ 64 14687
+ 14246 14688
+ 14207 14367
+ 7157 14690
+ 14613 14691
= 14692 1
+ 14189 7318
+ 14186 14694
+ 14185 14695
+ 64 14696
+ 5 14697
+ 14210 7838
+ 7839 14699
+ 14207 14700
+ 7157 14701
+ 17 14702
= 14703 1
+ 5 14696
+ 64 14705
+ 17 14701
+ 7157 14707
= 14708 14222
= 14707 1
+ 5 14695
+ 14185 14711
+ 17 14700
+ 14207 14713
= 14714 14229
= 14713 1
+ 5 14694
+ 14186 14717
+ 17 14699
+ 7839 14719
= 14720 14236
+ 17 14243
+ 14210 25
= 14722 14723
spec 13825 14189 13826
spec 14724 7318 14725
refl 14718
law 14727
subst 14721 14717 14608 14726 14728
+ 17 14236
+ 7839 25
= 14730 14731
spec 13825 14186 13826
spec 14732 14694 14733
subst 14716 14718 14609 14729 14734
refl 14712
law 14736
subst 14715 14711 14609 14735 14737
+ 17 14229
+ 14207 25
= 14739 14740
spec 13825 14185 13826
spec 14741 14695 14742
subst 14710 14712 14610 14738 14743
refl 14706
law 14745
subst 14709 14705 14610 14744 14746
+ 17 14222
+ 7157 25
= 14748 14749
spec 13825 64 13826
spec 14750 14696 14751
subst 14704 14706 14611 14747 14752
+ 7318 14688
+ 5 14754
+ 7838 14691
+ 17 14756
= 14757 25
= 14756 1
+ 7318 14687
+ 64 14760
+ 7838 14690
+ 7157 14762
= 14763 14222
= 14762 1
+ 7318 14365
+ 14185 14766
+ 7838 14367
+ 14207 14768
= 14769 14229
= 14768 1
+ 7318 14189
+ 14186 14772
+ 7838 14210
+ 7839 14774
= 14775 14236
spec 14260 14189 14261
refl 14773
law 14778
subst 14776 14772 14694 14777 14779
+ 7838 14236
+ 7839 14258
= 14781 14782
+ 7842 8
+ 7842 1
+ 5 14785
= 14784 14786
all 14787
spec 34 7318 2009
spec 14788 14186 14789
spec 14783 14189 14790
subst 14771 14773 14695 14780 14791
refl 14767
law 14793
subst 14770 14766 14695 14792 14794
+ 7838 14229
+ 14207 14258
= 14796 14797
spec 14788 14185 14789
spec 14798 14365 14799
subst 14765 14767 14696 14795 14800
refl 14761
law 14802
subst 14764 14760 14696 14801 14803
+ 7838 14222
+ 7157 14258
= 14805 14806
spec 14788 64 14789
spec 14807 14687 14808
subst 14759 14761 14697 14804 14809
refl 14755
law 14811
subst 14758 14754 14697 14810 14812
+ 14613 1
+ 17 14258
= 14814 14815
spec 13509 7318 13510
spec 14816 14688 14817
subst 14693 14755 14698 14813 14818
subst 14693 14698 14611 14753 14819
* 51 14246
* 14680 14246
+ 14821 14822
* 51 14613
* 14683 14613
+ 14824 14825
= 14826 1
+ 14246 14822
+ 14613 14825
= 14829 14814
= 14825 1
+ 14185 14189
+ 14566 14832
+ 14207 14210
+ 14568 14834
= 14835 1
+ 14186 14832
+ 64 14837
+ 7839 14834
+ 7157 14839
= 14840 14222
+ 7839 14229
+ 14207 14236
= 14842 14843
+ 14297 1
+ 5 14845
= 14300 14846
all 14847
spec 34 14186 2009
spec 14848 14185 14849
spec 14844 14189 14850
refl 14838
law 14852
subst 14841 14837 14687 14851 14853
spec 14571 14832 14572
subst 14836 14838 14688 14854 14855
* 1048 14246
+ 14576 14857
* 5 14613
* 1721 14613
+ 14859 14860
= 14861 1
+ 14566 14857
+ 14568 14860
= 14864 14569
= 14860 1
* 1048 5
* 1048 7318
+ 14867 14868
* 1721 17
* 1721 7838
+ 14870 14871
= 14872 1
+ 14185 14868
+ 14207 14871
= 14875 14229
= 14871 1
* 117 7318
* 1 14878
* 132 7838
* 5 14880
= 14881 59
= 14880 1
* 426 117
* 7828 132
= 14885 6166
refl 14884
law 14887
subst 14886 426 7318 14585 14888
= 1 14885
* 7828 1
* 132 331
= 14891 14892
spec 7875 17 7876
spec 14893 117 14894
subst 14890 14884 14878 14895 14888
subst 14883 14884 14420 14889 14896
subst 14883 14420 14188 14431 14897
refl 14879
law 14899
subst 14882 14878 14188 14898 14900
spec 8584 7318 8586
subst 14877 14879 14189 14901 14902
refl 14874
law 14904
subst 14876 14868 14189 14903 14905
+ 1 14871
= 14872 14907
= 14870 1
* 1 153
* 5 151
= 14911 59
refl 14910
law 14913
subst 14912 153 1860 7864 14914
spec 8584 5 8586
subst 14909 14910 14185 14915 14916
refl 14869
law 14918
subst 14908 14867 14185 14917 14919
subst 14873 14874 14832 14906 14920
* 1721 25
+ 14870 8582
= 14922 14923
* 7846 8
* 7846 5
* 7846 1
+ 14926 14927
= 14925 14928
all 14929
spec 74 1048 2009
spec 14930 5 14931
spec 14924 7318 14932
subst 14866 14869 14832 14921 14933
refl 14863
law 14935
subst 14865 14857 14832 14934 14936
+ 1 14860
= 14861 14938
refl 14858
law 14940
subst 14939 14576 14566 14581 14941
subst 14862 14863 14833 14937 14942
* 14683 1
+ 59 8582
= 14944 14945
spec 79 1048 13680
spec 14946 14246 14947
subst 14831 14858 14833 14943 14948
subst 14831 14833 14688 14856 14949
refl 14828
law 14951
subst 14830 14822 14688 14950 14952
+ 1 14825
= 14826 14954
= 14824 1
* 51 7318
+ 238 14957
* 51 7838
+ 9331 14959
= 14960 1
+ 5 14957
+ 17 14959
= 14963 25
spec 56 7318 2009
refl 14962
law 14966
subst 14964 14957 7318 14965 14967
+ 1 14959
= 14960 14969
spec 56 5 2009
refl 14958
law 14972
subst 14970 238 5 14971 14973
subst 14961 14962 14246 14968 14974
* 51 25
+ 9331 55
= 14976 14977
* 51 8
+ 238 55
= 14979 14980
all 14981
spec 74 51 2009
spec 14982 5 14983
spec 14978 7318 14984
subst 14956 14958 14246 14975 14985
refl 14823
law 14987
subst 14955 14821 14246 14986 14988
subst 14827 14828 14689 14953 14989
* 14684 1
+ 55 14944
= 14991 14992
spec 13763 14680 13764
spec 14993 14246 14994
subst 14686 14823 14689 14990 14995
subst 14686 14689 14611 14820 14996
* 14681 522
* 14684 14181
= 14999 14991
refl 14998
law 15001
subst 15000 522 14246 14589 15002
* 1 14181
= 14182 15004
= 743 1
+ 14680 51
+ 14683 51
= 15008 1
+ 51 1048
+ 1 15010
+ 5 309
+ 51 8
= 15012 15013
spec 34 1 2009
spec 33 51 15015
spec 15014 1048 15016
+ 1048 51
+ 1 15018
+ 1721 51
+ 5 15020
= 15021 8
+ 1721 1
+ 1 1721
= 15023 15024
spec 15 1048 2009
spec 15025 51 15026
refl 15019
law 15028
subst 15022 15018 15010 15027 15029
+ 14683 1
+ 5 15023
= 15031 15032
spec 22 1048 13551
spec 15033 51 15034
subst 15009 15019 15011 15030 15035
subst 15009 15011 14681 15017 15036
s 14680
= 1 15008
+ 14680 0
s 15040
+ 14683 0
s 15042
= 15043 198
add0 14680
law 15045
refl 15041
law 15047
subst 15044 15040 14680 15046 15048
addS 14680 0
law 15050
subst 15009 15041 15038 15049 15051
refl 15007
law 15053
subst 15039 15007 15038 15052 15054
= 743 198
= 645 1
* 8648 1
* 2659 5
= 15059 1
+ 55 331
+ 238 6051
= 15062 1
+ 1 331
+ 5 6051
= 15065 8
refl 15064
law 15067
subst 15066 331 1048 8589 15068
+ 1 6051
= 15062 15070
refl 15061
law 15072
subst 15071 55 1 14116 15073
subst 15063 15064 14680 15069 15074
* 2659 1
+ 55 1418
= 15076 15077
spec 13763 117 13764
spec 15078 1 15079
subst 15060 15061 14680 15075 15080
= 645 64
refl 381
law 15083
subst 15082 376 8648 14559 15084
subst 15057 15058 14680 15081 15085
refl 521
law 15087
subst 15056 381 14680 15086 15088
subst 15006 15038 15007 15055 15089
subst 15006 15007 14681 15037 15090
refl 523
law 15092
subst 15005 521 14681 15091 15093
subst 14679 14998 14682 15003 15094
subst 14679 14682 14611 14997 15095
refl 524
law 15097
subst 14678 523 14611 15096 15098
subst 14184 14612 14195 14677 15099
subst 14184 14195 528 14607 15100
gen 15101
gen 15102
gen 15103
gen 15104
mp 533 14180 15105
intro 15106
imp 500 12986
all 15108
imp 15109 89
all 15110
imp 15111 89
imp 209 15112
all 15113
spec 15113 1 2009
spec 97 1 2009
mp 97 15115 15116
intro 15117
imp 380 12986
all 15119
imp 15120 89
all 15121
imp 15122 89
imp 456 15123
imp 15113 15124
all 15125
= 7 0
imp 15127 89
all 15128
imp 15129 89
imp 15130 511
all 15131
imp 15132 89
all 15133
imp 15134 89
imp 102 15135
ind 15113
* 6 117
s 15138
* 15139 1
* 258 0
s 15141
= 15140 15142
imp 15143 89
all 15144
imp 15145 89
imp 15130 15146
all 15147
spec 15133 0 2009
spec 186 1 2009
imp 102 191
imp 256 15151
imp 113 9442
imp 1820 15153
all 15154
spec 130 198 2009
spec 15155 0 15156
spec 15152 1 15157
mp 15130 15158 2009
mp 102 15159 4499
mp 185 15150 15160
intro 15161
dne 15162
intro 15163
gen 15164
mp 15148 15149 15165
intro 15166
intro 15167
mp 15136 15137 15168
spec 12189 5 12190
mp 107 15170 12192
mp 456 15171 2009
mp 209 2009 15172
= 7 638
imp 15174 89
all 15175
imp 15176 89
* 11699 17
s 15178
= 12996 15179
imp 15180 89
all 15181
imp 15182 89
imp 15177 15183
all 15184
imp 15185 89
all 15186
imp 15187 89
* 461 5
= 15189 13184
imp 15190 89
all 15191
imp 15192 89
imp 15193 89
all 15194
* 591 5
= 15196 13195
imp 15197 89
all 15198
imp 15199 89
imp 15200 89
all 15201
imp 15202 89
imp 12977 15203
imp 4394 15204
imp 11697 15205
imp 1752 15206
imp 2119 6549
imp 322 15208
all 15209
* 762 5
s 13220
= 15211 15212
imp 15213 89
all 15214
imp 15215 89
imp 15216 89
all 15217
imp 15218 89
imp 456 15219
imp 3833 15220
imp 15210 15221
imp 2165 15222
all 15223
imp 441 2915
imp 322 15225
all 15226
* 795 5
* 10995 1
s 15229
= 15228 15230
imp 15231 89
all 15232
imp 15233 89
imp 15234 89
all 15235
imp 15236 89
imp 456 15237
imp 452 15238
imp 15227 15239
imp 2315 15240
all 15241
all 15242
spec 477 117 2009
spec 15243 17 15244
spec 15224 17 15245
spec 15207 5 15246
mp 437 15247 2009
mp 448 15248 2009
mp 3054 15249 4437
mp 817 15250 2009
= 7 640
imp 15252 89
all 15253
imp 15254 89
* 13325 17
s 15256
= 13353 15257
imp 15258 89
all 15259
imp 15260 89
imp 15255 15261
all 15262
imp 15263 89
all 15264
imp 15265 89
= 7 866
imp 15267 89
all 15268
imp 15269 89
* 11939 1
* 11970 17
s 15272
= 15271 15273
imp 15274 89
all 15275
imp 15276 89
imp 15270 15277
all 15278
imp 15279 89
all 15280
imp 15281 89
* 132 15257
+ 15283 17
* 13325 15284
s 15285
= 13353 15286
imp 15287 89
all 15288
imp 15289 89
imp 15255 15290
all 15291
* 17 13184
+ 15293 1
spec 15280 15294 2009
* 795 1
= 15296 5
imp 15297 89
all 15298
imp 15299 89
s 13429
* 13045 15301
* 117 15301
+ 15303 5
* 11699 15304
s 15305
= 1 15286
* 13325 1
s 15308
* 132 15309
+ 15310 1
* 13325 15311
s 15312
* 13327 15309
= 15313 15314
* 11970 1
s 15316
* 5 15317
+ 15318 1
* 11970 15319
s 15320
* 11970 5
s 15322
* 15323 15317
= 15321 15324
all 15325
spec 488 11699 2009
spec 15326 117 15327
spec 15315 5 15328
refl 15306
law 15330
subst 15307 15306 15302 15329 15331
imp 2032 89
* 13327 15257
= 13353 15334
imp 15335 89
all 15336
imp 15337 89
* 11970 272
s 15339
= 15296 15340
imp 15341 89
all 15342
imp 15343 89
* 15340 5
= 15296 15345
imp 15346 89
all 15347
imp 15348 89
imp 15344 15349
= 13277 17
imp 15351 89
all 15352
imp 15353 89
= 13277 69
imp 15355 89
all 15356
imp 15357 89
imp 15354 15358
all 15359
* 198 589
s 15361
spec 342 15362 2009
spec 15360 13045 15363
spec 15350 15301 15364
= 7 272
imp 15366 89
all 15367
imp 15368 89
= 15271 15340
imp 15370 89
all 15371
imp 15372 89
imp 5237 15373
spec 15374 1 2009
spec 214 132 12929
spec 345 1 2009
spec 344 132 15377
mp 15255 15378 2009
mp 1765 15376 15379
mp 15333 15380 2009
mp 15369 15375 15381
mp 13357 15365 15382
mp 15338 2009 15383
intro 15384
* 11970 117
s 15386
* 15340 15387
= 15271 15388
imp 15389 89
all 15390
imp 15391 89
subst 1944 1 132 2009 3583
* 866 767
s 15394
* 15395 1
= 15396 5
imp 15397 89
all 15398
imp 15399 89
* 15301 13045
= 1 15334
* 13327 1
* 1 13327
= 15403 15404
spec 66 13045 2009
spec 15405 15301 15406
refl 15302
law 15408
subst 15402 15302 15401 15407 15409
* 10965 1
= 15411 15257
imp 15412 89
all 15413
imp 15414 89
= 15396 15387
imp 15416 89
all 15417
imp 15418 89
* 15387 5
= 15396 15420
imp 15421 89
all 15422
imp 15423 89
imp 15419 15424
* 1286 800
s 15426
* 15427 1
= 15428 17
imp 15429 89
all 15430
imp 15431 89
= 15428 69
imp 15433 89
all 15434
imp 15435 89
imp 15432 15436
all 15437
spec 342 10936 2009
spec 15438 15301 15439
spec 15425 13045 15440
* 10936 17
= 15442 15301
spec 15413 17 2009
mp 15443 15444 2009
intro 15445
mp 15415 15441 15446
subst 15400 15401 15302 15410 15447
subst 15392 132 1 15393 15448
mp 15338 2009 15449
intro 15450
mp 15333 15385 15451
intro 15452
dne 15453
subst 15300 15302 15306 15332 15454
intro 15455
gen 15456
mp 15292 15295 15457
intro 15458
mp 15282 2009 15459
intro 15460
gen 15461
mp 15192 2009 15462
intro 15463
dne 15464
mp 15266 2009 15465
intro 15466
gen 15467
mp 15195 15251 15468
intro 15469
dne 15470
mp 15188 2009 15471
intro 15472
gen 15473
mp 15111 15173 15474
intro 15475
dne 15476
intro 15477
intro 15478
gen 15479
mp 15126 15169 15480
mp 15114 15118 15481
intro 15482
intro 15483
gen 15484
gen 15485
mp 520 15107 15486
intro 15487
s 153
* 17 15489
+ 15490 5
* 117 15491
s 15492
= 15493 1
* 17 17
* 5 15495
* 1 15496
+ 1369 7157
+ 15497 15498
+ 51 15499
s 426
* 15501 15489
= 1 15502
= 15502 1
+ 51 7157
+ 51 1369
* 15505 15506
+ 51 7318
+ 51 1860
* 15508 15509
= 15510 1
+ 15497 7157
+ 15506 15512
* 5 14188
+ 15514 7318
+ 15509 15515
= 15516 1
+ 1369 15512
+ 51 15518
+ 1860 15515
+ 51 15520
= 15521 309
+ 15514 1
+ 1860 15523
+ 1860 1
+ 15514 15525
= 15524 15526
+ 7830 8
+ 7830 1
+ 5 15529
= 15528 15530
all 15531
spec 34 1369 2009
spec 15532 15497 15533
spec 15527 7157 15534
refl 15519
law 15536
subst 15522 15518 15499 15535 15537
+ 15509 1
+ 51 15525
= 15539 15540
+ 13759 1
= 15542 15013
all 15543
spec 23 51 2009
spec 15544 1369 15545
spec 15541 15512 15546
subst 15517 15519 15500 15538 15547
* 51 15506
* 7157 15506
+ 15549 15550
* 51 15509
* 7318 15509
+ 15552 15553
= 15554 1
+ 15506 15550
+ 15509 15553
= 15557 15539
= 15553 1
+ 7157 15497
+ 7318 1
+ 1 7318
= 15561 15562
spec 15 7157 2009
spec 15563 15497 15564
* 7157 1369
+ 14489 15566
* 7318 51
* 7318 1860
+ 15568 15569
= 15570 1
+ 7157 15566
+ 7318 15569
= 15573 15561
= 15569 1
* 1 15495
* 5 15576
* 5 14187
* 17 15578
= 15579 1
* 64 15495
spec 14498 15495 14499
* 59 15495
* 69 14187
* 1 14187
= 15584 15585
= 70 1369
spec 66 5 2009
spec 15587 1 15588
refl 15583
law 15590
subst 15586 59 64 15589 15591
= 1 15584
spec 7856 1 7857
spec 84 15495 15594
subst 15593 15583 15577 15595 15591
subst 15580 15583 15581 15592 15596
subst 15580 15581 15497 15582 15597
* 17 1369
* 5 15599
* 117 1860
* 17 15601
= 15602 70
= 15601 1
* 1369 17
* 1860 1
* 5 331
= 15606 15607
spec 85 17 8585
spec 15608 17 15609
* 70 17
* 153 117
= 15612 1048
= 331 1048
spec 66 17 2009
spec 15614 1 15615
refl 15611
law 15617
subst 15613 70 1369 15616 15618
= 1 15612
spec 14428 1 14429
spec 7855 17 15621
subst 15620 15611 15599 15622 15618
subst 15604 15611 15605 15619 15623
subst 15604 15605 15576 15610 15624
refl 15600
law 15626
subst 15603 15599 15576 15625 15627
* 17 331
= 14516 15629
spec 7856 17 7857
spec 15630 1369 15631
subst 15575 15600 15577 15628 15632
subst 15575 15577 15497 15598 15633
refl 15572
law 15635
subst 15574 15566 15497 15634 15636
+ 1 15569
= 15570 15638
spec 53 7157 2009
refl 15567
law 15641
subst 15639 14489 7157 15640 15642
subst 15571 15572 15560 15637 15643
* 7318 309
+ 15568 14516
= 15645 15646
* 7838 8
+ 7841 14425
= 15648 15649
all 15650
spec 74 7157 2009
spec 15651 51 15652
spec 15647 1369 15653
subst 15559 15567 15560 15644 15654
subst 15559 15560 15512 15565 15655
refl 15556
law 15657
subst 15558 15550 15512 15656 15658
+ 1 15553
= 15554 15660
= 15552 1
* 51 51
* 51 1369
+ 15663 15664
* 51 1860
+ 15663 15666
= 15667 1
+ 51 15664
+ 51 15666
= 15670 309
spec 56 1369 2009
refl 15669
law 15673
subst 15671 15664 1369 15672 15674
+ 1 15666
= 15667 15676
spec 56 51 2009
refl 15665
law 15679
subst 15677 15663 51 15678 15680
subst 15668 15669 15506 15675 15681
* 51 309
+ 15663 55
= 15683 15684
spec 14982 51 14983
spec 15685 1369 15686
subst 15662 15665 15506 15682 15687
refl 15551
law 15689
subst 15661 15549 15506 15688 15690
subst 15555 15556 15513 15659 15691
* 15508 1
+ 55 14516
= 15693 15694
spec 13763 7157 13764
spec 15695 15506 15696
subst 15511 15551 15513 15692 15697
subst 15511 15513 15500 15548 15698
* 15505 479
* 15508 15489
= 15701 15693
= 15489 1
+ 1369 51
+ 1 1860
= 15525 15705
spec 15 1369 2009
spec 15706 51 15707
s 1369
+ 1860 51
= 1 15710
= 15710 1
+ 1369 0
s 15713
+ 1860 0
s 15715
= 15716 198
add0 1369
law 15718
refl 15714
law 15720
subst 15717 15713 1369 15719 15721
addS 1369 0
law 15723
subst 15712 15714 15709 15722 15724
refl 15704
law 15726
subst 15711 15704 15709 15725 15727
= 15489 198
refl 479
law 15730
subst 15729 70 1369 15616 15731
subst 15703 15709 15704 15728 15732
subst 15703 15704 15506 15708 15733
refl 15700
law 15735
subst 15702 479 15506 15734 15736
* 1 15489
= 15502 15738
= 15501 1
+ 7157 51
spec 15563 51 15564
s 7157
+ 7318 51
= 1 15744
= 15744 1
+ 7157 0
s 15747
+ 7318 0
s 15749
= 15750 198
add0 7157
law 15752
refl 15748
law 15754
subst 15751 15747 7157 15753 15755
addS 7157 0
law 15757
subst 15746 15748 15743 15756 15758
refl 15741
law 15760
subst 15745 15741 15743 15759 15761
= 15501 198
spec 15614 5 15615
refl 484
law 15765
subst 15763 69 7157 15764 15766
subst 15740 15743 15741 15762 15767
subst 15740 15741 15505 15742 15768
refl 485
law 15770
subst 15739 484 15505 15769 15771
subst 15504 15700 15507 15737 15772
subst 15504 15507 15500 15699 15773
subst 15503 485 15500 15774 15771
+ 15499 51
+ 1860 7318
+ 15514 15777
+ 15778 51
= 15779 1
+ 51 15498
+ 15497 15781
+ 15514 309
+ 51 15523
= 15783 15784
* 17 14209
+ 15786 8
+ 15786 1
+ 5 15788
= 15787 15789
all 15790
spec 34 15497 2009
spec 15791 51 15792
spec 15785 15498 15793
+ 15498 51
+ 15497 15795
+ 15777 51
+ 15514 15797
= 15798 15523
= 15797 1
+ 1369 15505
+ 1860 309
= 15802 15540
spec 15532 51 15533
spec 15803 7157 15804
+ 1369 15741
+ 1860 15744
= 15807 15525
refl 15806
law 15809
subst 15808 15741 15505 15742 15810
+ 15777 1
+ 1860 15561
= 15812 15813
+ 7830 5
+ 15815 1
= 15816 15528
all 15817
spec 23 1369 2009
spec 15818 7157 15819
spec 15814 51 15820
subst 15800 15806 15801 15811 15821
subst 15800 15801 15781 15805 15822
refl 15796
law 15824
subst 15799 15795 15781 15823 15825
+ 15778 1
+ 15514 15812
= 15827 15828
+ 15786 5
+ 15830 1
= 15831 15787
all 15832
spec 23 15497 2009
spec 15833 15498 15834
spec 15829 51 15835
subst 15780 15796 15782 15826 15836
subst 15780 15782 15500 15794 15837
s 15499
= 1 15779
+ 15499 0
s 15841
+ 15778 0
s 15843
= 15844 198
add0 15499
law 15846
refl 15842
law 15848
subst 15845 15841 15499 15847 15849
addS 15499 0
law 15851
subst 15780 15842 15839 15850 15852
refl 15776
law 15854
subst 15840 15776 15839 15853 15855
= 15493 198
= 15492 1
* 1 7157
+ 15859 5
+ 1 15860
* 17 15861
* 5 7318
+ 15863 17
+ 5 15864
* 117 15865
= 15866 1
* 17 15860
+ 70 15868
* 117 15864
+ 153 15870
= 15871 1
+ 1369 15868
+ 1860 15870
= 15874 15525
= 15870 1
* 17 15859
+ 15877 69
* 117 15863
+ 15879 426
= 15880 1
+ 15497 69
+ 15514 426
= 15883 15523
refl 15882
law 15885
subst 15884 69 7157 15764 15886
+ 1 426
= 15880 15888
= 15879 1
* 17 7157
* 1 15891
* 5 14878
= 15893 59
= 14878 1
* 7157 17
spec 15630 17 15631
* 69 17
= 14884 1048
refl 15898
law 15900
subst 15899 69 7157 15764 15901
= 1 14884
* 117 70
= 1225 15904
spec 14428 5 14429
spec 15905 17 15906
subst 15903 15898 15891 15907 15901
subst 15895 15898 15896 15902 15908
subst 15895 15896 15496 15897 15909
refl 15892
law 15911
subst 15894 15891 15496 15910 15912
* 1369 7157
spec 15608 7157 15609
* 70 7157
* 153 7318
= 15917 14186
refl 15916
law 15919
subst 15918 70 1369 15616 15920
= 1 15917
spec 7855 7157 15621
subst 15922 15916 15877 15923 15920
subst 15890 15916 15914 15921 15924
subst 15890 15914 15892 15915 15925
subst 15890 15892 15497 15913 15926
refl 15878
law 15928
subst 15889 15877 15497 15927 15929
subst 15881 15882 15512 15887 15930
+ 15863 1
* 117 15932
+ 15879 331
= 15933 15934
spec 14398 15859 14399
spec 15935 5 15936
subst 15876 15878 15512 15931 15937
refl 15873
law 15939
subst 15875 15868 15512 15938 15940
+ 1 15870
= 15871 15942
refl 15869
law 15944
subst 15943 70 1369 15616 15945
subst 15872 15873 15518 15941 15946
spec 14398 1 14399
spec 13618 15860 15948
subst 15867 15869 15518 15947 15949
subst 15867 15518 15499 15535 15950
= 15492 331
= 15491 1
+ 15860 1
+ 15864 5
= 15955 1
+ 15859 13
+ 15863 8
+ 5 15932
= 15958 15959
* 17 7838
+ 15961 8
+ 15961 1
+ 5 15963
= 15962 15964
all 15965
spec 34 15859 2009
spec 15966 1 15967
spec 15960 5 15968
+ 15859 8
+ 15863 18
= 15971 15932
refl 15970
law 15973
subst 15972 8 13 13783 15974
+ 15864 1
+ 15863 25
= 15976 15977
+ 15961 5
+ 15979 1
= 15980 15962
all 15981
spec 23 15859 2009
spec 15982 5 15983
spec 15978 1 15984
subst 15956 15970 15957 15975 15985
subst 15956 15957 15861 15969 15986
= 15491 13
= 15490 1
* 5 15506
* 17 15509
= 15991 1
+ 5 15859
spec 12955 15859 12956
* 5 1369
+ 13602 15995
* 17 1860
+ 13605 15997
= 15998 1
+ 5 15995
+ 17 15997
= 16001 25
= 15997 1
* 64 17
spec 14498 17 14499
* 59 17
* 69 117
= 16007 1048
refl 16006
law 16009
subst 16008 59 64 15589 16010
= 1 16007
spec 84 17 15594
subst 16012 16006 15995 16013 16010
subst 16003 16006 16004 16011 16014
subst 16003 16004 15859 16005 16015
refl 16000
law 16017
subst 16002 15995 15859 16016 16018
+ 1 15997
= 15998 16020
refl 15996
law 16022
subst 16021 13602 5 8396 16023
subst 15999 16000 15993 16019 16024
spec 13634 1369 13635
subst 15992 15996 15993 16025 16026
subst 15992 15993 15860 15994 16027
= 15490 70
refl 480
law 16030
subst 16029 479 15506 15734 16031
subst 15989 15990 15860 16028 16032
refl 481
law 16034
subst 15988 480 15860 16033 16035
subst 15953 15954 15861 15987 16036
refl 482
law 16038
subst 15952 481 15861 16037 16039
subst 15858 15862 15499 15951 16040
refl 483
law 16042
subst 15857 482 15499 16041 16043
subst 15494 15839 15776 15856 16044
subst 15494 15776 15500 15838 16045
subst 15494 15500 485 15775 16046
gen 16047
gen 16048
gen 16049
mp 489 15488 16050
intro 16051
* 10314 5
* 10936 1
s 16054
= 16053 16055
imp 16056 89
all 16057
imp 16058 89
imp 16059 89
all 16060
imp 16061 89
= 58 272
imp 16063 89
all 16064
spec 11696 198 2009
spec 313 1 2009
mp 313 16066 16067
imp 712 191
imp 11557 16069
spec 15155 17 15156
spec 16070 117 16071
+ 198 5
= 16073 17
spec 498 5 2009
+ 6 17
= 16076 1
+ 51 13
+ 173 5
= 1 16079
= 16079 1
+ 8646 5
= 16082 1
+ 51 18
= 16084 309
refl 15013
law 16086
subst 16085 8 13 13783 16087
+ 8646 1
+ 51 25
= 16089 16090
spec 15544 5 15545
spec 16091 1 16092
subst 16083 15013 16078 16088 16093
= 16079 13
= 173 1
+ 5 51
spec 12955 51 12956
= 1 8671
= 8671 1
+ 5 0
s 16101
= 8679 198
add0 5
law 16104
refl 16102
law 16106
subst 16103 16101 5 16105 16107
addS 5 0
law 16109
subst 16100 16102 6 16108 16110
refl 16097
law 16112
subst 16099 16097 6 16111 16113
subst 16096 16097 13759 16098 16114
refl 7
law 16116
subst 16095 6 13759 16115 16117
subst 16081 15542 16078 16094 16118
subst 16080 7 16078 16119 16117
+ 309 5
spec 15544 1 15545
spec 15543 5 16122
= 16076 42
= 6 1
+ 1 51
spec 15 1 2009
spec 14 51 16127
= 1 16097
= 16097 1
+ 1 0
s 16131
= 16102 198
add0 1
law 16134
refl 16132
law 16136
subst 16133 16131 1 16135 16137
addS 1 0
law 16139
subst 16130 16132 198 16138 16140
refl 16126
law 16142
subst 16129 16126 198 16141 16143
subst 16125 16126 309 16128 16144
refl 16073
law 16146
subst 16124 198 309 16145 16147
subst 16077 16121 16078 16123 16148
subst 16077 16078 7 16120 16149
subst 16077 7 17 2009 16150
mp 16074 16075 16151
intro 16152
mp 500 16072 16153
mp 2016 16154 2009
mp 12977 16068 16155
* 11833 5
s 15411
= 16157 16158
imp 16159 89
all 16160
imp 16161 89
imp 16162 89
all 16163
imp 16164 89
* 10314 1
* 10313 10313
* 10313 16167
s 16168
= 16166 16169
imp 16170 89
all 16171
= 309 10313
imp 16173 89
all 16174
imp 16175 89
spec 424 457 2009
= 309 645
imp 16178 89
all 16179
imp 16180 89
imp 322 16181
imp 13131 16182
spec 329 173 2009
spec 16183 272 16184
mp 13127 16185 13162
mp 2165 16186 2009
mp 16176 16177 16187
* 640 767
s 16189
* 16190 5
s 15396
= 16191 16192
imp 16193 89
all 16194
imp 16195 89
imp 16196 89
all 16197
imp 16198 89
* 638 17
* 638 11832
* 16200 16201
+ 16202 5
* 11833 16203
= 16204 16158
imp 16205 89
all 16206
imp 16207 89
* 376 10313
* 5283 16209
+ 16210 1
spec 16197 16211 2009
* 10314 16211
* 10936 16210
s 16214
= 16213 16215
spec 16206 16210 2009
= 16204 1
* 10314 16210
+ 16219 16166
* 11833 16202
+ 16221 16157
= 16222 1
+ 16219 16169
* 11832 11832
* 11832 16225
s 16226
+ 16221 16227
= 16228 1
* 590 16210
s 16230
+ 16219 16231
* 10874 16202
s 16233
+ 16221 16234
= 16235 1
+ 10314 590
* 16237 16210
s 16238
+ 11833 10874
* 16240 16202
s 16241
* 1 16202
s 16243
= 16242 16244
= 1 10965
= 10965 1
+ 376 173
* 16248 589
s 16249
+ 638 376
* 16251 596
s 16252
= 16253 1
+ 10313 590
s 16255
= 1 16240
+ 11833 1
+ 11832 1
s 16259
= 16258 16260
spec 11 10313 2009
spec 16261 590 16262
refl 16237
law 16264
subst 16257 16237 16256 16263 16265
= 16253 198
* 16251 1
+ 648 381
= 16268 16269
+ 640 5
* 16271 1
+ 12417 59
= 16272 16273
all 16274
spec 80 376 2009
spec 16275 173 16276
spec 16270 589 16277
refl 16250
law 16279
subst 16267 16249 16255 16278 16280
subst 16254 16256 16237 16266 16281
s 8478
= 10965 16283
+ 376 17
s 16285
= 1 16251
addS 376 17
law 16288
refl 16248
law 16290
subst 16287 16248 16286 16289 16291
= 640 198
+ 638 117
= 1 16294
refl 16285
law 16296
subst 16295 16285 132 2009 16297
refl 638
law 16299
subst 16293 132 16285 16298 16300
subst 2658 16286 16248 16292 16301
refl 10936
law 16303
subst 16284 638 16248 16302 16304
subst 16247 16250 16237 16282 16305
subst 16246 10936 16237 16306 16304
refl 16239
law 16308
subst 16245 16237 10936 16307 16309
+ 16219 16230
s 16311
+ 16221 16233
s 16313
= 16314 198
= 1 16241
* 16240 1
* 11833 1
* 10874 1
+ 16318 16319
= 16317 16320
+ 16190 5
* 16322 1
* 16190 1
+ 16324 59
= 16323 16325
all 16326
spec 80 10314 2009
spec 16327 590 16328
spec 16321 16210 16329
refl 16238
law 16331
subst 16316 16238 16311 16330 16332
refl 16312
law 16334
subst 16315 16311 16238 16333 16335
addS 16219 16230
law 16337
subst 16236 16312 16239 16336 16338
subst 16236 16239 16215 16310 16339
+ 16221 198
= 16228 16341
= 1 16233
= 16233 1
* 173 5283
* 589 16209
* 16345 16346
* 596 16201
* 1 16348
= 16349 16226
* 376 16200
= 1 16351
= 16351 1
* 173 5
* 376 16354
* 376 17
* 638 16356
= 16357 648
refl 16355
law 16359
subst 16358 16354 589 2009 16360
+ 15863 1860
+ 7157 16362
+ 5 16363
= 1 16357
= 16357 1
+ 5 7157
* 8648 16367
* 2659 14190
= 16369 1
+ 16367 16362
+ 14190 1
+ 17 15561
= 16372 16373
spec 13509 7157 13510
spec 16374 16362 16375
* 51 16367
* 117 16367
+ 16377 16378
* 51 14190
* 132 14190
+ 16380 16381
= 16382 1
+ 16367 16378
+ 14190 16381
= 16385 16372
= 16381 1
+ 1860 15863
+ 1 7830
= 15529 16389
spec 15 1860 2009
spec 16390 15863 16391
* 117 7157
+ 153 16393
* 132 7318
+ 151 16395
= 16396 1
+ 1860 16393
+ 7830 16395
= 16399 15529
= 16395 1
* 5 426
* 17 7828
= 16403 70
refl 16402
law 16405
subst 16404 426 7318 14585 16406
* 1860 17
spec 7852 17 7858
* 153 17
* 151 117
= 16411 1048
refl 16410
law 16413
subst 16412 153 1860 7864 16414
= 1 16411
spec 7870 17 7877
subst 16416 16410 16393 16417 16414
subst 16401 16410 16408 16415 16418
subst 16401 16408 16402 16409 16419
subst 16401 16402 15863 16407 16420
refl 16398
law 16422
subst 16400 16393 15863 16421 16423
+ 1 16395
= 16396 16425
refl 16394
law 16427
subst 16426 153 1860 7864 16428
subst 16397 16398 16388 16424 16429
* 132 25
+ 151 1418
= 16431 16432
* 272 8
+ 7871 1273
= 16434 16435
all 16436
spec 74 117 2009
spec 16437 5 16438
spec 16433 7157 16439
subst 16387 16394 16388 16430 16440
subst 16387 16388 16362 16392 16441
refl 16384
law 16443
subst 16386 16378 16362 16442 16444
+ 1 16381
= 16382 16446
= 16380 1
* 51 7157
+ 238 16449
+ 9331 14957
= 16451 1
+ 5 16449
+ 17 14957
= 16454 25
spec 56 7157 2009
refl 16453
law 16457
subst 16455 16449 7157 16456 16458
+ 1 14957
= 16451 16460
refl 16450
law 16462
subst 16461 238 5 14971 16463
subst 16452 16453 16367 16459 16464
spec 14978 7157 14984
subst 16448 16450 16367 16465 16466
refl 16379
law 16468
subst 16447 16377 16367 16467 16469
subst 16383 16384 16371 16445 16470
spec 15078 16367 15079
subst 16370 16379 16371 16471 16472
subst 16370 16371 16364 16376 16473
* 8648 16354
* 2659 16356
= 16476 15076
= 16356 1
* 8646 5
* 8648 17
= 16480 1
+ 238 69
+ 9331 426
= 16483 1
+ 5 69
+ 17 426
= 16486 25
refl 16485
law 16488
subst 16487 69 7157 15764 16489
= 16483 15888
refl 16482
law 16492
subst 16491 238 5 14971 16493
subst 16484 16485 16367 16490 16494
= 15058 15061
spec 13763 17 13764
spec 16496 5 16497
subst 16481 16482 16367 16495 16498
= 16356 1369
refl 16354
law 16501
subst 16500 173 8646 8691 16502
subst 16478 16479 16367 16499 16503
refl 16475
law 16505
subst 16477 16354 16367 16504 16506
* 1 16356
= 16357 16508
subst 16509 376 8648 14559 16360
subst 16366 16475 16368 16507 16510
subst 16366 16368 16364 16474 16511
subst 16365 16355 16364 16512 16360
+ 5 1860
* 8646 16514
+ 17 7830
* 8648 16516
= 16517 1
+ 7157 15863
+ 16514 16519
+ 7318 15961
+ 16516 16521
= 16522 1
+ 1860 16519
+ 5 16524
+ 7830 16521
+ 17 16526
= 16527 25
= 16526 1
+ 7157 16388
+ 7830 15961
+ 7318 16531
= 16532 15561
refl 16530
law 16534
subst 16533 16388 16362 16392 16535
+ 7830 15561
+ 7318 15529
= 16537 16538
+ 874 8
+ 874 1
+ 5 16541
= 16540 16542
all 16543
spec 34 1860 2009
spec 16544 7157 16545
spec 16539 15863 16546
subst 16529 16530 16363 16536 16547
refl 16525
law 16549
subst 16528 16524 16363 16548 16550
+ 16516 1
+ 17 15529
= 16552 16553
spec 13509 1860 13510
spec 16554 16519 16555
subst 16523 16525 16364 16551 16556
* 51 16514
* 17 16514
+ 16558 16559
* 51 16516
* 117 16516
+ 16561 16562
= 16563 1
+ 16514 16559
+ 16516 16562
= 16566 16552
= 16562 1
+ 69 15997
* 117 7830
+ 426 16570
= 16571 1
+ 7157 15997
+ 7318 16570
= 16574 15561
= 16570 1
* 7157 117
spec 15630 117 15631
* 426 132
= 16579 6166
refl 16007
law 16581
subst 16580 69 7157 15764 16582
= 1 16579
spec 15905 117 15906
subst 16584 16007 15997 16585 16582
subst 16576 16007 16577 16583 16586
subst 16576 16577 15863 16578 16587
refl 16573
law 16589
subst 16575 15997 15863 16588 16590
+ 1 16570
= 16571 16592
refl 16569
law 16594
subst 16593 69 7157 15764 16595
subst 16572 16573 16519 16591 16596
* 117 25
+ 426 331
= 16598 16599
spec 14398 5 14399
spec 16600 1860 16601
subst 16568 16569 16519 16597 16602
refl 16565
law 16604
subst 16567 16559 16519 16603 16605
+ 1 16562
= 16563 16607
= 16561 1
+ 238 15666
* 51 7830
+ 9331 16611
= 16612 1
+ 5 15666
+ 17 16611
= 16615 25
spec 56 1860 2009
refl 16614
law 16618
subst 16616 15666 1860 16617 16619
+ 1 16611
= 16612 16621
refl 16610
law 16623
subst 16622 238 5 14971 16624
subst 16613 16614 16514 16620 16625
spec 14978 1860 14984
subst 16609 16610 16514 16626 16627
refl 16560
law 16629
subst 16608 16558 16514 16628 16630
subst 16564 16565 16520 16606 16631
spec 16496 16514 16497
subst 16518 16560 16520 16632 16633
subst 16518 16520 16364 16557 16634
* 8646 5283
* 8648 16200
= 16637 15058
= 16200 1
* 8648 5
* 2659 17
= 16641 1
+ 238 153
+ 9331 151
= 16644 1
+ 5 153
+ 17 151
= 16647 25
refl 16646
law 16649
subst 16648 153 1860 7864 16650
+ 1 151
= 16644 16652
refl 16643
law 16654
subst 16653 238 5 14971 16655
subst 16645 16646 16514 16651 16656
spec 15078 5 15079
subst 16642 16643 16514 16657 16658
= 16200 1369
refl 5283
law 16661
subst 16660 376 8648 14559 16662
subst 16639 16640 16514 16659 16663
refl 16636
law 16665
subst 16638 5283 16514 16664 16666
* 1 16200
= 16351 16668
refl 16345
law 16670
subst 16669 173 8646 8691 16671
subst 16353 16636 16515 16667 16672
subst 16353 16515 16364 16635 16673
subst 16353 16364 16355 16513 16674
subst 16353 16355 10313 16361 16675
subst 16352 16345 10313 16676 16671
* 11832 1
= 16678 16226
= 1 16348
= 16348 1
* 589 376
* 16682 10313
* 596 638
* 16684 11832
* 1 11832
= 16685 16686
= 3630 8478
spec 66 589 2009
spec 16688 376 16689
refl 16683
law 16691
subst 16687 16682 10313 16690 16692
= 1 16685
* 16684 1
* 596 648
= 16695 16696
* 767 5
* 16698 1
* 767 59
= 16699 16700
all 16701
spec 86 589 2009
spec 16702 376 16703
spec 16697 10313 16704
subst 16694 16683 16346 16705 16692
subst 16681 16683 16167 16693 16706
refl 16346
law 16708
subst 16680 16346 16167 16707 16709
refl 16168
law 16711
subst 16679 16167 16346 16710 16712
subst 16350 10313 16345 16677 16713
* 16200 1
* 10874 16715
* 16351 3630
= 16716 16717
* 10920 59
* 645 2725
= 16719 16720
all 16721
* 9245 59
* 1021 70
= 16723 16724
all 16725
all 16726
spec 432 173 2009
spec 16727 589 16728
spec 16722 5283 16729
spec 16718 16209 16730
subst 16344 16347 16168 16714 16731
refl 16230
law 16733
subst 16343 16230 16168 16732 16734
refl 16224
law 16736
subst 16342 16168 16230 16735 16737
subst 16229 16232 16215 16340 16738
+ 16221 1
= 16222 16740
refl 16220
law 16742
subst 16741 16166 16169 2009 16743
subst 16223 16224 16215 16739 16744
+ 16202 1
* 11833 16746
+ 16221 16318
= 16747 16748
* 16190 8
+ 16191 16324
= 16750 16751
all 16752
spec 74 10314 2009
spec 16753 16210 16754
spec 16749 1 16755
subst 16218 16220 16215 16745 16756
mp 16216 16217 16757
intro 16758
mp 16208 16212 16759
intro 16760
mp 16199 2009 16761
intro 16762
gen 16763
mp 16172 16188 16764
intro 16765
dne 16766
mp 16165 2009 16767
intro 16768
gen 16769
mp 16065 16156 16770
intro 16771
dne 16772
mp 16062 2009 16773
intro 16774
gen 16775
mp 455 2009 16776
intro 16777
dne 16778
intro 16779
intro 16780
intro 16781
intro 16782
gen 16783
gen 16784
gen 16785
gen 16786
mp 478 16052 16787
intro 16788
* 7828 69
= 16790 1
* 117 83
* 117 69
* 132 16793
= 16794 1
* 117 14497
* 151 153
= 1 16797
spec 7870 70 7877
refl 428
law 16800
subst 16798 428 16796 16799 16801
= 16794 1418
= 16793 1
* 17 153
= 1 16805
= 16805 1
= 16805 70
refl 14497
law 16809
subst 16808 70 1369 15616 16810
subst 16807 15995 15859 16016 16811
subst 16806 14497 15859 16812 16810
* 17 64
= 16393 1
* 1 69
= 16402 59
refl 16816
law 16818
subst 16817 69 7157 15764 16819
* 1369 5
spec 15608 5 15609
* 70 5
= 16410 1369
refl 16823
law 16825
subst 16824 70 1369 15616 16826
= 1 16410
spec 7855 5 15621
subst 16828 16823 16814 16829 16826
subst 16815 16823 16821 16827 16830
subst 16815 16821 16816 16822 16831
subst 16815 16816 15859 16820 16832
= 16793 331
refl 83
law 16835
subst 16834 59 64 15589 16836
subst 16804 16814 15859 16833 16837
subst 16804 15859 14497 16813 16838
refl 16792
law 16840
subst 16803 83 14497 16839 16841
subst 16795 16796 428 16802 16842
spec 14893 59 14894
subst 16791 16792 428 16843 16844
gen 16845
gen 16846
gen 16847
gen 16848
mp 433 16789 16849
intro 16850
spec 415 1 2009
mp 322 16852 2009
* 173 1
* 17 15495
s 16855
= 16854 16856
imp 16857 89
all 16858
imp 16859 89
s 59
* 6 16861
= 16862 419
spec 16858 16861 2009
s 64
* 198 16865
* 1 1
* 1 16867
s 16868
= 16866 16869
subst 1612 5 198 2009 4497
* 6 5
s 16872
* 10555 16873
= 16874 1
+ 16867 16868
+ 16867 16876
+ 16867 16877
+ 1 16878
+ 1 16879
+ 1 16880
+ 51 16881
+ 51 16882
* 198 198
* 198 16884
s 16885
* 6 6
* 6 16887
s 16888
= 1 16889
= 16889 1
+ 16882 51
+ 417 418
+ 417 16893
+ 417 16894
+ 5 16895
+ 5 16896
+ 5 16897
+ 51 16898
+ 16899 51
= 16900 1
+ 16881 51
+ 51 16902
+ 16898 51
+ 51 16904
= 16905 309
= 16904 1
+ 51 16880
+ 1 16908
spec 15014 16880 15016
+ 16880 51
+ 1 16911
+ 16897 51
+ 5 16913
= 16914 8
= 16913 1
+ 51 16879
+ 1 16917
spec 15014 16879 15016
+ 16879 51
+ 1 16920
+ 16896 51
+ 5 16922
= 16923 8
= 16922 1
+ 51 16878
+ 1 16926
spec 15014 16878 15016
+ 16878 51
+ 1 16929
+ 16895 51
+ 5 16931
= 16932 8
= 16931 1
+ 51 16877
+ 16867 16935
+ 417 309
+ 417 1
+ 51 16938
= 16937 16939
+ 15495 8
+ 15495 1
+ 5 16942
= 16941 16943
all 16944
spec 34 16867 2009
spec 16945 51 16946
spec 16940 16877 16947
+ 16877 51
+ 16867 16949
+ 16894 51
+ 417 16951
= 16952 16938
= 16951 1
+ 51 16876
+ 16867 16955
spec 16940 16876 16947
+ 16876 51
+ 16867 16958
+ 16893 51
+ 417 16960
= 16961 16938
= 16960 1
+ 51 16868
+ 16867 16964
spec 16940 16868 16947
+ 16868 51
+ 16867 16967
+ 418 51
+ 417 16969
= 16970 16938
+ 418 1
+ 1 418
= 16972 16973
spec 15 16868 2009
spec 16974 51 16975
refl 16968
law 16977
subst 16971 16967 16964 16976 16978
+ 16893 1
+ 417 16972
= 16980 16981
+ 15495 5
+ 16983 1
= 16984 16941
all 16985
spec 23 16867 2009
spec 16986 16868 16987
spec 16982 51 16988
subst 16963 16968 16965 16979 16989
subst 16963 16965 16955 16966 16990
refl 16959
law 16992
subst 16962 16958 16955 16991 16993
+ 16894 1
+ 417 16980
= 16995 16996
spec 16986 16876 16987
spec 16997 51 16998
subst 16954 16959 16956 16994 16999
subst 16954 16956 16935 16957 17000
refl 16950
law 17002
subst 16953 16949 16935 17001 17003
+ 16895 1
+ 417 16995
= 17005 17006
spec 16986 16877 16987
spec 17007 51 17008
subst 16934 16950 16936 17004 17009
subst 16934 16936 16926 16948 17010
refl 16930
law 17012
subst 16933 16929 16926 17011 17013
+ 16896 1
+ 5 17005
= 17015 17016
spec 22 16878 13551
spec 17017 51 17018
subst 16925 16930 16927 17014 17019
subst 16925 16927 16917 16928 17020
refl 16921
law 17022
subst 16924 16920 16917 17021 17023
+ 16897 1
+ 5 17015
= 17025 17026
spec 22 16879 13551
spec 17027 51 17028
subst 16916 16921 16918 17024 17029
subst 16916 16918 16908 16919 17030
refl 16912
law 17032
subst 16915 16911 16908 17031 17033
+ 16898 1
+ 5 17025
= 17035 17036
spec 22 16880 13551
spec 17037 51 17038
subst 16907 16912 16909 17034 17039
subst 16907 16909 16882 16910 17040
refl 16903
law 17042
subst 16906 16902 16882 17041 17043
+ 16899 1
+ 51 17035
= 17045 17046
spec 15544 16881 15545
spec 17047 51 17048
subst 16901 16903 16883 17044 17049
s 16882
= 1 16900
+ 16882 0
s 17053
+ 16899 0
s 17055
= 17056 198
add0 16882
law 17058
refl 17054
law 17060
subst 17057 17053 16882 17059 17061
addS 16882 0
law 17063
subst 16901 17054 17051 17062 17064
refl 16892
law 17066
subst 17052 16892 17051 17065 17067
= 16889 198
= 16888 1
+ 1 16867
+ 1 17071
+ 51 17072
* 309 17073
+ 5 417
+ 5 17075
+ 51 17076
* 13759 17077
= 17078 1
+ 1 16877
+ 17073 17080
+ 5 16894
+ 17077 17082
= 17083 1
+ 17072 17080
+ 51 17085
+ 17076 17082
+ 51 17087
= 17088 309
= 17087 1
+ 17071 17080
+ 1 17091
+ 17075 17082
+ 5 17093
= 17094 8
= 17093 1
+ 16867 17080
+ 1 17097
+ 417 17082
+ 5 17099
= 17100 8
+ 417 8
+ 5 16938
= 17102 17103
spec 16945 1 16946
spec 17104 16877 17105
refl 17098
law 17107
subst 17101 17097 16879 17106 17108
+ 17075 1
= 17110 17103
spec 22 16867 13551
spec 17111 17080 17112
subst 17096 17098 16880 17109 17113
refl 17092
law 17115
subst 17095 17091 16880 17114 17116
+ 17076 1
+ 5 17110
= 17118 17119
spec 22 17071 13551
spec 17120 17080 17121
subst 17090 17092 16881 17117 17122
refl 17086
law 17124
subst 17089 17085 16881 17123 17125
+ 17077 1
+ 51 17118
= 17127 17128
spec 15544 17072 15545
spec 17129 17080 17130
subst 17084 17086 16882 17126 17131
* 51 17073
* 1 17073
+ 17133 17134
* 51 17077
* 5 17077
+ 17136 17137
= 17138 1
+ 17073 17134
+ 17077 17137
= 17141 17127
= 17137 1
* 1 17072
+ 52 17144
* 5 17076
+ 13602 17146
= 17147 1
+ 1 17144
+ 5 17146
= 17150 8
= 17146 1
* 1 17071
+ 16867 17153
* 5 17075
+ 417 17155
= 17156 16938
* 5 8
+ 417 59
= 17158 17159
spec 73 1 13655
spec 17160 16867 17161
refl 17154
law 17163
subst 17157 17153 16876 17162 17164
spec 17160 17071 17161
subst 17152 17154 16877 17165 17166
refl 17149
law 17168
subst 17151 17144 16877 17167 17169
+ 1 17146
= 17147 17171
refl 17145
law 17173
subst 17172 52 1 5915 17174
subst 17148 17149 17080 17170 17175
spec 13669 17072 13670
subst 17143 17145 17080 17176 17177
refl 17140
law 17179
subst 17142 17134 17080 17178 17180
+ 1 17137
= 17138 17182
= 17136 1
* 51 17072
+ 15663 17185
* 51 17076
+ 15663 17187
= 17188 1
+ 51 17185
+ 51 17187
= 17191 309
= 17187 1
* 51 17071
+ 55 17194
* 51 17075
+ 238 17196
= 17197 1
+ 1 17194
+ 5 17196
= 17200 8
= 17196 1
* 51 16867
+ 55 17203
* 51 417
+ 238 17205
= 17206 1
+ 1 17203
+ 5 17205
= 17209 8
spec 56 16867 2009
refl 17208
law 17212
subst 17210 17203 16867 17211 17213
+ 1 17205
= 17206 17215
refl 17204
law 17217
subst 17216 55 1 14116 17218
subst 17207 17208 17071 17214 17219
spec 14982 1 14983
spec 14981 16867 17221
subst 17202 17204 17071 17220 17222
refl 17199
law 17224
subst 17201 17194 17071 17223 17225
+ 1 17196
= 17197 17227
refl 17195
law 17229
subst 17228 55 1 14116 17230
subst 17198 17199 17072 17226 17231
spec 14981 17071 17221
subst 17193 17195 17072 17232 17233
refl 17190
law 17235
subst 17192 17185 17072 17234 17236
+ 1 17187
= 17188 17238
refl 17186
law 17240
subst 17239 15663 51 15678 17241
subst 17189 17190 17073 17237 17242
spec 15685 17072 15686
subst 17184 17186 17073 17243 17244
refl 17135
law 17246
subst 17183 17133 17073 17245 17247
subst 17139 17140 17081 17181 17248
spec 13763 1 13764
spec 13762 17073 17250
subst 17079 17135 17081 17249 17251
subst 17079 17081 16882 17132 17252
* 309 16884
* 13759 16887
= 17255 13760
= 16887 1
* 309 309
* 13759 13759
= 17259 1
+ 309 17071
spec 15543 17071 16122
* 1 309
+ 15683 17263
* 51 13759
* 5 13759
+ 17265 17266
= 17267 1
+ 309 17263
+ 13759 17266
= 17270 15542
= 17266 1
+ 52 16867
+ 13602 417
+ 1 417
= 17274 17275
refl 17273
law 17277
subst 17276 52 1 5915 17278
spec 13669 1 13670
subst 17272 17273 17071 17279 17280
refl 17269
law 17282
subst 17271 17263 17071 17281 17283
+ 1 17266
= 17267 17285
= 17265 1
+ 15663 238
= 17288 1
+ 51 55
+ 51 238
= 17291 309
refl 17290
law 17293
subst 17292 55 1 14116 17294
+ 1 238
= 17288 17296
refl 15684
law 17298
subst 17297 15663 51 15678 17299
subst 17289 17290 309 17295 17300
spec 15685 1 15686
subst 17287 15684 309 17301 17302
refl 17264
law 17304
subst 17286 15683 309 17303 17305
subst 17268 17269 17261 17284 17306
spec 13762 309 17250
subst 17260 17264 17261 17307 17308
subst 17260 17261 17073 17262 17309
* 309 198
* 13759 6
= 17312 13760
refl 17311
law 17314
subst 17313 198 309 16145 17315
* 1 6
= 16887 17317
refl 16884
law 17319
subst 17318 198 309 16145 17320
subst 17257 17311 17258 17316 17321
subst 17257 17258 17073 17310 17322
refl 17254
law 17324
subst 17256 16884 17073 17323 17325
* 1 16887
= 16888 17327
refl 16885
law 17329
subst 17328 198 309 16145 17330
subst 17070 17254 17074 17326 17331
subst 17070 17074 16882 17253 17332
refl 16886
law 17334
subst 17069 16885 16882 17333 17335
subst 16891 17051 16892 17068 17336
subst 16891 16892 16883 17050 17337
subst 16890 16886 16883 17338 17335
+ 51 309
+ 51 17071
* 17340 17341
+ 51 13759
+ 51 17075
* 17343 17344
= 17345 1
+ 1 17080
+ 51 17347
+ 17341 17348
+ 5 17082
+ 51 17350
+ 17344 17351
= 17352 1
+ 17071 17348
+ 51 17354
+ 17075 17351
+ 51 17356
= 17357 309
= 17356 1
+ 16867 17348
+ 1 17360
+ 417 17351
+ 5 17362
= 17363 8
= 17362 1
+ 16867 17347
+ 51 17366
+ 417 17350
+ 51 17368
= 17369 309
= 17368 1
spec 17104 17080 17105
subst 17371 17098 16880 17109 17372
refl 17367
law 17374
subst 17370 17366 16880 17373 17375
spec 16940 17347 16947
subst 17365 17367 16908 17376 17377
refl 17361
law 17379
subst 17364 17360 16908 17378 17380
spec 17111 17348 17112
subst 17359 17361 16909 17381 17382
subst 17359 16909 16882 16910 17383
refl 17355
law 17385
subst 17358 17354 16882 17384 17386
+ 17344 1
+ 51 17110
= 17388 17389
spec 15544 17071 15545
spec 17390 17348 17391
subst 17353 17355 16883 17387 17392
* 51 17341
* 309 17341
+ 17394 17395
* 51 17344
* 13759 17344
+ 17397 17398
= 17399 1
+ 17341 17395
+ 17344 17398
= 17402 17388
= 17398 1
+ 1 16876
+ 17341 17405
+ 5 16893
+ 17344 17407
= 17408 1
+ 17071 17405
+ 51 17410
+ 17075 17407
+ 51 17412
= 17413 309
= 17412 1
+ 16867 17405
+ 1 17416
+ 417 17407
+ 5 17418
= 17419 8
spec 17104 16876 17105
refl 17417
law 17422
subst 17420 17416 17080 17421 17423
spec 17111 17405 17112
subst 17415 17417 17347 17424 17425
refl 17411
law 17427
subst 17414 17410 17347 17426 17428
spec 17390 17405 17391
subst 17409 17411 17348 17429 17430
* 1 17341
+ 17394 17432
* 5 17344
+ 17397 17434
= 17435 1
+ 17341 17432
+ 17344 17434
= 17438 17388
= 17434 1
+ 52 17153
+ 13602 17155
= 17442 1
+ 1 17153
+ 5 17155
= 17445 8
refl 17444
law 17447
subst 17446 17153 16876 17162 17448
+ 1 17155
= 17442 17450
refl 17441
law 17452
subst 17451 52 1 5915 17453
subst 17443 17444 17405 17449 17454
spec 13669 17071 13670
subst 17440 17441 17405 17455 17456
refl 17437
law 17458
subst 17439 17432 17405 17457 17459
+ 1 17434
= 17435 17461
= 17397 1
+ 15663 17194
+ 15663 17196
= 17465 1
+ 51 17194
+ 51 17196
= 17468 309
refl 17467
law 17470
subst 17469 17194 17071 17223 17471
= 17465 17227
refl 17464
law 17474
subst 17473 15663 51 15678 17475
subst 17466 17467 17341 17472 17476
spec 15685 17071 15686
subst 17463 17464 17341 17477 17478
refl 17433
law 17480
subst 17462 17394 17341 17479 17481
subst 17436 17437 17406 17460 17482
spec 13762 17341 17250
subst 17404 17433 17406 17483 17484
subst 17404 17406 17348 17431 17485
refl 17401
law 17487
subst 17403 17395 17348 17486 17488
+ 1 17398
= 17399 17490
refl 17396
law 17492
subst 17491 17394 17341 17479 17493
subst 17400 17401 17349 17489 17494
* 17343 1
+ 55 13760
= 17496 17497
spec 13763 309 13764
spec 17498 17341 17499
subst 17346 17396 17349 17495 17500
subst 17346 17349 16883 17393 17501
* 198 1
s 17503
* 17340 17504
* 17343 16873
= 17506 17496
= 16873 1
+ 17071 51
+ 17075 51
= 17510 1
+ 51 16867
+ 1 17512
spec 15014 16867 15016
+ 16867 51
+ 1 17515
+ 417 51
+ 5 17517
= 17518 8
= 16938 17275
spec 15 16867 2009
spec 17520 51 17521
refl 17516
law 17523
subst 17519 17515 17512 17522 17524
spec 17111 51 17112
subst 17511 17516 17513 17525 17526
subst 17511 17513 17341 17514 17527
s 17071
= 1 17510
+ 17071 0
s 17531
+ 17075 0
s 17533
= 17534 198
add0 17071
law 17536
refl 17532
law 17538
subst 17535 17531 17071 17537 17539
addS 17071 0
law 17541
subst 17511 17532 17529 17540 17542
refl 17509
law 17544
subst 17530 17509 17529 17543 17545
= 16873 198
= 16872 1
* 309 1
* 13759 5
= 17550 1
+ 55 16867
+ 238 417
= 17553 17275
refl 17552
law 17555
subst 17554 55 1 14116 17556
spec 13762 1 17250
subst 17551 17552 17071 17557 17558
= 16872 64
refl 17503
law 17561
subst 17560 198 309 16145 17562
subst 17548 17549 17071 17559 17563
refl 17504
law 17565
subst 17547 17503 17071 17564 17566
subst 17508 17529 17509 17546 17567
subst 17508 17509 17341 17528 17568
refl 17505
law 17570
subst 17507 17504 17341 17569 17571
* 1 16873
= 16874 17573
s 198
= 10555 1
+ 309 51
+ 13759 51
= 17578 1
+ 51 16126
+ 51 16097
= 17581 309
refl 17580
law 17583
subst 17582 16126 309 16128 17584
spec 15543 51 16122
subst 17579 17580 17340 17585 17586
s 309
= 1 17578
+ 309 0
s 17590
+ 13759 0
s 17592
= 17593 198
add0 309
law 17595
refl 17591
law 17597
subst 17594 17590 309 17596 17598
addS 309 0
law 17600
subst 17579 17591 17588 17599 17601
refl 17577
law 17603
subst 17589 17577 17588 17602 17604
= 10555 198
refl 17575
law 17607
subst 17606 198 309 16145 17608
subst 17576 17588 17577 17605 17609
subst 17576 17577 17340 17587 17610
* 17575 17504
refl 17612
law 17613
subst 17574 17575 17340 17611 17614
subst 16875 17505 17342 17572 17615
subst 16875 17342 16883 17502 17616
subst 16875 16883 16886 17339 17617
subst 16870 198 5 16871 17618
mp 16863 16864 17619
intro 17620
mp 16860 2009 17621
intro 17622
gen 17623
mp 201 16853 17624
intro 17625
dne 17626
intro 17627
gen 17628
mp 425 16851 17629
intro 17630
spec 203 1 2009
mp 322 5603 2009
mp 3226 17633 5610
intro 17634
mp 197 17632 17635
intro 17636
gen 17637
mp 416 17631 17638
intro 17639
imp 403 89
all 17641
= 12210 17
imp 17643 89
all 17644
imp 17645 89
imp 17646 89
imp 693 17647
imp 17648 89
imp 17649 89
all 17650
imp 17651 89
* 198 5
spec 393 17653 2009
spec 17652 17 17654
imp 701 89
all 17656
imp 17657 89
spec 17656 1 2009
imp 12217 701
* 458 1
+ 17661 5
= 17662 589
imp 17663 89
all 17664
imp 17665 89
imp 17666 89
imp 10039 17667
imp 17668 89
imp 17669 10048
all 17670
= 396 596
imp 17672 89
all 17673
imp 17674 89
imp 17675 89
imp 262 17676
imp 17677 89
= 596 264
imp 17679 89
all 17680
imp 17681 89
imp 17682 89
imp 262 17683
imp 17684 89
imp 17678 17685
all 17686
all 17687
spec 407 117 2009
spec 17688 17 17689
spec 17671 5 17690
spec 17660 1 17691
mp 403 17692 2009
mp 271 17659 17693
intro 17694
mp 17658 2009 17695
intro 17696
gen 17697
mp 17642 17655 17698
intro 17699
dne 17700
gen 17701
gen 17702
gen 17703
mp 414 17640 17704
intro 17705
mp 402 2009 12356
intro 17707
dne 17708
mp 262 2009 17709
mp 400 2009 2009
intro 17711
intro 17712
mp 402 2009 17713
intro 17714
dne 17715
spec 541 1 2009
= 1 12369
subst 17718 396 132 2009 12379
subst 3450 396 264 12380 17719
mp 265 17717 17720
intro 17721
mp 543 2009 17722
intro 17723
gen 17724
mp 399 17716 17725
intro 17726
dne 17727
mp 268 17710 17728
intro 17729
intro 17730
gen 17731
gen 17732
gen 17733
gen 17734
mp 408 17706 17735
intro 17736
= 382 173
imp 17738 89
all 17739
imp 17740 89
imp 17741 89
imp 380 17742
imp 17743 89
imp 17744 89
all 17745
imp 17746 89
imp 392 17747
all 17748
= 7 173
imp 17750 89
all 17751
imp 17752 89
+ 16854 5
= 17754 0
imp 17755 89
all 17756
imp 17757 89
imp 17758 89
imp 17753 17759
imp 17760 89
imp 17761 89
all 17762
imp 17763 89
ind 392
+ 58 0
= 17766 0
imp 17767 89
all 17768
imp 17769 89
imp 17770 89
imp 313 17771
imp 17772 89
spec 17762 0 2009
mp 313 2009 16067
* 198 0
+ 17776 0
= 17777 0
spec 17768 0 2009
* 6 0
+ 17780 0
= 17781 1
mul0 198
law 17783
add0 17776
law 17785
subst 17782 17776 0 17784 17786
mp 17778 17779 17787
intro 17788
mp 17770 17775 17789
intro 17790
mp 17773 17774 17791
intro 17792
mp 17764 17765 17793
+ 648 5
= 17795 376
imp 17796 89
all 17797
imp 17798 89
imp 17799 89
imp 15177 17800
imp 17801 89
imp 17802 89
all 17803
imp 17804 89
mp 386 2009 2009
intro 17806
intro 17807
mp 388 2009 17808
intro 17809
dne 17810
+ 12417 5
= 17812 638
imp 17813 89
all 17814
imp 17815 89
imp 17816 89
imp 15255 17817
imp 17818 89
imp 17819 89
all 17820
imp 17821 89
= 6 376
imp 17823 89
= 10252 638
imp 17825 89
all 17826
imp 17827 89
+ 648 173
= 17829 376
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
imp 17828 17834
imp 17835 89
spec 17820 6 2009
imp 16096 89
= 10257 5
imp 17839 89
all 17840
imp 17841 89
imp 17838 17842
imp 9442 17843
spec 215 6 2009
spec 17844 376 17845
mp 11573 17846 2009
mp 17824 17847 2009
mp 17828 2009 17848
+ 381 6
= 17850 173
spec 17831 1 2009
+ 645 173
= 17853 1
s 382
s 12401
= 17856 198
refl 17855
law 17858
subst 17857 382 17 2009 17859
addS 381 5
law 17861
subst 17854 17855 173 17860 17862
mp 17851 17852 17863
intro 17864
mp 17833 17849 17865
intro 17866
mp 17836 17837 17867
intro 17868
mp 17822 2009 17869
intro 17870
+ 648 0
= 17872 376
imp 17873 89
all 17874
imp 17875 89
imp 17876 89
imp 13131 17877
imp 17878 89
spec 17820 0 2009
spec 313 117 2009
mp 13131 2009 17881
* 376 198
+ 17883 0
= 17884 173
spec 17874 198 2009
+ 12836 0
= 17887 1
+ 381 376
= 12681 1
+ 64 1
+ 64 173
= 17891 17892
= 1 638
= 1 173
refl 6
law 17896
subst 17895 6 376 2009 17897
refl 376
law 17899
subst 17894 376 6 17898 17900
+ 58 6
refl 17902
law 17903
subst 17893 6 376 17901 17904
subst 17890 17850 173 17863 17905
mulS 376 1
law 17907
add0 17883
law 17909
subst 17888 17883 17889 17908 17910
subst 17888 17889 173 17906 17911
mp 17885 17886 17912
intro 17913
mp 17876 17882 17914
intro 17915
mp 17879 17880 17916
intro 17917
mp 17822 2009 17918
intro 17919
mp 17824 17871 17920
intro 17921
dne 17922
mp 17822 2009 17923
intro 17924
gen 17925
mp 385 17811 17926
intro 17927
dne 17928
intro 17929
mp 388 2009 12571
intro 17931
dne 17932
mp 380 17930 17933
mp 17805 2009 17934
intro 17935
gen 17936
mp 391 2009 17937
intro 17938
dne 17939
intro 17940
gen 17941
mp 17749 17794 17942
gen 17943
mp 394 17737 17944
intro 17945
= 8 376
imp 17947 89
all 17948
imp 17949 89
imp 17950 361
imp 322 17951
all 17952
imp 17953 365
imp 17954 89
imp 17955 89
imp 322 17956
imp 17957 89
imp 17958 89
all 17959
imp 17960 89
imp 373 17961
all 17962
imp 1800 361
imp 322 17964
all 17965
imp 17966 205
imp 17967 89
imp 17968 89
imp 322 17969
imp 17970 89
imp 17971 89
all 17972
imp 17973 89
ind 373
= 59 173
imp 17976 89
all 17977
imp 17978 89
imp 1800 17979
imp 322 17980
all 17981
imp 107 89
imp 17982 17983
imp 17984 89
imp 17985 89
imp 313 17986
imp 17987 89
spec 17972 198 2009
spec 186 0 2009
spec 4768 0 4771
mp 322 17991 2009
mp 1800 17992 2009
mp 1859 17990 17993
intro 17994
dne 17995
intro 17996
intro 17997
gen 17998
mp 17982 2009 17999
mp 107 18000 12192
intro 18001
mp 17985 17775 18002
intro 18003
mp 17988 17989 18004
intro 18005
mp 17974 17975 18006
= 8 638
imp 18008 89
all 18009
imp 18010 89
imp 18011 361
imp 322 18012
all 18013
imp 712 89
imp 18014 18015
imp 18016 89
imp 18017 89
imp 322 18018
imp 18019 89
imp 18020 89
all 18021
imp 18022 89
* 5 173
= 309 18024
imp 18025 89
all 18026
imp 18027 89
* 17 376
= 59 18029
imp 18030 89
all 18031
imp 18032 89
imp 17950 18033
imp 322 18034
all 18035
= 118 18024
imp 18037 89
all 18038
imp 18039 89
imp 18040 89
imp 18036 18041
imp 18042 89
imp 18043 89
imp 18028 18044
imp 18045 89
spec 18021 17317 2009
= 309 173
imp 18048 89
all 18049
imp 18050 89
spec 328 6 6209
mp 322 18052 2009
spec 313 5 2009
mp 18051 18053 18054
mp 18028 2009 18055
imp 17895 89
= 70 117
imp 18058 89
all 18059
imp 18060 89
= 70 153
imp 18062 89
all 18063
imp 18064 89
imp 18061 18065
spec 342 1 2009
spec 341 5 18067
spec 18066 173 18068
imp 441 493
imp 322 18070
spec 18071 1 2009
mp 322 18072 2009
spec 344 17 15377
spec 214 173 12929
mp 17950 18075 2009
mp 18057 18076 2009
mp 380 18074 18077
mp 357 18073 18078
mp 361 18069 18079
mp 18033 2009 18080
intro 18081
= 64 18024
spec 18031 5 2009
= 1369 18029
subst 1944 1 173 2009 3583
* 1 376
= 381 18087
spec 66 173 2009
spec 18088 5 18089
subst 18085 173 1 18086 18090
mp 18083 18084 18091
intro 18092
mp 18033 2009 18093
intro 18094
mp 18057 18082 18095
intro 18096
dne 18097
intro 18098
intro 18099
gen 18100
mp 18036 2009 18101
= 8 18024
imp 18103 89
all 18104
imp 18105 89
spec 6047 1 6048
spec 5362 17317 18107
mp 126 18108 2009
spec 352 1 2009
spec 351 6 18110
mp 18051 18111 18054
mp 18106 18109 18112
mp 18040 18102 18113
intro 18114
mp 18043 18056 18115
intro 18116
mp 18046 18047 18117
intro 18118
intro 18119
mp 126 2009 2009
intro 18121
intro 18122
mp 366 2009 18123
intro 18124
dne 18125
mp 126 18120 18126
intro 18127
mp 364 2009 2009
intro 18129
intro 18130
mp 366 2009 18131
intro 18132
dne 18133
mp 364 18128 18134
intro 18135
mp 367 2009 2009
intro 18137
intro 18138
mp 369 2009 18139
intro 18140
dne 18141
mp 367 18136 18142
intro 18143
mp 369 2009 11535
intro 18145
dne 18146
mp 322 18144 18147
intro 18148
mp 370 18149 2009
mp 18023 2009 18150
intro 18151
gen 18152
mp 372 2009 18153
intro 18154
dne 18155
intro 18156
gen 18157
mp 17963 18007 18158
gen 18159
mp 375 17946 18160
intro 18161
+ 13605 1
= 18163 69
imp 18164 89
all 18165
imp 18166 89
= 25 13605
imp 18168 89
all 18169
imp 18170 89
= 118 14385
imp 18172 89
all 18173
imp 18174 89
+ 14385 1
= 18176 5
imp 18177 89
all 18178
imp 18179 89
imp 18180 126
imp 18175 18181
spec 5363 13602 5364
spec 18182 59 18183
= 5 13602
spec 12936 13602 12937
= 1 13605
refl 13602
law 18188
subst 18187 13602 5 8396 18189
mp 18185 18186 18190
mp 18171 18184 18191
= 18176 153
imp 18193 89
all 18194
imp 18195 89
imp 322 18196
imp 3054 18197
= 152 6051
imp 18199 89
all 18200
imp 18201 89
imp 113 18202
imp 4394 18203
all 18204
+ 7883 1
= 18206 153
imp 18207 89
all 18208
imp 18209 89
imp 113 18210
imp 6555 18211
all 18212
all 18213
spec 162 5 2009
spec 18214 5 18215
spec 18205 51 18216
spec 18198 1 18217
mp 2998 18218 3276
mp 322 18219 2009
mp 18167 18192 18220
intro 18221
gen 18222
gen 18223
mp 353 18162 18224
intro 18225
+ 8671 1
= 18227 16097
imp 18228 89
all 18229
imp 18230 89
= 8722 18
imp 18232 89
all 18233
imp 18234 89
imp 18235 1319
all 18236
spec 171 5 2009
spec 18237 1 18238
spec 169 51 18239
= 174 16097
imp 18241 89
all 18242
imp 18243 89
= 18227 173
imp 18245 89
all 18246
imp 18247 89
+ 8676 1
= 18249 376
imp 18250 89
all 18251
imp 18252 89
= 18249 5
imp 18254 89
all 18255
imp 18256 89
imp 9442 18257
imp 18253 18258
+ 2066 1
= 18260 17
imp 18261 89
all 18262
imp 18263 89
= 18260 5
imp 18265 89
all 18266
imp 18267 89
imp 113 18268
imp 18264 18269
all 18270
spec 130 16097 2009
spec 18271 6 18272
spec 18259 16126 18273
= 16097 6
imp 16100 18257
spec 115 16097 2009
spec 18276 6 18277
subst 17895 6 13759 16115 17897
subst 16100 13759 6 18279 16098
mp 18275 18278 18280
mp 18248 18274 18281
= 7 16097
imp 18283 89
all 18284
imp 18285 89
= 742 173
imp 18287 89
all 18288
imp 18289 89
imp 191 9442
imp 18290 18291
spec 9451 198 9452
spec 18292 16126 18293
mp 178 18294 2009
= 198 16126
imp 16125 191
spec 115 198 2009
spec 18297 16126 18298
subst 16129 16126 309 16128 16143
subst 16125 309 16126 18300 16145
mp 18296 18299 18301
mp 18286 18295 18302
mp 18244 18282 18303
mp 18231 18240 18304
intro 18305
gen 18306
gen 18307
mp 346 18226 18308
intro 18309
= 1418 426
imp 18311 89
all 18312
imp 18313 89
* 117 64
= 18315 69
spec 18312 64 2009
* 132 7157
= 18318 1
* 331 5
* 6051 17
= 18321 1369
refl 18320
law 18323
subst 18322 331 17 2009 18324
= 1 18321
spec 8596 5 8597
subst 18326 18320 18315 18327 18324
subst 18319 18320 69 18325 18328
mp 18316 18317 18329
intro 18330
mp 18314 2009 18331
intro 18332
gen 18333
mp 334 2009 18334
intro 18335
dne 18336
intro 18337
gen 18338
gen 18339
gen 18340
mp 343 18310 18341
intro 18342
+ 15663 1
= 18344 69
imp 18345 89
all 18346
imp 18347 89
= 309 15663
imp 18349 89
all 18350
imp 18351 89
= 18344 5
imp 18353 89
all 18354
imp 18355 89
imp 18356 322
imp 18352 18357
spec 4769 15663 4770
spec 18358 59 18359
= 51 15663
imp 5923 322
spec 115 51 2009
spec 18362 15663 18363
= 1 15663
refl 15663
law 18366
subst 18365 15663 51 15678 18367
mp 18361 18364 18368
mp 18352 18360 18369
= 18344 153
imp 18371 89
all 18372
imp 18373 89
imp 322 18374
imp 570 18375
= 13142 6051
imp 18377 89
all 18378
imp 18379 89
imp 113 18380
imp 437 18381
all 18382
spec 13157 5 13158
spec 18383 51 18384
spec 18376 1 18385
mp 318 18386 2009
mp 322 18387 2009
mp 18348 18370 18388
intro 18389
intro 18390
gen 18391
gen 18392
mp 330 18343 18393
intro 18394
imp 102 313
spec 180 0 2009
spec 18396 1 18397
mp 102 18398 4499
gen 18399
mp 314 18395 18400
intro 18401
= 51 245
imp 18403 89
all 18404
imp 18405 89
imp 18406 89
imp 243 18407
imp 18408 89
= 51 264
imp 18410 89
all 18411
imp 18412 89
imp 18413 89
imp 262 18414
imp 18415 89
s 1721
+ 18417 1
= 18418 278
imp 18419 89
all 18420
imp 18421 89
+ 283 1721
= 51 18423
imp 18424 89
all 18425
imp 18426 89
imp 18427 89
imp 18422 18428
imp 18429 89
imp 18416 18430
imp 256 18431
all 18432
all 18433
imp 18409 89
imp 18434 18435
imp 18436 89
imp 18437 89
imp 18409 18438
imp 18439 89
imp 18440 89
all 18441
imp 18442 89
spec 305 51 2009
s 15663
= 237 18445
imp 18446 89
all 18447
imp 18448 89
* 1 18445
+ 18450 51
= 51 18451
imp 18452 89
all 18453
imp 18454 89
imp 18455 89
imp 18449 18456
imp 18457 89
* 173 51
s 18459
= 7 18460
imp 18461 89
all 18462
imp 18463 89
* 1 18460
+ 18465 5
= 51 18466
imp 18467 89
all 18468
imp 18469 89
imp 18470 89
imp 18464 18471
imp 18472 89
s 1860
+ 18474 1
* 276 51
s 18476
= 18475 18477
imp 18478 89
all 18479
imp 18480 89
* 1 18477
+ 18482 1860
= 51 18483
imp 18484 89
all 18485
imp 18486 89
imp 18487 89
imp 18481 18488
imp 18489 89
imp 18473 18490
imp 256 18491
all 18492
all 18493
imp 18458 89
imp 18494 18495
imp 18496 89
imp 18497 89
imp 18458 18498
imp 18499 89
spec 18441 51 2009
+ 236 0
= 18502 18445
spec 18447 0 2009
= 18502 1
+ 51 51
= 1 18445
= 18445 1
= 1 18506
= 18506 1
+ 51 0
s 18511
= 18512 198
add0 51
law 18514
refl 18512
law 18516
subst 18513 18511 51 18515 18517
addS 51 0
law 18519
subst 18510 18512 236 18518 18520
refl 18506
law 18522
subst 18509 18506 236 18521 18523
= 18445 198
refl 18445
law 18526
subst 18525 15663 51 15678 18527
subst 18508 236 18506 18524 18528
subst 18507 18445 18506 18529 18527
+ 18506 0
add0 18506
law 18532
= 18502 16131
refl 18502
law 18535
subst 18534 236 18506 18524 18536
subst 18505 18531 18506 18533 18537
subst 18505 18506 18445 18530 18538
mp 18503 18504 18539
intro 18540
mp 18449 2009 18541
* 0 18445
+ 18543 51
= 51 18544
spec 18453 0 2009
= 1 18544
= 18544 1
+ 0 51
spec 3 51 2009
= 18544 16126
= 18543 1
* 0 18506
spec 49 18506 2009
= 18543 48
refl 18543
law 18556
subst 18555 18445 18506 18529 18557
subst 18552 18553 0 18554 18558
refl 18544
law 18560
subst 18551 18543 0 18559 18561
subst 18548 18549 51 18550 18562
subst 18547 18544 51 18563 18561
mp 18545 18546 18564
intro 18565
mp 18455 18542 18566
intro 18567
mp 18458 2009 18568
mp 18494 2009 11628
mp 18458 18570 18568
intro 18571
mp 18497 18569 18572
intro 18573
mp 18500 18501 18574
intro 18575
mp 18443 18444 18576
intro 18577
gen 18578
mp 308 18402 18579
intro 18580
imp 122 89
= 226 225
= 225 7813
= 17 117
imp 18584 18585
imp 2016 18586
= 7813 226
imp 18588 1600
imp 1319 18589
all 18590
spec 231 5 2009
spec 18591 17 18592
spec 18587 1 18593
imp 18015 441
spec 211 17 2009
spec 18595 5 18596
mp 18582 18597 2009
mp 452 18594 18598
* 117 6
= 1 18600
refl 225
law 18602
subst 18601 225 226 2009 18603
mp 18583 18599 18604
subst 1612 5 17 18605 4497
mp 37 2009 18606
intro 18607
= 7813 225
imp 18609 9134
imp 137 18610
* 132 198
= 18612 226
imp 18613 3444
imp 3449 18614
all 18615
spec 231 17 2009
spec 18616 5 18617
spec 18611 1 18618
mp 122 18619 2009
mp 227 18620 2009
mp 37 2009 18621
intro 18622
mp 18582 18608 18623
intro 18624
dne 18625
intro 18626
gen 18627
gen 18628
gen 18629
mp 235 18581 18630
intro 18631
= 17317 0
= 132 133
= 1 2669
refl 8429
law 18636
subst 18635 8429 117 14549 18637
subst 18634 0 1 5610 18638
subst 6527 118 17 2009 18639
intro 18640
= 17891 0
= 14222 0
imp 18643 196
spec 223 64 2009
spec 18644 1 18645
+ 7157 5
= 18647 1
= 1 18024
mulS 1 5
law 18650
refl 17317
law 18652
subst 18649 17317 17891 18651 18653
subst 18648 17317 0 2009 18654
mp 18642 18646 18655
mp 196 18641 18656
intro 18657
+ 18600 17317
+ 18600 0
= 18659 18660
+ 1 18024
= 18662 16131
= 18024 0
imp 18663 18664
+ 1 18029
= 18666 13
= 18029 5
imp 18667 18668
all 18669
spec 46 17317 2009
spec 18670 0 18671
spec 18665 18600 18672
* 132 173
+ 18674 18024
= 18675 1
* 118 6
* 8721 173
= 18678 1
* 17 6
* 117 173
= 18681 1
+ 18674 0
= 1 18683
add0 18600
law 18685
refl 18660
law 18687
subst 18684 18660 18600 18686 18688
= 1 18674
refl 18600
law 18691
subst 18690 18600 18680 2009 18692
subst 18682 18600 18660 18689 18693
* 1 173
= 18678 18695
refl 18677
law 18697
subst 18696 118 17 2009 18698
subst 18679 18680 18660 18694 18699
+ 1860 117
+ 64 18701
+ 1 18702
= 1 18678
* 8672 13759
+ 5 132
* 18706 8646
= 18707 1
+ 1 64
+ 18709 18701
+ 16367 1
+ 5 14222
= 18711 18712
spec 22 64 13551
spec 18713 18701 18714
* 1 13759
* 117 13759
+ 18716 18717
* 5 8646
* 132 8646
+ 18719 18720
= 18721 1
+ 18709 18717
+ 16367 18720
= 18724 18711
= 18720 1
+ 117 1860
spec 13971 1860 13972
+ 14385 153
* 132 51
+ 18730 151
= 18731 1
+ 117 153
+ 132 151
= 18734 133
refl 18733
law 18736
subst 18735 153 1860 7864 18737
= 18731 16652
spec 53 117 2009
refl 18729
law 18741
subst 18739 14385 117 18740 18742
subst 18732 18733 18727 18738 18743
* 132 309
+ 18730 1418
= 18745 18746
spec 16437 51 16438
spec 18747 5 18748
subst 18726 18729 18727 18744 18749
subst 18726 18727 18701 18728 18750
refl 18723
law 18752
subst 18725 18717 18701 18751 18753
+ 1 18720
= 18721 18755
= 18719 1
+ 52 64
+ 13602 7157
+ 1 7157
= 18759 18760
refl 18758
law 18762
subst 18761 52 1 5915 18763
spec 13669 5 13670
subst 18757 18758 18709 18764 18765
refl 18718
law 18767
subst 18756 18716 18709 18766 18768
subst 18722 18723 18710 18754 18769
* 18706 1
+ 59 1418
= 18771 18772
spec 79 117 13680
spec 18773 13759 18774
subst 18708 18718 18710 18770 18775
subst 18708 18710 18703 18715 18776
* 8672 6
* 18706 173
= 18779 18771
refl 18778
law 18781
subst 18780 6 13759 16115 18782
spec 13971 1 13972
subst 18696 118 8672 18784 18698
subst 18679 18778 18705 18783 18785
subst 18679 18705 18703 18777 18786
subst 18704 18677 18703 18787 18698
+ 18701 18709
+ 7830 132
+ 18790 16367
= 18791 1
+ 64 117
+ 1 18793
+ 1860 18794
+ 7157 132
+ 5 18796
+ 7830 18797
= 18798 1
+ 1860 18793
+ 1 18800
+ 7830 18796
+ 5 18802
= 18803 8
+ 7830 14222
+ 7157 15529
= 18805 18806
spec 16544 64 16545
spec 18807 117 18808
refl 18801
law 18810
subst 18804 18800 18702 18809 18811
spec 16544 1 16545
spec 15531 18793 18813
subst 18799 18801 18703 18812 18814
+ 117 18709
+ 1860 18816
+ 132 16367
+ 7830 18818
= 18819 15529
= 18818 1
+ 117 64
+ 1 18822
+ 132 7157
+ 5 18824
= 18825 8
spec 13971 64 13972
refl 18823
law 18828
subst 18826 18822 18793 18827 18829
spec 8707 64 13991
subst 18821 18823 18794 18830 18831
refl 18817
law 18833
subst 18820 18816 18794 18832 18834
+ 18790 1
+ 7830 133
= 18836 18837
+ 874 5
+ 18839 1
= 18840 16540
all 18841
spec 23 1860 2009
spec 18842 117 18843
spec 18838 18709 18844
subst 18792 18817 18795 18835 18845
subst 18792 18795 18703 18815 18846
+ 18701 17317
+ 18790 18024
= 18849 18836
= 18024 1
= 18024 59
subst 18852 6 13759 16115 18653
subst 18851 18716 18709 18766 18853
refl 18848
law 18855
subst 18850 17317 18709 18854 18856
= 18675 18662
= 18674 1
= 18674 1418
subst 18860 6 13759 16115 18692
subst 18859 18717 18701 18751 18861
refl 18659
law 18863
subst 18858 18600 18701 18862 18864
subst 18676 18848 18789 18857 18865
subst 18676 18789 18703 18847 18866
subst 18676 18703 18677 18788 18867
subst 18676 18677 18660 18700 18868
mp 18661 18673 18869
mp 18633 18658 18870
mp 9134 2009 18871
intro 18872
gen 18873
mp 121 2009 18874
intro 18875
dne 18876
intro 18877
intro 18878
gen 18879
gen 18880
gen 18881
mp 232 18632 18882
intro 18883
+ 5 198
= 18885 0
= 198 0
imp 18886 18887
imp 222 18888
all 18889
= 16131 0
imp 18891 1458
ind 222
intro 3269
mp 18892 18893 18894
= 9 0
nz 8
law 18897
s 18
= 18899 1
+ 17 6
= 1 18901
addS 5 1
law 18903
refl 18885
law 18905
subst 18902 18885 9 18904 18906
subst 18900 18885 0 2009 18907
mp 18896 18898 18908
intro 18909
dne 18910
intro 18911
intro 18912
gen 18913
mp 18890 18895 18914
gen 18915
mp 224 18884 18916
intro 18917
spec 9451 1 9452
spec 15154 5 18919
spec 10536 1 10537
mp 113 18921 2009
mp 192 18922 2009
mp 191 18920 18923
mp 209 18924 2009
mp 11610 11611 18925
intro 18926
dne 18927
intro 18928
intro 18929
gen 18930
gen 18931
mp 220 18918 18932
intro 18933
mp 197 17632 2009
spec 4621 1 2009
+ 638 5
= 18937 1
= 1 138
refl 140
law 18940
subst 18939 140 17 2009 18941
subst 2026 17 140 18942 2063
= 18937 133
+ 51 8672
+ 117 198
+ 132 6
= 1 18947
= 18947 1
+ 132 13759
= 18950 1
+ 51 8721
= 18952 309
refl 8703
law 18954
subst 18953 118 8672 18784 18955
+ 132 309
+ 51 133
= 18957 18958
spec 13983 51 13984
spec 18959 1 18960
subst 18951 8703 18945 18956 18961
= 18947 133
refl 18946
law 18964
subst 18963 198 309 16145 18965
subst 18949 8702 18945 18962 18966
subst 18948 18946 18945 18967 18965
+ 8648 1
+ 2659 5
= 18970 1
+ 2659 1
= 18972 18958
spec 15544 117 15545
spec 18973 1 18974
subst 18971 8703 18945 18956 18975
= 18937 13
refl 742
law 18978
subst 18977 376 8648 14559 18979
subst 18938 18969 18945 18976 18980
subst 18938 18945 18946 18968 18981
subst 18944 198 5 16871 18982
subst 18938 140 17 18943 18983
mp 1817 18936 18984
intro 18985
mp 4623 2009 18986
intro 18987
gen 18988
mp 201 18935 18989
intro 18990
dne 18991
mp 1820 2009 18992
intro 18993
= 117 118
subst 18995 0 1 5610 8435
subst 2007 25 5 2009 18996
mp 37 2009 18997
intro 18998
dne 18999
mp 1820 2009 19000
intro 19001
mp 197 18994 19002
intro 19003
dne 19004
mp 1820 2009 19005
intro 19006
gen 19007
mp 112 2009 19008
intro 19009
dne 19010
intro 19011
intro 19012
gen 19013
gen 19014
mp 216 18934 19015
intro 19016
= 8 173
imp 19018 89
all 19019
imp 19020 89
imp 1813 19021
all 19022
imp 211 19023
all 19024
imp 102 89
imp 19026 1800
all 19027
ind 211
mp 102 2009 4499
intro 19030
dne 19031
intro 19032
gen 19033
mp 19028 19029 19034
= 25 376
imp 19036 89
all 19037
imp 19038 89
spec 180 1 2009
spec 179 17 19040
spec 18595 1 2009
= 639 6
imp 19043 89
all 19044
imp 19045 89
imp 712 19046
spec 180 17 2009
spec 19047 1 19048
mp 126 19049 2009
subst 1824 198 5 16871 19050
mp 1820 2009 19051
intro 19052
mp 365 19042 19053
mp 357 19041 19054
subst 18011 198 5 16871 19055
mp 19039 2009 19056
intro 19057
gen 19058
mp 201 18935 19059
intro 19060
dne 19061
mp 19021 2009 19062
intro 19063
spec 102 6 2009
subst 17950 0 1 5610 19065
mp 19021 2009 19066
intro 19067
mp 197 19064 19068
intro 19069
dne 19070
intro 19071
gen 19072
intro 19073
gen 19074
mp 19025 19035 19075
mp 212 19017 19076
intro 19077
imp 18887 89
= 6 198
imp 19080 89
all 19081
imp 19082 89
imp 19079 19083
imp 203 19084
all 19085
= 0 198
imp 19087 89
all 19088
imp 19089 89
imp 1471 19090
ind 203
dne 6992
intro 19093
mp 19091 19092 19094
= 198 198
spec 19081 1 2009
refl 198
law 19098
mp 19096 19097 19099
intro 19100
intro 19101
intro 19102
gen 19103
mp 19086 19095 19104
mp 204 19078 19105
intro 19106
mp 191 18920 2009
spec 115 1 2009
spec 114 5 19109
subst 1612 5 1 2009 4497
mp 1944 19110 19111
mp 209 19108 19112
mp 11610 11611 19113
intro 19114
intro 19115
gen 19116
gen 19117
mp 195 19107 19118
intro 19119
nz 1
law 19121
= 18885 16101
+ 1 6
= 19124 16131
= 6 0
imp 19125 19126
+ 1 173
= 19128 13
= 173 5
imp 19129 19130
all 19131
spec 46 198 2009
spec 19132 0 19133
spec 19127 5 19134
= 18901 1
= 1 8428
refl 16101
law 19138
subst 19137 16101 5 16105 19139
subst 16081 5 16101 19140 2009
+ 17 13759
= 19142 1
+ 17 309
= 19144 16090
spec 13825 51 13826
spec 19145 1 19146
subst 19143 15013 16078 16088 19147
= 18901 25
subst 19149 198 309 16145 18906
subst 19136 15012 16078 19148 19150
subst 19136 16078 7 16120 19151
subst 19136 7 16101 19141 19152
mp 19123 19135 19153
mp 18887 19122 19154
mp 89 2009 19155
intro 19156
gen 19157
mp 184 2009 19158
intro 19159
dne 19160
intro 19161
gen 19162
mp 187 19120 19163
intro 19164
spec 18288 1 2009
+ 376 5
= 19167 198
= 1 140
refl 25
law 19170
subst 19169 25 5 2009 19171
subst 1612 5 25 19172 4497
= 19167 1
+ 51 42
s 25
s 140
= 1 19177
= 19177 1
+ 42 51
+ 5 117
+ 19181 51
= 19182 1
+ 1 8646
spec 15014 17 15016
+ 1 8671
+ 5 8676
= 19187 8
refl 19186
law 19189
subst 19188 8671 8646 8675 19190
+ 19181 1
= 19192 13823
spec 22 17 13551
spec 19193 51 19194
subst 19183 19186 19184 19191 19195
subst 19183 19184 19175 19185 19196
s 42
= 1 19182
+ 42 0
s 19200
+ 19181 0
s 19202
= 19203 198
add0 42
law 19205
refl 19201
law 19207
subst 19204 19200 42 19206 19208
addS 42 0
law 19210
subst 19183 19201 19198 19209 19211
refl 19180
law 19213
subst 19199 19180 19198 19212 19214
= 19177 198
spec 8673 1 8674
refl 19176
law 19218
subst 19216 25 42 19217 19219
subst 19179 19198 19180 19215 19220
subst 19179 19180 19175 19197 19221
subst 19178 19176 19175 19222 19219
+ 8648 5
= 19224 1
+ 51 140
= 19226 309
refl 16090
law 19228
subst 19227 25 42 19217 19229
= 18969 8703
spec 15544 17 15545
spec 19231 1 19232
subst 19225 16090 19175 19230 19233
= 19167 13
refl 174
law 19236
subst 19235 173 8646 8691 19237
subst 19174 16089 19175 19234 19238
subst 19174 19175 19176 19223 19239
subst 19168 25 5 19173 19240
mp 175 19166 19241
intro 19242
mp 18290 2009 19243
intro 19244
gen 19245
mp 112 2009 19246
intro 19247
dne 19248
intro 19249
gen 19250
gen 19251
mp 181 19165 19252
intro 19253
spec 135 1 2009
+ 118 5
= 19256 18
= 8722 118
= 8721 117
imp 19258 19259
= 11090 8
= 11089 5
imp 19261 19262
all 19263
spec 40 118 2009
spec 19264 17 19265
spec 19260 5 19266
+ 8721 17
= 19268 1
+ 1 19181
+ 138 5
= 1 19271
= 19271 1
+ 8641 5
= 19274 1
+ 5 8672
spec 32 117 13841
+ 17 8721
= 19278 25
refl 13823
law 19280
subst 19279 118 8672 18784 19281
+ 8641 1
+ 17 133
= 19283 19284
spec 13509 117 13510
spec 19285 1 19286
subst 19275 13823 19276 19282 19287
subst 19275 19276 19270 19277 19288
= 19271 13
spec 13971 5 13972
refl 164
law 19292
subst 19290 140 19181 19291 19293
subst 19273 19192 19270 19289 19294
subst 19272 164 19270 19295 19293
+ 8672 5
+ 18706 17
= 19298 1
+ 1 140
+ 5 138
= 19301 8
refl 19300
law 19303
subst 19302 140 19181 19291 19304
+ 18706 1
= 19306 8706
spec 22 117 13551
spec 19307 5 19308
subst 19299 19300 19270 19305 19309
= 19268 42
refl 19256
law 19312
subst 19311 118 8672 18784 19313
subst 19269 19297 19270 19310 19314
subst 19269 19270 164 19296 19315
subst 19269 164 18 2009 19316
mp 19257 19267 19317
mp 119 19255 19318
intro 19319
mp 137 2009 19320
intro 19321
gen 19322
mp 167 2009 19323
intro 19324
dne 19325
intro 19326
gen 19327
gen 19328
gen 19329
mp 172 19254 19330
intro 19331
+ 1128 1
= 19333 151
imp 19334 89
all 19335
imp 19336 89
+ 8500 1
= 19338 1128
imp 19339 89
all 19340
imp 19341 89
+ 1860 1418
+ 1128 19343
= 19344 151
spec 19340 19343 2009
+ 7830 64
+ 8500 19347
= 19348 1048
= 1 13399
refl 552
law 19351
subst 19350 552 132 2009 19352
subst 2047 132 552 19353 12372
* 13399 5
+ 7830 19355
+ 8500 19356
* 13399 1
= 19357 19358
= 1 8721
refl 118
law 19361
subst 19360 118 17 2009 19362
subst 2026 17 118 19363 2063
= 19357 1
+ 1860 874
+ 4851 19366
+ 64 19367
* 552 118
* 13399 8721
= 1 19370
= 19370 1
+ 5 272
* 19373 8672
+ 17 589
* 19375 18706
= 19376 1
+ 64 1860
+ 4851 874
+ 19378 19379
+ 7157 7830
+ 927 9982
+ 19381 19382
= 19383 1
+ 1860 19379
+ 64 19385
+ 7830 19382
+ 7157 19387
= 19388 14222
+ 7830 4831
+ 927 15529
= 19390 19391
spec 16544 4851 16545
spec 19392 874 19393
refl 19386
law 19395
subst 19389 19385 19367 19394 19396
+ 19381 1
= 19398 18806
spec 14332 1860 14333
spec 19399 19379 19400
subst 19384 19386 19368 19397 19401
* 5 8672
* 272 8672
+ 19403 19404
* 17 18706
* 589 18706
+ 19406 19407
= 19408 1
+ 19378 19404
+ 19381 19407
= 19411 19398
= 19407 1
+ 1273 1128
+ 9858 8500
= 19415 1
+ 4851 1128
+ 927 8500
= 19418 4831
spec 14052 117 14053
refl 19417
law 19421
subst 19419 1128 874 19420 19422
+ 1 8500
= 19415 19424
refl 19414
law 19426
subst 19425 1273 4851 14054 19427
subst 19416 19417 19379 19423 19428
* 589 8
+ 9858 1544
= 19430 19431
* 596 8
* 596 5
+ 19434 3630
= 19433 19435
all 19436
spec 74 272 2009
spec 19437 1 19438
spec 19432 117 19439
subst 19413 19414 19379 19429 19440
refl 19410
law 19442
subst 19412 19404 19379 19441 19443
+ 1 19407
= 19408 19445
= 19406 1
+ 59 1860
+ 69 7830
= 19449 16389
refl 19448
law 19451
subst 19450 59 64 15589 19452
spec 13619 1 13620
spec 72 117 19454
subst 19447 19448 19378 19453 19455
refl 19405
law 19457
subst 19446 19403 19378 19456 19458
subst 19409 19410 19380 19444 19459
* 19375 1
+ 70 1544
= 19461 19462
* 140 1
+ 331 59
= 19464 19465
all 19466
spec 80 5 2009
spec 19467 272 19468
spec 19463 8672 19469
subst 19377 19405 19380 19460 19470
subst 19377 19380 19368 19402 19471
* 19373 118
* 19375 8721
= 19474 19461
refl 19473
law 19476
subst 19475 118 8672 18784 19477
* 1 8721
= 19370 19479
spec 3241 5 3242
refl 19369
law 19482
subst 19480 552 19373 19481 19483
subst 19372 19473 19374 19478 19484
subst 19372 19374 19368 19472 19485
subst 19371 19369 19368 19486 19483
+ 4851 1860
+ 64 19488
+ 874 19489
+ 927 7830
+ 7157 19491
+ 9982 19492
= 19493 1
+ 874 19488
+ 64 19495
+ 9982 19491
+ 7157 19497
= 19498 14222
= 19497 1
+ 874 1860
+ 4851 19501
+ 9982 7830
+ 927 19503
= 19504 4831
+ 9982 1
+ 1 9982
= 19506 19507
spec 15 874 2009
spec 19508 1860 19509
refl 19502
law 19511
subst 19505 19501 19366 19510 19512
+ 9982 4831
+ 927 19506
= 19514 19515
+ 10009 8
+ 10009 1
+ 5 19518
= 19517 19519
all 19520
spec 34 874 2009
spec 19521 4851 19522
spec 19516 1860 19523
subst 19500 19502 19367 19513 19524
refl 19496
law 19526
subst 19499 19495 19367 19525 19527
+ 9982 14222
+ 7157 19506
= 19529 19530
spec 19521 64 19522
spec 19531 19488 19532
subst 19494 19496 19368 19528 19533
* 552 1
+ 1860 19535
+ 874 19536
+ 9982 19356
= 19538 19506
= 19356 1
+ 64 4851
+ 1860 19541
+ 7157 927
+ 7830 19543
= 19544 1
+ 1860 4851
+ 64 19546
+ 7830 927
+ 7157 19548
= 19549 14222
spec 16390 4851 16391
refl 19547
law 19552
subst 19550 19546 19488 19551 19553
spec 18807 4851 18808
subst 19545 19547 19489 19554 19555
= 19356 15529
= 19355 1
* 19373 1
* 19375 5
= 19560 1
+ 59 1273
+ 69 9858
= 19563 1
+ 64 1273
+ 7157 9858
= 19566 14222
refl 19565
law 19568
subst 19567 1273 4851 14054 19569
= 19563 14058
refl 19562
law 19572
subst 19571 59 64 15589 19573
subst 19564 19565 19541 19570 19574
spec 19463 1 19469
subst 19561 19562 19541 19575 19576
= 19355 64
refl 19535
law 19579
subst 19578 552 19373 19481 19580
subst 19558 19559 19541 19577 19581
refl 19536
law 19583
subst 19557 19535 19541 19582 19584
subst 19540 19542 19489 19556 19585
refl 19537
law 19587
subst 19539 19536 19489 19586 19588
+ 1 19356
= 19357 19590
+ 1128 19536
refl 19592
law 19593
subst 19591 1128 874 19420 19594
subst 19365 19537 19490 19589 19595
subst 19365 19490 19368 19534 19596
subst 19365 19368 19369 19487 19597
subst 19359 118 17 19364 19598
subst 19349 552 132 19354 19599
mp 19345 19346 19600
intro 19601
mp 19342 2009 19602
intro 19603
gen 19604
mp 121 2009 19605
intro 19606
dne 19607
mp 19337 2009 19608
intro 19609
gen 19610
mp 136 2009 19611
intro 19612
dne 19613
intro 19614
intro 19615
gen 19616
gen 19617
gen 19618
gen 19619
mp 163 19332 19620
intro 19621
+ 8638 1
= 19623 138
imp 19624 89
all 19625
imp 19626 89
+ 1131 1
= 19628 8638
imp 19629 89
all 19630
imp 19631 89
+ 8638 8
= 19633 138
spec 19630 8 2009
+ 1131 18
= 19636 8672
+ 13399 1
= 19636 19638
= 19636 1
+ 5 8698
+ 1 19641
+ 552 118
+ 13399 8721
= 1 19644
= 19644 1
+ 19373 8672
+ 19375 18706
= 19648 1
+ 1 8698
+ 5 19650
spec 32 8698 13841
+ 272 8672
+ 5 19653
+ 589 18706
+ 17 19655
= 19656 25
= 19655 1
+ 1 8638
+ 5 1131
= 19660 8
spec 3241 117 3242
refl 19659
law 19663
subst 19661 8638 8698 19662 19664
+ 596 8
+ 5 2150
= 19666 19667
all 19668
spec 34 272 2009
spec 19669 1 19670
spec 8663 117 19671
subst 19658 19659 19650 19665 19672
refl 19654
law 19674
subst 19657 19653 19650 19673 19675
+ 19375 1
+ 17 1493
= 19677 19678
spec 13509 272 13510
spec 19679 8672 19680
subst 19649 19654 19651 19676 19681
subst 19649 19651 19642 19652 19682
+ 19373 118
+ 19375 8721
= 19685 19677
refl 19684
law 19687
subst 19686 118 8672 18784 19688
+ 1 8721
= 19644 19690
refl 19643
law 19692
subst 19691 552 19373 19481 19693
subst 19646 19684 19647 19689 19694
subst 19646 19647 19642 19683 19695
subst 19645 19643 19642 19696 19693
+ 8698 13
+ 132 589
+ 19699 13560
= 19700 1
+ 1 19373
+ 117 19702
+ 5 19375
+ 132 19704
= 19705 1
+ 117 19373
+ 1 19707
+ 132 19375
+ 5 19709
= 19710 8
+ 132 25
= 19712 19284
spec 13983 5 13984
spec 19713 272 19714
refl 19708
law 19716
subst 19711 19707 19641 19715 19717
spec 8707 19373 13991
subst 19706 19708 19642 19718 19719
+ 272 13
+ 117 19721
+ 589 13560
+ 132 19723
= 19724 133
= 19723 1
+ 1 552
+ 5 13399
= 19728 8
refl 19727
law 19730
subst 19729 552 19373 19481 19731
spec 8663 5 19671
subst 19726 19727 19702 19732 19733
refl 19722
law 19735
subst 19725 19721 19702 19734 19736
+ 19699 1
+ 132 1493
= 19738 19739
+ 552 1
= 19741 13980
all 19742
spec 23 117 2009
spec 19743 272 19744
spec 19740 13 19745
subst 19701 19722 19703 19737 19746
subst 19701 19703 19642 19720 19747
+ 8698 8
+ 19699 18
= 19750 19738
refl 19749
law 19752
subst 19751 8 13 13783 19753
+ 1 18
= 19636 19755
refl 19633
law 19757
subst 19756 8638 8698 19662 19758
subst 19640 19749 19698 19754 19759
subst 19640 19698 19642 19748 19760
subst 19640 19642 19643 19697 19761
subst 19639 118 17 19364 19762
subst 19637 552 132 19354 19763
mp 19634 19635 19764
intro 19765
mp 19632 2009 19766
intro 19767
gen 19768
mp 121 2009 19769
intro 19770
dne 19771
mp 19627 2009 19772
intro 19773
gen 19774
mp 136 2009 19775
intro 19776
dne 19777
intro 19778
intro 19779
gen 19780
gen 19781
gen 19782
gen 19783
mp 150 19622 19784
intro 19785
= 8705 17
spec 6553 8 2009
+ 272 18
= 19789 1
= 19789 13
= 1 11089
subst 19792 8721 117 2009 11207
subst 2032 117 8721 19793 3604
+ 1 18706
+ 11089 5
= 1 19796
= 19796 1
+ 11371 5
= 19799 1
+ 5 12403
spec 32 132 13841
+ 17 552
= 19803 25
spec 2662 1 2663
refl 8706
law 19806
subst 19804 133 12403 19805 19807
+ 11371 1
+ 17 1334
= 19809 19810
spec 13509 132 13510
spec 19811 1 19812
subst 19800 8706 19801 19808 19813
subst 19800 19801 19795 19802 19814
= 19796 13
spec 2662 5 2663
refl 8722
law 19818
subst 19816 8721 18706 19817 19819
subst 19798 19306 19795 19815 19820
subst 19797 8722 19795 19821 19819
+ 132 13
+ 272 13560
= 19824 1
+ 5 11089
= 19826 8
refl 19690
law 19828
subst 19827 8721 18706 19817 19829
spec 8664 1 8665
spec 13982 5 19831
subst 19825 19690 19795 19830 19832
= 19789 1334
refl 8705
law 19835
subst 19834 8 13 13783 19836
subst 19790 19823 19795 19833 19837
subst 19790 19795 8722 19822 19838
subst 19791 8721 117 19794 19839
subst 19790 118 17 19364 19840
mp 19787 19788 19841
intro 19842
mp 6555 2009 19843
intro 19844
gen 19845
mp 121 2009 19846
intro 19847
dne 19848
mp 1319 2009 19849
intro 19850
gen 19851
mp 121 2009 19852
intro 19853
dne 19854
intro 19855
intro 19856
gen 19857
gen 19858
gen 19859
mp 131 19786 19860
intro 19861
= 16101 1
spec 111 0 2009
= 8428 1
subst 19865 5 1 2009 16105
mp 19863 19864 19866
intro 19867
intro 19868
gen 19869
gen 19870
mp 116 19862 19871
intro 19872
= 16126 198
spec 105 51 2009
= 1 6
subst 19876 198 309 16145 19099
subst 16130 309 198 19877 16128
mp 19874 19875 19878
intro 19879
gen 19880
mp 108 19873 19881
intro 19882
spec 100 1 2009
spec 3 1 2009
mp 3 19884 19885
intro 19886
gen 19887
mp 103 19883 19888
intro 19889
= 16131 1
spec 95 0 2009
mp 19891 19892 16135
intro 19893
gen 19894
mp 98 19890 19895
intro 19896
spec 90 1 2009
mp 56 19898 14116
intro 19899
gen 19900
mp 93 19897 19901
intro 19902
* 69 198
* 17 226
= 19904 19905
imp 84 19906
all 19907
* 59 0
* 1 0
* 5 19910
= 19909 19911
ind 84
* 69 0
= 19914 1
* 5 0
= 6074 70
= 1 19916
mul0 1
law 19919
refl 19910
law 19921
subst 19918 19910 0 19920 19922
refl 19916
law 19924
subst 19917 0 19910 19923 19925
= 1 6074
mul0 5
law 19928
subst 19927 19916 0 19929 19925
subst 3226 19916 19911 19926 19930
mul0 59
law 19932
subst 19915 0 19911 19931 19933
mp 19912 19913 19934
* 426 6
= 19936 1
+ 82 69
* 426 5
+ 19939 426
= 19940 1
+ 83 69
+ 16793 426
= 19943 1
+ 59 5
* 17 19945
+ 69 17
* 117 19947
= 19948 331
= 1 18680
mulS 5 1
law 19951
refl 226
law 19953
subst 19950 226 19945 19952 19954
refl 19946
law 19956
subst 19949 19945 226 19955 19957
= 1 19948
+ 69 1
* 117 19960
+ 16793 331
= 19961 19962
spec 14398 59 14399
spec 19963 5 19964
subst 19959 19946 19942 19965 19957
subst 19944 19946 19905 19958 19966
= 19940 15888
refl 19938
law 19969
subst 19968 82 83 2009 19970
subst 19941 19942 19905 19967 19971
mulS 69 1
law 19973
subst 19937 19938 19905 19972 19974
intro 19975
gen 19976
mp 19908 19935 19977
gen 19978
gen 19979
mp 87 19903 19980
intro 19981
+ 117 17
* 19983 5
= 19984 1
* 1 18
* 5 19983
= 19987 1
+ 1369 64
+ 1860 7157
= 19990 1
+ 70 64
+ 153 7157
= 19993 6026
spec 66 1 2009
spec 65 5 19995
refl 19992
law 19997
subst 19994 64 59 19996 19998
= 19990 18760
spec 65 17 19995
refl 19989
law 20002
subst 20000 1369 70 20001 20003
subst 19991 19992 77 19999 20004
* 5 118
+ 1860 59
= 20006 20007
spec 73 17 13655
spec 20008 5 20009
subst 19988 19989 77 20005 20010
* 19983 1
* 1 19983
= 20012 20013
spec 66 18 2009
spec 20014 1 20015
subst 19985 19986 77 20011 20016
gen 20017
gen 20018
gen 20019
mp 81 19982 20020
intro 20021
* 17 18885
+ 69 225
= 20023 20024
imp 72 20025
all 20026
* 5 16131
+ 59 19916
= 20028 20029
ind 72
* 17 16101
= 20032 1
= 69 1
+ 59 0
+ 69 0
= 20036 19960
refl 20035
law 20038
subst 20037 0 19916 19930 20039
= 1 20036
add0 59
law 20042
subst 20041 20035 59 20043 20039
subst 20034 20035 20029 20040 20044
= 20032 70
refl 20028
law 20047
subst 20046 16131 1 16135 20048
subst 20033 59 20029 20045 20049
mp 20030 20031 20050
* 117 18901
= 20052 1
* 17 9
* 117 18899
= 20055 1
+ 68 17
* 117 18
+ 20058 117
= 20059 1
+ 71 17
+ 426 153
+ 20062 117
= 20063 1
+ 70 17
+ 69 20065
+ 153 117
+ 426 20067
+ 426 1
= 20068 20069
mulS 17 1
law 20071
subst 18601 225 20065 20072 18603
refl 20066
law 20074
subst 20070 20065 225 20073 20075
+ 20062 1
+ 426 6026
= 20077 20078
+ 7828 5
+ 20080 1
+ 7828 8
= 20081 20082
all 20083
spec 23 69 2009
spec 20084 70 20085
spec 20079 17 20086
subst 20064 20066 20024 20076 20087
= 20059 8672
refl 20057
law 20090
subst 20089 68 71 2009 20091
subst 20060 20061 20024 20088 20092
mulS 17 8
law 20094
subst 20056 20057 20024 20093 20095
= 20052 331
refl 20023
law 20098
subst 20097 18885 9 18904 20099
subst 20053 20054 20024 20096 20100
intro 20101
gen 20102
mp 20027 20051 20103
gen 20104
gen 20105
mp 75 20022 20106
intro 20107
= 226 17653
imp 65 20109
all 20110
= 19910 48
ind 65
= 19916 1
subst 6011 48 0 6009 6013
subst 20114 0 48 20115 19920
mp 20112 20113 20116
= 18680 1
= 19947 1
+ 64 5
* 6 17
= 1 20121
spec 62 1 2009
spec 61 5 20123
refl 17653
law 20125
subst 20122 17653 20120 20124 20126
= 19947 42
refl 19945
law 20129
subst 20128 59 64 2009 20130
subst 20119 20120 17653 20127 20131
subst 20118 19945 17653 20132 19952
intro 20133
gen 20134
mp 20111 20117 20135
gen 20136
mp 67 20108 20137
intro 20138
* 6 198
+ 226 198
= 20140 20141
imp 61 20142
all 20143
+ 19910 0
= 17776 20145
ind 61
= 17780 1
+ 19916 0
= 1 20149
add0 19910
law 20151
refl 20145
law 20153
subst 20150 20145 19910 20152 20154
subst 3226 19910 20145 20155 19923
subst 20148 0 20145 20156 17784
mp 20146 20147 20157
* 173 6
= 20159 1
+ 16354 173
= 20161 1
+ 60 6
+ 69 5
+ 20164 173
= 20165 1
+ 60 5
s 20167
+ 20164 17
s 20169
= 20170 1
+ 19945 1
s 20172
+ 19947 5
s 20174
= 20175 1
+ 19945 198
+ 19947 6
= 20178 19124
refl 20177
law 20180
subst 20179 19945 226 19955 20181
= 1 20178
addS 19945 1
law 20184
subst 20183 20177 20173 20185 20181
subst 20176 20177 20141 20182 20186
= 20170 198
+ 20164 1
+ 19960 5
= 20189 20190
+ 522 1
+ 20069 5
= 20192 20193
all 20194
spec 29 59 2009
spec 20195 1 20196
spec 20191 5 20197
refl 20168
law 20199
subst 20188 20167 20172 20198 20200
subst 20171 20173 20141 20187 20201
addS 60 5
law 20203
subst 20166 20168 20141 20202 20204
= 20161 19128
subst 20206 58 60 2009 17904
subst 20162 20163 20141 20205 20207
mulS 6 1
law 20209
subst 20160 17902 20141 20208 20210
intro 20211
gen 20212
mp 20144 20158 20213
gen 20214
mp 63 20139 20215
intro 20216
* 51 198
= 20218 198
imp 56 20219
all 20220
* 51 0
= 20222 0
ind 56
mul0 51
law 20225
mp 20223 20224 20226
* 51 6
= 20228 1
+ 55 51
+ 238 51
= 20231 1
+ 55 0
s 20233
+ 238 0
s 20235
= 20236 1
s 55
= 239 198
refl 20238
law 20240
subst 20239 55 1 2009 20241
= 20236 198
add0 55
law 20244
refl 20234
law 20246
subst 20243 20233 55 20245 20247
subst 20237 20238 198 20242 20248
addS 55 0
law 20250
subst 20232 20234 198 20249 20251
mulS 51 1
law 20253
subst 20229 20230 198 20252 20254
intro 20255
gen 20256
mp 20221 20227 20257
mp 57 20217 20258
intro 20259
= 13602 1
+ 19910 1
+ 19916 5
= 20263 1
= 20263 13
refl 20262
law 20266
subst 20265 19910 0 19920 20267
subst 20264 2 1 19885 20268
mulS 1 0
law 20270
subst 20261 20262 1 20269 20271
gen 20272
mp 54 20260 20273
intro 20274
* 0 198
= 20276 0
imp 49 20277
all 20278
* 0 0
= 20280 0
ind 49
mul0 0
law 20283
mp 20281 20282 20284
* 0 6
= 20286 1
+ 48 0
+ 6010 0
= 20289 1
add0 48
law 20291
subst 20290 48 0 2009 20292
mulS 0 1
law 20294
subst 20287 20288 0 20293 20295
intro 20296
gen 20297
mp 20279 20285 20298
mp 50 20275 20299
intro 20300
= 118 25
imp 20302 9134
= 133 8
imp 20304 3444
all 20305
spec 40 17 2009
spec 20306 5 20307
spec 20303 1 20308
= 140 1
= 19181 1
spec 14 5 16127
subst 20311 13 8 20312 2009
subst 20310 42 8 20313 19217
mp 36 20309 20314
intro 20315
gen 20316
gen 20317
gen 20318
mp 47 20301 20319
intro 20320
+ 17 198
= 20322 18885
imp 20323 37
imp 38 20324
all 20325
= 16101 16131
imp 20327 109
ind 38
subst 19865 16131 1 16135 2009
subst 2010 16101 1 20330 19140
intro 20331
mp 20328 20329 20332
= 19176 9
inj 25 8
law 20335
+ 117 6
= 20337 1
subst 20338 18885 9 18904 2009
= 1 20337
addS 17 1
law 20341
refl 20322
law 20343
subst 20340 20322 19176 20342 20344
subst 19179 20322 9 20339 20345
mp 20334 20336 20346
mp 36 2009 20347
intro 20348
intro 20349
gen 20350
mp 20326 20333 20351
gen 20352
gen 20353
mp 41 20321 20354
intro 20355
+ 117 18
= 20357 1
+ 19983 5
= 20359 1
+ 13560 1
+ 17 117
+ 20362 1
= 20363 14249
spec 13509 17 13510
spec 20364 1 20365
= 20359 13
spec 8673 5 8674
refl 19
law 20369
subst 20367 18 13560 20368 20370
subst 20360 20361 31 20366 20371
= 1 20359
+ 19983 1
= 20374 14248
spec 8724 5 8725
spec 20375 1 20376
subst 20373 19 20 20377 20370
subst 20358 19 31 20372 20378
gen 20379
gen 20380
gen 20381
mp 35 20356 20382
intro 20383
+ 17 13
+ 140 17
= 1 20386
spec 8724 1 8725
spec 13508 5 20388
refl 26
law 20390
subst 20387 26 20385 20389 20391
= 20357 118
refl 20
law 20394
subst 20393 8 13 13783 20395
subst 20358 20385 26 20392 20396
subst 20360 20 26 20397 20377
gen 20398
gen 20399
gen 20400
mp 30 20384 20401
intro 20402
+ 18 198
+ 17 18885
= 20404 20405
imp 21 20406
all 20407
+ 8 0
+ 5 16131
= 20409 20410
ind 21
+ 18 0
= 20413 1
= 18 25
= 1 16101
refl 16131
law 20417
subst 20416 16131 1 16135 20418
refl 8
law 20420
subst 20415 1 16131 20419 20421
add0 8
law 20423
subst 20414 8 20410 20422 20424
mp 20411 20412 20425
+ 19983 6
= 20427 1
s 19
s 20359
= 20430 1
s 20
s 20357
= 20433 1
+ 17 9
+ 117 18899
= 20436 118
refl 20435
law 20438
subst 20437 9 18885 18907 20439
= 1 20436
addS 17 8
law 20442
subst 20441 20435 20432 20443 20439
subst 20434 20435 20405 20440 20444
= 20430 198
refl 20429
law 20447
subst 20446 19 20 2009 20448
subst 20431 20432 20405 20445 20449
addS 18 1
law 20451
subst 20428 20429 20405 20450 20452
intro 20453
gen 20454
mp 20408 20426 20455
gen 20456
gen 20457
mp 24 20403 20458
intro 20459
= 18885 16073
imp 14 20461
all 20462
= 16131 2
ind 14
+ 0 5
= 1 20466
refl 2
law 20468
subst 20467 2 1 19885 20469
subst 19863 1 2 20470 16135
mp 20464 20465 20471
s 13
= 1 16076
spec 11 1 2009
spec 10 5 20475
subst 20474 16073 20473 20476 16147
= 18899 198
refl 9
law 20479
subst 20478 8 13 2009 20480
subst 18900 20473 16073 20477 20481
subst 19136 9 16073 20482 18904
intro 20483
gen 20484
mp 20463 20472 20485
gen 20486
mp 16 20460 20487
intro 20488
+ 6 198
s 18885
= 20490 20491
imp 10 20492
all 20493
+ 198 0
= 20495 16132
ind 10
+ 6 0
= 20498 1
subst 19080 1 16131 20419 19099
add0 198
law 20501
subst 20499 198 16132 20500 20502
mp 20496 20497 20503
+ 173 6
= 20505 1
s 7
s 16079
= 20508 1
s 9
s 18899
= 20511 198
refl 20510
law 20513
subst 20512 9 18885 18907 20514
= 20508 198
refl 20507
law 20517
subst 20516 7 9 2009 20518
subst 20509 20510 20491 20515 20519
addS 6 1
law 20521
subst 20506 20507 20491 20520 20522
intro 20523
gen 20524
mp 20494 20504 20525
gen 20526
mp 12 20489 20527
intro 20528
+ 0 198
= 20530 198
imp 3 20531
all 20532
+ 0 0
= 20534 0
ind 3
add0 0
law 20537
mp 20535 20536 20538
+ 0 6
= 20540 1
s 2
s 20466
= 20543 198
refl 20542
law 20545
subst 20544 2 1 2009 20546
addS 0 1
law 20548
subst 20541 20542 198 20547 20549
intro 20550
gen 20551
mp 20533 20539 20552
mp 4 20529 20553"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 15
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 15 result10
    (link Peanis.Theory.pa target part10.rest 9 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((n6 + n7) = n1) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n1) + n7) = (n6 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((n1 + (Nat.succ 0)) = 0) → (n3 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = (n1 + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → ((((n1 + (Nat.succ 0)) = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, (((n2 + n6) = n3) → False)) → False) → (n4 = n3)) → ((((∀ n6 : Nat, (((n3 + n6) = n2) → False)) → False) → (n4 = n2)) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → ((((((n1 + (Nat.succ 0)) = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n1 + (Nat.succ 0))) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((n6 + n7) = (n1 + (Nat.succ 0))) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ (n1 + (Nat.succ 0))) + n7) = (n6 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n4 = n5)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, ((n6 + n7) = n1)) ∧ (∃ n7 : Nat, (((Nat.succ n1) + n7) = (n6 * n0)))))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n3 = 0)) ∧ ((((n1 + (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)))))))) ∧ ((n7 * n6) = (n1 + (Nat.succ 0))))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → ((((n1 + (Nat.succ 0)) = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → ((((∃ n6 : Nat, ((n2 + n6) = n3)) → (n4 = n3)) ∧ ((∃ n6 : Nat, ((n3 + n6) = n2)) → (n4 = n2))) → ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n5 = 0)) ∧ ((((n1 + (Nat.succ 0)) = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n1 + (Nat.succ 0)))) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, ((n6 + n7) = (n1 + (Nat.succ 0)))) ∧ (∃ n7 : Nat, (((Nat.succ (n1 + (Nat.succ 0))) + n7) = (n6 * n0)))))))))) → (n4 = n5)))))))))))) :=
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
