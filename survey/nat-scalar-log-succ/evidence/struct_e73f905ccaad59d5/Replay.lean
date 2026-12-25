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
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
s 1
s 5
+ 6 0
= 7 5
imp 8 3
all 9
imp 10 3
v n1
= 12 1
imp 11 13
v n2
= 15 1
imp 16 13
= 7 6
imp 18 3
all 19
imp 20 3
+ 5 0
v n3
= 22 23
imp 24 3
all 25
imp 26 3
* 5 12
s 28
= 7 29
imp 30 3
all 31
imp 32 3
* 0 29
+ 34 5
= 15 35
imp 36 3
all 37
imp 38 3
imp 39 3
imp 33 40
imp 41 3
s 15
+ 43 0
v n7
= 44 45
imp 46 3
all 47
imp 48 3
s 12
+ 50 0
* 43 23
s 52
= 51 53
imp 54 3
all 55
imp 56 3
v n4
* 0 53
+ 59 12
= 58 60
imp 61 3
all 62
imp 63 3
imp 64 3
imp 57 65
imp 66 3
* 12 6
s 68
+ 69 0
s 43
* 71 23
s 72
= 70 73
imp 74 3
all 75
imp 76 3
* 0 73
+ 78 68
= 58 79
imp 80 3
all 81
imp 82 3
imp 83 3
imp 77 84
imp 85 3
imp 67 86
imp 49 87
all 88
all 89
s 23
+ 91 0
v n5
s 93
* 94 12
s 95
= 92 96
imp 97 3
all 98
imp 99 3
* 0 96
+ 101 23
= 15 102
imp 103 3
all 104
imp 105 3
imp 106 3
imp 100 107
imp 108 3
imp 109 3
imp 90 110
imp 111 3
imp 112 3
imp 42 113
imp 114 3
imp 115 3
all 116
imp 117 3
imp 118 3
all 119
imp 120 3
+ 12 0
= 122 58
imp 123 3
all 124
imp 125 3
s 58
+ 127 0
= 128 68
imp 129 3
all 130
imp 131 3
imp 132 3
imp 126 133
imp 134 3
imp 135 3
imp 121 136
imp 137 3
imp 138 3
all 139
imp 140 3
imp 27 141
imp 21 142
imp 143 3
imp 17 144
imp 145 3
imp 146 3
imp 14 147
imp 148 3
+ 23 5
= 150 1
imp 151 13
* 0 12
+ 58 5
= 153 154
imp 155 3
imp 121 156
imp 157 3
imp 158 3
all 159
imp 160 3
imp 151 3
* 6 0
= 163 12
imp 164 3
all 165
imp 166 3
imp 167 3
imp 162 168
imp 21 169
imp 170 3
imp 161 171
imp 172 3
imp 173 3
imp 152 174
imp 175 3
imp 176 3
imp 14 177
imp 178 3
imp 179 3
all 180
imp 181 3
= 12 0
imp 182 183
imp 149 184
all 185
all 186
imp 187 3
imp 4 188
all 189"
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
imp 178 113
all 236
all 237
s 51
+ 239 1
* 51 5
s 241
= 240 242
imp 243 89
all 244
imp 245 89
* 1 242
+ 247 51
= 17 248
imp 249 89
all 250
imp 251 89
imp 252 89
imp 246 253
imp 254 89
= 174 0
imp 256 89
all 257
imp 258 89
* 173 117
s 260
= 7 261
imp 262 89
all 263
imp 264 89
* 1 261
+ 266 5
= 132 267
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
v n5
* 5 275
s 276
+ 277 1
s 173
* 279 117
s 280
= 278 281
imp 282 89
all 283
imp 284 89
* 1 281
+ 286 276
= 132 287
imp 288 89
all 289
imp 290 89
imp 291 89
imp 285 292
imp 293 89
imp 274 294
imp 259 295
all 296
all 297
imp 255 89
imp 298 299
imp 300 89
imp 301 89
imp 255 302
imp 303 89
imp 304 89
all 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
s 132
+ 312 1
= 313 117
imp 314 89
all 315
imp 316 89
+ 51 1
= 318 17
imp 319 89
all 320
imp 321 89
s 151
+ 323 1
= 324 153
imp 325 89
all 326
imp 327 89
imp 113 328
imp 322 329
imp 317 330
all 331
all 332
all 333
all 334
= 7 17
imp 336 89
all 337
imp 338 89
imp 205 339
all 340
all 341
= 318 6
imp 343 89
all 344
imp 345 89
all 346
= 318 5
imp 348 89
all 349
imp 350 89
= 318 69
imp 352 89
all 353
imp 354 89
imp 351 355
imp 322 356
all 357
all 358
* 117 1
= 360 17
imp 361 89
all 362
imp 363 89
= 360 69
imp 365 89
all 366
imp 367 89
imp 364 368
all 369
all 370
all 371
= 25 69
imp 373 89
all 374
imp 375 89
imp 351 376
all 377
all 378
= 8 117
imp 380 89
all 381
imp 382 89
= 59 17
imp 384 89
all 385
imp 386 89
imp 383 387
imp 351 388
all 389
imp 126 89
imp 390 391
imp 392 89
imp 393 89
imp 351 394
imp 395 89
imp 396 89
all 397
imp 398 89
all 399
all 400
s 117
= 7 402
imp 403 89
all 404
imp 405 89
* 402 1
+ 407 5
= 408 17
imp 409 89
all 410
imp 411 89
imp 412 89
imp 406 413
imp 414 89
imp 415 89
all 416
imp 417 89
all 418
all 419
* 261 1
+ 421 5
= 422 132
imp 423 89
all 424
imp 425 89
imp 426 89
imp 265 427
imp 428 89
imp 429 274
all 430
all 431
all 432
all 433
imp 274 89
all 435
imp 436 89
all 437
all 438
all 439
imp 351 202
all 441
* 5 5
* 5 443
s 444
= 58 445
imp 446 89
all 447
imp 448 89
imp 351 449
all 450
* 117 17
* 452 59
* 153 70
= 453 454
all 455
all 456
all 457
all 458
= 318 132
imp 460 89
all 461
imp 462 89
= 8 132
imp 464 89
all 465
imp 466 89
= 59 275
imp 468 89
all 469
imp 470 89
imp 467 471
imp 351 472
all 473
= 25 117
imp 475 89
all 476
imp 477 89
* 173 275
s 479
* 480 5
* 402 275
s 482
* 483 1
s 484
= 481 485
imp 486 89
all 487
imp 488 89
imp 489 89
all 490
imp 491 89
imp 339 492
imp 478 493
imp 474 494
imp 463 495
all 496
all 497
all 498
all 499
s 70
* 5 501
+ 502 1
* 17 503
s 504
s 69
* 506 501
= 505 507
all 508
all 509
all 510
= 59 117
imp 512 89
all 513
imp 514 89
imp 209 515
imp 351 516
all 517
= 7 117
imp 519 89
all 520
imp 521 89
* 6 132
s 523
* 524 1
* 402 132
s 526
* 527 17
s 528
= 525 529
imp 530 89
all 531
imp 532 89
imp 522 533
all 534
imp 535 89
all 536
imp 537 89
imp 518 538
imp 322 539
all 540
all 541
s 407
+ 452 5
* 543 544
+ 17 545
* 1 544
+ 547 17
* 548 402
+ 549 5
= 546 550
all 551
all 552
all 553
all 554
= 174 527
imp 556 89
all 557
imp 558 89
* 1 527
+ 560 17
= 275 561
imp 562 89
all 563
imp 564 89
imp 565 89
imp 559 566
imp 567 89
* 527 1
= 569 5
imp 570 89
all 571
imp 572 89
+ 275 5
= 574 561
imp 575 89
all 576
imp 577 89
imp 578 89
imp 559 579
imp 580 89
imp 573 581
imp 568 582
all 583
all 584
all 585
all 586
all 587
= 318 117
imp 589 89
all 590
imp 591 89
= 59 132
imp 593 89
all 594
imp 595 89
imp 383 596
imp 351 597
all 598
= 5 561
imp 600 89
all 601
imp 602 89
imp 603 89
imp 559 604
imp 605 89
= 174 275
imp 607 89
all 608
imp 609 89
v n6
* 173 611
s 612
= 7 613
imp 614 89
all 615
imp 616 89
v n7
* 1 613
+ 619 5
= 618 620
imp 621 89
all 622
imp 623 89
imp 624 89
imp 617 625
imp 626 89
= 117 620
imp 628 89
all 629
imp 630 89
imp 631 89
imp 617 632
imp 633 89
imp 627 634
imp 610 635
all 636
all 637
imp 638 89
imp 606 639
imp 640 89
imp 641 89
all 642
imp 643 89
imp 383 644
imp 599 645
imp 592 646
all 647
all 648
all 649
all 650
imp 274 467
all 652
all 653
all 654
all 655
s 275
= 313 657
imp 658 89
all 659
imp 660 89
* 312 5
+ 662 117
= 663 275
* 312 1
+ 665 17
= 666 275
imp 667 209
imp 664 668
imp 661 669
all 670
all 671
all 672
all 673
all 674
all 675
= 174 402
imp 677 89
all 678
imp 679 89
+ 407 17
= 681 132
imp 682 89
all 683
imp 684 89
imp 685 89
imp 680 686
imp 687 89
= 408 132
imp 689 89
all 690
imp 691 89
imp 692 89
imp 406 693
imp 694 89
imp 695 109
imp 688 696
all 697
all 698
all 699
all 700
imp 274 429
all 702
all 703
all 704
all 705
= 7 527
imp 707 89
all 708
imp 709 89
+ 560 5
= 275 711
imp 712 89
all 713
imp 714 89
imp 715 89
imp 710 716
imp 717 89
imp 718 109
imp 568 719
all 720
all 721
all 722
all 723
all 724
= 133 5
imp 726 89
all 727
imp 728 89
* 173 132
s 730
= 7 731
imp 732 89
all 733
imp 734 89
* 1 731
+ 736 5
= 117 737
imp 738 89
all 739
imp 740 89
imp 741 89
imp 735 742
imp 743 89
imp 627 744
imp 610 745
all 746
all 747
imp 748 89
all 749
imp 750 89
imp 729 751
imp 390 752
imp 351 753
all 754
all 755
all 756
all 757
+ 402 1
s 662
= 759 760
imp 761 89
all 762
imp 763 89
* 1 760
+ 765 117
= 17 766
imp 767 89
all 768
imp 769 89
imp 770 89
imp 764 771
imp 772 89
= 174 611
imp 774 89
all 775
imp 776 89
* 173 618
s 778
= 7 779
imp 780 89
all 781
imp 782 89
v n8
* 1 779
+ 785 5
= 784 786
imp 787 89
all 788
imp 789 89
imp 790 89
imp 783 791
imp 792 89
imp 793 274
imp 777 794
all 795
all 796
imp 797 89
imp 773 798
imp 799 89
imp 800 89
all 801
imp 802 89
imp 803 89
all 804
imp 805 89
all 806
all 807
all 808
all 809
* 173 784
s 811
= 7 812
imp 813 89
all 814
imp 815 89
v n9
* 1 812
+ 818 5
= 817 819
imp 820 89
all 821
imp 822 89
imp 823 89
imp 816 824
imp 825 89
imp 826 627
imp 610 827
all 828
all 829
= 174 117
imp 831 89
all 832
imp 833 89
= 275 737
imp 835 89
all 836
imp 837 89
imp 838 89
imp 735 839
imp 840 89
imp 841 627
imp 834 842
imp 830 843
all 844
all 845
all 846
all 847
all 848
all 849
all 850
* 5 618
s 852
+ 853 1
= 854 281
imp 855 89
all 856
imp 857 89
+ 286 852
= 132 859
imp 860 89
all 861
imp 862 89
imp 863 89
imp 858 864
imp 865 89
imp 274 866
imp 777 867
all 868
all 869
imp 773 89
imp 870 871
imp 872 89
imp 873 89
imp 255 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
s 611
= 174 883
imp 884 89
all 885
imp 886 89
imp 887 867
all 888
all 889
* 117 275
s 891
+ 892 1
s 312
* 894 5
s 895
= 893 896
imp 897 89
all 898
imp 899 89
* 1 896
+ 901 891
= 17 902
imp 903 89
all 904
imp 905 89
imp 906 89
imp 900 907
imp 908 89
imp 909 89
imp 890 910
imp 911 89
imp 912 89
imp 255 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 882 921
all 922
all 923
all 924
= 133 51
imp 926 89
all 927
imp 928 89
= 5 0
imp 929 930
= 17 0
imp 932 930
= 174 618
imp 934 89
all 935
imp 936 89
* 5 817
s 938
+ 939 1
= 940 281
imp 941 89
all 942
imp 943 89
+ 286 938
= 132 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 274 952
imp 937 953
all 954
all 955
* 657 5
s 957
= 759 958
imp 959 89
all 960
imp 961 89
* 1 958
+ 963 117
= 17 964
imp 965 89
all 966
imp 967 89
imp 968 89
imp 962 969
imp 970 89
imp 971 89
imp 956 972
imp 973 89
imp 974 89
imp 255 975
imp 976 89
imp 977 89
all 978
imp 979 89
imp 980 89
all 981
imp 982 89
= 64 117
imp 984 89
imp 983 985
imp 986 89
imp 987 89
all 988
imp 989 89
= 240 132
imp 991 89
all 992
imp 993 89
imp 932 89
* 132 1
= 996 5
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 994 1002
imp 1003 89
imp 990 1004
imp 1005 89
imp 1006 89
imp 933 1007
imp 1008 89
imp 1009 89
imp 931 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
all 1018
all 1019
= 25 51
imp 1021 89
all 1022
imp 1023 89
= 0 0
imp 1024 1025
imp 196 1025
= 240 17
imp 1028 89
all 1029
imp 1030 89
imp 259 867
all 1032
all 1033
= 759 242
imp 1035 89
all 1036
imp 1037 89
+ 247 117
= 17 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1038 1044
imp 1045 89
imp 1046 89
imp 1034 1047
imp 1048 89
imp 1049 89
imp 255 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
* 5 117
= 174 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 209 1064
imp 1065 89
imp 1066 89
imp 1058 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 351 1072
imp 1031 1073
imp 1074 89
imp 1027 1075
imp 1076 89
imp 1077 89
imp 1026 1078
imp 1079 89
imp 339 1080
all 1081
all 1082
= 240 117
imp 1084 89
all 1085
imp 1086 89
= 118 51
imp 1088 89
all 1089
imp 1090 89
imp 1091 196
imp 930 196
* 5 784
s 1094
+ 1095 1
= 1096 281
imp 1097 89
all 1098
imp 1099 89
+ 286 1094
= 132 1101
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 1100 1106
imp 1107 89
imp 274 1108
imp 777 1109
all 1110
all 1111
imp 1112 871
imp 1113 89
imp 1114 89
imp 255 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
* 5 132
= 759 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 383 1129
imp 1130 89
imp 1131 89
imp 1123 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
imp 322 1137
imp 1087 1138
imp 1139 89
imp 1093 1140
imp 1141 89
imp 1142 89
imp 1092 1143
imp 1144 89
imp 1145 1137
imp 322 1146
imp 1087 1147
all 1148
all 1149
all 1150
imp 191 89
imp 1152 209
all 1153
all 1154
= 313 276
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
imp 467 1160
imp 1161 89
imp 1162 89
imp 983 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 592 1168
imp 994 1169
imp 1170 89
imp 933 1171
imp 1172 89
imp 1173 89
imp 931 1174
imp 1175 89
imp 1128 1176
imp 383 1177
imp 1123 1178
imp 592 1179
imp 994 1180
all 1181
all 1182
all 1183
all 1184
* 5 611
s 1186
+ 1187 1
= 1188 281
imp 1189 89
all 1190
imp 1191 89
+ 286 1186
= 132 1193
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
imp 1192 1198
imp 1199 89
imp 274 1200
imp 259 1201
all 1202
all 1203
imp 1204 1047
imp 1205 89
imp 1206 89
imp 255 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
= 1 51
imp 1215 1216
all 1217
all 1218
= 759 896
imp 1220 89
all 1221
imp 1222 89
+ 901 117
= 17 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1223 1229
imp 1230 89
imp 1231 89
imp 890 1232
imp 1233 89
imp 1234 89
imp 255 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 937 1109
all 1244
all 1245
imp 1246 972
imp 1247 89
imp 1248 89
imp 255 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
* 1 117
= 5 1258
imp 1259 89
imp 1257 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
imp 1243 1265
all 1266
all 1267
all 1268
imp 882 351
all 1270
all 1271
imp 351 1272
all 1273
imp 1091 930
imp 196 930
= 174 1124
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 209 1281
imp 1282 89
imp 1283 89
imp 1257 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 351 1289
imp 1087 1290
imp 1291 89
imp 1276 1292
imp 1293 89
imp 1294 89
imp 1275 1295
imp 1296 89
imp 882 1297
imp 1087 1298
all 1299
all 1300
all 1301
= 240 5
imp 1303 89
all 1304
imp 1305 89
= 6 0
imp 1307 196
= 318 173
imp 1309 89
all 1310
imp 1311 89
= 8 402
imp 1313 89
all 1314
imp 1315 89
s 402
+ 1317 1
= 1318 1124
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
imp 1316 1323
imp 1324 89
imp 1325 89
imp 1123 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 1312 1331
imp 1087 1332
imp 1333 89
imp 1308 1334
imp 1335 89
imp 1336 89
imp 1092 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
all 1342
imp 1306 1343
all 1344
= 8 51
imp 1346 89
all 1347
imp 1348 89
imp 1349 1025
imp 1025 1025
= 318 0
imp 1352 89
all 1353
imp 1354 89
imp 221 89
all 1356
imp 1357 89
* 5 17
= 318 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 1366 89
imp 1215 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1355 1372
imp 1306 1373
imp 1374 89
imp 1351 1375
imp 1376 89
imp 1377 89
imp 1350 1378
imp 1379 89
all 1380
imp 1024 1080
all 1382
all 1383
imp 1145 89
all 1385
imp 1386 89
all 1387
all 1388
imp 882 89
all 1390
imp 1391 89
all 1392
all 1393
= 70 5
imp 1395 89
all 1396
imp 1397 89
= 360 5
imp 1399 89
all 1400
imp 1401 89
imp 1398 1402
imp 364 1403
all 1404
all 1405
all 1406
= 313 958
imp 1408 89
all 1409
imp 1410 89
+ 963 132
= 17 1412
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
imp 1411 1417
imp 1418 89
imp 1419 89
imp 1246 1420
imp 1421 89
imp 1422 89
imp 255 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1257 109
imp 1431 1432
all 1433
all 1434
all 1435
all 1436
imp 777 953
all 1438
all 1439
imp 1440 871
imp 1441 89
imp 1442 89
imp 255 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
+ 784 611
= 174 1452
imp 1453 89
all 1454
imp 1455 89
imp 1456 953
all 1457
all 1458
* 275 117
s 1460
+ 1461 1
+ 611 132
s 1463
* 1464 5
s 1465
= 1462 1466
imp 1467 89
all 1468
imp 1469 89
* 1 1466
+ 1471 1460
= 17 1472
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
imp 1470 1477
imp 1478 89
imp 1479 89
imp 1459 1480
imp 1481 89
imp 1482 89
imp 255 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1451 1491
all 1492
all 1493
imp 882 1494
all 1495
all 1496
all 1497
= 174 784
imp 1499 89
all 1500
imp 1501 89
imp 1502 953
all 1503
all 1504
* 883 5
s 1506
= 313 1507
imp 1508 89
all 1509
imp 1510 89
* 1 1507
+ 1512 132
= 17 1513
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 1511 1518
imp 1519 89
imp 1520 89
imp 1505 1521
imp 1522 89
imp 1523 89
imp 255 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
imp 983 1398
imp 1532 1533
imp 137 1534
all 1535
all 1536
all 1537
all 1538
all 1539
* 452 1
= 1541 153
imp 1542 89
all 1543
imp 1544 89
imp 1545 1398
imp 995 1546
all 1547
all 1548
all 1549
= 240 275
imp 1551 89
all 1552
imp 1553 89
v n10
* 5 1555
s 1556
+ 1557 1
= 1558 281
imp 1559 89
all 1560
imp 1561 89
+ 286 1556
= 132 1563
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
imp 1562 1568
imp 1569 89
imp 274 1570
imp 937 1571
all 1572
all 1573
imp 1574 972
imp 1575 89
imp 1576 89
imp 255 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1585 984
all 1586
* 275 1
= 1588 5
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
= 174 817
imp 1594 89
all 1595
imp 1596 89
imp 1597 1571
all 1598
all 1599
s 618
* 1601 5
s 1602
= 759 1603
imp 1604 89
all 1605
imp 1606 89
* 1 1603
+ 1608 117
= 17 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
imp 1607 1614
imp 1615 89
imp 1616 89
imp 1600 1617
imp 1618 89
imp 1619 89
imp 255 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
imp 1628 596
all 1629
= 133 17
imp 1631 89
all 1632
imp 1633 89
imp 1630 1634
imp 1634 1630
imp 1636 89
imp 1635 1637
imp 1638 89
imp 1593 1639
imp 1587 1640
imp 995 1641
imp 1554 1642
all 1643
all 1644
all 1645
all 1646
all 1647
+ 275 1
= 1649 51
imp 1650 89
all 1651
imp 1652 89
imp 1653 932
= 117 0
imp 1655 932
imp 1502 1571
all 1657
all 1658
= 759 1507
imp 1660 89
all 1661
imp 1662 89
+ 1512 117
= 17 1664
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 1663 1669
imp 1670 89
imp 1671 89
imp 1659 1672
imp 1673 89
imp 1674 89
imp 255 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
* 1 17
= 1684 132
imp 1685 89
imp 1683 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1655 89
= 1588 17
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
imp 1692 1697
imp 1554 1698
imp 1699 89
imp 1691 1700
imp 1701 89
imp 1702 89
imp 1656 1703
imp 1704 89
imp 1705 89
imp 1654 1706
imp 1707 89
imp 983 984
imp 1708 1709
all 1710
all 1711
all 1712
all 1713
all 1714
all 1709
imp 1012 1716
all 1717
all 1718
all 1719
all 1720
imp 1012 1003
all 1722
all 1723
all 1724
all 1725
imp 1257 387
all 1727
imp 1653 930
imp 1585 985
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 995 1593
imp 1554 1735
imp 1736 89
imp 1734 1737
imp 1738 89
imp 1739 89
imp 933 1740
imp 1741 89
imp 1742 89
imp 1729 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 126
all 1749
imp 1728 1750
imp 1750 1728
imp 1752 89
imp 1751 1753
imp 1754 89
imp 197 1755
imp 1087 1756
all 1757
all 1758
all 1759
imp 983 596
all 1761
imp 1012 1762
all 1763
all 1764
all 1765
all 1766
imp 1025 930
= 64 0
imp 1769 89
imp 1257 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1025 89
imp 1402 89
imp 1776 1777
imp 1087 1778
imp 1779 89
imp 1775 1780
imp 1781 89
imp 1782 89
imp 1768 1783
imp 1784 89
imp 1785 89
imp 1275 1786
imp 1787 89
imp 1788 930
all 1789
all 1790
all 1791
imp 1012 931
all 1793
all 1794
all 1795
all 1796
+ 611 1
= 1798 51
imp 1799 89
all 1800
imp 1801 89
imp 1802 1655
= 132 0
imp 1804 1655
v n11
* 5 1806
s 1807
+ 1808 1
= 1809 281
imp 1810 89
all 1811
imp 1812 89
+ 286 1807
= 132 1814
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 1813 1819
imp 1820 89
imp 274 1821
imp 1597 1822
all 1823
all 1824
imp 1825 1617
imp 1826 89
imp 1827 89
imp 255 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
= 1258 275
imp 1837 89
imp 1836 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
= 240 611
imp 1844 89
all 1845
imp 1846 89
imp 1804 89
* 611 1
= 1849 117
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1848 1854
imp 1847 1855
imp 1856 89
imp 1843 1857
imp 1858 89
imp 1859 89
imp 1805 1860
imp 1861 89
imp 1862 89
imp 1803 1863
imp 1864 89
imp 1802 930
imp 1804 930
imp 937 1822
all 1868
all 1869
imp 1870 972
imp 1871 89
imp 1872 89
imp 255 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
= 64 275
imp 1882 89
imp 1881 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
= 1849 5
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 1848 1893
imp 1847 1894
imp 1895 89
imp 1888 1896
imp 1897 89
imp 1898 89
imp 1867 1899
imp 1900 89
imp 1901 89
imp 1866 1902
imp 1903 89
= 117 5
imp 1904 1905
imp 1865 1906
all 1907
all 1908
all 1909
all 1910
all 1911
all 1912
= 64 132
imp 1914 89
imp 1683 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1692 1593
imp 1554 1921
imp 1922 89
imp 1920 1923
imp 1924 89
imp 1925 89
imp 1656 1926
imp 1927 89
imp 1928 89
imp 1654 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1655 930
imp 1585 1915
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1940 1923
imp 1941 89
imp 1942 89
imp 1935 1943
imp 1944 89
imp 1945 89
imp 1729 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 109
imp 1934 1952
all 1953
all 1954
all 1955
all 1956
imp 1904 89
all 1958
imp 1959 89
= 1 17
imp 1960 1961
all 1962
imp 1012 1963
all 1964
all 1965
all 1966
all 1967
imp 197 113
imp 1398 1969
all 1970
all 1971
= 48 5
imp 1973 89
all 1974
imp 1975 89
imp 1976 196
all 1977
imp 387 109
imp 1398 1979
all 1980
all 1981
= 59 51
imp 1983 89
all 1984
imp 1985 89
imp 1986 1216
all 1987
= 52 5
imp 1989 89
imp 1257 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
= 360 51
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
imp 197 2000
imp 1087 2001
imp 2002 89
imp 1995 2003
imp 2004 89
imp 2005 89
imp 1276 2006
imp 2007 89
imp 2008 89
imp 1275 2009
imp 2010 89
imp 882 2011
imp 1087 2012
all 2013
all 2014
all 2015
imp 1748 1961
imp 1431 2017
all 2018
all 2019
imp 1031 2020
all 2021
all 2022
= 318 275
imp 2024 89
all 2025
imp 2026 89
imp 983 113
imp 1532 2028
imp 137 2029
imp 2027 2030
all 2031
all 2032
all 2033
all 2034
all 2035
= 8 275
imp 2037 89
all 2038
imp 2039 89
+ 657 1
= 2041 1186
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
imp 2040 2046
imp 2047 89
imp 2048 89
imp 1683 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 463 2054
imp 1554 2055
imp 2056 89
imp 1656 2057
imp 2058 89
imp 2059 89
imp 1654 2060
imp 2061 89
imp 1451 467
imp 478 2063
imp 2062 2064
imp 463 2065
imp 1554 2066
all 2067
all 2068
all 2069
all 2070
all 2071
imp 1358 196
all 2073
imp 1145 196
imp 1091 2075
all 2076
all 2077
all 2078
all 2066
all 2080
all 2081
all 2082
all 2083
= 759 17
imp 2085 89
all 2086
imp 2087 89
= 313 5
imp 2089 89
all 2090
imp 2091 89
imp 1451 2092
imp 2088 2093
imp 2062 2094
imp 463 2095
imp 1554 2096
all 2097
all 2098
all 2099
all 2100
all 2101
imp 467 478
imp 1451 2103
imp 2062 2104
imp 1554 2105
all 2106
all 2107
all 2108
all 2109
all 2110
imp 1554 2095
all 2112
all 2113
all 2114
all 2115
all 2116
= 240 51
imp 2118 89
all 2119
imp 2120 89
imp 2121 930
= 240 239
imp 2123 89
all 2124
imp 2125 89
* 5 239
s 2127
+ 2128 1
= 2129 281
imp 2130 89
all 2131
imp 2132 89
+ 286 2127
= 132 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
imp 2133 2139
imp 2140 89
imp 274 2141
imp 937 2142
all 2143
all 2144
imp 2145 972
imp 2146 89
imp 2147 89
imp 255 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
= 313 2127
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 467 2161
imp 2162 89
imp 2163 89
imp 2156 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 592 2169
imp 2126 2170
imp 2171 89
imp 933 2172
imp 2173 89
imp 2174 89
imp 2122 2175
imp 2176 89
+ 117 51
= 2178 0
imp 2179 930
+ 132 51
= 64 2181
imp 2182 89
imp 2156 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2179 89
* 239 1
= 2190 5
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 2189 2195
imp 2126 2196
imp 2197 89
imp 2188 2198
imp 2199 89
imp 2200 89
imp 2180 2201
imp 2202 89
imp 2203 89
imp 2122 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2209 192
imp 2177 2210
all 2211
all 2212
imp 197 2213
all 2214
+ 17 51
= 2216 0
imp 2217 930
= 64 2178
imp 2219 89
imp 2156 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2217 89
imp 2226 2195
imp 2126 2227
imp 2228 89
imp 2225 2229
imp 2230 89
imp 2231 89
imp 2218 2232
imp 2233 89
imp 2234 89
imp 2122 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
all 2241
imp 2156 985
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 995 2195
imp 2126 2248
imp 2249 89
imp 2247 2250
imp 2251 89
imp 2252 89
imp 933 2253
imp 2254 89
imp 2255 89
imp 2122 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
+ 1 51
hyp
spec 1019 239 2266
spec 2264 2265 2267
imp 2121 196
imp 932 196
imp 777 2142
all 2271
all 2272
imp 2273 871
imp 2274 89
imp 2275 89
imp 255 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 2164
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 592 2289
imp 2126 2290
imp 2291 89
imp 2270 2292
imp 2293 89
imp 2294 89
imp 2269 2295
imp 2296 89
imp 2297 89
all 2298
= 759 2127
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
imp 383 2304
imp 2305 89
imp 2306 89
imp 2284 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 322 2312
imp 2126 2313
imp 2314 89
imp 1093 2315
imp 2316 89
imp 2317 89
imp 2269 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
spec 1388 239 2266
spec 2323 5 2324
= 1 5
imp 2121 932
imp 2179 932
imp 1502 2142
all 2329
all 2330
imp 2331 1672
imp 2332 89
imp 2333 89
imp 255 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2342 2183
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 2198
imp 2348 89
imp 2349 89
imp 2328 2350
imp 2351 89
imp 2352 89
imp 2327 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
= 2041 2127
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 2040 2363
imp 2364 89
imp 2365 89
imp 2156 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 463 2371
imp 2126 2372
imp 2373 89
imp 1935 2374
imp 2375 89
imp 2376 89
imp 2122 2377
imp 2378 89
= 2181 0
imp 2380 930
+ 275 51
= 64 2382
imp 2383 89
imp 2156 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2380 89
imp 2390 2195
imp 2126 2391
imp 2392 89
imp 2389 2393
imp 2394 89
imp 2395 89
imp 2381 2396
imp 2397 89
imp 2398 89
imp 2122 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 192
imp 2379 2405
= 8 611
imp 2407 89
all 2408
imp 2409 89
+ 883 1
= 2411 2127
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
imp 2410 2416
imp 2417 89
imp 2418 89
imp 2156 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2027 2424
imp 2126 2425
imp 2426 89
imp 1867 2427
imp 2428 89
imp 2429 89
imp 2122 2430
imp 2431 89
= 2382 0
imp 2433 930
+ 611 51
= 64 2435
imp 2436 89
imp 2156 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2433 89
imp 2443 2195
imp 2126 2444
imp 2445 89
imp 2442 2446
imp 2447 89
imp 2448 89
imp 2434 2449
imp 2450 89
imp 2451 89
imp 2122 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 192
imp 2432 2458
all 2459
spec 2214 17 2266
mp 995 2461 2266
spec 2460 1 2462
spec 2406 5 2463
mp 2297 2464 2266
mp 2358 2465 2266
imp 2404 109
imp 2379 2467
imp 2457 109
imp 2432 2469
all 2470
spec 2471 1 2266
spec 2468 5 2472
mp 2297 2473 2266
mp 2358 2474 2266
mp 2326 2466 2475
mp 89 2266 2476
intro 2477
gen 2478
mp 2299 2325 2479
intro 2480
dne 2481
mp 89 2266 2482
intro 2483
gen 2484
mp 2242 2268 2485
intro 2486
dne 2487
intro 2488
intro 2489
gen 2490
intro 2491
imp 2156 89
all 2493
imp 2284 89
all 2495
imp 2496 89
spec 1393 239 2266
spec 2497 5 2498
= 59 2181
imp 2500 89
all 2501
= 59 2382
imp 2503 89
all 2504
imp 2505 89
imp 2342 2506
imp 2457 729
all 2508
all 2507
imp 2510 2509
imp 2509 2510
imp 2512 89
imp 2511 2513
imp 1597 2142
all 2515
all 2516
imp 2517 1617
imp 2518 89
imp 2519 89
imp 255 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 387
all 2529
= 1649 5
imp 2531 89
all 2532
imp 2533 89
imp 2261 2534
all 2535
imp 2530 2536
imp 2536 2530
imp 2538 89
imp 2537 2539
imp 2540 89
imp 197 2541
imp 2126 2542
imp 2156 387
all 2544
imp 2261 126
all 2546
imp 2545 2547
imp 2547 2545
imp 2549 89
imp 2548 2550
imp 2551 89
imp 197 2552
imp 2126 2553
all 2554
spec 1759 239 2266
spec 2555 17 2556
spec 2543 2178 2557
spec 97 239 2266
mp 2126 2558 2559
= 0 2178
= 318 2181
imp 2562 89
all 2563
imp 2564 89
= 0 1
imp 2566 89
imp 351 2567
spec 194 0 2266
spec 2568 2178 2569
= 312 1
+ 51 117
= 1 2181
+ 1 132
= 133 2574
spec 15 117 2266
spec 2575 51 2576
refl 2178
law 2578
subst 2573 2178 2572 2577 2579
= 2181 1
+ 117 0
s 2582
+ 132 0
s 2584
= 2585 198
add0 117
law 2587
refl 2583
law 2589
subst 2586 2582 117 2588 2590
addS 117 0
law 2592
subst 2581 2583 402 2591 2593
subst 2573 2178 402 2594 2579
subst 2571 2178 2572 2577 2595
subst 2571 2572 2178 2580 2596
spec 346 117 2266
subst 351 402 2178 2597 2598
mp 2565 2570 2599
subst 2573 2178 0 2266 2579
mp 2561 2600 2601
intro 2602
mp 2189 2560 2603
mp 2512 2266 2266
intro 2605
intro 2606
mp 2514 2604 2607
intro 2608
dne 2609
= 117 1
= 132 1
imp 2612 2534
spec 115 117 2266
spec 2613 1 2614
imp 2121 1655
imp 2433 1655
imp 2528 2437
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 2446
imp 2623 89
imp 2624 89
imp 2617 2625
imp 2626 89
imp 2627 89
imp 2616 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2121 1804
= 2435 0
imp 2635 1804
= 174 1555
imp 2637 89
all 2638
imp 2639 89
imp 2640 2142
all 2641
all 2642
s 784
* 2644 5
s 2645
= 759 2646
imp 2647 89
all 2648
imp 2649 89
* 1 2646
+ 2651 117
= 17 2652
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
imp 2650 2657
imp 2658 89
imp 2659 89
imp 2643 2660
imp 2661 89
imp 2662 89
imp 255 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
+ 618 51
= 64 2672
imp 2673 89
imp 2671 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2635 89
imp 2680 2195
imp 2126 2681
imp 2682 89
imp 2679 2683
imp 2684 89
imp 2685 89
imp 2636 2686
imp 2687 89
imp 2688 89
imp 2634 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2635 930
imp 2156 2674
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 2683
imp 2701 89
imp 2702 89
imp 2695 2703
imp 2704 89
imp 2705 89
imp 2122 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 2611
imp 2694 2712
= 2672 0
imp 2714 932
+ 784 51
= 64 2716
imp 2717 89
imp 2342 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2714 89
imp 2724 2195
imp 2126 2725
imp 2726 89
imp 2723 2727
imp 2728 89
imp 2729 89
imp 2715 2730
imp 2731 89
imp 2732 89
imp 2327 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2714 930
imp 2156 2718
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2744 2727
imp 2745 89
imp 2746 89
imp 2739 2747
imp 2748 89
imp 2749 89
imp 2122 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 109
imp 2738 2756
all 2757
imp 2342 1915
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 1692 2195
imp 2126 2764
imp 2765 89
imp 2763 2766
imp 2767 89
imp 2768 89
imp 1656 2769
imp 2770 89
imp 2771 89
imp 2327 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2156 1915
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 2766
imp 2783 89
imp 2784 89
imp 1935 2785
imp 2786 89
imp 2787 89
imp 2122 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 109
imp 2777 2794
all 2795
all 2796
spec 1956 239 2266
spec 2797 2181 2798
spec 2758 17 2799
spec 2713 1 2800
mp 2633 2801 2266
mp 2457 2802 2266
subst 2612 17 1 2803 2266
mp 2611 2615 2804
intro 2805
gen 2806
mp 2509 2610 2807
spec 2507 1 2808
mp 2156 2809 2266
= 117 402
= 313 312
imp 2812 89
all 2813
imp 2814 89
= 2041 5
imp 2816 89
all 2817
imp 2818 89
imp 2612 89
imp 2819 2820
spec 194 117 2266
spec 2821 402 2822
spec 97 402 2266
mp 2815 2823 2824
= 174 2644
imp 2826 89
all 2827
imp 2828 89
imp 2829 2142
all 2830
all 2831
s 2672
+ 2833 1
s 883
* 2835 5
s 2836
= 2834 2837
imp 2838 89
all 2839
imp 2840 89
* 1 2837
+ 2842 2672
= 17 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2841 2848
imp 2849 89
imp 2850 89
imp 2832 2851
imp 2852 89
imp 2853 89
imp 255 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
s 817
= 174 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 2142
all 2868
all 2869
s 2716
+ 2871 1
s 1601
* 2873 5
s 2874
= 2872 2875
imp 2876 89
all 2877
imp 2878 89
* 1 2875
+ 2880 2716
= 17 2881
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
imp 2879 2886
imp 2887 89
imp 2888 89
imp 2870 2889
imp 2890 89
imp 2891 89
imp 255 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
= 1 312
imp 2711 2901
imp 2900 2902
s 1555
= 174 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 2142
all 2909
all 2910
s 2644
* 2912 5
s 2913
= 313 2914
imp 2915 89
all 2916
imp 2917 89
* 1 2914
+ 2919 132
= 17 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2918 2925
imp 2926 89
imp 2927 89
imp 2911 2928
imp 2929 89
imp 2930 89
imp 255 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
= 1 657
imp 2261 2940
imp 2939 2941
all 2942
imp 2145 1420
imp 2944 89
imp 2945 89
imp 255 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2261 1961
imp 2954 2955
all 2956
all 2957
imp 2126 2958
spec 2022 239 2266
spec 2959 402 2960
mp 2126 2961 2559
spec 2943 2181 2962
spec 2903 17 2963
= 759 2875
imp 2965 89
all 2966
imp 2967 89
+ 2880 117
= 17 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2968 2974
imp 2975 89
imp 2976 89
imp 2870 2977
imp 2978 89
imp 2979 89
imp 255 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
+ 2382 1
* 17 239
= 2989 2990
imp 2991 89
all 2992
imp 2993 89
+ 2990 1
= 2995 2382
imp 2996 89
all 2997
imp 2998 89
* 117 239
+ 3000 1
= 3001 5
imp 3002 89
all 3003
imp 3004 89
= 8 3000
imp 3006 89
all 3007
imp 3008 89
= 2990 1
imp 3009 3010
imp 3005 3011
spec 219 2127 2266
spec 3012 2181 3013
= 25 17
imp 3015 89
all 3016
imp 3017 89
= 118 117
imp 3019 89
all 3020
imp 3021 89
= 3001 153
imp 3023 89
all 3024
imp 3025 89
imp 1306 3026
imp 3022 3027
= 133 132
imp 3029 89
all 3030
imp 3031 89
* 132 5
= 152 3033
imp 3034 89
all 3035
imp 3036 89
imp 113 3037
imp 3032 3038
all 3039
= 1649 117
imp 3041 89
all 3042
imp 3043 89
* 275 17
+ 3045 1
= 3046 153
imp 3047 89
all 3048
imp 3049 89
imp 113 3050
imp 3044 3051
all 3052
all 3053
spec 162 5 2266
spec 3054 5 3055
spec 3040 239 3056
spec 3028 1 3057
spec 97 5 2266
mp 3018 3058 3059
= 51 1
imp 3061 89
imp 3062 1306
imp 351 3063
spec 215 51 2266
spec 3064 1 3065
imp 2567 351
imp 102 3067
spec 215 0 2266
spec 3068 1 3069
spec 102 1 2266
mp 102 3070 3071
= 0 2181
= 318 2382
imp 3074 89
all 3075
imp 3076 89
spec 2568 2181 2569
= 657 1
+ 51 132
= 1 2382
+ 1 275
= 1649 3082
spec 15 132 2266
spec 3083 51 3084
refl 2181
law 3086
subst 3081 2181 3080 3085 3087
= 2382 1
+ 275 0
s 3090
= 3091 198
add0 132
law 3093
refl 2585
law 3095
subst 3092 2584 132 3094 3096
addS 132 0
law 3098
subst 3089 2585 312 3097 3099
subst 3081 2181 312 3100 3087
subst 3079 2181 3080 3085 3101
subst 3079 3080 2181 3088 3102
spec 346 132 2266
subst 351 312 2181 3103 3104
mp 3077 3078 3105
subst 3081 2181 0 2266 3087
mp 3073 3106 3107
intro 3108
= 69 1
* 5 0
mul0 5
law 3112
= 69 70
refl 59
law 3115
subst 3114 1 0 2266 3116
subst 3110 3111 0 3113 3117
= 1 69
subst 3119 59 2181 2266 3116
subst 3089 59 0 3118 3120
mp 2380 3109 3121
intro 3122
refl 0
law 3124
subst 196 0 1 2266 3125
mp 196 3123 3126
intro 3127
mp 2567 3072 3128
mp 351 3066 3129
= 174 17
imp 3131 89
all 3132
imp 3133 89
spec 186 5 2266
= 759 5
imp 3136 89
all 3137
imp 3138 89
= 17 1
* 5 51
* 17 51
= 3142 1
= 3142 70
refl 1
law 3145
subst 2326 1 51 2266 3146
refl 3141
law 3148
subst 3144 51 1 3147 3149
subst 3143 59 2181 2266 3150
= 1 3142
spec 53 5 2266
subst 3152 3141 5 3153 3149
subst 3140 3141 2181 3151 3154
refl 5
law 3156
subst 1961 5 2181 3155 3157
= 25 275
imp 3159 89
all 3160
imp 3161 89
= 759 6
imp 3163 89
all 3164
imp 3165 89
imp 126 3166
spec 180 5 2266
spec 3167 132 3168
imp 2331 1521
imp 3170 89
imp 3171 89
imp 255 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 2528 2419
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 2027 3185
imp 2126 3186
imp 3187 89
imp 1805 3188
imp 3189 89
imp 3190 89
imp 2616 3191
imp 3192 89
= 318 611
imp 3194 89
all 3195
imp 3196 89
= 275 0
imp 3198 1804
= 8 618
imp 3200 89
all 3201
imp 3202 89
+ 1601 1
= 3204 2127
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 3203 3209
imp 3210 89
imp 3211 89
imp 2671 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3197 3217
imp 2126 3218
imp 3219 89
imp 3199 3220
imp 3221 89
imp 3222 89
imp 2634 3223
imp 3224 89
= 1649 275
imp 3226 89
all 3227
imp 3228 89
imp 2528 2410
imp 3229 3230
imp 3225 3231
imp 3197 3232
= 318 618
imp 3234 89
all 3235
imp 3236 89
imp 2121 3198
= 611 0
imp 3239 3198
= 174 1806
imp 3241 89
all 3242
imp 3243 89
imp 3244 2142
all 3245
all 3246
* 2863 5
s 3248
= 759 3249
imp 3250 89
all 3251
imp 3252 89
* 1 3249
+ 3254 117
= 17 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3253 3260
imp 3261 89
imp 3262 89
imp 3247 3263
imp 3264 89
imp 3265 89
imp 255 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
= 8 784
imp 3275 89
all 3276
imp 3277 89
+ 2644 1
= 3279 2127
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 3278 3284
imp 3285 89
imp 3286 89
imp 3274 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3237 3292
imp 2126 3293
imp 3294 89
imp 3240 3295
imp 3296 89
imp 3297 89
imp 3238 3298
imp 3299 89
= 25 611
imp 3301 89
all 3302
imp 3303 89
imp 2284 3203
imp 3304 3305
imp 3300 3306
imp 3237 3307
all 3308
= 318 784
imp 3310 89
all 3311
imp 3312 89
= 618 0
imp 3314 932
= 8 817
imp 3316 89
all 3317
imp 3318 89
+ 2863 1
= 3320 2127
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 3319 3325
imp 3326 89
imp 3327 89
imp 2342 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3313 3333
imp 2126 3334
imp 3335 89
imp 3315 3336
imp 3337 89
imp 3338 89
imp 2327 3339
imp 3340 89
imp 2284 3278
imp 478 3342
imp 3341 3343
imp 3313 3344
all 3345
all 3346
imp 2342 2366
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 463 3352
imp 2126 3353
imp 3354 89
imp 1656 3355
imp 3356 89
imp 3357 89
imp 2327 3358
imp 3359 89
imp 2284 467
imp 478 3361
imp 3360 3362
imp 463 3363
all 3364
all 3365
all 3366
spec 2083 239 2266
spec 3367 132 3368
spec 3347 117 3369
spec 3309 117 3370
spec 3233 5 3371
= 0 132
imp 3373 89
= 2 275
imp 3375 89
all 3376
imp 3377 89
spec 3068 132 3069
spec 102 132 2266
mp 3378 3379 3380
subst 196 0 132 2266 3125
mp 1804 2266 3382
intro 3383
mp 3374 3381 3384
mp 2027 3372 3385
mp 3193 3386 2266
spec 97 117 2266
mp 3032 3387 3388
mp 3180 3389 2266
mp 3162 3169 3390
subst 3139 312 2181 3103 3391
subst 3139 2181 5 3158 3392
mp 3134 3135 3393
intro 3394
refl 51
law 3396
subst 1216 51 1 2266 3397
mp 1216 3395 3398
intro 3399
mp 3062 3130 3400
mp 1306 3060 3401
subst 3005 59 2181 2266 3402
mp 2999 3014 3403
* 132 239
s 3405
+ 3406 1
= 3407 2837
imp 3408 89
all 3409
imp 3410 89
+ 2842 3405
= 17 3412
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
imp 3411 3417
imp 3418 89
imp 3419 89
imp 2832 3420
imp 3421 89
imp 3422 89
imp 255 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
= 2041 657
imp 3432 89
all 3433
imp 3434 89
= 2411 5
imp 3436 89
all 3437
imp 3438 89
imp 2988 3439
imp 3435 3440
imp 3225 3441
imp 2126 3442
= 2411 17
imp 3444 89
all 3445
imp 3446 89
= 3204 5
imp 3448 89
all 3449
imp 3450 89
imp 2284 3451
imp 3447 3452
imp 3300 3453
imp 2126 3454
all 3455
= 3279 5
imp 3457 89
all 3458
imp 3459 89
imp 2284 3460
imp 2088 3461
imp 3341 3462
imp 2126 3463
all 3464
all 3465
imp 2284 2092
imp 2088 3467
imp 3360 3468
imp 2126 3469
all 3470
all 3471
all 3472
spec 2116 239 2266
spec 3473 132 3474
spec 3466 117 3475
spec 3456 402 3476
spec 3443 2127 3477
mp 2126 3478 2559
mp 3193 3479 2266
mp 2815 3480 2824
s 3000
+ 3482 1
= 3483 2875
imp 3484 89
all 3485
imp 3486 89
+ 2880 3000
= 17 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 3487 3493
imp 3494 89
imp 3495 89
imp 2870 3496
imp 3497 89
imp 3498 89
imp 255 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 2528 3507
imp 887 2142
all 3509
all 3510
= 3483 896
imp 3512 89
all 3513
imp 3514 89
+ 901 3000
= 17 3516
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
imp 3515 3521
imp 3522 89
imp 3523 89
imp 3511 3524
imp 3525 89
imp 3526 89
imp 255 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 2284 3535
all 3536
spec 924 239 2266
spec 3537 117 3538
spec 3508 5 3539
mp 3180 3540 2266
mp 3431 3481 3541
subst 3009 312 2181 3103 3542
mp 2994 3404 3543
subst 2988 2127 2181 3544 3541
mp 2862 2964 3545
mp 2633 3546 2266
subst 2612 17 402 3547 2266
mp 2811 2825 3548
mp 89 2266 3549
intro 3550
gen 3551
mp 2502 2810 3552
intro 3553
dne 3554
mp 89 2266 3555
intro 3556
gen 3557
mp 2494 2499 3558
intro 3559
dne 3560
intro 3561
intro 3562
intro 3563
gen 3564
gen 3565
intro 3566
gen 3567
mp 2215 2492 3568
intro 3569
imp 467 89
spec 341 1 2266
spec 340 117 3572
= 759 117
imp 3574 89
all 3575
imp 3576 89
spec 186 17 2266
imp 126 2092
imp 317 3579
= 2041 17
imp 3581 89
all 3582
imp 3583 89
imp 113 2819
imp 3584 3585
all 3586
spec 130 173 2266
spec 3587 5 3588
spec 3580 17 3589
mp 2088 3590 2266
= 2411 852
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
imp 2410 3596
imp 3597 89
imp 3598 89
imp 1836 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 2027 3604
imp 1847 3605
imp 3606 89
imp 1805 3607
imp 3608 89
imp 3609 89
imp 1803 3610
imp 3611 89
= 118 132
imp 3613 89
all 3614
imp 3615 89
imp 2040 3616
imp 1585 3617
imp 3612 3618
imp 1847 3619
= 240 618
imp 3621 89
all 3622
imp 3623 89
+ 618 1
= 3625 51
imp 3626 89
all 3627
imp 3628 89
imp 3629 1804
v n12
* 5 3631
s 3632
+ 3633 1
= 3634 281
imp 3635 89
all 3636
imp 3637 89
+ 286 3632
= 132 3639
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
imp 3638 3644
imp 3645 89
imp 274 3646
imp 2640 3647
all 3648
all 3649
imp 3650 2660
imp 3651 89
imp 3652 89
imp 255 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
= 3204 1094
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 3203 3666
imp 3667 89
imp 3668 89
imp 3661 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3197 3674
imp 3624 3675
imp 3676 89
imp 3199 3677
imp 3678 89
imp 3679 89
imp 3630 3680
imp 3681 89
imp 777 1822
all 3683
all 3684
imp 3685 871
imp 3686 89
imp 3687 89
imp 255 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 2410 3162
imp 3696 3697
imp 3682 3698
imp 3624 3699
all 3700
= 240 784
imp 3702 89
all 3703
imp 3704 89
+ 784 1
= 3706 51
imp 3707 89
all 3708
imp 3709 89
imp 3710 932
imp 3239 932
v n13
* 5 3713
s 3714
+ 3715 1
= 3716 281
imp 3717 89
all 3718
imp 3719 89
+ 286 3714
= 132 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3720 3726
imp 3727 89
imp 274 3728
imp 1502 3729
all 3730
all 3731
imp 3732 1672
imp 3733 89
imp 3734 89
imp 255 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
= 3279 938
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3278 3748
imp 3749 89
imp 3750 89
imp 3743 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3237 3756
imp 3705 3757
imp 3758 89
imp 3712 3759
imp 3760 89
imp 3761 89
imp 3711 3762
imp 3763 89
imp 777 3647
all 3765
all 3766
imp 3767 871
imp 3768 89
imp 3769 89
imp 255 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3203 478
imp 3778 3779
imp 3764 3780
imp 3705 3781
all 3782
all 3783
= 240 817
imp 3785 89
all 3786
imp 3787 89
+ 817 1
= 3789 51
imp 3790 89
all 3791
imp 3792 89
imp 3793 932
v n14
* 5 3795
s 3796
+ 3797 1
= 3798 281
imp 3799 89
all 3800
imp 3801 89
+ 286 3796
= 132 3803
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
imp 3802 3808
imp 3809 89
imp 274 3810
imp 1502 3811
all 3812
all 3813
imp 3814 1672
imp 3815 89
imp 3816 89
imp 255 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
= 2041 1556
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 2040 3830
imp 3831 89
imp 3832 89
imp 3825 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 463 3838
imp 3788 3839
imp 3840 89
imp 1656 3841
imp 3842 89
imp 3843 89
imp 3794 3844
imp 3845 89
imp 777 3729
all 3847
all 3848
imp 3849 871
imp 3850 89
imp 3851 89
imp 255 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 2103
imp 3846 3861
imp 3788 3862
all 3863
all 3864
all 3865
spec 2110 132 2266
spec 3866 117 3867
spec 3784 17 3868
spec 3701 5 3869
spec 3620 1 3870
mp 1554 3871 2266
mp 2062 3872 2266
mp 1451 3873 2266
mp 467 3874 2266
mp 478 3591 3875
mp 3577 3578 3876
intro 3877
mp 3571 3573 3878
intro 3879
intro 3880
intro 3881
intro 3882
gen 3883
gen 3884
gen 3885
gen 3886
gen 3887
mp 2117 3570 3888
intro 3889
imp 2088 89
imp 2092 89
imp 3892 467
spec 1154 17 2266
spec 3893 5 3894
= 313 132
imp 3896 89
all 3897
imp 3898 89
spec 186 117 2266
imp 113 3439
imp 3447 3901
all 3902
spec 130 402 2266
spec 3903 1 3904
spec 3586 117 3905
imp 1585 2819
imp 317 3907
imp 3612 3908
imp 2027 3909
imp 1847 3910
imp 3696 3439
imp 3584 3912
imp 3682 3913
imp 3197 3914
imp 3624 3915
all 3916
imp 3778 3451
imp 2088 3918
imp 3764 3919
imp 3237 3920
imp 3705 3921
all 3922
all 3923
imp 3860 2092
imp 2088 3925
imp 3846 3926
imp 463 3927
imp 3788 3928
all 3929
all 3930
all 3931
spec 2101 132 2266
spec 3932 117 3933
spec 3924 17 3934
spec 3917 5 3935
spec 3911 1 3936
mp 1554 3937 2266
imp 113 351
imp 322 3939
all 3940
spec 130 51 2266
spec 3941 1 3942
spec 3940 117 3943
imp 1585 351
imp 3696 351
all 3946
spec 1273 132 2266
= 318 239
imp 3949 89
all 3950
imp 3951 89
imp 1306 351
imp 3952 3953
spec 3941 239 3942
spec 3954 132 3955
spec 107 51 2266
mp 3952 3956 3957
mp 1554 3958 2266
mp 2027 3948 3959
spec 3947 5 3960
spec 3945 1 3961
mp 1451 3962 2266
mp 351 3944 3963
mp 467 3964 2266
mp 463 3938 3965
mp 2062 3966 2266
mp 2088 3967 2266
mp 1451 3968 2266
mp 2092 3906 3969
mp 467 3970 2266
mp 3899 3900 3971
intro 3972
mp 3891 3895 3973
intro 3974
intro 3975
intro 3976
intro 3977
gen 3978
gen 3979
gen 3980
gen 3981
gen 3982
mp 2111 3890 3983
intro 3984
imp 1802 196
imp 1804 196
imp 3696 3599
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 2027 3992
imp 1847 3993
imp 3994 89
imp 3987 3995
imp 3996 89
imp 3997 89
imp 3986 3998
imp 3999 89
imp 4000 3992
imp 2027 4001
imp 1847 4002
imp 3629 196
= 759 1094
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
imp 383 4009
imp 4010 89
imp 4011 89
imp 3778 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 322 4017
imp 3624 4018
imp 4019 89
imp 1093 4020
imp 4021 89
imp 4022 89
imp 4004 4023
imp 4024 89
imp 4025 4017
imp 322 4026
imp 3624 4027
all 4028
spec 1150 132 2266
spec 4029 117 4030
spec 4003 17 4031
mp 1554 4032 2266
mp 463 4033 2266
mp 2062 4034 2266
+ 1186 1
= 4036 17
imp 4037 89
all 4038
imp 4039 89
* 17 618
= 2411 4041
imp 4042 89
all 4043
imp 4044 89
+ 4041 1
= 4046 5
imp 4047 89
all 4048
imp 4049 89
imp 4050 3439
imp 4045 4051
= 3204 17
imp 4053 89
all 4054
imp 4055 89
imp 113 3451
imp 4056 4057
all 4058
* 1 275
spec 130 312 2266
spec 4059 4060 4061
spec 4052 5 4062
mp 2045 4063 2266
imp 1574 1420
imp 4065 89
imp 4066 89
imp 255 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 2829 1571
all 4076
all 4077
* 117 784
s 4079
+ 4080 1
= 4081 2837
imp 4082 89
all 4083
imp 4084 89
+ 2842 4079
= 17 4086
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
imp 4085 4091
imp 4092 89
imp 4093 89
imp 4078 4094
imp 4095 89
imp 4096 89
imp 255 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
= 2041 132
imp 4106 89
all 4107
imp 4108 89
imp 2867 1822
all 4110
all 4111
* 132 817
s 4113
+ 4114 1
= 4115 2875
imp 4116 89
all 4117
imp 4118 89
+ 2880 4113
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
imp 255 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 1502 1822
all 4140
all 4141
imp 4142 1672
imp 4143 89
imp 4144 89
imp 255 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4153 4050
imp 4139 4154
imp 4109 4155
imp 3237 4156
= 2411 275
imp 4158 89
all 4159
imp 4160 89
imp 2908 3647
all 4162
all 4163
imp 4164 2928
imp 4165 89
imp 4166 89
imp 255 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 1597 3647
all 4176
all 4177
imp 4178 1617
imp 4179 89
imp 4180 89
imp 255 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 113
imp 4175 4190
imp 4161 4191
imp 3313 4192
all 4193
= 318 817
imp 4195 89
all 4196
imp 4197 89
= 3204 117
imp 4199 89
all 4200
imp 4201 89
s 1806
= 174 4203
imp 4204 89
all 4205
imp 4206 89
imp 4207 3729
all 4208
all 4209
s 2863
* 4211 5
s 4212
= 313 4213
imp 4214 89
all 4215
imp 4216 89
* 1 4213
+ 4218 132
= 17 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4217 4224
imp 4225 89
imp 4226 89
imp 4210 4227
imp 4228 89
imp 4229 89
imp 255 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 937 3729
all 4239
all 4240
imp 4241 972
imp 4242 89
imp 4243 89
imp 255 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 113
imp 4238 4253
imp 4202 4254
imp 4198 4255
all 4256
all 4257
= 318 1555
imp 4259 89
all 4260
imp 4261 89
imp 3814 1521
imp 4263 89
imp 4264 89
imp 255 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 937 3811
all 4274
all 4275
imp 4276 972
imp 4277 89
imp 4278 89
imp 255 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 113
imp 4273 4288
imp 137 4289
imp 4262 4290
all 4291
all 4292
all 4293
spec 2035 275 2266
spec 4294 402 4295
spec 4258 17 4296
spec 4194 4060 4297
spec 4157 5 4298
spec 3954 275 3955
mp 3952 4300 3957
mp 1847 4301 2266
mp 3197 4299 4302
mp 317 4303 2266
* 117 817
s 4305
+ 4306 1
= 4307 2875
imp 4308 89
all 4309
imp 4310 89
+ 2880 4305
= 17 4312
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
imp 4311 4317
imp 4318 89
imp 4319 89
imp 4112 4320
imp 4321 89
imp 4322 89
imp 255 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 1836 4331
imp 887 3647
all 4333
all 4334
* 117 1555
s 4336
+ 4337 1
= 4338 896
imp 4339 89
all 4340
imp 4341 89
+ 901 4336
= 17 4343
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 4342 4348
imp 4349 89
imp 4350 89
imp 4335 4351
imp 4352 89
imp 4353 89
imp 255 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 3778 4362
all 4363
spec 924 275 2266
spec 4364 117 4365
spec 4332 1 4366
mp 1683 4367 2266
mp 4105 4304 4368
mp 4075 4369 2266
mp 4040 4064 4370
intro 4371
mp 2045 2266 2266
intro 4373
intro 4374
mp 2047 2266 4375
intro 4376
dne 4377
mp 2045 4372 4378
intro 4379
mp 2040 2266 2266
intro 4381
intro 4382
mp 2047 2266 4383
intro 4384
dne 4385
mp 2040 4380 4386
intro 4387
mp 2048 2266 2266
intro 4389
intro 4390
mp 2050 2266 4391
intro 4392
dne 4393
mp 2048 4388 4394
intro 4395
mp 1683 2266 2266
intro 4397
intro 4398
mp 2050 2266 4399
intro 4400
dne 4401
mp 1683 4396 4402
intro 4403
mp 2051 4404 2266
mp 3584 2266 4405
intro 4406
gen 4407
mp 2053 4035 4408
intro 4409
dne 4410
intro 4411
intro 4412
intro 4413
intro 4414
intro 4415
gen 4416
gen 4417
gen 4418
gen 4419
gen 4420
mp 2102 3985 4421
intro 4422
imp 1653 89
imp 1585 2040
imp 3616 4425
imp 3612 4426
imp 2027 4427
imp 1847 4428
imp 3696 2410
imp 3162 4430
imp 3682 4431
imp 3197 4432
imp 3624 4433
all 4434
imp 3778 3203
imp 478 4436
imp 3764 4437
imp 3237 4438
imp 3705 4439
all 4440
all 4441
imp 3860 467
imp 478 4443
imp 3846 4444
imp 463 4445
imp 3788 4446
all 4447
all 4448
all 4449
spec 2071 132 2266
spec 4450 117 4451
spec 4442 17 4452
spec 4435 5 4453
spec 4429 1 4454
= 1798 5
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
= 7 611
imp 4461 89
all 4462
imp 4463 89
imp 4460 4464
spec 341 132 2266
spec 4465 51 4466
mp 4424 4467 2266
mp 1554 4455 4468
mp 463 4469 2266
mp 2062 4470 2266
mp 478 4471 2266
mp 1451 4472 2266
mp 467 2266 4473
intro 4474
imp 259 953
all 4476
all 4477
imp 4478 1047
imp 4479 89
imp 4480 89
imp 255 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 259 1571
all 4490
all 4491
imp 4492 1047
imp 4493 89
imp 4494 89
imp 255 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 1216
spec 1218 132 2266
spec 4504 1 4505
imp 610 1571
all 4507
all 4508
* 402 5
s 4510
= 313 4511
imp 4512 89
all 4513
imp 4514 89
* 1 4511
+ 4516 132
= 17 4517
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 4515 4522
imp 4523 89
imp 4524 89
imp 4509 4525
imp 4526 89
imp 4527 89
imp 255 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
= 25 0
imp 4537 89
all 4538
imp 4539 89
spec 2073 5 2266
imp 4000 196
imp 1802 4542
imp 4025 196
imp 3629 4544
all 4545
spec 2078 132 2266
spec 4546 117 4547
spec 4543 17 4548
mp 1653 4549 2266
mp 2062 4550 2266
subst 126 17 0 4551 2266
mp 4540 4541 4552
subst 4536 5 0 4553 2266
mp 4489 4506 4554
subst 2326 1 51 4555 3146
subst 2040 51 1 4556 2266
mp 467 2266 4557
intro 4558
mp 4424 4475 4559
intro 4560
dne 4561
intro 4562
intro 4563
intro 4564
intro 4565
gen 4566
gen 4567
gen 4568
gen 4569
gen 4570
mp 2084 4423 4571
intro 4572
mp 1092 2266 2266
intro 4574
intro 4575
mp 1144 2266 4576
intro 4577
dne 4578
mp 1091 4579 2266
intro 4580
intro 4581
gen 4582
gen 4583
gen 4584
mp 2079 4573 4585
intro 4586
spec 219 1 2266
spec 218 0 4588
mp 1358 4589 2266
mp 102 4590 3071
intro 4591
gen 4592
mp 2074 4587 4593
intro 4594
imp 113 729
imp 1634 4596
all 4597
spec 130 5 2266
spec 4598 1 4599
spec 128 132 4600
= 133 275
imp 4602 89
all 4603
imp 4604 89
= 2041 1507
imp 4606 89
all 4607
imp 4608 89
+ 1512 275
= 17 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 4609 4615
imp 4616 89
imp 4617 89
imp 4142 4618
imp 4619 89
imp 4620 89
imp 255 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 1836 126
imp 4629 4630
imp 4605 4631
imp 3237 4632
= 1649 611
imp 4634 89
all 4635
imp 4636 89
= 313 1603
imp 4638 89
all 4639
imp 4640 89
+ 1608 132
= 17 4642
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
imp 4641 4647
imp 4648 89
imp 4649 89
imp 4178 4650
imp 4651 89
imp 4652 89
imp 255 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 3661 113
imp 4661 4662
imp 4637 4663
imp 3313 4664
all 4665
= 1798 117
imp 4667 89
all 4668
imp 4669 89
imp 2640 3729
all 4671
all 4672
= 313 2646
imp 4674 89
all 4675
imp 4676 89
+ 2651 132
= 17 4678
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 4677 4683
imp 4684 89
imp 4685 89
imp 4673 4686
imp 4687 89
imp 4688 89
imp 255 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 4253
imp 4670 4698
imp 4198 4699
all 4700
all 4701
spec 4294 17 4295
spec 4702 117 4703
spec 4666 5 4704
spec 4633 1 4705
mp 3197 4706 4302
mp 3616 4707 2266
mp 4075 4708 2266
mp 1683 4709 2266
mp 113 4601 4710
mp 2040 4711 2266
intro 4712
mp 2045 4713 4378
intro 4714
mp 2040 4715 4386
intro 4716
mp 2048 4717 4394
intro 4718
mp 1683 4719 4402
intro 4720
mp 2051 4721 2266
mp 3162 2266 4722
intro 4723
gen 4724
mp 2053 4035 4725
intro 4726
dne 4727
intro 4728
intro 4729
intro 4730
intro 4731
intro 4732
gen 4733
gen 4734
gen 4735
gen 4736
gen 4737
mp 2072 4595 4738
intro 4739
imp 197 126
imp 1402 4741
spec 1971 5 2266
spec 4742 1 4743
= 1649 132
imp 4745 89
all 4746
imp 4747 89
= 2041 1603
imp 4749 89
all 4750
imp 4751 89
+ 1608 275
= 17 4753
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
imp 4752 4758
imp 4759 89
imp 4760 89
imp 1600 4761
imp 4762 89
imp 4763 89
imp 255 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 1683 1402
imp 4772 4773
imp 4748 4774
= 1798 275
imp 4776 89
all 4777
imp 4778 89
imp 2640 1822
all 4780
all 4781
imp 4782 4686
imp 4783 89
imp 4784 89
imp 255 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 1836 1398
imp 4793 4794
imp 4779 4795
all 4796
= 3625 117
imp 4798 89
all 4799
imp 4800 89
imp 3244 3647
all 4802
all 4803
= 313 3249
imp 4805 89
all 4806
imp 4807 89
+ 3254 132
= 17 4809
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
imp 4808 4814
imp 4815 89
imp 4816 89
imp 4804 4817
imp 4818 89
imp 4819 89
imp 255 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 937 3647
all 4829
all 4830
imp 4831 972
imp 4832 89
imp 4833 89
imp 255 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 1398
imp 4828 4843
imp 4801 4844
all 4845
all 4846
imp 3732 1521
imp 4848 89
imp 4849 89
imp 255 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4252 1398
imp 4858 4859
imp 137 4860
all 4861
all 4862
all 4863
spec 1539 132 2266
spec 4864 117 4865
spec 4847 17 4866
spec 4797 5 4867
spec 4775 1 4868
mp 137 4869 2266
mp 1532 4870 2266
mp 983 4871 2266
mp 1398 4744 4872
spec 2568 1 2569
imp 1683 351
mp 2027 3948 2266
spec 3947 17 4876
spec 4875 1 4877
mp 983 4878 2266
mp 351 4874 4879
subst 2326 1 0 2266 3146
mp 2566 4880 4881
intro 4882
mp 197 4873 4883
intro 4884
intro 4885
intro 4886
intro 4887
gen 4888
gen 4889
gen 4890
gen 4891
gen 4892
mp 2036 4740 4893
intro 4894
imp 1881 1915
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 1692 1893
imp 1847 4901
imp 4902 89
imp 4900 4903
imp 4904 89
imp 4905 89
imp 1935 4906
imp 4907 89
imp 4908 89
imp 1866 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
= 1 117
imp 4914 4915
imp 929 932
imp 930 932
imp 1505 1672
imp 4919 89
imp 4920 89
imp 255 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
= 52 17
imp 4930 89
imp 4929 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 930 89
= 996 51
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
imp 4937 4942
imp 994 4943
imp 4944 89
imp 4936 4945
imp 4946 89
imp 4947 89
imp 4918 4948
imp 4949 89
imp 4950 89
imp 4917 4951
imp 4952 89
imp 1653 1655
imp 932 1655
imp 1628 985
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 1737
imp 4961 89
imp 4962 89
imp 4955 4963
imp 4964 89
imp 4965 89
imp 4954 4966
imp 4967 89
imp 3629 930
imp 4842 1883
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
* 618 1
= 4975 5
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 1848 4980
imp 3624 4981
imp 4982 89
imp 4974 4983
imp 4984 89
imp 4985 89
imp 1867 4986
imp 4987 89
imp 4988 89
imp 4969 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
= 1 132
imp 4994 4995
all 4996
imp 4968 4997
imp 3710 930
imp 3198 930
= 64 611
imp 5001 89
imp 4252 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 3198 89
* 784 1
= 5009 5
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
imp 5008 5014
imp 3705 5015
imp 5016 89
imp 5007 5017
imp 5018 89
imp 5019 89
imp 5000 5020
imp 5021 89
imp 5022 89
imp 4999 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 1961
all 5029
imp 4911 5030
all 5031
imp 4842 985
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 995 4980
imp 3624 5038
imp 5039 89
imp 5037 5040
imp 5041 89
imp 5042 89
imp 933 5043
imp 5044 89
imp 5045 89
imp 4969 5046
imp 5047 89
imp 3793 930
imp 4287 1883
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
* 817 1
= 5055 5
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
imp 1848 5060
imp 3788 5061
imp 5062 89
imp 5054 5063
imp 5064 89
imp 5065 89
imp 1867 5066
imp 5067 89
imp 5068 89
imp 5049 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 1961
all 5075
imp 5048 5076
all 5077
all 5078
spec 1967 117 2266
spec 5079 5 5080
spec 5032 17 5081
spec 4998 51 5082
imp 196 1655
imp 1628 1990
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
= 1588 51
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 197 5094
imp 1554 5095
imp 5096 89
imp 5089 5097
imp 5098 89
imp 5099 89
imp 5084 5100
imp 5101 89
imp 5102 89
imp 4954 5103
imp 5104 89
imp 4929 5105
imp 1554 5106
imp 777 1571
all 5108
all 5109
imp 5110 871
imp 5111 89
imp 5112 89
imp 255 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 1881 1990
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
= 1849 51
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
imp 197 5131
imp 1847 5132
imp 5133 89
imp 5126 5134
imp 5135 89
imp 5136 89
imp 1276 5137
imp 5138 89
imp 5139 89
imp 1866 5140
imp 5141 89
imp 5121 5142
imp 1847 5143
all 5144
spec 2015 117 2266
spec 5145 17 5146
spec 5107 5 5147
mp 994 5148 2266
mp 1431 5149 2266
mp 4953 5083 5150
spec 4916 1 5151
mp 1748 5152 2266
intro 5153
intro 5154
gen 5155
gen 5156
intro 5157
gen 5158
gen 5159
mp 2023 4895 5160
intro 5161
spec 186 51 2266
imp 729 1306
imp 994 5164
imp 113 1306
imp 1031 5166
all 5167
spec 130 239 2266
spec 5168 17 5169
spec 5165 51 5170
mp 1087 5171 2266
mp 1091 5172 2266
mp 2121 5163 5173
intro 5174
dne 5175
intro 5176
mp 1275 2266 5177
imp 1257 351
imp 1451 351
all 5180
spec 1273 17 2266
spec 3954 17 3955
mp 3952 5183 3957
mp 1087 5184 2266
mp 592 5182 5185
spec 5181 5 5186
spec 5179 1 5187
mp 882 5188 2266
mp 351 4874 5189
mp 2566 5190 4881
intro 5191
mp 196 5192 2266
intro 5193
dne 5194
intro 5195
mp 1276 2266 5196
imp 53 89
imp 882 5198
imp 5199 89
spec 1993 1 2266
mp 882 2266 2266
spec 53 1 2266
mp 53 5202 5203
intro 5204
mp 5200 5201 5205
intro 5206
mp 1995 2266 5207
= 17 51
= 51 17
imp 1306 3062
spec 194 51 2266
spec 5211 17 5212
mp 1087 5213 2266
refl 17
law 5215
subst 4915 17 51 2266 5216
mp 5210 5214 5217
intro 5218
spec 1987 17 2266
mp 1999 5220 2266
mp 5209 5219 5221
intro 5222
intro 5223
intro 5224
mp 2002 5208 5225
intro 5226
mp 2005 5197 5227
intro 5228
mp 2008 5178 5229
intro 5230
intro 5231
intro 5232
gen 5233
gen 5234
gen 5235
mp 2016 5162 5236
intro 5237
spec 1981 1 2266
spec 1980 51 5239
mp 1986 5240 2266
spec 92 1 2266
mp 92 5241 5242
intro 5243
gen 5244
mp 1988 5238 5245
intro 5246
imp 383 3140
imp 126 5248
spec 219 5 2266
spec 5249 1 5250
mp 1398 4744 2266
mp 197 5252 2266
mp 113 5251 5253
spec 1971 1 2266
spec 1970 5 5255
mp 387 5256 2266
mp 4937 5257 2266
mp 209 5254 5258
mp 109 2266 5259
intro 5260
subst 1961 5 0 2266 3157
subst 109 0 5 5262 2266
intro 5263
= 48 17
imp 5265 89
all 5266
imp 5267 89
spec 1977 5 2266
subst 515 1 0 2266 2266
mp 5268 5269 5270
mp 930 5264 5271
subst 2326 1 5 5272 3146
mp 109 2266 5273
intro 5274
mp 197 5261 5275
intro 5276
dne 5277
mp 109 2266 5278
intro 5279
subst 3140 0 1 4881 2266
intro 5281
spec 1977 1 2266
subst 387 5 0 2266 2266
mp 1976 5283 5284
mp 196 5282 5285
mp 109 2266 5286
intro 5287
mp 4937 5280 5288
intro 5289
dne 5290
intro 5291
intro 5292
gen 5293
gen 5294
mp 1982 5247 5295
intro 5296
spec 49 1 2266
* 0 5
= 1 5299
refl 48
law 5301
subst 5300 48 5 2266 5302
subst 3140 48 0 5298 5303
mp 930 2266 5304
intro 5305
gen 5306
mp 1975 2266 5307
intro 5308
dne 5309
intro 5310
gen 5311
mp 1978 5297 5312
intro 5313
+ 153 1
= 5315 17
imp 5316 89
all 5317
imp 5318 89
= 118 153
imp 5320 89
all 5321
imp 5322 89
= 133 151
imp 5324 89
all 5325
imp 5326 89
= 152 5
imp 5328 89
all 5329
imp 5330 89
imp 5331 729
imp 5327 5332
= 1649 17
imp 5334 89
all 5335
imp 5336 89
imp 113 2534
imp 5337 5338
all 5339
spec 130 17 2266
spec 5340 70 5341
spec 5333 5 5342
= 133 3033
imp 5344 89
all 5345
imp 5346 89
imp 351 5347
spec 378 17 2266
spec 5348 1 5349
mp 196 2266 3126
intro 5351
mp 2567 3072 5352
mp 351 5350 5353
mp 5323 5343 5354
= 153 1
imp 5356 5331
spec 115 70 2266
spec 5357 5 5358
mp 1395 5359 2266
mp 5319 5355 5360
intro 5361
* 17 0
mul0 17
law 5364
= 153 360
refl 70
law 5367
subst 5366 1 0 2266 5368
subst 5356 5363 0 5365 5369
= 1 153
subst 5371 70 5 2266 5368
subst 3140 70 0 5370 5372
mp 930 2266 5373
intro 5374
mp 197 5362 5375
mp 122 2266 5376
intro 5377
gen 5378
mp 1397 2266 5379
intro 5380
dne 5381
intro 5382
intro 5383
gen 5384
gen 5385
mp 1972 5314 5386
intro 5387
= 5 117
imp 3629 932
imp 3198 932
imp 1502 3647
all 5392
all 5393
imp 5394 1672
imp 5395 89
imp 5396 89
imp 255 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
= 1684 611
imp 5406 89
imp 5405 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
= 4975 17
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
imp 5008 5417
imp 3624 5418
imp 5419 89
imp 5412 5420
imp 5421 89
imp 5422 89
imp 5391 5423
imp 5424 89
imp 5425 89
imp 5390 5426
imp 5427 89
imp 3661 5002
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5008 4980
imp 3624 5434
imp 5435 89
imp 5433 5436
imp 5437 89
imp 5438 89
imp 3199 5439
imp 5440 89
imp 5441 89
imp 3630 5442
imp 5443 89
= 17 132
imp 5444 5445
imp 5428 5446
imp 3710 1655
imp 3239 1655
imp 1597 3729
all 5450
all 5451
imp 5452 1617
imp 5453 89
imp 5454 89
imp 255 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
= 1258 618
imp 5464 89
imp 5463 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 3239 89
= 5009 117
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 5471 5476
imp 3705 5477
imp 5478 89
imp 5470 5479
imp 5480 89
imp 5481 89
imp 5449 5482
imp 5483 89
imp 5484 89
imp 5448 5485
imp 5486 89
imp 3239 930
= 64 618
imp 5489 89
imp 4252 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5471 5014
imp 3705 5496
imp 5497 89
imp 5495 5498
imp 5499 89
imp 5500 89
imp 5488 5501
imp 5502 89
imp 5503 89
imp 4999 5504
imp 5505 89
imp 5506 1905
imp 5487 5507
all 5508
imp 3793 1804
imp 3314 1804
imp 2640 3811
all 5512
all 5513
imp 5514 2660
imp 5515 89
imp 5516 89
imp 255 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
= 1258 784
imp 5526 89
imp 5525 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 3314 89
= 5055 117
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
imp 5533 5538
imp 3788 5539
imp 5540 89
imp 5532 5541
imp 5542 89
imp 5543 89
imp 5511 5544
imp 5545 89
imp 5546 89
imp 5510 5547
imp 5548 89
imp 3314 930
= 64 784
imp 5551 89
imp 4287 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5533 5060
imp 3788 5558
imp 5559 89
imp 5557 5560
imp 5561 89
imp 5562 89
imp 5550 5563
imp 5564 89
imp 5565 89
imp 5049 5566
imp 5567 89
= 132 5
imp 5568 5569
imp 5549 5570
all 5571
all 5572
+ 1555 1
= 5574 51
imp 5575 89
all 5576
imp 5577 89
imp 5578 1655
= 784 0
imp 5580 1655
v n15
* 5 5582
s 5583
+ 5584 1
= 5585 281
imp 5586 89
all 5587
imp 5588 89
+ 286 5583
= 132 5590
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
imp 5589 5595
imp 5596 89
imp 274 5597
imp 1597 5598
all 5599
all 5600
imp 5601 1617
imp 5602 89
imp 5603 89
imp 255 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
= 1258 817
imp 5613 89
imp 5612 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
= 240 1555
imp 5620 89
all 5621
imp 5622 89
imp 5580 89
* 1555 1
= 5625 117
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
imp 5624 5630
imp 5623 5631
imp 5632 89
imp 5619 5633
imp 5634 89
imp 5635 89
imp 5581 5636
imp 5637 89
imp 5638 89
imp 5579 5639
imp 5640 89
imp 5578 930
imp 5580 930
imp 937 5598
all 5644
all 5645
imp 5646 972
imp 5647 89
imp 5648 89
imp 255 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
= 64 817
imp 5658 89
imp 5657 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
= 5625 5
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 5624 5669
imp 5623 5670
imp 5671 89
imp 5664 5672
imp 5673 89
imp 5674 89
imp 5643 5675
imp 5676 89
imp 5677 89
imp 5642 5678
imp 5679 89
imp 5680 1905
imp 5641 5681
all 5682
all 5683
all 5684
+ 1806 1
= 5686 51
imp 5687 89
all 5688
imp 5689 89
imp 5690 1655
v n16
* 5 5692
s 5693
+ 5694 1
= 5695 281
imp 5696 89
all 5697
imp 5698 89
+ 286 5693
= 132 5700
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
imp 5699 5705
imp 5706 89
imp 274 5707
imp 1597 5708
all 5709
all 5710
imp 5711 1617
imp 5712 89
imp 5713 89
imp 255 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5722 1838
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
= 240 1806
imp 5728 89
all 5729
imp 5730 89
* 1806 1
= 5732 117
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
imp 1848 5737
imp 5731 5738
imp 5739 89
imp 5727 5740
imp 5741 89
imp 5742 89
imp 1805 5743
imp 5744 89
imp 5745 89
imp 5691 5746
imp 5747 89
imp 5690 930
imp 937 5708
all 5750
all 5751
imp 5752 972
imp 5753 89
imp 5754 89
imp 255 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 1883
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
= 5732 5
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 1848 5773
imp 5731 5774
imp 5775 89
imp 5768 5776
imp 5777 89
imp 5778 89
imp 1867 5779
imp 5780 89
imp 5781 89
imp 5749 5782
imp 5783 89
imp 5784 1905
imp 5748 5785
all 5786
all 5787
all 5788
all 5789
spec 1912 275 2266
spec 5790 132 5791
spec 5685 5 5792
spec 5573 1 5793
spec 5509 117 5794
spec 5447 17 5795
mp 1904 5796 2266
mp 1865 5797 2266
mp 5389 2266 5798
intro 5799
gen 5800
mp 1959 2266 5801
intro 5802
dne 5803
intro 5804
gen 5805
intro 5806
gen 5807
gen 5808
gen 5809
gen 5810
mp 1968 5388 5811
intro 5812
imp 1802 932
imp 1804 932
imp 4153 1883
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5820 1896
imp 5821 89
imp 5822 89
imp 5815 5823
imp 5824 89
imp 5825 89
imp 5814 5826
imp 5827 89
imp 5828 89
all 5829
= 117 17
= 1684 275
imp 5832 89
imp 1836 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
= 1849 17
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 1848 5843
imp 1847 5844
imp 5845 89
imp 5838 5846
imp 5847 89
imp 5848 89
imp 1805 5849
imp 5850 89
imp 5851 89
imp 1803 5852
imp 5853 89
= 1258 611
imp 5855 89
imp 3661 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
= 4975 117
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
imp 5008 5866
imp 3624 5867
imp 5868 89
imp 5861 5869
imp 5870 89
imp 5871 89
imp 3199 5872
imp 5873 89
imp 5874 89
imp 3630 5875
imp 5876 89
imp 3629 1655
imp 3198 1655
imp 4189 5002
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5884 5436
imp 5885 89
imp 5886 89
imp 5879 5887
imp 5888 89
imp 5889 89
imp 5878 5890
imp 5891 89
= 132 117
imp 5892 5893
imp 5877 5894
imp 3710 3198
imp 3244 3729
all 5897
all 5898
imp 5899 3263
imp 5900 89
imp 5901 89
imp 255 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
* 1 132
= 5911 618
imp 5912 89
imp 5910 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
= 5009 132
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 5471 5923
imp 3705 5924
imp 5925 89
imp 5918 5926
imp 5927 89
imp 5928 89
imp 3240 5929
imp 5930 89
imp 5931 89
imp 5896 5932
imp 5933 89
= 275 5
imp 5506 5935
imp 5934 5936
all 5937
imp 3793 3239
imp 3314 3239
= 174 3631
imp 5941 89
all 5942
imp 5943 89
imp 5944 3811
all 5945
all 5946
* 2904 5
s 5948
= 759 5949
imp 5950 89
all 5951
imp 5952 89
* 1 5949
+ 5954 117
= 17 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5953 5960
imp 5961 89
imp 5962 89
imp 5947 5963
imp 5964 89
imp 5965 89
imp 255 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 5527
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 5541
imp 5980 89
imp 5981 89
imp 5940 5982
imp 5983 89
imp 5984 89
imp 5939 5985
imp 5986 89
= 611 5
imp 5568 5988
imp 5987 5989
all 5990
all 5991
spec 5685 117 5792
spec 5992 5 5993
spec 5938 17 5994
spec 5895 1 5995
mp 5854 5996 2266
mp 5828 5997 2266
mp 5831 2266 5998
intro 5999
gen 6000
mp 5830 2266 6001
intro 6002
dne 6003
mp 37 2266 6004
intro 6005
gen 6006
mp 1933 2266 6007
intro 6008
dne 6009
intro 6010
intro 6011
gen 6012
gen 6013
gen 6014
gen 6015
mp 1957 5813 6016
intro 6017
imp 1802 89
= 25 132
imp 6020 89
all 6021
imp 6022 89
imp 2040 2612
imp 2534 6024
spec 219 117 2266
spec 6025 5 6026
= 59 611
imp 6028 89
all 6029
imp 6030 89
imp 1836 6031
all 6032
imp 6033 1634
imp 1634 6033
imp 6035 89
imp 6034 6036
imp 1881 1882
all 6038
imp 5405 5001
all 6040
= 59 618
imp 6042 89
all 6043
imp 6044 89
imp 3661 6045
all 6046
imp 6047 3044
imp 3044 6047
imp 6049 89
imp 6048 6050
imp 6051 89
imp 4980 6052
imp 6041 6053
imp 5008 6054
imp 3624 6055
imp 4252 5489
all 6057
= 59 784
imp 6059 89
all 6060
imp 6061 89
imp 5910 6062
all 6063
= 1798 17
imp 6065 89
all 6066
imp 6067 89
imp 6064 6068
imp 6068 6064
imp 6070 89
imp 6069 6071
imp 6072 89
imp 5014 6073
imp 6058 6074
imp 5471 6075
imp 3705 6076
all 6077
imp 4287 984
all 6079
imp 5974 596
all 6081
= 3625 17
imp 6083 89
all 6084
imp 6085 89
imp 6082 6086
imp 6086 6082
imp 6088 89
imp 6087 6089
imp 6090 89
imp 5060 6091
imp 6080 6092
imp 995 6093
imp 3788 6094
all 6095
all 6096
imp 5657 984
all 6098
imp 5612 596
all 6100
imp 6101 1634
imp 1634 6101
imp 6103 89
imp 6102 6104
imp 6105 89
imp 5669 6106
imp 6099 6107
imp 995 6108
imp 5623 6109
all 6110
all 6111
all 6112
spec 1647 275 2266
spec 6113 117 6114
spec 6097 132 6115
spec 6078 5 6116
spec 6056 1 6117
= 3625 5
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
= 7 618
imp 6124 89
all 6125
imp 6126 89
imp 6123 6127
spec 341 275 2266
spec 6128 51 6129
mp 6019 6130 2266
mp 1847 6118 6131
mp 1848 6132 2266
imp 5405 5002
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6138 5436
imp 6139 89
imp 6140 89
imp 5391 6141
imp 6142 89
imp 6143 89
imp 5390 6144
imp 6145 89
imp 6146 6041
imp 5506 6058
all 6148
imp 4287 985
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 995 5060
imp 3788 6155
imp 6156 89
imp 6154 6157
imp 6158 89
imp 6159 89
imp 933 6160
imp 6161 89
imp 6162 89
imp 5049 6163
imp 6164 89
imp 6165 6080
all 6166
all 6167
spec 1720 275 2266
spec 6168 132 6169
spec 6149 5 6170
spec 6147 1 6171
mp 1904 6172 2266
mp 6039 6133 6173
imp 6146 5435
imp 5506 5497
all 6176
imp 6165 6156
all 6178
all 6179
spec 1725 275 2266
spec 6180 132 6181
spec 6177 5 6182
spec 6175 1 6183
mp 1904 6184 2266
mp 1847 6185 6131
mp 1848 6186 2266
mp 1893 6174 6187
mp 6034 2266 2266
intro 6189
intro 6190
mp 6037 6188 6191
intro 6192
dne 6193
imp 5444 6047
imp 4252 6062
all 6196
imp 5506 6197
all 6198
imp 4287 596
all 6200
imp 6165 6201
all 6202
all 6203
spec 1766 275 2266
spec 6204 132 6205
spec 6199 117 6206
spec 6195 17 6207
mp 1865 6208 2266
mp 6033 6194 6209
mp 1634 6027 6210
imp 1881 6031
all 6212
imp 6213 6023
imp 6023 6213
imp 6215 89
imp 6214 6216
imp 1836 1837
all 6218
imp 3661 5001
all 6220
imp 5405 6045
all 6222
= 118 275
imp 6224 89
all 6225
imp 6226 89
imp 6223 6227
imp 6227 6223
imp 6229 89
imp 6228 6230
imp 6231 89
imp 4980 6232
imp 6221 6233
imp 5008 6234
imp 3624 6235
imp 5463 6062
all 6237
imp 6238 1634
imp 1634 6238
imp 6240 89
imp 6239 6241
imp 6242 89
imp 5014 6243
imp 6058 6244
imp 5471 6245
imp 3705 6246
all 6247
imp 5525 596
all 6249
imp 6250 5337
imp 5337 6250
imp 6252 89
imp 6251 6253
imp 6254 89
imp 5060 6255
imp 6080 6256
imp 995 6257
imp 3788 6258
all 6259
all 6260
spec 6113 5 6114
spec 6261 132 6262
spec 6248 117 6263
spec 6236 17 6264
mp 1847 6265 6131
mp 1848 6266 2266
imp 5444 6221
spec 6149 117 6170
spec 6268 17 6269
mp 1865 6270 2266
mp 6219 6267 6271
imp 5444 5435
spec 6177 117 6182
spec 6273 17 6274
mp 1865 6275 2266
mp 1847 6276 6131
mp 1848 6277 2266
mp 1854 6272 6278
mp 6214 2266 2266
intro 6280
intro 6281
mp 6217 6279 6282
intro 6283
dne 6284
imp 6146 6223
spec 6199 5 6206
spec 6286 1 6287
mp 1904 6288 2266
mp 6213 6285 6289
mp 6023 6211 6290
mp 1905 2266 6291
intro 6292
imp 1881 1770
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 1776 1893
imp 1847 6299
imp 6300 89
imp 6298 6301
imp 6302 89
imp 6303 89
imp 1768 6304
imp 6305 89
imp 6306 89
imp 1866 6307
imp 6308 89
imp 1025 932
imp 5405 1770
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 1776 4980
imp 3624 6316
imp 6317 89
imp 6315 6318
imp 6319 89
imp 6320 89
imp 6310 6321
imp 6322 89
imp 6323 89
imp 5390 6324
imp 6325 89
imp 6326 932
imp 4252 1770
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 1776 5014
imp 3705 6333
imp 6334 89
imp 6332 6335
imp 6336 89
imp 6337 89
imp 1768 6338
imp 6339 89
imp 6340 89
imp 4999 6341
imp 6342 89
imp 6343 930
all 6344
spec 1791 275 2266
spec 6345 5 6346
spec 6327 1 6347
imp 196 932
= 1684 5
imp 6350 89
imp 5405 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 197 5417
imp 3624 6357
imp 6358 89
imp 6356 6359
imp 6360 89
imp 6361 89
imp 6349 6362
imp 6363 89
imp 6364 89
imp 5390 6365
imp 6366 89
subst 6367 132 0 2266 2266
mp 6309 6348 6368
subst 1961 5 0 6369 3157
imp 1025 1655
= 1258 0
imp 6372 89
imp 1836 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
imp 1776 1854
imp 1847 6379
imp 6380 89
imp 6378 6381
imp 6382 89
imp 6383 89
imp 6371 6384
imp 6385 89
imp 6386 89
imp 1803 6387
imp 6388 89
imp 1025 1804
imp 3661 1770
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6395 6318
imp 6396 89
imp 6397 89
imp 6390 6398
imp 6399 89
imp 6400 89
imp 3630 6401
imp 6402 89
imp 6403 1804
spec 6345 117 6346
spec 6404 17 6405
imp 196 1804
= 5911 5
imp 6408 89
imp 3661 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
= 4975 132
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 197 6419
imp 3624 6420
imp 6421 89
imp 6414 6422
imp 6423 89
imp 6424 89
imp 6407 6425
imp 6426 89
imp 6427 89
imp 3630 6428
imp 6429 89
subst 6430 132 0 2266 2266
mp 6389 6406 6431
subst 2612 0 5 6370 6432
mp 1905 2266 6433
intro 6434
mp 1848 6293 6435
intro 6436
dne 6437
mp 1905 2266 6438
intro 6439
imp 6146 5390
imp 5506 4999
all 6442
imp 6165 5049
all 6444
all 6445
spec 1796 275 2266
spec 6446 132 6447
spec 6443 5 6448
spec 6441 1 6449
mp 1904 6450 2266
mp 1802 6451 2266
subst 1961 5 0 6452 3157
imp 5444 3630
spec 6443 117 6448
spec 6454 17 6455
mp 1865 6456 2266
mp 1802 6457 2266
subst 2612 0 5 6453 6458
mp 1905 2266 6459
intro 6460
mp 6019 6440 6461
intro 6462
dne 6463
intro 6464
intro 6465
gen 6466
gen 6467
gen 6468
gen 6469
gen 6470
gen 6471
mp 1913 6018 6472
intro 6473
mp 929 2266 2266
intro 6475
mp 1003 2266 2266
intro 6477
intro 6478
mp 1005 2266 6479
intro 6480
dne 6481
mp 1003 6476 6482
intro 6483
mp 990 2266 2266
intro 6485
intro 6486
mp 1005 2266 6487
intro 6488
dne 6489
mp 990 6484 6490
intro 6491
mp 1006 2266 2266
intro 6493
intro 6494
mp 1008 2266 6495
intro 6496
dne 6497
mp 1006 6492 6498
intro 6499
mp 933 2266 2266
intro 6501
intro 6502
mp 1008 2266 6503
intro 6504
dne 6505
mp 933 6500 6506
intro 6507
mp 1009 2266 2266
intro 6509
intro 6510
mp 1011 2266 6511
intro 6512
dne 6513
mp 1009 6508 6514
intro 6515
mp 931 2266 2266
intro 6517
intro 6518
mp 1011 2266 6519
intro 6520
dne 6521
mp 931 6516 6522
intro 6523
mp 1012 6524 2266
intro 6525
intro 6526
gen 6527
gen 6528
gen 6529
gen 6530
mp 1797 6474 6531
intro 6532
mp 1025 2266 3125
intro 6534
mp 1779 2266 2266
intro 6536
intro 6537
mp 1781 2266 6538
intro 6539
dne 6540
mp 1779 6535 6541
intro 6542
mp 1775 2266 2266
intro 6544
intro 6545
mp 1781 2266 6546
intro 6547
dne 6548
mp 1775 6543 6549
intro 6550
mp 1782 2266 2266
intro 6552
intro 6553
mp 1784 2266 6554
intro 6555
dne 6556
mp 1782 6551 6557
intro 6558
mp 1768 2266 2266
intro 6560
intro 6561
mp 1784 2266 6562
intro 6563
dne 6564
mp 1768 6559 6565
intro 6566
mp 1785 2266 2266
intro 6568
intro 6569
mp 1787 2266 6570
intro 6571
dne 6572
mp 1785 6567 6573
intro 6574
mp 1275 2266 2266
intro 6576
intro 6577
mp 1787 2266 6578
intro 6579
dne 6580
mp 1275 6575 6581
intro 6582
mp 1788 6583 2266
intro 6584
gen 6585
gen 6586
gen 6587
mp 1792 6533 6588
intro 6589
spec 594 5 2266
imp 1683 1685
imp 1865 6592
imp 3661 5407
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 6598 5420
imp 6599 89
imp 6600 89
imp 3199 6601
imp 6602 89
imp 6603 89
imp 3630 6604
imp 6605 89
imp 1836 1882
imp 6606 6607
all 6608
= 1684 618
imp 6610 89
imp 3743 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
= 5009 17
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 5471 6621
imp 3705 6622
imp 6623 89
imp 6616 6624
imp 6625 89
imp 6626 89
imp 3712 6627
imp 6628 89
imp 6629 89
imp 3711 6630
imp 6631 89
imp 4842 5001
imp 6632 6633
all 6634
all 6635
imp 3825 1686
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
= 5055 17
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 1692 6646
imp 3788 6647
imp 6648 89
imp 6641 6649
imp 6650 89
imp 6651 89
imp 1656 6652
imp 6653 89
imp 6654 89
imp 3794 6655
imp 6656 89
imp 4252 984
imp 6657 6658
all 6659
all 6660
all 6661
spec 1714 132 2266
spec 6662 117 6663
spec 6636 17 6664
spec 6609 5 6665
spec 6593 1 6666
mp 1708 6667 2266
mp 983 6668 2266
mp 984 6591 6669
intro 6670
intro 6671
gen 6672
intro 6673
gen 6674
gen 6675
gen 6676
gen 6677
mp 1767 6590 6678
intro 6679
imp 4153 1914
all 6681
imp 4782 2660
imp 6683 89
imp 6684 89
imp 255 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 6693 471
all 6694
imp 6695 3044
imp 3044 6695
imp 6697 89
imp 6696 6698
imp 6699 89
imp 1893 6700
imp 6682 6701
imp 1692 6702
imp 1847 6703
imp 4842 1882
all 6705
imp 4804 3263
imp 6707 89
imp 6708 89
imp 255 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6717 6031
all 6718
imp 6719 6068
imp 6068 6719
imp 6721 89
imp 6720 6722
imp 6723 89
imp 4980 6724
imp 6706 6725
imp 1848 6726
imp 3624 6727
all 6728
all 6658
imp 5944 3729
all 6731
all 6732
imp 6733 5963
imp 6734 89
imp 6735 89
imp 255 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6744 596
all 6745
imp 6746 6086
imp 6086 6746
imp 6748 89
imp 6747 6749
imp 6750 89
imp 5014 6751
imp 6730 6752
imp 995 6753
imp 3705 6754
all 6755
all 6756
imp 1597 3811
all 6758
all 6759
imp 6760 1617
imp 6761 89
imp 6762 89
imp 255 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 596
all 6772
imp 6773 1634
imp 1634 6773
imp 6775 89
imp 6774 6776
imp 6777 89
imp 5060 6778
imp 6080 6779
imp 995 6780
imp 3788 6781
all 6782
all 6783
all 6784
spec 1647 132 2266
spec 6785 117 6786
spec 6757 17 6787
spec 6729 5 6788
spec 6704 1 6789
mp 1554 6790 2266
mp 995 6791 2266
imp 4153 1915
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 6797 4903
imp 6798 89
imp 6799 89
imp 1656 6800
imp 6801 89
imp 6802 89
imp 5814 6803
imp 6804 89
imp 6805 6682
imp 4991 6706
all 6807
imp 4252 985
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 995 5014
imp 3705 6814
imp 6815 89
imp 6813 6816
imp 6817 89
imp 6818 89
imp 933 6819
imp 6820 89
imp 6821 89
imp 4999 6822
imp 6823 89
imp 6824 6730
all 6825
all 6826
spec 1720 132 2266
spec 6827 17 6828
spec 6808 5 6829
spec 6806 1 6830
mp 1745 6831 2266
mp 1587 6792 6832
imp 6805 4902
imp 4991 4982
all 6835
imp 6824 6815
all 6837
all 6838
spec 1725 132 2266
spec 6839 17 6840
spec 6836 5 6841
spec 6834 1 6842
mp 1745 6843 2266
mp 1554 6844 2266
mp 995 6845 2266
mp 1593 6833 6846
mp 1635 2266 2266
intro 6848
intro 6849
mp 1638 6847 6850
intro 6851
dne 6852
mp 1630 6853 2266
mp 1634 2266 6854
intro 6855
gen 6856
mp 1747 2266 6857
intro 6858
dne 6859
intro 6860
gen 6861
intro 6862
mp 1751 2266 6863
imp 1748 89
all 6865
imp 1881 985
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
imp 995 1893
imp 1847 6872
imp 6873 89
imp 6871 6874
imp 6875 89
imp 6876 89
imp 933 6877
imp 6878 89
imp 6879 89
imp 1866 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
spec 1019 17 2266
spec 6888 1 6889
imp 4929 515
all 6891
mp 1636 2266 2266
intro 6893
intro 6894
mp 1638 6847 6895
intro 6896
dne 6897
imp 6805 89
all 6899
imp 6900 89
imp 4994 2534
spec 6902 5 2266
spec 6899 1 2266
mp 1745 6904 2266
intro 6905
mp 6901 6903 6906
mp 1634 6898 6907
mp 1630 2266 6908
intro 6909
gen 6910
mp 1747 2266 6911
intro 6912
dne 6913
mp 6892 2266 6914
intro 6915
gen 6916
mp 6866 6890 6917
intro 6918
dne 6919
intro 6920
mp 1752 6864 6921
intro 6922
intro 6923
intro 6924
gen 6925
gen 6926
gen 6927
mp 1760 6680 6928
intro 6929
mp 994 2266 2266
mp 995 6931 2266
intro 6932
mp 1003 6933 6482
intro 6934
mp 990 6935 6490
intro 6936
mp 1006 6937 6498
intro 6938
mp 933 6939 6506
intro 6940
mp 1009 6941 6514
intro 6942
mp 931 6943 6522
intro 6944
mp 1012 6945 2266
intro 6946
intro 6947
intro 6948
gen 6949
gen 6950
gen 6951
gen 6952
mp 1726 6930 6953
intro 6954
intro 6669
gen 6956
intro 6957
gen 6958
gen 6959
gen 6960
gen 6961
mp 1721 6955 6962
intro 6963
= 1359 132
imp 1659 1521
imp 6966 89
imp 6967 89
imp 255 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 1825 4650
imp 6977 89
imp 6978 89
imp 255 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 1836 109
imp 6987 6988
imp 3650 4686
imp 6990 89
imp 6991 89
imp 255 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 3661 109
imp 7000 7001
all 7002
imp 4241 1420
imp 7004 89
imp 7005 89
imp 255 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 4252 109
imp 7014 7015
all 7016
all 7017
spec 1436 275 2266
spec 7018 117 7019
spec 7003 1 7020
spec 6989 5 7021
mp 1683 7022 2266
mp 6976 7023 2266
subst 1837 1 5 7024 2266
intro 7025
mp 1685 2266 2266
intro 7027
intro 7028
mp 1687 2266 7029
intro 7030
dne 7031
mp 1685 7026 7032
intro 7033
mp 1687 2266 4399
intro 7035
dne 7036
mp 1683 7034 7037
intro 7038
mp 1688 7039 2266
mp 6965 2266 7040
intro 7041
gen 7042
mp 1690 2266 7043
intro 7044
dne 7045
intro 7046
mp 1699 2266 2266
intro 7048
intro 7049
mp 1701 2266 7050
intro 7051
dne 7052
mp 1699 7047 7053
intro 7054
mp 1691 2266 2266
intro 7056
intro 7057
mp 1701 2266 7058
intro 7059
dne 7060
mp 1691 7055 7061
intro 7062
mp 1702 2266 2266
intro 7064
intro 7065
mp 1704 2266 7066
intro 7067
dne 7068
mp 1702 7063 7069
intro 7070
mp 1656 2266 2266
intro 7072
intro 7073
mp 1704 2266 7074
intro 7075
dne 7076
mp 1656 7071 7077
intro 7078
mp 1705 2266 2266
intro 7080
intro 7081
mp 1707 2266 7082
intro 7083
dne 7084
mp 1705 7079 7085
intro 7086
mp 1654 2266 2266
intro 7088
intro 7089
mp 1707 2266 7090
intro 7091
dne 7092
mp 1654 7087 7093
intro 7094
mp 1708 7095 2266
intro 7096
intro 7097
gen 7098
gen 7099
gen 7100
gen 7101
gen 7102
mp 1715 6964 7103
intro 7104
imp 1585 89
all 7106
imp 3696 89
all 7108
imp 7109 89
spec 1393 132 2266
spec 7110 5 7111
imp 6693 89
all 7113
imp 3778 89
all 7115
imp 7116 89
spec 1393 275 2266
spec 7117 132 7118
* 4041 1
= 7120 275
imp 7121 89
all 7122
imp 7123 89
* 17 117
= 7120 7125
imp 7126 89
all 7127
imp 7128 89
* 4079 1
= 7130 153
imp 7131 89
all 7132
imp 7133 89
imp 7134 5013
imp 995 7135
* 151 1
= 7137 3033
imp 7138 89
all 7139
imp 7140 89
imp 7141 1398
imp 1692 7142
all 7143
spec 1549 5 2266
spec 7144 611 7145
spec 7136 17 7146
= 275 1
spec 49 17 2266
subst 6372 0 5 5262 7149
= 1 7125
refl 1359
law 7152
subst 7151 1359 132 2266 7153
subst 7148 1359 0 7150 7154
mp 1804 2266 7155
intro 7156
mp 4937 7147 7157
= 7130 5
imp 7159 89
all 7160
imp 7161 89
subst 7162 132 1359 7154 2266
mp 7129 7158 7163
mp 5865 2266 7164
intro 7165
= 7120 5
imp 7167 89
all 7168
imp 7169 89
= 7130 17
imp 7171 89
all 7172
imp 7173 89
imp 1398 7162
imp 7174 7175
* 4113 1
= 7177 17
imp 7178 89
all 7179
imp 7180 89
= 7177 5
imp 7182 89
all 7183
imp 7184 89
imp 1398 7185
imp 7181 7186
all 7187
spec 1406 1186 2266
spec 7188 1 7189
spec 7176 132 7190
imp 2829 1822
all 7192
all 7193
= 4115 2837
imp 7195 89
all 7196
imp 7197 89
+ 2842 4113
= 17 7199
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
imp 7198 7204
imp 7205 89
imp 7206 89
imp 7194 7207
imp 7208 89
imp 7209 89
imp 255 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
= 313 611
imp 7219 89
all 7220
imp 7221 89
= 2041 618
imp 7223 89
all 7224
imp 7225 89
imp 2867 3647
all 7227
all 7228
* 275 1555
s 7230
+ 7231 1
= 7232 2875
imp 7233 89
all 7234
imp 7235 89
+ 2880 7230
= 17 7237
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
imp 7236 7242
imp 7243 89
imp 7244 89
imp 7229 7245
imp 7246 89
imp 7247 89
imp 255 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 6717 7162
imp 7256 7257
imp 7226 7258
= 2411 784
imp 7260 89
all 7261
imp 7262 89
imp 2908 3729
all 7264
all 7265
imp 7266 2928
imp 7267 89
imp 7268 89
imp 255 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 6744 1398
imp 7277 7278
imp 7263 7279
all 7280
imp 4207 3811
all 7282
all 7283
imp 7284 4227
imp 7285 89
imp 7286 89
imp 255 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 4287 1398
imp 7295 7296
imp 4202 7297
all 7298
all 7299
imp 1502 5598
all 7301
all 7302
imp 7303 1521
imp 7304 89
imp 7305 89
imp 255 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 5657 1398
imp 7314 7315
imp 137 7316
all 7317
all 7318
all 7319
spec 1539 611 2266
spec 7320 402 7321
spec 7300 275 7322
spec 7281 1186 7323
spec 7259 1 7324
= 1798 132
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
spec 6128 117 6129
mp 7330 7331 2266
mp 7222 7325 7332
imp 4142 1521
imp 7334 89
imp 7335 89
imp 255 7336
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
= 4338 2875
imp 7345 89
all 7346
imp 7347 89
+ 2880 4336
= 17 7349
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 7348 7354
imp 7355 89
imp 7356 89
imp 7229 7357
imp 7358 89
imp 7359 89
imp 255 7360
imp 7361 89
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
imp 4189 7368
imp 887 3729
all 7370
all 7371
* 117 1806
s 7373
+ 7374 1
= 7375 896
imp 7376 89
all 7377
imp 7378 89
+ 901 7373
= 17 7380
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
imp 7379 7385
imp 7386 89
imp 7387 89
imp 7372 7388
imp 7389 89
imp 7390 89
imp 255 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 3860 7399
all 7400
spec 924 611 2266
spec 7401 117 7402
spec 7369 5 7403
mp 7344 7404 2266
mp 7218 7333 7405
mp 6693 7406 2266
mp 7170 7191 7407
spec 6718 1 2266
mp 6693 7409 2266
mp 471 7408 7410
mp 7124 7166 7411
intro 7412
imp 4189 1837
spec 7414 5 2266
mp 7344 7415 2266
mp 6965 7413 7416
mp 89 2266 7417
intro 7418
gen 7419
mp 7114 7119 7420
intro 7421
dne 7422
mp 89 2266 7423
intro 7424
gen 7425
mp 7107 7112 7426
intro 7427
dne 7428
intro 7429
dne 7430
intro 7431
mp 1635 2266 7432
imp 4153 89
all 7434
spec 7117 17 7118
= 70 275
imp 7437 89
all 7438
imp 7439 89
= 996 17
imp 7441 89
all 7442
imp 7443 89
imp 1398 1000
imp 7444 7445
all 7446
spec 1406 5 2266
spec 7447 1 7448
spec 1404 132 7449
= 3625 275
imp 7451 89
all 7452
imp 7453 89
= 2041 3249
imp 7455 89
all 7456
imp 7457 89
+ 3254 275
= 17 7459
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 7458 7464
imp 7465 89
imp 7466 89
imp 4804 7467
imp 7468 89
imp 7469 89
imp 255 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 4189 1402
imp 7478 7479
imp 7454 7480
= 3706 611
imp 7482 89
all 7483
imp 7484 89
= 313 5949
imp 7486 89
all 7487
imp 7488 89
+ 5954 132
= 17 7490
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 7489 7495
imp 7496 89
imp 7497 89
imp 6733 7498
imp 7499 89
imp 7500 89
imp 255 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 4673 2660
imp 7510 89
imp 7511 89
imp 255 7512
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 1398
imp 7509 7521
imp 7485 7522
all 7523
= 3789 117
imp 7525 89
all 7526
imp 7527 89
= 174 3713
imp 7529 89
all 7530
imp 7531 89
imp 7532 3811
all 7533
all 7534
* 4203 5
s 7536
= 313 7537
imp 7538 89
all 7539
imp 7540 89
* 1 7537
+ 7542 132
= 17 7543
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
imp 7541 7548
imp 7549 89
imp 7550 89
imp 7535 7551
imp 7552 89
imp 7553 89
imp 255 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 7562 7296
imp 7528 7563
all 7564
all 7565
spec 7320 275 7321
spec 7566 117 7567
spec 7524 5 7568
spec 7481 1 7569
mp 7329 7570 2266
mp 4793 7571 2266
mp 4153 7572 2266
mp 1398 7450 7573
spec 469 17 2266
spec 7414 1 2266
mp 4153 7576 2266
mp 1685 7575 7577
intro 7578
mp 471 7574 7579
mp 7440 2266 7580
intro 7581
gen 7582
mp 7435 7436 7583
intro 7584
dne 7585
intro 7586
gen 7587
intro 7588
mp 1636 7433 7589
intro 7590
intro 7591
intro 7592
intro 7593
intro 7594
gen 7595
gen 7596
gen 7597
gen 7598
gen 7599
mp 1648 7105 7600
intro 7601
spec 362 1 2266
= 132 198
imp 7604 89
all 7605
spec 203 117 2266
mp 1692 7607 2266
= 153 17
* 153 198
= 7610 225
* 151 198
* 117 198
= 7612 7613
= 151 117
imp 7614 7615
* 1460 198
= 7617 226
= 1460 5
imp 7618 7619
all 7620
spec 234 153 2266
spec 7621 17 7622
spec 7616 1 7623
= 7137 360
* 151 275
= 7626 1
* 132 117
* 7628 5
* 17 132
* 275 132
* 7631 17
= 7632 1
= 1588 4060
spec 66 132 2266
spec 7634 17 7635
subst 7633 151 7630 7636 2266
* 117 132
* 5 7638
= 1 7632
* 7638 5
* 132 275
* 7642 17
= 7643 1
* 117 1124
* 17 275
* 132 7646
= 7647 1
* 1059 132
* 7630 1
* 17 996
= 7650 7651
* 153 1
* 117 59
= 7653 7654
all 7655
spec 86 5 2266
spec 7656 117 7657
spec 7652 132 7658
* 153 132
= 7626 4060
= 996 5911
spec 66 117 2266
spec 7662 5 7663
refl 7660
law 7665
subst 7661 153 1059 7664 7666
= 1 7626
* 132 70
= 7137 7669
* 275 5
* 7671 1
* 275 59
= 7672 7673
all 7674
spec 86 117 2266
spec 7675 5 7676
spec 7670 132 7677
subst 7668 7660 7645 7678 7666
subst 7648 7660 7649 7667 7679
subst 7648 7649 7639 7659 7680
* 117 3033
* 132 3045
= 7683 996
spec 7634 5 7635
refl 7682
law 7686
subst 7684 3033 1124 7685 7687
* 7642 1
* 132 1588
= 7689 7690
spec 7675 132 7676
spec 7691 5 7692
subst 7644 7682 7645 7688 7693
subst 7644 7645 7639 7681 7694
= 7632 1684
spec 7634 117 7635
refl 7629
law 7698
subst 7696 7628 7638 7697 7699
subst 7633 7641 7639 7695 7700
subst 7640 7629 7639 7701 7699
subst 7627 7649 7639 7659 7667
subst 7627 7639 7629 7702 7703
subst 7627 7629 7630 7637 7704
subst 7625 132 198 2266 7705
mp 7611 7624 7706
mp 7609 2266 7707
intro 7708
gen 7709
mp 7606 7608 7710
intro 7711
dne 7712
mp 1395 7603 7713
intro 7714
mp 364 2266 7715
intro 7716
gen 7717
mp 1544 2266 7718
intro 7719
dne 7720
intro 7721
intro 7722
gen 7723
gen 7724
gen 7725
mp 1550 7602 7726
intro 7727
spec 7117 1 7118
= 996 117
imp 7730 89
all 7731
imp 7732 89
imp 1825 4761
imp 7734 89
imp 7735 89
imp 255 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
* 611 117
s 7745
+ 7746 1
= 7747 1603
imp 7748 89
all 7749
imp 7750 89
+ 1608 7745
= 17 7752
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
imp 7751 7757
imp 7758 89
imp 7759 89
imp 1825 7760
imp 7761 89
imp 7762 89
imp 255 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
* 618 132
s 7772
+ 7773 1
= 7774 2646
imp 7775 89
all 7776
imp 7777 89
+ 2651 7772
= 17 7779
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
imp 7778 7784
imp 7785 89
imp 7786 89
imp 3650 7787
imp 7788 89
imp 7789 89
imp 255 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
= 3033 1
imp 3661 7799
imp 7798 7800
imp 5899 4817
imp 7802 89
imp 7803 89
imp 255 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
imp 5910 109
imp 7812 7813
all 7814
imp 4276 1420
imp 7816 89
imp 7817 89
imp 255 7818
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
imp 4287 109
imp 7826 7827
all 7828
all 7829
spec 1436 611 2266
spec 7830 132 7831
spec 7815 360 7832
spec 7801 17 7833
imp 610 3647
all 7835
all 7836
= 7774 4511
imp 7838 89
all 7839
imp 7840 89
+ 4516 7772
= 17 7842
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
imp 7841 7847
imp 7848 89
imp 7849 89
imp 7837 7850
imp 7851 89
imp 7852 89
imp 255 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
+ 1806 618
= 174 7862
imp 7863 89
all 7864
imp 7865 89
imp 7866 3647
all 7867
all 7868
* 618 117
s 7870
+ 7871 1
+ 817 275
s 7873
* 7874 5
s 7875
= 7872 7876
imp 7877 89
all 7878
imp 7879 89
* 1 7876
+ 7881 7870
= 17 7882
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
imp 7880 7887
imp 7888 89
imp 7889 89
imp 7869 7890
imp 7891 89
imp 7892 89
imp 255 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 4842 7901
+ 3631 611
= 174 7903
imp 7904 89
all 7905
imp 7906 89
imp 7907 3729
all 7908
all 7909
* 784 117
s 7911
+ 7912 1
+ 1555 132
s 7914
* 7915 5
s 7916
= 7913 7917
imp 7918 89
all 7919
imp 7920 89
* 1 7917
+ 7922 7911
= 17 7923
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
imp 7921 7928
imp 7929 89
imp 7930 89
imp 7910 7931
imp 7932 89
imp 7933 89
imp 255 7934
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
imp 3860 7942
all 7943
= 2411 2646
imp 7945 89
all 7946
imp 7947 89
+ 2651 611
= 17 7949
imp 7950 89
all 7951
imp 7952 89
imp 7953 89
imp 7948 7954
imp 7955 89
imp 7956 89
imp 4782 7957
imp 7958 89
imp 7959 89
imp 255 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 777 3811
all 7969
all 7970
imp 7971 871
imp 7972 89
imp 7973 89
imp 255 7974
imp 7975 89
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
+ 3713 611
= 174 7983
imp 7984 89
all 7985
imp 7986 89
imp 7987 3811
all 7988
all 7989
+ 1806 132
s 7991
* 7992 5
s 7993
= 1462 7994
imp 7995 89
all 7996
imp 7997 89
* 1 7994
+ 7999 1460
= 17 8000
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
imp 7998 8005
imp 8006 89
imp 8007 89
imp 7990 8008
imp 8009 89
imp 8010 89
imp 255 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
imp 7982 8019
all 8020
all 8021
imp 6717 8022
imp 777 5598
all 8024
all 8025
imp 8026 871
imp 8027 89
imp 8028 89
imp 255 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 1456 5598
all 8038
all 8039
imp 8040 1480
imp 8041 89
imp 8042 89
imp 255 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8037 8051
all 8052
all 8053
imp 3860 8054
all 8055
spec 1497 611 2266
spec 8056 275 8057
spec 8023 117 8058
mp 7968 8059 2266
spec 7944 5 8060
spec 7902 1 8061
mp 3696 8062 2266
subst 7861 574 132 2266 8063
mp 7771 7834 8064
mp 7744 8065 2266
= 360 360
= 996 3033
imp 8068 89
spec 8069 1 2266
refl 360
law 8071
mp 8067 8070 8072
intro 8073
subst 1592 360 17 8066 8074
mp 7733 2266 8075
intro 8076
gen 8077
mp 7109 7729 8078
intro 8079
dne 8080
mp 364 2266 8081
intro 8082
gen 8083
mp 136 2266 8084
intro 8085
dne 8086
intro 8087
intro 8088
intro 8089
gen 8090
gen 8091
gen 8092
gen 8093
gen 8094
mp 1540 7728 8095
intro 8096
imp 887 953
all 8098
all 8099
imp 8100 1232
imp 8101 89
imp 8102 89
imp 255 8103
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
+ 784 883
= 174 8112
imp 8113 89
all 8114
imp 8115 89
imp 8116 953
all 8117
all 8118
+ 611 312
s 8120
* 8121 5
s 8122
= 1462 8123
imp 8124 89
all 8125
imp 8126 89
* 1 8123
+ 8128 1460
= 17 8129
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
imp 8127 8134
imp 8135 89
imp 8136 89
imp 8119 8137
imp 8138 89
imp 8139 89
imp 255 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
imp 8111 8148
all 8149
imp 1493 8150
all 8151
imp 259 1109
all 8153
all 8154
imp 8155 1047
imp 8156 89
imp 8157 89
imp 255 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
+ 618 0
= 174 8167
imp 8168 89
all 8169
imp 8170 89
imp 8171 1109
all 8172
all 8173
s 7628
+ 8175 1
* 3091 5
s 8177
= 8176 8178
imp 8179 89
all 8180
imp 8181 89
* 1 8178
+ 8183 7628
= 17 8184
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
imp 8182 8189
imp 8190 89
imp 8191 89
imp 8174 8192
imp 8193 89
imp 8194 89
imp 255 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 8166 8203
all 8204
ind 1493
+ 784 0
= 174 8207
imp 8208 89
all 8209
imp 8210 89
imp 8211 953
all 8212
all 8213
+ 611 0
s 8215
* 8216 5
s 8217
= 759 8218
imp 8219 89
all 8220
imp 8221 89
* 1 8218
+ 8223 117
= 17 8224
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 8222 8229
imp 8230 89
imp 8231 89
imp 8214 8232
imp 8233 89
imp 8234 89
imp 255 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
= 70 17
imp 4489 1216
spec 1218 117 2266
spec 8245 1 8246
mp 8166 8247 2266
subst 2326 1 51 8248 3146
subst 8244 51 1 8249 3153
subst 3119 59 5 8250 3116
imp 610 953
all 8252
all 8253
= 2041 4511
imp 8255 89
all 8256
imp 8257 89
+ 4516 275
= 17 8259
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
imp 8258 8264
imp 8265 89
imp 8266 89
imp 8254 8267
imp 8268 89
imp 8269 89
imp 255 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
+ 17 0
= 1 2582
add0 17
law 8281
refl 8279
law 8283
subst 8280 8279 17 8282 8284
subst 8278 17 8279 8285 2266
subst 8243 5 59 8251 8286
intro 8287
gen 8288
mp 8205 8206 8289
= 5 4060
imp 8291 89
imp 1585 8292
imp 8293 89
imp 8294 89
all 8295
= 174 1601
imp 8297 89
all 8298
imp 8299 89
imp 8300 1571
all 8301
all 8302
s 657
* 8304 5
s 8305
= 759 8306
imp 8307 89
all 8308
imp 8309 89
* 1 8306
+ 8311 117
= 17 8312
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
imp 8310 8317
imp 8318 89
imp 8319 89
imp 8303 8320
imp 8321 89
imp 8322 89
imp 255 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
* 1 611
= 5 8332
imp 8333 89
imp 4153 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
imp 8331 8339
imp 887 1822
all 8341
all 8342
imp 8343 1232
imp 8344 89
imp 8345 89
imp 255 8346
imp 8347 89
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
all 8352
imp 8353 89
* 1 618
= 5 8355
imp 8356 89
imp 4842 8357
imp 8358 89
imp 8359 89
all 8360
imp 8361 89
imp 8354 8362
all 8363
spec 1268 132 2266
spec 8364 5 8365
spec 8340 1 8366
mp 8111 8367 2266
+ 817 1601
= 174 8369
imp 8370 89
all 8371
imp 8372 89
imp 8373 1571
all 8374
all 8375
* 611 132
s 8377
+ 8378 1
+ 618 657
s 8380
* 8381 5
s 8382
= 8379 8383
imp 8384 89
all 8385
imp 8386 89
* 1 8383
+ 8388 8377
= 17 8389
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
imp 8387 8394
imp 8395 89
imp 8396 89
imp 8376 8397
imp 8398 89
imp 8399 89
imp 255 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
+ 1555 2644
= 174 8409
imp 8410 89
all 8411
imp 8412 89
imp 8413 1822
all 8414
all 8415
s 8112
* 8417 5
s 8418
= 759 8419
imp 8420 89
all 8421
imp 8422 89
* 1 8419
+ 8424 117
= 17 8425
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
imp 8423 8430
imp 8431 89
imp 8432 89
imp 8416 8433
imp 8434 89
imp 8435 89
imp 255 8436
imp 8437 89
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
all 8442
imp 8443 89
* 360 275
* 3033 611
= 8446 1
* 117 4060
* 132 1186
= 8449 996
subst 1961 5 4060 2266 3157
refl 8448
law 8452
subst 8450 4060 5 8451 8453
* 1 891
= 1 8449
= 8449 1
* 1258 275
* 1124 1
* 5 996
= 8459 8460
spec 86 1 2266
spec 85 117 8462
spec 8461 275 8463
= 8446 8332
spec 7662 1 7663
refl 8445
law 8467
subst 8465 360 1258 8466 8468
= 1 8446
* 3033 1
* 132 59
= 8471 8472
spec 7675 1 7676
spec 8473 275 8474
subst 8470 8445 8448 8475 8468
subst 8457 8445 8458 8469 8476
subst 8457 8458 8455 8464 8477
subst 8456 8448 8455 8478 8453
subst 8447 8458 8455 8464 8469
subst 8447 8455 8448 8479 8480
subst 8447 8448 153 8454 8481
imp 610 1822
all 8483
all 8484
* 7772 817
s 8486
+ 8487 1
= 8488 4511
imp 8489 89
all 8490
imp 8491 89
+ 4516 8486
= 17 8493
imp 8494 89
all 8495
imp 8496 89
imp 8497 89
imp 8492 8498
imp 8499 89
imp 8500 89
imp 8485 8501
imp 8502 89
imp 8503 89
imp 255 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
all 8510
imp 8511 89
s 138
+ 132 173
+ 275 117
s 8515
= 8516 1
+ 17 132
+ 51 8518
+ 275 402
= 1 8520
= 8520 1
+ 51 17
+ 132 8523
+ 275 2572
= 8525 1
+ 51 138
+ 51 8515
= 8528 318
spec 3083 17 3084
refl 8527
law 8531
subst 8529 138 8518 8530 8532
+ 275 318
+ 51 1649
= 8534 8535
+ 611 8
+ 5 1798
= 8537 8538
all 8539
spec 34 132 2266
spec 8540 51 8541
spec 8536 17 8542
subst 8526 8527 8519 8533 8543
= 8520 1649
= 402 1
+ 1 117
= 118 8547
spec 15 17 2266
spec 8548 51 8549
= 1 2178
= 2178 1
s 8279
= 2583 198
refl 8553
law 8555
subst 8554 8279 17 8282 8556
addS 17 0
law 8558
subst 8552 8553 173 8557 8559
refl 2216
law 8561
subst 8551 2216 173 8560 8562
subst 8546 2216 8523 8550 8563
refl 8514
law 8565
subst 8545 173 8523 8564 8566
subst 8522 8524 8519 8544 8567
subst 8521 8514 8519 8568 8566
+ 8518 51
+ 117 275
+ 8571 51
= 8572 1
+ 17 3080
+ 117 318
+ 51 118
= 8575 8576
+ 132 8
+ 5 133
= 8578 8579
all 8580
spec 34 17 2266
spec 8581 51 8582
spec 8577 132 8583
+ 17 2181
+ 117 2382
= 8586 118
refl 8585
law 8588
subst 8587 2181 3080 3085 8589
+ 8571 1
+ 117 1649
= 8591 8592
+ 132 5
+ 8594 1
= 8595 8578
all 8596
spec 23 17 2266
spec 8597 132 8598
spec 8593 51 8599
subst 8573 8585 8574 8590 8600
subst 8573 8574 8519 8584 8601
s 8518
= 1 8572
+ 8518 0
s 8605
+ 8571 0
s 8607
= 8608 198
add0 8518
law 8610
refl 8606
law 8612
subst 8609 8605 8518 8611 8613
addS 8518 0
law 8615
subst 8573 8606 8603 8614 8616
refl 8570
law 8618
subst 8604 8570 8603 8617 8619
= 8516 198
refl 8513
law 8622
subst 8621 138 8518 8530 8623
subst 8517 8603 8570 8620 8624
subst 8517 8570 8519 8602 8625
subst 8517 8519 8514 8569 8626
+ 817 618
= 174 8628
imp 8629 89
all 8630
imp 8631 89
imp 8632 1571
all 8633
all 8634
+ 618 275
s 8636
* 8637 5
s 8638
= 7747 8639
imp 8640 89
all 8641
imp 8642 89
* 1 8639
+ 8644 7745
= 17 8645
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
imp 8643 8650
imp 8651 89
imp 8652 89
imp 8635 8653
imp 8654 89
imp 8655 89
imp 255 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
+ 1555 784
= 174 8665
imp 8666 89
all 8667
imp 8668 89
imp 8669 1822
all 8670
all 8671
s 1452
* 8673 5
s 8674
= 759 8675
imp 8676 89
all 8677
imp 8678 89
* 1 8675
+ 8680 117
= 17 8681
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
imp 8679 8686
imp 8687 89
imp 8688 89
imp 8672 8689
imp 8690 89
imp 8691 89
imp 255 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
s 8665
= 174 8701
imp 8702 89
all 8703
imp 8704 89
imp 8705 1822
all 8706
all 8707
s 8673
* 8709 5
s 8710
= 4307 8711
imp 8712 89
all 8713
imp 8714 89
* 1 8711
+ 8716 4305
= 17 8717
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
imp 8715 8722
imp 8723 89
imp 8724 89
imp 8708 8725
imp 8726 89
imp 8727 89
imp 255 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 8700 8736
spec 4364 138 4365
spec 8737 360 8738
= 7872 8675
imp 8740 89
all 8741
imp 8742 89
+ 8680 7870
= 17 8744
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
imp 8743 8749
imp 8750 89
imp 8751 89
imp 8672 8752
imp 8753 89
imp 8754 89
imp 255 8755
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 4153 8763
spec 8764 1 2266
mp 1585 8765 2266
mp 8664 8739 8766
subst 8512 8513 8514 8627 8767
subst 8444 8445 153 8482 8768
intro 8769
mp 8291 2266 2266
intro 8771
intro 8772
mp 8293 2266 8773
intro 8774
dne 8775
mp 8291 8770 8776
intro 8777
mp 1585 2266 2266
intro 8779
intro 8780
mp 8293 2266 8781
intro 8782
dne 8783
mp 1585 8778 8784
intro 8785
mp 8294 8786 2266
mp 8408 2266 8787
intro 8788
gen 8789
mp 8296 8368 8790
intro 8791
dne 8792
intro 8793
gen 8794
intro 8795
gen 8796
mp 8152 8290 8797
intro 8798
gen 8799
gen 8800
gen 8801
mp 1498 8097 8802
intro 8803
imp 8300 1109
all 8805
all 8806
= 313 8306
imp 8808 89
all 8809
imp 8810 89
+ 8311 132
= 17 8812
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
imp 8811 8817
imp 8818 89
imp 8819 89
imp 8807 8820
imp 8821 89
imp 8822 89
imp 255 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
imp 8807 8320
imp 8832 89
imp 8833 89
imp 255 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 8842 109
imp 8831 8843
all 8844
all 8845
imp 1435 8846
all 8847
= 313 242
imp 8849 89
all 8850
imp 8851 89
+ 247 132
= 17 8853
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
imp 8852 8858
imp 8859 89
imp 8860 89
imp 1034 8861
imp 8862 89
imp 8863 89
imp 255 8864
imp 8865 89
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
imp 1058 109
imp 8872 8873
all 8874
all 8875
ind 1435
imp 8166 1216
spec 1218 17 2266
spec 8878 1 8879
mp 1058 8880 2266
subst 2326 1 51 8881 3146
spec 8878 5 8879
mp 8872 8883 2266
subst 3140 51 1 8882 8884
intro 8885
intro 8886
gen 8887
gen 8888
mp 8876 8877 8889
= 17 5911
imp 8891 89
imp 4929 8892
imp 8893 89
imp 8894 89
all 8895
imp 2829 953
all 8897
all 8898
= 759 2837
imp 8900 89
all 8901
imp 8902 89
+ 2842 117
= 17 8904
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
imp 8903 8909
imp 8910 89
imp 8911 89
imp 8899 8912
imp 8913 89
imp 8914 89
imp 255 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 1628 8292
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8923 8928
imp 887 1571
all 8930
all 8931
imp 8932 1232
imp 8933 89
imp 8934 89
imp 255 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
imp 1881 8334
imp 8944 89
imp 8945 89
all 8946
imp 8947 89
imp 8943 8948
all 8949
spec 1268 117 2266
spec 8950 17 8951
spec 8929 5 8952
mp 8831 8953 2266
= 17 4060
imp 8955 89
imp 1628 8956
imp 8957 89
imp 8958 89
all 8959
= 313 2837
imp 8961 89
all 8962
imp 8963 89
+ 2842 132
= 17 8965
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
imp 8964 8970
imp 8971 89
imp 8972 89
imp 8899 8973
imp 8974 89
imp 8975 89
imp 255 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
imp 2867 1571
all 8985
all 8986
imp 8987 2977
imp 8988 89
imp 8989 89
imp 255 8990
imp 8991 89
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
imp 6693 8334
imp 8999 89
imp 9000 89
all 9001
imp 9002 89
imp 8998 9003
spec 8364 117 8365
spec 9004 5 9005
mp 8984 9006 2266
* 17 611
= 9008 1
mp 8955 2266 2266
intro 9010
intro 9011
mp 8957 2266 9012
intro 9013
dne 9014
subst 4915 17 4060 9015 5216
= 9008 8332
imp 1600 4650
imp 9018 89
imp 9019 89
imp 255 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
= 2041 2646
imp 9029 89
all 9030
imp 9031 89
+ 2651 275
= 17 9033
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
imp 9032 9038
imp 9039 89
imp 9040 89
imp 4782 9041
imp 9042 89
imp 9043 89
imp 255 9044
imp 9045 89
imp 9046 89
all 9047
imp 9048 89
imp 9049 89
all 9050
imp 9051 89
imp 6693 3140
imp 9052 9053
imp 6717 109
imp 4828 9055
all 9056
spec 9057 5 2266
spec 9054 1 9058
= 117 276
imp 9060 89
imp 9028 9061
mp 9028 2266 2266
intro 9063
intro 9064
mp 9062 2266 9065
intro 9066
dne 9067
mp 9028 9059 9068
mp 1628 2266 2266
intro 9070
intro 9071
mp 8957 2266 9072
intro 9073
dne 9074
mp 1628 9069 9075
refl 276
law 9077
subst 9017 5 1 9076 9078
subst 9009 4060 17 9016 9079
mp 9060 2266 2266
intro 9081
intro 9082
mp 9062 2266 9083
intro 9084
dne 9085
subst 2612 276 17 9080 9086
mp 5831 2266 9087
intro 9088
gen 9089
mp 8960 9007 9090
intro 9091
dne 9092
mp 37 2266 9093
intro 9094
gen 9095
mp 8896 8954 9096
intro 9097
dne 9098
intro 9099
intro 9100
gen 9101
gen 9102
intro 9103
gen 9104
mp 8848 8890 9105
gen 9106
mp 1437 8804 9107
intro 9108
= 1588 117
imp 9110 89
all 9111
imp 9112 89
= 8472 17
spec 9111 59 2266
* 275 69
= 9116 1
* 3045 5
= 9118 1
= 9118 64
refl 8471
law 9121
subst 9120 3033 117 2266 9122
subst 9119 360 17 2266 9123
= 1 9118
* 3045 1
* 275 70
= 9126 9127
* 611 5
* 9129 1
* 611 59
= 9130 9131
all 9132
spec 86 132 2266
spec 9133 5 9134
spec 9128 1 9135
subst 9125 8471 8472 9136 9122
subst 9117 8471 17 9124 9137
mp 9114 9115 9138
intro 9139
mp 9113 2266 9140
intro 9141
gen 9142
mp 363 2266 9143
intro 9144
dne 9145
mp 7444 2266 9146
intro 9147
gen 9148
mp 363 2266 9149
intro 9150
dne 9151
intro 9152
intro 9153
gen 9154
gen 9155
gen 9156
mp 1407 9109 9157
intro 9158
imp 1243 89
all 9160
imp 9161 89
imp 1392 9162
all 9163
imp 1215 89
all 9165
imp 9166 89
ind 1392
spec 9165 51 2266
spec 310 1 2266
mp 310 9169 9170
intro 9171
mp 9167 9168 9172
imp 8842 89
all 9174
imp 9175 89
spec 9174 1684 2266
* 117 611
s 9178
+ 9179 1
= 9180 8306
imp 9181 89
all 9182
imp 9183 89
+ 8311 9178
= 17 9185
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
imp 9184 9190
imp 9191 89
imp 9192 89
imp 8807 9193
imp 9194 89
imp 9195 89
imp 255 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
imp 1257 9204
* 117 618
s 9206
+ 9207 1
= 9208 896
imp 9209 89
all 9210
imp 9211 89
+ 901 9206
= 17 9213
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
imp 9212 9218
imp 9219 89
imp 9220 89
imp 8100 9221
imp 9222 89
imp 9223 89
imp 255 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 1451 9232
all 9233
spec 924 17 2266
spec 9234 5 9235
spec 9205 1 9236
mp 882 9237 2266
mp 921 9177 9238
intro 9239
mp 9176 2266 9240
intro 9241
gen 9242
mp 1391 2266 9243
intro 9244
dne 9245
intro 9246
gen 9247
mp 9164 9173 9248
gen 9249
mp 1394 9159 9250
intro 9251
imp 1024 89
spec 203 1 2266
mp 197 9254 2266
imp 929 196
imp 1451 1163
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
imp 592 9261
imp 994 9262
imp 9263 89
imp 2270 9264
imp 9265 89
imp 9266 89
imp 9256 9267
imp 9268 89
imp 9269 89
all 9270
imp 9271 89
imp 1653 196
= 759 1186
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
imp 383 9278
imp 9279 89
imp 9280 89
imp 5121 9281
imp 9282 89
imp 9283 89
all 9284
imp 9285 89
imp 322 9286
imp 1554 9287
imp 9288 89
imp 1093 9289
imp 9290 89
imp 9291 89
imp 9273 9292
imp 9293 89
imp 9294 89
all 9295
imp 9296 89
subst 1961 5 198 2266 3157
= 1318 1186
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
imp 1316 9303
imp 9304 89
imp 9305 89
imp 5121 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 1312 9311
imp 1554 9312
imp 9313 89
imp 1308 9314
imp 9315 89
imp 9316 89
imp 9273 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
spec 1344 17 2266
imp 1091 89
imp 729 89
= 7 132
imp 9326 89
all 9327
imp 9328 89
imp 9325 9329
spec 341 17 2266
spec 9330 51 9331
mp 9324 9332 2266
mp 1087 9323 9333
spec 9322 1 9334
subst 9297 198 5 9298 9335
mp 9272 2266 9336
intro 9337
gen 9338
mp 201 9255 9339
intro 9340
dne 9341
mp 1387 2266 9342
intro 9343
spec 1385 0 2266
imp 1091 1025
imp 8166 1284
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
imp 351 9351
imp 1087 9352
imp 9353 89
imp 1027 9354
imp 9355 89
imp 9356 89
imp 9346 9357
imp 9358 89
spec 1380 5 2266
subst 9359 0 1 4881 9360
mp 1080 9345 9361
intro 9362
mp 1387 2266 9363
intro 9364
mp 197 9344 9365
intro 9366
dne 9367
mp 1387 2266 9368
intro 9369
imp 1091 9359
spec 1383 5 2266
spec 9371 1 9372
mp 1024 9373 2266
mp 1080 9345 9374
intro 9375
mp 1387 2266 9376
intro 9377
mp 9253 9370 9378
intro 9379
dne 9380
gen 9381
gen 9382
mp 1389 9252 9383
intro 9384
intro 3125
mp 1026 2266 9386
mp 1027 2266 9386
imp 126 1306
imp 1087 9389
spec 5168 5 5169
spec 9390 51 9391
mp 1031 9392 2266
mp 1024 9393 2266
mp 2121 5163 9394
intro 9395
dne 9396
intro 9397
intro 9398
mp 1074 9388 9399
intro 9400
mp 1077 9387 9401
intro 9402
intro 9403
gen 9404
gen 9405
mp 1384 9385 9406
intro 9407
mp 1350 2266 9386
mp 1351 2266 9386
spec 186 0 2266
= 2 0
imp 9412 89
all 9413
imp 9414 89
imp 102 351
imp 1355 9416
spec 3941 0 3942
spec 9417 0 9418
mp 1355 9419 2266
spec 97 0 2266
mp 9415 9420 9421
mp 1355 9411 9422
intro 9423
dne 9424
intro 9425
intro 9426
mp 1374 9410 9427
intro 9428
mp 1377 9409 9429
intro 9430
gen 9431
mp 1381 9408 9432
intro 9433
s 6
= 9435 0
imp 9436 196
= 318 279
imp 9438 89
all 9439
imp 9440 89
= 8 1317
imp 9442 89
all 9443
imp 9444 89
s 1317
+ 9446 1
= 9447 1124
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
imp 9445 9452
imp 9453 89
imp 9454 89
imp 1123 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9441 9460
imp 1087 9461
imp 9462 89
imp 9437 9463
imp 9464 89
imp 9465 89
imp 1092 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 1342 9471
all 9472
imp 1024 196
= 51 0
imp 9475 196
= 318 51
imp 9477 89
all 9478
imp 9479 89
= 240 1059
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
imp 1349 9485
imp 9486 89
imp 9487 89
imp 882 9488
imp 9489 89
imp 9490 89
all 9491
imp 9492 89
imp 9480 9493
imp 1031 9494
imp 9495 89
imp 9476 9496
imp 9497 89
imp 9498 89
imp 9474 9499
imp 9500 89
imp 9501 89
all 9502
imp 9503 89
ind 1342
imp 9475 1025
= 240 1359
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
imp 1349 9511
imp 9512 89
imp 9513 89
imp 1215 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
imp 9480 9519
imp 1306 9520
imp 9521 89
imp 9506 9522
imp 9523 89
imp 9524 89
imp 1350 9525
imp 9526 89
spec 9502 0 2266
spec 1082 1 2266
spec 1081 51 9529
mp 1306 9530 2266
mp 9527 9528 9531
intro 9532
mp 9504 9505 9533
= 279 0
imp 9535 196
= 318 1317
imp 9537 89
all 9538
imp 9539 89
= 8 894
imp 9541 89
all 9542
imp 9543 89
s 894
+ 9545 1
= 9546 276
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
imp 9544 9551
imp 9552 89
imp 9553 89
imp 1451 9554
imp 9555 89
imp 9556 89
all 9557
imp 9558 89
imp 9540 9559
imp 994 9560
imp 9561 89
imp 9536 9562
imp 9563 89
imp 9564 89
imp 9256 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
= 318 402
imp 9571 89
all 9572
imp 9573 89
= 173 0
imp 9575 196
= 8 312
imp 9577 89
all 9578
imp 9579 89
+ 894 1
= 9581 276
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
imp 9580 9586
imp 9587 89
imp 9588 89
imp 1451 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
imp 9574 9594
imp 994 9595
imp 9596 89
imp 9576 9597
imp 9598 89
imp 9599 89
imp 9256 9600
imp 9601 89
imp 9602 9594
imp 9574 9603
imp 994 9604
imp 9294 9286
imp 322 9606
imp 1554 9607
all 9608
spec 1150 17 2266
spec 9609 6 9610
spec 9605 1 9611
mp 1087 9612 2266
spec 346 5 2266
mp 1312 9613 9614
mp 1339 9615 2266
= 1317 0
imp 9617 196
= 318 894
imp 9619 89
all 9620
imp 9621 89
= 8 8304
imp 9623 89
all 9624
imp 9625 89
s 8304
+ 9627 1
= 9628 1186
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
imp 9626 9633
imp 9634 89
imp 9635 89
imp 5121 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 9622 9641
imp 1554 9642
imp 9643 89
imp 9618 9644
imp 9645 89
imp 9646 89
imp 9273 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
imp 929 1307
imp 9535 1307
imp 8300 953
all 9655
all 9656
imp 9657 8320
imp 9658 89
imp 9659 89
imp 255 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
all 9666
imp 9667 89
imp 9668 9554
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
imp 9540 9673
imp 994 9674
imp 9675 89
imp 9654 9676
imp 9677 89
imp 9678 89
imp 9653 9679
imp 9680 89
spec 9650 6 2266
imp 1653 9575
imp 196 9575
imp 4078 8912
imp 9685 89
imp 9686 89
imp 255 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
= 174 1186
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
imp 209 9700
imp 9701 89
imp 9702 89
imp 9695 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 351 9708
imp 1554 9709
imp 9710 89
imp 9684 9711
imp 9712 89
imp 9713 89
imp 9683 9714
imp 9715 89
+ 1124 1
= 9717 1317
imp 9718 89
all 9719
imp 9720 89
+ 7646 1
= 9722 5
imp 9723 89
all 9724
imp 9725 89
= 8 7646
imp 9727 89
all 9728
imp 9729 89
= 1124 1
imp 9730 9731
imp 9726 9732
spec 219 1258 2266
spec 9733 279 9734
= 9546 5
imp 9736 89
all 9737
imp 9738 89
imp 9739 89
imp 9740 9544
spec 1154 279 2266
spec 9741 1258 9742
mp 9452 9743 2266
mp 9721 9735 9744
mp 1322 9745 2266
imp 887 1109
all 9747
all 9748
= 9180 896
imp 9750 89
all 9751
imp 9752 89
+ 901 9178
= 17 9754
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
imp 9753 9759
imp 9760 89
imp 9761 89
imp 9749 9762
imp 9763 89
imp 9764 89
imp 255 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 9668 9716
imp 1554 9774
= 174 852
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
imp 209 9780
imp 9781 89
imp 9782 89
imp 1881 9783
imp 9784 89
imp 9785 89
all 9786
imp 9787 89
imp 351 9788
imp 1847 9789
imp 9790 89
imp 1276 9791
imp 9792 89
imp 9793 89
imp 1866 9794
imp 9795 89
imp 5121 9796
imp 1847 9797
all 9798
spec 1301 117 2266
spec 9799 6 9800
spec 9775 1258 9801
mp 994 9802 2266
= 9208 8306
imp 9804 89
all 9805
imp 9806 89
+ 8311 9206
= 17 9808
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
imp 9807 9813
imp 9814 89
imp 9815 89
imp 9657 9816
imp 9817 89
imp 9818 89
imp 255 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
imp 983 9827
= 4081 896
imp 9829 89
all 9830
imp 9831 89
+ 901 4079
= 17 9833
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
imp 9832 9838
imp 9839 89
imp 9840 89
imp 8932 9841
imp 9842 89
imp 9843 89
imp 255 9844
imp 9845 89
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
imp 5121 9852
all 9853
spec 924 117 2266
spec 9854 5 9855
spec 9828 1 9856
mp 1123 9857 2266
mp 9773 9803 9858
subst 9716 1258 279 9746 9859
mp 9681 9682 9860
intro 9861
mp 9652 2266 9862
intro 9863
imp 9535 930
imp 983 9554
imp 9866 89
imp 9867 89
all 9868
imp 9869 89
imp 9540 9870
imp 994 9871
imp 9872 89
imp 9865 9873
imp 9874 89
imp 9875 89
imp 931 9876
imp 9877 89
spec 9650 5 2266
imp 9617 932
imp 1683 9636
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9622 9885
imp 1554 9886
imp 9887 89
imp 9880 9888
imp 9889 89
imp 9890 89
imp 1654 9891
imp 9892 89
imp 9550 9893
imp 9544 9894
imp 983 9895
imp 9622 9896
imp 1554 9897
= 318 8304
imp 9899 89
all 9900
imp 9901 89
= 894 0
imp 9903 930
= 8 2835
imp 9905 89
all 9906
imp 9907 89
s 2835
+ 9909 1
= 9910 852
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
imp 9908 9915
imp 9916 89
imp 9917 89
imp 1881 9918
imp 9919 89
imp 9920 89
all 9921
imp 9922 89
imp 9902 9923
imp 1847 9924
imp 9925 89
imp 9904 9926
imp 9927 89
imp 9928 89
imp 1866 9929
imp 9930 89
imp 9632 9931
imp 9626 9932
imp 5121 9933
imp 9902 9934
imp 1847 9935
all 9936
= 759 852
imp 9938 89
all 9939
imp 9940 89
= 313 1094
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
imp 467 9946
imp 9947 89
imp 9948 89
imp 4842 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 592 9954
imp 3624 9955
imp 9956 89
imp 933 9957
imp 9958 89
imp 9959 89
imp 4969 9960
imp 9961 89
imp 9941 9962
imp 383 9963
imp 3696 9964
imp 592 9965
imp 3624 9966
all 9967
all 9968
spec 1184 117 2266
spec 9969 279 9970
spec 9937 5 9971
spec 9898 1 9972
mp 994 9973 2266
spec 346 173 2266
mp 9540 9974 9975
mp 1123 9976 2266
= 759 1317
imp 9978 89
all 9979
imp 9980 89
= 25 312
imp 9982 89
all 9983
imp 9984 89
imp 2092 113
imp 9985 9986
spec 130 1 2266
spec 129 173 9988
spec 9987 279 9989
mp 1316 9990 2266
spec 107 173 2266
mp 9981 9991 9992
mp 9445 9977 9993
mp 9451 9994 2266
mp 9878 9879 9995
intro 9996
mp 9652 2266 9997
intro 9998
mp 9452 9864 9999
intro 10000
dne 10001
intro 10002
mp 1322 2266 2266
intro 10004
intro 10005
mp 1324 2266 10006
intro 10007
dne 10008
mp 1322 10003 10009
intro 10010
mp 1316 2266 2266
intro 10012
intro 10013
mp 1324 2266 10014
intro 10015
dne 10016
mp 1316 10011 10017
intro 10018
mp 1325 2266 2266
intro 10020
intro 10021
mp 1327 2266 10022
intro 10023
dne 10024
mp 1325 10019 10025
intro 10026
mp 1123 2266 2266
intro 10028
intro 10029
mp 1327 2266 10030
intro 10031
dne 10032
mp 1123 10027 10033
intro 10034
mp 1328 10035 2266
mp 9652 2266 10036
intro 10037
gen 10038
mp 1330 9616 10039
intro 10040
dne 10041
mp 9570 2266 10042
intro 10043
gen 10044
mp 1341 2266 10045
intro 10046
dne 10047
intro 10048
gen 10049
mp 9473 9534 10050
intro 10051
gen 10052
mp 1345 9434 10053
intro 10054
= 7 1059
imp 10056 89
all 10057
imp 10058 89
= 759 276
imp 10060 89
all 10061
imp 10062 89
imp 10063 89
imp 383 10064
imp 10065 89
imp 10066 89
imp 4929 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
imp 322 10072
imp 994 10073
imp 10074 89
imp 4918 10075
imp 10076 89
imp 10077 89
imp 4917 10078
imp 10079 89
imp 1280 10080
imp 209 10081
imp 1257 10082
imp 322 10083
imp 994 10084
= 313 1186
imp 10086 89
all 10087
imp 10088 89
imp 10089 89
imp 467 10090
imp 10091 89
imp 10092 89
imp 1585 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
imp 592 10098
imp 1554 10099
imp 10100 89
imp 933 10101
imp 10102 89
imp 10103 89
imp 1729 10104
imp 10105 89
imp 10063 10106
imp 383 10107
imp 1451 10108
imp 592 10109
imp 1554 10110
all 10111
= 313 852
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
imp 467 10117
imp 10118 89
imp 10119 89
imp 1881 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 592 10125
imp 1847 10126
imp 10127 89
imp 933 10128
imp 10129 89
imp 10130 89
imp 1866 10131
imp 10132 89
imp 9277 10133
imp 383 10134
imp 5121 10135
imp 592 10136
imp 1847 10137
all 10138
all 10139
spec 1184 17 2266
spec 10140 1 10141
spec 10112 5 10142
spec 10085 1 10143
mp 1087 10144 2266
mp 351 10145 5189
mp 882 10146 2266
spec 97 1 2266
mp 97 10147 10148
+ 242 1
= 10150 1059
imp 10151 89
all 10152
imp 10153 89
= 7 242
imp 10155 89
all 10156
imp 10157 89
* 51 17
s 10159
= 174 10160
imp 10161 89
all 10162
imp 10163 89
+ 10160 1
= 10165 5
imp 10166 89
all 10167
imp 10168 89
imp 10169 191
imp 10164 10170
imp 113 3139
imp 2088 10172
all 10173
s 55
spec 130 198 2266
spec 10174 10175 10176
spec 10171 1684 10177
= 198 10175
= 6 1
imp 10180 191
spec 115 198 2266
spec 10181 10175 10182
= 1 242
= 242 1
spec 15 1 2266
spec 14 51 10186
+ 5 51
= 1 10188
= 10188 1
+ 1 0
s 10191
+ 5 0
s 10193
= 10194 198
add0 1
law 10196
refl 10192
law 10198
subst 10195 10191 1 10197 10199
addS 1 0
law 10201
subst 10190 10192 198 10200 10202
refl 2265
law 10204
subst 10189 2265 198 10203 10205
= 242 198
spec 56 1 2266
refl 10175
law 10209
subst 10207 55 1 10208 10210
subst 10185 198 2265 10206 10211
subst 10185 2265 318 10187 10212
subst 10184 10175 318 10213 10210
subst 10180 2265 318 10187 10206
subst 10180 318 10175 10214 10215
mp 10179 10183 10216
mp 10158 10178 10217
= 5315 1059
imp 10219 89
all 10220
imp 10221 89
= 10150 153
imp 10223 89
all 10224
imp 10225 89
= 10165 151
imp 10227 89
all 10228
imp 10229 89
imp 5331 10169
imp 10230 10231
* 51 117
s 10233
+ 10234 1
= 10235 17
imp 10236 89
all 10237
imp 10238 89
= 10235 5
imp 10240 89
all 10241
imp 10242 89
imp 113 10243
imp 10239 10244
all 10245
spec 130 10175 2266
spec 10246 70 10247
spec 10232 1684 10248
= 10165 3033
imp 10250 89
all 10251
imp 10252 89
imp 113 10253
imp 322 10254
imp 994 10255
= 10165 7671
imp 10257 89
all 10258
imp 10259 89
imp 113 10260
imp 322 10261
imp 1554 10262
all 10263
= 10165 153
imp 10265 89
all 10266
imp 10267 89
imp 113 10268
imp 322 10269
imp 1087 10270
all 10271
all 10272
spec 334 51 2266
spec 10273 17 10274
spec 10264 1 10275
spec 10256 1 10276
mp 1087 10277 2266
mp 351 10278 5189
mp 97 10279 10148
mp 10226 10249 10280
= 70 1684
spec 5357 1684 5358
= 360 1258
spec 66 17 2266
spec 10284 1 10285
mp 10282 10283 10286
mp 10222 10281 10287
mp 10154 10218 10288
mp 10059 10149 10289
intro 10290
intro 10291
gen 10292
gen 10293
gen 10294
mp 1302 10055 10295
intro 10296
imp 1243 351
all 10298
imp 1271 10299
all 10300
imp 1215 351
all 10302
ind 1271
imp 1058 1216
spec 1218 5 2266
spec 10305 1 10306
mp 1215 10307 2266
subst 2326 1 51 10308 3146
spec 97 51 2266
subst 351 51 1 10309 10310
intro 10311
gen 10312
mp 10303 10304 10313
= 5 5911
imp 10315 89
imp 4929 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 8842 10321
imp 8296 89
imp 8111 10323
all 10324
spec 1268 17 2266
spec 10325 5 10326
spec 10322 1 10327
mp 1243 10328 2266
mp 1259 2266 2266
intro 10330
intro 10331
mp 1261 2266 10332
intro 10333
dne 10334
subst 1961 5 1258 10335 3157
spec 358 1 2266
spec 357 117 10337
imp 4929 351
spec 10339 1 2266
mp 1257 2266 2266
intro 10341
intro 10342
mp 1261 2266 10343
intro 10344
dne 10345
mp 1257 10340 10346
mp 351 10338 10347
mp 463 10348 2266
subst 351 1258 5 10336 10349
mp 322 2266 10350
intro 10351
gen 10352
mp 1264 10329 10353
intro 10354
dne 10355
intro 10356
gen 10357
intro 10358
gen 10359
mp 10301 10314 10360
intro 10361
gen 10362
mp 1274 10297 10363
intro 10364
imp 8896 89
= 117 4060
imp 10367 89
imp 1628 10368
imp 10369 89
imp 10370 89
all 10371
imp 10372 89
* 657 17
s 10374
= 7 10375
imp 10376 89
all 10377
imp 10378 89
* 1 10375
+ 10380 5
= 117 10381
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
imp 10379 10386
imp 10387 89
imp 10388 89
all 10389
= 275 267
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
imp 265 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
all 10400
spec 439 5 2266
spec 10401 1 10402
spec 437 117 10403
= 132 8332
imp 10405 89
imp 6693 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
spec 10409 1 2266
= 132 248
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
imp 246 10417
imp 10418 89
= 611 267
imp 10420 89
all 10421
imp 10422 89
imp 10423 89
imp 265 10424
imp 10425 89
= 611 945
imp 10427 89
all 10428
imp 10429 89
imp 10430 89
imp 944 10431
imp 10432 89
imp 10426 10433
imp 1502 10434
all 10435
all 10436
= 174 1507
imp 10438 89
all 10439
imp 10440 89
+ 1512 17
= 132 10442
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
imp 10441 10447
imp 10448 89
imp 10449 89
imp 10437 10450
imp 10451 89
imp 10452 89
imp 10419 10453
imp 10454 89
imp 10455 89
all 10456
imp 10457 89
spec 1626 17 2266
= 240 10160
imp 10460 89
all 10461
imp 10462 89
* 1 10160
+ 10464 51
= 117 10465
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
imp 10463 10470
imp 10471 89
* 279 132
s 10473
= 1096 10474
imp 10475 89
all 10476
imp 10477 89
* 1 10474
+ 10479 1094
= 275 10480
imp 10481 89
all 10482
imp 10483 89
imp 10484 89
imp 10478 10485
imp 10486 89
imp 841 10487
imp 937 10488
all 10489
all 10490
imp 10491 10389
imp 10492 89
imp 10493 89
imp 10472 10494
imp 10495 89
spec 10456 5 2266
mp 10472 2266 2266
= 759 2644
imp 10499 89
all 10500
imp 10501 89
= 7 483
imp 10503 89
all 10504
imp 10505 89
* 1 483
+ 10507 5
= 611 10508
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
imp 10506 10513
imp 10514 89
* 1317 275
s 10516
= 940 10517
imp 10518 89
all 10519
imp 10520 89
* 1 10517
+ 10522 938
= 611 10523
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
imp 10521 10528
imp 10529 89
imp 10515 10530
imp 10502 10531
* 279 611
s 10533
= 1558 10534
imp 10535 89
all 10536
imp 10537 89
* 1 10534
+ 10539 1556
= 618 10540
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
imp 10538 10545
imp 10546 89
imp 627 10547
imp 2867 10548
all 10549
spec 10550 5 2266
spec 10532 1 10551
= 3625 1601
imp 10553 89
all 10554
imp 10555 89
= 759 784
imp 10557 89
all 10558
imp 10559 89
= 3706 5
imp 10561 89
all 10562
imp 10563 89
imp 10564 3139
imp 10560 10565
= 313 17
imp 10567 89
all 10568
imp 10569 89
imp 113 2092
imp 10570 10571
all 10572
spec 130 6 2266
spec 10573 611 10574
spec 10566 883 10575
mp 937 10576 2266
spec 107 611 2266
mp 10556 10577 10578
mp 8300 10552 10579
mp 841 10580 2266
intro 10581
intro 10582
gen 10583
gen 10584
mp 10491 2266 10585
mp 10388 10586 2266
intro 10587
mp 10493 10498 10588
intro 10589
mp 10496 10497 10590
intro 10591
mp 10458 10459 10592
intro 10593
mp 1628 2266 10594
* 8304 17
s 10596
= 1188 10597
imp 10598 89
all 10599
imp 10600 89
* 1 10597
+ 10602 1186
= 117 10603
imp 10604 89
all 10605
imp 10606 89
imp 10607 89
imp 10601 10608
imp 10609 89
= 313 10597
imp 10611 89
all 10612
imp 10613 89
+ 10602 132
= 117 10615
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
imp 10614 10620
imp 10621 89
* 2835 117
s 10623
= 2041 10624
imp 10625 89
all 10626
imp 10627 89
* 1 10624
+ 10629 275
= 132 10630
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
imp 10628 10635
imp 10636 89
= 7 10624
imp 10638 89
all 10639
imp 10640 89
+ 10629 5
= 132 10642
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
imp 10641 10647
imp 10648 89
imp 10649 2612
imp 10637 10650
* 2873 132
s 10652
= 174 10653
imp 10654 89
all 10655
imp 10656 89
* 1 10653
+ 10658 17
= 275 10659
imp 10660 89
all 10661
imp 10662 89
imp 10663 89
imp 10657 10664
imp 10665 89
= 7 10653
imp 10667 89
all 10668
imp 10669 89
+ 10658 5
= 275 10671
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
imp 10670 10676
imp 10677 89
imp 10678 109
imp 10666 10679
all 10680
= 174 483
imp 10682 89
all 10683
imp 10684 89
+ 10507 17
= 611 10686
imp 10687 89
all 10688
imp 10689 89
imp 10690 89
imp 10685 10691
imp 10692 89
imp 10515 109
imp 10693 10694
all 10695
all 10696
= 618 561
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
imp 559 10702
imp 10703 89
= 618 711
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
imp 710 10709
imp 10710 89
imp 10711 109
imp 10704 10712
all 10713
all 10714
all 10715
spec 724 17 2266
spec 10716 5 10717
spec 10697 312 10718
spec 10681 117 10719
spec 10651 4060 10720
mp 10622 10721 2266
= 2411 883
imp 10723 89
all 10724
imp 10725 89
* 883 117
s 10727
= 7 10728
imp 10729 89
all 10730
imp 10731 89
* 1 10728
+ 10733 5
= 132 10734
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
imp 10732 10739
imp 10740 89
= 854 10624
imp 10742 89
all 10743
imp 10744 89
+ 10629 852
= 132 10746
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
imp 10745 10751
imp 10752 89
imp 10741 10753
imp 10726 10754
imp 8300 10488
all 10756
spec 10757 132 2266
spec 10755 1 10758
spec 97 312 2266
mp 3435 10759 10760
mp 10388 10761 2266
mp 10610 10722 10762
mp 10367 10595 10763
intro 10764
mp 10370 10412 10765
intro 10766
mp 10411 2266 10767
intro 10768
gen 10769
mp 10390 10404 10770
intro 10771
dne 10772
intro 10773
mp 1231 2266 2266
intro 10775
intro 10776
mp 1233 2266 10777
intro 10778
dne 10779
mp 1231 10774 10780
intro 10781
mp 890 2266 2266
intro 10783
intro 10784
mp 1233 2266 10785
intro 10786
dne 10787
mp 890 10782 10788
intro 10789
mp 1234 2266 2266
intro 10791
intro 10792
mp 1236 2266 10793
intro 10794
dne 10795
mp 1234 10790 10796
intro 10797
mp 255 2266 2266
intro 10799
intro 10800
mp 1236 2266 10801
intro 10802
dne 10803
mp 255 10798 10804
intro 10805
mp 1237 10806 2266
mp 10373 2266 10807
intro 10808
gen 10809
mp 1239 2266 10810
intro 10811
dne 10812
mp 10366 2266 10813
intro 10814
gen 10815
mp 1242 2266 10816
intro 10817
dne 10818
intro 10819
gen 10820
gen 10821
gen 10822
mp 1269 10365 10823
intro 10824
= 5 51
= 313 10160
imp 10827 89
all 10828
imp 10829 89
+ 10464 132
= 117 10831
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
imp 10830 10836
imp 10837 89
= 7 10160
imp 10839 89
all 10840
imp 10841 89
+ 10464 5
= 117 10843
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
imp 10842 10848
imp 10849 89
imp 10850 2611
imp 10838 10851
= 174 10234
imp 10853 89
all 10854
imp 10855 89
* 1 10234
+ 10857 17
= 132 10858
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
imp 10856 10863
imp 10864 89
= 7 10234
imp 10866 89
all 10867
imp 10868 89
+ 10857 5
= 132 10870
imp 10871 89
all 10872
imp 10873 89
imp 10874 89
imp 10869 10875
imp 10876 89
imp 10877 109
imp 10865 10878
all 10879
= 611 561
imp 10881 89
all 10882
imp 10883 89
imp 10884 89
imp 559 10885
imp 10886 89
= 611 711
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
imp 710 10892
imp 10893 89
imp 10894 109
imp 10887 10895
all 10896
all 10897
all 10898
spec 724 5 2266
spec 10899 1 10900
spec 722 0 10901
spec 10880 17 10902
spec 10852 51 10903
mp 1046 10904 2266
mp 255 10905 2266
intro 10906
mp 1046 2266 2266
intro 10908
intro 10909
mp 1205 2266 10910
intro 10911
dne 10912
mp 1046 10907 10913
intro 10914
mp 1204 2266 2266
intro 10916
intro 10917
mp 1205 2266 10918
intro 10919
dne 10920
mp 1204 10915 10921
intro 10922
mp 1206 2266 2266
intro 10924
intro 10925
mp 1208 2266 10926
intro 10927
dne 10928
mp 1206 10923 10929
intro 10930
mp 1208 2266 10801
intro 10932
dne 10933
mp 255 10931 10934
intro 10935
mp 1209 10936 2266
mp 5209 2266 10937
intro 10938
gen 10939
mp 1211 2266 10940
intro 10941
dne 10942
mp 10826 2266 10943
intro 10944
gen 10945
mp 1214 2266 10946
intro 10947
dne 10948
intro 10949
gen 10950
gen 10951
mp 1219 10825 10952
intro 10953
imp 2534 1306
imp 1554 10955
spec 5168 117 5169
spec 10956 51 10957
mp 994 10958 2266
mp 929 10959 2266
mp 2121 5163 10960
intro 10961
dne 10962
intro 10963
mp 931 2266 10964
= 118 0
imp 10966 89
all 10967
imp 10968 89
imp 729 351
imp 463 10970
spec 3941 17 3942
spec 10971 0 10972
mp 592 10973 2266
imp 2611 729
spec 115 17 2266
spec 10975 0 10976
mp 932 10977 2266
mp 10969 10974 10978
mp 1355 9411 10979
intro 10980
dne 10981
intro 10982
mp 933 2266 10983
spec 1166 1 2266
mp 383 2266 2266
mp 1128 10986 2266
intro 10987
mp 1131 10028 10988
intro 10989
mp 1134 10985 10990
intro 10991
intro 10992
intro 10993
mp 1170 10984 10994
intro 10995
mp 1173 10965 10996
intro 10997
intro 10998
intro 10999
intro 11000
intro 11001
intro 11002
gen 11003
gen 11004
gen 11005
gen 11006
mp 1185 10954 11007
intro 11008
imp 209 89
spec 340 5 3572
mp 11010 11011 2266
mp 191 2266 11012
intro 11013
dne 11014
intro 11015
gen 11016
gen 11017
mp 1155 11009 11018
intro 11019
mp 1142 2266 2266
intro 11021
intro 11022
mp 1144 2266 11023
intro 11024
dne 11025
mp 1139 2266 2266
intro 11027
intro 11028
mp 1141 11026 11029
intro 11030
dne 11031
mp 1087 11032 2266
mp 322 11033 2266
intro 11034
intro 11035
intro 11036
gen 11037
gen 11038
gen 11039
mp 1151 11020 11040
intro 11041
imp 1204 299
imp 11043 89
imp 11044 89
imp 255 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
= 7 10159
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
imp 351 11058
imp 11059 89
imp 11060 89
imp 11053 11061
imp 11062 89
spec 1070 51 2266
spec 310 5 2266
mp 11053 2266 11065
mp 351 2266 2266
= 1 10159
spec 56 5 2266
refl 241
law 11070
subst 11068 241 5 11069 11071
subst 191 5 241 11072 2266
mp 11057 11067 11073
intro 11074
mp 11060 11066 11075
intro 11076
mp 11063 11064 11077
intro 11078
intro 11079
intro 11080
mp 1074 9388 11081
intro 11082
mp 1077 9387 11083
intro 11084
intro 11085
gen 11086
gen 11087
mp 1083 11042 11088
intro 11089
imp 6866 89
spec 1019 5 2266
spec 11091 1 11092
imp 1951 89
all 11094
imp 11095 89
imp 1960 89
all 11097
imp 11098 89
spec 11097 5 2266
spec 1932 1 2266
mp 1012 11101 2266
intro 11102
mp 1934 11100 11103
intro 11104
mp 11099 2266 11105
intro 11106
gen 11107
mp 1014 2266 11108
intro 11109
dne 11110
mp 11096 2266 11111
intro 11112
gen 11113
mp 1017 11093 11114
intro 11115
dne 11116
gen 11117
gen 11118
mp 1020 11090 11119
intro 11120
imp 339 11091
all 11122
all 11123
= 7 6
imp 11125 89
all 11126
imp 11127 89
= 7 173
imp 11129 89
all 11130
imp 11131 89
imp 11132 11091
imp 339 6888
all 11134
spec 11135 198 2266
spec 11133 1 11136
spec 97 198 2266
mp 11128 11137 11138
gen 11139
intro 11140
all 11133
imp 11123 11142
all 11143
= 7 0
imp 11145 89
all 11146
imp 11147 89
imp 11148 1018
all 11149
ind 11123
spec 186 1 2266
imp 102 191
imp 259 11153
spec 10174 0 10176
spec 11154 1 11155
mp 11148 11156 2266
mp 102 11157 3071
mp 185 11152 11158
intro 11159
dne 11160
intro 11161
gen 11162
mp 11150 11151 11163
imp 929 1025
imp 930 1025
= 64 17
imp 11167 89
imp 4489 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 4937 1001
imp 994 11174
imp 11175 89
imp 11173 11176
imp 11177 89
imp 11178 89
imp 11166 11179
imp 11180 89
imp 11181 89
imp 11165 11182
imp 11183 89
imp 11184 89
all 11185
imp 11186 89
spec 6865 0 2266
= 64 5
imp 11189 89
imp 8166 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
imp 197 1777
imp 1087 11196
imp 11197 89
imp 11195 11198
imp 11199 89
imp 11200 89
imp 1027 11201
imp 11202 89
imp 11203 89
imp 9346 11204
imp 11205 89
spec 11185 1 2266
mp 9346 2266 9386
imp 1034 299
imp 11209 89
imp 11210 89
imp 255 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
imp 56 89
imp 11219 11220
imp 11221 89
spec 11193 51 2266
spec 310 17 2266
mp 11219 2266 11224
mp 56 11225 10208
intro 11226
mp 11222 11223 11227
intro 11228
mp 11195 2266 11229
intro 2266
intro 11231
mp 11197 11230 11232
intro 11233
mp 11200 9388 11234
intro 11235
mp 11203 11208 11236
intro 11237
mp 11206 11207 11238
intro 11239
mp 11187 11188 11240
intro 11241
mp 11091 2266 11242
intro 11243
imp 4914 89
all 11245
imp 11246 89
imp 5048 89
all 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
imp 522 11253
spec 11254 1 2266
= 10150 17
imp 11256 89
all 11257
imp 11258 89
spec 10171 5 10177
mp 10158 11260 10217
+ 3033 1
= 11262 17
imp 11263 89
all 11264
imp 11265 89
= 10150 3033
imp 11267 89
all 11268
imp 11269 89
= 10165 3045
imp 11271 89
all 11272
imp 11273 89
= 3046 5
imp 11275 89
all 11276
imp 11277 89
imp 11278 10169
imp 11274 11279
spec 10246 360 10247
spec 11280 5 11281
= 10165 9129
imp 11283 89
all 11284
imp 11285 89
imp 113 11286
imp 322 11287
imp 1847 11288
all 11289
spec 10273 117 10274
spec 11290 1 11291
spec 10263 1 11292
imp 929 89
imp 2534 89
= 7 275
imp 11296 89
all 11297
imp 11298 89
imp 11295 11299
spec 341 117 2266
spec 11300 51 11301
mp 11294 11302 2266
mp 994 11293 11303
= 996 0
mul0 117
law 11306
subst 11305 0 1 4881 11307
= 1 3033
subst 11309 360 5 2266 8072
subst 3140 360 0 11308 11310
mp 930 2266 11311
intro 11312
mp 196 11313 3126
intro 11314
mp 2567 3072 11315
mp 351 11304 11316
mp 97 11317 10148
mp 11270 11282 11318
imp 7799 11278
spec 115 360 2266
spec 11320 5 11321
mp 1399 11322 2266
mp 11266 11319 11323
mp 11259 11261 11324
mp 339 11255 11325
imp 4994 89
all 11327
imp 11328 89
imp 5028 89
all 11330
imp 11331 89
imp 4287 5490
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
imp 5471 5060
imp 3788 11338
imp 11339 89
imp 11337 11340
imp 11341 89
imp 11342 89
imp 5488 11343
imp 11344 89
imp 11345 89
imp 5049 11346
imp 11347 89
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
= 402 0
imp 3710 11355
imp 3198 11355
imp 2867 3729
all 11358
all 11359
imp 11360 2977
imp 11361 89
imp 11362 89
imp 255 11363
imp 11364 89
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
all 11369
imp 11370 89
imp 11371 5002
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 11376 5017
imp 11377 89
imp 11378 89
imp 11357 11379
imp 11380 89
imp 11381 89
imp 11356 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
spec 11352 173 2266
imp 3629 9575
imp 1804 9575
imp 2829 3647
all 11391
all 11392
imp 11393 8912
imp 11394 89
imp 11395 89
imp 255 11396
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
all 11402
imp 11403 89
imp 11404 5833
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
imp 1848 5417
imp 3624 11410
imp 11411 89
imp 11409 11412
imp 11413 89
imp 11414 89
imp 11390 11415
imp 11416 89
imp 11417 89
imp 11389 11418
imp 11419 89
spec 11385 5 2266
mp 3629 2266 2266
intro 11422
dne 11423
intro 11424
mp 11389 2266 11425
mp 1804 2266 2266
intro 11427
dne 11428
intro 11429
mp 11390 2266 11430
imp 8300 1822
all 11432
all 11433
= 4307 8306
imp 11435 89
all 11436
imp 11437 89
+ 8311 4305
= 17 11439
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
imp 11438 11444
imp 11445 89
imp 11446 89
imp 11434 11447
imp 11448 89
imp 11449 89
imp 255 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
* 8332 5
= 11459 132
imp 11460 89
imp 11458 11461
imp 11462 89
spec 11407 8332 2266
= 4338 2837
imp 11465 89
all 11466
imp 11467 89
+ 2842 4336
= 17 11469
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
imp 11468 11474
imp 11475 89
imp 11476 89
imp 11393 11477
imp 11478 89
imp 11479 89
imp 255 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
imp 5405 11488
spec 7401 17 7402
spec 11489 1 11490
mp 1881 11491 2266
mp 11458 2266 11492
* 852 17
= 11494 1
* 611 64
* 618 1359
= 11497 1
= 11497 4975
refl 11496
law 11500
subst 11499 64 117 2266 11501
subst 11498 7745 132 2266 11502
* 1 1186
= 1 11497
* 1 9129
* 618 17
* 5 11507
= 11508 59
= 4975 8355
spec 66 611 2266
spec 11510 5 11511
refl 11506
law 11513
subst 11509 9129 1186 11512 11514
* 852 1
* 5 4975
= 11516 11517
spec 85 611 8462
spec 11518 5 11519
* 1849 5
* 618 5
* 11522 17
= 11523 1684
spec 11510 1 11511
refl 11521
law 11526
subst 11524 1849 8332 11525 11527
= 1 11523
* 11522 1
* 618 59
= 11530 11531
* 784 5
* 11533 1
* 784 59
= 11534 11535
all 11536
spec 86 611 2266
spec 11537 1 11538
spec 11532 5 11539
subst 11529 11521 11496 11540 11527
subst 11498 11521 11459 11528 11541
subst 11498 11459 11506 11520 11542
subst 11498 11506 11504 11515 11543
subst 11505 11496 11504 11544 11501
subst 11495 11506 11504 11515 11520
subst 11495 11504 11496 11545 11546
subst 11495 11496 132 11503 11547
mp 11460 11493 11548
intro 11549
mp 11463 11464 11550
intro 11551
mp 11409 2266 11552
mp 3624 2266 2266
= 4975 0
refl 117
law 11556
subst 4995 117 0 2266 11557
mul0 611
law 11559
subst 11555 0 117 11558 11560
= 1 7772
refl 7745
law 11563
subst 11562 7745 132 2266 11564
subst 7148 7745 0 11561 11565
mp 1804 2266 11566
intro 11567
mp 1692 11554 11568
intro 11569
intro 11570
mp 11411 11553 11571
intro 11572
mp 11414 11431 11573
intro 11574
mp 11417 11426 11575
intro 11576
mp 11420 11421 11577
intro 11578
mp 11387 11388 11579
intro 11580
intro 11581
mp 984 2266 2266
intro 11583
intro 11584
mp 6867 2266 11585
intro 11586
dne 11587
mp 984 11582 11588
intro 11589
mp 1881 2266 2266
intro 11591
intro 11592
mp 6867 2266 11593
intro 11594
dne 11595
mp 1881 11590 11596
intro 11597
mp 6868 11598 2266
mp 11354 2266 11599
intro 11600
gen 11601
mp 6870 2266 11602
intro 11603
dne 11604
intro 11605
mp 6873 2266 2266
intro 11607
intro 11608
mp 6875 2266 11609
intro 11610
dne 11611
mp 6873 11606 11612
intro 11613
mp 6871 2266 2266
intro 11615
intro 11616
mp 6875 2266 11617
intro 11618
dne 11619
mp 6871 11614 11620
intro 11621
mp 6876 2266 2266
intro 11623
intro 11624
mp 6878 2266 11625
intro 11626
dne 11627
mp 6876 11622 11628
intro 11629
mp 6878 2266 6503
intro 11631
dne 11632
mp 933 11630 11633
intro 11634
mp 6879 2266 2266
intro 11636
intro 11637
mp 6881 2266 11638
intro 11639
dne 11640
mp 6879 11635 11641
intro 11642
mp 1866 2266 2266
intro 11644
intro 11645
mp 6881 2266 11646
intro 11647
dne 11648
mp 1866 11643 11649
intro 11650
mp 6882 11651 2266
mp 11332 2266 11652
intro 11653
gen 11654
mp 6884 2266 11655
intro 11656
dne 11657
mp 11329 2266 11658
intro 11659
gen 11660
mp 6887 11326 11661
intro 11662
dne 11663
mp 11247 2266 11664
intro 11665
gen 11666
mp 1401 2266 11667
intro 11668
dne 11669
mp 11091 2266 11670
intro 11671
mp 1777 11244 11672
intro 11673
dne 11674
mp 11091 2266 11675
intro 11676
mp 196 2266 2266
intro 11678
dne 11679
intro 11680
intro 11681
mp 11197 11230 11682
intro 11683
mp 11200 9388 11684
intro 11685
mp 11203 11208 11686
intro 11687
mp 11206 11207 11688
intro 11689
mp 11187 11188 11690
intro 11691
mp 11091 2266 11692
intro 11693
mp 197 11677 11694
intro 11695
dne 11696
mp 11091 2266 11697
intro 11698
intro 5177
mp 11197 11230 11700
intro 11701
mp 11200 9388 11702
intro 11703
mp 11203 11208 11704
intro 11705
mp 11206 11207 11706
intro 11707
mp 11187 11188 11708
intro 11709
mp 11091 2266 11710
intro 11711
mp 9324 11699 11712
intro 11713
dne 11714
intro 11715
imp 9329 11253
spec 11717 1 2266
imp 126 191
imp 834 11719
spec 10174 5 10176
spec 11720 17 11721
mp 339 11722 2266
imp 3166 126
spec 237 5 2266
spec 11724 17 11725
mp 680 11726 2266
mp 478 11723 11727
mp 522 11718 11728
intro 11729
gen 11730
mp 11135 11716 11731
intro 11732
gen 11733
intro 11734
gen 11735
mp 11144 11164 11736
mp 11124 11141 11737
gen 11738
mp 1020 11121 11739
intro 11740
* 132 611
s 11742
+ 11743 1
= 11744 8306
imp 11745 89
all 11746
imp 11747 89
+ 8311 11742
= 17 11749
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
imp 11748 11754
imp 11755 89
imp 11756 89
imp 8807 11757
imp 11758 89
imp 11759 89
imp 255 11760
imp 11761 89
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
* 275 618
s 11769
+ 11770 1
= 11771 2837
imp 11772 89
all 11773
imp 11774 89
+ 2842 11769
= 17 11776
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
imp 11775 11781
imp 11782 89
imp 11783 89
imp 8899 11784
imp 11785 89
imp 11786 89
imp 255 11787
imp 11788 89
imp 11789 89
all 11790
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
= 7 480
imp 11796 89
all 11797
imp 11798 89
* 1 480
+ 11800 5
= 611 11801
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
imp 11799 11806
imp 11807 89
imp 11808 274
imp 2829 11809
all 11810
all 11811
imp 11812 89
imp 11783 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
all 11819
imp 627 274
imp 2867 11821
all 11822
all 11823
imp 11824 89
imp 2976 11825
imp 11826 89
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
all 11831
imp 11832 89
= 817 786
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
imp 783 11838
imp 11839 89
imp 11840 274
imp 777 11841
all 11842
all 11843
imp 11844 89
imp 773 11845
imp 11846 89
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
all 11853
all 11854
spec 809 5 2266
spec 11855 1 11856
spec 807 402 11857
spec 11833 7630 11858
* 611 784
s 11860
+ 11861 1
= 11862 2875
imp 11863 89
all 11864
imp 11865 89
+ 2880 11860
= 17 11867
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
imp 11866 11872
imp 11873 89
imp 11874 89
imp 8987 11875
imp 11876 89
imp 11877 89
imp 255 11878
imp 11879 89
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
all 11884
imp 11885 89
imp 2908 1822
all 11887
all 11888
* 618 817
s 11890
+ 11891 1
= 11892 2914
imp 11893 89
all 11894
imp 11895 89
+ 2919 11890
= 17 11897
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
imp 11896 11902
imp 11903 89
imp 11904 89
imp 11889 11905
imp 11906 89
imp 11907 89
imp 255 11908
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
= 117 248
imp 11917 89
all 11918
imp 11919 89
imp 11920 89
imp 246 11921
imp 11922 89
= 275 1563
imp 11924 89
all 11925
imp 11926 89
imp 11927 89
imp 1562 11928
imp 11929 89
imp 10397 11930
imp 2867 11931
all 11932
all 11933
= 117 11867
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
imp 11866 11939
imp 11940 89
imp 11941 89
imp 11934 11942
imp 11943 89
imp 11944 89
imp 11923 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
spec 11914 5 2266
spec 11948 1 2266
= 240 10234
imp 11953 89
all 11954
imp 11955 89
+ 10857 51
= 132 11957
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
imp 11956 11962
imp 11963 89
= 318 883
imp 11965 89
all 11966
imp 11967 89
= 318 1601
imp 11969 89
all 11970
imp 11971 89
* 51 132
s 11973
= 7 11974
imp 11975 89
all 11976
imp 11977 89
* 1 11974
+ 11979 5
= 275 11980
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
imp 11978 11985
imp 11986 89
imp 11987 10850
imp 11972 11988
spec 11811 0 2266
spec 11989 51 11990
spec 346 275 2266
mp 11968 11991 11992
mp 11964 11993 2266
mp 255 2266 11994
= 5 618
imp 11996 89
* 279 275
s 11998
= 940 11999
imp 12000 89
all 12001
imp 12002 89
* 1 11999
+ 12004 938
= 611 12005
imp 12006 89
all 12007
imp 12008 89
imp 12009 89
imp 12003 12010
imp 12011 89
+ 279 1
= 12013 2644
imp 12014 89
all 12015
imp 12016 89
= 1318 2863
imp 12018 89
all 12019
imp 12020 89
* 1317 611
s 12022
= 7 12023
imp 12024 89
all 12025
imp 12026 89
* 1 12023
+ 12028 5
= 618 12029
imp 12030 89
all 12031
imp 12032 89
imp 12033 89
imp 12027 12034
imp 12035 89
* 1317 132
s 12037
= 7 12038
imp 12039 89
all 12040
imp 12041 89
* 1 12038
+ 12043 5
= 275 12044
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
imp 12042 12049
imp 12050 89
imp 12036 12051
imp 12021 12052
* 1 784
imp 793 11808
imp 2908 12055
all 12056
spec 12057 6 2266
spec 12053 12054 12058
= 1318 6
imp 12060 89
all 12061
imp 12062 89
imp 3139 12063
spec 180 6 2266
spec 12064 618 12065
mp 1502 12066 2266
mp 12017 12059 12067
= 759 817
imp 12069 89
all 12070
imp 12071 89
* 402 611
s 12073
= 7 12074
imp 12075 89
all 12076
imp 12077 89
* 1 12074
+ 12079 5
= 618 12080
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
imp 12078 12085
imp 12086 89
= 1558 12023
imp 12088 89
all 12089
imp 12090 89
+ 12028 1556
= 618 12092
imp 12093 89
all 12094
imp 12095 89
imp 12096 89
imp 12091 12097
imp 12098 89
imp 12087 12099
imp 12072 12100
* 279 618
s 12102
= 1809 12103
imp 12104 89
all 12105
imp 12106 89
* 1 12103
+ 12108 1807
= 784 12109
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
imp 12107 12114
imp 12115 89
imp 793 12116
imp 2640 12117
all 12118
spec 12119 5 2266
spec 12101 1 12120
mp 1502 12121 2266
all 12057
imp 4207 827
all 12124
all 12125
= 759 2863
imp 12127 89
all 12128
imp 12129 89
imp 718 12087
imp 12130 12131
imp 12126 12132
s 3631
= 174 12134
imp 12135 89
all 12136
imp 12137 89
* 173 817
s 12139
= 7 12140
imp 12141 89
all 12142
imp 12143 89
* 1 12140
+ 12145 5
= 1555 12146
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
imp 12144 12151
imp 12152 89
imp 12153 793
imp 12138 12154
all 12155
all 12156
imp 11808 793
imp 2908 12158
imp 12157 12159
all 12160
* 173 1555
s 12162
= 7 12163
imp 12164 89
all 12165
imp 12166 89
* 1 12163
+ 12168 5
= 1806 12169
imp 12170 89
all 12171
imp 12172 89
imp 12173 89
imp 12167 12174
imp 12175 89
imp 12176 826
imp 610 12177
all 12178
all 12179
imp 627 826
imp 834 12181
imp 12180 12182
all 12183
all 12184
* 173 1806
s 12186
= 7 12187
imp 12188 89
all 12189
imp 12190 89
* 1 12187
+ 12192 5
= 3631 12193
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
imp 12191 12198
imp 12199 89
= 1555 620
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
imp 617 12205
imp 12206 89
imp 12200 12207
imp 610 12208
all 12209
all 12210
= 784 737
imp 12212 89
all 12213
imp 12214 89
imp 12215 89
imp 735 12216
imp 12217 89
imp 12218 12153
imp 834 12219
imp 12211 12220
all 12221
all 12222
all 12223
* 173 3631
s 12225
= 7 12226
imp 12227 89
all 12228
imp 12229 89
* 1 12226
+ 12231 5
= 3713 12232
imp 12233 89
all 12234
imp 12235 89
imp 12236 89
imp 12230 12237
imp 12238 89
imp 12239 627
imp 610 12240
all 12241
all 12242
imp 841 12176
imp 834 12244
imp 12243 12245
all 12246
all 12247
all 12248
all 12249
= 3795 819
imp 12251 89
all 12252
imp 12253 89
imp 12254 89
imp 816 12255
imp 12256 89
imp 12257 627
imp 610 12258
all 12259
all 12260
= 3631 620
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
imp 617 12266
imp 12267 89
imp 841 12268
imp 834 12269
imp 12261 12270
all 12271
all 12272
all 12273
all 12274
all 12275
spec 850 275 2266
spec 12276 132 12277
spec 12250 117 12278
spec 12224 17 12279
spec 12185 1601 12280
spec 12161 5 12281
spec 12133 1 12282
mp 12123 12283 2266
mp 2829 12284 2266
mp 274 12285 2266
mp 11808 12122 12286
mp 12012 12068 12287
intro 12288
= 25 784
imp 12290 89
all 12291
imp 12292 89
imp 3140 89
imp 12294 3139
imp 126 12295
spec 215 5 2266
spec 12296 618 12297
spec 11724 618 11725
mp 2829 12299 2266
mp 12293 12298 12300
mp 11997 12301 2266
mp 1502 12289 12302
mp 952 2266 12303
intro 12304
* 17 1555
s 12306
+ 12307 1
* 9435 132
s 12309
= 12308 12310
imp 12311 89
all 12312
imp 12313 89
* 1 12310
+ 12315 12306
= 275 12316
imp 12317 89
all 12318
imp 12319 89
imp 12320 89
imp 12314 12321
imp 12322 89
subst 1961 5 618 2266 3157
* 4211 132
s 12325
= 1558 12326
imp 12327 89
all 12328
imp 12329 89
* 1 12326
+ 12331 1556
= 275 12332
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
imp 12330 12337
imp 12338 89
* 2644 117
s 12340
= 7 12341
imp 12342 89
all 12343
imp 12344 89
* 1 12341
+ 12346 5
= 132 12347
imp 12348 89
all 12349
imp 12350 89
imp 12351 89
imp 12345 12352
imp 12353 89
= 3204 12341
imp 12355 89
all 12356
imp 12357 89
+ 12346 618
= 132 12359
imp 12360 89
all 12361
imp 12362 89
imp 12363 89
imp 12358 12364
imp 12365 89
* 2863 132
s 12367
= 3279 12368
imp 12369 89
all 12370
imp 12371 89
* 1 12368
+ 12373 784
= 275 12374
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
imp 12372 12379
imp 12380 89
= 7 12368
imp 12382 89
all 12383
imp 12384 89
+ 12373 5
= 275 12386
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
imp 12385 12391
imp 12392 89
= 618 1
imp 12393 12394
imp 12381 12395
* 2904 275
s 12397
= 174 12398
imp 12399 89
all 12400
imp 12401 89
* 1 12398
+ 12403 17
= 611 12404
imp 12405 89
all 12406
imp 12407 89
imp 12408 89
imp 12402 12409
imp 12410 89
= 7 12398
imp 12412 89
all 12413
imp 12414 89
+ 12403 5
= 611 12416
imp 12417 89
all 12418
imp 12419 89
imp 12420 89
imp 12415 12421
imp 12422 89
imp 12423 109
imp 12411 12424
all 12425
= 174 12074
imp 12427 89
all 12428
imp 12429 89
+ 12079 17
= 618 12431
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
imp 12430 12436
imp 12437 89
imp 12087 109
imp 12438 12439
all 12440
all 12441
= 784 561
imp 12443 89
all 12444
imp 12445 89
imp 12446 89
imp 559 12447
imp 12448 89
= 784 711
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
imp 710 12454
imp 12455 89
imp 12456 109
imp 12449 12457
all 12458
all 12459
all 12460
spec 724 117 2266
spec 12461 17 12462
spec 12442 618 12463
spec 12426 611 12464
spec 12396 1 12465
* 2644 275
s 12467
= 3204 12468
imp 12469 89
all 12470
imp 12471 89
* 1 12468
+ 12473 618
= 611 12474
imp 12475 89
all 12476
imp 12477 89
imp 12478 89
imp 12472 12479
imp 12480 89
= 3279 2644
imp 12482 89
all 12483
imp 12484 89
= 3320 2863
imp 12486 89
all 12487
imp 12488 89
* 2863 611
s 12490
= 7 12491
imp 12492 89
all 12493
imp 12494 89
* 1 12491
+ 12496 5
= 618 12497
imp 12498 89
all 12499
imp 12500 89
imp 12501 89
imp 12495 12502
imp 12503 89
imp 12504 12393
imp 12489 12505
spec 12057 618 2266
spec 12506 611 12507
spec 97 1601 2266
mp 12485 12508 12509
mp 12481 12510 2266
mp 12366 12466 12511
= 174 524
imp 12513 89
all 12514
imp 12515 89
* 1 524
+ 12517 17
= 275 12518
imp 12519 89
all 12520
imp 12521 89
imp 12522 89
imp 12516 12523
imp 12524 89
subst 12525 5 618 2266 2266
mp 12354 12512 12526
subst 12339 611 1 12527 2266
subst 12323 618 5 12324 12528
mp 952 2266 12529
intro 12530
mp 11997 12305 12531
intro 12532
dne 12533
intro 12534
intro 12535
gen 12536
gen 12537
mp 8899 2266 12538
mp 11783 12539 2266
intro 12540
mp 11786 11995 12541
intro 12542
mp 11789 11952 12543
intro 12544
mp 11950 11951 12545
intro 12546
intro 12547
mp 11812 2266 2266
intro 12549
intro 12550
mp 11814 2266 12551
intro 12552
dne 12553
mp 11812 12548 12554
intro 12555
mp 11783 2266 2266
intro 12557
intro 12558
mp 11814 2266 12559
intro 12560
dne 12561
mp 11783 12556 12562
intro 12563
mp 11815 12564 2266
mp 11916 2266 12565
intro 12566
gen 12567
mp 11817 2266 12568
intro 12569
dne 12570
mp 11886 2266 12571
intro 12572
gen 12573
mp 11820 11859 12574
intro 12575
dne 12576
intro 12577
mp 773 2266 2266
intro 12579
intro 12580
mp 872 2266 12581
intro 12582
dne 12583
mp 773 12578 12584
intro 12585
mp 870 2266 2266
intro 12587
intro 12588
mp 872 2266 12589
intro 12590
dne 12591
mp 870 12586 12592
intro 12593
mp 873 2266 2266
intro 12595
intro 12596
mp 875 2266 12597
intro 12598
dne 12599
mp 873 12594 12600
intro 12601
mp 875 2266 10801
intro 12603
dne 12604
mp 255 12602 12605
intro 12606
mp 876 12607 2266
mp 11795 2266 12608
intro 12609
gen 12610
mp 878 2266 12611
intro 12612
dne 12613
mp 11768 2266 12614
intro 12615
gen 12616
mp 881 2266 12617
intro 12618
dne 12619
intro 12620
gen 12621
gen 12622
gen 12623
mp 925 11741 12624
intro 12625
* 402 618
s 12627
= 7 12628
imp 12629 89
all 12630
imp 12631 89
* 1 12628
+ 12633 5
= 784 12634
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
imp 12632 12639
imp 12640 89
imp 12641 89
all 12642
imp 826 89
all 12644
imp 12645 89
= 1555 267
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
imp 265 12651
imp 12652 89
imp 12653 89
all 12654
imp 12655 89
all 12656
spec 439 611 2266
spec 12657 275 12658
spec 12646 5 12659
= 174 12628
imp 12661 89
all 12662
imp 12663 89
+ 12633 17
= 784 12665
imp 12666 89
all 12667
imp 12668 89
imp 12669 89
imp 12664 12670
imp 12671 89
* 312 784
s 12673
= 7 12674
imp 12675 89
all 12676
imp 12677 89
* 1 12674
+ 12679 5
= 817 12680
imp 12681 89
all 12682
imp 12683 89
imp 12684 89
imp 12678 12685
imp 12686 89
* 312 611
s 12688
= 174 12689
imp 12690 89
all 12691
imp 12692 89
* 1 12689
+ 12694 17
= 618 12695
imp 12696 89
all 12697
imp 12698 89
imp 12699 89
imp 12693 12700
imp 12701 89
= 7 12689
imp 12703 89
all 12704
imp 12705 89
+ 12694 5
= 618 12707
imp 12708 89
all 12709
imp 12710 89
imp 12711 89
imp 12706 12712
imp 12713 89
imp 12714 109
imp 12702 12715
* 657 618
s 12717
= 174 12718
imp 12719 89
all 12720
imp 12721 89
* 1 12718
+ 12723 17
= 784 12724
imp 12725 89
all 12726
imp 12727 89
imp 12728 89
imp 12722 12729
imp 12730 89
= 7 12718
imp 12732 89
all 12733
imp 12734 89
+ 12723 5
= 784 12736
imp 12737 89
all 12738
imp 12739 89
imp 12740 89
imp 12735 12741
imp 12742 89
imp 12743 109
imp 12731 12744
all 12745
* 402 784
s 12747
= 174 12748
imp 12749 89
all 12750
imp 12751 89
* 1 12748
+ 12753 17
= 817 12754
imp 12755 89
all 12756
imp 12757 89
imp 12758 89
imp 12752 12759
imp 12760 89
= 7 12748
imp 12762 89
all 12763
imp 12764 89
+ 12753 5
= 817 12766
imp 12767 89
all 12768
imp 12769 89
imp 12770 89
imp 12765 12771
imp 12772 89
imp 12773 109
imp 12761 12774
all 12775
all 12776
= 1555 561
imp 12778 89
all 12779
imp 12780 89
imp 12781 89
imp 559 12782
imp 12783 89
= 1555 711
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
imp 710 12789
imp 12790 89
imp 12791 109
imp 12784 12792
all 12793
all 12794
all 12795
spec 724 275 2266
spec 12796 132 12797
spec 12777 17 12798
spec 12746 1 12799
spec 12716 5 12800
= 759 132
imp 12802 89
all 12803
imp 12804 89
= 313 275
imp 12806 89
all 12807
imp 12808 89
imp 12687 12714
imp 12809 12810
imp 777 12154
all 12812
spec 12813 17 2266
spec 12811 1 12814
mp 12805 12815 2266
mp 12641 12816 2266
mp 10515 12801 12817
mp 10693 12818 2266
subst 12687 1 5 12819 2266
mp 12672 2266 12820
intro 12821
gen 12822
mp 12643 12660 12823
intro 12824
dne 12825
intro 12826
intro 12827
intro 12828
gen 12829
gen 12830
gen 12831
gen 12832
gen 12833
gen 12834
gen 12835
mp 851 12626 12836
intro 12837
imp 467 387
imp 351 12839
all 12840
+ 275 17
+ 12842 1
= 12843 5
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
imp 12841 12848
imp 12849 89
imp 12850 89
imp 351 12851
imp 12852 89
imp 12853 89
all 12854
+ 611 117
+ 12856 1
= 12857 5
imp 12858 89
all 12859
imp 12860 89
imp 12861 89
imp 390 12862
imp 12863 89
imp 12864 89
imp 351 12865
imp 12866 89
imp 12867 89
all 12868
imp 12869 89
spec 400 118 2266
spec 12870 5 12871
imp 826 274
imp 937 12873
all 12874
all 12875
imp 12876 89
imp 1419 12877
imp 12878 89
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
all 12883
imp 12884 89
imp 793 744
imp 777 12886
all 12887
all 12888
imp 12889 89
all 12890
imp 2040 387
imp 351 12892
all 12893
imp 826 744
imp 937 12895
all 12896
all 12897
imp 12898 89
all 12899
imp 12900 89
imp 4459 12901
imp 12894 12902
imp 351 12903
imp 12153 744
imp 610 12905
all 12906
all 12907
imp 12908 89
all 12909
imp 12910 89
imp 6122 12911
imp 390 12912
imp 351 12913
all 12914
= 1806 620
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
imp 617 12920
imp 12921 89
imp 12922 744
imp 610 12923
all 12924
all 12925
imp 12926 89
all 12927
imp 12928 89
imp 10564 12929
imp 390 12930
imp 351 12931
all 12932
all 12933
spec 757 132 2266
spec 12934 117 12935
spec 12915 17 12936
spec 12904 1 12937
mp 351 12938 2266
mp 12841 12939 2266
= 1649 12842
imp 12941 89
all 12942
imp 12943 89
= 1798 12856
imp 12945 89
all 12946
imp 12947 89
imp 12861 4459
imp 12948 12949
imp 113 6122
imp 6086 12951
all 12952
spec 130 132 2266
spec 12953 8594 12954
spec 12950 1 12955
= 8594 8594
spec 12942 5 2266
refl 8594
law 12959
mp 12957 12958 12960
intro 12961
mp 12944 12956 12962
mp 12847 12963 2266
mp 2534 12940 12964
imp 12153 274
imp 1502 12966
all 12967
all 12968
imp 12969 89
imp 4617 12970
imp 12971 89
imp 12972 89
all 12973
imp 12974 89
imp 12975 89
all 12976
imp 12977 89
* 657 117
s 12979
= 313 12980
imp 12981 89
all 12982
imp 12983 89
* 1 12980
+ 12985 132
= 5 12986
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
imp 12984 12991
imp 12992 89
= 132 11801
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
imp 11799 12998
imp 12999 89
= 117 11801
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
imp 11799 13005
imp 13006 89
imp 13000 13007
imp 937 13008
all 13009
all 13010
imp 13011 89
imp 12993 13012
imp 13013 89
imp 13014 89
all 13015
imp 2040 515
imp 351 13017
all 13018
imp 2410 596
imp 351 13020
all 13021
* 883 132
s 13023
= 174 13024
imp 13025 89
all 13026
imp 13027 89
* 1 13024
+ 13029 17
= 5 13030
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
imp 13028 13035
imp 13036 89
= 275 620
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
imp 617 13042
imp 13043 89
imp 13044 634
imp 1502 13045
all 13046
all 13047
imp 13048 89
imp 13037 13049
imp 13050 89
imp 13051 89
all 13052
imp 13053 89
imp 383 13054
imp 13022 13055
imp 592 13056
imp 383 471
imp 351 13058
all 13059
= 5 10686
imp 13061 89
all 13062
imp 13063 89
imp 13064 89
imp 10685 13065
imp 13066 89
= 611 786
imp 13068 89
all 13069
imp 13070 89
imp 13071 89
imp 783 13072
imp 13073 89
= 117 786
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
imp 783 13079
imp 13080 89
imp 13074 13081
imp 610 13082
all 13083
all 13084
imp 13085 89
imp 13067 13086
imp 13087 89
imp 13088 89
all 13089
imp 13090 89
imp 467 13091
imp 13060 13092
imp 463 13093
all 13094
spec 650 1 2266
spec 649 5 13096
spec 13095 117 13097
spec 13057 17 13098
mp 322 13099 2266
mp 13019 13100 2266
= 12857 17
imp 13102 89
all 13103
imp 13104 89
= 118 12856
imp 13106 89
all 13107
imp 13108 89
+ 618 132
= 133 13110
imp 13111 89
all 13112
imp 13113 89
+ 13110 1
= 13115 5
imp 13116 89
all 13117
imp 13118 89
imp 13119 729
imp 13114 13120
spec 5340 12842 5341
spec 13121 5 13122
+ 17 275
= 13124 12842
spec 13107 275 2266
spec 8548 275 8549
mp 13125 13126 13127
intro 13128
mp 13109 13123 13129
mp 13105 13130 2266
mp 122 13101 13131
= 2411 1603
imp 13133 89
all 13134
imp 13135 89
+ 1608 611
= 17 13137
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
imp 13136 13142
imp 13143 89
imp 12176 274
imp 1597 13145
all 13146
all 13147
imp 13148 89
imp 13144 13149
imp 13150 89
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
all 13155
imp 13156 89
spec 13155 1 2266
imp 826 13007
imp 937 13159
all 13160
all 13161
imp 13162 89
imp 12993 13163
imp 13164 89
spec 12973 17 2266
mp 12993 2266 2266
= 275 12080
imp 13168 89
all 13169
imp 13170 89
imp 13171 89
imp 12078 13172
imp 13173 89
= 132 12080
imp 13175 89
all 13176
imp 13177 89
imp 13178 89
imp 12078 13179
imp 13180 89
imp 13174 13181
imp 10560 13182
= 275 786
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
imp 783 13188
imp 13189 89
imp 13074 13190
imp 1597 13191
all 13192
spec 13193 5 2266
spec 13183 1 13194
mp 937 13195 2266
* 402 817
s 13197
= 7 13198
imp 13199 89
all 13200
imp 13201 89
* 1 13198
+ 13203 5
= 1555 13204
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
imp 13202 13209
imp 13210 89
imp 13211 13174
imp 10560 13212
imp 12176 13074
imp 1597 13214
all 13215
spec 13216 5 2266
spec 13213 1 13217
mp 937 13218 2266
mp 826 13219 2266
mp 13000 13196 13220
intro 13221
intro 13222
gen 13223
gen 13224
mp 13162 13167 13225
intro 13226
mp 13165 13166 13227
intro 13228
mp 12975 13158 13229
intro 13230
intro 13231
mp 13011 2266 2266
intro 13233
intro 13234
mp 13013 2266 13235
intro 13236
dne 13237
mp 13011 13232 13238
intro 13239
intro 13167
intro 13241
mp 13013 2266 13242
intro 13243
dne 13244
mp 12993 13240 13245
intro 13246
mp 13014 13247 2266
mp 13157 2266 13248
intro 13249
gen 13250
mp 13016 13132 13251
intro 13252
dne 13253
mp 12978 2266 13254
intro 13255
gen 13256
mp 12891 12965 13257
intro 13258
dne 13259
intro 13260
mp 12847 2266 2266
intro 13262
intro 13263
mp 12849 2266 13264
intro 13265
dne 13266
mp 12847 13261 13267
intro 13268
mp 12841 2266 2266
intro 13270
intro 13271
mp 12849 2266 13272
intro 13273
dne 13274
mp 12841 13269 13275
intro 13276
mp 12850 2266 2266
intro 13278
intro 13279
mp 12852 2266 13280
intro 13281
dne 13282
mp 12850 13277 13283
intro 13284
intro 11067
intro 13286
mp 12852 2266 13287
intro 13288
dne 13289
mp 351 13285 13290
intro 13291
mp 12853 13292 2266
mp 12885 2266 13293
intro 13294
gen 13295
mp 12855 12872 13296
intro 13297
dne 13298
gen 13299
gen 13300
gen 13301
gen 13302
mp 810 12838 13303
intro 13304
= 174 132
imp 13306 89
all 13307
imp 13308 89
imp 793 13007
imp 13309 13310
all 13311
all 13312
imp 13313 89
all 13314
imp 13315 89
imp 383 13316
all 13317
spec 13317 5 2266
mp 3018 13319 3059
intro 13320
= 174 312
imp 13322 89
all 13323
imp 13324 89
imp 13325 13310
all 13326
all 13327
imp 13328 89
all 13329
imp 13330 89
imp 522 13331
imp 13317 13332
all 13333
= 2 17
imp 13335 89
all 13336
imp 13337 89
imp 259 745
all 13339
all 13340
imp 13341 89
all 13342
imp 13343 89
imp 13338 13344
ind 13317
= 0 267
imp 13347 89
all 13348
imp 13349 89
imp 13350 89
imp 265 13351
imp 13352 89
imp 11808 13353
imp 259 13354
all 13355
all 13356
spec 13342 0 2266
= 759 0
imp 13359 89
all 13360
imp 13361 89
imp 102 3139
imp 13362 13363
spec 10573 0 10574
spec 13364 5 13365
mp 259 13366 2266
spec 102 5 2266
mp 13338 13367 13368
mp 3134 3135 13369
intro 13370
dne 13371
intro 13372
intro 13373
gen 13374
gen 13375
mp 13357 13358 13376
intro 13377
intro 13378
mp 13345 13346 13379
= 174 657
imp 13381 89
all 13382
imp 13383 89
imp 826 634
imp 13384 13385
all 13386
all 13387
imp 13388 89
all 13389
imp 13390 89
imp 12087 89
all 13392
imp 793 89
all 13394
imp 13395 89
= 817 267
imp 13397 89
all 13398
imp 13399 89
imp 13400 89
imp 265 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
all 13406
spec 439 275 2266
spec 13407 132 13408
spec 13396 5 13409
imp 12153 13081
imp 887 13411
all 13412
all 13413
imp 13414 89
all 13415
imp 13416 89
* 312 275
s 13418
= 174 13419
imp 13420 89
all 13421
imp 13422 89
* 1 13419
+ 13424 17
= 5 13425
imp 13426 89
all 13427
imp 13428 89
imp 13429 89
imp 13423 13430
imp 13431 89
imp 13190 13081
imp 777 13433
all 13434
all 13435
imp 13436 89
imp 13432 13437
imp 13438 89
imp 13439 89
all 13440
imp 2040 6031
imp 351 13442
all 13443
* 657 611
s 13445
= 174 13446
imp 13447 89
all 13448
imp 13449 89
* 1 13446
+ 13451 17
= 5 13452
imp 13453 89
all 13454
imp 13455 89
imp 13456 89
imp 13450 13457
imp 13458 89
= 611 819
imp 13460 89
all 13461
imp 13462 89
imp 13463 89
imp 816 13464
imp 13465 89
= 117 819
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
imp 816 13471
imp 13472 89
imp 13466 13473
imp 937 13474
all 13475
all 13476
imp 13477 89
imp 13459 13478
imp 13479 89
imp 13480 89
all 13481
imp 13482 89
imp 2040 13483
imp 13444 13484
imp 2027 13485
imp 383 6045
imp 351 13487
all 13488
= 5 12665
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
imp 12664 13494
imp 13495 89
= 618 12146
imp 13497 89
all 13498
imp 13499 89
imp 13500 89
imp 12144 13501
imp 13502 89
= 117 12146
imp 13504 89
all 13505
imp 13506 89
imp 13507 89
imp 12144 13508
imp 13509 89
imp 13503 13510
imp 610 13511
all 13512
all 13513
imp 13514 89
imp 13496 13515
imp 13516 89
imp 13517 89
all 13518
imp 13519 89
imp 2410 13520
imp 13489 13521
imp 3197 13522
all 13523
= 784 620
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
imp 617 13529
imp 13530 89
imp 13531 634
imp 610 13532
all 13533
all 13534
imp 13535 89
imp 606 13536
imp 13537 89
imp 13538 89
all 13539
imp 13540 89
imp 383 13541
imp 599 13542
imp 592 13543
all 13544
all 13545
spec 650 5 2266
spec 13546 117 13547
spec 13524 17 13548
spec 13486 1 13549
mp 463 13550 2266
imp 3203 6031
imp 351 13552
spec 13553 1 2266
mp 351 13554 2266
= 133 611
imp 13556 89
all 13557
imp 13558 89
imp 2534 113
imp 3162 13560
spec 129 117 9988
spec 13561 275 13562
mp 467 13563 2266
mp 13559 13564 2266
mp 2410 13555 13565
intro 13566
intro 13567
gen 13568
mp 474 13551 13569
= 3625 132
imp 13571 89
all 13572
imp 13573 89
imp 10564 113
imp 12293 13575
spec 129 611 9988
spec 13576 117 13577
* 312 618
s 13579
= 7 13580
imp 13581 89
all 13582
imp 13583 89
* 1 13580
+ 13585 5
= 784 13586
imp 13587 89
all 13588
imp 13589 89
imp 13590 89
imp 13584 13591
imp 13592 89
imp 13593 3278
imp 826 3319
all 13595
= 8 1555
imp 13597 89
all 13598
imp 13599 89
imp 12653 13600
all 13601
all 13602
spec 655 611 2266
spec 13603 275 13604
spec 13596 17 13605
spec 13594 1 13606
mp 12087 13607 2266
mp 3203 13578 13608
mp 13574 13609 2266
mp 467 13570 13610
imp 12176 13473
imp 8300 13612
all 13613
all 13614
imp 13615 89
all 13616
imp 13617 89
spec 13616 1 2266
= 5 275
imp 13620 89
= 759 618
imp 13622 89
all 13623
imp 13624 89
= 611 12766
imp 13626 89
all 13627
imp 13628 89
imp 13629 89
imp 12765 13630
imp 13631 89
= 132 12766
imp 13633 89
all 13634
imp 13635 89
imp 13636 89
imp 12765 13637
imp 13638 89
imp 13632 13639
imp 13625 13640
= 275 12146
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
imp 12144 13646
imp 13647 89
imp 13503 13648
imp 1502 13649
all 13650
spec 13651 5 2266
spec 13641 1 13652
mp 777 13653 2266
* 402 1555
s 13655
= 7 13656
imp 13657 89
all 13658
imp 13659 89
* 1 13656
+ 13661 5
= 1806 13662
imp 13663 89
all 13664
imp 13665 89
imp 13666 89
imp 13660 13667
imp 13668 89
imp 13669 13632
imp 13625 13670
imp 12200 13503
imp 1502 13672
all 13673
spec 13674 5 2266
spec 13671 1 13675
mp 777 13676 2266
mp 12153 13677 2266
mp 13190 13654 13678
intro 13679
spec 12296 275 12297
spec 11724 275 11725
mp 887 13682 2266
mp 3304 13681 13683
mp 13621 13684 2266
mp 777 13680 13685
mp 13081 2266 13686
intro 13687
* 6 784
s 13689
= 174 13690
imp 13691 89
all 13692
imp 13693 89
* 1 13690
+ 13695 17
= 132 13696
imp 13697 89
all 13698
imp 13699 89
imp 13700 89
imp 13694 13701
imp 13702 89
subst 1961 5 275 2266 3157
* 883 817
s 13705
= 7 13706
imp 13707 89
all 13708
imp 13709 89
* 1 13706
+ 13711 5
= 1555 13712
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
imp 13710 13717
imp 13718 89
* 1601 784
s 13720
= 7 13721
imp 13722 89
all 13723
imp 13724 89
* 1 13721
+ 13726 5
= 132 13727
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
imp 13725 13732
imp 13733 89
= 313 13706
imp 13735 89
all 13736
imp 13737 89
+ 13711 132
= 1555 13739
imp 13740 89
all 13741
imp 13742 89
imp 13743 89
imp 13738 13744
imp 13745 89
* 1601 1555
s 13747
= 2041 13748
imp 13749 89
all 13750
imp 13751 89
* 1 13748
+ 13753 275
= 1806 13754
imp 13755 89
all 13756
imp 13757 89
imp 13758 89
imp 13752 13759
imp 13760 89
= 7 13748
imp 13762 89
all 13763
imp 13764 89
+ 13753 5
= 1806 13766
imp 13767 89
all 13768
imp 13769 89
imp 13770 89
imp 13765 13771
imp 13772 89
imp 13773 2612
imp 13761 13774
* 2644 1806
s 13776
= 174 13777
imp 13778 89
all 13779
imp 13780 89
* 1 13777
+ 13782 17
= 3631 13783
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
imp 13781 13788
imp 13789 89
= 7 13777
imp 13791 89
all 13792
imp 13793 89
+ 13782 5
= 3631 13795
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
imp 13794 13800
imp 13801 89
imp 13802 109
imp 13790 13803
all 13804
* 402 3631
s 13806
= 174 13807
imp 13808 89
all 13809
imp 13810 89
* 1 13807
+ 13812 17
= 3713 13813
imp 13814 89
all 13815
imp 13816 89
imp 13817 89
imp 13811 13818
imp 13819 89
= 7 13807
imp 13821 89
all 13822
imp 13823 89
+ 13812 5
= 3713 13825
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
imp 13824 13830
imp 13831 89
imp 13832 109
imp 13820 13833
all 13834
all 13835
= 3795 561
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
imp 559 13841
imp 13842 89
= 3795 711
imp 13844 89
all 13845
imp 13846 89
imp 13847 89
imp 710 13848
imp 13849 89
imp 13850 109
imp 13843 13851
all 13852
all 13853
all 13854
spec 724 817 2266
spec 13855 784 13856
spec 13836 275 13857
spec 13805 117 13858
spec 13775 1 13859
mp 13746 13860 2266
mp 13719 13861 2266
subst 13734 117 1 13862 2266
intro 13863
* 6 1555
s 13865
= 174 13866
imp 13867 89
all 13868
imp 13869 89
* 1 13866
+ 13871 17
= 1806 13872
imp 13873 89
all 13874
imp 13875 89
imp 13876 89
imp 13870 13877
imp 13878 89
= 1 611
refl 275
law 13881
subst 13880 275 5 13704 13882
subst 13879 5 275 13883 2266
mp 13719 13864 13884
subst 13703 275 5 13704 13885
mp 13081 2266 13886
intro 13887
mp 13621 13688 13888
intro 13889
dne 13890
intro 13891
intro 13892
gen 13893
gen 13894
mp 13414 13619 13895
intro 13896
intro 13897
mp 13436 2266 2266
intro 13899
intro 13900
mp 13438 2266 13901
intro 13902
dne 13903
mp 13436 13898 13904
intro 13905
mp 13432 2266 2266
intro 13907
intro 13908
mp 13438 2266 13909
intro 13910
dne 13911
mp 13432 13906 13912
intro 13913
mp 13439 13914 2266
mp 13618 2266 13915
intro 13916
gen 13917
mp 13441 13611 13918
intro 13919
dne 13920
mp 13417 2266 13921
intro 13922
gen 13923
mp 13393 13410 13924
intro 13925
dne 13926
mp 13391 2266 13927
intro 13928
gen 13929
mp 13315 10986 13930
intro 13931
dne 13932
intro 13933
= 25 173
imp 13935 89
all 13936
imp 13937 89
imp 191 113
imp 13938 13939
spec 129 198 9988
spec 13940 17 13941
spec 107 1 2266
mp 107 13942 13943
mp 522 13944 2266
mp 383 13934 13945
intro 13946
intro 13947
gen 13948
mp 13334 13380 13949
mp 13318 13321 13950
intro 13951
intro 13952
intro 13953
gen 13954
gen 13955
gen 13956
gen 13957
mp 758 13305 13958
intro 13959
+ 569 5
= 13961 275
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
imp 710 13966
imp 13967 89
+ 569 17
= 13969 275
imp 13970 89
all 13971
imp 13972 89
imp 13973 89
imp 559 13974
imp 13975 89
= 759 13419
imp 13977 89
all 13978
imp 13979 89
* 13419 1
+ 13981 117
= 13982 611
imp 13983 89
all 13984
imp 13985 89
imp 13986 89
imp 13980 13987
imp 13988 89
= 7 13419
imp 13990 89
all 13991
imp 13992 89
+ 13981 5
= 13994 611
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
imp 13993 13999
imp 14000 89
imp 14001 3140
imp 13989 14002
* 13446 1
+ 14004 17
= 14005 618
imp 14006 89
all 14007
imp 14008 89
imp 14009 89
imp 13450 14010
imp 14011 89
= 7 13446
imp 14013 89
all 14014
imp 14015 89
+ 14004 5
= 14017 618
imp 14018 89
all 14019
imp 14020 89
imp 14021 89
imp 14016 14022
imp 14023 89
imp 14024 109
imp 14012 14025
all 14026
= 681 784
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
imp 680 14032
imp 14033 89
= 408 784
imp 14035 89
all 14036
imp 14037 89
imp 14038 89
imp 406 14039
imp 14040 89
imp 14041 109
imp 14034 14042
all 14043
all 14044
spec 700 132 2266
spec 14045 260 14046
spec 14027 5 14047
spec 14003 1 14048
+ 13424 5
= 611 14050
imp 14051 89
all 14052
imp 14053 89
imp 14054 89
imp 13993 14055
imp 14056 89
imp 14057 14001
* 613 1
+ 14059 5
= 14060 618
imp 14061 89
all 14062
imp 14063 89
imp 14064 89
imp 617 14065
imp 14066 89
imp 627 14067
all 14068
= 784 267
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
imp 265 14074
imp 14075 89
= 422 784
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
imp 265 14081
imp 14082 89
imp 14076 14083
all 14084
all 14085
spec 705 132 2266
spec 14086 117 14087
spec 14069 17 14088
spec 14058 5 14089
mp 568 14090 2266
mp 13976 14049 14091
spec 14058 1 14089
mp 718 14093 2266
mp 13968 14092 14094
intro 14095
intro 14096
gen 14097
gen 14098
gen 14099
gen 14100
gen 14101
mp 725 13960 14102
intro 14103
mp 265 2266 2266
intro 14105
intro 14106
mp 273 2266 14107
intro 14108
dne 14109
mp 265 2266 14110
mp 271 2266 2266
intro 14112
intro 14113
mp 273 2266 14114
intro 14115
dne 14116
spec 13971 1 2266
* 527 5
+ 14119 17
= 14120 1
= 1 275
refl 132
law 14123
subst 14122 132 267 2266 14124
= 14120 42
= 569 560
spec 66 261 2266
spec 14127 1 14128
refl 422
law 14130
subst 14126 421 266 14129 14131
subst 14121 267 132 14125 14132
mp 423 14118 14133
intro 14134
mp 13973 2266 14135
intro 14136
gen 14137
mp 270 14117 14138
intro 14139
dne 14140
mp 426 14111 14141
intro 14142
intro 14143
gen 14144
gen 14145
gen 14146
gen 14147
mp 706 14104 14148
intro 14149
imp 667 89
all 14151
+ 662 17
= 663 14153
= 2574 8547
imp 14155 5893
= 3082 13
imp 14157 5935
all 14158
spec 46 117 2266
spec 14159 17 14160
spec 14156 662 14161
+ 10374 132
= 14163 1
= 611 1
* 657 1
+ 14166 117
+ 10374 117
= 14167 14168
= 759 657
imp 14170 89
all 14171
imp 14172 89
= 313 883
imp 14174 89
all 14175
imp 14176 89
+ 957 117
= 14178 611
+ 14166 132
= 14180 611
imp 14181 209
imp 14179 14182
imp 14177 14183
= 2041 1601
imp 14185 89
all 14186
imp 14187 89
+ 1506 132
= 14189 618
* 883 1
+ 14191 275
= 14192 618
imp 14193 209
imp 14190 14194
imp 14188 14195
all 14196
= 2411 2644
imp 14198 89
all 14199
imp 14200 89
+ 1602 275
= 14202 784
* 1601 1
+ 14204 17
= 14205 784
imp 14206 209
imp 14203 14207
imp 14201 14208
all 14209
all 14210
= 313 2863
imp 14212 89
all 14213
imp 14214 89
+ 2645 117
= 14216 817
* 2644 1
+ 14218 17
= 14219 817
imp 14220 209
imp 14217 14221
imp 14215 14222
all 14223
all 14224
all 14225
= 663 1555
= 666 1555
imp 14228 209
imp 14227 14229
imp 661 14230
all 14231
all 14232
all 14233
all 14234
spec 675 275 2266
spec 14235 132 14236
spec 14226 17 14237
spec 14211 117 14238
spec 14197 1 14239
spec 14184 5 14240
mp 14173 14241 2266
mp 667 14242 2266
mp 664 14243 2266
mp 113 5251 14244
= 2041 883
imp 14246 89
all 14247
imp 14248 89
= 14163 611
= 14167 611
imp 14251 383
imp 14250 14252
imp 14249 14253
= 2411 1601
imp 14255 89
all 14256
imp 14257 89
+ 1506 275
= 14259 618
+ 14191 132
= 14261 618
imp 14262 209
imp 14260 14263
imp 14258 14264
all 14265
= 3204 2644
imp 14267 89
all 14268
imp 14269 89
+ 1602 611
= 14271 784
imp 14272 14207
imp 14270 14273
all 14274
all 14275
spec 14226 117 14237
spec 14276 17 14277
spec 14266 5 14278
spec 14254 1 14279
mp 661 14280 2266
mp 664 14281 2266
mp 667 14282 2266
mp 209 14245 14283
subst 1961 5 1 14284 3157
subst 2326 1 5 14285 3146
refl 14153
law 14287
subst 14169 5 1 14286 14288
= 1 14178
refl 666
law 14291
subst 14290 666 275 2266 14292
subst 14165 666 14153 14289 14293
subst 14164 275 14153 14294 2266
mp 14154 14162 14295
mp 5831 2266 14296
intro 14297
gen 14298
mp 14152 2266 14299
intro 14300
dne 14301
mp 37 2266 14302
intro 14303
gen 14304
mp 684 2266 14305
intro 14306
dne 14307
intro 14308
mp 692 2266 2266
intro 14310
intro 14311
mp 694 2266 14312
intro 14313
dne 14314
mp 692 14309 14315
intro 14316
mp 406 2266 2266
intro 14318
intro 14319
mp 694 2266 14320
intro 14321
dne 14322
mp 406 14317 14323
intro 14324
mp 695 14325 2266
intro 14326
mp 685 2266 2266
intro 14328
intro 14329
mp 687 2266 14330
intro 14331
dne 14332
mp 685 14327 14333
intro 14334
mp 680 2266 2266
intro 14336
intro 14337
mp 687 2266 14338
intro 14339
dne 14340
mp 680 14335 14341
intro 14342
mp 688 14343 2266
intro 14344
intro 14345
gen 14346
gen 14347
gen 14348
gen 14349
mp 701 14150 14350
intro 14351
s 14163
+ 14353 1
= 14354 14163
imp 14355 89
all 14356
imp 14357 89
spec 186 663 2266
+ 14178 1
= 14360 14163
imp 14361 89
all 14362
imp 14363 89
= 14354 14178
imp 14365 89
all 14366
imp 14367 89
+ 10727 275
s 14369
+ 14370 1
* 883 17
+ 14372 132
= 14371 14373
imp 14374 89
all 14375
imp 14376 89
+ 14373 1
= 14378 5
imp 14379 89
all 14380
imp 14381 89
= 14371 5
imp 14383 89
all 14384
imp 14385 89
imp 14382 14386
imp 14377 14387
* 1601 132
+ 14389 611
s 14390
+ 14391 1
= 14392 17
imp 14393 89
all 14394
imp 14395 89
= 14392 5
imp 14397 89
all 14398
imp 14399 89
imp 113 14400
imp 14396 14401
all 14402
s 663
spec 130 14404 2266
spec 14403 666 14405
spec 14388 663 14406
+ 10374 657
+ 14408 1
= 14409 14178
imp 14410 89
all 14411
imp 14412 89
= 14354 14408
imp 14414 89
all 14415
imp 14416 89
+ 10727 883
= 14371 14418
imp 14419 89
all 14420
imp 14421 89
+ 14418 1
= 14423 5
imp 14424 89
all 14425
imp 14426 89
imp 14427 14386
imp 14422 14428
+ 662 312
spec 14403 14430 14405
spec 14429 666 14431
+ 10374 312
+ 14433 1
= 14434 14408
imp 14435 89
all 14436
imp 14437 89
= 14354 14433
imp 14439 89
all 14440
imp 14441 89
+ 10727 657
= 14371 14443
imp 14444 89
all 14445
imp 14446 89
+ 14443 1
= 14448 5
imp 14449 89
all 14450
imp 14451 89
imp 14452 14386
imp 14447 14453
+ 662 402
spec 14403 14455 14405
spec 14454 14430 14456
= 14404 14455
= 14353 1
imp 14459 14386
spec 115 14404 2266
spec 14460 14455 14461
= 1 14433
addS 662 117
law 14464
refl 14455
law 14466
subst 14463 14455 14404 14465 14467
mp 14458 14462 14468
mp 14442 14457 14469
+ 10374 1
= 14471 10374
imp 14472 89
all 14473
imp 14474 89
+ 10727 1
= 14476 10727
imp 14477 89
all 14478
imp 14479 89
+ 10727 5
= 14448 14481
imp 14482 89
all 14483
imp 14484 89
imp 2819 14485
imp 14480 14486
+ 14389 1
= 14488 14389
imp 14489 89
all 14490
imp 14491 89
+ 14389 17
+ 14493 1
+ 14389 5
= 14494 14495
imp 14496 89
all 14497
imp 14498 89
imp 113 14499
imp 14492 14500
all 14501
+ 12467 1
= 14503 117
imp 14504 89
all 14505
imp 14506 89
+ 12467 17
+ 14508 1
= 14509 140
imp 14510 89
all 14511
imp 14512 89
imp 113 14513
imp 14507 14514
all 14515
all 14516
spec 149 662 2266
spec 14517 662 14518
spec 14502 402 14519
spec 14487 312 14520
spec 97 662 2266
mp 14475 14521 14522
mp 661 14523 2266
mp 14438 14470 14524
mp 14417 14432 14525
+ 957 1
= 14527 14178
imp 14528 89
all 14529
imp 14530 89
= 14409 957
imp 14532 89
all 14533
imp 14534 89
= 14423 14372
imp 14536 89
all 14537
imp 14538 89
+ 14372 1
= 14540 5
imp 14541 89
all 14542
imp 14543 89
imp 14544 14427
imp 14539 14545
+ 14389 1601
+ 14547 1
= 14548 17
imp 14549 89
all 14550
imp 14551 89
= 14548 5
imp 14553 89
all 14554
imp 14555 89
imp 113 14556
imp 14552 14557
all 14558
spec 130 14430 2266
spec 14559 665 14560
spec 14546 666 14561
* 657 173
+ 14563 1
= 14564 957
imp 14565 89
all 14566
imp 14567 89
= 14409 14563
imp 14569 89
all 14570
imp 14571 89
* 883 402
= 14423 14573
imp 14574 89
all 14575
imp 14576 89
+ 14573 1
= 14578 5
imp 14579 89
all 14580
imp 14581 89
imp 14582 14427
imp 14577 14583
* 312 6
spec 14559 14585 14560
spec 14584 665 14586
= 14430 14585
= 14408 1
imp 14589 14427
spec 115 14430 2266
spec 14590 14585 14591
= 1 14563
mulS 312 5
law 14594
refl 14585
law 14596
subst 14593 14585 14430 14595 14597
mp 14588 14592 14598
mp 14572 14587 14599
= 14578 1506
imp 14601 89
all 14602
imp 14603 89
imp 3139 14604
imp 10726 14605
= 3204 1601
imp 14607 89
all 14608
imp 14609 89
* 1601 17
+ 14611 1
= 14612 1602
imp 14613 89
all 14614
imp 14615 89
imp 113 14616
imp 14610 14617
all 14618
= 3279 117
imp 14620 89
all 14621
imp 14622 89
* 2644 17
+ 14624 1
= 14625 153
imp 14626 89
all 14627
imp 14628 89
imp 113 14629
imp 14623 14630
all 14631
all 14632
spec 162 312 2266
spec 14633 312 14634
spec 14619 6 14635
spec 14606 1 14636
mp 3435 14637 10760
mp 191 14638 2266
mp 14568 14600 14639
mp 14535 14562 14640
= 666 666
spec 14529 17 2266
mp 14642 14643 14292
intro 14644
mp 14531 14641 14645
mp 14413 14526 14646
mp 14368 14407 14647
= 666 663
= 14178 1
imp 14650 14382
spec 115 666 2266
spec 14651 663 14652
= 1 14163
refl 663
law 14655
subst 14654 663 275 2266 14656
subst 14650 275 663 14657 2266
mp 14649 14653 14658
mp 14364 14648 14659
mp 14358 14359 14660
intro 14661
mp 191 14662 11012
intro 14663
dne 14664
intro 14665
intro 14666
intro 14667
gen 14668
gen 14669
gen 14670
gen 14671
gen 14672
gen 14673
mp 676 14352 14674
intro 14675
+ 5 266
= 14677 132
spec 3160 266 2266
* 5 527
+ 17 14680
= 14681 1
= 25 42
spec 15 5 2266
spec 14683 266 14684
subst 14682 267 132 14125 14685
mp 14678 14679 14686
intro 14687
mp 3162 2266 14688
intro 14689
gen 14690
mp 270 14117 14691
intro 14692
dne 14693
intro 14694
gen 14695
gen 14696
gen 14697
gen 14698
mp 656 14676 14699
intro 14700
* 6 275
s 14702
* 14703 1
* 13419 17
s 14705
= 14704 14706
imp 14707 89
all 14708
imp 14709 89
imp 9329 14710
all 14711
imp 14712 89
all 14713
imp 209 471
imp 351 14715
all 14716
* 6 611
s 14718
* 14719 1
* 12074 17
s 14721
= 14720 14722
imp 14723 89
all 14724
imp 14725 89
imp 522 14726
all 14727
imp 14728 89
all 14729
imp 14730 89
imp 14717 14731
imp 463 14732
spec 541 17 2266
spec 14733 5 14734
mp 592 14735 2266
mp 599 14736 2266
+ 13424 117
= 5 14738
imp 14739 89
all 14740
imp 14741 89
imp 14742 89
imp 13980 14743
imp 14744 89
imp 793 13081
imp 777 14746
all 14747
all 14748
imp 14749 89
imp 14745 14750
imp 14751 89
imp 14752 89
all 14753
imp 14754 89
s 14119
* 526 275
+ 14757 17
* 14756 14758
+ 275 14759
= 14760 561
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
imp 559 14765
imp 14766 89
* 13446 117
s 14768
* 13445 618
+ 14770 132
* 14769 14771
+ 618 14772
= 14773 620
imp 14774 89
all 14775
imp 14776 89
imp 14777 89
imp 617 14778
imp 14779 89
imp 627 14780
imp 610 14781
all 14782
all 14783
imp 14784 89
imp 14767 14785
imp 14786 89
s 421
* 260 132
+ 14789 5
* 14788 14790
+ 132 14791
spec 14753 14792 2266
= 25 526
imp 14794 89
all 14795
imp 14796 89
spec 3167 260 3168
= 133 526
imp 14799 89
all 14800
imp 14801 89
imp 2534 126
imp 6227 14803
spec 4598 117 4599
spec 14804 260 14805
mp 6023 14806 2266
+ 11973 1
= 14808 526
imp 14809 89
all 14810
imp 14811 89
= 133 11973
imp 14813 89
all 14814
imp 14815 89
* 51 275
= 1649 14817
imp 14818 89
all 14819
imp 14820 89
+ 14817 1
= 14822 5
imp 14823 89
all 14824
imp 14825 89
imp 14826 2534
imp 14821 14827
imp 113 4459
imp 6068 14829
all 14830
spec 130 117 2266
spec 14831 10233 14832
spec 14828 260 14833
= 117 10233
spec 2613 10233 2614
= 1 11973
spec 56 117 2266
refl 10233
law 14839
subst 14837 10233 117 14838 14840
mp 14835 14836 14841
mp 14816 14834 14842
= 318 312
imp 14844 89
all 14845
imp 14846 89
= 14822 662
imp 14848 89
all 14849
imp 14850 89
imp 2534 14851
imp 14847 14852
= 318 657
imp 14854 89
all 14855
imp 14856 89
+ 10159 1
= 14858 957
imp 14859 89
all 14860
imp 14861 89
imp 113 14862
imp 14857 14863
all 14864
= 14858 153
imp 14866 89
all 14867
imp 14868 89
imp 113 14869
imp 592 14870
all 14871
all 14872
spec 162 51 2266
spec 14873 173 14874
spec 14865 117 14875
spec 14853 117 14876
spec 346 17 2266
mp 9574 14877 14878
mp 3032 14879 3388
mp 14812 14843 14880
mp 14802 14807 14881
mp 14797 14798 14882
mp 559 2266 14883
* 1 14790
+ 14885 132
* 14886 261
+ 14887 5
= 14792 14888
spec 14762 14886 2266
s 569
* 14891 14758
+ 275 14892
* 1 14758
+ 14894 275
* 14895 527
+ 14896 17
= 14893 14897
s 13981
* 13418 611
+ 14900 5
* 14899 14901
+ 611 14902
* 1 14901
+ 14904 611
* 14905 13419
+ 14906 5
= 14903 14907
all 14908
s 14004
* 13445 17
+ 14911 5
* 14910 14912
+ 17 14913
* 1 14912
+ 14915 17
* 14916 13446
+ 14917 5
= 14914 14918
all 14919
all 14920
spec 554 260 2266
spec 14921 132 14922
spec 14909 5 14923
spec 14898 1 14924
mp 14889 14890 14925
intro 14926
mp 14764 14884 14927
intro 14928
mp 14767 2266 14929
= 14059 14772
imp 14931 89
all 14932
imp 14933 89
* 12628 1
= 14935 5
imp 14936 89
all 14937
imp 14938 89
+ 784 5
= 14940 12665
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
imp 12664 14945
imp 14946 89
imp 14939 14947
imp 12672 14948
+ 14900 117
* 14706 14950
= 174 12674
imp 14952 89
all 14953
imp 14954 89
+ 12679 17
= 817 14956
imp 14957 89
all 14958
imp 14959 89
imp 14960 89
imp 14955 14961
imp 14962 89
* 12674 1
= 14964 5
imp 14965 89
all 14966
imp 14967 89
+ 817 5
= 14969 14956
imp 14970 89
all 14971
imp 14972 89
imp 14973 89
imp 14955 14974
imp 14975 89
imp 14968 14976
imp 14963 14977
all 14978
= 174 13198
imp 14980 89
all 14981
imp 14982 89
+ 13203 17
= 1555 14984
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
imp 14983 14989
imp 14990 89
* 13198 1
= 14992 5
imp 14993 89
all 14994
imp 14995 89
+ 1555 5
= 14997 14984
imp 14998 89
all 14999
imp 15000 89
imp 15001 89
imp 14983 15002
imp 15003 89
imp 14996 15004
imp 14991 15005
all 15006
all 15007
= 1806 561
imp 15009 89
all 15010
imp 15011 89
imp 15012 89
imp 559 15013
imp 15014 89
+ 1806 5
= 15016 561
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
imp 559 15021
imp 15022 89
imp 573 15023
imp 15015 15024
all 15025
all 15026
all 15027
spec 587 611 2266
spec 15028 275 15029
spec 15008 5 15030
spec 14979 1 15031
spec 14949 14951 15032
mp 627 15033 2266
= 14059 14769
imp 15035 89
all 15036
imp 15037 89
* 883 618
s 15039
* 15040 132
s 15041
= 14935 15042
imp 15043 89
all 15044
imp 15045 89
* 15042 5
= 14935 15047
imp 15048 89
all 15049
imp 15050 89
imp 15046 15051
= 14964 17
imp 15053 89
all 15054
imp 15055 89
= 14964 69
imp 15057 89
all 15058
imp 15059 89
imp 15056 15060
all 15061
spec 371 14703 2266
spec 15062 14706 15063
spec 15052 14950 15064
* 6 618
s 15066
* 15067 1
= 15068 15042
imp 15069 89
all 15070
imp 15071 89
imp 4464 15072
spec 15073 5 2266
mp 610 15074 2266
mp 15038 15065 15075
mp 14934 15034 15076
intro 15077
intro 15078
gen 15079
gen 15080
mp 14784 14930 15081
intro 15082
mp 14787 14793 15083
intro 15084
mp 14755 2266 15085
intro 15086
gen 15087
mp 14714 14737 15088
intro 15089
dne 15090
intro 15091
intro 15092
intro 15093
gen 15094
gen 15095
gen 15096
gen 15097
mp 651 14701 15098
intro 15099
mp 559 2266 2266
intro 15101
intro 15102
mp 567 2266 15103
intro 15104
dne 15105
mp 559 2266 15106
mp 565 2266 2266
intro 15108
intro 15109
mp 567 2266 15110
intro 15111
dne 15112
+ 611 17
= 15114 14738
imp 15115 89
all 15116
imp 15117 89
= 13981 17
imp 15119 89
all 15120
+ 618 117
+ 13451 132
= 15122 15123
imp 15124 89
all 15125
imp 15126 89
* 8 13419
+ 15128 117
= 15114 15129
spec 15125 8 2266
* 18 13446
+ 15132 132
= 8547 15133
* 5 13419
+ 15135 117
= 1 618
refl 611
law 15138
subst 15137 611 15136 2266 15139
* 17 13446
+ 15141 132
+ 15142 1
= 15143 15133
* 13446 5
= 1 15145
refl 13981
law 15147
subst 15146 13981 17 2266 15148
subst 4915 17 13981 15149 5216
+ 15142 15145
= 15151 1
* 1 7642
* 5 7642
+ 276 117
+ 15154 15155
+ 5 15156
+ 4060 15157
+ 15153 15158
+ 1 15159
= 1 15133
= 15133 1
+ 15154 276
+ 5 15163
+ 4060 15164
+ 15153 15165
+ 1 15166
+ 15167 117
* 275 611
* 5 15169
* 17 15169
+ 15171 9008
+ 17 15172
+ 1186 15173
+ 15170 15174
+ 5 15175
+ 15176 132
= 15177 1
+ 15166 117
+ 1 15179
+ 15175 132
+ 5 15181
= 15182 8
= 15181 1
+ 15165 117
+ 15153 15185
+ 15174 132
+ 15170 15187
+ 15170 1
= 15188 15189
= 15187 1
+ 15164 117
+ 4060 15192
+ 15173 132
+ 1186 15194
= 15195 4036
= 15194 1
+ 15163 117
+ 5 15198
+ 15172 132
+ 17 15200
= 15201 25
+ 15172 1
+ 9008 1
+ 15171 15204
= 15203 15205
* 611 618
* 117 15207
+ 15208 5
+ 15209 1
+ 15208 8
= 15210 15211
all 15212
spec 23 15154 2266
spec 15213 276 15214
spec 15206 117 15215
refl 15199
law 15217
subst 15202 15198 15156 15216 15218
+ 15173 1
+ 17 15203
= 15220 15221
+ 117 8
= 164 15223
all 15224
spec 23 5 2266
spec 15225 15163 15226
spec 15222 117 15227
subst 15197 15199 15157 15219 15228
refl 15193
law 15230
subst 15196 15192 15157 15229 15231
+ 15174 1
+ 1186 15220
= 15233 15234
+ 4041 5
+ 15236 1
+ 4041 8
= 15237 15238
all 15239
spec 23 4060 2266
spec 15240 15164 15241
spec 15235 117 15242
subst 15191 15193 15158 15232 15243
refl 15186
law 15245
subst 15190 15185 15158 15244 15246
+ 15175 1
+ 15170 15233
= 15248 15249
* 17 15207
+ 15251 5
+ 15252 1
+ 15251 8
= 15253 15254
all 15255
spec 23 15153 2266
spec 15256 15165 15257
spec 15250 117 15258
subst 15184 15186 15159 15247 15259
refl 15180
law 15261
subst 15183 15179 15159 15260 15262
+ 15176 1
+ 5 15248
= 15264 15265
spec 23 1 2266
spec 22 15166 15267
spec 15266 117 15268
subst 15178 15180 15160 15263 15269
= 15133 2574
= 15132 1
+ 7642 275
+ 51 15273
* 13 15274
+ 5 17
+ 15169 611
+ 51 15277
* 15276 15278
= 15279 1
+ 15153 4060
+ 1 15281
+ 15282 15164
+ 15170 1186
+ 5 15284
+ 15285 15173
= 15286 1
+ 15281 15164
+ 1 15288
+ 15284 15173
+ 5 15290
= 15291 8
+ 15284 1
+ 15170 4036
= 15293 15294
spec 15256 4060 15257
spec 15295 15164 15296
refl 15289
law 15298
subst 15292 15288 15166 15297 15299
+ 15285 1
+ 5 15293
= 15301 15302
spec 22 15281 15267
spec 15303 15164 15304
subst 15287 15289 15167 15300 15305
* 1 15274
* 5 15274
+ 15307 15308
* 5 15278
* 17 15278
+ 15310 15311
= 15312 1
+ 15282 15308
+ 15285 15311
= 15315 15301
= 15311 1
* 5 15273
+ 3141 15318
* 17 15277
+ 3142 15320
= 15321 1
+ 5 15318
+ 17 15320
= 15324 25
+ 15169 1
* 17 15326
+ 15171 70
= 15327 15328
* 117 8
+ 153 360
= 15330 15331
all 15332
spec 74 5 2266
spec 15333 7642 15334
spec 15329 275 15335
refl 15323
law 15337
subst 15325 15318 15163 15336 15338
+ 1 15320
= 15321 15340
refl 15319
law 15342
subst 15341 3141 5 3153 15343
subst 15322 15323 15164 15339 15344
* 17 318
+ 3142 70
= 15346 15347
spec 15333 51 15334
spec 15348 15273 15349
subst 15317 15319 15164 15345 15350
refl 15314
law 15352
subst 15316 15308 15164 15351 15353
+ 1 15311
= 15312 15355
= 15310 1
* 1 15273
+ 52 15358
* 5 15277
+ 3141 15360
= 15361 1
+ 1 15358
+ 5 15360
= 15364 8
* 5 15326
+ 15170 59
= 15366 15367
spec 74 1 2266
spec 73 7642 15369
spec 15368 275 15370
refl 15363
law 15372
subst 15365 15358 15281 15371 15373
+ 1 15360
= 15361 15375
refl 15359
law 15377
subst 15376 52 1 5203 15378
subst 15362 15363 15282 15374 15379
* 5 318
+ 3141 59
= 15381 15382
spec 73 51 15369
spec 15383 15273 15384
subst 15357 15359 15282 15380 15385
refl 15309
law 15387
subst 15356 15307 15282 15386 15388
subst 15313 15314 15283 15354 15389
* 15276 1
+ 59 70
= 15391 15392
spec 80 1 2266
spec 79 5 15394
spec 15393 15274 15395
subst 15280 15309 15283 15390 15396
subst 15280 15283 15167 15306 15397
* 13 13419
* 15276 13446
= 15400 15391
= 13446 1
+ 15273 51
+ 15277 51
= 15404 1
+ 51 275
+ 7642 15406
+ 15169 318
+ 51 15326
= 15408 15409
+ 15207 8
+ 15207 1
+ 5 15412
= 15411 15413
all 15414
spec 34 7642 2266
spec 15415 51 15416
spec 15410 275 15417
+ 7642 2382
+ 15169 2435
= 15420 15326
+ 1 611
= 1798 15422
spec 15 275 2266
spec 15423 51 15424
refl 15419
law 15426
subst 15421 2382 15406 15425 15427
+ 15277 1
+ 15169 1798
= 15429 15430
+ 15207 5
+ 15432 1
= 15433 15411
all 15434
spec 23 7642 2266
spec 15435 275 15436
spec 15431 51 15437
subst 15405 15419 15407 15428 15438
subst 15405 15407 15274 15418 15439
s 15273
= 1 15404
+ 15273 0
s 15443
+ 15277 0
s 15445
= 15446 198
add0 15273
law 15448
refl 15444
law 15450
subst 15447 15443 15273 15449 15451
addS 15273 0
law 15453
subst 15405 15444 15441 15452 15454
refl 15403
law 15456
subst 15442 15403 15441 15455 15457
= 13446 198
= 13445 1
* 3080 275
* 15406 611
= 15462 1
+ 275 7642
spec 15423 7642 15424
+ 14817 7642
* 51 611
+ 15467 15169
+ 1 15169
= 15468 15469
spec 56 275 2266
refl 15466
law 15472
subst 15470 14817 275 15471 15473
* 15406 1
+ 55 1588
= 15475 15476
+ 51 5
* 15478 1
+ 55 59
= 15479 15480
all 15481
spec 80 51 2266
spec 15482 132 15483
spec 15477 275 15484
subst 15463 15466 15464 15474 15485
subst 15463 15464 15273 15465 15486
= 13445 8332
refl 13418
law 15489
subst 15488 312 3080 3102 15490
subst 15460 15461 15273 15487 15491
refl 13419
law 15493
subst 15459 13418 15273 15492 15494
subst 15402 15441 15403 15458 15495
subst 15402 15403 15274 15440 15496
refl 15399
law 15498
subst 15401 13419 15274 15497 15499
= 15132 13451
spec 14683 1 14684
refl 15128
law 15503
subst 15501 8 13 15502 15504
subst 15272 15399 15275 15500 15505
subst 15272 15275 15167 15398 15506
refl 15129
law 15508
subst 15271 15128 15167 15507 15509
subst 15162 15168 15160 15270 15510
subst 15161 15129 15160 15511 15509
+ 15157 15282
+ 9008 132
+ 15171 15514
+ 17 15515
+ 15516 15285
= 15517 1
+ 4060 15156
+ 15153 15519
+ 1 15520
+ 5 15521
+ 1186 15515
+ 15170 15523
+ 5 15524
+ 17 15525
= 15526 1
+ 5 15520
+ 1 15528
+ 17 15524
+ 5 15530
= 15531 8
= 15530 1
+ 5 15519
+ 15153 15534
+ 17 15523
+ 15170 15536
= 15537 15189
+ 17 4036
+ 1186 25
= 15539 15540
+ 5 118
= 15223 15542
all 15543
spec 34 5 2266
spec 15544 4060 15545
spec 15541 15156 15546
refl 15535
law 15548
subst 15538 15534 15158 15547 15549
+ 17 15189
+ 15170 25
= 15551 15552
spec 15544 15153 15545
spec 15553 15519 15554
subst 15533 15535 15159 15550 15555
refl 15529
law 15557
subst 15532 15528 15159 15556 15558
spec 15544 1 15545
spec 32 15520 15560
subst 15527 15529 15160 15559 15561
+ 15156 15282
+ 5 15563
+ 15515 15285
+ 17 15565
= 15566 25
= 15565 1
+ 4060 15155
+ 15153 15569
+ 1 15570
+ 15154 15571
+ 1186 15514
+ 15170 15573
+ 5 15574
+ 15171 15575
= 15576 1
+ 15154 15570
+ 1 15578
+ 15171 15574
+ 5 15580
= 15581 8
= 15580 1
+ 15154 15569
+ 15153 15584
+ 15171 15573
+ 15170 15586
= 15587 15189
+ 15171 4036
+ 15171 1
+ 1186 15590
= 15589 15591
+ 15208 1
+ 5 15593
= 15211 15594
all 15595
spec 34 15154 2266
spec 15596 4060 15597
spec 15592 15155 15598
refl 15585
law 15600
subst 15588 15584 15519 15599 15601
+ 15171 15189
+ 15170 15590
= 15603 15604
spec 15596 15153 15597
spec 15605 15569 15606
subst 15583 15585 15520 15602 15607
refl 15579
law 15609
subst 15582 15578 15520 15608 15610
+ 15171 8
+ 5 15590
= 15612 15613
spec 15596 1 15597
spec 15614 15570 15615
subst 15577 15579 15521 15611 15616
+ 15155 15282
+ 15154 15618
+ 15514 15285
+ 15171 15620
= 15621 15590
= 15620 1
+ 4060 117
+ 15153 15624
+ 1 15625
+ 276 15626
+ 1186 132
+ 15170 15628
+ 5 15629
+ 9008 15630
= 15631 1
+ 276 15625
+ 1 15633
+ 9008 15629
+ 5 15635
= 15636 8
= 15635 1
+ 276 15624
+ 15153 15639
+ 9008 15628
+ 15170 15641
= 15642 15189
+ 9008 4036
+ 1186 15204
= 15644 15645
+ 9206 8
+ 9206 1
+ 5 15648
= 15647 15649
all 15650
spec 34 276 2266
spec 15651 4060 15652
spec 15646 117 15653
refl 15640
law 15655
subst 15643 15639 15569 15654 15656
+ 9008 15189
+ 15170 15204
= 15658 15659
spec 15651 15153 15652
spec 15660 15624 15661
subst 15638 15640 15570 15657 15662
refl 15634
law 15664
subst 15637 15633 15570 15663 15665
+ 9008 8
+ 5 15204
= 15667 15668
spec 15651 1 15652
spec 15669 15625 15670
subst 15632 15634 15571 15666 15671
+ 117 15282
+ 276 15673
+ 132 15285
+ 9008 15675
= 15676 15204
= 15675 1
+ 117 15281
+ 1 15679
+ 132 15284
+ 5 15681
= 15682 8
= 15681 1
+ 117 4060
+ 15153 15685
+ 132 1186
+ 15170 15687
= 15688 15189
spec 2575 4060 2576
refl 15686
law 15691
subst 15689 15685 15624 15690 15692
+ 132 15189
+ 15170 133
= 15694 15695
+ 275 8
+ 5 1649
= 15697 15698
all 15699
spec 34 117 2266
spec 15700 15153 15701
spec 15696 4060 15702
subst 15684 15686 15625 15693 15703
refl 15680
law 15705
subst 15683 15679 15625 15704 15706
spec 15700 1 15701
spec 8580 15281 15708
subst 15678 15680 15626 15707 15709
refl 15674
law 15711
subst 15677 15673 15626 15710 15712
+ 15514 1
+ 9008 133
= 15714 15715
+ 9206 5
+ 15717 1
= 15718 15647
all 15719
spec 23 276 2266
spec 15720 117 15721
spec 15716 15282 15722
subst 15623 15674 15627 15713 15723
subst 15623 15627 15571 15672 15724
refl 15619
law 15726
subst 15622 15618 15571 15725 15727
+ 15515 1
+ 15171 15714
= 15729 15730
spec 15213 15155 15214
spec 15731 15282 15732
subst 15568 15619 15572 15728 15733
subst 15568 15572 15521 15617 15734
refl 15564
law 15736
subst 15567 15563 15521 15735 15737
+ 15516 1
+ 17 15729
= 15739 15740
spec 15225 15156 15226
spec 15741 15282 15742
subst 15518 15564 15522 15738 15743
subst 15518 15522 15160 15562 15744
+ 15157 13981
+ 15516 15145
= 15747 15739
= 15145 1
* 15274 1
* 15278 5
= 15751 1
* 15273 1
+ 55 15753
* 15277 5
+ 241 15755
= 15756 1
+ 1 15753
+ 5 15755
= 15759 8
= 15755 1
+ 7689 1588
* 15169 5
+ 15763 9129
= 15764 1
+ 15153 1588
+ 15170 9129
= 15767 15189
= 1849 8332
spec 66 275 2266
spec 15769 1 15770
refl 15766
law 15772
subst 15768 1588 4060 15771 15773
+ 1 9129
= 15764 15775
= 15763 1
* 132 4060
* 275 1186
= 15779 1
* 5911 275
* 276 1
* 5 1588
= 15782 15783
spec 85 132 8462
spec 15784 275 15785
* 996 275
* 7671 611
= 15788 8332
spec 7634 1 7635
refl 15787
law 15791
subst 15789 996 5911 15790 15792
= 1 15788
spec 9133 1 9134
spec 7674 275 15795
subst 15794 15787 15778 15796 15792
subst 15780 15787 15781 15793 15797
subst 15780 15781 15153 15786 15798
* 275 9129
= 15800 1588
refl 7690
law 15802
subst 15801 1588 4060 15771 15803
* 15169 1
* 275 1849
= 15805 15806
spec 9133 275 9134
spec 15807 1 15808
subst 15777 7690 15778 15804 15809
subst 15777 15778 15153 15799 15810
refl 15762
law 15812
subst 15776 7689 15153 15811 15813
subst 15765 15766 15281 15774 15814
* 15277 1
+ 15805 1849
= 15816 15817
* 15432 1
* 15207 1
+ 15820 59
= 15819 15821
all 15822
spec 80 7642 2266
spec 15823 275 15824
spec 15818 1 15825
subst 15761 15762 15281 15815 15826
refl 15758
law 15828
subst 15760 15753 15281 15827 15829
+ 1 15755
= 15756 15831
refl 15754
law 15833
subst 15832 55 1 10208 15834
subst 15757 15758 15282 15830 15835
* 15278 1
+ 55 15816
= 15837 15838
spec 15482 15273 15483
spec 15839 1 15840
subst 15752 15754 15282 15836 15841
= 15145 64
subst 15843 13419 15274 15497 15148
subst 15749 15750 15282 15842 15844
refl 15746
law 15846
subst 15748 13981 15282 15845 15847
+ 1 15145
= 15151 15849
= 15142 1
= 15142 2574
= 15141 1
= 15141 70
refl 15135
law 15855
subst 15854 13419 15274 15497 15856
subst 15853 15308 15164 15351 15857
refl 15136
law 15859
subst 15852 15135 15164 15858 15860
subst 15851 15192 15157 15229 15861
+ 15136 13981
refl 15863
law 15864
subst 15850 15136 15157 15862 15865
subst 15152 15746 15513 15848 15866
subst 15152 15513 15160 15745 15867
subst 15152 15160 15129 15512 15868
subst 15144 13981 17 15150 15869
subst 15134 15136 611 15140 15870
mp 15130 15131 15871
intro 15872
mp 15127 2266 15873
intro 15874
gen 15875
mp 15121 2266 15876
intro 15877
dne 15878
mp 15118 2266 15879
intro 15880
gen 15881
mp 564 15113 15882
intro 15883
dne 15884
mp 578 15107 15885
intro 15886
intro 15887
intro 15888
gen 15889
gen 15890
gen 15891
gen 15892
gen 15893
mp 588 15100 15894
intro 15895
+ 7628 17
* 760 15897
+ 117 15898
= 15899 1
* 1 1059
* 1 7125
* 117 117
* 17 15903
* 1 15904
+ 17 7125
+ 5 15906
+ 15905 15907
+ 15902 15908
+ 15901 15909
+ 64 15910
* 5 15897
+ 15912 117
* 15913 312
+ 15914 17
= 1 15915
= 15915 1
+ 15905 15906
+ 15902 15918
+ 15901 15919
+ 64 15920
+ 15921 5
* 5 7630
* 132 132
* 117 15924
* 5 15925
+ 117 7638
+ 15926 15927
+ 7639 15928
+ 15923 15929
+ 1359 15930
+ 15931 17
= 15932 1
+ 15920 5
+ 64 15934
+ 15930 17
+ 1359 15936
+ 1359 1
= 15937 15938
= 15936 1
+ 15919 5
+ 15901 15941
+ 15929 17
+ 15923 15943
+ 15923 1
= 15944 15945
= 15943 1
+ 15918 5
+ 15902 15948
+ 15928 17
+ 7639 15950
+ 7639 1
= 15951 15952
= 15950 1
+ 15906 5
+ 15905 15955
+ 15927 17
+ 15926 15957
+ 15926 1
= 15958 15959
= 15957 1
+ 5 7125
+ 17 15962
+ 117 25
+ 17 118
= 15964 15965
spec 8581 5 8582
spec 15966 7125 15967
+ 7125 5
+ 17 15969
+ 7638 17
+ 117 15971
= 15972 118
+ 7638 1
+ 1 7638
= 15974 15975
spec 15 7125 2266
spec 15976 5 15977
refl 15970
law 15979
subst 15973 15969 15962 15978 15980
+ 15927 1
+ 117 15974
= 15982 15983
spec 8597 7125 8598
spec 15984 5 15985
subst 15961 15970 15963 15981 15986
subst 15961 15963 15907 15968 15987
refl 15956
law 15989
subst 15960 15955 15907 15988 15990
+ 15928 1
+ 15926 15982
= 15992 15993
* 275 275
* 132 15995
* 17 15996
+ 15997 5
+ 15998 1
+ 15997 8
= 15999 16000
all 16001
spec 23 15905 2266
spec 16002 15906 16003
spec 15994 5 16004
subst 15954 15956 15908 15991 16005
refl 15949
law 16007
subst 15953 15948 15908 16006 16008
+ 15929 1
+ 7639 15992
= 16010 16011
* 17 7642
+ 16013 5
+ 16014 1
+ 16013 8
= 16015 16016
all 16017
spec 23 15902 2266
spec 16018 15918 16019
spec 16012 5 16020
subst 15947 15949 15909 16009 16021
refl 15942
law 16023
subst 15946 15941 15909 16022 16024
+ 15930 1
+ 15923 16010
= 16026 16027
* 17 891
+ 16029 5
+ 16030 1
+ 16029 8
= 16031 16032
all 16033
spec 23 15901 2266
spec 16034 15919 16035
spec 16028 5 16036
subst 15940 15942 15910 16025 16037
refl 15935
law 16039
subst 15939 15934 15910 16038 16040
+ 15931 1
+ 1359 16026
= 16042 16043
+ 15969 1
+ 7125 8
= 16045 16046
all 16047
spec 23 64 2266
spec 16048 15920 16049
spec 16044 5 16050
subst 15933 15935 15911 16041 16051
= 15915 42
= 15914 1
+ 15902 17
+ 64 16055
* 16056 2572
+ 7639 117
+ 1359 16058
* 16059 3080
= 16060 1
+ 64 15901
+ 16062 15919
+ 1359 15923
+ 16064 1
+ 1359 15945
= 16065 16066
spec 16048 15901 16049
spec 16067 15919 16068
* 64 2572
* 16055 2572
+ 16070 16071
* 1359 3080
* 16058 3080
+ 16073 16074
= 16075 1
+ 16062 16071
+ 16064 16074
= 16078 16065
= 16074 1
+ 15902 15905
+ 16081 15906
+ 7639 15926
+ 16083 1
+ 7639 15959
= 16084 16085
spec 16018 15905 16019
spec 16086 15906 16087
* 15902 2572
* 17 2572
+ 16089 16090
* 7639 3080
* 117 3080
+ 16092 16093
= 16094 1
+ 16081 16090
+ 16083 16093
= 16097 16084
= 16093 1
+ 3142 7125
* 117 51
+ 16101 7638
= 16102 15975
spec 53 17 2266
refl 16100
law 16105
subst 16103 3142 17 16104 16106
* 117 318
+ 16101 360
= 16108 16109
* 132 8
+ 3033 996
= 16111 16112
all 16113
spec 74 17 2266
spec 16114 51 16115
spec 16110 117 16116
subst 16099 16100 15906 16107 16117
refl 16096
law 16119
subst 16098 16090 15906 16118 16120
+ 1 16093
= 16094 16122
= 16092 1
* 15902 51
* 15902 117
+ 16125 16126
* 7639 51
* 7639 132
+ 16128 16129
= 16130 1
+ 15902 16126
+ 7639 16129
= 16133 15952
= 16129 1
* 7125 117
* 1 16136
* 7638 132
* 5 16138
= 16139 59
* 7638 1
* 117 996
= 16141 16142
all 8473
spec 86 17 2266
spec 16144 117 16145
spec 16143 117 16146
refl 16137
law 16148
subst 16140 16136 15904 16147 16149
* 7639 1
* 5 16141
= 16151 16152
spec 85 7125 8462
spec 16153 117 16154
subst 16135 16137 15905 16150 16155
refl 16132
law 16157
subst 16134 16126 15905 16156 16158
+ 1 16129
= 16130 16160
spec 53 15902 2266
refl 16127
law 16163
subst 16161 16125 15902 16162 16164
subst 16131 16132 16081 16159 16165
* 7639 318
+ 16128 16151
= 16167 16168
* 16013 8
* 16013 5
* 16013 1
+ 16171 16172
= 16170 16173
all 16174
spec 74 15902 2266
spec 16175 51 16176
spec 16169 117 16177
subst 16124 16127 16081 16166 16178
refl 16091
law 16180
subst 16123 16089 16081 16179 16181
subst 16095 16096 16082 16121 16182
* 16058 1
+ 16151 360
= 16184 16185
* 16014 1
+ 16172 59
= 16187 16188
all 16189
spec 80 15902 2266
spec 16190 17 16191
spec 16186 2572 16192
subst 16080 16091 16082 16183 16193
subst 16080 16082 15919 16088 16194
refl 16077
law 16196
subst 16079 16071 15919 16195 16197
+ 1 16074
= 16075 16199
= 16073 1
* 64 51
* 64 117
+ 16202 16203
* 1359 51
* 1359 132
+ 16205 16206
= 16207 1
+ 64 16203
+ 1359 16206
= 16210 15938
* 1359 1
* 5 70
= 16212 16213
spec 85 5 8462
spec 16214 117 16215
refl 16209
law 16217
subst 16211 16203 15901 16216 16218
+ 1 16206
= 16207 16220
spec 53 64 2266
refl 16204
law 16223
subst 16221 16202 64 16222 16224
subst 16208 16209 16062 16219 16225
* 1359 318
+ 16205 16212
= 16227 16228
* 7125 8
* 7125 5
* 7125 1
+ 16231 16232
= 16230 16233
all 16234
spec 74 64 2266
spec 16235 51 16236
spec 16229 117 16237
subst 16201 16204 16062 16226 16238
refl 16072
law 16240
subst 16200 16070 16062 16239 16241
subst 16076 16077 16063 16198 16242
* 16059 1
+ 16212 16184
= 16244 16245
* 15969 1
+ 16232 59
= 16247 16248
all 16249
spec 80 64 2266
spec 16250 16055 16251
spec 16246 2572 16252
subst 16061 16072 16063 16243 16253
subst 16061 16063 15921 16069 16254
* 16056 402
* 16059 312
= 16257 16244
refl 16256
law 16259
subst 16258 402 2572 2596 16260
* 1 312
= 15914 16262
= 15913 1
+ 64 15902
+ 16265 17
+ 1359 7639
+ 16267 1
+ 1359 15952
= 16268 16269
spec 16048 15902 16049
spec 16270 17 16271
= 15913 8547
= 15912 1
* 1 15962
* 5 25
+ 1359 59
= 16276 16277
spec 73 5 15369
spec 16278 7125 16279
= 15912 59
= 15897 1
= 15897 42
spec 7662 17 7663
refl 544
law 16285
subst 16283 452 7125 16284 16286
subst 16282 15969 15962 15978 16287
refl 547
law 16289
subst 16281 544 15962 16288 16290
subst 16274 16275 16265 16280 16291
refl 548
law 16293
subst 16273 547 16265 16292 16294
subst 16264 16266 16056 16272 16295
refl 549
law 16297
subst 16263 548 16056 16296 16298
subst 16054 16256 16057 16261 16299
subst 16054 16057 15921 16255 16300
refl 550
law 16302
subst 16053 549 15921 16301 16303
subst 15917 15922 15911 16052 16304
subst 15916 550 15911 16305 16303
+ 15905 15962
+ 15902 16307
+ 15901 16308
+ 64 16309
+ 17 16310
+ 17 7638
+ 15926 16312
+ 7639 16313
+ 15923 16314
+ 1359 16315
+ 117 16316
= 16317 1
+ 17 16309
+ 64 16319
+ 117 16315
+ 1359 16321
= 16322 15938
= 16321 1
+ 17 16308
+ 15901 16325
+ 117 16314
+ 15923 16327
= 16328 15945
= 16327 1
+ 17 16307
+ 15902 16331
+ 117 16313
+ 7639 16333
= 16334 15952
= 16333 1
+ 15905 15963
+ 117 16312
+ 15926 16338
= 16339 15959
refl 16337
law 16341
subst 16340 15963 15907 15968 16342
+ 117 15959
+ 15926 118
= 16344 16345
spec 8581 15905 8582
spec 16346 15962 16347
subst 16336 16337 15908 16343 16348
refl 16332
law 16350
subst 16335 16331 15908 16349 16351
+ 117 15952
+ 7639 118
= 16353 16354
spec 8581 15902 8582
spec 16355 16307 16356
subst 16330 16332 15909 16352 16357
refl 16326
law 16359
subst 16329 16325 15909 16358 16360
+ 117 15945
+ 15923 118
= 16362 16363
spec 8581 15901 8582
spec 16364 16308 16365
subst 16324 16326 15910 16361 16366
refl 16320
law 16368
subst 16323 16319 15910 16367 16369
+ 117 15938
+ 1359 118
= 16371 16372
spec 8581 64 8582
spec 16373 16309 16374
subst 16318 16320 15911 16370 16375
= 15899 118
= 15898 1
+ 1 1258
+ 51 16379
* 16380 15962
+ 5 1124
+ 51 16382
* 16383 16312
= 16384 1
+ 15901 16081
+ 64 16386
+ 15962 16387
+ 15923 16083
+ 1359 16389
+ 16312 16390
= 16391 1
+ 15905 7125
+ 15902 16393
+ 15901 16394
+ 64 16395
+ 5 16396
+ 15926 7638
+ 7639 16398
+ 15923 16399
+ 1359 16400
+ 17 16401
= 16402 1
+ 5 16395
+ 64 16404
+ 17 16400
+ 1359 16406
= 16407 15938
= 16406 1
+ 5 16394
+ 15901 16410
+ 17 16399
+ 15923 16412
= 16413 15945
= 16412 1
+ 5 16393
+ 15902 16416
+ 17 16398
+ 7639 16418
= 16419 15952
+ 17 15959
+ 15926 25
= 16421 16422
spec 15544 15905 15545
spec 16423 7125 16424
refl 16417
law 16426
subst 16420 16416 16307 16425 16427
+ 17 15952
+ 7639 25
= 16429 16430
spec 15544 15902 15545
spec 16431 16393 16432
subst 16415 16417 16308 16428 16433
refl 16411
law 16435
subst 16414 16410 16308 16434 16436
+ 17 15945
+ 15923 25
= 16438 16439
spec 15544 15901 15545
spec 16440 16394 16441
subst 16409 16411 16309 16437 16442
refl 16405
law 16444
subst 16408 16404 16309 16443 16445
+ 17 15938
+ 1359 25
= 16447 16448
spec 15544 64 15545
spec 16449 16395 16450
subst 16403 16405 16310 16446 16451
+ 7125 16387
+ 5 16453
+ 7638 16390
+ 17 16455
= 16456 25
= 16455 1
+ 7125 16386
+ 64 16459
+ 7638 16389
+ 1359 16461
= 16462 15938
= 16461 1
+ 7125 16081
+ 15901 16465
+ 7638 16083
+ 15923 16467
= 16468 15945
= 16467 1
+ 7125 15905
+ 15902 16471
+ 7638 15926
+ 7639 16473
= 16474 15952
spec 15976 15905 15977
refl 16472
law 16477
subst 16475 16471 16393 16476 16478
+ 7638 15952
+ 7639 15974
= 16480 16481
+ 7642 8
+ 7642 1
+ 5 16484
= 16483 16485
all 16486
spec 34 7125 2266
spec 16487 15902 16488
spec 16482 15905 16489
subst 16470 16472 16394 16479 16490
refl 16466
law 16492
subst 16469 16465 16394 16491 16493
+ 7638 15945
+ 15923 15974
= 16495 16496
spec 16487 15901 16488
spec 16497 16081 16498
subst 16464 16466 16395 16494 16499
refl 16460
law 16501
subst 16463 16459 16395 16500 16502
+ 7638 15938
+ 1359 15974
= 16504 16505
spec 16487 64 16488
spec 16506 16386 16507
subst 16458 16460 16396 16503 16508
refl 16454
law 16510
subst 16457 16453 16396 16509 16511
+ 16312 1
+ 17 15974
= 16513 16514
spec 15225 7125 15226
spec 16515 16387 16516
subst 16392 16454 16397 16512 16517
subst 16392 16397 16310 16452 16518
* 51 15962
* 16379 15962
+ 16520 16521
* 51 16312
* 16382 16312
+ 16523 16524
= 16525 1
+ 15962 16521
+ 16312 16524
= 16528 16513
= 16524 1
+ 15901 15905
+ 16265 16531
+ 15923 15926
+ 16267 16533
= 16534 1
+ 15902 16531
+ 64 16536
+ 7639 16533
+ 1359 16538
= 16539 15938
+ 7639 15945
+ 15923 15952
= 16541 16542
+ 16013 1
+ 5 16544
= 16016 16545
all 16546
spec 34 15902 2266
spec 16547 15901 16548
spec 16543 15905 16549
refl 16537
law 16551
subst 16540 16536 16386 16550 16552
spec 16270 16531 16271
subst 16535 16537 16387 16553 16554
* 1258 15962
+ 16275 16556
* 5 16312
* 1124 16312
+ 16558 16559
= 16560 1
+ 16265 16556
+ 16267 16559
= 16563 16268
= 16559 1
* 1258 5
* 1258 7125
+ 16566 16567
* 1124 17
* 1124 7638
+ 16569 16570
= 16571 1
+ 15901 16567
+ 15923 16570
= 16574 15945
= 16570 1
* 117 7125
* 1 16577
* 132 7638
* 5 16579
= 16580 59
= 16579 1
* 452 117
* 7628 132
= 16584 5911
refl 16583
law 16586
subst 16585 452 7125 16284 16587
= 1 16584
* 7628 1
* 132 360
= 16590 16591
spec 7675 17 7676
spec 16592 117 16593
subst 16589 16583 16577 16594 16587
subst 16582 16583 16136 16588 16595
subst 16582 16136 15904 16147 16596
refl 16578
law 16598
subst 16581 16577 15904 16597 16599
spec 8461 7125 8463
subst 16576 16578 15905 16600 16601
refl 16573
law 16603
subst 16575 16567 15905 16602 16604
+ 1 16570
= 16571 16606
= 16569 1
* 1 153
* 5 151
= 16610 59
refl 16609
law 16612
subst 16611 153 1059 7664 16613
spec 8461 5 8463
subst 16608 16609 15901 16614 16615
refl 16568
law 16617
subst 16607 16566 15901 16616 16618
subst 16572 16573 16531 16605 16619
* 1124 25
+ 16569 8459
= 16621 16622
* 7646 8
* 7646 5
* 7646 1
+ 16625 16626
= 16624 16627
all 16628
spec 74 1258 2266
spec 16629 5 16630
spec 16623 7125 16631
subst 16565 16568 16531 16620 16632
refl 16562
law 16634
subst 16564 16556 16531 16633 16635
+ 1 16559
= 16560 16637
refl 16557
law 16639
subst 16638 16275 16265 16280 16640
subst 16561 16562 16532 16636 16641
* 16382 1
+ 59 8459
= 16643 16644
spec 79 1258 15394
spec 16645 15962 16646
subst 16530 16557 16532 16642 16647
subst 16530 16532 16387 16555 16648
refl 16527
law 16650
subst 16529 16521 16387 16649 16651
+ 1 16524
= 16525 16653
= 16523 1
* 51 7125
+ 241 16656
* 51 7638
+ 10159 16658
= 16659 1
+ 5 16656
+ 17 16658
= 16662 25
spec 56 7125 2266
refl 16661
law 16665
subst 16663 16656 7125 16664 16666
+ 1 16658
= 16659 16668
refl 16657
law 16670
subst 16669 241 5 11069 16671
subst 16660 16661 15962 16667 16672
* 51 25
+ 10159 55
= 16674 16675
* 51 8
+ 241 55
= 16677 16678
all 16679
spec 74 51 2266
spec 16680 5 16681
spec 16676 7125 16682
subst 16655 16657 15962 16673 16683
refl 16522
law 16685
subst 16654 16520 15962 16684 16686
subst 16526 16527 16388 16652 16687
* 16383 1
+ 55 16643
= 16689 16690
spec 15482 16379 15483
spec 16691 15962 16692
subst 16385 16522 16388 16688 16693
subst 16385 16388 16310 16519 16694
* 16380 544
* 16383 15897
= 16697 16689
refl 16696
law 16699
subst 16698 544 15962 16288 16700
* 1 15897
= 15898 16702
= 760 1
+ 16379 51
+ 16382 51
= 16706 1
+ 51 1258
+ 1 16708
+ 5 318
+ 51 8
= 16710 16711
spec 34 1 2266
spec 33 51 16713
spec 16712 1258 16714
+ 1258 51
+ 1 16716
+ 1124 51
+ 5 16718
= 16719 8
+ 1 1124
= 9717 16721
spec 15 1258 2266
spec 16722 51 16723
refl 16717
law 16725
subst 16720 16716 16708 16724 16726
+ 16382 1
+ 5 9717
= 16728 16729
spec 22 1258 15267
spec 16730 51 16731
subst 16707 16717 16709 16727 16732
subst 16707 16709 16380 16715 16733
s 16379
= 1 16706
+ 16379 0
s 16737
+ 16382 0
s 16739
= 16740 198
add0 16379
law 16742
refl 16738
law 16744
subst 16741 16737 16379 16743 16745
addS 16379 0
law 16747
subst 16707 16738 16735 16746 16748
refl 16705
law 16750
subst 16736 16705 16735 16749 16751
= 760 198
= 662 1
* 2572 1
* 3080 5
= 16756 1
+ 55 360
+ 241 3033
= 16759 1
+ 1 360
+ 5 3033
= 16762 8
refl 16761
law 16764
subst 16763 360 1258 8466 16765
+ 1 3033
= 16759 16767
refl 16758
law 16769
subst 16768 55 1 10208 16770
subst 16760 16761 16379 16766 16771
* 3080 1
+ 55 996
= 16773 16774
spec 15482 117 15483
spec 16775 1 16776
subst 16757 16758 16379 16772 16777
= 662 64
refl 407
law 16780
subst 16779 402 2572 2596 16781
subst 16754 16755 16379 16778 16782
refl 543
law 16784
subst 16753 407 16379 16783 16785
subst 16704 16735 16705 16752 16786
subst 16704 16705 16380 16734 16787
refl 545
law 16789
subst 16703 543 16380 16788 16790
subst 16378 16696 16381 16701 16791
subst 16378 16381 16310 16695 16792
refl 546
law 16794
subst 16377 545 16310 16793 16795
subst 15900 16311 15911 16376 16796
subst 15900 15911 550 16306 16797
gen 16798
gen 16799
gen 16800
gen 16801
mp 555 15896 16802
intro 16803
imp 522 14710
all 16805
imp 16806 89
all 16807
imp 16808 89
imp 209 16809
all 16810
spec 16810 1 2266
mp 97 16812 10148
intro 16813
imp 406 14710
all 16815
imp 16816 89
all 16817
imp 16818 89
imp 339 16819
imp 16810 16820
all 16821
imp 11148 533
all 16823
imp 16824 89
all 16825
imp 16826 89
imp 102 16827
ind 16810
* 6 117
s 16830
* 16831 1
* 261 0
s 16833
= 16832 16834
imp 16835 89
all 16836
imp 16837 89
imp 11148 16838
all 16839
spec 16825 0 2266
mp 16840 16841 11163
intro 16842
intro 16843
mp 16828 16829 16844
spec 13940 5 13941
mp 107 16846 13943
mp 339 16847 2266
mp 209 2266 16848
= 7 312
imp 16850 89
all 16851
imp 16852 89
* 13446 17
s 16854
= 14720 16855
imp 16856 89
all 16857
imp 16858 89
imp 16853 16859
all 16860
imp 16861 89
all 16862
imp 16863 89
* 483 5
= 16865 14899
imp 16866 89
all 16867
imp 16868 89
imp 16869 89
all 16870
* 613 5
= 16872 14910
imp 16873 89
all 16874
imp 16875 89
imp 16876 89
all 16877
imp 16878 89
imp 9329 16879
imp 3032 16880
imp 13444 16881
imp 2027 16882
imp 2410 6045
imp 351 16884
all 16885
* 779 5
s 14935
= 16887 16888
imp 16889 89
all 16890
imp 16891 89
imp 16892 89
all 16893
imp 16894 89
imp 339 16895
imp 3162 16896
imp 16886 16897
imp 3197 16898
all 16899
imp 467 6062
imp 351 16901
all 16902
* 812 5
* 12748 1
s 16905
= 16904 16906
imp 16907 89
all 16908
imp 16909 89
imp 16910 89
all 16911
imp 16912 89
imp 339 16913
imp 478 16914
imp 16903 16915
imp 3237 16916
all 16917
all 16918
spec 499 117 2266
spec 16919 17 16920
spec 16900 17 16921
spec 16883 5 16922
mp 463 16923 2266
mp 474 16924 2266
spec 97 17 2266
mp 3022 16925 16926
mp 834 16927 2266
= 7 657
imp 16929 89
all 16930
imp 16931 89
* 15040 17
s 16933
= 15068 16934
imp 16935 89
all 16936
imp 16937 89
imp 16932 16938
all 16939
imp 16940 89
all 16941
imp 16942 89
= 7 883
imp 16944 89
all 16945
imp 16946 89
* 13690 1
* 13721 17
s 16949
= 16948 16950
imp 16951 89
all 16952
imp 16953 89
imp 16947 16954
all 16955
imp 16956 89
all 16957
imp 16958 89
* 132 16934
+ 16960 17
* 15040 16961
s 16962
= 15068 16963
imp 16964 89
all 16965
imp 16966 89
imp 16932 16967
all 16968
* 17 14899
+ 16970 1
spec 16957 16971 2266
* 812 1
= 16973 5
imp 16974 89
all 16975
imp 16976 89
s 15145
* 14769 16978
* 117 16978
+ 16980 5
* 13446 16981
s 16982
= 1 16963
* 15040 1
s 16985
* 132 16986
+ 16987 1
* 15040 16988
s 16989
* 15042 16986
= 16990 16991
* 13721 1
s 16993
* 5 16994
+ 16995 1
* 13721 16996
s 16997
* 13721 5
s 16999
* 17000 16994
= 16998 17001
all 17002
spec 510 13446 2266
spec 17003 117 17004
spec 16992 5 17005
refl 16983
law 17007
subst 16984 16983 16979 17006 17008
imp 4995 89
* 15042 16934
= 15068 17011
imp 17012 89
all 17013
imp 17014 89
* 13721 275
s 17016
= 16973 17017
imp 17018 89
all 17019
imp 17020 89
* 17017 5
= 16973 17022
imp 17023 89
all 17024
imp 17025 89
imp 17021 17026
= 14992 17
imp 17028 89
all 17029
imp 17030 89
= 14992 69
imp 17032 89
all 17033
imp 17034 89
imp 17031 17035
all 17036
* 198 611
s 17038
spec 371 17039 2266
spec 17037 14769 17040
spec 17027 16978 17041
= 16948 17017
imp 17043 89
all 17044
imp 17045 89
imp 4464 17046
spec 17047 1 2266
spec 215 1 2266
spec 214 132 17049
spec 237 1 2266
spec 236 132 17051
mp 16932 17052 2266
mp 2040 17050 17053
mp 17010 17054 2266
mp 11299 17048 17055
mp 15072 17042 17056
mp 17015 2266 17057
intro 17058
* 13721 117
s 17060
* 17017 17061
= 16948 17062
imp 17063 89
all 17064
imp 17065 89
subst 2326 1 132 2266 3146
* 883 784
s 17068
* 17069 1
= 17070 5
imp 17071 89
all 17072
imp 17073 89
* 16978 14769
= 1 17011
* 15042 1
* 1 15042
= 17077 17078
spec 66 14769 2266
spec 17079 16978 17080
refl 16979
law 17082
subst 17076 16979 17075 17081 17083
* 12718 1
= 17085 16934
imp 17086 89
all 17087
imp 17088 89
= 17070 17061
imp 17090 89
all 17091
imp 17092 89
* 17061 5
= 17070 17094
imp 17095 89
all 17096
imp 17097 89
imp 17093 17098
* 1601 817
s 17100
* 17101 1
= 17102 17
imp 17103 89
all 17104
imp 17105 89
= 17102 69
imp 17107 89
all 17108
imp 17109 89
imp 17106 17110
all 17111
spec 371 12689 2266
spec 17112 16978 17113
spec 17099 14769 17114
* 12689 17
= 17116 16978
spec 17087 17 2266
mp 17117 17118 2266
intro 17119
mp 17089 17115 17120
subst 17074 17075 16979 17084 17121
subst 17066 132 1 17067 17122
mp 17015 2266 17123
intro 17124
mp 17010 17059 17125
intro 17126
dne 17127
subst 16977 16979 16983 17009 17128
intro 17129
gen 17130
mp 16969 16972 17131
intro 17132
mp 16959 2266 17133
intro 17134
gen 17135
mp 16868 2266 17136
intro 17137
dne 17138
mp 16943 2266 17139
intro 17140
gen 17141
mp 16871 16928 17142
intro 17143
dne 17144
mp 16864 2266 17145
intro 17146
gen 17147
mp 16808 16849 17148
intro 17149
dne 17150
intro 17151
intro 17152
gen 17153
mp 16822 16845 17154
mp 16811 16814 17155
intro 17156
intro 17157
gen 17158
gen 17159
mp 542 16804 17160
intro 17161
s 153
* 17 17163
+ 17164 5
* 117 17165
s 17166
= 17167 1
* 17 17
* 5 17169
* 1 17170
+ 1684 1359
+ 17171 17172
+ 51 17173
s 452
* 17175 17163
= 1 17176
= 17176 1
+ 51 1359
+ 51 1684
* 17179 17180
+ 51 7125
+ 51 1059
* 17182 17183
= 17184 1
+ 17171 1359
+ 17180 17186
* 5 15904
+ 17188 7125
+ 17183 17189
= 17190 1
+ 1684 17186
+ 51 17192
+ 1059 17189
+ 51 17194
= 17195 318
+ 17188 1
+ 1059 17197
+ 1059 1
+ 17188 17199
= 17198 17200
+ 7630 8
+ 7630 1
+ 5 17203
= 17202 17204
all 17205
spec 34 1684 2266
spec 17206 17171 17207
spec 17201 1359 17208
refl 17193
law 17210
subst 17196 17192 17173 17209 17211
+ 17183 1
+ 51 17199
= 17213 17214
+ 15478 1
= 17216 16711
all 17217
spec 23 51 2266
spec 17218 1684 17219
spec 17215 17186 17220
subst 17191 17193 17174 17212 17221
* 51 17180
* 1359 17180
+ 17223 17224
* 51 17183
* 7125 17183
+ 17226 17227
= 17228 1
+ 17180 17224
+ 17183 17227
= 17231 17213
= 17227 1
+ 1359 17171
+ 7125 1
+ 1 7125
= 17235 17236
spec 15 1359 2266
spec 17237 17171 17238
* 1359 1684
+ 16205 17240
* 7125 51
* 7125 1059
+ 17242 17243
= 17244 1
+ 1359 17240
+ 7125 17243
= 17247 17235
= 17243 1
* 1 17169
* 5 17250
* 5 15903
* 17 17252
= 17253 1
* 64 17169
spec 16214 17169 16215
* 59 17169
* 69 15903
* 1 15903
= 17258 17259
spec 66 5 2266
spec 10282 1 17261
refl 17257
law 17263
subst 17260 59 64 17262 17264
= 1 17258
spec 7656 1 7657
spec 84 17169 17267
subst 17266 17257 17251 17268 17264
subst 17254 17257 17255 17265 17269
subst 17254 17255 17171 17256 17270
* 17 1684
* 5 17272
* 117 1059
* 17 17274
= 17275 70
= 17274 1
* 1684 17
* 1059 1
* 5 360
= 17279 17280
spec 85 17 8462
spec 17281 17 17282
* 70 17
* 153 117
= 17285 1258
refl 17284
law 17287
subst 17286 70 1684 10286 17288
= 1 17285
spec 16144 1 16145
spec 7655 17 17291
subst 17290 17284 17272 17292 17288
subst 17277 17284 17278 17289 17293
subst 17277 17278 17250 17283 17294
refl 17273
law 17296
subst 17276 17272 17250 17295 17297
* 17 360
= 16232 17299
spec 7656 17 7657
spec 17300 1684 17301
subst 17249 17273 17251 17298 17302
subst 17249 17251 17171 17271 17303
refl 17246
law 17305
subst 17248 17240 17171 17304 17306
+ 1 17243
= 17244 17308
spec 53 1359 2266
refl 17241
law 17311
subst 17309 16205 1359 17310 17312
subst 17245 17246 17234 17307 17313
* 7125 318
+ 17242 16232
= 17315 17316
* 7638 8
+ 7641 16141
= 17318 17319
all 17320
spec 74 1359 2266
spec 17321 51 17322
spec 17317 1684 17323
subst 17233 17241 17234 17314 17324
subst 17233 17234 17186 17239 17325
refl 17230
law 17327
subst 17232 17224 17186 17326 17328
+ 1 17227
= 17228 17330
= 17226 1
* 51 51
* 51 1684
+ 17333 17334
* 51 1059
+ 17333 17336
= 17337 1
+ 51 17334
+ 51 17336
= 17340 318
spec 56 1684 2266
refl 17339
law 17343
subst 17341 17334 1684 17342 17344
+ 1 17336
= 17337 17346
spec 56 51 2266
refl 17335
law 17349
subst 17347 17333 51 17348 17350
subst 17338 17339 17180 17345 17351
* 51 318
+ 17333 55
= 17353 17354
spec 16680 51 16681
spec 17355 1684 17356
subst 17332 17335 17180 17352 17357
refl 17225
law 17359
subst 17331 17223 17180 17358 17360
subst 17229 17230 17187 17329 17361
* 17182 1
+ 55 16232
= 17363 17364
spec 15482 1359 15483
spec 17365 17180 17366
subst 17185 17225 17187 17362 17367
subst 17185 17187 17174 17222 17368
* 17179 501
* 17182 17163
= 17371 17363
= 17163 1
+ 1684 51
+ 1 1059
= 17199 17375
spec 15 1684 2266
spec 17376 51 17377
s 1684
+ 1059 51
= 1 17380
= 17380 1
+ 1684 0
s 17383
+ 1059 0
s 17385
= 17386 198
add0 1684
law 17388
refl 17384
law 17390
subst 17387 17383 1684 17389 17391
addS 1684 0
law 17393
subst 17382 17384 17379 17392 17394
refl 17374
law 17396
subst 17381 17374 17379 17395 17397
= 17163 198
refl 501
law 17400
subst 17399 70 1684 10286 17401
subst 17373 17379 17374 17398 17402
subst 17373 17374 17180 17378 17403
refl 17370
law 17405
subst 17372 501 17180 17404 17406
* 1 17163
= 17176 17408
= 17175 1
+ 1359 51
spec 17237 51 17238
s 1359
+ 7125 51
= 1 17414
= 17414 1
+ 1359 0
s 17417
+ 7125 0
s 17419
= 17420 198
add0 1359
law 17422
refl 17418
law 17424
subst 17421 17417 1359 17423 17425
addS 1359 0
law 17427
subst 17416 17418 17413 17426 17428
refl 17411
law 17430
subst 17415 17411 17413 17429 17431
= 17175 198
spec 10284 5 10285
refl 506
law 17435
subst 17433 69 1359 17434 17436
subst 17410 17413 17411 17432 17437
subst 17410 17411 17179 17412 17438
refl 507
law 17440
subst 17409 506 17179 17439 17441
subst 17178 17370 17181 17407 17442
subst 17178 17181 17174 17369 17443
subst 17177 507 17174 17444 17441
+ 17173 51
+ 1059 7125
+ 17188 17447
+ 17448 51
= 17449 1
+ 51 17172
+ 17171 17451
+ 17188 318
+ 51 17197
= 17453 17454
* 17 15925
+ 17456 8
+ 17456 1
+ 5 17458
= 17457 17459
all 17460
spec 34 17171 2266
spec 17461 51 17462
spec 17455 17172 17463
+ 17172 51
+ 17171 17465
+ 17447 51
+ 17188 17467
= 17468 17197
= 17467 1
+ 1684 17179
+ 1059 318
= 17472 17214
spec 17206 51 17207
spec 17473 1359 17474
+ 1684 17411
+ 1059 17414
= 17477 17199
refl 17476
law 17479
subst 17478 17411 17179 17412 17480
+ 17447 1
+ 1059 17235
= 17482 17483
+ 7630 5
+ 17485 1
= 17486 17202
all 17487
spec 23 1684 2266
spec 17488 1359 17489
spec 17484 51 17490
subst 17470 17476 17471 17481 17491
subst 17470 17471 17451 17475 17492
refl 17466
law 17494
subst 17469 17465 17451 17493 17495
+ 17448 1
+ 17188 17482
= 17497 17498
+ 17456 5
+ 17500 1
= 17501 17457
all 17502
spec 23 17171 2266
spec 17503 17172 17504
spec 17499 51 17505
subst 17450 17466 17452 17496 17506
subst 17450 17452 17174 17464 17507
s 17173
= 1 17449
+ 17173 0
s 17511
+ 17448 0
s 17513
= 17514 198
add0 17173
law 17516
refl 17512
law 17518
subst 17515 17511 17173 17517 17519
addS 17173 0
law 17521
subst 17450 17512 17509 17520 17522
refl 17446
law 17524
subst 17510 17446 17509 17523 17525
= 17167 198
= 17166 1
* 1 1359
+ 17529 5
+ 1 17530
* 17 17531
* 5 7125
+ 17533 17
+ 5 17534
* 117 17535
= 17536 1
* 17 17530
+ 70 17538
* 117 17534
+ 153 17540
= 17541 1
+ 1684 17538
+ 1059 17540
= 17544 17199
= 17540 1
* 17 17529
+ 17547 69
* 117 17533
+ 17549 452
= 17550 1
+ 17171 69
+ 17188 452
= 17553 17197
refl 17552
law 17555
subst 17554 69 1359 17434 17556
+ 1 452
= 17550 17558
= 17549 1
* 17 1359
* 1 17561
* 5 16577
= 17563 59
= 16577 1
* 1359 17
spec 17300 17 17301
* 69 17
= 16583 1258
refl 17568
law 17570
subst 17569 69 1359 17434 17571
= 1 16583
* 117 70
= 1541 17574
spec 16144 5 16145
spec 17575 17 17576
subst 17573 17568 17561 17577 17571
subst 17565 17568 17566 17572 17578
subst 17565 17566 17170 17567 17579
refl 17562
law 17581
subst 17564 17561 17170 17580 17582
* 1684 1359
spec 17281 1359 17282
* 70 1359
* 153 7125
= 17587 15902
refl 17586
law 17589
subst 17588 70 1684 10286 17590
= 1 17587
spec 7655 1359 17291
subst 17592 17586 17547 17593 17590
subst 17560 17586 17584 17591 17594
subst 17560 17584 17562 17585 17595
subst 17560 17562 17171 17583 17596
refl 17548
law 17598
subst 17559 17547 17171 17597 17599
subst 17551 17552 17186 17557 17600
+ 17533 1
* 117 17602
+ 17549 360
= 17603 17604
spec 16114 17529 16115
spec 17605 5 17606
subst 17546 17548 17186 17601 17607
refl 17543
law 17609
subst 17545 17538 17186 17608 17610
+ 1 17540
= 17541 17612
refl 17539
law 17614
subst 17613 70 1684 10286 17615
subst 17542 17543 17192 17611 17616
spec 16114 1 16115
spec 15332 17530 17618
subst 17537 17539 17192 17617 17619
subst 17537 17192 17173 17209 17620
= 17166 360
= 17165 1
+ 17530 1
+ 17534 5
= 17625 1
+ 17529 13
+ 17533 8
+ 5 17602
= 17628 17629
* 17 7638
+ 17631 8
+ 17631 1
+ 5 17633
= 17632 17634
all 17635
spec 34 17529 2266
spec 17636 1 17637
spec 17630 5 17638
+ 17529 8
+ 17533 18
= 17641 17602
refl 17640
law 17643
subst 17642 8 13 15502 17644
+ 17534 1
+ 17533 25
= 17646 17647
+ 17631 5
+ 17649 1
= 17650 17632
all 17651
spec 23 17529 2266
spec 17652 5 17653
spec 17648 1 17654
subst 17626 17640 17627 17645 17655
subst 17626 17627 17531 17639 17656
= 17165 13
= 17164 1
* 5 17180
* 17 17183
= 17661 1
+ 5 17529
spec 14683 17529 14684
* 5 1684
+ 3141 17665
* 17 1059
+ 3142 17667
= 17668 1
+ 5 17665
+ 17 17667
= 17671 25
= 17667 1
* 64 17
spec 16214 17 16215
* 59 17
* 69 117
= 17677 1258
refl 17676
law 17679
subst 17678 59 64 17262 17680
= 1 17677
spec 84 17 17267
subst 17682 17676 17665 17683 17680
subst 17673 17676 17674 17681 17684
subst 17673 17674 17529 17675 17685
refl 17670
law 17687
subst 17672 17665 17529 17686 17688
+ 1 17667
= 17668 17690
refl 17666
law 17692
subst 17691 3141 5 3153 17693
subst 17669 17670 17663 17689 17694
spec 15348 1684 15349
subst 17662 17666 17663 17695 17696
subst 17662 17663 17530 17664 17697
= 17164 70
refl 502
law 17700
subst 17699 501 17180 17404 17701
subst 17659 17660 17530 17698 17702
refl 503
law 17704
subst 17658 502 17530 17703 17705
subst 17623 17624 17531 17657 17706
refl 504
law 17708
subst 17622 503 17531 17707 17709
subst 17528 17532 17173 17621 17710
refl 505
law 17712
subst 17527 504 17173 17711 17713
subst 17168 17509 17446 17526 17714
subst 17168 17446 17174 17508 17715
subst 17168 17174 507 17445 17716
gen 17717
gen 17718
gen 17719
mp 511 17162 17720
intro 17721
* 12074 5
* 12689 1
s 17724
= 17723 17725
imp 17726 89
all 17727
imp 17728 89
imp 17729 89
all 17730
imp 17731 89
= 58 275
imp 17733 89
all 17734
spec 13443 198 2266
spec 346 1 2266
mp 346 17736 17737
imp 729 191
imp 13309 17739
spec 10174 17 10176
spec 17740 117 17741
+ 198 5
= 17743 17
spec 520 5 2266
+ 6 17
= 17746 1
+ 51 13
+ 173 5
= 1 17749
= 17749 1
+ 8523 5
= 17752 1
+ 51 18
= 17754 318
refl 16711
law 17756
subst 17755 8 13 15502 17757
+ 8523 1
+ 51 25
= 17759 17760
spec 17218 5 17219
spec 17761 1 17762
subst 17753 16711 17748 17758 17763
= 17749 13
= 173 1
spec 14683 51 14684
= 1 2216
= 2216 1
= 8553 198
add0 5
law 17771
refl 10194
law 17773
subst 17770 10193 5 17772 17774
addS 5 0
law 17776
subst 17769 10194 6 17775 17777
refl 10188
law 17779
subst 17768 10188 6 17778 17780
subst 17766 10188 15478 17767 17781
refl 7
law 17783
subst 17765 6 15478 17782 17784
subst 17751 17216 17748 17764 17785
subst 17750 7 17748 17786 17784
+ 318 5
spec 17218 1 17219
spec 17217 5 17789
= 17746 42
refl 17743
law 17792
subst 17791 198 318 10215 17793
subst 17747 17788 17748 17790 17794
subst 17747 17748 7 17787 17795
subst 17747 7 17 2266 17796
mp 17744 17745 17797
intro 17798
mp 522 17742 17799
mp 3616 17800 2266
mp 9329 17738 17801
* 13580 5
s 17085
= 17803 17804
imp 17805 89
all 17806
imp 17807 89
imp 17808 89
all 17809
imp 17810 89
* 12074 1
* 12073 12073
* 12073 17813
s 17814
= 17812 17815
imp 17816 89
all 17817
= 318 12073
imp 17819 89
all 17820
imp 17821 89
spec 450 479 2266
= 318 662
imp 17824 89
all 17825
imp 17826 89
imp 351 17827
imp 14847 17828
spec 358 173 2266
spec 17829 275 17830
mp 9574 17831 14878
mp 3197 17832 2266
mp 17822 17823 17833
* 657 784
s 17835
* 17836 5
s 17070
= 17837 17838
imp 17839 89
all 17840
imp 17841 89
imp 17842 89
all 17843
imp 17844 89
* 312 17
* 312 13579
* 17846 17847
+ 17848 5
* 13580 17849
= 17850 17804
imp 17851 89
all 17852
imp 17853 89
* 402 12073
* 4510 17855
+ 17856 1
spec 17843 17857 2266
* 12074 17857
* 12689 17856
s 17860
= 17859 17861
spec 17852 17856 2266
= 17850 1
* 12074 17856
+ 17865 17812
* 13580 17848
+ 17867 17803
= 17868 1
+ 17865 17815
* 13579 13579
* 13579 17871
s 17872
+ 17867 17873
= 17874 1
* 612 17856
s 17876
+ 17865 17877
* 12627 17848
s 17879
+ 17867 17880
= 17881 1
+ 12074 612
* 17883 17856
s 17884
+ 13580 12627
* 17886 17848
s 17887
* 1 17848
s 17889
= 17888 17890
= 1 12718
= 12718 1
+ 402 173
* 17894 611
s 17895
+ 312 402
* 17897 618
s 17898
= 17899 1
+ 12073 612
s 17901
= 1 17886
+ 13580 1
+ 13579 1
s 17905
= 17904 17906
spec 11 12073 2266
spec 17907 612 17908
refl 17883
law 17910
subst 17903 17883 17902 17909 17911
= 17899 198
* 17897 1
+ 665 407
= 17914 17915
+ 657 5
* 17917 1
+ 14166 59
= 17918 17919
all 17920
spec 80 402 2266
spec 17921 173 17922
spec 17916 611 17923
refl 17896
law 17925
subst 17913 17895 17901 17924 17926
subst 17900 17902 17883 17912 17927
s 8355
= 12718 17929
+ 402 17
s 17931
= 1 17897
addS 402 17
law 17934
refl 17894
law 17936
subst 17933 17894 17932 17935 17937
= 657 198
+ 312 117
= 1 17940
refl 17931
law 17942
subst 17941 17931 132 2266 17943
refl 312
law 17945
subst 17939 132 17931 17944 17946
subst 3079 17932 17894 17938 17947
refl 12689
law 17949
subst 17930 312 17894 17948 17950
subst 17893 17896 17883 17928 17951
subst 17892 12689 17883 17952 17950
refl 17885
law 17954
subst 17891 17883 12689 17953 17955
+ 17865 17876
s 17957
+ 17867 17879
s 17959
= 17960 198
= 1 17887
* 17886 1
* 13580 1
* 12627 1
+ 17964 17965
= 17963 17966
+ 17836 5
* 17968 1
* 17836 1
+ 17970 59
= 17969 17971
all 17972
spec 80 12074 2266
spec 17973 612 17974
spec 17967 17856 17975
refl 17884
law 17977
subst 17962 17884 17957 17976 17978
refl 17958
law 17980
subst 17961 17957 17884 17979 17981
addS 17865 17876
law 17983
subst 17882 17958 17885 17982 17984
subst 17882 17885 17861 17956 17985
+ 17867 198
= 17874 17987
= 1 17879
= 17879 1
* 173 4510
* 611 17855
* 17991 17992
* 618 17847
* 1 17994
= 17995 17872
* 402 17846
= 1 17997
= 17997 1
* 173 5
* 402 18000
* 402 17
* 312 18002
= 18003 665
refl 18001
law 18005
subst 18004 18000 611 2266 18006
+ 17533 1059
+ 1359 18008
+ 5 18009
= 1 18003
= 18003 1
+ 5 1359
* 2572 18013
* 3080 15906
= 18015 1
+ 18013 18008
+ 15906 1
+ 17 17235
= 18018 18019
spec 15225 1359 15226
spec 18020 18008 18021
* 51 18013
* 117 18013
+ 18023 18024
* 51 15906
* 132 15906
+ 18026 18027
= 18028 1
+ 18013 18024
+ 15906 18027
= 18031 18018
= 18027 1
+ 1059 17533
+ 1 7630
= 17203 18035
spec 15 1059 2266
spec 18036 17533 18037
* 117 1359
+ 153 18039
* 132 7125
+ 151 18041
= 18042 1
+ 1059 18039
+ 7630 18041
= 18045 17203
= 18041 1
* 5 452
* 17 7628
= 18049 70
refl 18048
law 18051
subst 18050 452 7125 16284 18052
* 1059 17
spec 7652 17 7658
* 153 17
* 151 117
= 18057 1258
refl 18056
law 18059
subst 18058 153 1059 7664 18060
= 1 18057
spec 7670 17 7677
subst 18062 18056 18039 18063 18060
subst 18047 18056 18054 18061 18064
subst 18047 18054 18048 18055 18065
subst 18047 18048 17533 18053 18066
refl 18044
law 18068
subst 18046 18039 17533 18067 18069
+ 1 18041
= 18042 18071
refl 18040
law 18073
subst 18072 153 1059 7664 18074
subst 18043 18044 18034 18070 18075
* 132 25
+ 151 996
= 18077 18078
* 275 8
+ 7671 1588
= 18080 18081
all 18082
spec 74 117 2266
spec 18083 5 18084
spec 18079 1359 18085
subst 18033 18040 18034 18076 18086
subst 18033 18034 18008 18038 18087
refl 18030
law 18089
subst 18032 18024 18008 18088 18090
+ 1 18027
= 18028 18092
= 18026 1
* 51 1359
+ 241 18095
+ 10159 16656
= 18097 1
+ 5 18095
+ 17 16656
= 18100 25
spec 56 1359 2266
refl 18099
law 18103
subst 18101 18095 1359 18102 18104
+ 1 16656
= 18097 18106
refl 18096
law 18108
subst 18107 241 5 11069 18109
subst 18098 18099 18013 18105 18110
spec 16676 1359 16682
subst 18094 18096 18013 18111 18112
refl 18025
law 18114
subst 18093 18023 18013 18113 18115
subst 18029 18030 18017 18091 18116
spec 16775 18013 16776
subst 18016 18025 18017 18117 18118
subst 18016 18017 18010 18022 18119
* 2572 18000
* 3080 18002
= 18122 16773
= 18002 1
* 8523 5
* 2572 17
= 18126 1
+ 241 69
+ 10159 452
= 18129 1
+ 5 69
+ 17 452
= 18132 25
refl 18131
law 18134
subst 18133 69 1359 17434 18135
= 18129 17558
refl 18128
law 18138
subst 18137 241 5 11069 18139
subst 18130 18131 18013 18136 18140
= 16755 16758
spec 15482 17 15483
spec 18142 5 18143
subst 18127 18128 18013 18141 18144
= 18002 1684
refl 18000
law 18147
subst 18146 173 8523 8564 18148
subst 18124 18125 18013 18145 18149
refl 18121
law 18151
subst 18123 18000 18013 18150 18152
* 1 18002
= 18003 18154
subst 18155 402 2572 2596 18006
subst 18012 18121 18014 18153 18156
subst 18012 18014 18010 18120 18157
subst 18011 18001 18010 18158 18006
+ 5 1059
* 8523 18160
+ 17 7630
* 2572 18162
= 18163 1
+ 1359 17533
+ 18160 18165
+ 7125 17631
+ 18162 18167
= 18168 1
+ 1059 18165
+ 5 18170
+ 7630 18167
+ 17 18172
= 18173 25
= 18172 1
+ 1359 18034
+ 7630 17631
+ 7125 18177
= 18178 17235
refl 18176
law 18180
subst 18179 18034 18008 18038 18181
+ 7630 17235
+ 7125 17203
= 18183 18184
+ 891 8
+ 891 1
+ 5 18187
= 18186 18188
all 18189
spec 34 1059 2266
spec 18190 1359 18191
spec 18185 17533 18192
subst 18175 18176 18009 18182 18193
refl 18171
law 18195
subst 18174 18170 18009 18194 18196
+ 18162 1
+ 17 17203
= 18198 18199
spec 15225 1059 15226
spec 18200 18165 18201
subst 18169 18171 18010 18197 18202
* 51 18160
* 17 18160
+ 18204 18205
* 51 18162
* 117 18162
+ 18207 18208
= 18209 1
+ 18160 18205
+ 18162 18208
= 18212 18198
= 18208 1
+ 69 17667
* 117 7630
+ 452 18216
= 18217 1
+ 1359 17667
+ 7125 18216
= 18220 17235
= 18216 1
* 1359 117
spec 17300 117 17301
* 452 132
= 18225 5911
refl 17677
law 18227
subst 18226 69 1359 17434 18228
= 1 18225
spec 17575 117 17576
subst 18230 17677 17667 18231 18228
subst 18222 17677 18223 18229 18232
subst 18222 18223 17533 18224 18233
refl 18219
law 18235
subst 18221 17667 17533 18234 18236
+ 1 18216
= 18217 18238
refl 18215
law 18240
subst 18239 69 1359 17434 18241
subst 18218 18219 18165 18237 18242
* 117 25
+ 452 360
= 18244 18245
spec 16114 5 16115
spec 18246 1059 18247
subst 18214 18215 18165 18243 18248
refl 18211
law 18250
subst 18213 18205 18165 18249 18251
+ 1 18208
= 18209 18253
= 18207 1
+ 241 17336
* 51 7630
+ 10159 18257
= 18258 1
+ 5 17336
+ 17 18257
= 18261 25
spec 56 1059 2266
refl 18260
law 18264
subst 18262 17336 1059 18263 18265
+ 1 18257
= 18258 18267
refl 18256
law 18269
subst 18268 241 5 11069 18270
subst 18259 18260 18160 18266 18271
spec 16676 1059 16682
subst 18255 18256 18160 18272 18273
refl 18206
law 18275
subst 18254 18204 18160 18274 18276
subst 18210 18211 18166 18252 18277
spec 18142 18160 18143
subst 18164 18206 18166 18278 18279
subst 18164 18166 18010 18203 18280
* 8523 4510
* 2572 17846
= 18283 16755
= 17846 1
* 2572 5
* 3080 17
= 18287 1
+ 241 153
+ 10159 151
= 18290 1
+ 5 153
+ 17 151
= 18293 25
refl 18292
law 18295
subst 18294 153 1059 7664 18296
+ 1 151
= 18290 18298
refl 18289
law 18300
subst 18299 241 5 11069 18301
subst 18291 18292 18160 18297 18302
spec 16775 5 16776
subst 18288 18289 18160 18303 18304
= 17846 1684
refl 4510
law 18307
subst 18306 402 2572 2596 18308
subst 18285 18286 18160 18305 18309
refl 18282
law 18311
subst 18284 4510 18160 18310 18312
* 1 17846
= 17997 18314
refl 17991
law 18316
subst 18315 173 8523 8564 18317
subst 17999 18282 18161 18313 18318
subst 17999 18161 18010 18281 18319
subst 17999 18010 18001 18159 18320
subst 17999 18001 12073 18007 18321
subst 17998 17991 12073 18322 18317
* 13579 1
= 18324 17872
= 1 17994
= 17994 1
* 611 402
* 18328 12073
* 618 312
* 18330 13579
* 1 13579
= 18331 18332
spec 11510 402 11511
refl 18329
law 18335
subst 18333 18328 12073 18334 18336
= 1 18331
* 18330 1
* 618 665
= 18339 18340
spec 11537 402 11538
spec 18341 12073 18342
subst 18338 18329 17992 18343 18336
subst 18327 18329 17813 18337 18344
refl 17992
law 18346
subst 18326 17992 17813 18345 18347
refl 17814
law 18349
subst 18325 17813 17992 18348 18350
subst 17996 12073 17991 18323 18351
* 17846 1
* 12627 18353
* 17997 4975
= 18354 18355
* 12673 59
* 662 5009
= 18357 18358
all 18359
* 10374 59
* 957 70
= 18361 18362
all 18363
all 18364
spec 458 173 2266
spec 18365 611 18366
spec 18360 4510 18367
spec 18356 17855 18368
subst 17990 17993 17814 18352 18369
refl 17876
law 18371
subst 17989 17876 17814 18370 18372
refl 17870
law 18374
subst 17988 17814 17876 18373 18375
subst 17875 17878 17861 17986 18376
+ 17867 1
= 17868 18378
refl 17866
law 18380
subst 18379 17812 17815 2266 18381
subst 17869 17870 17861 18377 18382
+ 17848 1
* 13580 18384
+ 17867 17964
= 18385 18386
* 17836 8
+ 17837 17970
= 18388 18389
all 18390
spec 74 12074 2266
spec 18391 17856 18392
spec 18387 1 18393
subst 17864 17866 17861 18383 18394
mp 17862 17863 18395
intro 18396
mp 17854 17858 18397
intro 18398
mp 17845 2266 18399
intro 18400
gen 18401
mp 17818 17834 18402
intro 18403
dne 18404
mp 17811 2266 18405
intro 18406
gen 18407
mp 17735 17802 18408
intro 18409
dne 18410
mp 17732 2266 18411
intro 18412
gen 18413
mp 338 2266 18414
intro 18415
dne 18416
intro 18417
intro 18418
intro 18419
intro 18420
gen 18421
gen 18422
gen 18423
gen 18424
mp 500 17722 18425
intro 18426
* 7628 69
= 18428 1
* 117 83
* 117 69
* 132 18431
= 18432 1
* 117 16213
* 151 153
= 1 18435
spec 7670 70 7677
refl 454
law 18438
subst 18436 454 18434 18437 18439
= 18432 996
= 18431 1
* 17 153
= 1 18443
= 18443 1
= 18443 70
refl 16213
law 18447
subst 18446 70 1684 10286 18448
subst 18445 17665 17529 17686 18449
subst 18444 16213 17529 18450 18448
* 17 64
= 18039 1
* 1 69
= 18048 59
refl 18454
law 18456
subst 18455 69 1359 17434 18457
* 1684 5
spec 17281 5 17282
* 70 5
= 18056 1684
refl 18461
law 18463
subst 18462 70 1684 10286 18464
= 1 18056
spec 7655 5 17291
subst 18466 18461 18452 18467 18464
subst 18453 18461 18459 18465 18468
subst 18453 18459 18454 18460 18469
subst 18453 18454 17529 18458 18470
= 18431 360
refl 83
law 18473
subst 18472 59 64 17262 18474
subst 18442 18452 17529 18471 18475
subst 18442 17529 16213 18451 18476
refl 18430
law 18478
subst 18441 83 16213 18477 18479
subst 18433 18434 454 18440 18480
spec 16592 59 16593
subst 18429 18430 454 18481 18482
gen 18483
gen 18484
gen 18485
gen 18486
mp 459 18427 18487
intro 18488
spec 441 1 2266
mp 351 18490 2266
* 173 1
* 17 17169
s 18493
= 18492 18494
imp 18495 89
all 18496
imp 18497 89
s 59
* 6 18499
= 18500 445
spec 18496 18499 2266
s 64
* 198 18503
* 1 1
* 1 18505
s 18506
= 18504 18507
* 6 5
s 18509
* 9435 18510
= 18511 1
+ 18505 18506
+ 18505 18513
+ 18505 18514
+ 1 18515
+ 1 18516
+ 1 18517
+ 51 18518
+ 51 18519
* 198 198
* 198 18521
s 18522
* 6 6
* 6 18524
s 18525
= 1 18526
= 18526 1
+ 18519 51
+ 443 444
+ 443 18530
+ 443 18531
+ 5 18532
+ 5 18533
+ 5 18534
+ 51 18535
+ 18536 51
= 18537 1
+ 18518 51
+ 51 18539
+ 18535 51
+ 51 18541
= 18542 318
= 18541 1
+ 51 18517
+ 1 18545
spec 16712 18517 16714
+ 18517 51
+ 1 18548
+ 18534 51
+ 5 18550
= 18551 8
= 18550 1
+ 51 18516
+ 1 18554
spec 16712 18516 16714
+ 18516 51
+ 1 18557
+ 18533 51
+ 5 18559
= 18560 8
= 18559 1
+ 51 18515
+ 1 18563
spec 16712 18515 16714
+ 18515 51
+ 1 18566
+ 18532 51
+ 5 18568
= 18569 8
= 18568 1
+ 51 18514
+ 18505 18572
+ 443 318
+ 443 1
+ 51 18575
= 18574 18576
+ 17169 8
+ 17169 1
+ 5 18579
= 18578 18580
all 18581
spec 34 18505 2266
spec 18582 51 18583
spec 18577 18514 18584
+ 18514 51
+ 18505 18586
+ 18531 51
+ 443 18588
= 18589 18575
= 18588 1
+ 51 18513
+ 18505 18592
spec 18577 18513 18584
+ 18513 51
+ 18505 18595
+ 18530 51
+ 443 18597
= 18598 18575
= 18597 1
+ 51 18506
+ 18505 18601
spec 18577 18506 18584
+ 18506 51
+ 18505 18604
+ 444 51
+ 443 18606
= 18607 18575
+ 444 1
+ 1 444
= 18609 18610
spec 15 18506 2266
spec 18611 51 18612
refl 18605
law 18614
subst 18608 18604 18601 18613 18615
+ 18530 1
+ 443 18609
= 18617 18618
+ 17169 5
+ 18620 1
= 18621 18578
all 18622
spec 23 18505 2266
spec 18623 18506 18624
spec 18619 51 18625
subst 18600 18605 18602 18616 18626
subst 18600 18602 18592 18603 18627
refl 18596
law 18629
subst 18599 18595 18592 18628 18630
+ 18531 1
+ 443 18617
= 18632 18633
spec 18623 18513 18624
spec 18634 51 18635
subst 18591 18596 18593 18631 18636
subst 18591 18593 18572 18594 18637
refl 18587
law 18639
subst 18590 18586 18572 18638 18640
+ 18532 1
+ 443 18632
= 18642 18643
spec 18623 18514 18624
spec 18644 51 18645
subst 18571 18587 18573 18641 18646
subst 18571 18573 18563 18585 18647
refl 18567
law 18649
subst 18570 18566 18563 18648 18650
+ 18533 1
+ 5 18642
= 18652 18653
spec 22 18515 15267
spec 18654 51 18655
subst 18562 18567 18564 18651 18656
subst 18562 18564 18554 18565 18657
refl 18558
law 18659
subst 18561 18557 18554 18658 18660
+ 18534 1
+ 5 18652
= 18662 18663
spec 22 18516 15267
spec 18664 51 18665
subst 18553 18558 18555 18661 18666
subst 18553 18555 18545 18556 18667
refl 18549
law 18669
subst 18552 18548 18545 18668 18670
+ 18535 1
+ 5 18662
= 18672 18673
spec 22 18517 15267
spec 18674 51 18675
subst 18544 18549 18546 18671 18676
subst 18544 18546 18519 18547 18677
refl 18540
law 18679
subst 18543 18539 18519 18678 18680
+ 18536 1
+ 51 18672
= 18682 18683
spec 17218 18518 17219
spec 18684 51 18685
subst 18538 18540 18520 18681 18686
s 18519
= 1 18537
+ 18519 0
s 18690
+ 18536 0
s 18692
= 18693 198
add0 18519
law 18695
refl 18691
law 18697
subst 18694 18690 18519 18696 18698
addS 18519 0
law 18700
subst 18538 18691 18688 18699 18701
refl 18529
law 18703
subst 18689 18529 18688 18702 18704
= 18526 198
= 18525 1
+ 1 18505
+ 1 18708
+ 51 18709
* 318 18710
+ 5 443
+ 5 18712
+ 51 18713
* 15478 18714
= 18715 1
+ 1 18514
+ 18710 18717
+ 5 18531
+ 18714 18719
= 18720 1
+ 18709 18717
+ 51 18722
+ 18713 18719
+ 51 18724
= 18725 318
= 18724 1
+ 18708 18717
+ 1 18728
+ 18712 18719
+ 5 18730
= 18731 8
= 18730 1
+ 18505 18717
+ 1 18734
+ 443 18719
+ 5 18736
= 18737 8
+ 443 8
+ 5 18575
= 18739 18740
spec 18582 1 18583
spec 18741 18514 18742
refl 18735
law 18744
subst 18738 18734 18516 18743 18745
+ 18712 1
= 18747 18740
spec 22 18505 15267
spec 18748 18717 18749
subst 18733 18735 18517 18746 18750
refl 18729
law 18752
subst 18732 18728 18517 18751 18753
+ 18713 1
+ 5 18747
= 18755 18756
spec 22 18708 15267
spec 18757 18717 18758
subst 18727 18729 18518 18754 18759
refl 18723
law 18761
subst 18726 18722 18518 18760 18762
+ 18714 1
+ 51 18755
= 18764 18765
spec 17218 18709 17219
spec 18766 18717 18767
subst 18721 18723 18519 18763 18768
* 51 18710
* 1 18710
+ 18770 18771
* 51 18714
* 5 18714
+ 18773 18774
= 18775 1
+ 18710 18771
+ 18714 18774
= 18778 18764
= 18774 1
* 1 18709
+ 52 18781
* 5 18713
+ 3141 18783
= 18784 1
+ 1 18781
+ 5 18783
= 18787 8
= 18783 1
* 1 18708
+ 18505 18790
* 5 18712
+ 443 18792
= 18793 18575
* 5 8
+ 443 59
= 18795 18796
spec 73 1 15369
spec 18797 18505 18798
refl 18791
law 18800
subst 18794 18790 18513 18799 18801
spec 18797 18708 18798
subst 18789 18791 18514 18802 18803
refl 18786
law 18805
subst 18788 18781 18514 18804 18806
+ 1 18783
= 18784 18808
refl 18782
law 18810
subst 18809 52 1 5203 18811
subst 18785 18786 18717 18807 18812
spec 15383 18709 15384
subst 18780 18782 18717 18813 18814
refl 18777
law 18816
subst 18779 18771 18717 18815 18817
+ 1 18774
= 18775 18819
= 18773 1
* 51 18709
+ 17333 18822
* 51 18713
+ 17333 18824
= 18825 1
+ 51 18822
+ 51 18824
= 18828 318
= 18824 1
* 51 18708
+ 55 18831
* 51 18712
+ 241 18833
= 18834 1
+ 1 18831
+ 5 18833
= 18837 8
= 18833 1
* 51 18505
+ 55 18840
* 51 443
+ 241 18842
= 18843 1
+ 1 18840
+ 5 18842
= 18846 8
spec 56 18505 2266
refl 18845
law 18849
subst 18847 18840 18505 18848 18850
+ 1 18842
= 18843 18852
refl 18841
law 18854
subst 18853 55 1 10208 18855
subst 18844 18845 18708 18851 18856
spec 16680 1 16681
spec 16679 18505 18858
subst 18839 18841 18708 18857 18859
refl 18836
law 18861
subst 18838 18831 18708 18860 18862
+ 1 18833
= 18834 18864
refl 18832
law 18866
subst 18865 55 1 10208 18867
subst 18835 18836 18709 18863 18868
spec 16679 18708 18858
subst 18830 18832 18709 18869 18870
refl 18827
law 18872
subst 18829 18822 18709 18871 18873
+ 1 18824
= 18825 18875
refl 18823
law 18877
subst 18876 17333 51 17348 18878
subst 18826 18827 18710 18874 18879
spec 17355 18709 17356
subst 18821 18823 18710 18880 18881
refl 18772
law 18883
subst 18820 18770 18710 18882 18884
subst 18776 18777 18718 18818 18885
spec 15482 1 15483
spec 15481 18710 18887
subst 18716 18772 18718 18886 18888
subst 18716 18718 18519 18769 18889
* 318 18521
* 15478 18524
= 18892 15479
= 18524 1
* 318 318
* 15478 15478
= 18896 1
+ 318 18708
spec 17217 18708 17789
* 1 318
+ 17353 18900
* 51 15478
* 5 15478
+ 18902 18903
= 18904 1
+ 318 18900
+ 15478 18903
= 18907 17216
= 18903 1
+ 52 18505
+ 3141 443
+ 1 443
= 18911 18912
refl 18910
law 18914
subst 18913 52 1 5203 18915
spec 15383 1 15384
subst 18909 18910 18708 18916 18917
refl 18906
law 18919
subst 18908 18900 18708 18918 18920
+ 1 18903
= 18904 18922
= 18902 1
+ 17333 241
= 18925 1
+ 51 55
+ 51 241
= 18928 318
refl 18927
law 18930
subst 18929 55 1 10208 18931
+ 1 241
= 18925 18933
refl 17354
law 18935
subst 18934 17333 51 17348 18936
subst 18926 18927 318 18932 18937
spec 17355 1 17356
subst 18924 17354 318 18938 18939
refl 18901
law 18941
subst 18923 17353 318 18940 18942
subst 18905 18906 18898 18921 18943
spec 15481 318 18887
subst 18897 18901 18898 18944 18945
subst 18897 18898 18710 18899 18946
* 318 198
* 15478 6
= 18949 15479
refl 18948
law 18951
subst 18950 198 318 10215 18952
* 1 6
= 18524 18954
refl 18521
law 18956
subst 18955 198 318 10215 18957
subst 18894 18948 18895 18953 18958
subst 18894 18895 18710 18947 18959
refl 18891
law 18961
subst 18893 18521 18710 18960 18962
* 1 18524
= 18525 18964
refl 18522
law 18966
subst 18965 198 318 10215 18967
subst 18707 18891 18711 18963 18968
subst 18707 18711 18519 18890 18969
refl 18523
law 18971
subst 18706 18522 18519 18970 18972
subst 18528 18688 18529 18705 18973
subst 18528 18529 18520 18687 18974
subst 18527 18523 18520 18975 18972
+ 51 318
+ 51 18708
* 18977 18978
+ 51 15478
+ 51 18712
* 18980 18981
= 18982 1
+ 1 18717
+ 51 18984
+ 18978 18985
+ 5 18719
+ 51 18987
+ 18981 18988
= 18989 1
+ 18708 18985
+ 51 18991
+ 18712 18988
+ 51 18993
= 18994 318
= 18993 1
+ 18505 18985
+ 1 18997
+ 443 18988
+ 5 18999
= 19000 8
= 18999 1
+ 18505 18984
+ 51 19003
+ 443 18987
+ 51 19005
= 19006 318
= 19005 1
spec 18741 18717 18742
subst 19008 18735 18517 18746 19009
refl 19004
law 19011
subst 19007 19003 18517 19010 19012
spec 18577 18984 18584
subst 19002 19004 18545 19013 19014
refl 18998
law 19016
subst 19001 18997 18545 19015 19017
spec 18748 18985 18749
subst 18996 18998 18546 19018 19019
subst 18996 18546 18519 18547 19020
refl 18992
law 19022
subst 18995 18991 18519 19021 19023
+ 18981 1
+ 51 18747
= 19025 19026
spec 17218 18708 17219
spec 19027 18985 19028
subst 18990 18992 18520 19024 19029
* 51 18978
* 318 18978
+ 19031 19032
* 51 18981
* 15478 18981
+ 19034 19035
= 19036 1
+ 18978 19032
+ 18981 19035
= 19039 19025
= 19035 1
+ 1 18513
+ 18978 19042
+ 5 18530
+ 18981 19044
= 19045 1
+ 18708 19042
+ 51 19047
+ 18712 19044
+ 51 19049
= 19050 318
= 19049 1
+ 18505 19042
+ 1 19053
+ 443 19044
+ 5 19055
= 19056 8
spec 18741 18513 18742
refl 19054
law 19059
subst 19057 19053 18717 19058 19060
spec 18748 19042 18749
subst 19052 19054 18984 19061 19062
refl 19048
law 19064
subst 19051 19047 18984 19063 19065
spec 19027 19042 19028
subst 19046 19048 18985 19066 19067
* 1 18978
+ 19031 19069
* 5 18981
+ 19034 19071
= 19072 1
+ 18978 19069
+ 18981 19071
= 19075 19025
= 19071 1
+ 52 18790
+ 3141 18792
= 19079 1
+ 1 18790
+ 5 18792
= 19082 8
refl 19081
law 19084
subst 19083 18790 18513 18799 19085
+ 1 18792
= 19079 19087
refl 19078
law 19089
subst 19088 52 1 5203 19090
subst 19080 19081 19042 19086 19091
spec 15383 18708 15384
subst 19077 19078 19042 19092 19093
refl 19074
law 19095
subst 19076 19069 19042 19094 19096
+ 1 19071
= 19072 19098
= 19034 1
+ 17333 18831
+ 17333 18833
= 19102 1
+ 51 18831
+ 51 18833
= 19105 318
refl 19104
law 19107
subst 19106 18831 18708 18860 19108
= 19102 18864
refl 19101
law 19111
subst 19110 17333 51 17348 19112
subst 19103 19104 18978 19109 19113
spec 17355 18708 17356
subst 19100 19101 18978 19114 19115
refl 19070
law 19117
subst 19099 19031 18978 19116 19118
subst 19073 19074 19043 19097 19119
spec 15481 18978 18887
subst 19041 19070 19043 19120 19121
subst 19041 19043 18985 19068 19122
refl 19038
law 19124
subst 19040 19032 18985 19123 19125
+ 1 19035
= 19036 19127
refl 19033
law 19129
subst 19128 19031 18978 19116 19130
subst 19037 19038 18986 19126 19131
* 18980 1
+ 55 15479
= 19133 19134
spec 15482 318 15483
spec 19135 18978 19136
subst 18983 19033 18986 19132 19137
subst 18983 18986 18520 19030 19138
* 198 1
s 19140
* 18977 19141
* 18980 18510
= 19143 19133
= 18510 1
+ 18708 51
+ 18712 51
= 19147 1
+ 51 18505
+ 1 19149
spec 16712 18505 16714
+ 18505 51
+ 1 19152
+ 443 51
+ 5 19154
= 19155 8
= 18575 18912
spec 15 18505 2266
spec 19157 51 19158
refl 19153
law 19160
subst 19156 19152 19149 19159 19161
spec 18748 51 18749
subst 19148 19153 19150 19162 19163
subst 19148 19150 18978 19151 19164
s 18708
= 1 19147
+ 18708 0
s 19168
+ 18712 0
s 19170
= 19171 198
add0 18708
law 19173
refl 19169
law 19175
subst 19172 19168 18708 19174 19176
addS 18708 0
law 19178
subst 19148 19169 19166 19177 19179
refl 19146
law 19181
subst 19167 19146 19166 19180 19182
= 18510 198
= 18509 1
* 318 1
* 15478 5
= 19187 1
+ 55 18505
+ 241 443
= 19190 18912
refl 19189
law 19192
subst 19191 55 1 10208 19193
spec 15481 1 18887
subst 19188 19189 18708 19194 19195
= 18509 64
refl 19140
law 19198
subst 19197 198 318 10215 19199
subst 19185 19186 18708 19196 19200
refl 19141
law 19202
subst 19184 19140 18708 19201 19203
subst 19145 19166 19146 19183 19204
subst 19145 19146 18978 19165 19205
refl 19142
law 19207
subst 19144 19141 18978 19206 19208
* 1 18510
= 18511 19210
s 198
= 9435 1
+ 318 51
+ 15478 51
= 19215 1
+ 51 2265
+ 51 10188
= 19218 318
refl 19217
law 19220
subst 19219 2265 318 10187 19221
spec 17217 51 17789
subst 19216 19217 18977 19222 19223
s 318
= 1 19215
+ 318 0
s 19227
+ 15478 0
s 19229
= 19230 198
add0 318
law 19232
refl 19228
law 19234
subst 19231 19227 318 19233 19235
addS 318 0
law 19237
subst 19216 19228 19225 19236 19238
refl 19214
law 19240
subst 19226 19214 19225 19239 19241
= 9435 198
refl 19212
law 19244
subst 19243 198 318 10215 19245
subst 19213 19225 19214 19242 19246
subst 19213 19214 18977 19224 19247
* 19212 19141
refl 19249
law 19250
subst 19211 19212 18977 19248 19251
subst 18512 19142 18979 19209 19252
subst 18512 18979 18520 19139 19253
subst 18512 18520 18523 18976 19254
subst 18508 198 5 9298 19255
mp 18501 18502 19256
intro 19257
mp 18498 2266 19258
intro 19259
gen 19260
mp 201 18491 19261
intro 19262
dne 19263
intro 19264
gen 19265
mp 451 18489 19266
intro 19267
mp 351 4874 2266
mp 2566 19269 4881
intro 19270
mp 197 9254 19271
intro 19272
gen 19273
mp 442 19268 19274
intro 19275
imp 429 89
all 19277
= 13961 17
imp 19279 89
all 19280
imp 19281 89
imp 19282 89
imp 710 19283
imp 19284 89
imp 19285 89
all 19286
imp 19287 89
* 198 5
spec 419 19289 2266
spec 19288 17 19290
imp 718 89
all 19292
imp 19293 89
spec 19292 1 2266
imp 13968 718
* 480 1
+ 19297 5
= 19298 611
imp 19299 89
all 19300
imp 19301 89
imp 19302 89
imp 11799 19303
imp 19304 89
imp 19305 11808
all 19306
= 422 618
imp 19308 89
all 19309
imp 19310 89
imp 19311 89
imp 265 19312
imp 19313 89
= 618 267
imp 19315 89
all 19316
imp 19317 89
imp 19318 89
imp 265 19319
imp 19320 89
imp 19314 19321
all 19322
all 19323
spec 433 117 2266
spec 19324 17 19325
spec 19307 5 19326
spec 19296 1 19327
mp 429 19328 2266
mp 274 19295 19329
intro 19330
mp 19294 2266 19331
intro 19332
gen 19333
mp 19278 19291 19334
intro 19335
dne 19336
gen 19337
gen 19338
gen 19339
mp 440 19276 19340
intro 19341
mp 428 2266 14107
intro 19343
dne 19344
mp 265 2266 19345
mp 426 2266 2266
intro 19347
intro 19348
mp 428 2266 19349
intro 19350
dne 19351
spec 563 1 2266
= 1 14120
subst 19354 422 132 2266 14131
subst 7148 422 267 14132 19355
mp 268 19353 19356
intro 19357
mp 565 2266 19358
intro 19359
gen 19360
mp 425 19352 19361
intro 19362
dne 19363
mp 271 19346 19364
intro 19365
intro 19366
gen 19367
gen 19368
gen 19369
gen 19370
mp 434 19342 19371
intro 19372
= 408 173
imp 19374 89
all 19375
imp 19376 89
imp 19377 89
imp 406 19378
imp 19379 89
imp 19380 89
all 19381
imp 19382 89
imp 418 19383
all 19384
+ 18492 5
= 19386 0
imp 19387 89
all 19388
imp 19389 89
imp 19390 89
imp 11132 19391
imp 19392 89
imp 19393 89
all 19394
imp 19395 89
ind 418
+ 58 0
= 19398 0
imp 19399 89
all 19400
imp 19401 89
imp 19402 89
imp 346 19403
imp 19404 89
spec 19394 0 2266
mp 346 2266 17737
* 198 0
+ 19408 0
= 19409 0
spec 19400 0 2266
* 6 0
+ 19412 0
= 19413 1
mul0 198
law 19415
add0 19408
law 19417
subst 19414 19408 0 19416 19418
mp 19410 19411 19419
intro 19420
mp 19402 19407 19421
intro 19422
mp 19405 19406 19423
intro 19424
mp 19396 19397 19425
+ 665 5
= 19427 402
imp 19428 89
all 19429
imp 19430 89
imp 19431 89
imp 16853 19432
imp 19433 89
imp 19434 89
all 19435
imp 19436 89
mp 412 2266 2266
intro 19438
intro 19439
mp 414 2266 19440
intro 19441
dne 19442
+ 14166 5
= 19444 312
imp 19445 89
all 19446
imp 19447 89
imp 19448 89
imp 16932 19449
imp 19450 89
imp 19451 89
all 19452
imp 19453 89
= 6 402
imp 19455 89
= 12013 312
imp 19457 89
all 19458
imp 19459 89
+ 665 173
= 19461 402
imp 19462 89
all 19463
imp 19464 89
imp 19465 89
imp 19460 19466
imp 19467 89
spec 19452 6 2266
imp 17766 89
= 1318 5
imp 19471 89
all 19472
imp 19473 89
imp 19470 19474
imp 3139 19475
spec 215 6 2266
spec 19476 402 19477
mp 13325 19478 2266
mp 19456 19479 2266
mp 19460 2266 19480
+ 407 6
= 19482 173
spec 19463 1 2266
+ 662 173
= 19485 1
s 408
s 14153
= 19488 198
refl 19487
law 19490
subst 19489 408 17 2266 19491
addS 407 5
law 19493
subst 19486 19487 173 19492 19494
mp 19483 19484 19495
intro 19496
mp 19465 19481 19497
intro 19498
mp 19468 19469 19499
intro 19500
mp 19454 2266 19501
intro 19502
+ 665 0
= 19504 402
imp 19505 89
all 19506
imp 19507 89
imp 19508 89
imp 14847 19509
imp 19510 89
spec 19452 0 2266
mp 14847 2266 2598
* 402 198
+ 19514 0
= 19515 173
spec 19506 198 2266
+ 14585 0
= 19518 1
+ 407 402
= 14430 1
+ 64 1
+ 64 173
= 19522 19523
= 1 173
refl 6
law 19526
subst 19525 6 402 2266 19527
refl 402
law 19529
subst 2901 402 6 19528 19530
+ 58 6
refl 19532
law 19533
subst 19524 6 402 19531 19534
subst 19521 19482 173 19495 19535
mulS 402 1
law 19537
add0 19514
law 19539
subst 19519 19514 19520 19538 19540
subst 19519 19520 173 19536 19541
mp 19516 19517 19542
intro 19543
mp 19508 19513 19544
intro 19545
mp 19511 19512 19546
intro 19547
mp 19454 2266 19548
intro 19549
mp 19456 19503 19550
intro 19551
dne 19552
mp 19454 2266 19553
intro 19554
gen 19555
mp 411 19443 19556
intro 19557
dne 19558
intro 19559
mp 414 2266 14320
intro 19561
dne 19562
mp 406 19560 19563
mp 19437 2266 19564
intro 19565
gen 19566
mp 417 2266 19567
intro 19568
dne 19569
intro 19570
gen 19571
mp 19385 19426 19572
gen 19573
mp 420 19373 19574
intro 19575
imp 1316 387
imp 351 19577
all 19578
imp 19579 391
imp 19580 89
imp 19581 89
imp 351 19582
imp 19583 89
imp 19584 89
all 19585
imp 19586 89
imp 399 19587
all 19588
imp 1358 387
imp 351 19590
all 19591
imp 19592 205
imp 19593 89
imp 19594 89
imp 351 19595
imp 19596 89
imp 19597 89
all 19598
imp 19599 89
ind 399
= 59 173
imp 19602 89
all 19603
imp 19604 89
imp 1358 19605
imp 351 19606
all 19607
imp 107 89
imp 19608 19609
imp 19610 89
imp 19611 89
imp 346 19612
imp 19613 89
spec 19598 198 2266
spec 3940 0 3943
mp 351 19616 2266
mp 1358 19617 2266
mp 1355 9411 19618
intro 19619
dne 19620
intro 19621
intro 19622
gen 19623
mp 19608 2266 19624
mp 107 19625 13943
intro 19626
mp 19611 19407 19627
intro 19628
mp 19614 19615 19629
intro 19630
mp 19600 19601 19631
imp 9580 387
imp 351 19633
all 19634
imp 19635 9325
imp 19636 89
imp 19637 89
imp 351 19638
imp 19639 89
imp 19640 89
all 19641
imp 19642 89
* 5 173
= 318 19644
imp 19645 89
all 19646
imp 19647 89
* 17 402
= 59 19649
imp 19650 89
all 19651
imp 19652 89
imp 1316 19653
imp 351 19654
all 19655
= 118 19644
imp 19657 89
all 19658
imp 19659 89
imp 19660 89
imp 19656 19661
imp 19662 89
imp 19663 89
imp 19648 19664
imp 19665 89
spec 19641 18954 2266
spec 357 6 10337
mp 351 19668 2266
mp 1312 19669 9614
mp 19648 2266 19670
imp 19525 89
= 70 117
imp 19673 89
all 19674
imp 19675 89
= 70 153
imp 19677 89
all 19678
imp 19679 89
imp 19676 19680
spec 371 1 2266
spec 370 5 19682
spec 19681 173 19683
imp 467 515
imp 351 19685
spec 19686 1 2266
mp 351 19687 2266
spec 236 17 17051
spec 214 173 17049
mp 1316 19690 2266
mp 19672 19691 2266
mp 406 19689 19692
mp 383 19688 19693
mp 387 19684 19694
mp 19653 2266 19695
intro 19696
= 64 19644
spec 19651 5 2266
= 1684 19649
subst 2326 1 173 2266 3146
* 1 402
= 407 19702
spec 66 173 2266
spec 19703 5 19704
subst 19700 173 1 19701 19705
mp 19698 19699 19706
intro 19707
mp 19653 2266 19708
intro 19709
mp 19672 19697 19710
intro 19711
dne 19712
intro 19713
intro 19714
gen 19715
mp 19656 2266 19716
= 8 19644
imp 19718 89
all 19719
imp 19720 89
spec 5340 1 5341
spec 4597 18954 19722
mp 126 19723 2266
spec 378 1 2266
spec 377 6 19725
mp 1312 19726 9614
mp 19721 19724 19727
mp 19660 19717 19728
intro 19729
mp 19663 19671 19730
intro 19731
mp 19666 19667 19732
intro 19733
intro 19734
mp 126 2266 2266
intro 19736
intro 19737
mp 392 2266 19738
intro 19739
dne 19740
mp 126 19735 19741
intro 19742
mp 390 2266 2266
intro 19744
intro 19745
mp 392 2266 19746
intro 19747
dne 19748
mp 390 19743 19749
intro 19750
mp 393 2266 2266
intro 19752
intro 19753
mp 395 2266 19754
intro 19755
dne 19756
mp 393 19751 19757
intro 19758
mp 395 2266 13287
intro 19760
dne 19761
mp 351 19759 19762
intro 19763
mp 396 19764 2266
mp 19643 2266 19765
intro 19766
gen 19767
mp 398 2266 19768
intro 19769
dne 19770
intro 19771
gen 19772
mp 19589 19632 19773
gen 19774
mp 401 19576 19775
intro 19776
+ 3142 1
= 19778 69
imp 19779 89
all 19780
imp 19781 89
= 25 3142
imp 19783 89
all 19784
imp 19785 89
= 118 16101
imp 19787 89
all 19788
imp 19789 89
+ 16101 1
= 19791 5
imp 19792 89
all 19793
imp 19794 89
imp 19795 126
imp 19790 19796
spec 4598 3141 4599
spec 19797 59 19798
= 5 3141
imp 3140 126
spec 115 5 2266
spec 19801 3141 19802
mp 19800 19803 3154
mp 19786 19799 19804
= 19791 153
imp 19806 89
all 19807
imp 19808 89
imp 351 19809
imp 3022 19810
spec 3040 51 3056
spec 19811 1 19812
mp 3018 19813 3059
mp 351 19814 2266
mp 19782 19805 19815
intro 19816
gen 19817
gen 19818
mp 379 19777 19819
intro 19820
= 996 452
imp 19822 89
all 19823
imp 19824 89
* 117 64
= 19826 69
spec 19823 64 2266
* 132 1359
= 19829 1
* 360 5
* 3033 17
= 19832 1684
refl 19831
law 19834
subst 19833 360 17 2266 19835
= 1 19832
spec 8473 5 8474
subst 19837 19831 19826 19838 19835
subst 19830 19831 69 19836 19839
mp 19827 19828 19840
intro 19841
mp 19825 2266 19842
intro 19843
gen 19844
mp 363 2266 19845
intro 19846
dne 19847
intro 19848
gen 19849
gen 19850
gen 19851
mp 372 19821 19852
intro 19853
+ 17333 1
= 19855 69
imp 19856 89
all 19857
imp 19858 89
= 318 17333
imp 19860 89
all 19861
imp 19862 89
= 19855 5
imp 19864 89
all 19865
imp 19866 89
imp 19867 351
imp 19863 19868
spec 3941 17333 3942
spec 19869 59 19870
= 51 17333
imp 3061 351
spec 115 51 2266
spec 19873 17333 19874
= 1 17333
refl 17333
law 19877
subst 19876 17333 51 17348 19878
mp 19872 19875 19879
mp 19863 19871 19880
= 19855 153
imp 19882 89
all 19883
imp 19884 89
imp 351 19885
imp 592 19886
= 14858 3033
imp 19888 89
all 19889
imp 19890 89
imp 113 19891
imp 463 19892
all 19893
spec 14873 5 14874
spec 19894 51 19895
spec 19887 1 19896
mp 322 19897 2266
mp 351 19898 2266
mp 19859 19881 19899
intro 19900
intro 19901
gen 19902
gen 19903
mp 359 19854 19904
intro 19905
imp 102 346
spec 180 0 2266
spec 19907 1 19908
mp 102 19909 3071
gen 19910
mp 347 19906 19911
intro 19912
imp 2326 89
spec 214 5 17049
imp 391 383
spec 211 5 2266
spec 19916 1 19917
mp 205 19918 2266
mp 209 19915 19919
spec 19801 1 19802
subst 2326 1 5 2266 3146
mp 109 19921 19922
mp 113 2266 19923
intro 19924
mp 19914 19920 19925
intro 19926
gen 19927
gen 19928
mp 342 19913 19929
intro 19930
+ 17846 1
= 19932 153
imp 19933 89
all 19934
imp 19935 89
= 324 17846
imp 19937 89
all 19938
imp 19939 89
= 1462 12979
imp 19941 89
all 19942
imp 19943 89
+ 12979 1
= 19945 5
imp 19946 89
all 19947
imp 19948 89
= 1462 5
imp 19950 89
all 19951
imp 19952 89
imp 19949 19953
imp 19944 19954
= 8379 17
imp 19956 89
all 19957
imp 19958 89
= 8379 5
imp 19960 89
all 19961
imp 19962 89
imp 113 19963
imp 19959 19964
all 19965
spec 130 17163 2266
spec 19966 4510 19967
spec 19955 70 19968
+ 151 51
+ 19970 1
= 19971 17846
imp 19972 89
all 19973
imp 19974 89
= 324 19970
imp 19976 89
all 19977
imp 19978 89
+ 1460 51
= 1462 19980
imp 19981 89
all 19982
imp 19983 89
+ 19980 1
= 19985 5
imp 19986 89
all 19987
imp 19988 89
imp 19989 19953
imp 19984 19990
+ 153 51
spec 19966 19992 19967
spec 19991 4510 19993
= 17163 19992
= 323 1
imp 19996 19953
spec 115 17163 2266
spec 19997 19992 19998
= 1 19970
= 19970 1
spec 18036 51 18037
= 19970 2265
refl 19992
law 20004
subst 20003 153 1059 7664 20005
subst 20001 17380 17183 20002 20006
subst 20000 19992 17183 20007 20005
s 1059
+ 7630 51
= 1 20010
= 20010 1
+ 7630 0
s 20013
= 20014 198
add0 1059
law 20016
refl 17386
law 20018
subst 20015 17385 1059 20017 20019
addS 1059 0
law 20021
subst 20012 17386 20009 20020 20022
refl 17380
law 20024
subst 20011 17380 20009 20023 20025
= 323 198
refl 17163
law 20028
subst 20027 153 1059 7664 20029
subst 19996 20009 17380 20026 20030
subst 19996 17380 17183 20002 20031
subst 19996 17183 19992 20008 20032
mp 19995 19999 20033
mp 19979 19994 20034
+ 151 17
+ 20036 1
= 20037 17846
imp 20038 89
all 20039
imp 20040 89
= 19971 20036
imp 20042 89
all 20043
imp 20044 89
+ 1460 117
= 19985 20046
imp 20047 89
all 20048
imp 20049 89
+ 20046 1
= 20051 5
imp 20052 89
all 20053
imp 20054 89
imp 20055 19989
imp 20050 20056
+ 8377 51
+ 20058 1
= 20059 17
imp 20060 89
all 20061
imp 20062 89
= 20059 5
imp 20064 89
all 20065
imp 20066 89
imp 113 20067
imp 20063 20068
all 20069
+ 153 5
spec 130 19992 2266
spec 20070 20071 20072
spec 20057 4510 20073
= 152 151
imp 20075 89
all 20076
imp 20077 89
+ 1460 1
= 20079 1460
imp 20080 89
all 20081
imp 20082 89
+ 1460 5
= 19985 20084
imp 20085 89
all 20086
imp 20087 89
imp 351 20088
imp 20083 20089
+ 8377 1
= 20091 8377
imp 20092 89
all 20093
imp 20094 89
+ 8377 17
+ 20096 1
+ 8377 5
= 20097 20098
imp 20099 89
all 20100
imp 20101 89
imp 113 20102
imp 20095 20103
all 20104
* 618 275
+ 20106 1
= 20107 117
imp 20108 89
all 20109
imp 20110 89
+ 20106 17
+ 20112 1
= 20113 140
imp 20114 89
all 20115
imp 20116 89
imp 113 20117
imp 20111 20118
all 20119
all 20120
spec 149 153 2266
spec 20121 153 20122
spec 20105 51 20123
spec 20090 5 20124
spec 97 153 2266
mp 20078 20125 20126
mp 322 20127 2266
mp 20045 20074 20128
= 20071 4510
= 20036 1
imp 20131 20055
spec 115 20071 2266
spec 20132 4510 20133
= 1 17846
subst 20135 4510 18160 18310 18308
+ 1059 5
spec 18036 5 18037
= 20036 42
refl 20071
law 20140
subst 20139 153 1059 7664 20141
subst 20131 20137 18160 20138 20142
subst 20131 18160 4510 20136 20143
mp 20130 20134 20144
mp 20041 20129 20145
mp 19975 20035 20146
mp 19940 19969 20147
= 19945 3033
imp 20149 89
all 20150
imp 20151 89
imp 126 20152
imp 4109 20153
= 14540 7671
imp 20155 89
all 20156
imp 20157 89
imp 113 20158
imp 4161 20159
all 20160
= 14612 153
imp 20162 89
all 20163
imp 20164 89
imp 113 20165
imp 4202 20166
all 20167
all 20168
spec 162 402 2266
spec 20169 17 20170
spec 20161 5 20171
spec 20154 1 20172
mp 317 20173 2266
mp 113 20174 2266
mp 19936 20148 20175
intro 20176
intro 20177
intro 20178
gen 20179
gen 20180
gen 20181
gen 20182
mp 335 19931 20183
intro 20184
= 51 248
imp 20186 89
all 20187
imp 20188 89
imp 20189 89
imp 246 20190
imp 20191 89
= 51 267
imp 20193 89
all 20194
imp 20195 89
imp 20196 89
imp 265 20197
imp 20198 89
s 1124
+ 20200 1
= 20201 281
imp 20202 89
all 20203
imp 20204 89
+ 286 1124
= 51 20206
imp 20207 89
all 20208
imp 20209 89
imp 20210 89
imp 20205 20211
imp 20212 89
imp 20199 20213
imp 259 20214
all 20215
all 20216
imp 20192 89
imp 20217 20218
imp 20219 89
imp 20220 89
imp 20192 20221
imp 20222 89
imp 20223 89
all 20224
imp 20225 89
spec 308 51 2266
s 17333
= 240 20228
imp 20229 89
all 20230
imp 20231 89
* 1 20228
+ 20233 51
= 51 20234
imp 20235 89
all 20236
imp 20237 89
imp 20238 89
imp 20232 20239
imp 20240 89
* 173 51
s 20242
= 7 20243
imp 20244 89
all 20245
imp 20246 89
* 1 20243
+ 20248 5
= 51 20249
imp 20250 89
all 20251
imp 20252 89
imp 20253 89
imp 20247 20254
imp 20255 89
+ 20009 1
* 279 51
s 20258
= 20257 20259
imp 20260 89
all 20261
imp 20262 89
* 1 20259
+ 20264 1059
= 51 20265
imp 20266 89
all 20267
imp 20268 89
imp 20269 89
imp 20263 20270
imp 20271 89
imp 20256 20272
imp 259 20273
all 20274
all 20275
imp 20241 89
imp 20276 20277
imp 20278 89
imp 20279 89
imp 20241 20280
imp 20281 89
spec 20224 51 2266
+ 239 0
= 20284 20228
spec 20230 0 2266
= 20284 1
+ 51 51
= 1 20228
= 20228 1
= 1 20288
= 20288 1
+ 51 0
s 20293
= 20294 198
add0 51
law 20296
refl 20294
law 20298
subst 20295 20293 51 20297 20299
addS 51 0
law 20301
subst 20292 20294 239 20300 20302
refl 20288
law 20304
subst 20291 20288 239 20303 20305
= 20228 198
refl 20228
law 20308
subst 20307 17333 51 17348 20309
subst 20290 239 20288 20306 20310
subst 20289 20228 20288 20311 20309
+ 20288 0
add0 20288
law 20314
= 20284 10191
refl 20284
law 20317
subst 20316 239 20288 20306 20318
subst 20287 20313 20288 20315 20319
subst 20287 20288 20228 20312 20320
mp 20285 20286 20321
intro 20322
mp 20232 2266 20323
* 0 20228
+ 20325 51
= 51 20326
spec 20236 0 2266
= 1 20326
= 20326 1
+ 0 51
spec 3 51 2266
= 20326 2265
= 20325 1
* 0 20288
spec 49 20288 2266
= 20325 48
refl 20325
law 20338
subst 20337 20228 20288 20311 20339
subst 20334 20335 0 20336 20340
refl 20326
law 20342
subst 20333 20325 0 20341 20343
subst 20330 20331 51 20332 20344
subst 20329 20326 51 20345 20343
mp 20327 20328 20346
intro 20347
mp 20238 20324 20348
intro 20349
mp 20241 2266 20350
mp 20276 2266 13376
mp 20241 20352 20350
intro 20353
mp 20279 20351 20354
intro 20355
mp 20282 20283 20356
intro 20357
mp 20226 20227 20358
intro 20359
gen 20360
mp 311 20185 20361
intro 20362
+ 2216 1
= 20364 10188
imp 20365 89
all 20366
imp 20367 89
= 8595 18
imp 20369 89
all 20370
imp 20371 89
imp 20372 1634
all 20373
spec 171 5 2266
spec 20374 1 20375
spec 169 51 20376
= 174 10188
imp 20378 89
all 20379
imp 20380 89
= 20364 173
imp 20382 89
all 20383
imp 20384 89
+ 2178 1
= 20386 402
imp 20387 89
all 20388
imp 20389 89
= 20386 5
imp 20391 89
all 20392
imp 20393 89
imp 3139 20394
imp 20390 20395
+ 2181 1
= 20397 17
imp 20398 89
all 20399
imp 20400 89
= 20397 5
imp 20402 89
all 20403
imp 20404 89
imp 113 20405
imp 20401 20406
all 20407
spec 130 10188 2266
spec 20408 6 20409
spec 20396 2265 20410
= 10188 6
imp 17769 20394
spec 115 10188 2266
spec 20413 6 20414
subst 19525 6 15478 17782 19527
subst 17769 15478 6 20416 17767
mp 20412 20415 20417
mp 20385 20411 20418
= 7 10188
imp 20420 89
all 20421
imp 20422 89
= 759 173
imp 20424 89
all 20425
imp 20426 89
imp 191 3139
imp 20427 20428
spec 10573 198 10574
spec 20429 2265 20430
mp 178 20431 2266
= 198 2265
spec 10181 2265 10182
subst 10189 2265 318 10187 10205
subst 10180 318 2265 20435 10215
mp 20433 20434 20436
mp 20423 20432 20437
mp 20381 20419 20438
mp 20368 20377 20439
intro 20440
gen 20441
gen 20442
mp 238 20363 20443
intro 20444
imp 122 89
= 226 225
= 225 7613
= 17 117
imp 20448 20449
imp 3616 20450
= 7613 226
imp 20452 1905
imp 1634 20453
all 20454
spec 231 5 2266
spec 20455 17 20456
spec 20451 1 20457
imp 9325 467
spec 211 17 2266
spec 20459 5 20460
mp 20446 20461 2266
mp 478 20458 20462
* 117 6
= 1 20464
refl 225
law 20466
subst 20465 225 226 2266 20467
mp 20447 20463 20468
subst 1961 5 17 20469 3157
mp 37 2266 20470
intro 20471
= 7613 225
imp 20473 5831
imp 137 20474
* 132 198
= 20476 226
imp 20477 5569
imp 5337 20478
all 20479
spec 231 17 2266
spec 20480 5 20481
spec 20475 1 20482
mp 122 20483 2266
mp 227 20484 2266
mp 37 2266 20485
intro 20486
mp 20446 20472 20487
intro 20488
dne 20489
intro 20490
gen 20491
gen 20492
gen 20493
mp 235 20445 20494
intro 20495
= 18954 0
= 132 133
= 1 2584
refl 2582
law 20500
subst 20499 2582 117 2588 20501
subst 20498 0 1 4881 20502
subst 2612 118 17 2266 20503
intro 20504
= 19522 0
= 15938 0
imp 20507 196
spec 223 64 2266
spec 20508 1 20509
+ 1359 5
= 20511 1
= 1 19644
mulS 1 5
law 20514
refl 18954
law 20516
subst 20513 18954 19522 20515 20517
subst 20512 18954 0 2266 20518
mp 20506 20510 20519
mp 196 20505 20520
intro 20521
+ 20464 18954
+ 20464 0
= 20523 20524
+ 1 19644
= 20526 10191
= 19644 0
imp 20527 20528
+ 1 19649
= 20530 13
= 19649 5
imp 20531 20532
all 20533
spec 46 18954 2266
spec 20534 0 20535
spec 20529 20464 20536
* 132 173
+ 20538 19644
= 20539 1
* 118 6
* 8594 173
= 20542 1
* 17 6
* 117 173
= 20545 1
+ 20538 0
= 1 20547
add0 20464
law 20549
refl 20524
law 20551
subst 20548 20524 20464 20550 20552
= 1 20538
refl 20464
law 20555
subst 20554 20464 20544 2266 20556
subst 20546 20464 20524 20553 20557
* 1 173
= 20542 20559
refl 20541
law 20561
subst 20560 118 17 2266 20562
subst 20543 20544 20524 20558 20563
+ 1059 117
+ 64 20565
+ 1 20566
= 1 20542
* 8547 15478
+ 5 132
* 20570 8523
= 20571 1
+ 1 64
+ 20573 20565
+ 18013 1
+ 5 15938
= 20575 20576
spec 22 64 15267
spec 20577 20565 20578
* 1 15478
* 117 15478
+ 20580 20581
* 5 8523
* 132 8523
+ 20583 20584
= 20585 1
+ 20573 20581
+ 18013 20584
= 20588 20575
= 20584 1
+ 117 1059
spec 2575 1059 2576
+ 16101 153
* 132 51
+ 20594 151
= 20595 1
+ 117 153
+ 132 151
= 20598 133
refl 20597
law 20600
subst 20599 153 1059 7664 20601
= 20595 18298
spec 53 117 2266
refl 20593
law 20605
subst 20603 16101 117 20604 20606
subst 20596 20597 20591 20602 20607
* 132 318
+ 20594 996
= 20609 20610
spec 18083 51 18084
spec 20611 5 20612
subst 20590 20593 20591 20608 20613
subst 20590 20591 20565 20592 20614
refl 20587
law 20616
subst 20589 20581 20565 20615 20617
+ 1 20584
= 20585 20619
= 20583 1
+ 52 64
+ 3141 1359
+ 1 1359
= 20623 20624
refl 20622
law 20626
subst 20625 52 1 5203 20627
spec 15383 5 15384
subst 20621 20622 20573 20628 20629
refl 20582
law 20631
subst 20620 20580 20573 20630 20632
subst 20586 20587 20574 20618 20633
* 20570 1
+ 59 996
= 20635 20636
spec 79 117 15394
spec 20637 15478 20638
subst 20572 20582 20574 20634 20639
subst 20572 20574 20567 20579 20640
* 8547 6
* 20570 173
= 20643 20635
refl 20642
law 20645
subst 20644 6 15478 17782 20646
spec 2575 1 2576
subst 20560 118 8547 20648 20562
subst 20543 20642 20569 20647 20649
subst 20543 20569 20567 20641 20650
subst 20568 20541 20567 20651 20562
+ 20565 20573
+ 7630 132
+ 20654 18013
= 20655 1
+ 64 117
+ 1 20657
+ 1059 20658
+ 1359 132
+ 5 20660
+ 7630 20661
= 20662 1
+ 1059 20657
+ 1 20664
+ 7630 20660
+ 5 20666
= 20667 8
+ 7630 15938
+ 1359 17203
= 20669 20670
spec 18190 64 18191
spec 20671 117 20672
refl 20665
law 20674
subst 20668 20664 20566 20673 20675
spec 18190 1 18191
spec 17205 20657 20677
subst 20663 20665 20567 20676 20678
+ 117 20573
+ 1059 20680
+ 132 18013
+ 7630 20682
= 20683 17203
= 20682 1
+ 117 64
+ 1 20686
+ 132 1359
+ 5 20688
= 20689 8
spec 2575 64 2576
refl 20687
law 20692
subst 20690 20686 20657 20691 20693
spec 8580 64 15708
subst 20685 20687 20658 20694 20695
refl 20681
law 20697
subst 20684 20680 20658 20696 20698
+ 20654 1
+ 7630 133
= 20700 20701
+ 891 5
+ 20703 1
= 20704 18186
all 20705
spec 23 1059 2266
spec 20706 117 20707
spec 20702 20573 20708
subst 20656 20681 20659 20699 20709
subst 20656 20659 20567 20679 20710
+ 20565 18954
+ 20654 19644
= 20713 20700
= 19644 1
= 19644 59
subst 20716 6 15478 17782 20517
subst 20715 20580 20573 20630 20717
refl 20712
law 20719
subst 20714 18954 20573 20718 20720
= 20539 20526
= 20538 1
= 20538 996
subst 20724 6 15478 17782 20556
subst 20723 20581 20565 20615 20725
refl 20523
law 20727
subst 20722 20464 20565 20726 20728
subst 20540 20712 20653 20721 20729
subst 20540 20653 20567 20711 20730
subst 20540 20567 20541 20652 20731
subst 20540 20541 20524 20564 20732
mp 20525 20537 20733
mp 20497 20522 20734
mp 5831 2266 20735
intro 20736
gen 20737
mp 121 2266 20738
intro 20739
dne 20740
intro 20741
intro 20742
gen 20743
gen 20744
gen 20745
mp 232 20496 20746
intro 20747
+ 5 198
= 20749 0
= 198 0
imp 20750 20751
imp 222 20752
all 20753
= 10191 0
imp 20755 1025
ind 222
mp 20756 20757 9386
= 9 0
nz 8
law 20760
s 18
= 20762 1
+ 17 6
= 1 20764
addS 5 1
law 20766
refl 20749
law 20768
subst 20765 20749 9 20767 20769
subst 20763 20749 0 2266 20770
mp 20759 20761 20771
intro 20772
dne 20773
intro 20774
intro 20775
gen 20776
mp 20754 20758 20777
gen 20778
mp 224 20748 20779
intro 20780
spec 10573 1 10574
spec 10173 5 20782
spec 12296 1 12297
mp 113 20784 2266
mp 192 20785 2266
mp 191 20783 20786
mp 209 20787 2266
mp 3134 3135 20788
intro 20789
dne 20790
intro 20791
intro 20792
gen 20793
gen 20794
mp 220 20781 20795
intro 20796
spec 315 1 2266
+ 312 5
= 20799 1
= 1 138
refl 140
law 20802
subst 20801 140 17 2266 20803
subst 4915 17 140 20804 5216
= 20799 133
+ 51 8547
+ 117 198
+ 132 6
= 1 20809
= 20809 1
+ 132 15478
= 20812 1
+ 51 8594
= 20814 318
refl 8576
law 20816
subst 20815 118 8547 20648 20817
+ 132 318
+ 51 133
= 20819 20820
spec 15700 51 15701
spec 20821 1 20822
subst 20813 8576 20807 20818 20823
= 20809 133
refl 20808
law 20826
subst 20825 198 318 10215 20827
subst 20811 8575 20807 20824 20828
subst 20810 20808 20807 20829 20827
+ 2572 1
+ 3080 5
= 20832 1
+ 3080 1
= 20834 20820
spec 17218 117 17219
spec 20835 1 20836
subst 20833 8576 20807 20818 20837
= 20799 13
refl 759
law 20840
subst 20839 402 2572 2596 20841
subst 20800 20831 20807 20838 20842
subst 20800 20807 20808 20830 20843
subst 20806 198 5 9298 20844
subst 20800 140 17 20805 20845
mp 2085 20798 20846
intro 20847
mp 317 2266 20848
intro 20849
gen 20850
mp 201 9255 20851
intro 20852
dne 20853
mp 2088 2266 20854
intro 20855
= 117 118
subst 20857 0 1 4881 8285
subst 2611 25 5 2266 20858
mp 37 2266 20859
intro 20860
dne 20861
mp 2088 2266 20862
intro 20863
mp 197 20856 20864
intro 20865
dne 20866
mp 2088 2266 20867
intro 20868
gen 20869
mp 112 2266 20870
intro 20871
dne 20872
intro 20873
intro 20874
gen 20875
gen 20876
mp 216 20797 20877
intro 20878
= 8 173
imp 20880 89
all 20881
imp 20882 89
imp 1152 20883
all 20884
imp 211 20885
all 20886
imp 102 89
imp 20888 1358
all 20889
ind 211
mp 102 2266 3071
intro 20892
dne 20893
intro 20894
gen 20895
mp 20890 20891 20896
= 25 402
imp 20898 89
all 20899
imp 20900 89
spec 180 1 2266
spec 179 17 20902
spec 20459 1 2266
= 313 6
imp 20905 89
all 20906
imp 20907 89
imp 729 20908
spec 180 17 2266
spec 20909 1 20910
mp 126 20911 2266
subst 2092 198 5 9298 20912
mp 2088 2266 20913
intro 20914
mp 391 20904 20915
mp 383 20903 20916
subst 9580 198 5 9298 20917
mp 20901 2266 20918
intro 20919
gen 20920
mp 201 9255 20921
intro 20922
dne 20923
mp 20883 2266 20924
intro 20925
spec 102 6 2266
subst 1316 0 1 4881 20927
mp 20883 2266 20928
intro 20929
mp 197 20926 20930
intro 20931
dne 20932
intro 20933
gen 20934
intro 20935
gen 20936
mp 20887 20897 20937
mp 212 20879 20938
intro 20939
imp 20751 89
= 6 198
imp 20942 89
all 20943
imp 20944 89
imp 20941 20945
imp 203 20946
all 20947
= 0 198
imp 20949 89
all 20950
imp 20951 89
imp 1776 20952
ind 203
dne 6535
intro 20955
mp 20953 20954 20956
= 198 198
spec 20943 1 2266
refl 198
law 20960
mp 20958 20959 20961
intro 20962
intro 20963
intro 20964
gen 20965
mp 20948 20957 20966
mp 204 20940 20967
intro 20968
mp 191 20783 2266
spec 115 1 2266
spec 114 5 20971
subst 1961 5 1 2266 3157
mp 2326 20972 20973
mp 209 20970 20974
mp 3134 3135 20975
intro 20976
intro 20977
gen 20978
gen 20979
mp 195 20969 20980
intro 20981
nz 1
law 20983
= 20749 10193
+ 1 6
= 20986 10191
imp 20987 1307
+ 1 173
= 20989 13
= 173 5
imp 20990 20991
all 20992
spec 46 198 2266
spec 20993 0 20994
spec 20988 5 20995
= 20764 1
= 1 8279
refl 10193
law 20999
subst 20998 10193 5 17772 21000
subst 17751 5 10193 21001 2266
+ 17 15478
= 21003 1
+ 17 318
= 21005 17760
spec 15544 51 15545
spec 21006 1 21007
subst 21004 16711 17748 17758 21008
= 20764 25
subst 21010 198 318 10215 20769
subst 20997 16710 17748 21009 21011
subst 20997 17748 7 17787 21012
subst 20997 7 10193 21002 21013
mp 20985 20996 21014
mp 20751 20984 21015
mp 89 2266 21016
intro 21017
gen 21018
mp 184 2266 21019
intro 21020
dne 21021
intro 21022
gen 21023
mp 187 20982 21024
intro 21025
spec 20425 1 2266
+ 402 5
= 21028 198
= 1 140
refl 25
law 21031
subst 21030 25 5 2266 21032
subst 1961 5 25 21033 3157
= 21028 1
+ 51 42
s 25
s 140
= 1 21038
= 21038 1
+ 42 51
+ 5 117
+ 21042 51
= 21043 1
+ 1 8523
spec 16712 17 16714
+ 1 2216
+ 5 2178
= 21048 8
refl 21047
law 21050
subst 21049 2216 8523 8550 21051
+ 21042 1
= 21053 15542
spec 22 17 15267
spec 21054 51 21055
subst 21044 21047 21045 21052 21056
subst 21044 21045 21036 21046 21057
s 42
= 1 21043
+ 42 0
s 21061
+ 21042 0
s 21063
= 21064 198
add0 42
law 21066
refl 21062
law 21068
subst 21065 21061 42 21067 21069
addS 42 0
law 21071
subst 21044 21062 21059 21070 21072
refl 21041
law 21074
subst 21060 21041 21059 21073 21075
= 21038 198
spec 8548 1 8549
refl 21037
law 21079
subst 21077 25 42 21078 21080
subst 21040 21059 21041 21076 21081
subst 21040 21041 21036 21058 21082
subst 21039 21037 21036 21083 21080
+ 2572 5
= 21085 1
+ 51 140
= 21087 318
refl 17760
law 21089
subst 21088 25 42 21078 21090
= 20831 8576
spec 17218 17 17219
spec 21092 1 21093
subst 21086 17760 21036 21091 21094
= 21028 13
refl 174
law 21097
subst 21096 173 8523 8564 21098
subst 21035 17759 21036 21095 21099
subst 21035 21036 21037 21084 21100
subst 21029 25 5 21034 21101
mp 175 21027 21102
intro 21103
mp 20427 2266 21104
intro 21105
gen 21106
mp 112 2266 21107
intro 21108
dne 21109
intro 21110
gen 21111
gen 21112
mp 181 21026 21113
intro 21114
spec 135 1 2266
+ 118 5
= 21117 18
= 8595 118
= 8594 117
imp 21119 21120
= 12843 8
= 12842 5
imp 21122 21123
all 21124
spec 40 118 2266
spec 21125 17 21126
spec 21121 5 21127
+ 8594 17
= 21129 1
+ 1 21042
+ 138 5
= 1 21132
= 21132 1
+ 8518 5
= 21135 1
+ 5 8547
spec 32 117 15560
+ 17 8594
= 21139 25
refl 15542
law 21141
subst 21140 118 8547 20648 21142
+ 8518 1
+ 17 133
= 21144 21145
spec 15225 117 15226
spec 21146 1 21147
subst 21136 15542 21137 21143 21148
subst 21136 21137 21131 21138 21149
= 21132 13
spec 2575 5 2576
refl 164
law 21153
subst 21151 140 21042 21152 21154
subst 21134 21053 21131 21150 21155
subst 21133 164 21131 21156 21154
+ 8547 5
+ 20570 17
= 21159 1
+ 1 140
+ 5 138
= 21162 8
refl 21161
law 21164
subst 21163 140 21042 21152 21165
+ 20570 1
= 21167 8579
spec 22 117 15267
spec 21168 5 21169
subst 21160 21161 21131 21166 21170
= 21129 42
refl 21117
law 21173
subst 21172 118 8547 20648 21174
subst 21130 21158 21131 21171 21175
subst 21130 21131 164 21157 21176
subst 21130 164 18 2266 21177
mp 21118 21128 21178
mp 119 21116 21179
intro 21180
mp 137 2266 21181
intro 21182
gen 21183
mp 167 2266 21184
intro 21185
dne 21186
intro 21187
gen 21188
gen 21189
gen 21190
mp 172 21115 21191
intro 21192
= 20079 151
imp 21194 89
all 21195
imp 21196 89
= 20091 1460
imp 21198 89
all 21199
imp 21200 89
+ 1059 996
+ 1460 21202
= 21203 151
spec 21199 21202 2266
+ 7630 64
+ 8377 21206
= 21207 1258
= 1 15114
refl 574
law 21210
subst 21209 574 132 2266 21211
subst 14122 132 574 21212 14124
* 15114 5
+ 7630 21214
+ 8377 21215
* 15114 1
= 21216 21217
= 1 8594
refl 118
law 21220
subst 21219 118 17 2266 21221
subst 4915 17 118 21222 5216
= 21216 1
+ 1059 891
+ 4060 21225
+ 64 21226
* 574 118
* 15114 8594
= 1 21229
= 21229 1
+ 5 275
* 21232 8547
+ 17 611
* 21234 20570
= 21235 1
+ 64 1059
+ 4060 891
+ 21237 21238
+ 1359 7630
+ 1186 11742
+ 21240 21241
= 21242 1
+ 1059 21238
+ 64 21244
+ 7630 21241
+ 1359 21246
= 21247 15938
+ 7630 4036
+ 1186 17203
= 21249 21250
spec 18190 4060 18191
spec 21251 891 21252
refl 21245
law 21254
subst 21248 21244 21226 21253 21255
+ 21240 1
= 21257 20670
spec 16048 1059 16049
spec 21258 21238 21259
subst 21243 21245 21227 21256 21260
* 5 8547
* 275 8547
+ 21262 21263
* 17 20570
* 611 20570
+ 21265 21266
= 21267 1
+ 21237 21263
+ 21240 21266
= 21270 21257
= 21266 1
+ 1588 1460
+ 9129 8377
= 21274 1
+ 4060 1460
+ 1186 8377
= 21277 4036
spec 15769 117 15770
refl 21276
law 21280
subst 21278 1460 891 21279 21281
+ 1 8377
= 21274 21283
refl 21273
law 21285
subst 21284 1588 4060 15771 21286
subst 21275 21276 21238 21282 21287
* 611 8
+ 9129 1849
= 21289 21290
* 618 8
+ 11522 4975
= 21292 21293
all 21294
spec 74 275 2266
spec 21295 1 21296
spec 21291 117 21297
subst 21272 21273 21238 21288 21298
refl 21269
law 21300
subst 21271 21263 21238 21299 21301
+ 1 21266
= 21267 21303
= 21265 1
+ 59 1059
+ 69 7630
= 21307 18035
refl 21306
law 21309
subst 21308 59 64 17262 21310
spec 15333 1 15334
spec 72 117 21312
subst 21305 21306 21237 21311 21313
refl 21264
law 21315
subst 21304 21262 21237 21314 21316
subst 21268 21269 21239 21302 21317
* 21234 1
+ 70 1849
= 21319 21320
* 140 1
+ 360 59
= 21322 21323
all 21324
spec 80 5 2266
spec 21325 275 21326
spec 21321 8547 21327
subst 21236 21264 21239 21318 21328
subst 21236 21239 21227 21261 21329
* 21232 118
* 21234 8594
= 21332 21319
refl 21331
law 21334
subst 21333 118 8547 20648 21335
* 1 8594
= 21229 21337
spec 15423 5 15424
refl 21228
law 21340
subst 21338 574 21232 21339 21341
subst 21231 21331 21233 21336 21342
subst 21231 21233 21227 21330 21343
subst 21230 21228 21227 21344 21341
+ 4060 1059
+ 64 21346
+ 891 21347
+ 1186 7630
+ 1359 21349
+ 11742 21350
= 21351 1
+ 891 21346
+ 64 21353
+ 11742 21349
+ 1359 21355
= 21356 15938
= 21355 1
+ 891 1059
+ 4060 21359
+ 11742 7630
+ 1186 21361
= 21362 4036
+ 11742 1
+ 1 11742
= 21364 21365
spec 15 891 2266
spec 21366 1059 21367
refl 21360
law 21369
subst 21363 21359 21225 21368 21370
+ 11742 4036
+ 1186 21364
= 21372 21373
+ 11769 8
+ 11769 1
+ 5 21376
= 21375 21377
all 21378
spec 34 891 2266
spec 21379 4060 21380
spec 21374 1059 21381
subst 21358 21360 21226 21371 21382
refl 21354
law 21384
subst 21357 21353 21226 21383 21385
+ 11742 15938
+ 1359 21364
= 21387 21388
spec 21379 64 21380
spec 21389 21346 21390
subst 21352 21354 21227 21386 21391
* 574 1
+ 1059 21393
+ 891 21394
+ 11742 21215
= 21396 21364
= 21215 1
+ 64 4060
+ 1059 21399
+ 1359 1186
+ 7630 21401
= 21402 1
+ 1059 4060
+ 64 21404
+ 7630 1186
+ 1359 21406
= 21407 15938
spec 18036 4060 18037
refl 21405
law 21410
subst 21408 21404 21346 21409 21411
spec 20671 4060 20672
subst 21403 21405 21347 21412 21413
= 21215 17203
= 21214 1
* 21232 1
* 21234 5
= 21418 1
+ 59 1588
+ 69 9129
= 21421 1
+ 64 1588
+ 1359 9129
= 21424 15938
refl 21423
law 21426
subst 21425 1588 4060 15771 21427
= 21421 15775
refl 21420
law 21430
subst 21429 59 64 17262 21431
subst 21422 21423 21399 21428 21432
spec 21321 1 21327
subst 21419 21420 21399 21433 21434
= 21214 64
refl 21393
law 21437
subst 21436 574 21232 21339 21438
subst 21416 21417 21399 21435 21439
refl 21394
law 21441
subst 21415 21393 21399 21440 21442
subst 21398 21400 21347 21414 21443
refl 21395
law 21445
subst 21397 21394 21347 21444 21446
+ 1 21215
= 21216 21448
+ 1460 21394
refl 21450
law 21451
subst 21449 1460 891 21279 21452
subst 21224 21395 21348 21447 21453
subst 21224 21348 21227 21392 21454
subst 21224 21227 21228 21345 21455
subst 21218 118 17 21223 21456
subst 21208 574 132 21213 21457
mp 21204 21205 21458
intro 21459
mp 21201 2266 21460
intro 21461
gen 21462
mp 121 2266 21463
intro 21464
dne 21465
mp 21197 2266 21466
intro 21467
gen 21468
mp 136 2266 21469
intro 21470
dne 21471
intro 21472
intro 21473
gen 21474
gen 21475
gen 21476
gen 21477
mp 163 21193 21478
intro 21479
+ 8515 1
= 21481 138
imp 21482 89
all 21483
imp 21484 89
+ 1463 1
= 21486 8515
imp 21487 89
all 21488
imp 21489 89
+ 8515 8
= 21491 138
spec 21488 8 2266
+ 1463 18
= 21494 8547
+ 15114 1
= 21494 21496
= 21494 1
+ 5 8571
+ 1 21499
+ 574 118
+ 15114 8594
= 1 21502
= 21502 1
+ 21232 8547
+ 21234 20570
= 21506 1
+ 1 8571
+ 5 21508
spec 32 8571 15560
+ 275 8547
+ 5 21511
+ 611 20570
+ 17 21513
= 21514 25
= 21513 1
+ 1 8515
+ 5 1463
= 21518 8
spec 15423 117 15424
refl 21517
law 21521
subst 21519 8515 8571 21520 21522
+ 618 8
+ 5 3625
= 21524 21525
all 21526
spec 34 275 2266
spec 21527 1 21528
spec 8539 117 21529
subst 21516 21517 21508 21523 21530
refl 21512
law 21532
subst 21515 21511 21508 21531 21533
+ 21234 1
+ 17 1798
= 21535 21536
spec 15225 275 15226
spec 21537 8547 21538
subst 21507 21512 21509 21534 21539
subst 21507 21509 21500 21510 21540
+ 21232 118
+ 21234 8594
= 21543 21535
refl 21542
law 21545
subst 21544 118 8547 20648 21546
+ 1 8594
= 21502 21548
refl 21501
law 21550
subst 21549 574 21232 21339 21551
subst 21504 21542 21505 21547 21552
subst 21504 21505 21500 21541 21553
subst 21503 21501 21500 21554 21551
+ 8571 13
+ 132 611
+ 21557 15276
= 21558 1
+ 1 21232
+ 117 21560
+ 5 21234
+ 132 21562
= 21563 1
+ 117 21232
+ 1 21565
+ 132 21234
+ 5 21567
= 21568 8
+ 132 25
= 21570 21145
spec 15700 5 15701
spec 21571 275 21572
refl 21566
law 21574
subst 21569 21565 21499 21573 21575
spec 8580 21232 15708
subst 21564 21566 21500 21576 21577
+ 275 13
+ 117 21579
+ 611 15276
+ 132 21581
= 21582 133
= 21581 1
+ 1 574
+ 5 15114
= 21586 8
refl 21585
law 21588
subst 21587 574 21232 21339 21589
spec 8539 5 21529
subst 21584 21585 21560 21590 21591
refl 21580
law 21593
subst 21583 21579 21560 21592 21594
+ 21557 1
+ 132 1798
= 21596 21597
+ 574 1
= 21599 15697
all 21600
spec 23 117 2266
spec 21601 275 21602
spec 21598 13 21603
subst 21559 21580 21561 21595 21604
subst 21559 21561 21500 21578 21605
+ 8571 8
+ 21557 18
= 21608 21596
refl 21607
law 21610
subst 21609 8 13 15502 21611
+ 1 18
= 21494 21613
refl 21491
law 21615
subst 21614 8515 8571 21520 21616
subst 21498 21607 21556 21612 21617
subst 21498 21556 21500 21606 21618
subst 21498 21500 21501 21555 21619
subst 21497 118 17 21223 21620
subst 21495 574 132 21213 21621
mp 21492 21493 21622
intro 21623
mp 21490 2266 21624
intro 21625
gen 21626
mp 121 2266 21627
intro 21628
dne 21629
mp 21485 2266 21630
intro 21631
gen 21632
mp 136 2266 21633
intro 21634
dne 21635
intro 21636
intro 21637
gen 21638
gen 21639
gen 21640
gen 21641
mp 150 21480 21642
intro 21643
= 8578 17
spec 3042 8 2266
+ 275 18
= 21647 1
= 21647 13
= 1 12842
subst 21650 8594 117 2266 12960
subst 4995 117 8594 21651 11557
+ 1 20570
+ 12842 5
= 1 21654
= 21654 1
+ 13124 5
= 21657 1
+ 5 2574
spec 32 132 15560
+ 17 574
= 21661 25
spec 3083 1 3084
refl 8579
law 21664
subst 21662 133 2574 21663 21665
+ 13124 1
+ 17 1649
= 21667 21668
spec 15225 132 15226
spec 21669 1 21670
subst 21658 8579 21659 21666 21671
subst 21658 21659 21653 21660 21672
= 21654 13
spec 3083 5 3084
refl 8595
law 21676
subst 21674 8594 20570 21675 21677
subst 21656 21167 21653 21673 21678
subst 21655 8595 21653 21679 21677
+ 132 13
+ 275 15276
= 21682 1
+ 5 12842
= 21684 8
refl 21548
law 21686
subst 21685 8594 20570 21675 21687
spec 8540 1 8541
spec 15699 5 21689
subst 21683 21548 21653 21688 21690
= 21647 1649
refl 8578
law 21693
subst 21692 8 13 15502 21694
subst 21648 21681 21653 21691 21695
subst 21648 21653 8595 21680 21696
subst 21649 8594 117 21652 21697
subst 21648 118 17 21223 21698
mp 21645 21646 21699
intro 21700
mp 3044 2266 21701
intro 21702
gen 21703
mp 121 2266 21704
intro 21705
dne 21706
mp 1634 2266 21707
intro 21708
gen 21709
mp 121 2266 21710
intro 21711
dne 21712
intro 21713
intro 21714
gen 21715
gen 21716
gen 21717
mp 131 21644 21718
intro 21719
= 10193 1
spec 111 0 2266
= 8279 1
subst 21723 5 1 2266 17772
mp 21721 21722 21724
intro 21725
intro 21726
gen 21727
gen 21728
mp 116 21720 21729
intro 21730
= 2265 198
spec 105 51 2266
= 1 6
subst 21734 198 318 10215 20961
subst 10190 318 198 21735 10187
mp 21732 21733 21736
intro 21737
gen 21738
mp 108 21731 21739
intro 21740
spec 100 1 2266
spec 3 1 2266
mp 3 21742 21743
intro 21744
gen 21745
mp 103 21741 21746
intro 21747
= 10191 1
spec 95 0 2266
mp 21749 21750 10197
intro 21751
gen 21752
mp 98 21748 21753
intro 21754
spec 90 1 2266
mp 56 21756 10208
intro 21757
gen 21758
mp 93 21755 21759
intro 21760
* 69 198
* 17 226
= 21762 21763
imp 84 21764
all 21765
* 59 0
* 1 0
* 5 21768
= 21767 21769
ind 84
* 69 0
= 21772 1
= 5363 70
= 1 3111
mul0 1
law 21776
refl 21768
law 21778
subst 21775 21768 0 21777 21779
refl 3111
law 21781
subst 21774 0 21768 21780 21782
= 1 5363
subst 21784 3111 0 3113 21782
subst 2566 3111 21769 21783 21785
mul0 59
law 21787
subst 21773 0 21769 21786 21788
mp 21770 21771 21789
* 452 6
= 21791 1
+ 82 69
* 452 5
+ 21794 452
= 21795 1
+ 83 69
+ 18431 452
= 21798 1
+ 59 5
* 17 21800
+ 69 17
* 117 21802
= 21803 360
= 1 20544
mulS 5 1
law 21806
refl 226
law 21808
subst 21805 226 21800 21807 21809
refl 21801
law 21811
subst 21804 21800 226 21810 21812
= 1 21803
+ 69 1
* 117 21815
+ 18431 360
= 21816 21817
spec 16114 59 16115
spec 21818 5 21819
subst 21814 21801 21797 21820 21812
subst 21799 21801 21763 21813 21821
= 21795 17558
refl 21793
law 21824
subst 21823 82 83 2266 21825
subst 21796 21797 21763 21822 21826
mulS 69 1
law 21828
subst 21792 21793 21763 21827 21829
intro 21830
gen 21831
mp 21766 21790 21832
gen 21833
gen 21834
mp 87 21761 21835
intro 21836
+ 117 17
* 21838 5
= 21839 1
* 1 18
* 5 21838
= 21842 1
+ 1684 64
+ 1059 1359
= 21845 1
+ 70 64
+ 153 1359
= 21848 5315
spec 66 1 2266
spec 65 5 21850
refl 21847
law 21852
subst 21849 64 59 21851 21853
= 21845 20624
spec 65 17 21850
refl 21844
law 21857
subst 21855 1684 70 21856 21858
subst 21846 21847 77 21854 21859
* 5 118
+ 1059 59
= 21861 21862
spec 73 17 15369
spec 21863 5 21864
subst 21843 21844 77 21860 21865
* 21838 1
* 1 21838
= 21867 21868
spec 66 18 2266
spec 21869 1 21870
subst 21840 21841 77 21866 21871
gen 21872
gen 21873
gen 21874
mp 81 21837 21875
intro 21876
* 17 20749
+ 69 225
= 21878 21879
imp 72 21880
all 21881
* 5 10191
+ 59 3111
= 21883 21884
ind 72
* 17 10193
= 21887 1
+ 59 0
+ 69 0
= 21890 21815
refl 21889
law 21892
subst 21891 0 3111 21785 21893
= 1 21890
add0 59
law 21896
subst 21895 21889 59 21897 21893
subst 3110 21889 21884 21894 21898
= 21887 70
refl 21883
law 21901
subst 21900 10191 1 10197 21902
subst 21888 59 21884 21899 21903
mp 21885 21886 21904
* 117 20764
= 21906 1
* 17 9
* 117 20762
= 21909 1
+ 68 17
* 117 18
+ 21912 117
= 21913 1
+ 71 17
+ 452 153
+ 21916 117
= 21917 1
+ 70 17
+ 69 21919
+ 153 117
+ 452 21921
+ 452 1
= 21922 21923
mulS 17 1
law 21925
subst 20465 225 21919 21926 20467
refl 21920
law 21928
subst 21924 21919 225 21927 21929
+ 21916 1
+ 452 5315
= 21931 21932
+ 7628 5
+ 21934 1
+ 7628 8
= 21935 21936
all 21937
spec 23 69 2266
spec 21938 70 21939
spec 21933 17 21940
subst 21918 21920 21879 21930 21941
= 21913 8547
refl 21911
law 21944
subst 21943 68 71 2266 21945
subst 21914 21915 21879 21942 21946
mulS 17 8
law 21948
subst 21910 21911 21879 21947 21949
= 21906 360
refl 21878
law 21952
subst 21951 20749 9 20767 21953
subst 21907 21908 21879 21950 21954
intro 21955
gen 21956
mp 21882 21905 21957
gen 21958
gen 21959
mp 75 21877 21960
intro 21961
= 226 19289
imp 65 21963
all 21964
= 21768 48
ind 65
= 3111 1
subst 5300 48 0 5298 5302
subst 21968 0 48 21969 21777
mp 21966 21967 21970
= 20544 1
= 21802 1
+ 64 5
* 6 17
= 1 21975
spec 62 1 2266
spec 61 5 21977
refl 19289
law 21979
subst 21976 19289 21974 21978 21980
= 21802 42
refl 21800
law 21983
subst 21982 59 64 2266 21984
subst 21973 21974 19289 21981 21985
subst 21972 21800 19289 21986 21807
intro 21987
gen 21988
mp 21965 21971 21989
gen 21990
mp 67 21962 21991
intro 21992
* 6 198
+ 226 198
= 21994 21995
imp 61 21996
all 21997
+ 21768 0
= 19408 21999
ind 61
= 19412 1
+ 3111 0
= 1 22003
add0 21768
law 22005
refl 21999
law 22007
subst 22004 21999 21768 22006 22008
subst 2566 21768 21999 22009 21780
subst 22002 0 21999 22010 19416
mp 22000 22001 22011
* 173 6
= 22013 1
+ 18000 173
= 22015 1
+ 60 6
+ 69 5
+ 22018 173
= 22019 1
+ 60 5
s 22021
+ 22018 17
s 22023
= 22024 1
+ 21800 1
s 22026
+ 21802 5
s 22028
= 22029 1
+ 21800 198
+ 21802 6
= 22032 20986
refl 22031
law 22034
subst 22033 21800 226 21810 22035
= 1 22032
addS 21800 1
law 22038
subst 22037 22031 22027 22039 22035
subst 22030 22031 21995 22036 22040
= 22024 198
+ 22018 1
+ 21815 5
= 22043 22044
+ 544 1
+ 21923 5
= 22046 22047
all 22048
spec 29 59 2266
spec 22049 1 22050
spec 22045 5 22051
refl 22022
law 22053
subst 22042 22021 22026 22052 22054
subst 22025 22027 21995 22041 22055
addS 60 5
law 22057
subst 22020 22022 21995 22056 22058
= 22015 20989
subst 22060 58 60 2266 19534
subst 22016 22017 21995 22059 22061
mulS 6 1
law 22063
subst 22014 19532 21995 22062 22064
intro 22065
gen 22066
mp 21998 22012 22067
gen 22068
mp 63 21993 22069
intro 22070
* 51 198
= 22072 198
imp 56 22073
all 22074
* 51 0
= 22076 0
ind 56
mul0 51
law 22079
mp 22077 22078 22080
* 51 6
= 22082 1
+ 55 51
+ 241 51
= 22085 1
+ 55 0
s 22087
+ 241 0
s 22089
= 22090 1
subst 10207 55 1 2266 10210
= 22090 198
add0 55
law 22094
refl 22088
law 22096
subst 22093 22087 55 22095 22097
subst 22091 10175 198 22092 22098
addS 55 0
law 22100
subst 22086 22088 198 22099 22101
mulS 51 1
law 22103
subst 22083 22084 198 22102 22104
intro 22105
gen 22106
mp 22075 22081 22107
mp 57 22071 22108
intro 22109
= 3141 1
+ 21768 1
+ 3111 5
= 22113 1
= 22113 13
refl 22112
law 22116
subst 22115 21768 0 21777 22117
subst 22114 2 1 21743 22118
mulS 1 0
law 22120
subst 22111 22112 1 22119 22121
gen 22122
mp 54 22110 22123
intro 22124
* 0 198
= 22126 0
imp 49 22127
all 22128
* 0 0
= 22130 0
ind 49
mul0 0
law 22133
mp 22131 22132 22134
* 0 6
= 22136 1
+ 48 0
+ 5299 0
= 22139 1
add0 48
law 22141
subst 22140 48 0 2266 22142
mulS 0 1
law 22144
subst 22137 22138 0 22143 22145
intro 22146
gen 22147
mp 22129 22135 22148
mp 50 22125 22149
intro 22150
= 118 25
imp 22152 5831
= 133 8
imp 22154 5569
all 22155
spec 40 17 2266
spec 22156 5 22157
spec 22153 1 22158
= 140 1
= 21042 1
spec 14 5 10186
subst 22161 13 8 22162 2266
subst 22160 42 8 22163 21078
mp 36 22159 22164
intro 22165
gen 22166
gen 22167
gen 22168
mp 47 22151 22169
intro 22170
+ 17 198
= 22172 20749
imp 22173 37
imp 38 22174
all 22175
= 10193 10191
imp 22177 109
ind 38
subst 21723 10191 1 10197 2266
subst 3140 10193 1 22180 21001
intro 22181
mp 22178 22179 22182
= 21037 9
inj 25 8
law 22185
+ 117 6
= 22187 1
subst 22188 20749 9 20767 2266
= 1 22187
addS 17 1
law 22191
refl 22172
law 22193
subst 22190 22172 21037 22192 22194
subst 21040 22172 9 22189 22195
mp 22184 22186 22196
mp 36 2266 22197
intro 22198
intro 22199
gen 22200
mp 22176 22183 22201
gen 22202
gen 22203
mp 41 22171 22204
intro 22205
+ 117 18
= 22207 1
+ 21838 5
= 22209 1
+ 15276 1
+ 17 117
+ 22212 1
= 22213 15965
spec 15225 17 15226
spec 22214 1 22215
= 22209 13
spec 8548 5 8549
refl 19
law 22219
subst 22217 18 15276 22218 22220
subst 22210 22211 31 22216 22221
= 1 22209
+ 21838 1
= 22224 15964
spec 8597 5 8598
spec 22225 1 22226
subst 22223 19 20 22227 22220
subst 22208 19 31 22222 22228
gen 22229
gen 22230
gen 22231
mp 35 22206 22232
intro 22233
+ 17 13
+ 140 17
= 1 22236
spec 8597 1 8598
spec 15224 5 22238
refl 26
law 22240
subst 22237 26 22235 22239 22241
= 22207 118
refl 20
law 22244
subst 22243 8 13 15502 22245
subst 22208 22235 26 22242 22246
subst 22210 20 26 22247 22227
gen 22248
gen 22249
gen 22250
mp 30 22234 22251
intro 22252
+ 18 198
+ 17 20749
= 22254 22255
imp 21 22256
all 22257
+ 8 0
+ 5 10191
= 22259 22260
ind 21
+ 18 0
= 22263 1
= 18 25
= 1 10193
refl 10191
law 22267
subst 22266 10191 1 10197 22268
refl 8
law 22270
subst 22265 1 10191 22269 22271
add0 8
law 22273
subst 22264 8 22260 22272 22274
mp 22261 22262 22275
+ 21838 6
= 22277 1
s 19
s 22209
= 22280 1
s 20
s 22207
= 22283 1
+ 17 9
+ 117 20762
= 22286 118
refl 22285
law 22288
subst 22287 9 20749 20770 22289
= 1 22286
addS 17 8
law 22292
subst 22291 22285 22282 22293 22289
subst 22284 22285 22255 22290 22294
= 22280 198
refl 22279
law 22297
subst 22296 19 20 2266 22298
subst 22281 22282 22255 22295 22299
addS 18 1
law 22301
subst 22278 22279 22255 22300 22302
intro 22303
gen 22304
mp 22258 22276 22305
gen 22306
gen 22307
mp 24 22253 22308
intro 22309
= 20749 17743
imp 14 22311
all 22312
= 10191 2
ind 14
+ 0 5
= 1 22316
refl 2
law 22318
subst 22317 2 1 21743 22319
subst 21721 1 2 22320 10197
mp 22314 22315 22321
s 13
= 1 17746
spec 11 1 2266
spec 10 5 22325
subst 22324 17743 22323 22326 17793
= 20762 198
refl 9
law 22329
subst 22328 8 13 2266 22330
subst 20763 22323 17743 22327 22331
subst 20997 9 17743 22332 20767
intro 22333
gen 22334
mp 22313 22322 22335
gen 22336
mp 16 22310 22337
intro 22338
+ 6 198
s 20749
= 22340 22341
imp 10 22342
all 22343
+ 198 0
= 22345 10192
ind 10
+ 6 0
= 22348 1
subst 20942 1 10191 22269 20961
add0 198
law 22351
subst 22349 198 10192 22350 22352
mp 22346 22347 22353
+ 173 6
= 22355 1
s 7
s 17749
= 22358 1
s 9
s 20762
= 22361 198
refl 22360
law 22363
subst 22362 9 20749 20770 22364
= 22358 198
refl 22357
law 22367
subst 22366 7 9 2266 22368
subst 22359 22360 22341 22365 22369
addS 6 1
law 22371
subst 22356 22357 22341 22370 22372
intro 22373
gen 22374
mp 22344 22354 22375
gen 22376
mp 12 22339 22377
intro 22378
+ 0 198
= 22380 198
imp 3 22381
all 22382
+ 0 0
= 22384 0
ind 3
add0 0
law 22387
mp 22385 22386 22388
+ 0 6
= 22390 1
s 2
s 22316
= 22393 198
refl 22392
law 22395
subst 22394 2 1 2266 22396
addS 0 1
law 22398
subst 22391 22392 198 22397 22399
intro 22400
gen 22401
mp 22383 22389 22402
mp 4 22379 22403"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 11
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 10
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 14
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 10 result11
    (link Peanis.Theory.pa target part11.rest 14 result12
    (link Peanis.Theory.pa target part12.rest 1 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((n0 = 0) → False) → ((∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → (((((n0 = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((n0 + (Nat.succ 0)) = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = (n0 + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((n0 + (Nat.succ 0)) = 0) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n2))))) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((n0 = 0) → False) → ((∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ 0))) → (n1 = 0)) ∧ (((n0 = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n0)) ∧ (∃ n4 : Nat, (((Nat.succ n0) + n4) = (n3 * (Nat.succ (Nat.succ 0)))))))))))) → ((∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ ((((n0 + (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = (n0 + (Nat.succ 0))))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0)))) → ((((n0 + (Nat.succ 0)) = 0) → False) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) * n4) = n3)) → False))))))) → (n1 = n2))))) → False))) :=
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
