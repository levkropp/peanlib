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
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
v n3
+ 26 3
= 27 1
imp 28 7
all 29
imp 30 7
= 5 0
imp 31 32
= 12 0
imp 34 32
* 1 5
s 36
= 4 37
imp 38 7
all 39
imp 40 7
* 3 37
+ 42 1
= 12 43
imp 44 7
all 45
imp 46 7
imp 47 7
imp 41 48
imp 49 7
s 12
+ 51 3
v n7
= 52 53
imp 54 7
all 55
imp 56 7
s 5
+ 58 3
* 51 26
s 60
= 59 61
imp 62 7
all 63
imp 64 7
v n4
* 3 61
+ 67 5
= 66 68
imp 69 7
all 70
imp 71 7
imp 72 7
imp 65 73
imp 74 7
v n8
* 5 76
s 77
+ 78 3
s 51
* 80 26
s 81
= 79 82
imp 83 7
all 84
imp 85 7
* 3 82
+ 87 77
= 66 88
imp 89 7
all 90
imp 91 7
imp 92 7
imp 86 93
imp 94 7
imp 75 95
imp 57 96
all 97
all 98
s 26
+ 100 3
v n5
s 102
* 103 5
s 104
= 101 105
imp 106 7
all 107
imp 108 7
* 3 105
+ 110 26
= 12 111
imp 112 7
all 113
imp 114 7
imp 115 7
imp 109 116
imp 117 7
imp 118 7
imp 99 119
imp 120 7
imp 121 7
imp 50 122
imp 123 7
imp 124 7
all 125
imp 126 7
imp 127 7
all 128
imp 129 7
* 3 5
= 131 26
imp 132 7
imp 130 133
imp 134 7
imp 135 7
all 136
imp 137 7
= 4 26
imp 139 7
all 140
imp 141 7
imp 34 7
* 26 3
= 144 5
imp 145 7
all 146
imp 147 7
imp 148 7
imp 143 149
imp 142 150
imp 151 7
imp 138 152
imp 153 7
imp 154 7
imp 35 155
imp 156 7
imp 157 7
imp 33 158
imp 159 7
imp 160 7
all 161
imp 162 7
imp 163 17
all 164
imp 25 165
all 166"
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
= 174 51
imp 1705 89
all 1706
imp 1707 89
imp 1708 292
all 1709
all 1710
* 236 5
s 1712
= 742 1713
imp 1714 89
all 1715
imp 1716 89
* 1 1713
+ 1718 117
= 17 1719
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
imp 1717 1724
imp 1725 89
imp 1726 89
imp 1711 1727
imp 1728 89
imp 1729 89
imp 252 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
all 1738
= 237 5
imp 1740 89
all 1741
imp 1742 89
imp 1047 1408
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1224 1472
imp 1470 1749
imp 1750 89
imp 1748 1751
imp 1752 89
imp 1753 89
imp 1407 1754
imp 1755 89
imp 1756 89
imp 1457 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 970
all 1763
imp 1743 1764
all 1765
hyp
spec 1765 1 1767
imp 970 89
= 1 5
imp 1769 1770
imp 361 1771
all 1772
imp 1773 89
imp 1743 1774
mp 1743 1767 1767
intro 1776
intro 1777
mp 1775 1767 1778
intro 1779
dne 1780
mp 1743 1768 1781
intro 1782
gen 1783
intro 1784
imp 1708 942
all 1786
all 1787
= 639 1713
imp 1789 89
all 1790
imp 1791 89
+ 1718 132
= 17 1793
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 1792 1798
imp 1799 89
imp 1800 89
imp 1788 1801
imp 1802 89
imp 1803 89
imp 252 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1708 850
all 1813
all 1814
+ 640 1
= 1816 1713
imp 1817 89
all 1818
imp 1819 89
+ 1718 272
= 17 1821
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
imp 1820 1826
imp 1827 89
imp 1828 89
imp 1815 1829
imp 1830 89
imp 1831 89
imp 252 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1340 1405
= 64 132
imp 1842 89
imp 1214 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1377 1423
imp 1417 1849
imp 1850 89
imp 1848 1851
imp 1852 89
imp 1853 89
imp 1841 1854
imp 1855 89
imp 1856 89
imp 1406 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 970
imp 1840 1863
imp 1708 1017
all 1865
all 1866
imp 1867 1801
imp 1868 89
imp 1869 89
imp 252 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1697 970
imp 1878 1879
all 1880
imp 1203 1072
imp 1882 89
imp 1883 89
imp 252 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1576 1408
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1224 1588
imp 1542 1898
imp 1899 89
imp 1897 1900
imp 1901 89
imp 1902 89
imp 1407 1903
imp 1904 89
imp 1905 89
imp 1561 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 1612
imp 1892 1912
all 1913
all 1914
imp 1470 1915
spec 1703 5 1767
spec 1916 51 1917
mp 1677 1918 1767
spec 1881 5 1919
spec 1864 1 1920
spec 1738 5 1767
mp 1812 1921 1922
mp 1762 1923 1767
intro 1924
gen 1925
intro 1926
gen 1927
mp 1766 1785 1928
intro 1929
imp 1788 1727
imp 1931 89
imp 1932 89
imp 252 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
spec 56 1 1767
* 117 132
s 1943
+ 1944 1
= 1945 1713
imp 1946 89
all 1947
imp 1948 89
+ 1718 1943
= 17 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1949 1955
imp 1956 89
imp 1957 89
imp 1788 1958
imp 1959 89
imp 1960 89
imp 252 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 969 1969
spec 907 1 1767
spec 906 0 1971
spec 1970 51 1972
spec 307 1 1767
mp 307 1973 1974
subst 1941 55 1 1942 1975
gen 1976
mp 1739 1930 1977
intro 1978
imp 1576 1843
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1377 1588
imp 1542 1985
imp 1986 89
imp 1984 1987
imp 1988 89
imp 1989 89
imp 1841 1990
imp 1991 89
imp 1992 89
imp 1561 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
= 1 117
imp 1998 1999
imp 1404 1223
imp 1405 1223
imp 1173 1357
imp 2003 89
imp 2004 89
imp 252 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
= 52 17
imp 2014 89
imp 2013 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 1405 89
= 1418 51
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2021 2026
imp 1417 2027
imp 2028 89
imp 2020 2029
imp 2030 89
imp 2031 89
imp 2002 2032
imp 2033 89
imp 2034 89
imp 2001 2035
imp 2036 89
imp 1338 1340
imp 1223 1340
imp 1313 1408
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 1686
imp 2045 89
imp 2046 89
imp 2039 2047
imp 2048 89
imp 2049 89
imp 2038 2050
imp 2051 89
+ 596 1
= 2053 51
imp 2054 89
all 2055
imp 2056 89
imp 2057 1405
v n12
* 5 2059
s 2060
+ 2061 1
= 2062 278
imp 2063 89
all 2064
imp 2065 89
+ 283 2060
= 132 2067
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
imp 2066 2072
imp 2073 89
imp 271 2074
imp 1001 2075
all 2076
all 2077
imp 2078 1036
imp 2079 89
imp 2080 89
imp 252 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 1578
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
= 237 596
imp 2095 89
all 2096
imp 2097 89
* 596 1
= 2099 5
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
imp 1543 2104
imp 2098 2105
imp 2106 89
imp 2094 2107
imp 2108 89
imp 2109 89
imp 1562 2110
imp 2111 89
imp 2112 89
imp 2058 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
= 1 132
imp 2118 2119
all 2120
imp 2052 2121
+ 767 1
= 2123 51
imp 2124 89
all 2125
imp 2126 89
imp 2127 1405
= 272 0
imp 2129 1405
v n13
* 5 2131
s 2132
+ 2133 1
= 2134 278
imp 2135 89
all 2136
imp 2137 89
+ 283 2132
= 132 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2138 2144
imp 2145 89
imp 271 2146
imp 1001 2147
all 2148
all 2149
imp 2150 1036
imp 2151 89
imp 2152 89
imp 252 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
= 64 589
imp 2162 89
imp 2161 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
= 237 767
imp 2169 89
all 2170
imp 2171 89
imp 2129 89
* 767 1
= 2174 5
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 2173 2179
imp 2172 2180
imp 2181 89
imp 2168 2182
imp 2183 89
imp 2184 89
imp 2130 2185
imp 2186 89
imp 2187 89
imp 2128 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 1612
all 2194
imp 1995 2195
all 2196
imp 2089 1408
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 1224 2104
imp 2098 2203
imp 2204 89
imp 2202 2205
imp 2206 89
imp 2207 89
imp 1407 2208
imp 2209 89
imp 2210 89
imp 2058 2211
imp 2212 89
+ 800 1
= 2214 51
imp 2215 89
all 2216
imp 2217 89
imp 2218 1405
v n14
* 5 2220
s 2221
+ 2222 1
= 2223 278
imp 2224 89
all 2225
imp 2226 89
+ 283 2221
= 132 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 2227 2233
imp 2234 89
imp 271 2235
imp 1001 2236
all 2237
all 2238
imp 2239 1036
imp 2240 89
imp 2241 89
imp 252 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 1578
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
= 237 800
imp 2256 89
all 2257
imp 2258 89
* 800 1
= 2260 5
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
imp 1543 2265
imp 2259 2266
imp 2267 89
imp 2255 2268
imp 2269 89
imp 2270 89
imp 1562 2271
imp 2272 89
imp 2273 89
imp 2219 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 1612
all 2280
imp 2213 2281
all 2282
all 2283
spec 1618 117 1767
spec 2284 5 2285
spec 2197 17 2286
spec 2122 51 2287
imp 196 1340
imp 1313 1647
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
= 1273 51
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 197 2299
imp 1238 2300
imp 2301 89
imp 2294 2302
imp 2303 89
imp 2304 89
imp 2289 2305
imp 2306 89
imp 2307 89
imp 2038 2308
imp 2309 89
imp 2013 2310
imp 1238 2311
imp 760 1255
all 2313
all 2314
imp 2315 854
imp 2316 89
imp 2317 89
imp 252 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 1576 1647
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
= 1544 51
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
imp 197 2336
imp 1542 2337
imp 2338 89
imp 2331 2339
imp 2340 89
imp 2341 89
imp 1645 2342
imp 2343 89
imp 2344 89
imp 1561 2345
imp 2346 89
imp 2326 2347
imp 1542 2348
all 2349
spec 1672 117 1767
spec 2350 17 2351
spec 2312 5 2352
mp 1417 2353 1767
mp 1083 2354 1767
mp 2037 2288 2355
spec 2000 1 2356
mp 1697 2357 1767
intro 2358
intro 2359
gen 2360
gen 2361
intro 2362
gen 2363
gen 2364
mp 1704 1979 2365
intro 2366
= 237 51
imp 2368 89
all 2369
imp 2370 89
spec 186 51 1767
imp 712 1743
imp 1417 2373
imp 113 1743
imp 1677 2375
all 2376
spec 130 236 1767
spec 2377 17 2378
spec 2374 51 2379
mp 1470 2380 1767
mp 1456 2381 1767
mp 2371 2372 2382
intro 2383
dne 2384
intro 2385
mp 1457 1767 2386
= 0 1
imp 2388 89
imp 322 2389
spec 194 0 1767
spec 2390 1 2391
imp 1047 322
imp 1119 322
all 2394
spec 1623 17 1767
= 309 236
imp 2397 89
all 2398
imp 2399 89
imp 1743 322
imp 2400 2401
imp 113 322
imp 318 2403
all 2404
spec 130 51 1767
spec 2405 236 2406
spec 2402 17 2407
spec 107 51 1767
mp 2400 2408 2409
mp 1470 2410 1767
mp 570 2396 2411
spec 2395 5 2412
spec 2393 1 2413
mp 865 2414 1767
mp 322 2392 2415
refl 1
law 2417
subst 1770 1 0 1767 2418
mp 2388 2416 2419
intro 2420
mp 196 2421 1767
intro 2422
dne 2423
intro 2424
mp 1645 1767 2425
imp 53 89
imp 865 2427
imp 2428 89
spec 1650 1 1767
mp 865 1767 1767
spec 53 1 1767
mp 53 2431 2432
intro 2433
mp 2429 2430 2434
intro 2435
mp 1652 1767 2436
= 17 51
= 51 17
= 51 1
imp 2440 89
imp 1743 2441
spec 194 51 1767
spec 2442 17 2443
mp 1470 2444 1767
refl 17
law 2446
subst 1999 17 51 1767 2447
mp 2439 2445 2448
intro 2449
spec 1643 17 1767
mp 1656 2451 1767
mp 2438 2450 2452
intro 2453
intro 2454
intro 2455
mp 1659 2437 2456
intro 2457
mp 1662 2426 2458
intro 2459
mp 1665 2387 2460
intro 2461
intro 2462
intro 2463
gen 2464
gen 2465
gen 2466
mp 1673 2367 2467
intro 2468
spec 1637 1 1767
spec 1636 51 2470
mp 1642 2471 1767
spec 92 1 1767
mp 92 2472 2473
intro 2474
gen 2475
mp 1644 2469 2476
intro 2477
= 17 1
imp 357 2479
imp 126 2480
spec 219 5 1767
spec 2481 1 2482
imp 197 126
imp 921 2484
spec 1627 5 1767
spec 2485 1 2486
mp 917 2487 1767
mp 197 2488 1767
mp 113 2483 2489
spec 1627 1 1767
spec 1626 5 2491
mp 361 2492 1767
mp 2021 2493 1767
mp 209 2490 2494
mp 109 1767 2495
intro 2496
refl 5
law 2498
subst 1612 5 0 1767 2499
subst 109 0 5 2500 1767
intro 2501
= 48 17
imp 2503 89
all 2504
imp 2505 89
spec 1633 5 1767
subst 493 1 0 1767 1767
mp 2506 2507 2508
mp 1405 2502 2509
subst 1770 1 5 2510 2418
mp 109 1767 2511
intro 2512
mp 197 2497 2513
intro 2514
dne 2515
mp 109 1767 2516
intro 2517
subst 2479 0 1 2419 1767
intro 2519
spec 1633 1 1767
subst 361 5 0 1767 1767
mp 1632 2521 2522
mp 196 2520 2523
mp 109 1767 2524
intro 2525
mp 2021 2518 2526
intro 2527
dne 2528
intro 2529
intro 2530
gen 2531
gen 2532
mp 1638 2478 2533
intro 2534
spec 49 1 1767
* 0 5
= 1 2537
refl 48
law 2539
subst 2538 48 5 1767 2540
subst 2479 48 0 2536 2541
mp 1405 1767 2542
intro 2543
gen 2544
mp 1631 1767 2545
intro 2546
dne 2547
intro 2548
gen 2549
mp 1634 2535 2550
intro 2551
+ 153 1
= 2553 17
imp 2554 89
all 2555
imp 2556 89
= 118 153
imp 2558 89
all 2559
imp 2560 89
= 133 151
imp 2562 89
all 2563
imp 2564 89
= 152 5
imp 2566 89
all 2567
imp 2568 89
imp 2569 712
imp 2565 2570
= 1334 17
imp 2572 89
all 2573
imp 2574 89
= 1334 5
imp 2576 89
all 2577
imp 2578 89
imp 113 2579
imp 2575 2580
all 2581
spec 130 17 1767
spec 2582 70 2583
spec 2571 5 2584
* 132 5
= 133 2586
imp 2587 89
all 2588
imp 2589 89
imp 322 2590
spec 352 17 1767
spec 2591 1 2592
imp 2389 322
imp 102 2594
spec 215 0 1767
spec 2595 1 2596
spec 102 1 1767
mp 102 2597 2598
refl 0
law 2600
subst 196 0 1 1767 2601
mp 196 1767 2602
intro 2603
mp 2389 2599 2604
mp 322 2593 2605
mp 2561 2585 2606
= 153 1
imp 2608 2569
spec 115 70 1767
spec 2609 5 2610
mp 914 2611 1767
mp 2557 2607 2612
intro 2613
* 17 0
mul0 17
law 2616
= 153 331
refl 70
law 2619
subst 2618 1 0 1767 2620
subst 2608 2615 0 2617 2621
= 1 153
subst 2623 70 5 1767 2620
subst 2479 70 0 2622 2624
mp 1405 1767 2625
intro 2626
mp 197 2614 2627
mp 122 1767 2628
intro 2629
gen 2630
mp 916 1767 2631
intro 2632
dne 2633
intro 2634
intro 2635
gen 2636
gen 2637
mp 1628 2552 2638
intro 2639
imp 997 322
all 2641
imp 1621 2642
all 2643
imp 969 322
all 2645
ind 1621
imp 256 850
all 2648
all 2649
imp 2650 958
imp 2651 89
imp 2652 89
imp 252 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 970
spec 972 5 1767
spec 2662 1 2663
mp 969 2664 1767
subst 1770 1 51 2665 2418
spec 97 51 1767
subst 322 51 1 2666 2667
intro 2668
gen 2669
mp 2646 2647 2670
= 174 1286
imp 2672 89
all 2673
imp 2674 89
imp 2675 1017
all 2676
all 2677
s 640
* 2679 5
s 2680
= 742 2681
imp 2682 89
all 2683
imp 2684 89
* 1 2681
+ 2686 117
= 17 2687
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
imp 2685 2692
imp 2693 89
imp 2694 89
imp 2678 2695
imp 2696 89
imp 2697 89
imp 252 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
* 1 132
= 5 2707
imp 2708 89
imp 2013 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2706 2714
imp 870 1105
all 2716
all 2717
imp 2718 986
imp 2719 89
imp 2720 89
imp 252 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
* 1 272
= 5 2730
imp 2731 89
imp 1269 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2729 2737
all 2738
spec 1058 17 1767
spec 2739 5 2740
spec 2715 1 2741
mp 997 2742 1767
mp 1049 1767 1767
intro 2744
intro 2745
mp 1051 1767 2746
intro 2747
dne 2748
subst 1612 5 1048 2749 2499
spec 329 1 1767
spec 328 117 2751
imp 2013 322
spec 2753 1 1767
mp 1047 1767 1767
intro 2755
intro 2756
mp 1051 1767 2757
intro 2758
dne 2759
mp 1047 2754 2760
mp 322 2752 2761
mp 437 2762 1767
subst 322 1048 5 2750 2763
mp 318 1767 2764
intro 2765
gen 2766
mp 1054 2743 2767
intro 2768
dne 2769
intro 2770
gen 2771
intro 2772
gen 2773
mp 2644 2671 2774
intro 2775
gen 2776
mp 1624 2640 2777
intro 2778
= 5 117
imp 2057 1223
imp 2129 1223
imp 1170 2075
all 2783
all 2784
imp 2785 1357
imp 2786 89
imp 2787 89
imp 252 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
= 1369 589
imp 2797 89
imp 2796 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
= 2099 17
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
imp 2173 2808
imp 2098 2809
imp 2810 89
imp 2803 2811
imp 2812 89
imp 2813 89
imp 2782 2814
imp 2815 89
imp 2816 89
imp 2781 2817
imp 2818 89
imp 2057 1499
imp 2129 1499
= 174 1239
imp 2822 89
all 2823
imp 2824 89
imp 2825 2075
all 2826
all 2827
s 767
* 2829 5
s 2830
= 742 2831
imp 2832 89
all 2833
imp 2834 89
* 1 2831
+ 2836 117
= 17 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 2835 2842
imp 2843 89
imp 2844 89
imp 2828 2845
imp 2846 89
imp 2847 89
imp 252 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 2163
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2173 2104
imp 2098 2862
imp 2863 89
imp 2861 2864
imp 2865 89
imp 2866 89
imp 2821 2867
imp 2868 89
imp 2869 89
imp 2820 2870
imp 2871 89
= 17 132
imp 2872 2873
imp 2819 2874
imp 2127 1340
= 589 0
imp 2877 1340
imp 1282 2147
all 2879
all 2880
imp 2881 1302
imp 2882 89
imp 2883 89
imp 252 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
= 1048 596
imp 2893 89
imp 2892 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2877 89
= 2174 117
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2900 2905
imp 2172 2906
imp 2907 89
imp 2899 2908
imp 2909 89
imp 2910 89
imp 2878 2911
imp 2912 89
imp 2913 89
imp 2876 2914
imp 2915 89
imp 2877 1405
= 64 596
imp 2918 89
imp 2161 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2900 2179
imp 2172 2925
imp 2926 89
imp 2924 2927
imp 2928 89
imp 2929 89
imp 2917 2930
imp 2931 89
imp 2932 89
imp 2128 2933
imp 2934 89
imp 2935 1600
imp 2916 2936
all 2937
imp 2218 1499
= 596 0
imp 2940 1499
imp 2825 2236
all 2942
all 2943
imp 2944 2845
imp 2945 89
imp 2946 89
imp 252 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
= 1048 767
imp 2956 89
imp 2955 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2940 89
= 2260 117
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
imp 2963 2968
imp 2259 2969
imp 2970 89
imp 2962 2971
imp 2972 89
imp 2973 89
imp 2941 2974
imp 2975 89
imp 2976 89
imp 2939 2977
imp 2978 89
imp 2940 1405
= 64 767
imp 2981 89
imp 2250 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2963 2265
imp 2259 2988
imp 2989 89
imp 2987 2990
imp 2991 89
imp 2992 89
imp 2980 2993
imp 2994 89
imp 2995 89
imp 2219 2996
imp 2997 89
= 132 5
imp 2998 2999
imp 2979 3000
all 3001
all 3002
+ 1239 1
= 3004 51
imp 3005 89
all 3006
imp 3007 89
imp 3008 1340
= 767 0
imp 3010 1340
v n15
* 5 3012
s 3013
+ 3014 1
= 3015 278
imp 3016 89
all 3017
imp 3018 89
+ 283 3013
= 132 3020
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
imp 3019 3025
imp 3026 89
imp 271 3027
imp 1282 3028
all 3029
all 3030
imp 3031 1302
imp 3032 89
imp 3033 89
imp 252 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
= 1048 800
imp 3043 89
imp 3042 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
= 237 1239
imp 3050 89
all 3051
imp 3052 89
imp 3010 89
* 1239 1
= 3055 117
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3054 3060
imp 3053 3061
imp 3062 89
imp 3049 3063
imp 3064 89
imp 3065 89
imp 3011 3066
imp 3067 89
imp 3068 89
imp 3009 3069
imp 3070 89
imp 3008 1405
imp 3010 1405
imp 1001 3028
all 3074
all 3075
imp 3076 1036
imp 3077 89
imp 3078 89
imp 252 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
= 64 800
imp 3088 89
imp 3087 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
= 3055 5
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 3054 3099
imp 3053 3100
imp 3101 89
imp 3094 3102
imp 3103 89
imp 3104 89
imp 3073 3105
imp 3106 89
imp 3107 89
imp 3072 3108
imp 3109 89
imp 3110 1600
imp 3071 3111
all 3112
all 3113
all 3114
+ 1501 1
= 3116 51
imp 3117 89
all 3118
imp 3119 89
imp 3120 1340
v n16
* 5 3122
s 3123
+ 3124 1
= 3125 278
imp 3126 89
all 3127
imp 3128 89
+ 283 3123
= 132 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3129 3135
imp 3136 89
imp 271 3137
imp 1282 3138
all 3139
all 3140
imp 3141 1302
imp 3142 89
imp 3143 89
imp 252 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 1533
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
= 237 1501
imp 3158 89
all 3159
imp 3160 89
* 1501 1
= 3162 117
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 1543 3167
imp 3161 3168
imp 3169 89
imp 3157 3170
imp 3171 89
imp 3172 89
imp 1500 3173
imp 3174 89
imp 3175 89
imp 3121 3176
imp 3177 89
imp 3120 1405
imp 1001 3138
all 3180
all 3181
imp 3182 1036
imp 3183 89
imp 3184 89
imp 252 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 1578
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
= 3162 5
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
imp 1543 3203
imp 3161 3204
imp 3205 89
imp 3198 3206
imp 3207 89
imp 3208 89
imp 1562 3209
imp 3210 89
imp 3211 89
imp 3179 3212
imp 3213 89
imp 3214 1600
imp 3178 3215
all 3216
all 3217
all 3218
all 3219
spec 1607 272 1767
spec 3220 132 3221
spec 3115 5 3222
spec 3003 1 3223
spec 2938 117 3224
spec 2875 17 3225
mp 1599 3226 1767
mp 1560 3227 1767
mp 2780 1767 3228
intro 3229
gen 3230
mp 1610 1767 3231
intro 3232
dne 3233
intro 3234
gen 3235
intro 3236
gen 3237
gen 3238
gen 3239
gen 3240
mp 1619 2779 3241
intro 3242
imp 1497 89
= 25 132
imp 3245 89
all 3246
imp 3247 89
= 8 272
imp 3249 89
all 3250
imp 3251 89
= 132 1
imp 3252 3253
imp 2579 3254
spec 219 117 1767
spec 3255 5 3256
= 59 589
imp 3258 89
all 3259
imp 3260 89
imp 1531 3261
all 3262
imp 3263 1319
imp 1319 3263
imp 3265 89
imp 3264 3266
imp 1576 1577
all 3268
imp 2796 2162
all 3270
= 59 596
imp 3272 89
all 3273
imp 3274 89
imp 2856 3275
all 3276
= 1334 117
imp 3278 89
all 3279
imp 3280 89
imp 3277 3281
imp 3281 3277
imp 3283 89
imp 3282 3284
imp 3285 89
imp 2104 3286
imp 3271 3287
imp 2173 3288
imp 2098 3289
imp 2161 2918
all 3291
= 174 1501
imp 3293 89
all 3294
imp 3295 89
imp 3296 2147
all 3297
all 3298
s 800
* 3300 5
s 3301
= 742 3302
imp 3303 89
all 3304
imp 3305 89
* 1 3302
+ 3307 117
= 17 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3306 3313
imp 3314 89
imp 3315 89
imp 3299 3316
imp 3317 89
imp 3318 89
imp 252 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
= 59 767
imp 3328 89
all 3329
imp 3330 89
imp 3327 3331
all 3332
= 1493 17
imp 3334 89
all 3335
imp 3336 89
imp 3333 3337
imp 3337 3333
imp 3339 89
imp 3338 3340
imp 3341 89
imp 2179 3342
imp 3292 3343
imp 2900 3344
imp 2172 3345
all 3346
imp 2250 1270
all 3348
= 174 2059
imp 3350 89
all 3351
imp 3352 89
imp 3353 2236
all 3354
all 3355
s 1239
* 3357 5
s 3358
= 742 3359
imp 3360 89
all 3361
imp 3362 89
* 1 3359
+ 3364 117
= 17 3365
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
imp 3363 3370
imp 3371 89
imp 3372 89
imp 3356 3373
imp 3374 89
imp 3375 89
imp 252 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 574
all 3385
= 2053 17
imp 3387 89
all 3388
imp 3389 89
imp 3386 3390
imp 3390 3386
imp 3392 89
imp 3391 3393
imp 3394 89
imp 2265 3395
imp 3349 3396
imp 1224 3397
imp 2259 3398
all 3399
all 3400
imp 3087 1270
all 3402
imp 3042 574
all 3404
imp 3405 1319
imp 1319 3405
imp 3407 89
imp 3406 3408
imp 3409 89
imp 3099 3410
imp 3403 3411
imp 1224 3412
imp 3053 3413
all 3414
all 3415
all 3416
spec 1332 272 1767
spec 3417 117 3418
spec 3401 132 3419
spec 3347 5 3420
spec 3290 1 3421
= 2053 5
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
= 7 596
imp 3428 89
all 3429
imp 3430 89
imp 3427 3431
spec 636 272 1767
spec 3432 51 3433
mp 3244 3434 1767
mp 1542 3422 3435
mp 1543 3436 1767
imp 2796 2163
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 2864
imp 3443 89
imp 3444 89
imp 2782 3445
imp 3446 89
imp 3447 89
imp 2781 3448
imp 3449 89
imp 3450 3271
imp 2935 3292
all 3452
imp 2250 1408
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 1224 2265
imp 2259 3459
imp 3460 89
imp 3458 3461
imp 3462 89
imp 3463 89
imp 1407 3464
imp 3465 89
imp 3466 89
imp 2219 3467
imp 3468 89
imp 3469 3349
all 3470
all 3471
spec 1439 272 1767
spec 3472 132 3473
spec 3453 5 3474
spec 3451 1 3475
mp 1599 3476 1767
mp 3269 3437 3477
imp 3450 2863
imp 2935 2926
all 3480
imp 3469 3460
all 3482
all 3483
spec 1444 272 1767
spec 3484 132 3485
spec 3481 5 3486
spec 3479 1 3487
mp 1599 3488 1767
mp 1542 3489 3435
mp 1543 3490 1767
mp 1588 3478 3491
mp 3264 1767 1767
intro 3493
intro 3494
mp 3267 3492 3495
intro 3496
dne 3497
imp 2872 3277
imp 2161 3331
all 3500
imp 2935 3501
all 3502
imp 2250 574
all 3504
imp 3469 3505
all 3506
all 3507
spec 1451 272 1767
spec 3508 132 3509
spec 3503 117 3510
spec 3499 17 3511
mp 1560 3512 1767
mp 3263 3498 3513
mp 1319 3257 3514
imp 1576 3261
all 3516
imp 3517 3248
imp 3248 3517
imp 3519 89
imp 3518 3520
imp 1531 1532
all 3522
imp 2856 2162
all 3524
imp 2796 3275
all 3526
= 118 272
imp 3528 89
all 3529
imp 3530 89
imp 3527 3531
imp 3531 3527
imp 3533 89
imp 3532 3534
imp 3535 89
imp 2104 3536
imp 3525 3537
imp 2173 3538
imp 2098 3539
imp 2892 3331
all 3541
imp 3542 1319
imp 1319 3542
imp 3544 89
imp 3543 3545
imp 3546 89
imp 2179 3547
imp 3292 3548
imp 2900 3549
imp 2172 3550
all 3551
imp 2955 574
all 3553
imp 3554 2575
imp 2575 3554
imp 3556 89
imp 3555 3557
imp 3558 89
imp 2265 3559
imp 3349 3560
imp 1224 3561
imp 2259 3562
all 3563
all 3564
spec 3417 5 3418
spec 3565 132 3566
spec 3552 117 3567
spec 3540 17 3568
mp 1542 3569 3435
mp 1543 3570 1767
imp 2872 3525
spec 3453 117 3474
spec 3572 17 3573
mp 1560 3574 1767
mp 3523 3571 3575
imp 2872 2863
spec 3481 117 3486
spec 3577 17 3578
mp 1560 3579 1767
mp 1542 3580 3435
mp 1543 3581 1767
mp 1549 3576 3582
mp 3518 1767 1767
intro 3584
intro 3585
mp 3521 3583 3586
intro 3587
dne 3588
imp 3450 3527
spec 3503 5 3510
spec 3590 1 3591
mp 1599 3592 1767
mp 3517 3589 3593
mp 3248 3515 3594
mp 1600 1767 3595
intro 3596
imp 1576 1461
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 1471 1588
imp 1542 3603
imp 3604 89
imp 3602 3605
imp 3606 89
imp 3607 89
imp 1459 3608
imp 3609 89
imp 3610 89
imp 1561 3611
imp 3612 89
imp 1458 1223
imp 2796 1461
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 1471 2104
imp 2098 3620
imp 3621 89
imp 3619 3622
imp 3623 89
imp 3624 89
imp 3614 3625
imp 3626 89
imp 3627 89
imp 2781 3628
imp 3629 89
imp 3630 1223
imp 2161 1461
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 1471 2179
imp 2172 3637
imp 3638 89
imp 3636 3639
imp 3640 89
imp 3641 89
imp 1459 3642
imp 3643 89
imp 3644 89
imp 2128 3645
imp 3646 89
imp 3647 1405
all 3648
spec 1486 272 1767
spec 3649 5 3650
spec 3631 1 3651
imp 196 1223
= 1369 5
imp 3654 89
imp 2796 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 197 2808
imp 2098 3661
imp 3662 89
imp 3660 3663
imp 3664 89
imp 3665 89
imp 3653 3666
imp 3667 89
imp 3668 89
imp 2781 3669
imp 3670 89
subst 3671 132 0 1767 1767
mp 3613 3652 3672
subst 1612 5 0 3673 2499
imp 1458 1340
= 1048 0
imp 3676 89
imp 1531 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 1471 1549
imp 1542 3683
imp 3684 89
imp 3682 3685
imp 3686 89
imp 3687 89
imp 3675 3688
imp 3689 89
imp 3690 89
imp 1498 3691
imp 3692 89
imp 1458 1499
imp 2856 1461
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 3622
imp 3700 89
imp 3701 89
imp 3694 3702
imp 3703 89
imp 3704 89
imp 2820 3705
imp 3706 89
imp 3707 1499
spec 3649 117 3650
spec 3708 17 3709
imp 196 1499
= 2707 5
imp 3712 89
imp 2856 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
= 2099 132
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
imp 197 3723
imp 2098 3724
imp 3725 89
imp 3718 3726
imp 3727 89
imp 3728 89
imp 3711 3729
imp 3730 89
imp 3731 89
imp 2820 3732
imp 3733 89
subst 3734 132 0 1767 1767
mp 3693 3710 3735
subst 3253 0 5 3674 3736
mp 1600 1767 3737
intro 3738
mp 1543 3597 3739
intro 3740
dne 3741
mp 1600 1767 3742
intro 3743
imp 3450 2781
imp 2935 2128
all 3746
imp 3469 2219
all 3748
all 3749
spec 1491 272 1767
spec 3750 132 3751
spec 3747 5 3752
spec 3745 1 3753
mp 1599 3754 1767
mp 1497 3755 1767
subst 1612 5 0 3756 2499
imp 2872 2820
spec 3747 117 3752
spec 3758 17 3759
mp 1560 3760 1767
mp 1497 3761 1767
subst 3253 0 5 3757 3762
mp 1600 1767 3763
intro 3764
mp 3244 3744 3765
intro 3766
dne 3767
intro 3768
intro 3769
gen 3770
gen 3771
gen 3772
gen 3773
gen 3774
gen 3775
mp 1608 3243 3776
intro 3777
mp 1404 1767 1767
intro 3779
mp 1425 1767 1767
intro 3781
intro 3782
mp 1427 1767 3783
intro 3784
dne 3785
mp 1425 3780 3786
intro 3787
mp 1413 1767 1767
intro 3789
intro 3790
mp 1427 1767 3791
intro 3792
dne 3793
mp 1413 3788 3794
intro 3795
mp 1428 1767 1767
intro 3797
intro 3798
mp 1430 1767 3799
intro 3800
dne 3801
mp 1428 3796 3802
intro 3803
mp 1407 1767 1767
intro 3805
intro 3806
mp 1430 1767 3807
intro 3808
dne 3809
mp 1407 3804 3810
intro 3811
mp 1431 1767 1767
intro 3813
intro 3814
mp 1433 1767 3815
intro 3816
dne 3817
mp 1431 3812 3818
intro 3819
mp 1406 1767 1767
intro 3821
intro 3822
mp 1433 1767 3823
intro 3824
dne 3825
mp 1406 3820 3826
intro 3827
mp 1434 3828 1767
intro 3829
intro 3830
gen 3831
gen 3832
gen 3833
gen 3834
mp 1492 3778 3835
intro 3836
mp 1458 1767 2601
intro 3838
mp 1474 1767 1767
intro 3840
intro 3841
mp 1476 1767 3842
intro 3843
dne 3844
mp 1474 3839 3845
intro 3846
mp 1466 1767 1767
intro 3848
intro 3849
mp 1476 1767 3850
intro 3851
dne 3852
mp 1466 3847 3853
intro 3854
mp 1477 1767 1767
intro 3856
intro 3857
mp 1479 1767 3858
intro 3859
dne 3860
mp 1477 3855 3861
intro 3862
mp 1459 1767 1767
intro 3864
intro 3865
mp 1479 1767 3866
intro 3867
dne 3868
mp 1459 3863 3869
intro 3870
mp 1480 1767 1767
intro 3872
intro 3873
mp 1482 1767 3874
intro 3875
dne 3876
mp 1480 3871 3877
intro 3878
mp 1457 1767 1767
intro 3880
intro 3881
mp 1482 1767 3882
intro 3883
dne 3884
mp 1457 3879 3885
intro 3886
mp 1483 3887 1767
intro 3888
gen 3889
gen 3890
gen 3891
mp 1487 3837 3892
intro 3893
spec 572 5 1767
imp 1368 1370
imp 1560 3896
imp 2856 2798
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 2811
imp 3903 89
imp 3904 89
imp 2821 3905
imp 3906 89
imp 3907 89
imp 2820 3908
imp 3909 89
imp 1531 1577
imp 3910 3911
all 3912
imp 2127 1223
imp 2877 1223
imp 1170 2147
all 3916
all 3917
imp 3918 1357
imp 3919 89
imp 3920 89
imp 252 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
= 1369 596
imp 3930 89
imp 3929 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
= 2174 17
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
imp 2900 3941
imp 2172 3942
imp 3943 89
imp 3936 3944
imp 3945 89
imp 3946 89
imp 3915 3947
imp 3948 89
imp 3949 89
imp 3914 3950
imp 3951 89
imp 2089 2162
imp 3952 3953
all 3954
all 3955
imp 2218 1223
imp 1170 2236
all 3958
all 3959
imp 3960 1357
imp 3961 89
imp 3962 89
imp 252 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 1371
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
= 2260 17
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 1377 3981
imp 2259 3982
imp 3983 89
imp 3976 3984
imp 3985 89
imp 3986 89
imp 1341 3987
imp 3988 89
imp 3989 89
imp 3957 3990
imp 3991 89
imp 2161 1270
imp 3992 3993
all 3994
all 3995
all 3996
spec 1399 132 1767
spec 3997 117 3998
spec 3956 17 3999
spec 3913 5 4000
spec 3897 1 4001
mp 1393 4002 1767
mp 1214 4003 1767
mp 1270 3895 4004
intro 4005
intro 4006
gen 4007
intro 4008
gen 4009
gen 4010
gen 4011
gen 4012
mp 1452 3894 4013
intro 4014
mp 1417 1767 1767
mp 1224 4016 1767
intro 4017
mp 1425 4018 3786
intro 4019
mp 1413 4020 3794
intro 4021
mp 1428 4022 3802
intro 4023
mp 1407 4024 3810
intro 4025
mp 1431 4026 3818
intro 4027
mp 1406 4028 3826
intro 4029
mp 1434 4030 1767
intro 4031
intro 4032
intro 4033
gen 4034
gen 4035
gen 4036
gen 4037
mp 1445 4015 4038
intro 4039
intro 4004
gen 4041
intro 4042
gen 4043
gen 4044
gen 4045
gen 4046
mp 1440 4040 4047
intro 4048
* 5 17
= 4050 132
imp 1344 1189
imp 4052 89
imp 4053 89
imp 252 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
= 639 1288
imp 4063 89
all 4064
imp 4065 89
+ 1293 132
= 17 4067
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 4066 4072
imp 4073 89
imp 4074 89
imp 1520 4075
imp 4076 89
imp 4077 89
imp 252 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 1531 109
imp 4086 4087
= 639 2831
imp 4089 89
all 4090
imp 4091 89
+ 2836 132
= 17 4093
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 4092 4098
imp 4099 89
imp 4100 89
imp 2828 4101
imp 4102 89
imp 4103 89
imp 252 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 2856 109
imp 4112 4113
all 4114
imp 2150 1072
imp 4116 89
imp 4117 89
imp 252 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 2161 109
imp 4126 4127
all 4128
all 4129
spec 1088 272 1767
spec 4130 117 4131
spec 4115 1 4132
spec 4088 5 4133
mp 1368 4134 1767
mp 4062 4135 1767
subst 1532 1 5 4136 1767
intro 4137
mp 1370 1767 1767
intro 4139
intro 4140
mp 1372 1767 4141
intro 4142
dne 4143
mp 1370 4138 4144
intro 4145
mp 1368 1767 1767
intro 4147
intro 4148
mp 1372 1767 4149
intro 4150
dne 4151
mp 1368 4146 4152
intro 4153
mp 1373 4154 1767
mp 4051 1767 4155
intro 4156
gen 4157
mp 1375 1767 4158
intro 4159
dne 4160
intro 4161
mp 1384 1767 1767
intro 4163
intro 4164
mp 1386 1767 4165
intro 4166
dne 4167
mp 1384 4162 4168
intro 4169
mp 1376 1767 1767
intro 4171
intro 4172
mp 1386 1767 4173
intro 4174
dne 4175
mp 1376 4170 4176
intro 4177
mp 1387 1767 1767
intro 4179
intro 4180
mp 1389 1767 4181
intro 4182
dne 4183
mp 1387 4178 4184
intro 4185
mp 1341 1767 1767
intro 4187
intro 4188
mp 1389 1767 4189
intro 4190
dne 4191
mp 1341 4186 4192
intro 4193
mp 1390 1767 1767
intro 4195
intro 4196
mp 1392 1767 4197
intro 4198
dne 4199
mp 1390 4194 4200
intro 4201
mp 1339 1767 1767
intro 4203
intro 4204
mp 1392 1767 4205
intro 4206
dne 4207
mp 1339 4202 4208
intro 4209
mp 1393 4210 1767
intro 4211
intro 4212
gen 4213
gen 4214
gen 4215
gen 4216
gen 4217
mp 1400 4049 4218
intro 4219
imp 1269 89
all 4221
imp 760 1517
all 4223
all 4224
imp 4225 854
imp 4226 89
imp 4227 89
imp 252 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
spec 912 132 1767
spec 4239 5 4240
imp 2825 1517
all 4242
all 4243
imp 4244 2845
imp 4245 89
imp 4246 89
imp 252 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 760 2075
all 4258
all 4259
imp 4260 854
imp 4261 89
imp 4262 89
imp 252 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
spec 912 272 1767
spec 4274 132 4275
* 17 596
* 4277 1
= 4278 272
imp 4279 89
all 4280
imp 4281 89
= 2099 117
imp 4283 89
all 4284
imp 4285 89
* 17 117
= 4278 4287
imp 4288 89
all 4289
imp 4290 89
* 117 767
* 4292 1
= 4293 153
imp 4294 89
all 4295
imp 4296 89
imp 4297 2178
imp 1224 4298
* 151 1
= 4300 2586
imp 4301 89
all 4302
imp 4303 89
imp 4304 917
imp 1377 4305
all 4306
spec 1233 5 1767
spec 4307 589 4308
spec 4299 17 4309
= 272 1
spec 49 17 1767
subst 3676 0 5 2500 4312
= 1 4287
refl 4050
law 4315
subst 4314 4050 132 1767 4316
subst 4311 4050 0 4313 4317
mp 1499 1767 4318
intro 4319
mp 2021 4310 4320
= 4293 5
imp 4322 89
all 4323
imp 4324 89
subst 4325 132 4050 4317 1767
mp 4291 4321 4326
mp 4286 1767 4327
intro 4328
= 4278 5
imp 4330 89
all 4331
imp 4332 89
= 4293 17
imp 4334 89
all 4335
imp 4336 89
imp 917 4325
imp 4337 4338
* 132 800
* 4340 1
= 4341 17
imp 4342 89
all 4343
imp 4344 89
= 4341 5
imp 4346 89
all 4347
imp 4348 89
imp 917 4349
imp 4345 4350
all 4351
spec 925 927 1767
spec 4352 1 4353
spec 4339 132 4354
= 174 2829
imp 4356 89
all 4357
imp 4358 89
imp 4359 1517
all 4360
all 4361
s 4340
+ 4363 1
s 866
* 4365 5
s 4366
= 4364 4367
imp 4368 89
all 4369
imp 4370 89
* 1 4367
+ 4372 4340
= 17 4373
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
imp 4371 4378
imp 4379 89
imp 4380 89
imp 4362 4381
imp 4382 89
imp 4383 89
imp 252 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
= 639 589
imp 4393 89
all 4394
imp 4395 89
= 1816 596
imp 4397 89
all 4398
imp 4399 89
= 174 3300
imp 4401 89
all 4402
imp 4403 89
imp 4404 2075
all 4405
all 4406
* 272 1239
s 4408
+ 4409 1
s 1286
* 4411 5
s 4412
= 4410 4413
imp 4414 89
all 4415
imp 4416 89
* 1 4413
+ 4418 4408
= 17 4419
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 4417 4424
imp 4425 89
imp 4426 89
imp 4407 4427
imp 4428 89
imp 4429 89
imp 252 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 3296 2075
all 4439
all 4440
imp 4441 3316
imp 4442 89
imp 4443 89
imp 252 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 4325
imp 4438 4453
imp 4400 4454
+ 866 1
= 4456 767
imp 4457 89
all 4458
imp 4459 89
= 174 3357
imp 4461 89
all 4462
imp 4463 89
imp 4464 2147
all 4465
all 4466
s 2829
* 4468 5
s 4469
= 639 4470
imp 4471 89
all 4472
imp 4473 89
* 1 4470
+ 4475 132
= 17 4476
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 4474 4481
imp 4482 89
imp 4483 89
imp 4467 4484
imp 4485 89
imp 4486 89
imp 252 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 3353 2147
all 4496
all 4497
imp 4498 3373
imp 4499 89
imp 4500 89
imp 252 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 917
imp 4495 4510
imp 4460 4511
all 4512
+ 1286 1
= 4514 117
imp 4515 89
all 4516
imp 4517 89
s 1501
= 174 4519
imp 4520 89
all 4521
imp 4522 89
imp 4523 2236
all 4524
all 4525
s 3300
* 4527 5
s 4528
= 639 4529
imp 4530 89
all 4531
imp 4532 89
* 1 4529
+ 4534 132
= 17 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 4533 4540
imp 4541 89
imp 4542 89
imp 4526 4543
imp 4544 89
imp 4545 89
imp 252 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 2250 917
imp 4554 4555
imp 4518 4556
all 4557
all 4558
imp 1170 3028
all 4560
all 4561
imp 4562 1189
imp 4563 89
imp 4564 89
imp 252 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 3087 917
imp 4573 4574
imp 137 4575
all 4576
all 4577
all 4578
spec 1221 589 1767
spec 4579 376 4580
spec 4559 272 4581
spec 4513 927 4582
spec 4455 1 4583
= 1493 132
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
spec 3432 117 3433
mp 4589 4590 1767
mp 4396 4584 4591
imp 1170 1517
all 4593
all 4594
imp 4595 1189
imp 4596 89
imp 4597 89
imp 252 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 1282 2075
all 4607
all 4608
imp 4609 1302
imp 4610 89
imp 4611 89
imp 252 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
* 117 1239
s 4621
+ 4622 1
= 4623 4413
imp 4624 89
all 4625
imp 4626 89
+ 4418 4621
= 17 4628
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 4627 4633
imp 4634 89
imp 4635 89
imp 4407 4636
imp 4637 89
imp 4638 89
imp 252 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4620 4647
imp 760 2147
all 4649
all 4650
imp 4651 854
imp 4652 89
imp 4653 89
imp 252 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 870 2147
all 4663
all 4664
* 117 1501
s 4666
+ 4667 1
= 4668 879
imp 4669 89
all 4670
imp 4671 89
+ 884 4666
= 17 4673
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
imp 4672 4678
imp 4679 89
imp 4680 89
imp 4665 4681
imp 4682 89
imp 4683 89
imp 252 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4662 4692
all 4693
spec 907 589 1767
spec 4694 117 4695
spec 4648 5 4696
mp 4606 4697 1767
mp 4392 4592 4698
mp 4255 4699 1767
mp 4333 4355 4700
imp 4452 3261
spec 4702 1 1767
mp 4255 4703 1767
mp 445 4701 4704
mp 4282 4329 4705
intro 4706
imp 4620 1532
spec 4708 5 1767
mp 4606 4709 1767
mp 4051 4707 4710
mp 89 1767 4711
intro 4712
gen 4713
mp 4257 4276 4714
intro 4715
dne 4716
mp 89 1767 4717
intro 4718
gen 4719
mp 4222 4241 4720
intro 4721
dne 4722
intro 4723
dne 4724
intro 4725
mp 1320 1767 4726
imp 4595 1357
imp 4728 89
imp 4729 89
imp 252 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
all 4739
spec 4274 17 4275
= 70 272
imp 4742 89
all 4743
imp 4744 89
= 1418 17
imp 4746 89
all 4747
imp 4748 89
imp 917 1422
imp 4749 4750
all 4751
spec 925 5 1767
spec 4752 1 4753
spec 923 132 4754
imp 4244 4101
imp 4756 89
imp 4757 89
imp 252 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
= 2053 272
imp 4767 89
all 4768
imp 4769 89
= 1816 3302
imp 4771 89
all 4772
imp 4773 89
+ 3307 272
= 17 4775
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
imp 4774 4780
imp 4781 89
imp 4782 89
imp 4441 4783
imp 4784 89
imp 4785 89
imp 252 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 4620 921
imp 4794 4795
imp 4770 4796
= 2123 589
imp 4798 89
all 4799
imp 4800 89
= 639 3359
imp 4802 89
all 4803
imp 4804 89
+ 3364 132
= 17 4806
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
imp 4805 4811
imp 4812 89
imp 4813 89
imp 4498 4814
imp 4815 89
imp 4816 89
imp 252 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 2825 2147
all 4826
all 4827
imp 4828 2845
imp 4829 89
imp 4830 89
imp 252 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 917
imp 4825 4840
imp 4801 4841
all 4842
= 2214 117
imp 4844 89
all 4845
imp 4846 89
= 174 2131
imp 4848 89
all 4849
imp 4850 89
imp 4851 2236
all 4852
all 4853
* 4519 5
s 4855
= 639 4856
imp 4857 89
all 4858
imp 4859 89
* 1 4856
+ 4861 132
= 17 4862
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
imp 4860 4867
imp 4868 89
imp 4869 89
imp 4854 4870
imp 4871 89
imp 4872 89
imp 252 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 4881 4555
imp 4847 4882
all 4883
all 4884
spec 4579 272 4580
spec 4885 117 4886
spec 4843 5 4887
spec 4797 1 4888
mp 4588 4889 1767
mp 4766 4890 1767
mp 4738 4891 1767
mp 917 4755 4892
spec 443 17 1767
spec 4708 1 1767
mp 4738 4895 1767
mp 1370 4894 4896
intro 4897
mp 445 4893 4898
mp 4745 1767 4899
intro 4900
gen 4901
mp 4740 4741 4902
intro 4903
dne 4904
intro 4905
gen 4906
intro 4907
mp 1321 4727 4908
intro 4909
intro 4910
intro 4911
intro 4912
intro 4913
gen 4914
gen 4915
gen 4916
gen 4917
gen 4918
mp 1333 4220 4919
intro 4920
spec 333 1 1767
= 132 198
imp 4923 89
all 4924
spec 203 117 1767
mp 1377 4926 1767
= 153 17
* 153 198
= 4929 225
* 151 198
* 117 198
= 4931 4932
= 151 117
imp 4933 4934
* 1128 198
= 4936 226
= 1128 5
imp 4937 4938
all 4939
spec 234 153 1767
spec 4940 17 4941
spec 4935 1 4942
= 4300 331
* 151 272
= 4945 1
* 132 117
* 4947 5
* 17 132
* 272 132
* 4950 17
= 4951 1
= 1273 2730
spec 66 132 1767
spec 4953 17 4954
subst 4952 151 4949 4955 1767
* 5 1943
= 1 4951
* 1943 5
* 132 272
* 4960 17
= 4961 1
* 5 132
* 117 4963
* 17 272
* 132 4965
= 4966 1
* 5 117
* 4968 132
* 4949 1
* 17 1418
= 4970 4971
* 153 1
* 117 59
= 4973 4974
all 4975
spec 86 5 1767
spec 4976 117 4977
spec 4972 132 4978
* 153 132
= 4945 2730
= 1418 2707
spec 66 117 1767
spec 4982 5 4983
refl 4980
law 4985
subst 4981 153 4968 4984 4986
= 1 4945
* 132 70
= 4300 4989
* 272 5
* 4991 1
* 272 59
= 4992 4993
all 4994
spec 86 117 1767
spec 4995 5 4996
spec 4990 132 4997
subst 4988 4980 4964 4998 4986
subst 4967 4980 4969 4987 4999
subst 4967 4969 4957 4979 5000
* 117 2586
* 272 17
* 132 5003
= 5004 1418
spec 4953 5 4954
refl 5002
law 5007
subst 5005 2586 4963 5006 5008
* 4960 1
* 132 1273
= 5010 5011
spec 4995 132 4996
spec 5012 5 5013
subst 4962 5002 4964 5009 5014
subst 4962 4964 4957 5001 5015
= 4951 1369
spec 4953 117 4954
refl 4948
law 5019
subst 5017 4947 1943 5018 5020
subst 4952 4959 4957 5016 5021
subst 4958 4948 4957 5022 5020
subst 4946 4969 4957 4979 4987
subst 4946 4957 4948 5023 5024
subst 4946 4948 4949 4956 5025
subst 4944 132 198 1767 5026
mp 4930 4943 5027
mp 4928 1767 5028
intro 5029
gen 5030
mp 4925 4927 5031
intro 5032
dne 5033
mp 914 4922 5034
intro 5035
mp 335 1767 5036
intro 5037
gen 5038
mp 1228 1767 5039
intro 5040
dne 5041
intro 5042
intro 5043
gen 5044
gen 5045
gen 5046
mp 1234 4921 5047
intro 5048
spec 4274 1 4275
= 1418 117
imp 5051 89
all 5052
imp 5053 89
= 1816 1288
imp 5055 89
all 5056
imp 5057 89
+ 1293 272
= 17 5059
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
imp 5058 5064
imp 5065 89
imp 5066 89
imp 1520 5067
imp 5068 89
imp 5069 89
imp 252 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
* 589 117
s 5079
+ 5080 1
= 5081 1288
imp 5082 89
all 5083
imp 5084 89
+ 1293 5079
= 17 5086
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
imp 5085 5091
imp 5092 89
imp 5093 89
imp 1520 5094
imp 5095 89
imp 5096 89
imp 252 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
* 596 132
s 5106
+ 5107 1
= 5108 2831
imp 5109 89
all 5110
imp 5111 89
+ 2836 5106
= 17 5113
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
imp 5112 5118
imp 5119 89
imp 5120 89
imp 2828 5121
imp 5122 89
imp 5123 89
imp 252 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
= 2586 1
imp 2856 5133
imp 5132 5134
= 639 3302
imp 5136 89
all 5137
imp 5138 89
+ 3307 132
= 17 5140
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
imp 5139 5145
imp 5146 89
imp 5147 89
imp 3299 5148
imp 5149 89
imp 5150 89
imp 252 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 3327 109
imp 5159 5160
all 5161
imp 2239 1072
imp 5163 89
imp 5164 89
imp 252 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 2250 109
imp 5173 5174
all 5175
all 5176
spec 1088 589 1767
spec 5177 132 5178
spec 5162 331 5179
spec 5135 17 5180
imp 588 2075
all 5182
all 5183
* 376 5
s 5185
= 5108 5186
imp 5187 89
all 5188
imp 5189 89
* 1 5186
+ 5191 5106
= 17 5192
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
imp 5190 5197
imp 5198 89
imp 5199 89
imp 5184 5200
imp 5201 89
imp 5202 89
imp 252 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
+ 1501 596
= 174 5212
imp 5213 89
all 5214
imp 5215 89
imp 5216 2075
all 5217
all 5218
* 596 117
s 5220
+ 5221 1
+ 800 272
s 5223
* 5224 5
s 5225
= 5222 5226
imp 5227 89
all 5228
imp 5229 89
* 1 5226
+ 5231 5220
= 17 5232
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
imp 5230 5237
imp 5238 89
imp 5239 89
imp 5219 5240
imp 5241 89
imp 5242 89
imp 252 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 2089 5251
+ 2059 589
= 174 5253
imp 5254 89
all 5255
imp 5256 89
imp 5257 2147
all 5258
all 5259
* 767 117
s 5261
+ 5262 1
+ 1239 132
s 5264
* 5265 5
s 5266
= 5263 5267
imp 5268 89
all 5269
imp 5270 89
* 1 5267
+ 5272 5261
= 17 5273
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
imp 5271 5278
imp 5279 89
imp 5280 89
imp 5260 5281
imp 5282 89
imp 5283 89
imp 252 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 4662 5292
all 5293
= 4456 2831
imp 5295 89
all 5296
imp 5297 89
+ 2836 589
= 17 5299
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
imp 5298 5304
imp 5305 89
imp 5306 89
imp 4244 5307
imp 5308 89
imp 5309 89
imp 252 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 760 2236
all 5319
all 5320
imp 5321 854
imp 5322 89
imp 5323 89
imp 252 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
+ 2131 589
= 174 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 2236
all 5338
all 5339
+ 1501 132
s 5341
* 5342 5
s 5343
= 1130 5344
imp 5345 89
all 5346
imp 5347 89
* 1 5344
+ 5349 1128
= 17 5350
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
imp 5348 5355
imp 5356 89
imp 5357 89
imp 5340 5358
imp 5359 89
imp 5360 89
imp 252 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5332 5369
all 5370
all 5371
imp 4452 5372
imp 760 3028
all 5374
all 5375
imp 5376 854
imp 5377 89
imp 5378 89
imp 252 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 1124 3028
all 5388
all 5389
imp 5390 1148
imp 5391 89
imp 5392 89
imp 252 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5387 5401
all 5402
all 5403
imp 4662 5404
all 5405
spec 1165 589 1767
spec 5406 272 5407
spec 5373 117 5408
mp 5318 5409 1767
spec 5294 5 5410
spec 5252 1 5411
mp 4236 5412 1767
subst 5211 552 132 1767 5413
mp 5105 5181 5414
mp 5078 5415 1767
= 331 331
= 1418 2586
imp 5418 89
spec 5419 1 1767
refl 331
law 5421
mp 5417 5420 5422
intro 5423
subst 1277 331 17 5416 5424
mp 5054 1767 5425
intro 5426
gen 5427
mp 4238 5050 5428
intro 5429
dne 5430
mp 335 1767 5431
intro 5432
gen 5433
mp 136 1767 5434
intro 5435
dne 5436
intro 5437
intro 5438
intro 5439
gen 5440
gen 5441
gen 5442
gen 5443
gen 5444
mp 1222 5049 5445
intro 5446
+ 767 866
= 174 5448
imp 5449 89
all 5450
imp 5451 89
imp 5452 1105
all 5453
all 5454
+ 589 638
s 5456
* 5457 5
s 5458
= 1130 5459
imp 5460 89
all 5461
imp 5462 89
* 1 5459
+ 5464 1128
= 17 5465
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
imp 5463 5470
imp 5471 89
imp 5472 89
imp 5455 5473
imp 5474 89
imp 5475 89
imp 252 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 2729 5484
all 5485
imp 1161 5486
all 5487
imp 256 1017
all 5489
all 5490
imp 5491 958
imp 5492 89
imp 5493 89
imp 252 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
+ 596 0
= 174 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 1017
all 5508
all 5509
s 4947
+ 5511 1
+ 272 0
s 5513
* 5514 5
s 5515
= 5512 5516
imp 5517 89
all 5518
imp 5519 89
* 1 5516
+ 5521 4947
= 17 5522
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
imp 5520 5527
imp 5528 89
imp 5529 89
imp 5510 5530
imp 5531 89
imp 5532 89
imp 252 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5502 5541
all 5542
ind 1161
+ 767 0
= 174 5545
imp 5546 89
all 5547
imp 5548 89
imp 5549 1105
all 5550
all 5551
+ 589 0
s 5553
* 5554 5
s 5555
= 742 5556
imp 5557 89
all 5558
imp 5559 89
* 1 5556
+ 5561 117
= 17 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
imp 5560 5567
imp 5568 89
imp 5569 89
imp 5552 5570
imp 5571 89
imp 5572 89
imp 252 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
= 1 69
= 70 17
imp 256 1105
all 5584
all 5585
imp 5586 958
imp 5587 89
imp 5588 89
imp 252 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 970
spec 972 117 1767
spec 5598 1 5599
mp 5502 5600 1767
subst 1770 1 51 5601 2418
spec 53 5 1767
subst 5583 51 1 5602 5603
refl 59
law 5605
subst 5582 59 5 5604 5606
imp 588 1105
all 5608
all 5609
= 1816 5186
imp 5611 89
all 5612
imp 5613 89
+ 5191 272
= 17 5615
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
imp 5614 5620
imp 5621 89
imp 5622 89
imp 5610 5623
imp 5624 89
imp 5625 89
imp 252 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
+ 17 0
+ 117 0
= 1 5636
add0 17
law 5638
refl 5635
law 5640
subst 5637 5635 17 5639 5641
subst 5634 17 5635 5642 1767
subst 5581 5 59 5607 5643
intro 5644
gen 5645
mp 5543 5544 5646
imp 2675 1255
all 5648
all 5649
imp 5650 2695
imp 5651 89
imp 5652 89
imp 252 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
* 1 589
= 5 5662
imp 5663 89
imp 4738 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5661 5669
imp 870 1517
all 5671
all 5672
imp 5673 986
imp 5674 89
imp 5675 89
imp 252 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
* 1 596
= 5 5685
imp 5686 89
imp 2089 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5684 5692
all 5693
spec 1058 132 1767
spec 5694 5 5695
spec 5670 1 5696
mp 2729 5697 1767
+ 800 1286
= 174 5699
imp 5700 89
all 5701
imp 5702 89
imp 5703 1255
all 5704
all 5705
* 589 132
s 5707
+ 5708 1
+ 596 640
s 5710
* 5711 5
s 5712
= 5709 5713
imp 5714 89
all 5715
imp 5716 89
* 1 5713
+ 5718 5707
= 17 5719
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
imp 5717 5724
imp 5725 89
imp 5726 89
imp 5706 5727
imp 5728 89
imp 5729 89
imp 252 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
+ 1239 2829
= 174 5739
imp 5740 89
all 5741
imp 5742 89
imp 5743 1517
all 5744
all 5745
s 5448
* 5747 5
s 5748
= 742 5749
imp 5750 89
all 5751
imp 5752 89
* 1 5749
+ 5754 117
= 17 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5753 5760
imp 5761 89
imp 5762 89
imp 5746 5763
imp 5764 89
imp 5765 89
imp 252 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
* 331 272
* 2586 589
= 5776 1
* 117 2730
* 132 927
= 5779 1418
subst 1612 5 2730 1767 2499
refl 5778
law 5782
subst 5780 2730 5 5781 5783
* 1 874
= 1 5779
= 5779 1
* 1048 272
* 4963 1
* 5 1418
= 5789 5790
spec 86 1 1767
spec 85 117 5792
spec 5791 272 5793
= 5776 5662
spec 4982 1 4983
refl 5775
law 5797
subst 5795 331 1048 5796 5798
= 1 5776
* 2586 1
* 132 59
= 5801 5802
spec 4995 1 4996
spec 5803 272 5804
subst 5800 5775 5778 5805 5798
subst 5787 5775 5788 5799 5806
subst 5787 5788 5785 5794 5807
subst 5786 5778 5785 5808 5783
subst 5777 5788 5785 5794 5799
subst 5777 5785 5778 5809 5810
subst 5777 5778 153 5784 5811
imp 588 1517
all 5813
all 5814
* 5106 800
s 5816
+ 5817 1
= 5818 5186
imp 5819 89
all 5820
imp 5821 89
+ 5191 5816
= 17 5823
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 5822 5828
imp 5829 89
imp 5830 89
imp 5815 5831
imp 5832 89
imp 5833 89
imp 252 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
s 138
+ 132 173
+ 272 117
s 5845
= 5846 1
+ 17 132
+ 51 5848
+ 272 376
= 1 5850
= 5850 1
+ 51 17
+ 132 5853
+ 51 117
+ 272 5855
= 5856 1
+ 51 138
+ 51 5845
= 5859 309
+ 1 272
= 1334 5861
spec 15 132 1767
spec 5862 17 5863
refl 5858
law 5865
subst 5860 138 5848 5864 5866
+ 272 309
+ 51 1334
= 5868 5869
+ 589 8
+ 5 1493
= 5871 5872
all 5873
spec 34 132 1767
spec 5874 51 5875
spec 5870 17 5876
subst 5857 5858 5849 5867 5877
= 5850 1334
= 376 1
+ 17 51
+ 1 117
= 118 5882
spec 15 17 1767
spec 5883 51 5884
+ 117 51
= 1 5886
= 5886 1
s 5635
s 5636
= 5890 198
refl 5889
law 5892
subst 5891 5635 17 5639 5893
addS 17 0
law 5895
subst 5888 5889 173 5894 5896
refl 5881
law 5898
subst 5887 5881 173 5897 5899
subst 5880 5881 5853 5885 5900
refl 5844
law 5902
subst 5879 173 5853 5901 5903
subst 5852 5854 5849 5878 5904
subst 5851 5844 5849 5905 5903
+ 5848 51
+ 117 272
+ 5908 51
= 5909 1
+ 51 132
+ 17 5911
+ 117 309
+ 51 118
= 5913 5914
+ 132 8
+ 5 133
= 5916 5917
all 5918
spec 34 17 1767
spec 5919 51 5920
spec 5915 132 5921
+ 132 51
+ 17 5923
+ 272 51
+ 117 5925
= 5926 118
spec 5862 51 5863
refl 5924
law 5929
subst 5927 5923 5911 5928 5930
+ 5908 1
+ 117 1334
= 5932 5933
+ 132 5
+ 5935 1
= 5936 5916
all 5937
spec 23 17 1767
spec 5938 132 5939
spec 5934 51 5940
subst 5910 5924 5912 5931 5941
subst 5910 5912 5849 5922 5942
s 5848
= 1 5909
+ 5848 0
s 5946
+ 5908 0
s 5948
= 5949 198
add0 5848
law 5951
refl 5947
law 5953
subst 5950 5946 5848 5952 5954
addS 5848 0
law 5956
subst 5910 5947 5944 5955 5957
refl 5907
law 5959
subst 5945 5907 5944 5958 5960
= 5846 198
refl 5843
law 5963
subst 5962 138 5848 5864 5964
subst 5847 5944 5907 5961 5965
subst 5847 5907 5849 5943 5966
subst 5847 5849 5844 5906 5967
+ 800 596
= 174 5969
imp 5970 89
all 5971
imp 5972 89
imp 5973 1255
all 5974
all 5975
+ 596 272
s 5977
* 5978 5
s 5979
= 5081 5980
imp 5981 89
all 5982
imp 5983 89
* 1 5980
+ 5985 5079
= 17 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
imp 5984 5991
imp 5992 89
imp 5993 89
imp 5976 5994
imp 5995 89
imp 5996 89
imp 252 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
+ 1239 767
= 174 6006
imp 6007 89
all 6008
imp 6009 89
imp 6010 1517
all 6011
all 6012
s 1120
* 6014 5
s 6015
= 742 6016
imp 6017 89
all 6018
imp 6019 89
* 1 6016
+ 6021 117
= 17 6022
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 6020 6027
imp 6028 89
imp 6029 89
imp 6013 6030
imp 6031 89
imp 6032 89
imp 252 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
s 6006
= 174 6042
imp 6043 89
all 6044
imp 6045 89
imp 6046 1517
all 6047
all 6048
* 117 800
s 6050
+ 6051 1
s 6014
* 6053 5
s 6054
= 6052 6055
imp 6056 89
all 6057
imp 6058 89
* 1 6055
+ 6060 6050
= 17 6061
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
imp 6059 6066
imp 6067 89
imp 6068 89
imp 6049 6069
imp 6070 89
imp 6071 89
imp 252 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6041 6080
imp 870 2075
all 6082
all 6083
= 4623 879
imp 6085 89
all 6086
imp 6087 89
+ 884 4621
= 17 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6088 6094
imp 6095 89
imp 6096 89
imp 6084 6097
imp 6098 89
imp 6099 89
imp 252 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 4271 6108
all 6109
spec 907 272 1767
spec 6110 138 6111
spec 6081 331 6112
= 5222 6016
imp 6114 89
all 6115
imp 6116 89
+ 6021 5220
= 17 6118
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
imp 6117 6123
imp 6124 89
imp 6125 89
imp 6013 6126
imp 6127 89
imp 6128 89
imp 252 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 4738 6137
spec 6138 1 1767
mp 1269 6139 1767
mp 6005 6113 6140
subst 5842 5843 5844 5968 6141
subst 5774 5775 153 5812 6142
intro 6143
mp 2731 1767 1767
intro 6145
intro 6146
mp 2733 1767 6147
intro 6148
dne 6149
mp 2731 6144 6150
intro 6151
mp 1269 1767 1767
intro 6153
intro 6154
mp 2733 1767 6155
intro 6156
dne 6157
mp 1269 6152 6158
intro 6159
mp 2734 6160 1767
mp 5738 1767 6161
intro 6162
gen 6163
mp 2736 5698 6164
intro 6165
dne 6166
intro 6167
gen 6168
intro 6169
gen 6170
mp 5488 5647 6171
intro 6172
gen 6173
gen 6174
gen 6175
mp 1166 5447 6176
intro 6177
= 639 2681
imp 6179 89
all 6180
imp 6181 89
+ 2686 132
= 17 6183
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 6182 6188
imp 6189 89
imp 6190 89
imp 2678 6191
imp 6192 89
imp 6193 89
imp 252 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 2706 109
imp 6202 6203
all 6204
all 6205
imp 1087 6206
all 6207
= 639 239
imp 6209 89
all 6210
imp 6211 89
+ 244 132
= 17 6213
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 6212 6218
imp 6219 89
imp 6220 89
imp 2650 6221
imp 6222 89
imp 6223 89
imp 252 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 2661 109
imp 6232 6233
all 6234
all 6235
ind 1087
imp 5502 970
spec 972 17 1767
spec 6238 1 6239
mp 2661 6240 1767
subst 1770 1 51 6241 2418
spec 6238 5 6239
mp 6232 6243 1767
subst 2479 51 1 6242 6244
intro 6245
intro 6246
gen 6247
gen 6248
mp 6236 6237 6249
= 17 2707
imp 6251 89
imp 2013 6252
imp 6253 89
imp 6254 89
all 6255
imp 4359 1105
all 6257
all 6258
= 742 4367
imp 6260 89
all 6261
imp 6262 89
+ 4372 117
= 17 6264
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
imp 6263 6269
imp 6270 89
imp 6271 89
imp 6259 6272
imp 6273 89
imp 6274 89
imp 252 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 1313 2732
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6283 6288
imp 870 1255
all 6290
all 6291
imp 6292 986
imp 6293 89
imp 6294 89
imp 252 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 1576 5664
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6303 6308
all 6309
spec 1058 117 1767
spec 6310 17 6311
spec 6289 5 6312
mp 6202 6313 1767
= 17 2730
imp 6315 89
imp 1313 6316
imp 6317 89
imp 6318 89
all 6319
= 639 4367
imp 6321 89
all 6322
imp 6323 89
+ 4372 132
= 17 6325
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
imp 6324 6330
imp 6331 89
imp 6332 89
imp 6259 6333
imp 6334 89
imp 6335 89
imp 252 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 4404 1255
all 6345
all 6346
= 742 4413
imp 6348 89
all 6349
imp 6350 89
+ 4418 117
= 17 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 6351 6357
imp 6358 89
imp 6359 89
imp 6347 6360
imp 6361 89
imp 6362 89
imp 252 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 4255 5664
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6371 6376
spec 5694 117 5695
spec 6377 5 6378
mp 6344 6379 1767
= 117 17
* 17 589
= 6382 1
mp 6315 1767 1767
intro 6384
intro 6385
mp 6317 1767 6386
intro 6387
dne 6388
subst 1999 17 2730 6389 2447
= 6382 5662
imp 1285 4075
imp 6392 89
imp 6393 89
imp 252 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
= 1816 2831
imp 6403 89
all 6404
imp 6405 89
+ 2836 272
= 17 6407
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 6406 6412
imp 6413 89
imp 6414 89
imp 4244 6415
imp 6416 89
imp 6417 89
imp 252 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 4255 2479
imp 6426 6427
imp 4441 5148
imp 6429 89
imp 6430 89
imp 252 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 4452 109
imp 6439 6440
all 6441
spec 6442 5 1767
spec 6428 1 6443
= 117 273
imp 6445 89
imp 6402 6446
mp 6402 1767 1767
intro 6448
intro 6449
mp 6447 1767 6450
intro 6451
dne 6452
mp 6402 6444 6453
mp 1313 1767 1767
intro 6455
intro 6456
mp 6317 1767 6457
intro 6458
dne 6459
mp 1313 6454 6460
refl 273
law 6462
subst 6391 5 1 6461 6463
subst 6383 2730 17 6390 6464
mp 6445 1767 1767
intro 6466
intro 6467
mp 6447 1767 6468
intro 6469
dne 6470
subst 3253 273 17 6465 6471
mp 6381 1767 6472
intro 6473
gen 6474
mp 6320 6380 6475
intro 6476
dne 6477
mp 37 1767 6478
intro 6479
gen 6480
mp 6256 6314 6481
intro 6482
dne 6483
intro 6484
intro 6485
gen 6486
gen 6487
intro 6488
gen 6489
mp 6208 6250 6490
gen 6491
mp 1089 6178 6492
intro 6493
imp 6256 89
= 117 2730
imp 6496 89
imp 1313 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
* 640 17
s 6503
= 7 6504
imp 6505 89
all 6506
imp 6507 89
* 1 6504
+ 6509 5
= 117 6510
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
imp 6508 6515
imp 6516 89
imp 6517 89
all 6518
= 272 264
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
imp 262 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
all 6529
spec 413 5 1767
spec 6530 1 6531
spec 411 117 6532
= 132 5662
imp 6534 89
imp 4255 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
spec 6538 1 1767
= 132 245
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 243 6546
imp 6547 89
= 589 264
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
imp 262 6553
imp 6554 89
= 589 1097
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
imp 1096 6560
imp 6561 89
imp 6555 6562
imp 1170 6563
all 6564
all 6565
= 174 1175
imp 6567 89
all 6568
imp 6569 89
+ 1180 17
= 132 6571
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 6570 6576
imp 6577 89
imp 6578 89
imp 6566 6579
imp 6580 89
imp 6581 89
imp 6548 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
spec 1311 17 1767
* 51 17
s 6589
= 237 6590
imp 6591 89
all 6592
imp 6593 89
* 1 6590
+ 6595 51
= 117 6596
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
imp 6594 6601
imp 6602 89
* 276 132
s 6604
= 1004 6605
imp 6606 89
all 6607
imp 6608 89
* 1 6605
+ 6610 1002
= 272 6611
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
imp 6609 6616
imp 6617 89
imp 824 6618
imp 1001 6619
all 6620
all 6621
imp 6622 6518
imp 6623 89
imp 6624 89
imp 6603 6625
imp 6626 89
spec 6585 5 1767
mp 6603 1767 1767
= 742 2829
imp 6630 89
all 6631
imp 6632 89
= 7 461
imp 6634 89
all 6635
imp 6636 89
* 1 461
+ 6638 5
= 589 6639
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
imp 6637 6644
imp 6645 89
s 376
* 6647 272
s 6648
= 1092 6649
imp 6650 89
all 6651
imp 6652 89
* 1 6649
+ 6654 1090
= 589 6655
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
imp 6653 6660
imp 6661 89
imp 6646 6662
imp 6633 6663
* 276 589
s 6665
= 1242 6666
imp 6667 89
all 6668
imp 6669 89
* 1 6666
+ 6671 1240
= 596 6672
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
imp 6670 6677
imp 6678 89
imp 605 6679
imp 4404 6680
all 6681
spec 6682 5 1767
spec 6664 1 6683
= 2053 1286
imp 6685 89
all 6686
imp 6687 89
= 742 767
imp 6689 89
all 6690
imp 6691 89
= 2123 5
imp 6693 89
all 6694
imp 6695 89
= 742 5
imp 6697 89
all 6698
imp 6699 89
imp 6696 6700
imp 6692 6701
= 639 17
imp 6703 89
all 6704
imp 6705 89
= 639 5
imp 6707 89
all 6708
imp 6709 89
imp 113 6710
imp 6706 6711
all 6712
spec 130 6 1767
spec 6713 589 6714
spec 6702 866 6715
mp 1001 6716 1767
spec 107 589 1767
mp 6688 6717 6718
mp 2675 6684 6719
mp 824 6720 1767
intro 6721
intro 6722
gen 6723
gen 6724
mp 6622 1767 6725
mp 6517 6726 1767
intro 6727
mp 6624 6629 6728
intro 6729
mp 6627 6628 6730
intro 6731
mp 6587 6588 6732
intro 6733
mp 1313 1767 6734
* 2679 17
s 6736
= 929 6737
imp 6738 89
all 6739
imp 6740 89
* 1 6737
+ 6742 927
= 117 6743
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
imp 6741 6748
imp 6749 89
= 639 6737
imp 6751 89
all 6752
imp 6753 89
+ 6742 132
= 117 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 6754 6760
imp 6761 89
* 4365 117
s 6763
= 1816 6764
imp 6765 89
all 6766
imp 6767 89
* 1 6764
+ 6769 272
= 132 6770
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
imp 6768 6775
imp 6776 89
= 7 6764
imp 6778 89
all 6779
imp 6780 89
+ 6769 5
= 132 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6781 6787
imp 6788 89
imp 6789 3253
imp 6777 6790
* 4411 132
s 6792
= 174 6793
imp 6794 89
all 6795
imp 6796 89
* 1 6793
+ 6798 17
= 272 6799
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 6797 6804
imp 6805 89
= 7 6793
imp 6807 89
all 6808
imp 6809 89
+ 6798 5
= 272 6811
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
imp 6810 6816
imp 6817 89
imp 6818 109
imp 6806 6819
all 6820
= 174 461
imp 6822 89
all 6823
imp 6824 89
+ 6638 17
= 589 6826
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
imp 6825 6831
imp 6832 89
imp 6646 109
imp 6833 6834
all 6835
all 6836
= 596 539
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
imp 537 6842
imp 6843 89
= 596 694
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
imp 693 6849
imp 6850 89
imp 6851 109
imp 6844 6852
all 6853
all 6854
all 6855
spec 707 17 1767
spec 6856 5 6857
spec 6837 638 6858
spec 6821 117 6859
spec 6791 2730 6860
mp 6762 6861 1767
= 1816 640
imp 6863 89
all 6864
imp 6865 89
= 4456 866
imp 6867 89
all 6868
imp 6869 89
* 866 117
s 6871
= 7 6872
imp 6873 89
all 6874
imp 6875 89
* 1 6872
+ 6877 5
= 132 6878
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
imp 6876 6883
imp 6884 89
= 837 6764
imp 6886 89
all 6887
imp 6888 89
+ 6769 835
= 132 6890
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 6889 6895
imp 6896 89
imp 6885 6897
imp 6870 6898
imp 2675 6619
all 6900
spec 6901 132 1767
spec 6899 1 6902
spec 97 638 1767
mp 6866 6903 6904
mp 6517 6905 1767
mp 6750 6862 6906
mp 6496 6735 6907
intro 6908
mp 6499 6541 6909
intro 6910
mp 6540 1767 6911
intro 6912
gen 6913
mp 6519 6533 6914
intro 6915
dne 6916
intro 6917
mp 985 1767 1767
intro 6919
intro 6920
mp 987 1767 6921
intro 6922
dne 6923
mp 985 6918 6924
intro 6925
mp 873 1767 1767
intro 6927
intro 6928
mp 987 1767 6929
intro 6930
dne 6931
mp 873 6926 6932
intro 6933
mp 988 1767 1767
intro 6935
intro 6936
mp 990 1767 6937
intro 6938
dne 6939
mp 988 6934 6940
intro 6941
mp 252 1767 1767
intro 6943
intro 6944
mp 990 1767 6945
intro 6946
dne 6947
mp 252 6942 6948
intro 6949
mp 991 6950 1767
mp 6502 1767 6951
intro 6952
gen 6953
mp 993 1767 6954
intro 6955
dne 6956
mp 6495 1767 6957
intro 6958
gen 6959
mp 996 1767 6960
intro 6961
dne 6962
intro 6963
gen 6964
gen 6965
gen 6966
mp 1059 6494 6967
intro 6968
= 5 51
= 639 6590
imp 6971 89
all 6972
imp 6973 89
+ 6595 132
= 117 6975
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 6974 6980
imp 6981 89
= 7 6590
imp 6983 89
all 6984
imp 6985 89
+ 6595 5
= 117 6987
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
imp 6986 6992
imp 6993 89
= 117 1
imp 6994 6995
imp 6982 6996
* 51 117
s 6998
= 174 6999
imp 7000 89
all 7001
imp 7002 89
* 1 6999
+ 7004 17
= 132 7005
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
imp 7003 7010
imp 7011 89
= 7 6999
imp 7013 89
all 7014
imp 7015 89
+ 7004 5
= 132 7017
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 7016 7022
imp 7023 89
imp 7024 109
imp 7012 7025
all 7026
= 589 539
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 537 7032
imp 7033 89
= 589 694
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
imp 693 7039
imp 7040 89
imp 7041 109
imp 7034 7042
all 7043
all 7044
all 7045
spec 707 5 1767
spec 7046 1 7047
spec 705 0 7048
spec 7027 17 7049
spec 6997 51 7050
mp 957 7051 1767
mp 252 7052 1767
intro 7053
mp 957 1767 1767
intro 7055
intro 7056
mp 959 1767 7057
intro 7058
dne 7059
mp 957 7054 7060
intro 7061
mp 945 1767 1767
intro 7063
intro 7064
mp 959 1767 7065
intro 7066
dne 7067
mp 945 7062 7068
intro 7069
mp 960 1767 1767
intro 7071
intro 7072
mp 962 1767 7073
intro 7074
dne 7075
mp 960 7070 7076
intro 7077
mp 962 1767 6945
intro 7079
dne 7080
mp 252 7078 7081
intro 7082
mp 963 7083 1767
mp 2438 1767 7084
intro 7085
gen 7086
mp 965 1767 7087
intro 7088
dne 7089
mp 6970 1767 7090
intro 7091
gen 7092
mp 968 1767 7093
intro 7094
dne 7095
intro 7096
gen 7097
gen 7098
mp 973 6969 7099
intro 7100
= 1273 117
imp 7102 89
all 7103
imp 7104 89
= 5802 17
spec 7103 59 1767
* 272 69
= 7108 1
* 5003 5
= 7110 1
= 7110 64
refl 5801
law 7113
subst 7112 2586 117 1767 7114
subst 7111 331 17 1767 7115
= 1 7110
* 5003 1
* 272 70
= 7118 7119
* 589 5
* 7121 1
* 589 59
= 7122 7123
all 7124
spec 86 132 1767
spec 7125 5 7126
spec 7120 1 7127
subst 7117 5801 5802 7128 7114
subst 7109 5801 17 7116 7129
mp 7106 7107 7130
intro 7131
mp 7105 1767 7132
intro 7133
gen 7134
mp 334 1767 7135
intro 7136
dne 7137
mp 4749 1767 7138
intro 7139
gen 7140
mp 334 1767 7141
intro 7142
dne 7143
intro 7144
intro 7145
gen 7146
gen 7147
gen 7148
mp 926 7101 7149
intro 7150
imp 997 89
all 7152
imp 7153 89
imp 911 7154
all 7155
imp 969 89
all 7157
imp 7158 89
ind 911
spec 7157 51 1767
mp 307 7161 1974
intro 7162
mp 7159 7160 7163
imp 2706 89
all 7165
imp 7166 89
spec 7165 1369 1767
* 117 589
s 7169
+ 7170 1
= 7171 2681
imp 7172 89
all 7173
imp 7174 89
+ 2686 7169
= 17 7176
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
imp 7175 7181
imp 7182 89
imp 7183 89
imp 2678 7184
imp 7185 89
imp 7186 89
imp 252 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 1047 7195
* 117 596
s 7197
+ 7198 1
= 7199 879
imp 7200 89
all 7201
imp 7202 89
+ 884 7197
= 17 7204
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 7203 7209
imp 7210 89
imp 7211 89
imp 2718 7212
imp 7213 89
imp 7214 89
imp 252 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 1119 7223
all 7224
spec 907 17 1767
spec 7225 5 7226
spec 7196 1 7227
mp 865 7228 1767
mp 904 7168 7229
intro 7230
mp 7167 1767 7231
intro 7232
gen 7233
mp 910 1767 7234
intro 7235
dne 7236
intro 7237
gen 7238
mp 7156 7164 7239
gen 7240
mp 913 7151 7241
intro 7242
* 132 589
s 7244
+ 7245 1
= 7246 2681
imp 7247 89
all 7248
imp 7249 89
+ 2686 7244
= 17 7251
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
imp 7250 7256
imp 7257 89
imp 7258 89
imp 2678 7259
imp 7260 89
imp 7261 89
imp 252 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
* 272 596
s 7271
+ 7272 1
= 7273 4367
imp 7274 89
all 7275
imp 7276 89
+ 4372 7271
= 17 7278
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 7277 7283
imp 7284 89
imp 7285 89
imp 6259 7286
imp 7287 89
imp 7288 89
imp 252 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
= 7 458
imp 7298 89
all 7299
imp 7300 89
* 1 458
+ 7302 5
= 589 7303
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
imp 7301 7308
imp 7309 89
imp 7310 271
imp 4359 7311
all 7312
all 7313
imp 7314 89
imp 7285 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
all 7321
imp 605 271
imp 4404 7323
all 7324
all 7325
imp 7326 89
imp 6359 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
= 800 769
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
imp 766 7340
imp 7341 89
imp 7342 271
imp 760 7343
all 7344
all 7345
imp 7346 89
imp 756 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
all 7355
all 7356
spec 792 5 1767
spec 7357 1 7358
spec 790 376 7359
spec 7335 4949 7360
* 589 767
s 7362
+ 7363 1
= 7364 4413
imp 7365 89
all 7366
imp 7367 89
+ 4418 7362
= 17 7369
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
imp 7368 7374
imp 7375 89
imp 7376 89
imp 6347 7377
imp 7378 89
imp 7379 89
imp 252 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 4464 1517
all 7389
all 7390
* 596 800
s 7392
+ 7393 1
= 7394 4470
imp 7395 89
all 7396
imp 7397 89
+ 4475 7392
= 17 7399
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 7398 7404
imp 7405 89
imp 7406 89
imp 7391 7407
imp 7408 89
imp 7409 89
imp 252 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
= 117 245
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
imp 243 7423
imp 7424 89
= 272 1247
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
imp 1246 7430
imp 7431 89
imp 6526 7432
imp 4404 7433
all 7434
all 7435
= 117 7369
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
imp 7368 7441
imp 7442 89
imp 7443 89
imp 7436 7444
imp 7445 89
imp 7446 89
imp 7425 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
spec 7416 5 1767
spec 7450 1 1767
= 237 6999
imp 7455 89
all 7456
imp 7457 89
+ 7004 51
= 132 7459
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 7458 7464
imp 7465 89
= 309 866
imp 7467 89
all 7468
imp 7469 89
= 309 1286
imp 7471 89
all 7472
imp 7473 89
* 51 132
s 7475
= 7 7476
imp 7477 89
all 7478
imp 7479 89
* 1 7476
+ 7481 5
= 272 7482
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
imp 7480 7487
imp 7488 89
imp 7489 6994
imp 7474 7490
spec 7313 0 1767
spec 7491 51 7492
spec 313 272 1767
mp 7470 7493 7494
mp 7466 7495 1767
mp 252 1767 7496
= 5 596
imp 7498 89
* 276 272
s 7500
= 1092 7501
imp 7502 89
all 7503
imp 7504 89
* 1 7501
+ 7506 1090
= 589 7507
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
imp 7505 7512
imp 7513 89
+ 276 1
= 7515 2829
imp 7516 89
all 7517
imp 7518 89
+ 6647 1
= 7520 3300
imp 7521 89
all 7522
imp 7523 89
* 6647 589
s 7525
= 7 7526
imp 7527 89
all 7528
imp 7529 89
* 1 7526
+ 7531 5
= 596 7532
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
imp 7530 7537
imp 7538 89
* 6647 132
s 7540
= 7 7541
imp 7542 89
all 7543
imp 7544 89
* 1 7541
+ 7546 5
= 272 7547
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
imp 7545 7552
imp 7553 89
imp 7539 7554
imp 7524 7555
* 1 767
imp 776 7310
imp 4464 7558
all 7559
spec 7560 6 1767
spec 7556 7557 7561
= 7520 6
imp 7563 89
all 7564
imp 7565 89
imp 6700 7566
spec 180 6 1767
spec 7567 596 7568
mp 1170 7569 1767
mp 7519 7562 7570
= 742 800
imp 7572 89
all 7573
imp 7574 89
* 376 589
s 7576
= 7 7577
imp 7578 89
all 7579
imp 7580 89
* 1 7577
+ 7582 5
= 596 7583
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
imp 7581 7588
imp 7589 89
= 1242 7526
imp 7591 89
all 7592
imp 7593 89
+ 7531 1240
= 596 7595
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
imp 7594 7600
imp 7601 89
imp 7590 7602
imp 7575 7603
* 276 596
s 7605
= 1504 7606
imp 7607 89
all 7608
imp 7609 89
* 1 7606
+ 7611 1502
= 767 7612
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
imp 7610 7617
imp 7618 89
imp 776 7619
imp 2825 7620
all 7621
spec 7622 5 1767
spec 7604 1 7623
mp 1170 7624 1767
all 7560
imp 4523 810
all 7627
all 7628
= 742 3300
imp 7630 89
all 7631
imp 7632 89
imp 701 7590
imp 7633 7634
imp 7629 7635
s 2059
= 174 7637
imp 7638 89
all 7639
imp 7640 89
* 173 800
s 7642
= 7 7643
imp 7644 89
all 7645
imp 7646 89
* 1 7643
+ 7648 5
= 1239 7649
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
imp 7647 7654
imp 7655 89
imp 7656 776
imp 7641 7657
all 7658
all 7659
imp 7310 776
imp 4464 7661
imp 7660 7662
all 7663
* 173 1239
s 7665
= 7 7666
imp 7667 89
all 7668
imp 7669 89
* 1 7666
+ 7671 5
= 1501 7672
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
imp 7670 7677
imp 7678 89
imp 7679 809
imp 588 7680
all 7681
all 7682
imp 605 809
imp 817 7684
imp 7683 7685
all 7686
all 7687
* 173 1501
s 7689
= 7 7690
imp 7691 89
all 7692
imp 7693 89
* 1 7690
+ 7695 5
= 2059 7696
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
imp 7694 7701
imp 7702 89
= 1239 598
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
imp 595 7708
imp 7709 89
imp 7703 7710
imp 588 7711
all 7712
all 7713
= 767 720
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
imp 718 7719
imp 7720 89
imp 7721 7656
imp 817 7722
imp 7714 7723
all 7724
all 7725
all 7726
* 173 2059
s 7728
= 7 7729
imp 7730 89
all 7731
imp 7732 89
* 1 7729
+ 7734 5
= 2131 7735
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
imp 7733 7740
imp 7741 89
imp 7742 605
imp 588 7743
all 7744
all 7745
imp 824 7679
imp 817 7747
imp 7746 7748
all 7749
all 7750
all 7751
all 7752
= 2220 802
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
imp 799 7758
imp 7759 89
imp 7760 605
imp 588 7761
all 7762
all 7763
= 2059 598
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 595 7769
imp 7770 89
imp 824 7771
imp 817 7772
imp 7764 7773
all 7774
all 7775
all 7776
all 7777
all 7778
spec 833 272 1767
spec 7779 132 7780
spec 7753 117 7781
spec 7727 17 7782
spec 7688 1286 7783
spec 7664 5 7784
spec 7636 1 7785
mp 7626 7786 1767
mp 4359 7787 1767
mp 271 7788 1767
mp 7310 7625 7789
mp 7514 7571 7790
intro 7791
= 25 767
imp 7793 89
all 7794
imp 7795 89
imp 2479 89
imp 7797 6700
imp 126 7798
spec 215 5 1767
spec 7799 596 7800
= 742 6
imp 7802 89
all 7803
imp 7804 89
imp 7805 126
spec 345 5 1767
spec 7806 596 7807
mp 4359 7808 1767
mp 7796 7801 7809
mp 7499 7810 1767
mp 1170 7792 7811
mp 1104 1767 7812
intro 7813
* 17 1239
s 7815
+ 7816 1
s 6
* 7818 132
s 7819
= 7817 7820
imp 7821 89
all 7822
imp 7823 89
* 1 7820
+ 7825 7815
= 272 7826
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
imp 7824 7831
imp 7832 89
subst 1612 5 596 1767 2499
* 4527 132
s 7835
= 1242 7836
imp 7837 89
all 7838
imp 7839 89
* 1 7836
+ 7841 1240
= 272 7842
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
imp 7840 7847
imp 7848 89
* 2829 117
s 7850
= 7 7851
imp 7852 89
all 7853
imp 7854 89
* 1 7851
+ 7856 5
= 132 7857
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
imp 7855 7862
imp 7863 89
= 4514 7851
imp 7865 89
all 7866
imp 7867 89
+ 7856 596
= 132 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 7868 7874
imp 7875 89
+ 2829 1
* 3300 132
s 7878
= 7877 7879
imp 7880 89
all 7881
imp 7882 89
* 1 7879
+ 7884 767
= 272 7885
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 7883 7890
imp 7891 89
= 7 7879
imp 7893 89
all 7894
imp 7895 89
+ 7884 5
= 272 7897
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
imp 7896 7902
imp 7903 89
= 596 1
imp 7904 7905
imp 7892 7906
* 3357 272
s 7908
= 174 7909
imp 7910 89
all 7911
imp 7912 89
* 1 7909
+ 7914 17
= 589 7915
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 7913 7920
imp 7921 89
= 7 7909
imp 7923 89
all 7924
imp 7925 89
+ 7914 5
= 589 7927
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 7926 7932
imp 7933 89
imp 7934 109
imp 7922 7935
all 7936
= 174 7577
imp 7938 89
all 7939
imp 7940 89
+ 7582 17
= 596 7942
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
imp 7941 7947
imp 7948 89
imp 7590 109
imp 7949 7950
all 7951
all 7952
= 767 539
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
imp 537 7958
imp 7959 89
= 767 694
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
imp 693 7965
imp 7966 89
imp 7967 109
imp 7960 7968
all 7969
all 7970
all 7971
spec 707 117 1767
spec 7972 17 7973
spec 7953 596 7974
spec 7937 589 7975
spec 7907 1 7976
* 2829 272
s 7978
= 4514 7979
imp 7980 89
all 7981
imp 7982 89
* 1 7979
+ 7984 596
= 589 7985
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
imp 7983 7990
imp 7991 89
= 7877 2829
imp 7993 89
all 7994
imp 7995 89
+ 3300 1
= 7997 3300
imp 7998 89
all 7999
imp 8000 89
* 3300 589
s 8002
= 7 8003
imp 8004 89
all 8005
imp 8006 89
* 1 8003
+ 8008 5
= 596 8009
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 8007 8014
imp 8015 89
imp 8016 7904
imp 8001 8017
spec 7560 596 1767
spec 8018 589 8019
spec 97 1286 1767
mp 7996 8020 8021
mp 7992 8022 1767
mp 7876 7977 8023
= 174 502
imp 8025 89
all 8026
imp 8027 89
* 1 502
+ 8029 17
= 272 8030
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
imp 8028 8035
imp 8036 89
subst 8037 5 596 1767 1767
mp 7864 8024 8038
subst 7849 589 1 8039 1767
subst 7833 596 5 7834 8040
mp 1104 1767 8041
intro 8042
mp 7499 7814 8043
intro 8044
dne 8045
intro 8046
intro 8047
gen 8048
gen 8049
mp 6259 1767 8050
mp 7285 8051 1767
intro 8052
mp 7288 7497 8053
intro 8054
mp 7291 7454 8055
intro 8056
mp 7452 7453 8057
intro 8058
intro 8059
mp 7314 1767 1767
intro 8061
intro 8062
mp 7316 1767 8063
intro 8064
dne 8065
mp 7314 8060 8066
intro 8067
mp 7285 1767 1767
intro 8069
intro 8070
mp 7316 1767 8071
intro 8072
dne 8073
mp 7285 8068 8074
intro 8075
mp 7317 8076 1767
mp 7418 1767 8077
intro 8078
gen 8079
mp 7319 1767 8080
intro 8081
dne 8082
mp 7388 1767 8083
intro 8084
gen 8085
mp 7322 7361 8086
intro 8087
dne 8088
intro 8089
mp 756 1767 1767
intro 8091
intro 8092
mp 855 1767 8093
intro 8094
dne 8095
mp 756 8090 8096
intro 8097
mp 853 1767 1767
intro 8099
intro 8100
mp 855 1767 8101
intro 8102
dne 8103
mp 853 8098 8104
intro 8105
mp 856 1767 1767
intro 8107
intro 8108
mp 858 1767 8109
intro 8110
dne 8111
mp 856 8106 8112
intro 8113
mp 858 1767 6945
intro 8115
dne 8116
mp 252 8114 8117
intro 8118
mp 859 8119 1767
mp 7297 1767 8120
intro 8121
gen 8122
mp 861 1767 8123
intro 8124
dne 8125
mp 7270 1767 8126
intro 8127
gen 8128
mp 864 1767 8129
intro 8130
dne 8131
intro 8132
gen 8133
gen 8134
gen 8135
mp 908 7243 8136
intro 8137
* 376 596
s 8139
= 7 8140
imp 8141 89
all 8142
imp 8143 89
* 1 8140
+ 8145 5
= 767 8146
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 8144 8151
imp 8152 89
imp 8153 89
all 8154
imp 809 89
all 8156
imp 8157 89
= 1239 264
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
imp 262 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
all 8168
spec 413 589 1767
spec 8169 272 8170
spec 8158 5 8171
= 174 8140
imp 8173 89
all 8174
imp 8175 89
+ 8145 17
= 767 8177
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 8176 8182
imp 8183 89
* 638 767
s 8185
= 7 8186
imp 8187 89
all 8188
imp 8189 89
* 1 8186
+ 8191 5
= 800 8192
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 8190 8197
imp 8198 89
* 638 589
s 8200
= 174 8201
imp 8202 89
all 8203
imp 8204 89
* 1 8201
+ 8206 17
= 596 8207
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 8205 8212
imp 8213 89
= 7 8201
imp 8215 89
all 8216
imp 8217 89
+ 8206 5
= 596 8219
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
imp 8218 8224
imp 8225 89
imp 8226 109
imp 8214 8227
* 640 596
s 8229
= 174 8230
imp 8231 89
all 8232
imp 8233 89
* 1 8230
+ 8235 17
= 767 8236
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
imp 8234 8241
imp 8242 89
= 7 8230
imp 8244 89
all 8245
imp 8246 89
+ 8235 5
= 767 8248
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 8247 8253
imp 8254 89
imp 8255 109
imp 8243 8256
all 8257
* 376 767
s 8259
= 174 8260
imp 8261 89
all 8262
imp 8263 89
* 1 8260
+ 8265 17
= 800 8266
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
imp 8264 8271
imp 8272 89
= 7 8260
imp 8274 89
all 8275
imp 8276 89
+ 8265 5
= 800 8278
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
imp 8277 8283
imp 8284 89
imp 8285 109
imp 8273 8286
all 8287
all 8288
= 1239 539
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
imp 537 8294
imp 8295 89
= 1239 694
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
imp 693 8301
imp 8302 89
imp 8303 109
imp 8296 8304
all 8305
all 8306
all 8307
spec 707 272 1767
spec 8308 132 8309
spec 8289 17 8310
spec 8258 1 8311
spec 8228 5 8312
= 742 132
imp 8314 89
all 8315
imp 8316 89
= 639 272
imp 8318 89
all 8319
imp 8320 89
imp 8199 8226
imp 8321 8322
imp 760 7657
all 8324
spec 8325 17 1767
spec 8323 1 8326
mp 8317 8327 1767
mp 8153 8328 1767
mp 6646 8313 8329
mp 6833 8330 1767
subst 8199 1 5 8331 1767
mp 8184 1767 8332
intro 8333
gen 8334
mp 8155 8172 8335
intro 8336
dne 8337
intro 8338
intro 8339
intro 8340
gen 8341
gen 8342
gen 8343
gen 8344
gen 8345
gen 8346
gen 8347
mp 834 8138 8348
intro 8349
imp 441 361
imp 322 8351
all 8352
+ 272 17
+ 8354 1
= 8355 5
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
imp 8353 8360
imp 8361 89
imp 8362 89
imp 322 8363
imp 8364 89
imp 8365 89
all 8366
+ 589 117
+ 8368 1
= 8369 5
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
imp 364 8374
imp 8375 89
imp 8376 89
imp 322 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
spec 374 118 1767
spec 8382 5 8383
imp 809 271
imp 1001 8385
all 8386
all 8387
imp 8388 89
imp 1071 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
imp 776 727
imp 760 8398
all 8399
all 8400
imp 8401 89
all 8402
imp 3252 361
imp 322 8404
all 8405
= 1493 5
imp 8407 89
all 8408
imp 8409 89
imp 809 727
imp 1001 8411
all 8412
all 8413
imp 8414 89
all 8415
imp 8416 89
imp 8410 8417
imp 8406 8418
imp 322 8419
imp 7656 727
imp 588 8421
all 8422
all 8423
imp 8424 89
all 8425
imp 8426 89
imp 3426 8427
imp 364 8428
imp 322 8429
all 8430
= 1501 598
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
imp 595 8436
imp 8437 89
imp 8438 727
imp 588 8439
all 8440
all 8441
imp 8442 89
all 8443
imp 8444 89
imp 6696 8445
imp 364 8446
imp 322 8447
all 8448
all 8449
spec 740 132 1767
spec 8450 117 8451
spec 8431 17 8452
spec 8420 1 8453
mp 322 8454 1767
mp 8353 8455 1767
= 1334 8354
imp 8457 89
all 8458
imp 8459 89
= 1493 8368
imp 8461 89
all 8462
imp 8463 89
imp 8373 8410
imp 8464 8465
imp 113 3426
imp 3390 8467
all 8468
spec 130 132 1767
spec 8469 5935 8470
spec 8466 1 8471
= 5935 5935
spec 8458 5 1767
refl 5935
law 8475
mp 8473 8474 8476
intro 8477
mp 8460 8472 8478
mp 8359 8479 1767
mp 2579 8456 8480
= 1816 1175
imp 8482 89
all 8483
imp 8484 89
+ 1180 272
= 17 8486
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
imp 8485 8491
imp 8492 89
imp 7656 271
imp 1170 8494
all 8495
all 8496
imp 8497 89
imp 8493 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
* 640 117
s 8507
= 639 8508
imp 8509 89
all 8510
imp 8511 89
* 1 8508
+ 8513 132
= 5 8514
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
imp 8512 8519
imp 8520 89
= 132 7303
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
imp 7301 8526
imp 8527 89
= 117 7303
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
imp 7301 8533
imp 8534 89
imp 8528 8535
imp 1001 8536
all 8537
all 8538
imp 8539 89
imp 8521 8540
imp 8541 89
imp 8542 89
all 8543
imp 3252 493
imp 322 8545
all 8546
= 8 589
imp 8548 89
all 8549
imp 8550 89
imp 8551 574
imp 322 8552
all 8553
* 866 132
s 8555
= 174 8556
imp 8557 89
all 8558
imp 8559 89
* 1 8556
+ 8561 17
= 5 8562
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
imp 8560 8567
imp 8568 89
= 272 598
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
imp 595 8574
imp 8575 89
imp 8576 612
imp 1170 8577
all 8578
all 8579
imp 8580 89
imp 8569 8581
imp 8582 89
imp 8583 89
all 8584
imp 8585 89
imp 357 8586
imp 8554 8587
imp 570 8588
imp 357 445
imp 322 8590
all 8591
= 5 6826
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
imp 6825 8597
imp 8598 89
= 589 769
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
imp 766 8604
imp 8605 89
= 117 769
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
imp 766 8611
imp 8612 89
imp 8606 8613
imp 588 8614
all 8615
all 8616
imp 8617 89
imp 8599 8618
imp 8619 89
imp 8620 89
all 8621
imp 8622 89
imp 441 8623
imp 8592 8624
imp 437 8625
all 8626
spec 628 1 1767
spec 627 5 8628
spec 8627 117 8629
spec 8589 17 8630
mp 318 8631 1767
mp 8547 8632 1767
= 8369 17
imp 8634 89
all 8635
imp 8636 89
= 118 8368
imp 8638 89
all 8639
imp 8640 89
+ 596 132
= 133 8642
imp 8643 89
all 8644
imp 8645 89
+ 8642 1
= 8647 5
imp 8648 89
all 8649
imp 8650 89
imp 8651 712
imp 8646 8652
spec 2582 8354 2583
spec 8653 5 8654
+ 17 272
= 8656 8354
spec 8639 272 1767
spec 5883 272 5884
mp 8657 8658 8659
intro 8660
mp 8641 8655 8661
mp 8637 8662 1767
mp 122 8633 8663
= 4456 1288
imp 8665 89
all 8666
imp 8667 89
+ 1293 589
= 17 8669
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
imp 8668 8674
imp 8675 89
imp 7679 271
imp 1282 8677
all 8678
all 8679
imp 8680 89
imp 8676 8681
imp 8682 89
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
spec 8687 1 1767
imp 809 8535
imp 1001 8691
all 8692
all 8693
imp 8694 89
imp 8521 8695
imp 8696 89
spec 8501 17 1767
mp 8521 1767 1767
= 272 7583
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
imp 7581 8704
imp 8705 89
= 132 7583
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
imp 7581 8711
imp 8712 89
imp 8706 8713
imp 6692 8714
= 272 769
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
imp 766 8720
imp 8721 89
imp 8606 8722
imp 1282 8723
all 8724
spec 8725 5 1767
spec 8715 1 8726
mp 1001 8727 1767
* 376 800
s 8729
= 7 8730
imp 8731 89
all 8732
imp 8733 89
* 1 8730
+ 8735 5
= 1239 8736
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
imp 8734 8741
imp 8742 89
imp 8743 8706
imp 6692 8744
imp 7679 8606
imp 1282 8746
all 8747
spec 8748 5 1767
spec 8745 1 8749
mp 1001 8750 1767
mp 809 8751 1767
mp 8528 8728 8752
intro 8753
intro 8754
gen 8755
gen 8756
mp 8694 8699 8757
intro 8758
mp 8697 8698 8759
intro 8760
mp 8503 8690 8761
intro 8762
intro 8763
mp 8539 1767 1767
intro 8765
intro 8766
mp 8541 1767 8767
intro 8768
dne 8769
mp 8539 8764 8770
intro 8771
intro 8699
intro 8773
mp 8541 1767 8774
intro 8775
dne 8776
mp 8521 8772 8777
intro 8778
mp 8542 8779 1767
mp 8689 1767 8780
intro 8781
gen 8782
mp 8544 8664 8783
intro 8784
dne 8785
mp 8506 1767 8786
intro 8787
gen 8788
mp 8403 8481 8789
intro 8790
dne 8791
intro 8792
mp 8359 1767 1767
intro 8794
intro 8795
mp 8361 1767 8796
intro 8797
dne 8798
mp 8359 8793 8799
intro 8800
mp 8353 1767 1767
intro 8802
intro 8803
mp 8361 1767 8804
intro 8805
dne 8806
mp 8353 8801 8807
intro 8808
mp 8362 1767 1767
intro 8810
intro 8811
mp 8364 1767 8812
intro 8813
dne 8814
mp 8362 8809 8815
intro 8816
mp 322 1767 1767
intro 8818
intro 8819
mp 8364 1767 8820
intro 8821
dne 8822
mp 322 8817 8823
intro 8824
mp 8365 8825 1767
mp 8397 1767 8826
intro 8827
gen 8828
mp 8367 8384 8829
intro 8830
dne 8831
gen 8832
gen 8833
gen 8834
gen 8835
mp 793 8350 8836
intro 8837
= 174 132
imp 8839 89
all 8840
imp 8841 89
imp 776 8535
imp 8842 8843
all 8844
all 8845
imp 8846 89
all 8847
imp 8848 89
imp 357 8849
all 8850
= 25 17
imp 8852 89
all 8853
imp 8854 89
spec 8850 5 1767
spec 97 5 1767
mp 8855 8856 8857
intro 8858
= 174 638
imp 8860 89
all 8861
imp 8862 89
imp 8863 8843
all 8864
all 8865
imp 8866 89
all 8867
imp 8868 89
imp 500 8869
imp 8850 8870
all 8871
= 2 17
imp 8873 89
all 8874
imp 8875 89
imp 256 728
all 8877
all 8878
imp 8879 89
all 8880
imp 8881 89
imp 8876 8882
ind 8850
= 0 264
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
imp 262 8889
imp 8890 89
imp 7310 8891
imp 256 8892
all 8893
all 8894
spec 8880 0 1767
= 174 17
imp 8897 89
all 8898
imp 8899 89
spec 186 5 1767
= 742 0
imp 8902 89
all 8903
imp 8904 89
imp 102 6700
imp 8905 8906
spec 6713 0 6714
spec 8907 5 8908
mp 256 8909 1767
spec 102 5 1767
mp 8876 8910 8911
mp 8900 8901 8912
intro 8913
dne 8914
intro 8915
intro 8916
gen 8917
gen 8918
mp 8895 8896 8919
intro 8920
intro 8921
mp 8883 8884 8922
mp 357 1767 1767
= 174 640
imp 8925 89
all 8926
imp 8927 89
imp 809 612
imp 8928 8929
all 8930
all 8931
imp 8932 89
all 8933
imp 8934 89
imp 7590 89
all 8936
imp 776 89
all 8938
imp 8939 89
= 800 264
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 262 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
all 8950
spec 413 272 1767
spec 8951 132 8952
spec 8940 5 8953
imp 7656 8613
imp 870 8955
all 8956
all 8957
imp 8958 89
all 8959
imp 8960 89
* 638 272
s 8962
= 174 8963
imp 8964 89
all 8965
imp 8966 89
* 1 8963
+ 8968 17
= 5 8969
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
imp 8967 8974
imp 8975 89
imp 8722 8613
imp 760 8977
all 8978
all 8979
imp 8980 89
imp 8976 8981
imp 8982 89
imp 8983 89
all 8984
= 309 272
imp 8986 89
all 8987
imp 8988 89
imp 3252 3261
imp 322 8990
all 8991
* 640 589
s 8993
= 174 8994
imp 8995 89
all 8996
imp 8997 89
* 1 8994
+ 8999 17
= 5 9000
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
imp 8998 9005
imp 9006 89
= 589 802
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
imp 799 9012
imp 9013 89
= 117 802
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
imp 799 9019
imp 9020 89
imp 9014 9021
imp 1001 9022
all 9023
all 9024
imp 9025 89
imp 9007 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
imp 3252 9031
imp 8992 9032
imp 8989 9033
= 309 589
imp 9035 89
all 9036
imp 9037 89
imp 357 3275
imp 322 9039
all 9040
= 5 8177
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
imp 8176 9046
imp 9047 89
= 596 7649
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
imp 7647 9053
imp 9054 89
= 117 7649
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
imp 7647 9060
imp 9061 89
imp 9055 9062
imp 588 9063
all 9064
all 9065
imp 9066 89
imp 9048 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 8551 9072
imp 9041 9073
imp 9038 9074
all 9075
= 767 598
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
imp 595 9081
imp 9082 89
imp 9083 612
imp 588 9084
all 9085
all 9086
imp 9087 89
imp 584 9088
imp 9089 89
imp 9090 89
all 9091
imp 9092 89
imp 357 9093
imp 577 9094
imp 570 9095
all 9096
all 9097
spec 628 5 1767
spec 9098 117 9099
spec 9076 17 9100
spec 9034 1 9101
mp 437 9102 1767
= 8 596
imp 9104 89
all 9105
imp 9106 89
imp 9107 3261
imp 322 9108
spec 9109 1 1767
mp 322 9110 1767
= 133 589
imp 9112 89
all 9113
imp 9114 89
= 25 272
imp 9116 89
all 9117
imp 9118 89
imp 2579 113
imp 9119 9120
spec 130 1 1767
spec 129 117 9122
spec 9121 272 9123
mp 441 9124 1767
mp 9115 9125 1767
mp 8551 9111 9126
intro 9127
intro 9128
gen 9129
mp 448 9103 9130
= 2053 132
imp 9132 89
all 9133
imp 9134 89
imp 6696 113
imp 7796 9136
spec 129 589 9122
spec 9137 117 9138
* 638 596
s 9140
= 7 9141
imp 9142 89
all 9143
imp 9144 89
* 1 9141
+ 9146 5
= 767 9147
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
imp 9145 9152
imp 9153 89
= 8 767
imp 9155 89
all 9156
imp 9157 89
imp 9154 9158
= 8 800
imp 9160 89
all 9161
imp 9162 89
imp 809 9163
all 9164
= 8 1239
imp 9166 89
all 9167
imp 9168 89
imp 8165 9169
all 9170
all 9171
spec 633 589 1767
spec 9172 272 9173
spec 9165 17 9174
spec 9159 1 9175
mp 7590 9176 1767
mp 9107 9139 9177
mp 9135 9178 1767
mp 441 9131 9179
imp 7679 9021
imp 2675 9181
all 9182
all 9183
imp 9184 89
all 9185
imp 9186 89
spec 9185 1 1767
= 5 272
imp 9189 89
= 742 596
imp 9191 89
all 9192
imp 9193 89
= 589 8278
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
imp 8277 9199
imp 9200 89
= 132 8278
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
imp 8277 9206
imp 9207 89
imp 9201 9208
imp 9194 9209
= 272 7649
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
imp 7647 9215
imp 9216 89
imp 9055 9217
imp 1170 9218
all 9219
spec 9220 5 1767
spec 9210 1 9221
mp 760 9222 1767
* 376 1239
s 9224
= 7 9225
imp 9226 89
all 9227
imp 9228 89
* 1 9225
+ 9230 5
= 1501 9231
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
imp 9229 9236
imp 9237 89
imp 9238 9201
imp 9194 9239
imp 7703 9055
imp 1170 9241
all 9242
spec 9243 5 1767
spec 9240 1 9244
mp 760 9245 1767
mp 7656 9246 1767
mp 8722 9223 9247
intro 9248
= 25 589
imp 9250 89
all 9251
imp 9252 89
spec 7799 272 7800
spec 7806 272 7807
mp 870 9255 1767
mp 9253 9254 9256
mp 9190 9257 1767
mp 760 9249 9258
mp 8613 1767 9259
intro 9260
* 6 767
s 9262
= 174 9263
imp 9264 89
all 9265
imp 9266 89
* 1 9263
+ 9268 17
= 132 9269
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
imp 9267 9274
imp 9275 89
subst 1612 5 272 1767 2499
* 866 800
s 9278
= 7 9279
imp 9280 89
all 9281
imp 9282 89
* 1 9279
+ 9284 5
= 1239 9285
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
imp 9283 9290
imp 9291 89
* 1286 767
s 9293
= 7 9294
imp 9295 89
all 9296
imp 9297 89
* 1 9294
+ 9299 5
= 132 9300
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
imp 9298 9305
imp 9306 89
= 639 9279
imp 9308 89
all 9309
imp 9310 89
+ 9284 132
= 1239 9312
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
imp 9311 9317
imp 9318 89
* 1286 1239
s 9320
= 1816 9321
imp 9322 89
all 9323
imp 9324 89
* 1 9321
+ 9326 272
= 1501 9327
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
imp 9325 9332
imp 9333 89
= 7 9321
imp 9335 89
all 9336
imp 9337 89
+ 9326 5
= 1501 9339
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
imp 9338 9344
imp 9345 89
imp 9346 3253
imp 9334 9347
* 2829 1501
s 9349
= 174 9350
imp 9351 89
all 9352
imp 9353 89
* 1 9350
+ 9355 17
= 2059 9356
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
imp 9354 9361
imp 9362 89
= 7 9350
imp 9364 89
all 9365
imp 9366 89
+ 9355 5
= 2059 9368
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
imp 9367 9373
imp 9374 89
imp 9375 109
imp 9363 9376
all 9377
* 376 2059
s 9379
= 174 9380
imp 9381 89
all 9382
imp 9383 89
* 1 9380
+ 9385 17
= 2131 9386
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
imp 9384 9391
imp 9392 89
= 7 9380
imp 9394 89
all 9395
imp 9396 89
+ 9385 5
= 2131 9398
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
imp 9397 9403
imp 9404 89
imp 9405 109
imp 9393 9406
all 9407
all 9408
= 2220 539
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
imp 537 9414
imp 9415 89
= 2220 694
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
imp 693 9421
imp 9422 89
imp 9423 109
imp 9416 9424
all 9425
all 9426
all 9427
spec 707 800 1767
spec 9428 767 9429
spec 9409 272 9430
spec 9378 117 9431
spec 9348 1 9432
mp 9319 9433 1767
mp 9292 9434 1767
subst 9307 117 1 9435 1767
intro 9436
* 6 1239
s 9438
= 174 9439
imp 9440 89
all 9441
imp 9442 89
* 1 9439
+ 9444 17
= 1501 9445
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
imp 9443 9450
imp 9451 89
= 1 589
refl 272
law 9454
subst 9453 272 5 9277 9455
subst 9452 5 272 9456 1767
mp 9292 9437 9457
subst 9276 272 5 9277 9458
mp 8613 1767 9459
intro 9460
mp 9190 9261 9461
intro 9462
dne 9463
intro 9464
intro 9465
gen 9466
gen 9467
mp 8958 9188 9468
intro 9469
intro 9470
mp 8980 1767 1767
intro 9472
intro 9473
mp 8982 1767 9474
intro 9475
dne 9476
mp 8980 9471 9477
intro 9478
mp 8976 1767 1767
intro 9480
intro 9481
mp 8982 1767 9482
intro 9483
dne 9484
mp 8976 9479 9485
intro 9486
mp 8983 9487 1767
mp 9187 1767 9488
intro 9489
gen 9490
mp 8985 9180 9491
intro 9492
dne 9493
mp 8961 1767 9494
intro 9495
gen 9496
mp 8937 8954 9497
intro 9498
dne 9499
mp 8935 1767 9500
intro 9501
gen 9502
mp 8848 8924 9503
intro 9504
dne 9505
intro 9506
= 25 173
imp 9508 89
all 9509
imp 9510 89
imp 191 113
imp 9511 9512
spec 129 198 9122
spec 9513 17 9514
spec 107 1 1767
mp 107 9515 9516
mp 500 9517 1767
mp 357 9507 9518
intro 9519
intro 9520
gen 9521
mp 8872 8923 9522
mp 8851 8859 9523
intro 9524
intro 9525
intro 9526
gen 9527
gen 9528
gen 9529
gen 9530
mp 741 8838 9531
intro 9532
+ 547 5
= 9534 272
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
imp 693 9539
imp 9540 89
+ 547 17
= 9542 272
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
imp 537 9547
imp 9548 89
= 742 8963
imp 9550 89
all 9551
imp 9552 89
* 8963 1
+ 9554 117
= 9555 589
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
imp 9553 9560
imp 9561 89
= 7 8963
imp 9563 89
all 9564
imp 9565 89
+ 9554 5
= 9567 589
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
imp 9566 9572
imp 9573 89
imp 9574 2479
imp 9562 9575
* 8994 1
+ 9577 17
= 9578 596
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
imp 8998 9583
imp 9584 89
= 7 8994
imp 9586 89
all 9587
imp 9588 89
+ 9577 5
= 9590 596
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
imp 9589 9595
imp 9596 89
imp 9597 109
imp 9585 9598
all 9599
= 664 767
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
imp 663 9605
imp 9606 89
= 382 767
imp 9608 89
all 9609
imp 9610 89
imp 9611 89
imp 380 9612
imp 9613 89
imp 9614 109
imp 9607 9615
all 9616
all 9617
spec 683 132 1767
spec 9618 257 9619
spec 9600 5 9620
spec 9576 1 9621
+ 8968 5
= 589 9623
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
imp 9566 9628
imp 9629 89
imp 9630 9574
* 591 1
+ 9632 5
= 9633 596
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
imp 595 9638
imp 9639 89
imp 605 9640
all 9641
= 767 264
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
imp 262 9647
imp 9648 89
= 396 767
imp 9650 89
all 9651
imp 9652 89
imp 9653 89
imp 262 9654
imp 9655 89
imp 9649 9656
all 9657
all 9658
spec 688 132 1767
spec 9659 117 9660
spec 9642 17 9661
spec 9631 5 9662
mp 546 9663 1767
mp 9549 9622 9664
spec 9631 1 9662
mp 701 9666 1767
mp 9541 9665 9667
intro 9668
intro 9669
gen 9670
gen 9671
gen 9672
gen 9673
gen 9674
mp 708 9533 9675
intro 9676
mp 262 1767 1767
intro 9678
intro 9679
mp 270 1767 9680
intro 9681
dne 9682
mp 262 1767 9683
mp 268 1767 1767
intro 9685
intro 9686
mp 270 1767 9687
intro 9688
dne 9689
spec 9544 1 1767
* 505 5
+ 9692 17
= 9693 1
= 1 272
refl 132
law 9696
subst 9695 132 264 1767 9697
= 9693 42
= 547 538
spec 66 258 1767
spec 9700 1 9701
refl 396
law 9703
subst 9699 395 263 9702 9704
subst 9694 264 132 9698 9705
mp 397 9691 9706
intro 9707
mp 9546 1767 9708
intro 9709
gen 9710
mp 267 9690 9711
intro 9712
dne 9713
mp 400 9684 9714
intro 9715
intro 9716
gen 9717
gen 9718
gen 9719
gen 9720
mp 689 9677 9721
intro 9722
imp 650 89
all 9724
+ 645 17
= 646 9726
+ 1 132
= 9728 5882
= 132 117
imp 9729 9730
= 5861 13
= 272 5
imp 9732 9733
all 9734
spec 46 117 1767
spec 9735 17 9736
spec 9731 645 9737
+ 6503 132
= 9739 1
= 589 1
* 640 1
+ 9742 117
+ 6503 117
= 9743 9744
= 742 640
imp 9746 89
all 9747
imp 9748 89
= 639 866
imp 9750 89
all 9751
imp 9752 89
+ 1021 117
= 9754 589
+ 9742 132
= 9756 589
imp 9757 209
imp 9755 9758
imp 9753 9759
= 1816 1286
imp 9761 89
all 9762
imp 9763 89
+ 1174 132
= 9765 596
* 866 1
+ 9767 272
= 9768 596
imp 9769 209
imp 9766 9770
imp 9764 9771
all 9772
= 4456 2829
imp 9774 89
all 9775
imp 9776 89
+ 1287 272
= 9778 767
* 1286 1
+ 9780 17
= 9781 767
imp 9782 209
imp 9779 9783
imp 9777 9784
all 9785
all 9786
= 639 3300
imp 9788 89
all 9789
imp 9790 89
+ 2830 117
= 9792 800
* 2829 1
+ 9794 17
= 9795 800
imp 9796 209
imp 9793 9797
imp 9791 9798
all 9799
all 9800
all 9801
= 646 1239
= 649 1239
imp 9804 209
imp 9803 9805
imp 644 9806
all 9807
all 9808
all 9809
all 9810
spec 658 272 1767
spec 9811 132 9812
spec 9802 17 9813
spec 9787 117 9814
spec 9773 1 9815
spec 9760 5 9816
mp 9749 9817 1767
mp 650 9818 1767
mp 647 9819 1767
mp 113 2483 9820
= 1816 866
imp 9822 89
all 9823
imp 9824 89
= 9739 589
= 9743 589
imp 9827 357
imp 9826 9828
imp 9825 9829
= 4456 1286
imp 9831 89
all 9832
imp 9833 89
+ 1174 272
= 9835 596
+ 9767 132
= 9837 596
imp 9838 209
imp 9836 9839
imp 9834 9840
all 9841
= 4514 2829
imp 9843 89
all 9844
imp 9845 89
+ 1287 589
= 9847 767
imp 9848 9783
imp 9846 9849
all 9850
all 9851
spec 9802 117 9813
spec 9852 17 9853
spec 9842 5 9854
spec 9830 1 9855
mp 644 9856 1767
mp 647 9857 1767
mp 650 9858 1767
mp 209 9821 9859
subst 1612 5 1 9860 2499
subst 1770 1 5 9861 2418
refl 9726
law 9863
subst 9745 5 1 9862 9864
= 1 9754
refl 649
law 9867
subst 9866 649 272 1767 9868
subst 9741 649 9726 9865 9869
subst 9740 272 9726 9870 1767
mp 9727 9738 9871
mp 6381 1767 9872
intro 9873
gen 9874
mp 9725 1767 9875
intro 9876
dne 9877
mp 37 1767 9878
intro 9879
gen 9880
mp 667 1767 9881
intro 9882
dne 9883
intro 9884
mp 675 1767 1767
intro 9886
intro 9887
mp 677 1767 9888
intro 9889
dne 9890
mp 675 9885 9891
intro 9892
mp 380 1767 1767
intro 9894
intro 9895
mp 677 1767 9896
intro 9897
dne 9898
mp 380 9893 9899
intro 9900
mp 678 9901 1767
intro 9902
mp 668 1767 1767
intro 9904
intro 9905
mp 670 1767 9906
intro 9907
dne 9908
mp 668 9903 9909
intro 9910
mp 663 1767 1767
intro 9912
intro 9913
mp 670 1767 9914
intro 9915
dne 9916
mp 663 9911 9917
intro 9918
mp 671 9919 1767
intro 9920
intro 9921
gen 9922
gen 9923
gen 9924
gen 9925
mp 684 9723 9926
intro 9927
s 9739
+ 9929 1
= 9930 9739
imp 9931 89
all 9932
imp 9933 89
spec 186 646 1767
+ 9754 1
= 9936 9739
imp 9937 89
all 9938
imp 9939 89
= 9930 9754
imp 9941 89
all 9942
imp 9943 89
+ 6871 272
s 9945
+ 9946 1
* 866 17
+ 9948 132
= 9947 9949
imp 9950 89
all 9951
imp 9952 89
+ 9949 1
= 9954 5
imp 9955 89
all 9956
imp 9957 89
= 9947 5
imp 9959 89
all 9960
imp 9961 89
imp 9958 9962
imp 9953 9963
* 1286 132
+ 9965 589
s 9966
+ 9967 1
= 9968 17
imp 9969 89
all 9970
imp 9971 89
= 9968 5
imp 9973 89
all 9974
imp 9975 89
imp 113 9976
imp 9972 9977
all 9978
s 646
spec 130 9980 1767
spec 9979 649 9981
spec 9964 646 9982
+ 6503 640
+ 9984 1
= 9985 9754
imp 9986 89
all 9987
imp 9988 89
= 9930 9984
imp 9990 89
all 9991
imp 9992 89
+ 6871 866
= 9947 9994
imp 9995 89
all 9996
imp 9997 89
+ 9994 1
= 9999 5
imp 10000 89
all 10001
imp 10002 89
imp 10003 9962
imp 9998 10004
+ 645 638
spec 9979 10006 9981
spec 10005 649 10007
+ 6503 638
+ 10009 1
= 10010 9984
imp 10011 89
all 10012
imp 10013 89
= 9930 10009
imp 10015 89
all 10016
imp 10017 89
+ 6871 640
= 9947 10019
imp 10020 89
all 10021
imp 10022 89
+ 10019 1
= 10024 5
imp 10025 89
all 10026
imp 10027 89
imp 10028 9962
imp 10023 10029
+ 645 376
spec 9979 10031 9981
spec 10030 10006 10032
= 9980 10031
= 9929 1
imp 10035 9962
spec 115 9980 1767
spec 10036 10031 10037
= 1 10009
addS 645 117
law 10040
refl 10031
law 10042
subst 10039 10031 9980 10041 10043
mp 10034 10038 10044
mp 10018 10033 10045
+ 6503 1
= 10047 6503
imp 10048 89
all 10049
imp 10050 89
+ 6871 1
= 10052 6871
imp 10053 89
all 10054
imp 10055 89
= 1816 5
imp 10057 89
all 10058
imp 10059 89
+ 6871 5
= 10024 10061
imp 10062 89
all 10063
imp 10064 89
imp 10060 10065
imp 10056 10066
+ 9965 1
= 10068 9965
imp 10069 89
all 10070
imp 10071 89
+ 9965 17
+ 10073 1
+ 9965 5
= 10074 10075
imp 10076 89
all 10077
imp 10078 89
imp 113 10079
imp 10072 10080
all 10081
+ 7978 1
= 10083 117
imp 10084 89
all 10085
imp 10086 89
+ 7978 17
+ 10088 1
= 10089 140
imp 10090 89
all 10091
imp 10092 89
imp 113 10093
imp 10087 10094
all 10095
all 10096
spec 149 645 1767
spec 10097 645 10098
spec 10082 376 10099
spec 10067 638 10100
spec 97 645 1767
mp 10051 10101 10102
mp 644 10103 1767
mp 10014 10046 10104
mp 9993 10008 10105
+ 1021 1
= 10107 9754
imp 10108 89
all 10109
imp 10110 89
= 9985 1021
imp 10112 89
all 10113
imp 10114 89
= 9999 9948
imp 10116 89
all 10117
imp 10118 89
+ 9948 1
= 10120 5
imp 10121 89
all 10122
imp 10123 89
imp 10124 10003
imp 10119 10125
+ 9965 1286
+ 10127 1
= 10128 17
imp 10129 89
all 10130
imp 10131 89
= 10128 5
imp 10133 89
all 10134
imp 10135 89
imp 113 10136
imp 10132 10137
all 10138
spec 130 10006 1767
spec 10139 648 10140
spec 10126 649 10141
* 640 173
+ 10143 1
= 10144 1021
imp 10145 89
all 10146
imp 10147 89
= 9985 10143
imp 10149 89
all 10150
imp 10151 89
* 866 376
= 9999 10153
imp 10154 89
all 10155
imp 10156 89
+ 10153 1
= 10158 5
imp 10159 89
all 10160
imp 10161 89
imp 10162 10003
imp 10157 10163
* 638 6
spec 10139 10165 10140
spec 10164 648 10166
= 10006 10165
= 9984 1
imp 10169 10003
spec 115 10006 1767
spec 10170 10165 10171
= 1 10143
mulS 638 5
law 10174
refl 10165
law 10176
subst 10173 10165 10006 10175 10177
mp 10168 10172 10178
mp 10152 10167 10179
= 10158 1174
imp 10181 89
all 10182
imp 10183 89
imp 6700 10184
imp 6870 10185
= 4514 1286
imp 10187 89
all 10188
imp 10189 89
* 1286 17
+ 10191 1
= 10192 1287
imp 10193 89
all 10194
imp 10195 89
imp 113 10196
imp 10190 10197
all 10198
= 7877 117
imp 10200 89
all 10201
imp 10202 89
* 2829 17
+ 10204 1
= 10205 153
imp 10206 89
all 10207
imp 10208 89
imp 113 10209
imp 10203 10210
all 10211
all 10212
spec 162 638 1767
spec 10213 638 10214
spec 10199 6 10215
spec 10186 1 10216
mp 6866 10217 6904
mp 191 10218 1767
mp 10148 10180 10219
mp 10115 10142 10220
= 649 649
spec 10109 17 1767
mp 10222 10223 9868
intro 10224
mp 10111 10221 10225
mp 9989 10106 10226
mp 9944 9983 10227
= 649 646
= 9754 1
imp 10230 9958
spec 115 649 1767
spec 10231 646 10232
= 1 9739
refl 646
law 10235
subst 10234 646 272 1767 10236
subst 10230 272 646 10237 1767
mp 10229 10233 10238
mp 9940 10228 10239
mp 9934 9935 10240
intro 10241
imp 209 89
spec 636 1 1767
spec 635 5 10244
mp 10243 10245 1767
mp 191 10242 10246
intro 10247
dne 10248
intro 10249
intro 10250
intro 10251
gen 10252
gen 10253
gen 10254
gen 10255
gen 10256
gen 10257
mp 659 9928 10258
intro 10259
imp 1770 89
spec 215 1 1767
spec 214 5 10262
imp 365 357
spec 211 5 1767
spec 10264 1 10265
mp 205 10266 1767
mp 209 10263 10267
imp 2479 126
spec 115 5 1767
spec 10269 1 10270
subst 1770 1 5 1767 2418
mp 109 10271 10272
mp 113 1767 10273
intro 10274
mp 10261 10268 10275
intro 10276
gen 10277
gen 10278
mp 637 10260 10279
intro 10280
+ 5 263
= 10282 132
spec 9117 263 1767
* 5 505
+ 17 10285
= 10286 1
= 25 42
spec 15 5 1767
spec 10288 263 10289
subst 10287 264 132 9698 10290
mp 10283 10284 10291
intro 10292
mp 9119 1767 10293
intro 10294
gen 10295
mp 267 9690 10296
intro 10297
dne 10298
intro 10299
gen 10300
gen 10301
gen 10302
gen 10303
mp 634 10281 10304
intro 10305
= 7 132
imp 10307 89
all 10308
imp 10309 89
* 6 272
s 10311
* 10312 1
* 8963 17
s 10314
= 10313 10315
imp 10316 89
all 10317
imp 10318 89
imp 10310 10319
all 10320
imp 10321 89
all 10322
imp 209 445
imp 322 10324
all 10325
* 6 589
s 10327
* 10328 1
* 7577 17
s 10330
= 10329 10331
imp 10332 89
all 10333
imp 10334 89
imp 500 10335
all 10336
imp 10337 89
all 10338
imp 10339 89
imp 10326 10340
imp 437 10341
spec 519 17 1767
spec 10342 5 10343
mp 570 10344 1767
mp 577 10345 1767
+ 8968 117
= 5 10347
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
imp 9553 10352
imp 10353 89
imp 776 8613
imp 760 10355
all 10356
all 10357
imp 10358 89
imp 10354 10359
imp 10360 89
imp 10361 89
all 10362
imp 10363 89
s 9692
* 504 272
+ 10366 17
* 10365 10367
+ 272 10368
= 10369 539
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
imp 537 10374
imp 10375 89
* 8994 117
s 10377
* 8993 596
+ 10379 132
* 10378 10380
+ 596 10381
= 10382 598
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
imp 595 10387
imp 10388 89
imp 605 10389
imp 588 10390
all 10391
all 10392
imp 10393 89
imp 10376 10394
imp 10395 89
s 395
* 257 132
+ 10398 5
* 10397 10399
+ 132 10400
spec 10362 10401 1767
= 25 504
imp 10403 89
all 10404
imp 10405 89
imp 126 7805
spec 180 5 1767
spec 10407 257 10408
= 133 504
imp 10410 89
all 10411
imp 10412 89
imp 2579 126
imp 3531 10414
imp 113 712
imp 1319 10416
all 10417
spec 130 5 1767
spec 10418 117 10419
spec 10415 257 10420
mp 3248 10421 1767
+ 7475 1
= 10423 504
imp 10424 89
all 10425
imp 10426 89
= 133 7475
imp 10428 89
all 10429
imp 10430 89
* 51 272
= 1334 10432
imp 10433 89
all 10434
imp 10435 89
+ 10432 1
= 10437 5
imp 10438 89
all 10439
imp 10440 89
imp 10441 2579
imp 10436 10442
imp 113 8410
imp 3337 10444
all 10445
spec 130 117 1767
spec 10446 6998 10447
spec 10443 257 10448
= 117 6998
imp 3253 2579
spec 115 117 1767
spec 10451 6998 10452
= 1 7475
spec 56 117 1767
refl 6998
law 10456
subst 10454 6998 117 10455 10457
mp 10450 10453 10458
mp 10431 10449 10459
= 133 132
imp 10461 89
all 10462
imp 10463 89
= 309 376
imp 10465 89
all 10466
imp 10467 89
= 309 638
imp 10469 89
all 10470
imp 10471 89
= 10437 645
imp 10473 89
all 10474
imp 10475 89
imp 2579 10476
imp 10472 10477
= 309 640
imp 10479 89
all 10480
imp 10481 89
+ 6589 1
= 10483 1021
imp 10484 89
all 10485
imp 10486 89
imp 113 10487
imp 10482 10488
all 10489
= 10483 153
imp 10491 89
all 10492
imp 10493 89
imp 113 10494
imp 570 10495
all 10496
all 10497
spec 162 51 1767
spec 10498 173 10499
spec 10490 117 10500
spec 10478 117 10501
spec 313 17 1767
mp 10468 10502 10503
spec 97 117 1767
mp 10464 10504 10505
mp 10427 10460 10506
mp 10413 10422 10507
mp 10406 10409 10508
mp 537 1767 10509
* 1 10399
+ 10511 132
* 10512 258
+ 10513 5
= 10401 10514
spec 10371 10512 1767
s 547
* 10517 10367
+ 272 10518
* 1 10367
+ 10520 272
* 10521 505
+ 10522 17
= 10519 10523
s 9554
* 8962 589
+ 10526 5
* 10525 10527
+ 589 10528
* 1 10527
+ 10530 589
* 10531 8963
+ 10532 5
= 10529 10533
all 10534
s 9577
* 8993 17
+ 10537 5
* 10536 10538
+ 17 10539
* 1 10538
+ 10541 17
* 10542 8994
+ 10543 5
= 10540 10544
all 10545
all 10546
spec 532 257 1767
spec 10547 132 10548
spec 10535 5 10549
spec 10524 1 10550
mp 10515 10516 10551
intro 10552
mp 10373 10510 10553
intro 10554
mp 10376 1767 10555
= 9632 10381
imp 10557 89
all 10558
imp 10559 89
* 8140 1
= 10561 5
imp 10562 89
all 10563
imp 10564 89
+ 767 5
= 10566 8177
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
imp 8176 10571
imp 10572 89
imp 10565 10573
imp 8184 10574
+ 10526 117
* 10315 10576
= 174 8186
imp 10578 89
all 10579
imp 10580 89
+ 8191 17
= 800 10582
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
imp 10581 10587
imp 10588 89
* 8186 1
= 10590 5
imp 10591 89
all 10592
imp 10593 89
+ 800 5
= 10595 10582
imp 10596 89
all 10597
imp 10598 89
imp 10599 89
imp 10581 10600
imp 10601 89
imp 10594 10602
imp 10589 10603
all 10604
= 174 8730
imp 10606 89
all 10607
imp 10608 89
+ 8735 17
= 1239 10610
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
imp 10609 10615
imp 10616 89
* 8730 1
= 10618 5
imp 10619 89
all 10620
imp 10621 89
+ 1239 5
= 10623 10610
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
imp 10609 10628
imp 10629 89
imp 10622 10630
imp 10617 10631
all 10632
all 10633
= 1501 539
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
imp 537 10639
imp 10640 89
+ 1501 5
= 10642 539
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
imp 537 10647
imp 10648 89
imp 551 10649
imp 10641 10650
all 10651
all 10652
all 10653
spec 565 589 1767
spec 10654 272 10655
spec 10634 5 10656
spec 10605 1 10657
spec 10575 10577 10658
mp 605 10659 1767
= 9632 10378
imp 10661 89
all 10662
imp 10663 89
* 866 596
s 10665
* 10666 132
s 10667
= 10561 10668
imp 10669 89
all 10670
imp 10671 89
* 10668 5
= 10561 10673
imp 10674 89
all 10675
imp 10676 89
imp 10672 10677
= 10590 17
imp 10679 89
all 10680
imp 10681 89
= 10590 69
imp 10683 89
all 10684
imp 10685 89
imp 10682 10686
all 10687
spec 342 10312 1767
spec 10688 10315 10689
spec 10678 10576 10690
= 7 589
imp 10692 89
all 10693
imp 10694 89
* 6 596
s 10696
* 10697 1
= 10698 10668
imp 10699 89
all 10700
imp 10701 89
imp 10695 10702
spec 10703 5 1767
mp 588 10704 1767
mp 10664 10691 10705
mp 10560 10660 10706
intro 10707
intro 10708
gen 10709
gen 10710
mp 10393 10556 10711
intro 10712
mp 10396 10402 10713
intro 10714
mp 10364 1767 10715
intro 10716
gen 10717
mp 10323 10346 10718
intro 10719
dne 10720
intro 10721
intro 10722
intro 10723
gen 10724
gen 10725
gen 10726
gen 10727
mp 629 10306 10728
intro 10729
mp 537 1767 1767
intro 10731
intro 10732
mp 545 1767 10733
intro 10734
dne 10735
mp 537 1767 10736
mp 543 1767 1767
intro 10738
intro 10739
mp 545 1767 10740
intro 10741
dne 10742
+ 589 17
= 10744 10347
imp 10745 89
all 10746
imp 10747 89
= 9554 17
imp 10749 89
all 10750
+ 596 117
+ 8999 132
= 10752 10753
imp 10754 89
all 10755
imp 10756 89
* 8 8963
+ 10758 117
= 10744 10759
spec 10755 8 1767
* 18 8994
+ 10762 132
= 5882 10763
* 5 8963
+ 10765 117
= 1 596
refl 589
law 10768
subst 10767 589 10766 1767 10769
* 17 8994
+ 10771 132
+ 10772 1
= 10773 10763
* 8994 5
= 1 10775
refl 9554
law 10777
subst 10776 9554 17 1767 10778
subst 1999 17 9554 10779 2447
+ 10772 10775
= 10781 1
* 1 4960
* 5 4960
+ 273 117
+ 10784 10785
+ 5 10786
+ 2730 10787
+ 10783 10788
+ 1 10789
= 1 10763
= 10763 1
+ 10784 273
+ 5 10793
+ 2730 10794
+ 10783 10795
+ 1 10796
+ 10797 117
* 272 589
* 5 10799
* 17 10799
+ 10801 6382
+ 17 10802
+ 927 10803
+ 10800 10804
+ 5 10805
+ 10806 132
= 10807 1
+ 10796 117
+ 1 10809
+ 10805 132
+ 5 10811
= 10812 8
= 10811 1
+ 10795 117
+ 10783 10815
+ 10804 132
+ 10800 10817
+ 10800 1
= 10818 10819
= 10817 1
+ 10794 117
+ 2730 10822
+ 10803 132
+ 927 10824
+ 927 1
= 10825 10826
= 10824 1
+ 10793 117
+ 5 10829
+ 10802 132
+ 17 10831
= 10832 25
+ 10802 1
+ 6382 1
+ 10801 10835
= 10834 10836
* 589 596
* 117 10838
+ 10839 5
+ 10840 1
+ 10839 8
= 10841 10842
all 10843
spec 23 10784 1767
spec 10844 273 10845
spec 10837 117 10846
refl 10830
law 10848
subst 10833 10829 10786 10847 10849
+ 10803 1
+ 17 10834
= 10851 10852
+ 117 8
= 164 10854
all 10855
spec 23 5 1767
spec 10856 10793 10857
spec 10853 117 10858
subst 10828 10830 10787 10850 10859
refl 10823
law 10861
subst 10827 10822 10787 10860 10862
+ 10804 1
+ 927 10851
= 10864 10865
+ 4277 5
+ 10867 1
+ 4277 8
= 10868 10869
all 10870
spec 23 2730 1767
spec 10871 10794 10872
spec 10866 117 10873
subst 10821 10823 10788 10863 10874
refl 10816
law 10876
subst 10820 10815 10788 10875 10877
+ 10805 1
+ 10800 10864
= 10879 10880
* 17 10838
+ 10882 5
+ 10883 1
+ 10882 8
= 10884 10885
all 10886
spec 23 10783 1767
spec 10887 10795 10888
spec 10881 117 10889
subst 10814 10816 10789 10878 10890
refl 10810
law 10892
subst 10813 10809 10789 10891 10893
+ 10806 1
+ 5 10879
= 10895 10896
spec 23 1 1767
spec 22 10796 10898
spec 10897 117 10899
subst 10808 10810 10790 10894 10900
= 10763 9728
= 10762 1
+ 4960 272
+ 51 10904
* 13 10905
+ 5 17
+ 10799 589
+ 51 10908
* 10907 10909
= 10910 1
+ 10783 2730
+ 1 10912
+ 10913 10794
+ 10800 927
+ 5 10915
+ 10916 10803
= 10917 1
+ 10912 10794
+ 1 10919
+ 10915 10803
+ 5 10921
= 10922 8
+ 10915 1
+ 10800 10826
= 10924 10925
spec 10887 2730 10888
spec 10926 10794 10927
refl 10920
law 10929
subst 10923 10919 10796 10928 10930
+ 10916 1
+ 5 10924
= 10932 10933
spec 22 10912 10898
spec 10934 10794 10935
subst 10918 10920 10797 10931 10936
* 1 10905
* 5 10905
+ 10938 10939
* 5 10909
* 17 10909
+ 10941 10942
= 10943 1
+ 10913 10939
+ 10916 10942
= 10946 10932
= 10942 1
* 5 51
* 5 10904
+ 10949 10950
* 17 51
* 17 10908
+ 10952 10953
= 10954 1
+ 5 10950
+ 17 10953
= 10957 25
+ 10799 1
* 17 10959
+ 10801 70
= 10960 10961
* 117 8
+ 153 331
= 10963 10964
all 10965
spec 74 5 1767
spec 10966 4960 10967
spec 10962 272 10968
refl 10956
law 10970
subst 10958 10950 10793 10969 10971
+ 1 10953
= 10954 10973
refl 10951
law 10975
subst 10974 10949 5 5603 10976
subst 10955 10956 10794 10972 10977
* 17 309
+ 10952 70
= 10979 10980
spec 10966 51 10967
spec 10981 10904 10982
subst 10948 10951 10794 10978 10983
refl 10945
law 10985
subst 10947 10939 10794 10984 10986
+ 1 10942
= 10943 10988
= 10941 1
* 1 10904
+ 52 10991
* 5 10908
+ 10949 10993
= 10994 1
+ 1 10991
+ 5 10993
= 10997 8
* 5 10959
+ 10800 59
= 10999 11000
spec 74 1 1767
spec 73 4960 11002
spec 11001 272 11003
refl 10996
law 11005
subst 10998 10991 10912 11004 11006
+ 1 10993
= 10994 11008
refl 10992
law 11010
subst 11009 52 1 2432 11011
subst 10995 10996 10913 11007 11012
* 5 309
+ 10949 59
= 11014 11015
spec 73 51 11002
spec 11016 10904 11017
subst 10990 10992 10913 11013 11018
refl 10940
law 11020
subst 10989 10938 10913 11019 11021
subst 10944 10945 10914 10987 11022
* 10907 1
+ 59 70
= 11024 11025
spec 80 1 1767
spec 79 5 11027
spec 11026 10905 11028
subst 10911 10940 10914 11023 11029
subst 10911 10914 10797 10937 11030
* 13 8963
* 10907 8994
= 11033 11024
= 8994 1
+ 10904 51
+ 10908 51
= 11037 1
+ 51 272
+ 4960 11039
+ 10799 309
+ 51 10959
= 11041 11042
+ 10838 8
+ 10838 1
+ 5 11045
= 11044 11046
all 11047
spec 34 4960 1767
spec 11048 51 11049
spec 11043 272 11050
+ 4960 5925
+ 589 51
+ 10799 11053
= 11054 10959
+ 1 589
= 1493 11056
spec 15 272 1767
spec 11057 51 11058
refl 11052
law 11060
subst 11055 5925 11039 11059 11061
+ 10908 1
+ 10799 1493
= 11063 11064
+ 10838 5
+ 11066 1
= 11067 11044
all 11068
spec 23 4960 1767
spec 11069 272 11070
spec 11065 51 11071
subst 11038 11052 11040 11062 11072
subst 11038 11040 10905 11051 11073
s 10904
= 1 11037
+ 10904 0
s 11077
+ 10908 0
s 11079
= 11080 198
add0 10904
law 11082
refl 11078
law 11084
subst 11081 11077 10904 11083 11085
addS 10904 0
law 11087
subst 11038 11078 11075 11086 11088
refl 11036
law 11090
subst 11076 11036 11075 11089 11091
= 8994 198
= 8993 1
* 5911 272
* 11039 589
= 11096 1
+ 272 4960
spec 11057 4960 11058
+ 10432 4960
* 51 589
+ 11101 10799
+ 1 10799
= 11102 11103
spec 56 272 1767
refl 11100
law 11106
subst 11104 10432 272 11105 11107
* 11039 1
+ 55 1273
= 11109 11110
+ 51 5
* 11112 1
+ 55 59
= 11113 11114
all 11115
spec 80 51 1767
spec 11116 132 11117
spec 11111 272 11118
subst 11097 11100 11098 11108 11119
subst 11097 11098 10904 11099 11120
= 8993 5662
= 640 1
= 1 5925
= 5925 1
+ 132 0
s 11126
= 5514 198
add0 132
law 11129
refl 11127
law 11131
subst 11128 11126 132 11130 11132
addS 132 0
law 11134
subst 11125 11127 638 11133 11135
refl 5923
law 11137
subst 11124 5923 638 11136 11138
subst 11123 5923 5911 5928 11139
refl 8962
law 11141
subst 11122 638 5911 11140 11142
subst 11094 11095 10904 11121 11143
refl 8963
law 11145
subst 11093 8962 10904 11144 11146
subst 11035 11075 11036 11092 11147
subst 11035 11036 10905 11074 11148
refl 11032
law 11150
subst 11034 8963 10905 11149 11151
= 10762 8999
spec 10288 1 10289
refl 10758
law 11155
subst 11153 8 13 11154 11156
subst 10903 11032 10906 11152 11157
subst 10903 10906 10797 11031 11158
refl 10759
law 11160
subst 10902 10758 10797 11159 11161
subst 10792 10798 10790 10901 11162
subst 10791 10759 10790 11163 11161
+ 10787 10913
+ 6382 132
+ 10801 11166
+ 17 11167
+ 11168 10916
= 11169 1
+ 2730 10786
+ 10783 11171
+ 1 11172
+ 5 11173
+ 927 11167
+ 10800 11175
+ 5 11176
+ 17 11177
= 11178 1
+ 5 11172
+ 1 11180
+ 17 11176
+ 5 11182
= 11183 8
= 11182 1
+ 5 11171
+ 10783 11186
+ 17 11175
+ 10800 11188
= 11189 10819
+ 17 10826
+ 927 25
= 11191 11192
+ 5 118
= 10854 11194
all 11195
spec 34 5 1767
spec 11196 2730 11197
spec 11193 10786 11198
refl 11187
law 11200
subst 11190 11186 10788 11199 11201
+ 17 10819
+ 10800 25
= 11203 11204
spec 11196 10783 11197
spec 11205 11171 11206
subst 11185 11187 10789 11202 11207
refl 11181
law 11209
subst 11184 11180 10789 11208 11210
spec 11196 1 11197
spec 32 11172 11212
subst 11179 11181 10790 11211 11213
+ 10786 10913
+ 5 11215
+ 11167 10916
+ 17 11217
= 11218 25
= 11217 1
+ 2730 10785
+ 10783 11221
+ 1 11222
+ 10784 11223
+ 927 11166
+ 10800 11225
+ 5 11226
+ 10801 11227
= 11228 1
+ 10784 11222
+ 1 11230
+ 10801 11226
+ 5 11232
= 11233 8
= 11232 1
+ 10784 11221
+ 10783 11236
+ 10801 11225
+ 10800 11238
= 11239 10819
+ 10801 10826
+ 10801 1
+ 927 11242
= 11241 11243
+ 10839 1
+ 5 11245
= 10842 11246
all 11247
spec 34 10784 1767
spec 11248 2730 11249
spec 11244 10785 11250
refl 11237
law 11252
subst 11240 11236 11171 11251 11253
+ 10801 10819
+ 10800 11242
= 11255 11256
spec 11248 10783 11249
spec 11257 11221 11258
subst 11235 11237 11172 11254 11259
refl 11231
law 11261
subst 11234 11230 11172 11260 11262
+ 10801 8
+ 5 11242
= 11264 11265
spec 11248 1 11249
spec 11266 11222 11267
subst 11229 11231 11173 11263 11268
+ 10785 10913
+ 10784 11270
+ 11166 10916
+ 10801 11272
= 11273 11242
= 11272 1
+ 2730 117
+ 10783 11276
+ 1 11277
+ 273 11278
+ 927 132
+ 10800 11280
+ 5 11281
+ 6382 11282
= 11283 1
+ 273 11277
+ 1 11285
+ 6382 11281
+ 5 11287
= 11288 8
= 11287 1
+ 273 11276
+ 10783 11291
+ 6382 11280
+ 10800 11293
= 11294 10819
+ 6382 10826
+ 927 10835
= 11296 11297
+ 7197 8
+ 7197 1
+ 5 11300
= 11299 11301
all 11302
spec 34 273 1767
spec 11303 2730 11304
spec 11298 117 11305
refl 11292
law 11307
subst 11295 11291 11221 11306 11308
+ 6382 10819
+ 10800 10835
= 11310 11311
spec 11303 10783 11304
spec 11312 11276 11313
subst 11290 11292 11222 11309 11314
refl 11286
law 11316
subst 11289 11285 11222 11315 11317
+ 6382 8
+ 5 10835
= 11319 11320
spec 11303 1 11304
spec 11321 11277 11322
subst 11284 11286 11223 11318 11323
+ 117 10913
+ 273 11325
+ 132 10916
+ 6382 11327
= 11328 10835
= 11327 1
+ 117 10912
+ 1 11331
+ 132 10915
+ 5 11333
= 11334 8
= 11333 1
+ 117 2730
+ 10783 11337
+ 132 927
+ 10800 11339
= 11340 10819
= 133 9728
spec 15 117 1767
spec 11342 2730 11343
refl 11338
law 11345
subst 11341 11337 11276 11344 11346
+ 132 10819
+ 10800 133
= 11348 11349
+ 272 8
+ 5 1334
= 11351 11352
all 11353
spec 34 117 1767
spec 11354 10783 11355
spec 11350 2730 11356
subst 11336 11338 11277 11347 11357
refl 11332
law 11359
subst 11335 11331 11277 11358 11360
spec 11354 1 11355
spec 5918 10912 11362
subst 11330 11332 11278 11361 11363
refl 11326
law 11365
subst 11329 11325 11278 11364 11366
+ 11166 1
+ 6382 133
= 11368 11369
+ 7197 5
+ 11371 1
= 11372 11299
all 11373
spec 23 273 1767
spec 11374 117 11375
spec 11370 10913 11376
subst 11275 11326 11279 11367 11377
subst 11275 11279 11223 11324 11378
refl 11271
law 11380
subst 11274 11270 11223 11379 11381
+ 11167 1
+ 10801 11368
= 11383 11384
spec 10844 10785 10845
spec 11385 10913 11386
subst 11220 11271 11224 11382 11387
subst 11220 11224 11173 11269 11388
refl 11216
law 11390
subst 11219 11215 11173 11389 11391
+ 11168 1
+ 17 11383
= 11393 11394
spec 10856 10786 10857
spec 11395 10913 11396
subst 11170 11216 11174 11392 11397
subst 11170 11174 10790 11214 11398
+ 10787 9554
+ 11168 10775
= 11401 11393
= 10775 1
* 10905 1
* 10909 5
= 11405 1
* 10904 1
+ 55 11407
* 10908 5
+ 238 11409
= 11410 1
+ 1 11407
+ 5 11409
= 11413 8
= 11409 1
+ 5010 1273
* 10799 5
+ 11417 7121
= 11418 1
+ 10783 1273
+ 10800 7121
= 11421 10819
= 1544 5662
spec 66 272 1767
spec 11423 1 11424
refl 11420
law 11426
subst 11422 1273 2730 11425 11427
+ 1 7121
= 11418 11429
= 11417 1
* 132 2730
* 272 927
= 11433 1
* 2707 272
* 273 1
* 5 1273
= 11436 11437
spec 85 132 5792
spec 11438 272 11439
* 1418 272
* 4991 589
= 11442 5662
spec 4953 1 4954
refl 11441
law 11445
subst 11443 1418 2707 11444 11446
= 1 11442
spec 7125 1 7126
spec 4994 272 11449
subst 11448 11441 11432 11450 11446
subst 11434 11441 11435 11447 11451
subst 11434 11435 10783 11440 11452
* 272 7121
= 11454 1273
refl 5011
law 11456
subst 11455 1273 2730 11425 11457
* 10799 1
* 272 1544
= 11459 11460
spec 7125 272 7126
spec 11461 1 11462
subst 11431 5011 11432 11458 11463
subst 11431 11432 10783 11453 11464
refl 11416
law 11466
subst 11430 5010 10783 11465 11467
subst 11419 11420 10912 11428 11468
* 10908 1
+ 11459 1544
= 11470 11471
* 11066 1
* 10838 1
+ 11474 59
= 11473 11475
all 11476
spec 80 4960 1767
spec 11477 272 11478
spec 11472 1 11479
subst 11415 11416 10912 11469 11480
refl 11412
law 11482
subst 11414 11407 10912 11481 11483
+ 1 11409
= 11410 11485
refl 11408
law 11487
subst 11486 55 1 1942 11488
subst 11411 11412 10913 11484 11489
* 10909 1
+ 55 11470
= 11491 11492
spec 11116 10904 11117
spec 11493 1 11494
subst 11406 11408 10913 11490 11495
= 10775 64
subst 11497 8963 10905 11149 10778
subst 11403 11404 10913 11496 11498
refl 11400
law 11500
subst 11402 9554 10913 11499 11501
+ 1 10775
= 10781 11503
= 10772 1
= 10772 9728
= 10771 1
= 10771 70
refl 10765
law 11509
subst 11508 8963 10905 11149 11510
subst 11507 10939 10794 10984 11511
refl 10766
law 11513
subst 11506 10765 10794 11512 11514
subst 11505 10822 10787 10860 11515
+ 10766 9554
refl 11517
law 11518
subst 11504 10766 10787 11516 11519
subst 10782 11400 11165 11502 11520
subst 10782 11165 10790 11399 11521
subst 10782 10790 10759 11164 11522
subst 10774 9554 17 10780 11523
subst 10764 10766 589 10770 11524
mp 10760 10761 11525
intro 11526
mp 10757 1767 11527
intro 11528
gen 11529
mp 10751 1767 11530
intro 11531
dne 11532
mp 10748 1767 11533
intro 11534
gen 11535
mp 542 10743 11536
intro 11537
dne 11538
mp 556 10737 11539
intro 11540
intro 11541
intro 11542
gen 11543
gen 11544
gen 11545
gen 11546
gen 11547
mp 566 10730 11548
intro 11549
+ 4947 17
* 743 11551
+ 117 11552
= 11553 1
* 1 4968
* 1 4287
* 117 117
* 17 11557
* 1 11558
+ 17 4287
+ 5 11560
+ 11559 11561
+ 11556 11562
+ 11555 11563
+ 64 11564
* 5 11551
+ 11566 117
* 11567 638
+ 11568 17
= 1 11569
= 11569 1
+ 11559 11560
+ 11556 11572
+ 11555 11573
+ 64 11574
+ 11575 5
* 5 4949
* 132 132
* 117 11578
* 5 11579
+ 117 1943
+ 11580 11581
+ 4957 11582
+ 11577 11583
+ 4050 11584
+ 11585 17
= 11586 1
+ 11574 5
+ 64 11588
+ 11584 17
+ 4050 11590
+ 4050 1
= 11591 11592
= 11590 1
+ 11573 5
+ 11555 11595
+ 11583 17
+ 11577 11597
+ 11577 1
= 11598 11599
= 11597 1
+ 11572 5
+ 11556 11602
+ 11582 17
+ 4957 11604
+ 4957 1
= 11605 11606
= 11604 1
+ 11560 5
+ 11559 11609
+ 11581 17
+ 11580 11611
+ 11580 1
= 11612 11613
= 11611 1
+ 5 4287
+ 17 11616
+ 117 25
+ 17 118
= 11618 11619
spec 5919 5 5920
spec 11620 4287 11621
+ 4287 5
+ 17 11623
+ 1943 17
+ 117 11625
= 11626 118
+ 1943 1
+ 1 1943
= 11628 11629
spec 15 4287 1767
spec 11630 5 11631
refl 11624
law 11633
subst 11627 11623 11616 11632 11634
+ 11581 1
+ 117 11628
= 11636 11637
spec 5938 4287 5939
spec 11638 5 11639
subst 11615 11624 11617 11635 11640
subst 11615 11617 11561 11622 11641
refl 11610
law 11643
subst 11614 11609 11561 11642 11644
+ 11582 1
+ 11580 11636
= 11646 11647
* 272 272
* 132 11649
* 17 11650
+ 11651 5
+ 11652 1
+ 11651 8
= 11653 11654
all 11655
spec 23 11559 1767
spec 11656 11560 11657
spec 11648 5 11658
subst 11608 11610 11562 11645 11659
refl 11603
law 11661
subst 11607 11602 11562 11660 11662
+ 11583 1
+ 4957 11646
= 11664 11665
* 17 4960
+ 11667 5
+ 11668 1
+ 11667 8
= 11669 11670
all 11671
spec 23 11556 1767
spec 11672 11572 11673
spec 11666 5 11674
subst 11601 11603 11563 11663 11675
refl 11596
law 11677
subst 11600 11595 11563 11676 11678
+ 11584 1
+ 11577 11664
= 11680 11681
* 17 874
+ 11683 5
+ 11684 1
+ 11683 8
= 11685 11686
all 11687
spec 23 11555 1767
spec 11688 11573 11689
spec 11682 5 11690
subst 11594 11596 11564 11679 11691
refl 11589
law 11693
subst 11593 11588 11564 11692 11694
+ 11585 1
+ 4050 11680
= 11696 11697
+ 11623 1
+ 4287 8
= 11699 11700
all 11701
spec 23 64 1767
spec 11702 11574 11703
spec 11698 5 11704
subst 11587 11589 11565 11695 11705
= 11569 42
= 11568 1
+ 11556 17
+ 64 11709
* 11710 5855
+ 4957 117
+ 4050 11712
* 11713 5911
= 11714 1
+ 64 11555
+ 11716 11573
+ 4050 11577
+ 11718 1
+ 4050 11599
= 11719 11720
spec 11702 11555 11703
spec 11721 11573 11722
* 64 5855
* 11709 5855
+ 11724 11725
* 4050 5911
* 11712 5911
+ 11727 11728
= 11729 1
+ 11716 11725
+ 11718 11728
= 11732 11719
= 11728 1
+ 11556 11559
+ 11735 11560
+ 4957 11580
+ 11737 1
+ 4957 11613
= 11738 11739
spec 11672 11559 11673
spec 11740 11560 11741
* 11556 5855
* 17 5855
+ 11743 11744
* 4957 5911
* 117 5911
+ 11746 11747
= 11748 1
+ 11735 11744
+ 11737 11747
= 11751 11738
= 11747 1
+ 10952 4287
* 117 51
+ 11755 1943
= 11756 11629
spec 53 17 1767
refl 11754
law 11759
subst 11757 10952 17 11758 11760
* 117 309
+ 11755 331
= 11762 11763
* 132 8
+ 2586 1418
= 11765 11766
all 11767
spec 74 17 1767
spec 11768 51 11769
spec 11764 117 11770
subst 11753 11754 11560 11761 11771
refl 11750
law 11773
subst 11752 11744 11560 11772 11774
+ 1 11747
= 11748 11776
= 11746 1
* 11556 51
* 11556 117
+ 11779 11780
* 4957 51
* 4957 132
+ 11782 11783
= 11784 1
+ 11556 11780
+ 4957 11783
= 11787 11606
= 11783 1
* 4287 117
* 1 11790
* 1943 132
* 5 11792
= 11793 59
* 1943 1
* 117 1418
= 11795 11796
all 5803
spec 86 17 1767
spec 11798 117 11799
spec 11797 117 11800
refl 11791
law 11802
subst 11794 11790 11558 11801 11803
* 4957 1
* 5 11795
= 11805 11806
spec 85 4287 5792
spec 11807 117 11808
subst 11789 11791 11559 11804 11809
refl 11786
law 11811
subst 11788 11780 11559 11810 11812
+ 1 11783
= 11784 11814
spec 53 11556 1767
refl 11781
law 11817
subst 11815 11779 11556 11816 11818
subst 11785 11786 11735 11813 11819
* 4957 309
+ 11782 11805
= 11821 11822
* 11667 8
* 11667 5
* 11667 1
+ 11825 11826
= 11824 11827
all 11828
spec 74 11556 1767
spec 11829 51 11830
spec 11823 117 11831
subst 11778 11781 11735 11820 11832
refl 11745
law 11834
subst 11777 11743 11735 11833 11835
subst 11749 11750 11736 11775 11836
* 11712 1
+ 11805 331
= 11838 11839
* 11668 1
+ 11826 59
= 11841 11842
all 11843
spec 80 11556 1767
spec 11844 17 11845
spec 11840 5855 11846
subst 11734 11745 11736 11837 11847
subst 11734 11736 11573 11742 11848
refl 11731
law 11850
subst 11733 11725 11573 11849 11851
+ 1 11728
= 11729 11853
= 11727 1
* 64 51
* 64 117
+ 11856 11857
* 4050 51
* 4050 132
+ 11859 11860
= 11861 1
+ 64 11857
+ 4050 11860
= 11864 11592
* 4050 1
* 5 70
= 11866 11867
spec 85 5 5792
spec 11868 117 11869
refl 11863
law 11871
subst 11865 11857 11555 11870 11872
+ 1 11860
= 11861 11874
spec 53 64 1767
refl 11858
law 11877
subst 11875 11856 64 11876 11878
subst 11862 11863 11716 11873 11879
* 4050 309
+ 11859 11866
= 11881 11882
* 4287 8
* 4287 5
* 4287 1
+ 11885 11886
= 11884 11887
all 11888
spec 74 64 1767
spec 11889 51 11890
spec 11883 117 11891
subst 11855 11858 11716 11880 11892
refl 11726
law 11894
subst 11854 11724 11716 11893 11895
subst 11730 11731 11717 11852 11896
* 11713 1
+ 11866 11838
= 11898 11899
* 11623 1
+ 11886 59
= 11901 11902
all 11903
spec 80 64 1767
spec 11904 11709 11905
spec 11900 5855 11906
subst 11715 11726 11717 11897 11907
subst 11715 11717 11575 11723 11908
* 11710 376
* 11713 638
= 11911 11898
= 638 1
spec 11342 51 11343
= 1 5923
= 5923 1
= 11127 198
add0 117
law 11918
refl 5890
law 11920
subst 11917 5636 117 11919 11921
addS 117 0
law 11923
subst 11916 5890 376 11922 11924
refl 5886
law 11926
subst 11915 5886 376 11925 11927
subst 11913 5886 5855 11914 11928
refl 11910
law 11930
subst 11912 376 5855 11929 11931
* 1 638
= 11568 11933
= 11567 1
+ 64 11556
+ 11936 17
+ 4050 4957
+ 11938 1
+ 4050 11606
= 11939 11940
spec 11702 11556 11703
spec 11941 17 11942
= 11567 5882
= 11566 1
* 1 11616
* 5 25
+ 4050 59
= 11947 11948
spec 73 5 11002
spec 11949 4287 11950
= 11566 59
= 11551 1
= 11551 42
spec 4982 17 4983
refl 522
law 11956
subst 11954 426 4287 11955 11957
subst 11953 11623 11616 11632 11958
refl 525
law 11960
subst 11952 522 11616 11959 11961
subst 11945 11946 11936 11951 11962
refl 526
law 11964
subst 11944 525 11936 11963 11965
subst 11935 11937 11710 11943 11966
refl 527
law 11968
subst 11934 526 11710 11967 11969
subst 11708 11910 11711 11932 11970
subst 11708 11711 11575 11909 11971
refl 528
law 11973
subst 11707 527 11575 11972 11974
subst 11571 11576 11565 11706 11975
subst 11570 528 11565 11976 11974
+ 11559 11616
+ 11556 11978
+ 11555 11979
+ 64 11980
+ 17 11981
+ 17 1943
+ 11580 11983
+ 4957 11984
+ 11577 11985
+ 4050 11986
+ 117 11987
= 11988 1
+ 17 11980
+ 64 11990
+ 117 11986
+ 4050 11992
= 11993 11592
= 11992 1
+ 17 11979
+ 11555 11996
+ 117 11985
+ 11577 11998
= 11999 11599
= 11998 1
+ 17 11978
+ 11556 12002
+ 117 11984
+ 4957 12004
= 12005 11606
= 12004 1
+ 11559 11617
+ 117 11983
+ 11580 12009
= 12010 11613
refl 12008
law 12012
subst 12011 11617 11561 11622 12013
+ 117 11613
+ 11580 118
= 12015 12016
spec 5919 11559 5920
spec 12017 11616 12018
subst 12007 12008 11562 12014 12019
refl 12003
law 12021
subst 12006 12002 11562 12020 12022
+ 117 11606
+ 4957 118
= 12024 12025
spec 5919 11556 5920
spec 12026 11978 12027
subst 12001 12003 11563 12023 12028
refl 11997
law 12030
subst 12000 11996 11563 12029 12031
+ 117 11599
+ 11577 118
= 12033 12034
spec 5919 11555 5920
spec 12035 11979 12036
subst 11995 11997 11564 12032 12037
refl 11991
law 12039
subst 11994 11990 11564 12038 12040
+ 117 11592
+ 4050 118
= 12042 12043
spec 5919 64 5920
spec 12044 11980 12045
subst 11989 11991 11565 12041 12046
= 11553 118
= 11552 1
+ 1 1048
+ 51 12050
* 12051 11616
+ 5 4963
+ 51 12053
* 12054 11983
= 12055 1
+ 11555 11735
+ 64 12057
+ 11616 12058
+ 11577 11737
+ 4050 12060
+ 11983 12061
= 12062 1
+ 11559 4287
+ 11556 12064
+ 11555 12065
+ 64 12066
+ 5 12067
+ 11580 1943
+ 4957 12069
+ 11577 12070
+ 4050 12071
+ 17 12072
= 12073 1
+ 5 12066
+ 64 12075
+ 17 12071
+ 4050 12077
= 12078 11592
= 12077 1
+ 5 12065
+ 11555 12081
+ 17 12070
+ 11577 12083
= 12084 11599
= 12083 1
+ 5 12064
+ 11556 12087
+ 17 12069
+ 4957 12089
= 12090 11606
+ 17 11613
+ 11580 25
= 12092 12093
spec 11196 11559 11197
spec 12094 4287 12095
refl 12088
law 12097
subst 12091 12087 11978 12096 12098
+ 17 11606
+ 4957 25
= 12100 12101
spec 11196 11556 11197
spec 12102 12064 12103
subst 12086 12088 11979 12099 12104
refl 12082
law 12106
subst 12085 12081 11979 12105 12107
+ 17 11599
+ 11577 25
= 12109 12110
spec 11196 11555 11197
spec 12111 12065 12112
subst 12080 12082 11980 12108 12113
refl 12076
law 12115
subst 12079 12075 11980 12114 12116
+ 17 11592
+ 4050 25
= 12118 12119
spec 11196 64 11197
spec 12120 12066 12121
subst 12074 12076 11981 12117 12122
+ 4287 12058
+ 5 12124
+ 1943 12061
+ 17 12126
= 12127 25
= 12126 1
+ 4287 12057
+ 64 12130
+ 1943 12060
+ 4050 12132
= 12133 11592
= 12132 1
+ 4287 11735
+ 11555 12136
+ 1943 11737
+ 11577 12138
= 12139 11599
= 12138 1
+ 4287 11559
+ 11556 12142
+ 1943 11580
+ 4957 12144
= 12145 11606
spec 11630 11559 11631
refl 12143
law 12148
subst 12146 12142 12064 12147 12149
+ 1943 11606
+ 4957 11628
= 12151 12152
+ 4960 8
+ 4960 1
+ 5 12155
= 12154 12156
all 12157
spec 34 4287 1767
spec 12158 11556 12159
spec 12153 11559 12160
subst 12141 12143 12065 12150 12161
refl 12137
law 12163
subst 12140 12136 12065 12162 12164
+ 1943 11599
+ 11577 11628
= 12166 12167
spec 12158 11555 12159
spec 12168 11735 12169
subst 12135 12137 12066 12165 12170
refl 12131
law 12172
subst 12134 12130 12066 12171 12173
+ 1943 11592
+ 4050 11628
= 12175 12176
spec 12158 64 12159
spec 12177 12057 12178
subst 12129 12131 12067 12174 12179
refl 12125
law 12181
subst 12128 12124 12067 12180 12182
+ 11983 1
+ 17 11628
= 12184 12185
spec 10856 4287 10857
spec 12186 12058 12187
subst 12063 12125 12068 12183 12188
subst 12063 12068 11981 12123 12189
* 51 11616
* 12050 11616
+ 12191 12192
* 51 11983
* 12053 11983
+ 12194 12195
= 12196 1
+ 11616 12192
+ 11983 12195
= 12199 12184
= 12195 1
+ 11555 11559
+ 11936 12202
+ 11577 11580
+ 11938 12204
= 12205 1
+ 11556 12202
+ 64 12207
+ 4957 12204
+ 4050 12209
= 12210 11592
+ 4957 11599
+ 11577 11606
= 12212 12213
+ 11667 1
+ 5 12215
= 11670 12216
all 12217
spec 34 11556 1767
spec 12218 11555 12219
spec 12214 11559 12220
refl 12208
law 12222
subst 12211 12207 12057 12221 12223
spec 11941 12202 11942
subst 12206 12208 12058 12224 12225
* 1048 11616
+ 11946 12227
* 5 11983
* 4963 11983
+ 12229 12230
= 12231 1
+ 11936 12227
+ 11938 12230
= 12234 11939
= 12230 1
* 1048 5
* 1048 4287
+ 12237 12238
* 4963 17
* 4963 1943
+ 12240 12241
= 12242 1
+ 11555 12238
+ 11577 12241
= 12245 11599
= 12241 1
* 117 4287
* 1 12248
* 132 1943
* 5 12250
= 12251 59
= 12250 1
* 426 117
* 4947 132
= 12255 2707
refl 12254
law 12257
subst 12256 426 4287 11955 12258
= 1 12255
* 4947 1
* 132 331
= 12261 12262
spec 4995 17 4996
spec 12263 117 12264
subst 12260 12254 12248 12265 12258
subst 12253 12254 11790 12259 12266
subst 12253 11790 11558 11801 12267
refl 12249
law 12269
subst 12252 12248 11558 12268 12270
spec 5791 4287 5793
subst 12247 12249 11559 12271 12272
refl 12244
law 12274
subst 12246 12238 11559 12273 12275
+ 1 12241
= 12242 12277
= 12240 1
* 1 153
* 5 151
= 12281 59
refl 12280
law 12283
subst 12282 153 4968 4984 12284
spec 5791 5 5793
subst 12279 12280 11555 12285 12286
refl 12239
law 12288
subst 12278 12237 11555 12287 12289
subst 12243 12244 12202 12276 12290
* 4963 25
+ 12240 5789
= 12292 12293
* 4965 8
* 4965 5
* 4965 1
+ 12296 12297
= 12295 12298
all 12299
spec 74 1048 1767
spec 12300 5 12301
spec 12294 4287 12302
subst 12236 12239 12202 12291 12303
refl 12233
law 12305
subst 12235 12227 12202 12304 12306
+ 1 12230
= 12231 12308
refl 12228
law 12310
subst 12309 11946 11936 11951 12311
subst 12232 12233 12203 12307 12312
* 12053 1
+ 59 5789
= 12314 12315
spec 79 1048 11027
spec 12316 11616 12317
subst 12201 12228 12203 12313 12318
subst 12201 12203 12058 12226 12319
refl 12198
law 12321
subst 12200 12192 12058 12320 12322
+ 1 12195
= 12196 12324
= 12194 1
* 51 4287
+ 238 12327
* 51 1943
+ 6589 12329
= 12330 1
+ 5 12327
+ 17 12329
= 12333 25
spec 56 4287 1767
refl 12332
law 12336
subst 12334 12327 4287 12335 12337
+ 1 12329
= 12330 12339
spec 56 5 1767
refl 12328
law 12342
subst 12340 238 5 12341 12343
subst 12331 12332 11616 12338 12344
* 51 25
+ 6589 55
= 12346 12347
* 51 8
+ 238 55
= 12349 12350
all 12351
spec 74 51 1767
spec 12352 5 12353
spec 12348 4287 12354
subst 12326 12328 11616 12345 12355
refl 12193
law 12357
subst 12325 12191 11616 12356 12358
subst 12197 12198 12059 12323 12359
* 12054 1
+ 55 12314
= 12361 12362
spec 11116 12050 11117
spec 12363 11616 12364
subst 12056 12193 12059 12360 12365
subst 12056 12059 11981 12190 12366
* 12051 522
* 12054 11551
= 12369 12361
refl 12368
law 12371
subst 12370 522 11616 11959 12372
* 1 11551
= 11552 12374
= 743 1
+ 12050 51
+ 12053 51
= 12378 1
+ 51 1048
+ 1 12380
+ 5 309
+ 51 8
= 12382 12383
spec 34 1 1767
spec 33 51 12385
spec 12384 1048 12386
+ 1048 51
+ 1 12388
+ 4963 51
+ 5 12390
= 12391 8
+ 4963 1
+ 1 4963
= 12393 12394
spec 15 1048 1767
spec 12395 51 12396
refl 12389
law 12398
subst 12392 12388 12380 12397 12399
+ 12053 1
+ 5 12393
= 12401 12402
spec 22 1048 10898
spec 12403 51 12404
subst 12379 12389 12381 12400 12405
subst 12379 12381 12051 12387 12406
s 12050
= 1 12378
+ 12050 0
s 12410
+ 12053 0
s 12412
= 12413 198
add0 12050
law 12415
refl 12411
law 12417
subst 12414 12410 12050 12416 12418
addS 12050 0
law 12420
subst 12379 12411 12408 12419 12421
refl 12377
law 12423
subst 12409 12377 12408 12422 12424
= 743 198
= 645 1
* 5855 1
* 5911 5
= 12429 1
+ 55 331
+ 238 2586
= 12432 1
+ 1 331
+ 5 2586
= 12435 8
refl 12434
law 12437
subst 12436 331 1048 5796 12438
+ 1 2586
= 12432 12440
refl 12431
law 12442
subst 12441 55 1 1942 12443
subst 12433 12434 12050 12439 12444
* 5911 1
+ 55 1418
= 12446 12447
spec 11116 117 11117
spec 12448 1 12449
subst 12430 12431 12050 12445 12450
= 645 64
refl 381
law 12453
subst 12452 376 5855 11929 12454
subst 12427 12428 12050 12451 12455
refl 521
law 12457
subst 12426 381 12050 12456 12458
subst 12376 12408 12377 12425 12459
subst 12376 12377 12051 12407 12460
refl 523
law 12462
subst 12375 521 12051 12461 12463
subst 12049 12368 12052 12373 12464
subst 12049 12052 11981 12367 12465
refl 524
law 12467
subst 12048 523 11981 12466 12468
subst 11554 11982 11565 12047 12469
subst 11554 11565 528 11977 12470
gen 12471
gen 12472
gen 12473
gen 12474
mp 533 11550 12475
intro 12476
imp 500 10319
all 12478
imp 12479 89
all 12480
imp 12481 89
imp 209 12482
all 12483
spec 12483 1 1767
spec 97 1 1767
mp 97 12485 12486
intro 12487
imp 380 10319
all 12489
imp 12490 89
all 12491
imp 12492 89
imp 456 12493
imp 12483 12494
all 12495
= 7 0
imp 12497 89
all 12498
imp 12499 89
imp 12500 511
all 12501
imp 12502 89
all 12503
imp 12504 89
imp 102 12505
ind 12483
* 6 117
s 12508
* 12509 1
* 258 0
s 12511
= 12510 12512
imp 12513 89
all 12514
imp 12515 89
imp 12500 12516
all 12517
spec 12503 0 1767
spec 186 1 1767
imp 102 191
imp 256 12521
= 742 17
imp 12523 89
all 12524
imp 12525 89
imp 113 6700
imp 12526 12527
all 12528
spec 130 198 1767
spec 12529 0 12530
spec 12522 1 12531
mp 12500 12532 1767
mp 102 12533 2598
mp 185 12520 12534
intro 12535
dne 12536
intro 12537
gen 12538
mp 12518 12519 12539
intro 12540
intro 12541
mp 12506 12507 12542
spec 9513 5 9514
mp 107 12544 9516
mp 456 12545 1767
mp 209 1767 12546
= 7 638
imp 12548 89
all 12549
imp 12550 89
* 8994 17
s 12552
= 10329 12553
imp 12554 89
all 12555
imp 12556 89
imp 12551 12557
all 12558
imp 12559 89
all 12560
imp 12561 89
* 461 5
= 12563 10525
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
all 12568
= 118 117
imp 12570 89
all 12571
imp 12572 89
* 591 5
= 12574 10536
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
all 12579
imp 12580 89
imp 10310 12581
imp 10464 12582
imp 8992 12583
imp 8989 12584
imp 8551 3275
imp 322 12586
all 12587
* 762 5
s 10561
= 12589 12590
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
all 12595
imp 12596 89
imp 456 12597
imp 9119 12598
imp 12588 12599
imp 9038 12600
all 12601
= 309 596
imp 12603 89
all 12604
imp 12605 89
imp 441 3331
imp 322 12607
all 12608
* 795 5
* 8260 1
s 12611
= 12610 12612
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
all 12617
imp 12618 89
imp 456 12619
imp 452 12620
imp 12609 12621
imp 12606 12622
all 12623
all 12624
spec 477 117 1767
spec 12625 17 12626
spec 12602 17 12627
spec 12585 5 12628
mp 437 12629 1767
mp 448 12630 1767
spec 97 17 1767
mp 12573 12631 12632
mp 817 12633 1767
= 7 640
imp 12635 89
all 12636
imp 12637 89
* 10666 17
s 12639
= 10698 12640
imp 12641 89
all 12642
imp 12643 89
imp 12638 12644
all 12645
imp 12646 89
all 12647
imp 12648 89
= 7 866
imp 12650 89
all 12651
imp 12652 89
* 9263 1
* 9294 17
s 12655
= 12654 12656
imp 12657 89
all 12658
imp 12659 89
imp 12653 12660
all 12661
imp 12662 89
all 12663
imp 12664 89
* 132 12640
+ 12666 17
* 10666 12667
s 12668
= 10698 12669
imp 12670 89
all 12671
imp 12672 89
imp 12638 12673
all 12674
* 17 10525
+ 12676 1
spec 12663 12677 1767
* 795 1
= 12679 5
imp 12680 89
all 12681
imp 12682 89
s 10775
* 10378 12684
* 117 12684
+ 12686 5
* 8994 12687
s 12688
= 1 12669
* 10666 1
s 12691
* 132 12692
+ 12693 1
* 10666 12694
s 12695
* 10668 12692
= 12696 12697
* 9294 1
s 12699
* 5 12700
+ 12701 1
* 9294 12702
s 12703
* 9294 5
s 12705
* 12706 12700
= 12704 12707
all 12708
spec 488 8994 1767
spec 12709 117 12710
spec 12698 5 12711
refl 12689
law 12713
subst 12690 12689 12685 12712 12714
imp 2119 89
* 10668 12640
= 10698 12717
imp 12718 89
all 12719
imp 12720 89
* 9294 272
s 12722
= 12679 12723
imp 12724 89
all 12725
imp 12726 89
* 12723 5
= 12679 12728
imp 12729 89
all 12730
imp 12731 89
imp 12727 12732
= 10618 17
imp 12734 89
all 12735
imp 12736 89
= 10618 69
imp 12738 89
all 12739
imp 12740 89
imp 12737 12741
all 12742
* 198 589
s 12744
spec 342 12745 1767
spec 12743 10378 12746
spec 12733 12684 12747
= 7 272
imp 12749 89
all 12750
imp 12751 89
= 12654 12723
imp 12753 89
all 12754
imp 12755 89
imp 10695 12756
spec 12757 1 1767
spec 214 132 10262
spec 345 1 1767
spec 344 132 12760
mp 12638 12761 1767
mp 3252 12759 12762
mp 12716 12763 1767
mp 12752 12758 12764
mp 10702 12748 12765
mp 12721 1767 12766
intro 12767
* 9294 117
s 12769
* 12723 12770
= 12654 12771
imp 12772 89
all 12773
imp 12774 89
subst 1770 1 132 1767 2418
* 866 767
s 12777
* 12778 1
= 12779 5
imp 12780 89
all 12781
imp 12782 89
* 12684 10378
= 1 12717
* 10668 1
* 1 10668
= 12786 12787
spec 66 10378 1767
spec 12788 12684 12789
refl 12685
law 12791
subst 12785 12685 12784 12790 12792
* 8230 1
= 12794 12640
imp 12795 89
all 12796
imp 12797 89
= 12779 12770
imp 12799 89
all 12800
imp 12801 89
* 12770 5
= 12779 12803
imp 12804 89
all 12805
imp 12806 89
imp 12802 12807
* 1286 800
s 12809
* 12810 1
= 12811 17
imp 12812 89
all 12813
imp 12814 89
= 12811 69
imp 12816 89
all 12817
imp 12818 89
imp 12815 12819
all 12820
spec 342 8201 1767
spec 12821 12684 12822
spec 12808 10378 12823
* 8201 17
= 12825 12684
spec 12796 17 1767
mp 12826 12827 1767
intro 12828
mp 12798 12824 12829
subst 12783 12784 12685 12793 12830
subst 12775 132 1 12776 12831
mp 12721 1767 12832
intro 12833
mp 12716 12768 12834
intro 12835
dne 12836
subst 12683 12685 12689 12715 12837
intro 12838
gen 12839
mp 12675 12678 12840
intro 12841
mp 12665 1767 12842
intro 12843
gen 12844
mp 12566 1767 12845
intro 12846
dne 12847
mp 12649 1767 12848
intro 12849
gen 12850
mp 12569 12634 12851
intro 12852
dne 12853
mp 12562 1767 12854
intro 12855
gen 12856
mp 12481 12547 12857
intro 12858
dne 12859
intro 12860
intro 12861
gen 12862
mp 12496 12543 12863
mp 12484 12488 12864
intro 12865
intro 12866
gen 12867
gen 12868
mp 520 12477 12869
intro 12870
s 153
* 17 12872
+ 12873 5
* 117 12874
s 12875
= 12876 1
* 17 17
* 5 12878
* 1 12879
+ 1369 4050
+ 12880 12881
+ 51 12882
s 426
* 12884 12872
= 1 12885
= 12885 1
+ 51 4050
+ 51 1369
* 12888 12889
+ 51 4287
+ 51 4968
* 12891 12892
= 12893 1
+ 12880 4050
+ 12889 12895
* 5 11558
+ 12897 4287
+ 12892 12898
= 12899 1
+ 1369 12895
+ 51 12901
+ 4968 12898
+ 51 12903
= 12904 309
+ 12897 1
+ 4968 12906
+ 4968 1
+ 12897 12908
= 12907 12909
+ 4949 8
+ 4949 1
+ 5 12912
= 12911 12913
all 12914
spec 34 1369 1767
spec 12915 12880 12916
spec 12910 4050 12917
refl 12902
law 12919
subst 12905 12901 12882 12918 12920
+ 12892 1
+ 51 12908
= 12922 12923
+ 11112 1
= 12925 12383
all 12926
spec 23 51 1767
spec 12927 1369 12928
spec 12924 12895 12929
subst 12900 12902 12883 12921 12930
* 51 12889
* 4050 12889
+ 12932 12933
* 51 12892
* 4287 12892
+ 12935 12936
= 12937 1
+ 12889 12933
+ 12892 12936
= 12940 12922
= 12936 1
+ 4050 12880
+ 4287 1
+ 1 4287
= 12944 12945
spec 15 4050 1767
spec 12946 12880 12947
* 4050 1369
+ 11859 12949
* 4287 51
* 4287 4968
+ 12951 12952
= 12953 1
+ 4050 12949
+ 4287 12952
= 12956 12944
= 12952 1
* 1 12878
* 5 12959
* 5 11557
* 17 12961
= 12962 1
* 64 12878
spec 11868 12878 11869
* 59 12878
* 69 11557
* 1 11557
= 12967 12968
= 70 1369
spec 66 5 1767
spec 12970 1 12971
refl 12966
law 12973
subst 12969 59 64 12972 12974
= 1 12967
spec 4976 1 4977
spec 84 12878 12977
subst 12976 12966 12960 12978 12974
subst 12963 12966 12964 12975 12979
subst 12963 12964 12880 12965 12980
* 17 1369
* 5 12982
* 117 4968
* 17 12984
= 12985 70
= 12984 1
* 1369 17
* 4968 1
* 5 331
= 12989 12990
spec 85 17 5792
spec 12991 17 12992
* 70 17
* 153 117
= 12995 1048
= 331 1048
spec 66 17 1767
spec 12997 1 12998
refl 12994
law 13000
subst 12996 70 1369 12999 13001
= 1 12995
spec 11798 1 11799
spec 4975 17 13004
subst 13003 12994 12982 13005 13001
subst 12987 12994 12988 13002 13006
subst 12987 12988 12959 12993 13007
refl 12983
law 13009
subst 12986 12982 12959 13008 13010
* 17 331
= 11886 13012
spec 4976 17 4977
spec 13013 1369 13014
subst 12958 12983 12960 13011 13015
subst 12958 12960 12880 12981 13016
refl 12955
law 13018
subst 12957 12949 12880 13017 13019
+ 1 12952
= 12953 13021
spec 53 4050 1767
refl 12950
law 13024
subst 13022 11859 4050 13023 13025
subst 12954 12955 12943 13020 13026
* 4287 309
+ 12951 11886
= 13028 13029
* 1943 8
+ 4959 11795
= 13031 13032
all 13033
spec 74 4050 1767
spec 13034 51 13035
spec 13030 1369 13036
subst 12942 12950 12943 13027 13037
subst 12942 12943 12895 12948 13038
refl 12939
law 13040
subst 12941 12933 12895 13039 13041
+ 1 12936
= 12937 13043
= 12935 1
* 51 51
* 51 1369
+ 13046 13047
* 51 4968
+ 13046 13049
= 13050 1
+ 51 13047
+ 51 13049
= 13053 309
spec 56 1369 1767
refl 13052
law 13056
subst 13054 13047 1369 13055 13057
+ 1 13049
= 13050 13059
spec 56 51 1767
refl 13048
law 13062
subst 13060 13046 51 13061 13063
subst 13051 13052 12889 13058 13064
* 51 309
+ 13046 55
= 13066 13067
spec 12352 51 12353
spec 13068 1369 13069
subst 13045 13048 12889 13065 13070
refl 12934
law 13072
subst 13044 12932 12889 13071 13073
subst 12938 12939 12896 13042 13074
* 12891 1
+ 55 11886
= 13076 13077
spec 11116 4050 11117
spec 13078 12889 13079
subst 12894 12934 12896 13075 13080
subst 12894 12896 12883 12931 13081
* 12888 479
* 12891 12872
= 13084 13076
= 12872 1
+ 1369 51
+ 1 4968
= 12908 13088
spec 15 1369 1767
spec 13089 51 13090
s 1369
+ 4968 51
= 1 13093
= 13093 1
+ 1369 0
s 13096
+ 4968 0
s 13098
= 13099 198
add0 1369
law 13101
refl 13097
law 13103
subst 13100 13096 1369 13102 13104
addS 1369 0
law 13106
subst 13095 13097 13092 13105 13107
refl 13087
law 13109
subst 13094 13087 13092 13108 13110
= 12872 198
refl 479
law 13113
subst 13112 70 1369 12999 13114
subst 13086 13092 13087 13111 13115
subst 13086 13087 12889 13091 13116
refl 13083
law 13118
subst 13085 479 12889 13117 13119
* 1 12872
= 12885 13121
= 12884 1
+ 4050 51
spec 12946 51 12947
s 4050
+ 4287 51
= 1 13127
= 13127 1
+ 4050 0
s 13130
+ 4287 0
s 13132
= 13133 198
add0 4050
law 13135
refl 13131
law 13137
subst 13134 13130 4050 13136 13138
addS 4050 0
law 13140
subst 13129 13131 13126 13139 13141
refl 13124
law 13143
subst 13128 13124 13126 13142 13144
= 12884 198
spec 12997 5 12998
refl 484
law 13148
subst 13146 69 4050 13147 13149
subst 13123 13126 13124 13145 13150
subst 13123 13124 12888 13125 13151
refl 485
law 13153
subst 13122 484 12888 13152 13154
subst 12887 13083 12890 13120 13155
subst 12887 12890 12883 13082 13156
subst 12886 485 12883 13157 13154
+ 12882 51
+ 4968 4287
+ 12897 13160
+ 13161 51
= 13162 1
+ 51 12881
+ 12880 13164
+ 12897 309
+ 51 12906
= 13166 13167
* 17 11579
+ 13169 8
+ 13169 1
+ 5 13171
= 13170 13172
all 13173
spec 34 12880 1767
spec 13174 51 13175
spec 13168 12881 13176
+ 12881 51
+ 12880 13178
+ 13160 51
+ 12897 13180
= 13181 12906
= 13180 1
+ 1369 12888
+ 4968 309
= 13185 12923
spec 12915 51 12916
spec 13186 4050 13187
+ 1369 13124
+ 4968 13127
= 13190 12908
refl 13189
law 13192
subst 13191 13124 12888 13125 13193
+ 13160 1
+ 4968 12944
= 13195 13196
+ 4949 5
+ 13198 1
= 13199 12911
all 13200
spec 23 1369 1767
spec 13201 4050 13202
spec 13197 51 13203
subst 13183 13189 13184 13194 13204
subst 13183 13184 13164 13188 13205
refl 13179
law 13207
subst 13182 13178 13164 13206 13208
+ 13161 1
+ 12897 13195
= 13210 13211
+ 13169 5
+ 13213 1
= 13214 13170
all 13215
spec 23 12880 1767
spec 13216 12881 13217
spec 13212 51 13218
subst 13163 13179 13165 13209 13219
subst 13163 13165 12883 13177 13220
s 12882
= 1 13162
+ 12882 0
s 13224
+ 13161 0
s 13226
= 13227 198
add0 12882
law 13229
refl 13225
law 13231
subst 13228 13224 12882 13230 13232
addS 12882 0
law 13234
subst 13163 13225 13222 13233 13235
refl 13159
law 13237
subst 13223 13159 13222 13236 13238
= 12876 198
= 12875 1
* 1 4050
+ 13242 5
+ 1 13243
* 17 13244
* 5 4287
+ 13246 17
+ 5 13247
* 117 13248
= 13249 1
* 17 13243
+ 70 13251
* 117 13247
+ 153 13253
= 13254 1
+ 1369 13251
+ 4968 13253
= 13257 12908
= 13253 1
* 17 13242
+ 13260 69
* 117 13246
+ 13262 426
= 13263 1
+ 12880 69
+ 12897 426
= 13266 12906
refl 13265
law 13268
subst 13267 69 4050 13147 13269
+ 1 426
= 13263 13271
= 13262 1
* 17 4050
* 1 13274
* 5 12248
= 13276 59
= 12248 1
* 4050 17
spec 13013 17 13014
* 69 17
= 12254 1048
refl 13281
law 13283
subst 13282 69 4050 13147 13284
= 1 12254
* 117 70
= 1225 13287
spec 11798 5 11799
spec 13288 17 13289
subst 13286 13281 13274 13290 13284
subst 13278 13281 13279 13285 13291
subst 13278 13279 12879 13280 13292
refl 13275
law 13294
subst 13277 13274 12879 13293 13295
* 1369 4050
spec 12991 4050 12992
* 70 4050
* 153 4287
= 13300 11556
refl 13299
law 13302
subst 13301 70 1369 12999 13303
= 1 13300
spec 4975 4050 13004
subst 13305 13299 13260 13306 13303
subst 13273 13299 13297 13304 13307
subst 13273 13297 13275 13298 13308
subst 13273 13275 12880 13296 13309
refl 13261
law 13311
subst 13272 13260 12880 13310 13312
subst 13264 13265 12895 13270 13313
+ 13246 1
* 117 13315
+ 13262 331
= 13316 13317
spec 11768 13242 11769
spec 13318 5 13319
subst 13259 13261 12895 13314 13320
refl 13256
law 13322
subst 13258 13251 12895 13321 13323
+ 1 13253
= 13254 13325
refl 13252
law 13327
subst 13326 70 1369 12999 13328
subst 13255 13256 12901 13324 13329
spec 11768 1 11769
spec 10965 13243 13331
subst 13250 13252 12901 13330 13332
subst 13250 12901 12882 12918 13333
= 12875 331
= 12874 1
+ 13243 1
+ 13247 5
= 13338 1
+ 13242 13
+ 13246 8
+ 5 13315
= 13341 13342
* 17 1943
+ 13344 8
+ 13344 1
+ 5 13346
= 13345 13347
all 13348
spec 34 13242 1767
spec 13349 1 13350
spec 13343 5 13351
+ 13242 8
+ 13246 18
= 13354 13315
refl 13353
law 13356
subst 13355 8 13 11154 13357
+ 13247 1
+ 13246 25
= 13359 13360
+ 13344 5
+ 13362 1
= 13363 13345
all 13364
spec 23 13242 1767
spec 13365 5 13366
spec 13361 1 13367
subst 13339 13353 13340 13358 13368
subst 13339 13340 13244 13352 13369
= 12874 13
= 12873 1
* 5 12889
* 17 12892
= 13374 1
+ 5 13242
spec 10288 13242 10289
* 5 1369
+ 10949 13378
* 17 4968
+ 10952 13380
= 13381 1
+ 5 13378
+ 17 13380
= 13384 25
= 13380 1
* 64 17
spec 11868 17 11869
* 59 17
* 69 117
= 13390 1048
refl 13389
law 13392
subst 13391 59 64 12972 13393
= 1 13390
spec 84 17 12977
subst 13395 13389 13378 13396 13393
subst 13386 13389 13387 13394 13397
subst 13386 13387 13242 13388 13398
refl 13383
law 13400
subst 13385 13378 13242 13399 13401
+ 1 13380
= 13381 13403
refl 13379
law 13405
subst 13404 10949 5 5603 13406
subst 13382 13383 13376 13402 13407
spec 10981 1369 10982
subst 13375 13379 13376 13408 13409
subst 13375 13376 13243 13377 13410
= 12873 70
refl 480
law 13413
subst 13412 479 12889 13117 13414
subst 13372 13373 13243 13411 13415
refl 481
law 13417
subst 13371 480 13243 13416 13418
subst 13336 13337 13244 13370 13419
refl 482
law 13421
subst 13335 481 13244 13420 13422
subst 13241 13245 12882 13334 13423
refl 483
law 13425
subst 13240 482 12882 13424 13426
subst 12877 13222 13159 13239 13427
subst 12877 13159 12883 13221 13428
subst 12877 12883 485 13158 13429
gen 13430
gen 13431
gen 13432
mp 489 12871 13433
intro 13434
* 7577 5
* 8201 1
s 13437
= 13436 13438
imp 13439 89
all 13440
imp 13441 89
imp 13442 89
all 13443
imp 13444 89
= 58 272
imp 13446 89
all 13447
spec 8991 198 1767
spec 313 1 1767
mp 313 13449 13450
= 118 132
imp 13452 89
all 13453
imp 13454 89
imp 712 191
imp 8842 13456
spec 12529 17 12530
spec 13457 117 13458
+ 198 5
= 13460 17
spec 498 5 1767
+ 6 17
= 13463 1
+ 51 13
+ 173 5
= 1 13466
= 13466 1
+ 5853 5
= 13469 1
+ 51 18
= 13471 309
refl 12383
law 13473
subst 13472 8 13 11154 13474
+ 5853 1
+ 51 25
= 13476 13477
spec 12927 5 12928
spec 13478 1 13479
subst 13470 12383 13465 13475 13480
= 13466 13
= 173 1
+ 5 51
spec 10288 51 10289
= 1 5881
= 5881 1
+ 5 0
s 13488
= 5889 198
add0 5
law 13491
refl 13489
law 13493
subst 13490 13488 5 13492 13494
addS 5 0
law 13496
subst 13487 13489 6 13495 13497
refl 13484
law 13499
subst 13486 13484 6 13498 13500
subst 13483 13484 11112 13485 13501
refl 7
law 13503
subst 13482 6 11112 13502 13504
subst 13468 12925 13465 13481 13505
subst 13467 7 13465 13506 13504
+ 309 5
spec 12927 1 12928
spec 12926 5 13509
= 13463 42
= 6 1
+ 1 51
spec 15 1 1767
spec 14 51 13514
= 1 13484
= 13484 1
+ 1 0
s 13518
= 13489 198
add0 1
law 13521
refl 13519
law 13523
subst 13520 13518 1 13522 13524
addS 1 0
law 13526
subst 13517 13519 198 13525 13527
refl 13513
law 13529
subst 13516 13513 198 13528 13530
subst 13512 13513 309 13515 13531
refl 13460
law 13533
subst 13511 198 309 13532 13534
subst 13464 13508 13465 13510 13535
subst 13464 13465 7 13507 13536
subst 13464 7 17 1767 13537
mp 13461 13462 13538
intro 13539
mp 500 13459 13540
mp 13455 13541 1767
mp 10310 13451 13542
* 9141 5
s 12794
= 13544 13545
imp 13546 89
all 13547
imp 13548 89
imp 13549 89
all 13550
imp 13551 89
* 7577 1
* 7576 7576
* 7576 13554
s 13555
= 13553 13556
imp 13557 89
all 13558
= 309 7576
imp 13560 89
all 13561
imp 13562 89
spec 424 457 1767
= 309 645
imp 13565 89
all 13566
imp 13567 89
imp 322 13568
imp 10472 13569
spec 329 173 1767
spec 13570 272 13571
mp 10468 13572 10503
mp 9038 13573 1767
mp 13563 13564 13574
* 640 767
s 13576
* 13577 5
s 12779
= 13578 13579
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
all 13584
imp 13585 89
* 638 17
* 638 9140
* 13587 13588
+ 13589 5
* 9141 13590
= 13591 13545
imp 13592 89
all 13593
imp 13594 89
* 376 7576
* 5185 13596
+ 13597 1
spec 13584 13598 1767
* 7577 13598
* 8201 13597
s 13601
= 13600 13602
spec 13593 13597 1767
= 13591 1
* 7577 13597
+ 13606 13553
* 9141 13589
+ 13608 13544
= 13609 1
+ 13606 13556
* 9140 9140
* 9140 13612
s 13613
+ 13608 13614
= 13615 1
* 590 13597
s 13617
+ 13606 13618
* 8139 13589
s 13620
+ 13608 13621
= 13622 1
+ 7577 590
* 13624 13597
s 13625
+ 9141 8139
* 13627 13589
s 13628
* 1 13589
s 13630
= 13629 13631
= 1 8230
= 8230 1
+ 376 173
* 13635 589
s 13636
+ 638 376
* 13638 596
s 13639
= 13640 1
+ 7576 590
s 13642
= 1 13627
+ 9141 1
+ 9140 1
s 13646
= 13645 13647
spec 11 7576 1767
spec 13648 590 13649
refl 13624
law 13651
subst 13644 13624 13643 13650 13652
= 13640 198
* 13638 1
+ 648 381
= 13655 13656
+ 640 5
* 13658 1
+ 9742 59
= 13659 13660
all 13661
spec 80 376 1767
spec 13662 173 13663
spec 13657 589 13664
refl 13637
law 13666
subst 13654 13636 13642 13665 13667
subst 13641 13643 13624 13653 13668
s 5685
= 8230 13670
+ 376 17
s 13672
= 1 13638
addS 376 17
law 13675
refl 13635
law 13677
subst 13674 13635 13673 13676 13678
= 640 198
+ 638 117
= 1 13681
refl 13672
law 13683
subst 13682 13672 132 1767 13684
refl 638
law 13686
subst 13680 132 13672 13685 13687
subst 11123 13673 13635 13679 13688
refl 8201
law 13690
subst 13671 638 13635 13689 13691
subst 13634 13637 13624 13669 13692
subst 13633 8201 13624 13693 13691
refl 13626
law 13695
subst 13632 13624 8201 13694 13696
+ 13606 13617
s 13698
+ 13608 13620
s 13700
= 13701 198
= 1 13628
* 13627 1
* 9141 1
* 8139 1
+ 13705 13706
= 13704 13707
+ 13577 5
* 13709 1
* 13577 1
+ 13711 59
= 13710 13712
all 13713
spec 80 7577 1767
spec 13714 590 13715
spec 13708 13597 13716
refl 13625
law 13718
subst 13703 13625 13698 13717 13719
refl 13699
law 13721
subst 13702 13698 13625 13720 13722
addS 13606 13617
law 13724
subst 13623 13699 13626 13723 13725
subst 13623 13626 13602 13697 13726
+ 13608 198
= 13615 13728
= 1 13620
= 13620 1
* 173 5185
* 589 13596
* 13732 13733
* 596 13588
* 1 13735
= 13736 13613
* 376 13587
= 1 13738
= 13738 1
* 173 5
* 376 13741
* 376 17
* 638 13743
= 13744 648
refl 13742
law 13746
subst 13745 13741 589 1767 13747
+ 13246 4968
+ 4050 13749
+ 5 13750
= 1 13744
= 13744 1
+ 5 4050
* 5855 13754
* 5911 11560
= 13756 1
+ 13754 13749
+ 11560 1
+ 17 12944
= 13759 13760
spec 10856 4050 10857
spec 13761 13749 13762
* 51 13754
* 117 13754
+ 13764 13765
* 51 11560
* 132 11560
+ 13767 13768
= 13769 1
+ 13754 13765
+ 11560 13768
= 13772 13759
= 13768 1
+ 4968 13246
+ 1 4949
= 12912 13776
spec 15 4968 1767
spec 13777 13246 13778
* 117 4050
+ 153 13780
* 132 4287
+ 151 13782
= 13783 1
+ 4968 13780
+ 4949 13782
= 13786 12912
= 13782 1
* 5 426
* 17 4947
= 13790 70
refl 13789
law 13792
subst 13791 426 4287 11955 13793
* 4968 17
spec 4972 17 4978
* 153 17
* 151 117
= 13798 1048
refl 13797
law 13800
subst 13799 153 4968 4984 13801
= 1 13798
spec 4990 17 4997
subst 13803 13797 13780 13804 13801
subst 13788 13797 13795 13802 13805
subst 13788 13795 13789 13796 13806
subst 13788 13789 13246 13794 13807
refl 13785
law 13809
subst 13787 13780 13246 13808 13810
+ 1 13782
= 13783 13812
refl 13781
law 13814
subst 13813 153 4968 4984 13815
subst 13784 13785 13775 13811 13816
* 132 25
+ 151 1418
= 13818 13819
* 272 8
+ 4991 1273
= 13821 13822
all 13823
spec 74 117 1767
spec 13824 5 13825
spec 13820 4050 13826
subst 13774 13781 13775 13817 13827
subst 13774 13775 13749 13779 13828
refl 13771
law 13830
subst 13773 13765 13749 13829 13831
+ 1 13768
= 13769 13833
= 13767 1
* 51 4050
+ 238 13836
+ 6589 12327
= 13838 1
+ 5 13836
+ 17 12327
= 13841 25
spec 56 4050 1767
refl 13840
law 13844
subst 13842 13836 4050 13843 13845
+ 1 12327
= 13838 13847
refl 13837
law 13849
subst 13848 238 5 12341 13850
subst 13839 13840 13754 13846 13851
spec 12348 4050 12354
subst 13835 13837 13754 13852 13853
refl 13766
law 13855
subst 13834 13764 13754 13854 13856
subst 13770 13771 13758 13832 13857
spec 12448 13754 12449
subst 13757 13766 13758 13858 13859
subst 13757 13758 13751 13763 13860
* 5855 13741
* 5911 13743
= 13863 12446
= 13743 1
* 5853 5
* 5855 17
= 13867 1
+ 238 69
+ 6589 426
= 13870 1
+ 5 69
+ 17 426
= 13873 25
refl 13872
law 13875
subst 13874 69 4050 13147 13876
= 13870 13271
refl 13869
law 13879
subst 13878 238 5 12341 13880
subst 13871 13872 13754 13877 13881
= 12428 12431
spec 11116 17 11117
spec 13883 5 13884
subst 13868 13869 13754 13882 13885
= 13743 1369
refl 13741
law 13888
subst 13887 173 5853 5901 13889
subst 13865 13866 13754 13886 13890
refl 13862
law 13892
subst 13864 13741 13754 13891 13893
* 1 13743
= 13744 13895
subst 13896 376 5855 11929 13747
subst 13753 13862 13755 13894 13897
subst 13753 13755 13751 13861 13898
subst 13752 13742 13751 13899 13747
+ 5 4968
* 5853 13901
+ 17 4949
* 5855 13903
= 13904 1
+ 4050 13246
+ 13901 13906
+ 4287 13344
+ 13903 13908
= 13909 1
+ 4968 13906
+ 5 13911
+ 4949 13908
+ 17 13913
= 13914 25
= 13913 1
+ 4050 13775
+ 4949 13344
+ 4287 13918
= 13919 12944
refl 13917
law 13921
subst 13920 13775 13749 13779 13922
+ 4949 12944
+ 4287 12912
= 13924 13925
+ 874 8
+ 874 1
+ 5 13928
= 13927 13929
all 13930
spec 34 4968 1767
spec 13931 4050 13932
spec 13926 13246 13933
subst 13916 13917 13750 13923 13934
refl 13912
law 13936
subst 13915 13911 13750 13935 13937
+ 13903 1
+ 17 12912
= 13939 13940
spec 10856 4968 10857
spec 13941 13906 13942
subst 13910 13912 13751 13938 13943
* 51 13901
* 17 13901
+ 13945 13946
* 51 13903
* 117 13903
+ 13948 13949
= 13950 1
+ 13901 13946
+ 13903 13949
= 13953 13939
= 13949 1
+ 69 13380
* 117 4949
+ 426 13957
= 13958 1
+ 4050 13380
+ 4287 13957
= 13961 12944
= 13957 1
* 4050 117
spec 13013 117 13014
* 426 132
= 13966 2707
refl 13390
law 13968
subst 13967 69 4050 13147 13969
= 1 13966
spec 13288 117 13289
subst 13971 13390 13380 13972 13969
subst 13963 13390 13964 13970 13973
subst 13963 13964 13246 13965 13974
refl 13960
law 13976
subst 13962 13380 13246 13975 13977
+ 1 13957
= 13958 13979
refl 13956
law 13981
subst 13980 69 4050 13147 13982
subst 13959 13960 13906 13978 13983
* 117 25
+ 426 331
= 13985 13986
spec 11768 5 11769
spec 13987 4968 13988
subst 13955 13956 13906 13984 13989
refl 13952
law 13991
subst 13954 13946 13906 13990 13992
+ 1 13949
= 13950 13994
= 13948 1
+ 238 13049
* 51 4949
+ 6589 13998
= 13999 1
+ 5 13049
+ 17 13998
= 14002 25
spec 56 4968 1767
refl 14001
law 14005
subst 14003 13049 4968 14004 14006
+ 1 13998
= 13999 14008
refl 13997
law 14010
subst 14009 238 5 12341 14011
subst 14000 14001 13901 14007 14012
spec 12348 4968 12354
subst 13996 13997 13901 14013 14014
refl 13947
law 14016
subst 13995 13945 13901 14015 14017
subst 13951 13952 13907 13993 14018
spec 13883 13901 13884
subst 13905 13947 13907 14019 14020
subst 13905 13907 13751 13944 14021
* 5853 5185
* 5855 13587
= 14024 12428
= 13587 1
* 5855 5
* 5911 17
= 14028 1
+ 238 153
+ 6589 151
= 14031 1
+ 5 153
+ 17 151
= 14034 25
refl 14033
law 14036
subst 14035 153 4968 4984 14037
+ 1 151
= 14031 14039
refl 14030
law 14041
subst 14040 238 5 12341 14042
subst 14032 14033 13901 14038 14043
spec 12448 5 12449
subst 14029 14030 13901 14044 14045
= 13587 1369
refl 5185
law 14048
subst 14047 376 5855 11929 14049
subst 14026 14027 13901 14046 14050
refl 14023
law 14052
subst 14025 5185 13901 14051 14053
* 1 13587
= 13738 14055
refl 13732
law 14057
subst 14056 173 5853 5901 14058
subst 13740 14023 13902 14054 14059
subst 13740 13902 13751 14022 14060
subst 13740 13751 13742 13900 14061
subst 13740 13742 7576 13748 14062
subst 13739 13732 7576 14063 14058
* 9140 1
= 14065 13613
= 1 13735
= 13735 1
* 589 376
* 14069 7576
* 596 638
* 14071 9140
* 1 9140
= 14072 14073
= 2099 5685
spec 66 589 1767
spec 14075 376 14076
refl 14070
law 14078
subst 14074 14069 7576 14077 14079
= 1 14072
* 14071 1
* 596 648
= 14082 14083
* 767 5
* 14085 1
* 767 59
= 14086 14087
all 14088
spec 86 589 1767
spec 14089 376 14090
spec 14084 7576 14091
subst 14081 14070 13733 14092 14079
subst 14068 14070 13554 14080 14093
refl 13733
law 14095
subst 14067 13733 13554 14094 14096
refl 13555
law 14098
subst 14066 13554 13733 14097 14099
subst 13737 7576 13732 14064 14100
* 13587 1
* 8139 14102
* 13738 2099
= 14103 14104
* 8185 59
* 645 2174
= 14106 14107
all 14108
* 6503 59
* 1021 70
= 14110 14111
all 14112
all 14113
spec 432 173 1767
spec 14114 589 14115
spec 14109 5185 14116
spec 14105 13596 14117
subst 13731 13734 13555 14101 14118
refl 13617
law 14120
subst 13730 13617 13555 14119 14121
refl 13611
law 14123
subst 13729 13555 13617 14122 14124
subst 13616 13619 13602 13727 14125
+ 13608 1
= 13609 14127
refl 13607
law 14129
subst 14128 13553 13556 1767 14130
subst 13610 13611 13602 14126 14131
+ 13589 1
* 9141 14133
+ 13608 13705
= 14134 14135
* 13577 8
+ 13578 13711
= 14137 14138
all 14139
spec 74 7577 1767
spec 14140 13597 14141
spec 14136 1 14142
subst 13605 13607 13602 14132 14143
mp 13603 13604 14144
intro 14145
mp 13595 13599 14146
intro 14147
mp 13586 1767 14148
intro 14149
gen 14150
mp 13559 13575 14151
intro 14152
dne 14153
mp 13552 1767 14154
intro 14155
gen 14156
mp 13448 13543 14157
intro 14158
dne 14159
mp 13445 1767 14160
intro 14161
gen 14162
mp 455 1767 14163
intro 14164
dne 14165
intro 14166
intro 14167
intro 14168
intro 14169
gen 14170
gen 14171
gen 14172
gen 14173
mp 478 13435 14174
intro 14175
* 4947 69
= 14177 1
* 117 83
* 117 69
* 132 14180
= 14181 1
* 117 11867
* 151 153
= 1 14184
spec 4990 70 4997
refl 428
law 14187
subst 14185 428 14183 14186 14188
= 14181 1418
= 14180 1
* 17 153
= 1 14192
= 14192 1
= 14192 70
refl 11867
law 14196
subst 14195 70 1369 12999 14197
subst 14194 13378 13242 13399 14198
subst 14193 11867 13242 14199 14197
* 17 64
= 13780 1
* 1 69
= 13789 59
refl 14203
law 14205
subst 14204 69 4050 13147 14206
* 1369 5
spec 12991 5 12992
* 70 5
= 13797 1369
refl 14210
law 14212
subst 14211 70 1369 12999 14213
= 1 13797
spec 4975 5 13004
subst 14215 14210 14201 14216 14213
subst 14202 14210 14208 14214 14217
subst 14202 14208 14203 14209 14218
subst 14202 14203 13242 14207 14219
= 14180 331
refl 83
law 14222
subst 14221 59 64 12972 14223
subst 14191 14201 13242 14220 14224
subst 14191 13242 11867 14200 14225
refl 14179
law 14227
subst 14190 83 11867 14226 14228
subst 14182 14183 428 14189 14229
spec 12263 59 12264
subst 14178 14179 428 14230 14231
gen 14232
gen 14233
gen 14234
gen 14235
mp 433 14176 14236
intro 14237
spec 415 1 1767
mp 322 14239 1767
* 173 1
* 17 12878
s 14242
= 14241 14243
imp 14244 89
all 14245
imp 14246 89
s 59
* 6 14248
= 14249 419
spec 14245 14248 1767
s 64
* 198 14252
* 1 1
* 1 14254
s 14255
= 14253 14256
subst 1612 5 198 1767 2499
* 6 5
s 14259
* 7818 14260
= 14261 1
+ 14254 14255
+ 14254 14263
+ 14254 14264
+ 1 14265
+ 1 14266
+ 1 14267
+ 51 14268
+ 51 14269
* 198 198
* 198 14271
s 14272
* 6 6
* 6 14274
s 14275
= 1 14276
= 14276 1
+ 14269 51
+ 417 418
+ 417 14280
+ 417 14281
+ 5 14282
+ 5 14283
+ 5 14284
+ 51 14285
+ 14286 51
= 14287 1
+ 14268 51
+ 51 14289
+ 14285 51
+ 51 14291
= 14292 309
= 14291 1
+ 51 14267
+ 1 14295
spec 12384 14267 12386
+ 14267 51
+ 1 14298
+ 14284 51
+ 5 14300
= 14301 8
= 14300 1
+ 51 14266
+ 1 14304
spec 12384 14266 12386
+ 14266 51
+ 1 14307
+ 14283 51
+ 5 14309
= 14310 8
= 14309 1
+ 51 14265
+ 1 14313
spec 12384 14265 12386
+ 14265 51
+ 1 14316
+ 14282 51
+ 5 14318
= 14319 8
= 14318 1
+ 51 14264
+ 14254 14322
+ 417 309
+ 417 1
+ 51 14325
= 14324 14326
+ 12878 8
+ 12878 1
+ 5 14329
= 14328 14330
all 14331
spec 34 14254 1767
spec 14332 51 14333
spec 14327 14264 14334
+ 14264 51
+ 14254 14336
+ 14281 51
+ 417 14338
= 14339 14325
= 14338 1
+ 51 14263
+ 14254 14342
spec 14327 14263 14334
+ 14263 51
+ 14254 14345
+ 14280 51
+ 417 14347
= 14348 14325
= 14347 1
+ 51 14255
+ 14254 14351
spec 14327 14255 14334
+ 14255 51
+ 14254 14354
+ 418 51
+ 417 14356
= 14357 14325
+ 418 1
+ 1 418
= 14359 14360
spec 15 14255 1767
spec 14361 51 14362
refl 14355
law 14364
subst 14358 14354 14351 14363 14365
+ 14280 1
+ 417 14359
= 14367 14368
+ 12878 5
+ 14370 1
= 14371 14328
all 14372
spec 23 14254 1767
spec 14373 14255 14374
spec 14369 51 14375
subst 14350 14355 14352 14366 14376
subst 14350 14352 14342 14353 14377
refl 14346
law 14379
subst 14349 14345 14342 14378 14380
+ 14281 1
+ 417 14367
= 14382 14383
spec 14373 14263 14374
spec 14384 51 14385
subst 14341 14346 14343 14381 14386
subst 14341 14343 14322 14344 14387
refl 14337
law 14389
subst 14340 14336 14322 14388 14390
+ 14282 1
+ 417 14382
= 14392 14393
spec 14373 14264 14374
spec 14394 51 14395
subst 14321 14337 14323 14391 14396
subst 14321 14323 14313 14335 14397
refl 14317
law 14399
subst 14320 14316 14313 14398 14400
+ 14283 1
+ 5 14392
= 14402 14403
spec 22 14265 10898
spec 14404 51 14405
subst 14312 14317 14314 14401 14406
subst 14312 14314 14304 14315 14407
refl 14308
law 14409
subst 14311 14307 14304 14408 14410
+ 14284 1
+ 5 14402
= 14412 14413
spec 22 14266 10898
spec 14414 51 14415
subst 14303 14308 14305 14411 14416
subst 14303 14305 14295 14306 14417
refl 14299
law 14419
subst 14302 14298 14295 14418 14420
+ 14285 1
+ 5 14412
= 14422 14423
spec 22 14267 10898
spec 14424 51 14425
subst 14294 14299 14296 14421 14426
subst 14294 14296 14269 14297 14427
refl 14290
law 14429
subst 14293 14289 14269 14428 14430
+ 14286 1
+ 51 14422
= 14432 14433
spec 12927 14268 12928
spec 14434 51 14435
subst 14288 14290 14270 14431 14436
s 14269
= 1 14287
+ 14269 0
s 14440
+ 14286 0
s 14442
= 14443 198
add0 14269
law 14445
refl 14441
law 14447
subst 14444 14440 14269 14446 14448
addS 14269 0
law 14450
subst 14288 14441 14438 14449 14451
refl 14279
law 14453
subst 14439 14279 14438 14452 14454
= 14276 198
= 14275 1
+ 1 14254
+ 1 14458
+ 51 14459
* 309 14460
+ 5 417
+ 5 14462
+ 51 14463
* 11112 14464
= 14465 1
+ 1 14264
+ 14460 14467
+ 5 14281
+ 14464 14469
= 14470 1
+ 14459 14467
+ 51 14472
+ 14463 14469
+ 51 14474
= 14475 309
= 14474 1
+ 14458 14467
+ 1 14478
+ 14462 14469
+ 5 14480
= 14481 8
= 14480 1
+ 14254 14467
+ 1 14484
+ 417 14469
+ 5 14486
= 14487 8
+ 417 8
+ 5 14325
= 14489 14490
spec 14332 1 14333
spec 14491 14264 14492
refl 14485
law 14494
subst 14488 14484 14266 14493 14495
+ 14462 1
= 14497 14490
spec 22 14254 10898
spec 14498 14467 14499
subst 14483 14485 14267 14496 14500
refl 14479
law 14502
subst 14482 14478 14267 14501 14503
+ 14463 1
+ 5 14497
= 14505 14506
spec 22 14458 10898
spec 14507 14467 14508
subst 14477 14479 14268 14504 14509
refl 14473
law 14511
subst 14476 14472 14268 14510 14512
+ 14464 1
+ 51 14505
= 14514 14515
spec 12927 14459 12928
spec 14516 14467 14517
subst 14471 14473 14269 14513 14518
* 51 14460
* 1 14460
+ 14520 14521
* 51 14464
* 5 14464
+ 14523 14524
= 14525 1
+ 14460 14521
+ 14464 14524
= 14528 14514
= 14524 1
* 1 14459
+ 52 14531
* 5 14463
+ 10949 14533
= 14534 1
+ 1 14531
+ 5 14533
= 14537 8
= 14533 1
* 1 14458
+ 14254 14540
* 5 14462
+ 417 14542
= 14543 14325
* 5 8
+ 417 59
= 14545 14546
spec 73 1 11002
spec 14547 14254 14548
refl 14541
law 14550
subst 14544 14540 14263 14549 14551
spec 14547 14458 14548
subst 14539 14541 14264 14552 14553
refl 14536
law 14555
subst 14538 14531 14264 14554 14556
+ 1 14533
= 14534 14558
refl 14532
law 14560
subst 14559 52 1 2432 14561
subst 14535 14536 14467 14557 14562
spec 11016 14459 11017
subst 14530 14532 14467 14563 14564
refl 14527
law 14566
subst 14529 14521 14467 14565 14567
+ 1 14524
= 14525 14569
= 14523 1
* 51 14459
+ 13046 14572
* 51 14463
+ 13046 14574
= 14575 1
+ 51 14572
+ 51 14574
= 14578 309
= 14574 1
* 51 14458
+ 55 14581
* 51 14462
+ 238 14583
= 14584 1
+ 1 14581
+ 5 14583
= 14587 8
= 14583 1
* 51 14254
+ 55 14590
* 51 417
+ 238 14592
= 14593 1
+ 1 14590
+ 5 14592
= 14596 8
spec 56 14254 1767
refl 14595
law 14599
subst 14597 14590 14254 14598 14600
+ 1 14592
= 14593 14602
refl 14591
law 14604
subst 14603 55 1 1942 14605
subst 14594 14595 14458 14601 14606
spec 12352 1 12353
spec 12351 14254 14608
subst 14589 14591 14458 14607 14609
refl 14586
law 14611
subst 14588 14581 14458 14610 14612
+ 1 14583
= 14584 14614
refl 14582
law 14616
subst 14615 55 1 1942 14617
subst 14585 14586 14459 14613 14618
spec 12351 14458 14608
subst 14580 14582 14459 14619 14620
refl 14577
law 14622
subst 14579 14572 14459 14621 14623
+ 1 14574
= 14575 14625
refl 14573
law 14627
subst 14626 13046 51 13061 14628
subst 14576 14577 14460 14624 14629
spec 13068 14459 13069
subst 14571 14573 14460 14630 14631
refl 14522
law 14633
subst 14570 14520 14460 14632 14634
subst 14526 14527 14468 14568 14635
spec 11116 1 11117
spec 11115 14460 14637
subst 14466 14522 14468 14636 14638
subst 14466 14468 14269 14519 14639
* 309 14271
* 11112 14274
= 14642 11113
= 14274 1
* 309 309
* 11112 11112
= 14646 1
+ 309 14458
spec 12926 14458 13509
* 1 309
+ 13066 14650
* 51 11112
* 5 11112
+ 14652 14653
= 14654 1
+ 309 14650
+ 11112 14653
= 14657 12925
= 14653 1
+ 52 14254
+ 10949 417
+ 1 417
= 14661 14662
refl 14660
law 14664
subst 14663 52 1 2432 14665
spec 11016 1 11017
subst 14659 14660 14458 14666 14667
refl 14656
law 14669
subst 14658 14650 14458 14668 14670
+ 1 14653
= 14654 14672
= 14652 1
+ 13046 238
= 14675 1
+ 51 55
+ 51 238
= 14678 309
refl 14677
law 14680
subst 14679 55 1 1942 14681
+ 1 238
= 14675 14683
refl 13067
law 14685
subst 14684 13046 51 13061 14686
subst 14676 14677 309 14682 14687
spec 13068 1 13069
subst 14674 13067 309 14688 14689
refl 14651
law 14691
subst 14673 13066 309 14690 14692
subst 14655 14656 14648 14671 14693
spec 11115 309 14637
subst 14647 14651 14648 14694 14695
subst 14647 14648 14460 14649 14696
* 309 198
* 11112 6
= 14699 11113
refl 14698
law 14701
subst 14700 198 309 13532 14702
* 1 6
= 14274 14704
refl 14271
law 14706
subst 14705 198 309 13532 14707
subst 14644 14698 14645 14703 14708
subst 14644 14645 14460 14697 14709
refl 14641
law 14711
subst 14643 14271 14460 14710 14712
* 1 14274
= 14275 14714
refl 14272
law 14716
subst 14715 198 309 13532 14717
subst 14457 14641 14461 14713 14718
subst 14457 14461 14269 14640 14719
refl 14273
law 14721
subst 14456 14272 14269 14720 14722
subst 14278 14438 14279 14455 14723
subst 14278 14279 14270 14437 14724
subst 14277 14273 14270 14725 14722
+ 51 309
+ 51 14458
* 14727 14728
+ 51 11112
+ 51 14462
* 14730 14731
= 14732 1
+ 1 14467
+ 51 14734
+ 14728 14735
+ 5 14469
+ 51 14737
+ 14731 14738
= 14739 1
+ 14458 14735
+ 51 14741
+ 14462 14738
+ 51 14743
= 14744 309
= 14743 1
+ 14254 14735
+ 1 14747
+ 417 14738
+ 5 14749
= 14750 8
= 14749 1
+ 14254 14734
+ 51 14753
+ 417 14737
+ 51 14755
= 14756 309
= 14755 1
spec 14491 14467 14492
subst 14758 14485 14267 14496 14759
refl 14754
law 14761
subst 14757 14753 14267 14760 14762
spec 14327 14734 14334
subst 14752 14754 14295 14763 14764
refl 14748
law 14766
subst 14751 14747 14295 14765 14767
spec 14498 14735 14499
subst 14746 14748 14296 14768 14769
subst 14746 14296 14269 14297 14770
refl 14742
law 14772
subst 14745 14741 14269 14771 14773
+ 14731 1
+ 51 14497
= 14775 14776
spec 12927 14458 12928
spec 14777 14735 14778
subst 14740 14742 14270 14774 14779
* 51 14728
* 309 14728
+ 14781 14782
* 51 14731
* 11112 14731
+ 14784 14785
= 14786 1
+ 14728 14782
+ 14731 14785
= 14789 14775
= 14785 1
+ 1 14263
+ 14728 14792
+ 5 14280
+ 14731 14794
= 14795 1
+ 14458 14792
+ 51 14797
+ 14462 14794
+ 51 14799
= 14800 309
= 14799 1
+ 14254 14792
+ 1 14803
+ 417 14794
+ 5 14805
= 14806 8
spec 14491 14263 14492
refl 14804
law 14809
subst 14807 14803 14467 14808 14810
spec 14498 14792 14499
subst 14802 14804 14734 14811 14812
refl 14798
law 14814
subst 14801 14797 14734 14813 14815
spec 14777 14792 14778
subst 14796 14798 14735 14816 14817
* 1 14728
+ 14781 14819
* 5 14731
+ 14784 14821
= 14822 1
+ 14728 14819
+ 14731 14821
= 14825 14775
= 14821 1
+ 52 14540
+ 10949 14542
= 14829 1
+ 1 14540
+ 5 14542
= 14832 8
refl 14831
law 14834
subst 14833 14540 14263 14549 14835
+ 1 14542
= 14829 14837
refl 14828
law 14839
subst 14838 52 1 2432 14840
subst 14830 14831 14792 14836 14841
spec 11016 14458 11017
subst 14827 14828 14792 14842 14843
refl 14824
law 14845
subst 14826 14819 14792 14844 14846
+ 1 14821
= 14822 14848
= 14784 1
+ 13046 14581
+ 13046 14583
= 14852 1
+ 51 14581
+ 51 14583
= 14855 309
refl 14854
law 14857
subst 14856 14581 14458 14610 14858
= 14852 14614
refl 14851
law 14861
subst 14860 13046 51 13061 14862
subst 14853 14854 14728 14859 14863
spec 13068 14458 13069
subst 14850 14851 14728 14864 14865
refl 14820
law 14867
subst 14849 14781 14728 14866 14868
subst 14823 14824 14793 14847 14869
spec 11115 14728 14637
subst 14791 14820 14793 14870 14871
subst 14791 14793 14735 14818 14872
refl 14788
law 14874
subst 14790 14782 14735 14873 14875
+ 1 14785
= 14786 14877
refl 14783
law 14879
subst 14878 14781 14728 14866 14880
subst 14787 14788 14736 14876 14881
* 14730 1
+ 55 11113
= 14883 14884
spec 11116 309 11117
spec 14885 14728 14886
subst 14733 14783 14736 14882 14887
subst 14733 14736 14270 14780 14888
* 198 1
s 14890
* 14727 14891
* 14730 14260
= 14893 14883
= 14260 1
+ 14458 51
+ 14462 51
= 14897 1
+ 51 14254
+ 1 14899
spec 12384 14254 12386
+ 14254 51
+ 1 14902
+ 417 51
+ 5 14904
= 14905 8
= 14325 14662
spec 15 14254 1767
spec 14907 51 14908
refl 14903
law 14910
subst 14906 14902 14899 14909 14911
spec 14498 51 14499
subst 14898 14903 14900 14912 14913
subst 14898 14900 14728 14901 14914
s 14458
= 1 14897
+ 14458 0
s 14918
+ 14462 0
s 14920
= 14921 198
add0 14458
law 14923
refl 14919
law 14925
subst 14922 14918 14458 14924 14926
addS 14458 0
law 14928
subst 14898 14919 14916 14927 14929
refl 14896
law 14931
subst 14917 14896 14916 14930 14932
= 14260 198
= 14259 1
* 309 1
* 11112 5
= 14937 1
+ 55 14254
+ 238 417
= 14940 14662
refl 14939
law 14942
subst 14941 55 1 1942 14943
spec 11115 1 14637
subst 14938 14939 14458 14944 14945
= 14259 64
refl 14890
law 14948
subst 14947 198 309 13532 14949
subst 14935 14936 14458 14946 14950
refl 14891
law 14952
subst 14934 14890 14458 14951 14953
subst 14895 14916 14896 14933 14954
subst 14895 14896 14728 14915 14955
refl 14892
law 14957
subst 14894 14891 14728 14956 14958
* 1 14260
= 14261 14960
s 198
= 7818 1
+ 309 51
+ 11112 51
= 14965 1
+ 51 13513
+ 51 13484
= 14968 309
refl 14967
law 14970
subst 14969 13513 309 13515 14971
spec 12926 51 13509
subst 14966 14967 14727 14972 14973
s 309
= 1 14965
+ 309 0
s 14977
+ 11112 0
s 14979
= 14980 198
add0 309
law 14982
refl 14978
law 14984
subst 14981 14977 309 14983 14985
addS 309 0
law 14987
subst 14966 14978 14975 14986 14988
refl 14964
law 14990
subst 14976 14964 14975 14989 14991
= 7818 198
refl 14962
law 14994
subst 14993 198 309 13532 14995
subst 14963 14975 14964 14992 14996
subst 14963 14964 14727 14974 14997
* 14962 14891
refl 14999
law 15000
subst 14961 14962 14727 14998 15001
subst 14262 14892 14729 14959 15002
subst 14262 14729 14270 14889 15003
subst 14262 14270 14273 14726 15004
subst 14257 198 5 14258 15005
mp 14250 14251 15006
intro 15007
mp 14247 1767 15008
intro 15009
gen 15010
mp 201 14240 15011
intro 15012
dne 15013
intro 15014
gen 15015
mp 425 14238 15016
intro 15017
spec 203 1 1767
mp 322 2392 1767
mp 2388 15020 2419
intro 15021
mp 197 15019 15022
intro 15023
gen 15024
mp 416 15018 15025
intro 15026
imp 403 89
all 15028
= 9534 17
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
imp 693 15034
imp 15035 89
imp 15036 89
all 15037
imp 15038 89
* 198 5
spec 393 15040 1767
spec 15039 17 15041
imp 701 89
all 15043
imp 15044 89
spec 15043 1 1767
imp 9541 701
* 458 1
+ 15048 5
= 15049 589
imp 15050 89
all 15051
imp 15052 89
imp 15053 89
imp 7301 15054
imp 15055 89
imp 15056 7310
all 15057
= 396 596
imp 15059 89
all 15060
imp 15061 89
imp 15062 89
imp 262 15063
imp 15064 89
= 596 264
imp 15066 89
all 15067
imp 15068 89
imp 15069 89
imp 262 15070
imp 15071 89
imp 15065 15072
all 15073
all 15074
spec 407 117 1767
spec 15075 17 15076
spec 15058 5 15077
spec 15047 1 15078
mp 403 15079 1767
mp 271 15046 15080
intro 15081
mp 15045 1767 15082
intro 15083
gen 15084
mp 15029 15042 15085
intro 15086
dne 15087
gen 15088
gen 15089
gen 15090
mp 414 15027 15091
intro 15092
mp 402 1767 9680
intro 15094
dne 15095
mp 262 1767 15096
mp 400 1767 1767
intro 15098
intro 15099
mp 402 1767 15100
intro 15101
dne 15102
spec 541 1 1767
= 1 9693
subst 15105 396 132 1767 9704
subst 4311 396 264 9705 15106
mp 265 15104 15107
intro 15108
mp 543 1767 15109
intro 15110
gen 15111
mp 399 15103 15112
intro 15113
dne 15114
mp 268 15097 15115
intro 15116
intro 15117
gen 15118
gen 15119
gen 15120
gen 15121
mp 408 15093 15122
intro 15123
= 382 173
imp 15125 89
all 15126
imp 15127 89
imp 15128 89
imp 380 15129
imp 15130 89
imp 15131 89
all 15132
imp 15133 89
imp 392 15134
all 15135
= 7 173
imp 15137 89
all 15138
imp 15139 89
+ 14241 5
= 15141 0
imp 15142 89
all 15143
imp 15144 89
imp 15145 89
imp 15140 15146
imp 15147 89
imp 15148 89
all 15149
imp 15150 89
ind 392
+ 58 0
= 15153 0
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
imp 313 15158
imp 15159 89
spec 15149 0 1767
mp 313 1767 13450
* 198 0
+ 15163 0
= 15164 0
spec 15155 0 1767
* 6 0
+ 15167 0
= 15168 1
mul0 198
law 15170
add0 15163
law 15172
subst 15169 15163 0 15171 15173
mp 15165 15166 15174
intro 15175
mp 15157 15162 15176
intro 15177
mp 15160 15161 15178
intro 15179
mp 15151 15152 15180
+ 648 5
= 15182 376
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
imp 12551 15187
imp 15188 89
imp 15189 89
all 15190
imp 15191 89
mp 386 1767 1767
intro 15193
intro 15194
mp 388 1767 15195
intro 15196
dne 15197
+ 9742 5
= 15199 638
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
imp 12638 15204
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
= 6 376
imp 15210 89
= 7515 638
imp 15212 89
all 15213
imp 15214 89
+ 648 173
= 15216 376
imp 15217 89
all 15218
imp 15219 89
imp 15220 89
imp 15215 15221
imp 15222 89
spec 15207 6 1767
imp 13483 89
= 7520 5
imp 15226 89
all 15227
imp 15228 89
imp 15225 15229
imp 6700 15230
spec 215 6 1767
spec 15231 376 15232
mp 8863 15233 1767
mp 15211 15234 1767
mp 15215 1767 15235
+ 381 6
= 15237 173
spec 15218 1 1767
+ 645 173
= 15240 1
s 382
s 9726
= 15243 198
refl 15242
law 15245
subst 15244 382 17 1767 15246
addS 381 5
law 15248
subst 15241 15242 173 15247 15249
mp 15238 15239 15250
intro 15251
mp 15220 15236 15252
intro 15253
mp 15223 15224 15254
intro 15255
mp 15209 1767 15256
intro 15257
+ 648 0
= 15259 376
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
imp 10472 15264
imp 15265 89
spec 15207 0 1767
spec 313 117 1767
mp 10472 1767 15268
* 376 198
+ 15270 0
= 15271 173
spec 15261 198 1767
+ 10165 0
= 15274 1
+ 381 376
= 10006 1
+ 64 1
+ 64 173
= 15278 15279
= 1 638
= 1 173
refl 6
law 15283
subst 15282 6 376 1767 15284
refl 376
law 15286
subst 15281 376 6 15285 15287
+ 58 6
refl 15289
law 15290
subst 15280 6 376 15288 15291
subst 15277 15237 173 15250 15292
mulS 376 1
law 15294
add0 15270
law 15296
subst 15275 15270 15276 15295 15297
subst 15275 15276 173 15293 15298
mp 15272 15273 15299
intro 15300
mp 15263 15269 15301
intro 15302
mp 15266 15267 15303
intro 15304
mp 15209 1767 15305
intro 15306
mp 15211 15258 15307
intro 15308
dne 15309
mp 15209 1767 15310
intro 15311
gen 15312
mp 385 15198 15313
intro 15314
dne 15315
intro 15316
mp 388 1767 9896
intro 15318
dne 15319
mp 380 15317 15320
mp 15192 1767 15321
intro 15322
gen 15323
mp 391 1767 15324
intro 15325
dne 15326
intro 15327
gen 15328
mp 15136 15181 15329
gen 15330
mp 394 15124 15331
intro 15332
= 8 376
imp 15334 89
all 15335
imp 15336 89
imp 15337 361
imp 322 15338
all 15339
imp 15340 365
imp 15341 89
imp 15342 89
imp 322 15343
imp 15344 89
imp 15345 89
all 15346
imp 15347 89
imp 373 15348
all 15349
imp 221 89
all 15351
imp 15352 89
imp 15353 361
imp 322 15354
all 15355
imp 15356 205
imp 15357 89
imp 15358 89
imp 322 15359
imp 15360 89
imp 15361 89
all 15362
imp 15363 89
ind 373
= 59 173
imp 15366 89
all 15367
imp 15368 89
imp 15353 15369
imp 322 15370
all 15371
imp 107 89
imp 15372 15373
imp 15374 89
imp 15375 89
imp 313 15376
imp 15377 89
spec 15362 198 1767
= 309 0
imp 15380 89
all 15381
imp 15382 89
spec 186 0 1767
spec 2405 1 2406
spec 2404 0 15385
mp 322 15386 1767
mp 15353 15387 1767
mp 15383 15384 15388
intro 15389
dne 15390
intro 15391
intro 15392
gen 15393
mp 15372 1767 15394
mp 107 15395 9516
intro 15396
mp 15375 15162 15397
intro 15398
mp 15378 15379 15399
intro 15400
mp 15364 15365 15401
= 8 638
imp 15403 89
all 15404
imp 15405 89
imp 15406 361
imp 322 15407
all 15408
imp 712 89
imp 15409 15410
imp 15411 89
imp 15412 89
imp 322 15413
imp 15414 89
imp 15415 89
all 15416
imp 15417 89
* 5 173
= 309 15419
imp 15420 89
all 15421
imp 15422 89
* 17 376
= 59 15424
imp 15425 89
all 15426
imp 15427 89
imp 15337 15428
imp 322 15429
all 15430
= 118 15419
imp 15432 89
all 15433
imp 15434 89
imp 15435 89
imp 15431 15436
imp 15437 89
imp 15438 89
imp 15423 15439
imp 15440 89
spec 15416 14704 1767
= 309 173
imp 15443 89
all 15444
imp 15445 89
spec 328 6 2751
mp 322 15447 1767
spec 313 5 1767
mp 15446 15448 15449
mp 15423 1767 15450
imp 15282 89
= 70 117
imp 15453 89
all 15454
imp 15455 89
= 70 153
imp 15457 89
all 15458
imp 15459 89
imp 15456 15460
spec 342 1 1767
spec 341 5 15462
spec 15461 173 15463
imp 441 493
imp 322 15465
spec 15466 1 1767
mp 322 15467 1767
spec 344 17 12760
spec 214 173 10262
mp 15337 15470 1767
mp 15452 15471 1767
mp 380 15469 15472
mp 357 15468 15473
mp 361 15464 15474
mp 15428 1767 15475
intro 15476
= 64 15419
spec 15426 5 1767
= 1369 15424
subst 1770 1 173 1767 2418
* 1 376
= 381 15482
spec 66 173 1767
spec 15483 5 15484
subst 15480 173 1 15481 15485
mp 15478 15479 15486
intro 15487
mp 15428 1767 15488
intro 15489
mp 15452 15477 15490
intro 15491
dne 15492
intro 15493
intro 15494
gen 15495
mp 15431 1767 15496
= 8 15419
imp 15498 89
all 15499
imp 15500 89
spec 2582 1 2583
spec 10417 14704 15502
mp 126 15503 1767
spec 352 1 1767
spec 351 6 15505
mp 15446 15506 15449
mp 15501 15504 15507
mp 15435 15497 15508
intro 15509
mp 15438 15451 15510
intro 15511
mp 15441 15442 15512
intro 15513
intro 15514
mp 126 1767 1767
intro 15516
intro 15517
mp 366 1767 15518
intro 15519
dne 15520
mp 126 15515 15521
intro 15522
mp 364 1767 1767
intro 15524
intro 15525
mp 366 1767 15526
intro 15527
dne 15528
mp 364 15523 15529
intro 15530
mp 367 1767 1767
intro 15532
intro 15533
mp 369 1767 15534
intro 15535
dne 15536
mp 367 15531 15537
intro 15538
mp 369 1767 8820
intro 15540
dne 15541
mp 322 15539 15542
intro 15543
mp 370 15544 1767
mp 15418 1767 15545
intro 15546
gen 15547
mp 372 1767 15548
intro 15549
dne 15550
intro 15551
gen 15552
mp 15350 15402 15553
gen 15554
mp 375 15333 15555
intro 15556
+ 10952 1
= 15558 69
imp 15559 89
all 15560
imp 15561 89
= 25 10952
imp 15563 89
all 15564
imp 15565 89
= 118 11755
imp 15567 89
all 15568
imp 15569 89
+ 11755 1
= 15571 5
imp 15572 89
all 15573
imp 15574 89
imp 15575 126
imp 15570 15576
spec 10418 10949 10419
spec 15577 59 15578
= 5 10949
spec 10269 10949 10270
= 1 10952
refl 10949
law 15583
subst 15582 10949 5 5603 15584
mp 15580 15581 15585
mp 15566 15579 15586
= 15571 153
imp 15588 89
all 15589
imp 15590 89
imp 322 15591
imp 12573 15592
= 152 2586
imp 15594 89
all 15595
imp 15596 89
imp 113 15597
imp 10464 15598
all 15599
+ 5003 1
= 15601 153
imp 15602 89
all 15603
imp 15604 89
imp 113 15605
imp 3281 15606
all 15607
all 15608
spec 162 5 1767
spec 15609 5 15610
spec 15600 51 15611
spec 15593 1 15612
mp 8855 15613 8857
mp 322 15614 1767
mp 15562 15587 15615
intro 15616
gen 15617
gen 15618
mp 353 15557 15619
intro 15620
+ 5881 1
= 15622 13484
imp 15623 89
all 15624
imp 15625 89
= 5936 18
imp 15627 89
all 15628
imp 15629 89
imp 15630 1319
all 15631
spec 171 5 1767
spec 15632 1 15633
spec 169 51 15634
= 174 13484
imp 15636 89
all 15637
imp 15638 89
= 15622 173
imp 15640 89
all 15641
imp 15642 89
+ 5886 1
= 15644 376
imp 15645 89
all 15646
imp 15647 89
= 15644 5
imp 15649 89
all 15650
imp 15651 89
imp 6700 15652
imp 15648 15653
+ 5923 1
= 15655 17
imp 15656 89
all 15657
imp 15658 89
= 15655 5
imp 15660 89
all 15661
imp 15662 89
imp 113 15663
imp 15659 15664
all 15665
spec 130 13484 1767
spec 15666 6 15667
spec 15654 13513 15668
= 13484 6
imp 13487 15652
spec 115 13484 1767
spec 15671 6 15672
subst 15282 6 11112 13502 15284
subst 13487 11112 6 15674 13485
mp 15670 15673 15675
mp 15643 15669 15676
= 7 13484
imp 15678 89
all 15679
imp 15680 89
= 742 173
imp 15682 89
all 15683
imp 15684 89
imp 191 6700
imp 15685 15686
spec 6713 198 6714
spec 15687 13513 15688
mp 178 15689 1767
= 198 13513
imp 13512 191
spec 115 198 1767
spec 15692 13513 15693
subst 13516 13513 309 13515 13530
subst 13512 309 13513 15695 13532
mp 15691 15694 15696
mp 15681 15690 15697
mp 15639 15677 15698
mp 15626 15635 15699
intro 15700
gen 15701
gen 15702
mp 346 15621 15703
intro 15704
= 1418 426
imp 15706 89
all 15707
imp 15708 89
* 117 64
= 15710 69
spec 15707 64 1767
* 132 4050
= 15713 1
* 331 5
* 2586 17
= 15716 1369
refl 15715
law 15718
subst 15717 331 17 1767 15719
= 1 15716
spec 5803 5 5804
subst 15721 15715 15710 15722 15719
subst 15714 15715 69 15720 15723
mp 15711 15712 15724
intro 15725
mp 15709 1767 15726
intro 15727
gen 15728
mp 334 1767 15729
intro 15730
dne 15731
intro 15732
gen 15733
gen 15734
gen 15735
mp 343 15705 15736
intro 15737
+ 13046 1
= 15739 69
imp 15740 89
all 15741
imp 15742 89
= 309 13046
imp 15744 89
all 15745
imp 15746 89
= 15739 5
imp 15748 89
all 15749
imp 15750 89
imp 15751 322
imp 15747 15752
spec 2405 13046 2406
spec 15753 59 15754
= 51 13046
imp 2440 322
spec 115 51 1767
spec 15757 13046 15758
= 1 13046
refl 13046
law 15761
subst 15760 13046 51 13061 15762
mp 15756 15759 15763
mp 15747 15755 15764
= 15739 153
imp 15766 89
all 15767
imp 15768 89
imp 322 15769
imp 570 15770
= 10483 2586
imp 15772 89
all 15773
imp 15774 89
imp 113 15775
imp 437 15776
all 15777
spec 10498 5 10499
spec 15778 51 15779
spec 15771 1 15780
mp 318 15781 1767
mp 322 15782 1767
mp 15743 15765 15783
intro 15784
intro 15785
gen 15786
gen 15787
mp 330 15738 15788
intro 15789
imp 102 313
spec 180 0 1767
spec 15791 1 15792
mp 102 15793 2598
gen 15794
mp 314 15790 15795
intro 15796
= 51 245
imp 15798 89
all 15799
imp 15800 89
imp 15801 89
imp 243 15802
imp 15803 89
= 51 264
imp 15805 89
all 15806
imp 15807 89
imp 15808 89
imp 262 15809
imp 15810 89
s 4963
+ 15812 1
= 15813 278
imp 15814 89
all 15815
imp 15816 89
+ 283 4963
= 51 15818
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
imp 15817 15823
imp 15824 89
imp 15811 15825
imp 256 15826
all 15827
all 15828
imp 15804 89
imp 15829 15830
imp 15831 89
imp 15832 89
imp 15804 15833
imp 15834 89
imp 15835 89
all 15836
imp 15837 89
spec 305 51 1767
s 13046
= 237 15840
imp 15841 89
all 15842
imp 15843 89
* 1 15840
+ 15845 51
= 51 15846
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
imp 15844 15851
imp 15852 89
* 173 51
s 15854
= 7 15855
imp 15856 89
all 15857
imp 15858 89
* 1 15855
+ 15860 5
= 51 15861
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
imp 15859 15866
imp 15867 89
s 4968
+ 15869 1
* 276 51
s 15871
= 15870 15872
imp 15873 89
all 15874
imp 15875 89
* 1 15872
+ 15877 4968
= 51 15878
imp 15879 89
all 15880
imp 15881 89
imp 15882 89
imp 15876 15883
imp 15884 89
imp 15868 15885
imp 256 15886
all 15887
all 15888
imp 15853 89
imp 15889 15890
imp 15891 89
imp 15892 89
imp 15853 15893
imp 15894 89
spec 15836 51 1767
+ 236 0
= 15897 15840
spec 15842 0 1767
= 15897 1
+ 51 51
= 1 15840
= 15840 1
= 1 15901
= 15901 1
+ 51 0
s 15906
= 15907 198
add0 51
law 15909
refl 15907
law 15911
subst 15908 15906 51 15910 15912
addS 51 0
law 15914
subst 15905 15907 236 15913 15915
refl 15901
law 15917
subst 15904 15901 236 15916 15918
= 15840 198
refl 15840
law 15921
subst 15920 13046 51 13061 15922
subst 15903 236 15901 15919 15923
subst 15902 15840 15901 15924 15922
+ 15901 0
add0 15901
law 15927
= 15897 13518
refl 15897
law 15930
subst 15929 236 15901 15919 15931
subst 15900 15926 15901 15928 15932
subst 15900 15901 15840 15925 15933
mp 15898 15899 15934
intro 15935
mp 15844 1767 15936
* 0 15840
+ 15938 51
= 51 15939
spec 15848 0 1767
= 1 15939
= 15939 1
+ 0 51
spec 3 51 1767
= 15939 13513
= 15938 1
* 0 15901
spec 49 15901 1767
= 15938 48
refl 15938
law 15951
subst 15950 15840 15901 15924 15952
subst 15947 15948 0 15949 15953
refl 15939
law 15955
subst 15946 15938 0 15954 15956
subst 15943 15944 51 15945 15957
subst 15942 15939 51 15958 15956
mp 15940 15941 15959
intro 15960
mp 15850 15937 15961
intro 15962
mp 15853 1767 15963
mp 15889 1767 8919
mp 15853 15965 15963
intro 15966
mp 15892 15964 15967
intro 15968
mp 15895 15896 15969
intro 15970
mp 15838 15839 15971
intro 15972
gen 15973
mp 308 15797 15974
intro 15975
imp 122 89
= 226 225
= 225 4932
= 17 117
imp 15979 15980
imp 13455 15981
= 4932 226
imp 15983 1600
imp 1319 15984
all 15985
spec 231 5 1767
spec 15986 17 15987
spec 15982 1 15988
imp 15410 441
spec 211 17 1767
spec 15990 5 15991
mp 15977 15992 1767
mp 452 15989 15993
* 117 6
= 1 15995
refl 225
law 15997
subst 15996 225 226 1767 15998
mp 15978 15994 15999
subst 1612 5 17 16000 2499
mp 37 1767 16001
intro 16002
= 4932 225
imp 16004 6381
imp 137 16005
* 132 198
= 16007 226
imp 16008 2999
imp 2575 16009
all 16010
spec 231 17 1767
spec 16011 5 16012
spec 16006 1 16013
mp 122 16014 1767
mp 227 16015 1767
mp 37 1767 16016
intro 16017
mp 15977 16003 16018
intro 16019
dne 16020
intro 16021
gen 16022
gen 16023
gen 16024
mp 235 15976 16025
intro 16026
= 14704 0
= 132 133
= 1 11126
refl 5636
law 16031
subst 16030 5636 117 11919 16032
subst 16029 0 1 2419 16033
subst 3253 118 17 1767 16034
intro 16035
= 15278 0
= 11592 0
imp 16038 196
spec 223 64 1767
spec 16039 1 16040
+ 4050 5
= 16042 1
= 1 15419
mulS 1 5
law 16045
refl 14704
law 16047
subst 16044 14704 15278 16046 16048
subst 16043 14704 0 1767 16049
mp 16037 16041 16050
mp 196 16036 16051
intro 16052
+ 15995 14704
+ 15995 0
= 16054 16055
+ 1 15419
= 16057 13518
= 15419 0
imp 16058 16059
+ 1 15424
= 16061 13
= 15424 5
imp 16062 16063
all 16064
spec 46 14704 1767
spec 16065 0 16066
spec 16060 15995 16067
* 132 173
+ 16069 15419
= 16070 1
* 118 6
* 5935 173
= 16073 1
* 17 6
* 117 173
= 16076 1
+ 16069 0
= 1 16078
add0 15995
law 16080
refl 16055
law 16082
subst 16079 16055 15995 16081 16083
= 1 16069
refl 15995
law 16086
subst 16085 15995 16075 1767 16087
subst 16077 15995 16055 16084 16088
* 1 173
= 16073 16090
refl 16072
law 16092
subst 16091 118 17 1767 16093
subst 16074 16075 16055 16089 16094
+ 4968 117
+ 64 16096
+ 1 16097
= 1 16073
* 5882 11112
+ 5 132
* 16101 5853
= 16102 1
+ 1 64
+ 16104 16096
+ 13754 1
+ 5 11592
= 16106 16107
spec 22 64 10898
spec 16108 16096 16109
* 1 11112
* 117 11112
+ 16111 16112
* 5 5853
* 132 5853
+ 16114 16115
= 16116 1
+ 16104 16112
+ 13754 16115
= 16119 16106
= 16115 1
+ 117 4968
spec 11342 4968 11343
+ 11755 153
* 132 51
+ 16125 151
= 16126 1
+ 117 153
+ 132 151
= 16129 133
refl 16128
law 16131
subst 16130 153 4968 4984 16132
= 16126 14039
spec 53 117 1767
refl 16124
law 16136
subst 16134 11755 117 16135 16137
subst 16127 16128 16122 16133 16138
* 132 309
+ 16125 1418
= 16140 16141
spec 13824 51 13825
spec 16142 5 16143
subst 16121 16124 16122 16139 16144
subst 16121 16122 16096 16123 16145
refl 16118
law 16147
subst 16120 16112 16096 16146 16148
+ 1 16115
= 16116 16150
= 16114 1
+ 52 64
+ 10949 4050
+ 1 4050
= 16154 16155
refl 16153
law 16157
subst 16156 52 1 2432 16158
spec 11016 5 11017
subst 16152 16153 16104 16159 16160
refl 16113
law 16162
subst 16151 16111 16104 16161 16163
subst 16117 16118 16105 16149 16164
* 16101 1
+ 59 1418
= 16166 16167
spec 79 117 11027
spec 16168 11112 16169
subst 16103 16113 16105 16165 16170
subst 16103 16105 16098 16110 16171
* 5882 6
* 16101 173
= 16174 16166
refl 16173
law 16176
subst 16175 6 11112 13502 16177
spec 11342 1 11343
subst 16091 118 5882 16179 16093
subst 16074 16173 16100 16178 16180
subst 16074 16100 16098 16172 16181
subst 16099 16072 16098 16182 16093
+ 16096 16104
+ 4949 132
+ 16185 13754
= 16186 1
+ 64 117
+ 1 16188
+ 4968 16189
+ 4050 132
+ 5 16191
+ 4949 16192
= 16193 1
+ 4968 16188
+ 1 16195
+ 4949 16191
+ 5 16197
= 16198 8
+ 4949 11592
+ 4050 12912
= 16200 16201
spec 13931 64 13932
spec 16202 117 16203
refl 16196
law 16205
subst 16199 16195 16097 16204 16206
spec 13931 1 13932
spec 12914 16188 16208
subst 16194 16196 16098 16207 16209
+ 117 16104
+ 4968 16211
+ 132 13754
+ 4949 16213
= 16214 12912
= 16213 1
+ 117 64
+ 1 16217
+ 132 4050
+ 5 16219
= 16220 8
spec 11342 64 11343
refl 16218
law 16223
subst 16221 16217 16188 16222 16224
spec 5918 64 11362
subst 16216 16218 16189 16225 16226
refl 16212
law 16228
subst 16215 16211 16189 16227 16229
+ 16185 1
+ 4949 133
= 16231 16232
+ 874 5
+ 16234 1
= 16235 13927
all 16236
spec 23 4968 1767
spec 16237 117 16238
spec 16233 16104 16239
subst 16187 16212 16190 16230 16240
subst 16187 16190 16098 16210 16241
+ 16096 14704
+ 16185 15419
= 16244 16231
= 15419 1
= 15419 59
subst 16247 6 11112 13502 16048
subst 16246 16111 16104 16161 16248
refl 16243
law 16250
subst 16245 14704 16104 16249 16251
= 16070 16057
= 16069 1
= 16069 1418
subst 16255 6 11112 13502 16087
subst 16254 16112 16096 16146 16256
refl 16054
law 16258
subst 16253 15995 16096 16257 16259
subst 16071 16243 16184 16252 16260
subst 16071 16184 16098 16242 16261
subst 16071 16098 16072 16183 16262
subst 16071 16072 16055 16095 16263
mp 16056 16068 16264
mp 16028 16053 16265
mp 6381 1767 16266
intro 16267
gen 16268
mp 121 1767 16269
intro 16270
dne 16271
intro 16272
intro 16273
gen 16274
gen 16275
gen 16276
mp 232 16027 16277
intro 16278
+ 5 198
= 16280 0
= 198 0
imp 16281 16282
imp 222 16283
all 16284
= 13518 0
imp 16286 1458
ind 222
intro 2601
mp 16287 16288 16289
= 9 0
nz 8
law 16292
s 18
= 16294 1
+ 17 6
= 1 16296
addS 5 1
law 16298
refl 16280
law 16300
subst 16297 16280 9 16299 16301
subst 16295 16280 0 1767 16302
mp 16291 16293 16303
intro 16304
dne 16305
intro 16306
intro 16307
gen 16308
mp 16285 16290 16309
gen 16310
mp 224 16279 16311
intro 16312
spec 6713 1 6714
spec 12528 5 16314
spec 7799 1 7800
mp 113 16316 1767
mp 192 16317 1767
mp 191 16315 16318
mp 209 16319 1767
mp 8900 8901 16320
intro 16321
dne 16322
intro 16323
intro 16324
gen 16325
gen 16326
mp 220 16313 16327
intro 16328
mp 197 15019 1767
= 639 117
imp 16331 89
all 16332
imp 16333 89
spec 16332 1 1767
+ 638 5
= 16336 1
= 1 138
refl 140
law 16339
subst 16338 140 17 1767 16340
subst 1999 17 140 16341 2447
= 16336 133
+ 51 5882
+ 117 198
+ 132 6
= 1 16346
= 16346 1
+ 132 11112
= 16349 1
+ 51 5935
= 16351 309
refl 5914
law 16353
subst 16352 118 5882 16179 16354
+ 132 309
+ 51 133
= 16356 16357
spec 11354 51 11355
spec 16358 1 16359
subst 16350 5914 16344 16355 16360
= 16346 133
refl 16345
law 16363
subst 16362 198 309 13532 16364
subst 16348 5913 16344 16361 16365
subst 16347 16345 16344 16366 16364
+ 5855 1
+ 5911 5
= 16369 1
+ 5911 1
= 16371 16357
spec 12927 117 12928
spec 16372 1 16373
subst 16370 5914 16344 16355 16374
= 16336 13
refl 742
law 16377
subst 16376 376 5855 11929 16378
subst 16337 16368 16344 16375 16379
subst 16337 16344 16345 16367 16380
subst 16343 198 5 14258 16381
subst 16337 140 17 16342 16382
mp 12523 16335 16383
intro 16384
mp 16334 1767 16385
intro 16386
gen 16387
mp 201 16330 16388
intro 16389
dne 16390
mp 12526 1767 16391
intro 16392
= 117 118
subst 16394 0 1 2419 5642
subst 6995 25 5 1767 16395
mp 37 1767 16396
intro 16397
dne 16398
mp 12526 1767 16399
intro 16400
mp 197 16393 16401
intro 16402
dne 16403
mp 12526 1767 16404
intro 16405
gen 16406
mp 112 1767 16407
intro 16408
dne 16409
intro 16410
intro 16411
gen 16412
gen 16413
mp 216 16329 16414
intro 16415
imp 191 89
= 8 173
imp 16418 89
all 16419
imp 16420 89
imp 16417 16421
all 16422
imp 211 16423
all 16424
imp 102 89
imp 16426 15353
all 16427
ind 211
mp 102 1767 2598
intro 16430
dne 16431
intro 16432
gen 16433
mp 16428 16429 16434
= 25 376
imp 16436 89
all 16437
imp 16438 89
spec 180 1 1767
spec 179 17 16440
spec 15990 1 1767
= 639 6
imp 16443 89
all 16444
imp 16445 89
imp 712 16446
spec 180 17 1767
spec 16447 1 16448
mp 126 16449 1767
subst 6710 198 5 14258 16450
mp 12526 1767 16451
intro 16452
mp 365 16442 16453
mp 357 16441 16454
subst 15406 198 5 14258 16455
mp 16439 1767 16456
intro 16457
gen 16458
mp 201 16330 16459
intro 16460
dne 16461
mp 16421 1767 16462
intro 16463
spec 102 6 1767
subst 15337 0 1 2419 16465
mp 16421 1767 16466
intro 16467
mp 197 16464 16468
intro 16469
dne 16470
intro 16471
gen 16472
intro 16473
gen 16474
mp 16425 16435 16475
mp 212 16416 16476
intro 16477
imp 16282 89
= 6 198
imp 16480 89
all 16481
imp 16482 89
imp 16479 16483
imp 203 16484
all 16485
= 0 198
imp 16487 89
all 16488
imp 16489 89
imp 1471 16490
ind 203
dne 3839
intro 16493
mp 16491 16492 16494
= 198 198
spec 16481 1 1767
refl 198
law 16498
mp 16496 16497 16499
intro 16500
intro 16501
intro 16502
gen 16503
mp 16486 16495 16504
mp 204 16478 16505
intro 16506
mp 191 16315 1767
spec 115 1 1767
spec 114 5 16509
subst 1612 5 1 1767 2499
mp 1770 16510 16511
mp 209 16508 16512
mp 8900 8901 16513
intro 16514
intro 16515
gen 16516
gen 16517
mp 195 16507 16518
intro 16519
nz 1
law 16521
= 16280 13488
+ 1 6
= 16524 13518
= 6 0
imp 16525 16526
+ 1 173
= 16528 13
= 173 5
imp 16529 16530
all 16531
spec 46 198 1767
spec 16532 0 16533
spec 16527 5 16534
= 16296 1
= 1 5635
refl 13488
law 16538
subst 16537 13488 5 13492 16539
subst 13468 5 13488 16540 1767
+ 17 11112
= 16542 1
+ 17 309
= 16544 13477
spec 11196 51 11197
spec 16545 1 16546
subst 16543 12383 13465 13475 16547
= 16296 25
subst 16549 198 309 13532 16301
subst 16536 12382 13465 16548 16550
subst 16536 13465 7 13507 16551
subst 16536 7 13488 16541 16552
mp 16523 16535 16553
mp 16282 16522 16554
mp 89 1767 16555
intro 16556
gen 16557
mp 184 1767 16558
intro 16559
dne 16560
intro 16561
gen 16562
mp 187 16520 16563
intro 16564
spec 15683 1 1767
+ 376 5
= 16567 198
= 1 140
refl 25
law 16570
subst 16569 25 5 1767 16571
subst 1612 5 25 16572 2499
= 16567 1
+ 51 42
s 25
s 140
= 1 16577
= 16577 1
+ 42 51
+ 5 117
+ 16581 51
= 16582 1
+ 1 5853
spec 12384 17 12386
+ 1 5881
+ 5 5886
= 16587 8
refl 16586
law 16589
subst 16588 5881 5853 5885 16590
+ 16581 1
= 16592 11194
spec 22 17 10898
spec 16593 51 16594
subst 16583 16586 16584 16591 16595
subst 16583 16584 16575 16585 16596
s 42
= 1 16582
+ 42 0
s 16600
+ 16581 0
s 16602
= 16603 198
add0 42
law 16605
refl 16601
law 16607
subst 16604 16600 42 16606 16608
addS 42 0
law 16610
subst 16583 16601 16598 16609 16611
refl 16580
law 16613
subst 16599 16580 16598 16612 16614
= 16577 198
spec 5883 1 5884
refl 16576
law 16618
subst 16616 25 42 16617 16619
subst 16579 16598 16580 16615 16620
subst 16579 16580 16575 16597 16621
subst 16578 16576 16575 16622 16619
+ 5855 5
= 16624 1
+ 51 140
= 16626 309
refl 13477
law 16628
subst 16627 25 42 16617 16629
= 16368 5914
spec 12927 17 12928
spec 16631 1 16632
subst 16625 13477 16575 16630 16633
= 16567 13
refl 174
law 16636
subst 16635 173 5853 5901 16637
subst 16574 13476 16575 16634 16638
subst 16574 16575 16576 16623 16639
subst 16568 25 5 16573 16640
mp 175 16566 16641
intro 16642
mp 15685 1767 16643
intro 16644
gen 16645
mp 112 1767 16646
intro 16647
dne 16648
intro 16649
gen 16650
gen 16651
mp 181 16565 16652
intro 16653
spec 135 1 1767
+ 118 5
= 16656 18
= 5936 118
= 5935 117
imp 16658 16659
= 8355 8
= 8354 5
imp 16661 16662
all 16663
spec 40 118 1767
spec 16664 17 16665
spec 16660 5 16666
+ 5935 17
= 16668 1
+ 1 16581
+ 138 5
= 1 16671
= 16671 1
+ 5848 5
= 16674 1
+ 5 5882
spec 32 117 11212
+ 17 5935
= 16678 25
refl 11194
law 16680
subst 16679 118 5882 16179 16681
+ 5848 1
+ 17 133
= 16683 16684
spec 10856 117 10857
spec 16685 1 16686
subst 16675 11194 16676 16682 16687
subst 16675 16676 16670 16677 16688
= 16671 13
spec 11342 5 11343
refl 164
law 16692
subst 16690 140 16581 16691 16693
subst 16673 16592 16670 16689 16694
subst 16672 164 16670 16695 16693
+ 5882 5
+ 16101 17
= 16698 1
+ 1 140
+ 5 138
= 16701 8
refl 16700
law 16703
subst 16702 140 16581 16691 16704
+ 16101 1
= 16706 5917
spec 22 117 10898
spec 16707 5 16708
subst 16699 16700 16670 16705 16709
= 16668 42
refl 16656
law 16712
subst 16711 118 5882 16179 16713
subst 16669 16697 16670 16710 16714
subst 16669 16670 164 16696 16715
subst 16669 164 18 1767 16716
mp 16657 16667 16717
mp 119 16655 16718
intro 16719
mp 137 1767 16720
intro 16721
gen 16722
mp 167 1767 16723
intro 16724
dne 16725
intro 16726
gen 16727
gen 16728
gen 16729
mp 172 16654 16730
intro 16731
+ 1128 1
= 16733 151
imp 16734 89
all 16735
imp 16736 89
+ 5707 1
= 16738 1128
imp 16739 89
all 16740
imp 16741 89
+ 4968 1418
+ 1128 16743
= 16744 151
spec 16740 16743 1767
+ 4949 64
+ 5707 16747
= 16748 1048
= 1 10744
refl 552
law 16751
subst 16750 552 132 1767 16752
subst 9695 132 552 16753 9697
* 10744 5
+ 4949 16755
+ 5707 16756
* 10744 1
= 16757 16758
= 1 5935
refl 118
law 16761
subst 16760 118 17 1767 16762
subst 1999 17 118 16763 2447
= 16757 1
+ 4968 874
+ 2730 16766
+ 64 16767
* 552 118
* 10744 5935
= 1 16770
= 16770 1
+ 5 272
* 16773 5882
+ 17 589
* 16775 16101
= 16776 1
+ 64 4968
+ 2730 874
+ 16778 16779
+ 4050 4949
+ 927 7244
+ 16781 16782
= 16783 1
+ 4968 16779
+ 64 16785
+ 4949 16782
+ 4050 16787
= 16788 11592
+ 4949 10826
+ 927 12912
= 16790 16791
spec 13931 2730 13932
spec 16792 874 16793
refl 16786
law 16795
subst 16789 16785 16767 16794 16796
+ 16781 1
= 16798 16201
spec 11702 4968 11703
spec 16799 16779 16800
subst 16784 16786 16768 16797 16801
* 5 5882
* 272 5882
+ 16803 16804
* 17 16101
* 589 16101
+ 16806 16807
= 16808 1
+ 16778 16804
+ 16781 16807
= 16811 16798
= 16807 1
+ 1273 1128
+ 7121 5707
= 16815 1
+ 2730 1128
+ 927 5707
= 16818 10826
spec 11423 117 11424
refl 16817
law 16821
subst 16819 1128 874 16820 16822
+ 1 5707
= 16815 16824
refl 16814
law 16826
subst 16825 1273 2730 11425 16827
subst 16816 16817 16779 16823 16828
* 589 8
+ 7121 1544
= 16830 16831
* 596 8
* 596 5
+ 16834 2099
= 16833 16835
all 16836
spec 74 272 1767
spec 16837 1 16838
spec 16832 117 16839
subst 16813 16814 16779 16829 16840
refl 16810
law 16842
subst 16812 16804 16779 16841 16843
+ 1 16807
= 16808 16845
= 16806 1
+ 59 4968
+ 69 4949
= 16849 13776
refl 16848
law 16851
subst 16850 59 64 12972 16852
spec 10966 1 10967
spec 72 117 16854
subst 16847 16848 16778 16853 16855
refl 16805
law 16857
subst 16846 16803 16778 16856 16858
subst 16809 16810 16780 16844 16859
* 16775 1
+ 70 1544
= 16861 16862
* 140 1
+ 331 59
= 16864 16865
all 16866
spec 80 5 1767
spec 16867 272 16868
spec 16863 5882 16869
subst 16777 16805 16780 16860 16870
subst 16777 16780 16768 16802 16871
* 16773 118
* 16775 5935
= 16874 16861
refl 16873
law 16876
subst 16875 118 5882 16179 16877
* 1 5935
= 16770 16879
spec 11057 5 11058
refl 16769
law 16882
subst 16880 552 16773 16881 16883
subst 16772 16873 16774 16878 16884
subst 16772 16774 16768 16872 16885
subst 16771 16769 16768 16886 16883
+ 2730 4968
+ 64 16888
+ 874 16889
+ 927 4949
+ 4050 16891
+ 7244 16892
= 16893 1
+ 874 16888
+ 64 16895
+ 7244 16891
+ 4050 16897
= 16898 11592
= 16897 1
+ 874 4968
+ 2730 16901
+ 7244 4949
+ 927 16903
= 16904 10826
+ 7244 1
+ 1 7244
= 16906 16907
spec 15 874 1767
spec 16908 4968 16909
refl 16902
law 16911
subst 16905 16901 16766 16910 16912
+ 7244 10826
+ 927 16906
= 16914 16915
+ 7271 8
+ 7271 1
+ 5 16918
= 16917 16919
all 16920
spec 34 874 1767
spec 16921 2730 16922
spec 16916 4968 16923
subst 16900 16902 16767 16913 16924
refl 16896
law 16926
subst 16899 16895 16767 16925 16927
+ 7244 11592
+ 4050 16906
= 16929 16930
spec 16921 64 16922
spec 16931 16888 16932
subst 16894 16896 16768 16928 16933
* 552 1
+ 4968 16935
+ 874 16936
+ 7244 16756
= 16938 16906
= 16756 1
+ 64 2730
+ 4968 16941
+ 4050 927
+ 4949 16943
= 16944 1
+ 4968 2730
+ 64 16946
+ 4949 927
+ 4050 16948
= 16949 11592
spec 13777 2730 13778
refl 16947
law 16952
subst 16950 16946 16888 16951 16953
spec 16202 2730 16203
subst 16945 16947 16889 16954 16955
= 16756 12912
= 16755 1
* 16773 1
* 16775 5
= 16960 1
+ 59 1273
+ 69 7121
= 16963 1
+ 64 1273
+ 4050 7121
= 16966 11592
refl 16965
law 16968
subst 16967 1273 2730 11425 16969
= 16963 11429
refl 16962
law 16972
subst 16971 59 64 12972 16973
subst 16964 16965 16941 16970 16974
spec 16863 1 16869
subst 16961 16962 16941 16975 16976
= 16755 64
refl 16935
law 16979
subst 16978 552 16773 16881 16980
subst 16958 16959 16941 16977 16981
refl 16936
law 16983
subst 16957 16935 16941 16982 16984
subst 16940 16942 16889 16956 16985
refl 16937
law 16987
subst 16939 16936 16889 16986 16988
+ 1 16756
= 16757 16990
+ 1128 16936
refl 16992
law 16993
subst 16991 1128 874 16820 16994
subst 16765 16937 16890 16989 16995
subst 16765 16890 16768 16934 16996
subst 16765 16768 16769 16887 16997
subst 16759 118 17 16764 16998
subst 16749 552 132 16754 16999
mp 16745 16746 17000
intro 17001
mp 16742 1767 17002
intro 17003
gen 17004
mp 121 1767 17005
intro 17006
dne 17007
mp 16737 1767 17008
intro 17009
gen 17010
mp 136 1767 17011
intro 17012
dne 17013
intro 17014
intro 17015
gen 17016
gen 17017
gen 17018
gen 17019
mp 163 16732 17020
intro 17021
+ 5845 1
= 17023 138
imp 17024 89
all 17025
imp 17026 89
+ 1131 1
= 17028 5845
imp 17029 89
all 17030
imp 17031 89
+ 5845 8
= 17033 138
spec 17030 8 1767
+ 1131 18
= 17036 5882
+ 10744 1
= 17036 17038
= 17036 1
+ 5 5908
+ 1 17041
+ 552 118
+ 10744 5935
= 1 17044
= 17044 1
+ 16773 5882
+ 16775 16101
= 17048 1
+ 1 5908
+ 5 17050
spec 32 5908 11212
+ 272 5882
+ 5 17053
+ 589 16101
+ 17 17055
= 17056 25
= 17055 1
+ 1 5845
+ 5 1131
= 17060 8
spec 11057 117 11058
refl 17059
law 17063
subst 17061 5845 5908 17062 17064
+ 596 8
+ 5 2053
= 17066 17067
all 17068
spec 34 272 1767
spec 17069 1 17070
spec 5873 117 17071
subst 17058 17059 17050 17065 17072
refl 17054
law 17074
subst 17057 17053 17050 17073 17075
+ 16775 1
+ 17 1493
= 17077 17078
spec 10856 272 10857
spec 17079 5882 17080
subst 17049 17054 17051 17076 17081
subst 17049 17051 17042 17052 17082
+ 16773 118
+ 16775 5935
= 17085 17077
refl 17084
law 17087
subst 17086 118 5882 16179 17088
+ 1 5935
= 17044 17090
refl 17043
law 17092
subst 17091 552 16773 16881 17093
subst 17046 17084 17047 17089 17094
subst 17046 17047 17042 17083 17095
subst 17045 17043 17042 17096 17093
+ 5908 13
+ 132 589
+ 17099 10907
= 17100 1
+ 1 16773
+ 117 17102
+ 5 16775
+ 132 17104
= 17105 1
+ 117 16773
+ 1 17107
+ 132 16775
+ 5 17109
= 17110 8
+ 132 25
= 17112 16684
spec 11354 5 11355
spec 17113 272 17114
refl 17108
law 17116
subst 17111 17107 17041 17115 17117
spec 5918 16773 11362
subst 17106 17108 17042 17118 17119
+ 272 13
+ 117 17121
+ 589 10907
+ 132 17123
= 17124 133
= 17123 1
+ 1 552
+ 5 10744
= 17128 8
refl 17127
law 17130
subst 17129 552 16773 16881 17131
spec 5873 5 17071
subst 17126 17127 17102 17132 17133
refl 17122
law 17135
subst 17125 17121 17102 17134 17136
+ 17099 1
+ 132 1493
= 17138 17139
+ 552 1
= 17141 11351
all 17142
spec 23 117 1767
spec 17143 272 17144
spec 17140 13 17145
subst 17101 17122 17103 17137 17146
subst 17101 17103 17042 17120 17147
+ 5908 8
+ 17099 18
= 17150 17138
refl 17149
law 17152
subst 17151 8 13 11154 17153
+ 1 18
= 17036 17155
refl 17033
law 17157
subst 17156 5845 5908 17062 17158
subst 17040 17149 17098 17154 17159
subst 17040 17098 17042 17148 17160
subst 17040 17042 17043 17097 17161
subst 17039 118 17 16764 17162
subst 17037 552 132 16754 17163
mp 17034 17035 17164
intro 17165
mp 17032 1767 17166
intro 17167
gen 17168
mp 121 1767 17169
intro 17170
dne 17171
mp 17027 1767 17172
intro 17173
gen 17174
mp 136 1767 17175
intro 17176
dne 17177
intro 17178
intro 17179
gen 17180
gen 17181
gen 17182
gen 17183
mp 150 17022 17184
intro 17185
= 5916 17
spec 3279 8 1767
+ 272 18
= 17189 1
= 17189 13
= 1 8354
subst 17192 5935 117 1767 8476
refl 117
law 17194
subst 2119 117 5935 17193 17195
+ 1 16101
+ 8354 5
= 1 17198
= 17198 1
+ 8656 5
= 17201 1
+ 5 9728
spec 32 132 11212
+ 17 552
= 17205 25
spec 5862 1 5863
refl 5917
law 17208
subst 17206 133 9728 17207 17209
+ 8656 1
+ 17 1334
= 17211 17212
spec 10856 132 10857
spec 17213 1 17214
subst 17202 5917 17203 17210 17215
subst 17202 17203 17197 17204 17216
= 17198 13
spec 5862 5 5863
refl 5936
law 17220
subst 17218 5935 16101 17219 17221
subst 17200 16706 17197 17217 17222
subst 17199 5936 17197 17223 17221
+ 132 13
+ 272 10907
= 17226 1
+ 5 8354
= 17228 8
refl 17090
law 17230
subst 17229 5935 16101 17219 17231
spec 5874 1 5875
spec 11353 5 17233
subst 17227 17090 17197 17232 17234
= 17189 1334
refl 5916
law 17237
subst 17236 8 13 11154 17238
subst 17190 17225 17197 17235 17239
subst 17190 17197 5936 17224 17240
subst 17191 5935 117 17196 17241
subst 17190 118 17 16764 17242
mp 17187 17188 17243
intro 17244
mp 3281 1767 17245
intro 17246
gen 17247
mp 121 1767 17248
intro 17249
dne 17250
mp 1319 1767 17251
intro 17252
gen 17253
mp 121 1767 17254
intro 17255
dne 17256
intro 17257
intro 17258
gen 17259
gen 17260
gen 17261
mp 131 17186 17262
intro 17263
= 13488 1
spec 111 0 1767
= 5635 1
subst 17267 5 1 1767 13492
mp 17265 17266 17268
intro 17269
intro 17270
gen 17271
gen 17272
mp 116 17264 17273
intro 17274
= 13513 198
spec 105 51 1767
= 1 6
subst 17278 198 309 13532 16499
subst 13517 309 198 17279 13515
mp 17276 17277 17280
intro 17281
gen 17282
mp 108 17275 17283
intro 17284
spec 100 1 1767
spec 3 1 1767
mp 3 17286 17287
intro 17288
gen 17289
mp 103 17285 17290
intro 17291
= 13518 1
spec 95 0 1767
mp 17293 17294 13522
intro 17295
gen 17296
mp 98 17292 17297
intro 17298
spec 90 1 1767
mp 56 17300 1942
intro 17301
gen 17302
mp 93 17299 17303
intro 17304
* 69 198
* 17 226
= 17306 17307
imp 84 17308
all 17309
* 59 0
* 1 0
* 5 17312
= 17311 17313
ind 84
* 69 0
= 17316 1
* 5 0
= 2615 70
= 1 17318
mul0 1
law 17321
refl 17312
law 17323
subst 17320 17312 0 17322 17324
refl 17318
law 17326
subst 17319 0 17312 17325 17327
= 1 2615
mul0 5
law 17330
subst 17329 17318 0 17331 17327
subst 2388 17318 17313 17328 17332
mul0 59
law 17334
subst 17317 0 17313 17333 17335
mp 17314 17315 17336
* 426 6
= 17338 1
+ 82 69
* 426 5
+ 17341 426
= 17342 1
+ 83 69
+ 14180 426
= 17345 1
+ 59 5
* 17 17347
+ 69 17
* 117 17349
= 17350 331
= 1 16075
mulS 5 1
law 17353
refl 226
law 17355
subst 17352 226 17347 17354 17356
refl 17348
law 17358
subst 17351 17347 226 17357 17359
= 1 17350
+ 69 1
* 117 17362
+ 14180 331
= 17363 17364
spec 11768 59 11769
spec 17365 5 17366
subst 17361 17348 17344 17367 17359
subst 17346 17348 17307 17360 17368
= 17342 13271
refl 17340
law 17371
subst 17370 82 83 1767 17372
subst 17343 17344 17307 17369 17373
mulS 69 1
law 17375
subst 17339 17340 17307 17374 17376
intro 17377
gen 17378
mp 17310 17337 17379
gen 17380
gen 17381
mp 87 17305 17382
intro 17383
+ 117 17
* 17385 5
= 17386 1
* 1 18
* 5 17385
= 17389 1
+ 1369 64
+ 4968 4050
= 17392 1
+ 70 64
+ 153 4050
= 17395 2553
spec 66 1 1767
spec 65 5 17397
refl 17394
law 17399
subst 17396 64 59 17398 17400
= 17392 16155
spec 65 17 17397
refl 17391
law 17404
subst 17402 1369 70 17403 17405
subst 17393 17394 77 17401 17406
* 5 118
+ 4968 59
= 17408 17409
spec 73 17 11002
spec 17410 5 17411
subst 17390 17391 77 17407 17412
* 17385 1
* 1 17385
= 17414 17415
spec 66 18 1767
spec 17416 1 17417
subst 17387 17388 77 17413 17418
gen 17419
gen 17420
gen 17421
mp 81 17384 17422
intro 17423
* 17 16280
+ 69 225
= 17425 17426
imp 72 17427
all 17428
* 5 13518
+ 59 17318
= 17430 17431
ind 72
* 17 13488
= 17434 1
= 69 1
+ 59 0
+ 69 0
= 17438 17362
refl 17437
law 17440
subst 17439 0 17318 17332 17441
= 1 17438
add0 59
law 17444
subst 17443 17437 59 17445 17441
subst 17436 17437 17431 17442 17446
= 17434 70
refl 17430
law 17449
subst 17448 13518 1 13522 17450
subst 17435 59 17431 17447 17451
mp 17432 17433 17452
* 117 16296
= 17454 1
* 17 9
* 117 16294
= 17457 1
+ 68 17
* 117 18
+ 17460 117
= 17461 1
+ 71 17
+ 426 153
+ 17464 117
= 17465 1
+ 70 17
+ 69 17467
+ 153 117
+ 426 17469
+ 426 1
= 17470 17471
mulS 17 1
law 17473
subst 15996 225 17467 17474 15998
refl 17468
law 17476
subst 17472 17467 225 17475 17477
+ 17464 1
+ 426 2553
= 17479 17480
+ 4947 5
+ 17482 1
+ 4947 8
= 17483 17484
all 17485
spec 23 69 1767
spec 17486 70 17487
spec 17481 17 17488
subst 17466 17468 17426 17478 17489
= 17461 5882
refl 17459
law 17492
subst 17491 68 71 1767 17493
subst 17462 17463 17426 17490 17494
mulS 17 8
law 17496
subst 17458 17459 17426 17495 17497
= 17454 331
refl 17425
law 17500
subst 17499 16280 9 16299 17501
subst 17455 17456 17426 17498 17502
intro 17503
gen 17504
mp 17429 17453 17505
gen 17506
gen 17507
mp 75 17424 17508
intro 17509
= 226 15040
imp 65 17511
all 17512
= 17312 48
ind 65
= 17318 1
subst 2538 48 0 2536 2540
subst 17516 0 48 17517 17322
mp 17514 17515 17518
= 16075 1
= 17349 1
+ 64 5
* 6 17
= 1 17523
spec 62 1 1767
spec 61 5 17525
refl 15040
law 17527
subst 17524 15040 17522 17526 17528
= 17349 42
refl 17347
law 17531
subst 17530 59 64 1767 17532
subst 17521 17522 15040 17529 17533
subst 17520 17347 15040 17534 17354
intro 17535
gen 17536
mp 17513 17519 17537
gen 17538
mp 67 17510 17539
intro 17540
* 6 198
+ 226 198
= 17542 17543
imp 61 17544
all 17545
+ 17312 0
= 15163 17547
ind 61
= 15167 1
+ 17318 0
= 1 17551
add0 17312
law 17553
refl 17547
law 17555
subst 17552 17547 17312 17554 17556
subst 2388 17312 17547 17557 17325
subst 17550 0 17547 17558 15171
mp 17548 17549 17559
* 173 6
= 17561 1
+ 13741 173
= 17563 1
+ 60 6
+ 69 5
+ 17566 173
= 17567 1
+ 60 5
s 17569
+ 17566 17
s 17571
= 17572 1
+ 17347 1
s 17574
+ 17349 5
s 17576
= 17577 1
+ 17347 198
+ 17349 6
= 17580 16524
refl 17579
law 17582
subst 17581 17347 226 17357 17583
= 1 17580
addS 17347 1
law 17586
subst 17585 17579 17575 17587 17583
subst 17578 17579 17543 17584 17588
= 17572 198
+ 17566 1
+ 17362 5
= 17591 17592
+ 522 1
+ 17471 5
= 17594 17595
all 17596
spec 29 59 1767
spec 17597 1 17598
spec 17593 5 17599
refl 17570
law 17601
subst 17590 17569 17574 17600 17602
subst 17573 17575 17543 17589 17603
addS 60 5
law 17605
subst 17568 17570 17543 17604 17606
= 17563 16528
subst 17608 58 60 1767 15291
subst 17564 17565 17543 17607 17609
mulS 6 1
law 17611
subst 17562 15289 17543 17610 17612
intro 17613
gen 17614
mp 17546 17560 17615
gen 17616
mp 63 17541 17617
intro 17618
* 51 198
= 17620 198
imp 56 17621
all 17622
* 51 0
= 17624 0
ind 56
mul0 51
law 17627
mp 17625 17626 17628
* 51 6
= 17630 1
+ 55 51
+ 238 51
= 17633 1
+ 55 0
s 17635
+ 238 0
s 17637
= 17638 1
s 55
= 239 198
refl 17640
law 17642
subst 17641 55 1 1767 17643
= 17638 198
add0 55
law 17646
refl 17636
law 17648
subst 17645 17635 55 17647 17649
subst 17639 17640 198 17644 17650
addS 55 0
law 17652
subst 17634 17636 198 17651 17653
mulS 51 1
law 17655
subst 17631 17632 198 17654 17656
intro 17657
gen 17658
mp 17623 17629 17659
mp 57 17619 17660
intro 17661
= 10949 1
+ 17312 1
+ 17318 5
= 17665 1
= 17665 13
refl 17664
law 17668
subst 17667 17312 0 17322 17669
subst 17666 2 1 17287 17670
mulS 1 0
law 17672
subst 17663 17664 1 17671 17673
gen 17674
mp 54 17662 17675
intro 17676
* 0 198
= 17678 0
imp 49 17679
all 17680
* 0 0
= 17682 0
ind 49
mul0 0
law 17685
mp 17683 17684 17686
* 0 6
= 17688 1
+ 48 0
+ 2537 0
= 17691 1
add0 48
law 17693
subst 17692 48 0 1767 17694
mulS 0 1
law 17696
subst 17689 17690 0 17695 17697
intro 17698
gen 17699
mp 17681 17687 17700
mp 50 17677 17701
intro 17702
= 118 25
imp 17704 6381
= 133 8
imp 17706 2999
all 17707
spec 40 17 1767
spec 17708 5 17709
spec 17705 1 17710
= 140 1
= 16581 1
spec 14 5 13514
subst 17713 13 8 17714 1767
subst 17712 42 8 17715 16617
mp 36 17711 17716
intro 17717
gen 17718
gen 17719
gen 17720
mp 47 17703 17721
intro 17722
+ 17 198
= 17724 16280
imp 17725 37
imp 38 17726
all 17727
= 13488 13518
imp 17729 109
ind 38
subst 17267 13518 1 13522 1767
subst 2479 13488 1 17732 16540
intro 17733
mp 17730 17731 17734
= 16576 9
inj 25 8
law 17737
+ 117 6
= 17739 1
subst 17740 16280 9 16299 1767
= 1 17739
addS 17 1
law 17743
refl 17724
law 17745
subst 17742 17724 16576 17744 17746
subst 16579 17724 9 17741 17747
mp 17736 17738 17748
mp 36 1767 17749
intro 17750
intro 17751
gen 17752
mp 17728 17735 17753
gen 17754
gen 17755
mp 41 17723 17756
intro 17757
+ 117 18
= 17759 1
+ 17385 5
= 17761 1
+ 10907 1
+ 17 117
+ 17764 1
= 17765 11619
spec 10856 17 10857
spec 17766 1 17767
= 17761 13
spec 5883 5 5884
refl 19
law 17771
subst 17769 18 10907 17770 17772
subst 17762 17763 31 17768 17773
= 1 17761
+ 17385 1
= 17776 11618
spec 5938 5 5939
spec 17777 1 17778
subst 17775 19 20 17779 17772
subst 17760 19 31 17774 17780
gen 17781
gen 17782
gen 17783
mp 35 17758 17784
intro 17785
+ 17 13
+ 140 17
= 1 17788
spec 5938 1 5939
spec 10855 5 17790
refl 26
law 17792
subst 17789 26 17787 17791 17793
= 17759 118
refl 20
law 17796
subst 17795 8 13 11154 17797
subst 17760 17787 26 17794 17798
subst 17762 20 26 17799 17779
gen 17800
gen 17801
gen 17802
mp 30 17786 17803
intro 17804
+ 18 198
+ 17 16280
= 17806 17807
imp 21 17808
all 17809
+ 8 0
+ 5 13518
= 17811 17812
ind 21
+ 18 0
= 17815 1
= 18 25
= 1 13488
refl 13518
law 17819
subst 17818 13518 1 13522 17820
refl 8
law 17822
subst 17817 1 13518 17821 17823
add0 8
law 17825
subst 17816 8 17812 17824 17826
mp 17813 17814 17827
+ 17385 6
= 17829 1
s 19
s 17761
= 17832 1
s 20
s 17759
= 17835 1
+ 17 9
+ 117 16294
= 17838 118
refl 17837
law 17840
subst 17839 9 16280 16302 17841
= 1 17838
addS 17 8
law 17844
subst 17843 17837 17834 17845 17841
subst 17836 17837 17807 17842 17846
= 17832 198
refl 17831
law 17849
subst 17848 19 20 1767 17850
subst 17833 17834 17807 17847 17851
addS 18 1
law 17853
subst 17830 17831 17807 17852 17854
intro 17855
gen 17856
mp 17810 17828 17857
gen 17858
gen 17859
mp 24 17805 17860
intro 17861
= 16280 13460
imp 14 17863
all 17864
= 13518 2
ind 14
+ 0 5
= 1 17868
refl 2
law 17870
subst 17869 2 1 17287 17871
subst 17265 1 2 17872 13522
mp 17866 17867 17873
s 13
= 1 13463
spec 11 1 1767
spec 10 5 17877
subst 17876 13460 17875 17878 13534
= 16294 198
refl 9
law 17881
subst 17880 8 13 1767 17882
subst 16295 17875 13460 17879 17883
subst 16536 9 13460 17884 16299
intro 17885
gen 17886
mp 17865 17874 17887
gen 17888
mp 16 17862 17889
intro 17890
+ 6 198
s 16280
= 17892 17893
imp 10 17894
all 17895
+ 198 0
= 17897 13519
ind 10
+ 6 0
= 17900 1
subst 16480 1 13518 17821 16499
add0 198
law 17903
subst 17901 198 13519 17902 17904
mp 17898 17899 17905
+ 173 6
= 17907 1
s 7
s 13466
= 17910 1
s 9
s 16294
= 17913 198
refl 17912
law 17915
subst 17914 9 16280 16302 17916
= 17910 198
refl 17909
law 17919
subst 17918 7 9 1767 17920
subst 17911 17912 17893 17917 17921
addS 6 1
law 17923
subst 17908 17909 17893 17922 17924
intro 17925
gen 17926
mp 17896 17906 17927
gen 17928
mp 12 17891 17929
intro 17930
+ 0 198
= 17932 198
imp 3 17933
all 17934
+ 0 0
= 17936 0
ind 3
add0 0
law 17939
mp 17937 17938 17940
+ 0 6
= 17942 1
s 2
s 17868
= 17945 198
refl 17944
law 17947
subst 17946 2 1 1767 17948
addS 0 1
law 17950
subst 17943 17944 198 17949 17951
intro 17952
gen 17953
mp 17935 17941 17954
mp 4 17931 17955"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 11
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part9.rest 11 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → (((((n0 = 0) → (n1 = 0)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 * n2) = n0) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((n0 = 0) → False) → (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, ((∃ n2 : Nat, (((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n1 = 0)) ∧ (((n0 = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) ∧ ((n3 * n2) = n0))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → (((n0 = 0) → False) → ((∃ n3 : Nat, ((n0 * n3) = n2)) → False))))))) → (n1 = (Nat.succ 0)))))) :=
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
