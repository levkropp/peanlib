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
  peanis_table% "v n2
z
s 1
s 2
+ 0 3
= 4 2
v n1
= 6 2
imp 5 7
bot
imp 5 9
v n0
+ 3 11
= 12 0
imp 13 9
all 14
imp 15 9
* 0 11
v n3
+ 18 3
= 17 19
imp 20 9
all 21
imp 22 9
= 12 6
imp 24 9
all 25
imp 26 9
s 6
+ 28 11
= 29 18
imp 30 9
all 31
imp 32 9
* 6 11
v n4
+ 35 3
= 34 36
imp 37 9
all 38
imp 39 9
imp 40 9
imp 33 41
imp 27 42
all 43
imp 44 9
imp 23 45
imp 46 9
imp 47 9
imp 16 48
imp 49 9
imp 10 50
imp 51 9
imp 8 52
imp 53 9
= 6 1
= 11 1
imp 55 56
+ 2 11
= 58 0
imp 59 9
all 60
imp 61 9
* 0 6
+ 63 11
= 64 19
imp 65 9
imp 33 66
imp 67 9
imp 68 9
all 69
imp 70 9
imp 62 71
imp 72 9
imp 57 73
imp 74 9
= 29 19
imp 76 9
all 77
imp 78 9
imp 75 79
imp 54 80
all 81
all 82
all 83"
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
s 17
+ 164 1
= 165 6
imp 166 89
all 167
imp 168 89
imp 113 169
all 170
all 171
= 7 5
imp 173 89
all 174
imp 175 89
imp 176 89
all 177
= 165 5
imp 179 89
all 180
imp 181 89
imp 109 89
imp 182 183
all 184
all 185
= 1 0
imp 187 89
s 1
= 5 189
imp 190 89
all 191
imp 192 89
imp 188 193
all 194
imp 113 89
= 8 17
imp 197 89
all 198
imp 199 89
imp 196 200
all 201
all 202
imp 183 182
imp 113 204
all 205
all 206
imp 200 109
imp 113 208
all 209
all 210
= 5 51
= 1 51
imp 212 213
imp 212 89
s 51
+ 216 1
= 217 5
imp 218 89
all 219
imp 220 89
= 59 17
imp 222 89
all 223
imp 224 89
= 7 17
imp 226 89
all 227
imp 228 89
= 59 117
imp 230 89
all 231
imp 232 89
imp 233 89
imp 229 234
imp 221 235
all 236
imp 237 89
imp 225 238
imp 239 89
imp 240 89
imp 221 241
imp 242 89
imp 215 243
imp 244 89
imp 214 245
imp 246 89
imp 247 225
all 248
all 249
+ 51 1
= 251 5
imp 252 89
all 253
imp 254 89
imp 255 193
all 256
imp 196 229
all 258
all 259
s 132
+ 261 1
v n5
s 263
= 262 264
imp 265 89
all 266
imp 267 89
* 261 5
+ 269 117
= 270 263
* 261 1
+ 272 17
= 273 263
imp 274 200
imp 271 275
imp 268 276
all 277
all 278
all 279
all 280
all 281
all 282
s 117
+ 284 1
= 285 263
imp 286 89
all 287
imp 288 89
* 132 117
+ 290 17
= 291 263
imp 292 89
imp 289 293
imp 294 89
= 7 263
imp 296 89
all 297
imp 298 89
* 132 5
+ 300 1
= 301 263
imp 302 89
imp 299 303
imp 304 89
= 117 5
= 17 1
imp 307 89
imp 306 308
imp 309 89
imp 305 310
imp 295 311
all 312
all 313
all 314
all 315
all 316
all 317
= 17 0
= 5 0
imp 319 320
= 251 117
imp 322 89
all 323
imp 324 89
= 7 132
imp 326 89
all 327
imp 328 89
* 117 17
+ 330 1
= 331 132
imp 332 89
imp 329 333
imp 334 89
imp 335 89
all 336
imp 337 89
imp 325 338
imp 339 89
imp 321 340
imp 341 89
imp 319 187
+ 153 1
= 344 132
imp 345 89
imp 329 346
imp 347 89
imp 348 89
all 349
imp 350 89
imp 325 351
imp 352 89
imp 343 353
imp 354 89
imp 355 109
imp 342 356
all 357
all 358
all 359
all 360
= 7 117
imp 362 89
all 363
imp 364 89
+ 69 1
= 366 117
imp 367 89
imp 365 368
imp 369 89
imp 370 342
all 371
all 372
all 373
all 374
= 251 6
imp 376 89
all 377
imp 378 89
all 379
imp 247 255
all 381
all 382
= 17 51
imp 384 212
imp 384 89
= 217 17
imp 387 89
all 388
imp 389 89
= 70 117
imp 391 89
all 392
imp 393 89
= 59 132
imp 395 89
all 396
imp 397 89
imp 398 89
imp 365 399
imp 221 400
all 401
imp 402 89
imp 394 403
imp 404 89
imp 405 89
imp 390 406
imp 407 89
imp 386 408
imp 409 89
imp 385 410
imp 411 89
imp 320 187
= 251 17
imp 414 89
all 415
imp 416 89
imp 370 89
all 418
imp 419 89
imp 417 420
imp 421 89
imp 413 422
imp 423 89
imp 424 222
imp 412 425
all 426
all 427
all 428
= 262 117
imp 430 89
all 431
imp 432 89
s 151
+ 434 1
= 435 153
imp 436 89
all 437
imp 438 89
imp 113 439
imp 417 440
imp 433 441
all 442
all 443
all 444
all 445
= 70 5
imp 447 89
all 448
imp 449 89
imp 213 89
= 1 5
imp 451 452
imp 225 453
all 454
imp 455 89
imp 221 456
imp 457 89
imp 458 89
imp 183 459
imp 215 460
imp 450 461
all 462
all 463
imp 182 459
imp 390 465
imp 450 466
all 467
all 468
imp 452 89
imp 470 89
imp 451 471
imp 472 89
imp 473 89
imp 225 474
imp 475 89
imp 476 89
all 477
imp 478 89
imp 459 479
imp 221 480
all 481
= 48 5
imp 483 89
all 484
imp 485 89
imp 486 187
all 487
imp 320 89
imp 188 489
imp 450 490
all 491
all 492
= 25 69
imp 494 89
all 495
imp 496 89
imp 255 497
all 498
all 499
imp 188 113
imp 450 501
all 502
all 503
imp 229 89
imp 221 505
imp 506 89
imp 507 89
imp 225 508
imp 509 89
imp 510 89
all 511
imp 512 89
imp 459 513
imp 221 514
all 515
imp 225 89
imp 229 517
imp 221 518
all 519
imp 520 89
imp 221 521
imp 522 89
imp 458 523
imp 523 458
imp 525 89
imp 524 526
imp 527 89
all 528
* 117 1
= 530 17
imp 531 89
all 532
imp 533 89
= 530 5
imp 535 89
all 536
imp 537 89
imp 450 538
imp 534 539
all 540
all 541
all 542
imp 243 458
all 544
all 545
imp 247 458
all 547
imp 451 548
all 549
+ 17 216
+ 117 216
= 366 552
imp 553 89
imp 365 554
imp 555 89
imp 556 89
all 557
imp 558 89
imp 417 559
imp 560 89
imp 413 561
imp 562 89
= 551 51
imp 564 212
imp 564 89
= 70 552
imp 567 89
all 568
imp 569 89
+ 132 216
= 59 571
imp 572 89
all 573
imp 574 89
imp 575 89
imp 365 576
imp 221 577
all 578
imp 579 89
imp 570 580
imp 581 89
imp 582 89
imp 390 583
imp 584 89
imp 566 585
imp 586 89
imp 565 587
imp 588 89
= 552 51
imp 590 384
imp 590 89
= 217 117
imp 593 89
all 594
imp 595 89
= 530 571
imp 597 89
all 598
imp 599 89
+ 263 216
= 59 601
imp 602 89
all 603
imp 604 89
imp 605 89
imp 329 606
imp 221 607
all 608
imp 609 89
imp 600 610
imp 611 89
imp 612 89
imp 596 613
imp 614 89
imp 592 615
imp 616 89
imp 591 617
imp 618 89
= 344 571
imp 620 89
imp 329 621
imp 622 89
imp 623 89
all 624
imp 625 89
imp 325 626
imp 627 89
imp 343 628
imp 629 89
imp 630 567
imp 619 631
= 571 51
imp 633 212
imp 633 89
= 70 601
imp 636 89
all 637
imp 638 89
v n6
+ 640 216
= 59 641
imp 642 89
all 643
imp 644 89
imp 645 89
imp 365 646
imp 221 647
all 648
imp 649 89
imp 639 650
imp 651 89
imp 652 89
imp 390 653
imp 654 89
imp 635 655
imp 656 89
imp 634 657
imp 658 89
= 366 601
imp 660 89
imp 365 661
imp 662 89
imp 663 89
all 664
imp 665 89
imp 417 666
imp 667 89
imp 413 668
imp 669 89
imp 670 572
imp 659 671
all 672
hyp
spec 428 551 674
spec 673 5 675
spec 632 1 676
mp 589 677 674
mp 563 678 674
= 7 330
imp 680 89
all 681
imp 682 89
spec 56 1 674
* 51 17
s 685
+ 686 1
= 687 153
imp 688 89
all 689
imp 690 89
imp 113 691
imp 417 692
imp 596 693
= 217 132
imp 695 89
all 696
imp 697 89
= 687 300
imp 699 89
all 700
imp 701 89
imp 113 702
imp 417 703
imp 698 704
all 705
all 694
all 707
spec 445 51 674
spec 708 5 709
spec 706 1 710
spec 694 1 711
= 1 17
imp 451 713
imp 233 714
all 715
imp 716 89
imp 390 717
imp 590 213
imp 229 606
imp 221 720
all 721
imp 722 89
imp 575 723
imp 724 89
imp 725 89
imp 221 726
imp 727 89
imp 592 728
imp 729 89
imp 719 730
imp 731 89
imp 732 458
spec 549 551 674
= 217 51
imp 735 89
all 736
imp 737 89
spec 177 51 674
+ 216 0
+ 740 1
= 741 552
imp 742 89
all 743
imp 744 89
= 217 740
imp 746 89
all 747
imp 748 89
= 741 5
imp 750 89
all 751
imp 752 89
imp 753 221
imp 749 754
imp 113 221
imp 390 756
all 757
spec 130 216 674
spec 758 740 759
spec 755 551 760
= 216 740
= 216 1
imp 763 221
spec 115 216 674
spec 764 740 765
+ 51 51
= 1 740
= 740 1
+ 767 0
add0 767
law 771
+ 1 0
= 740 773
= 1 767
= 767 1
+ 51 0
s 777
= 778 189
add0 51
law 780
refl 778
law 782
subst 779 777 51 781 783
addS 51 0
law 785
subst 776 778 216 784 786
refl 767
law 788
subst 775 767 216 787 789
refl 740
law 791
subst 774 216 767 790 792
subst 769 770 767 772 793
subst 768 740 767 794 792
subst 763 767 740 795 790
mp 762 766 796
mp 749 761 797
+ 216 117
+ 799 1
= 800 552
imp 801 89
all 802
imp 803 89
= 741 799
imp 805 89
all 806
imp 807 89
+ 216 132
= 741 809
imp 810 89
all 811
imp 812 89
+ 809 1
= 814 5
imp 815 89
all 816
imp 817 89
imp 818 753
imp 813 819
= 741 17
imp 821 89
all 822
imp 823 89
imp 113 753
imp 824 825
all 826
+ 216 17
spec 130 740 674
spec 827 828 829
spec 820 551 830
= 2 117
imp 832 89
all 833
imp 834 89
= 217 216
imp 836 89
all 837
imp 838 89
+ 216 5
= 741 840
imp 841 89
all 842
imp 843 89
imp 102 844
imp 839 845
+ 828 1
= 847 840
imp 848 89
all 849
imp 850 89
imp 113 851
imp 839 852
all 853
= 847 140
imp 855 89
all 856
imp 857 89
imp 113 858
imp 596 859
all 860
all 861
spec 149 216 674
spec 862 216 863
spec 854 0 864
spec 846 17 865
spec 97 216 674
mp 839 866 867
spec 102 17 674
mp 835 868 869
mp 808 831 870
= 828 551
= 799 1
imp 873 818
spec 115 828 674
spec 874 551 875
+ 51 17
+ 51 877
= 1 552
= 552 1
+ 17 767
+ 117 767
= 882 1
+ 17 51
+ 51 884
+ 117 51
+ 51 886
= 887 251
+ 1 117
= 118 889
spec 15 17 674
spec 890 51 891
refl 885
law 893
subst 888 884 877 892 894
+ 117 251
+ 51 118
= 896 897
+ 132 8
+ 5 133
= 899 900
all 901
spec 34 17 674
spec 902 51 903
spec 898 51 904
subst 883 885 878 895 905
= 552 118
refl 551
law 908
subst 907 216 767 790 909
subst 880 881 878 906 910
subst 879 551 878 911 909
+ 767 17
+ 767 1
+ 51 251
= 914 915
+ 51 5
+ 917 1
+ 51 8
= 918 919
all 920
spec 23 51 674
spec 921 51 922
spec 916 17 923
= 799 889
refl 828
law 926
subst 925 216 767 790 927
subst 873 913 878 924 928
subst 873 878 551 912 929
mp 872 876 930
mp 804 871 931
mp 745 798 932
subst 221 551 51 674 933
mp 738 739 934
intro 935
mp 566 734 936
spec 733 5 937
mp 589 938 674
mp 390 674 674
intro 940
intro 941
mp 718 939 942
intro 943
dne 944
mp 390 712 945
= 0 1
imp 947 89
imp 948 255
imp 102 949
spec 206 0 674
spec 950 1 951
spec 102 1 674
mp 102 952 953
= 551 0
= 0 551
= 251 552
imp 957 89
all 958
imp 959 89
imp 255 948
spec 185 0 674
spec 961 551 962
= 217 552
imp 964 89
all 965
imp 966 89
= 251 216
imp 968 89
all 969
imp 970 89
imp 221 255
imp 971 972
imp 113 255
imp 417 974
all 975
spec 130 51 674
spec 976 216 977
spec 973 551 978
= 2 51
imp 980 89
all 981
imp 982 89
imp 102 379
spec 171 0 674
spec 984 51 985
spec 102 51 674
mp 983 986 987
mp 971 979 988
mp 967 989 933
mp 960 963 990
subst 879 551 0 674 909
mp 956 991 992
intro 993
= 69 1
* 5 0
mul0 5
law 997
= 69 70
refl 59
law 1000
subst 999 1 0 674 1001
subst 995 996 0 998 1002
= 1 69
subst 1004 59 551 679 1001
subst 880 59 0 1003 1005
mp 955 994 1006
intro 1007
refl 0
law 1009
subst 187 0 1 674 1010
mp 187 1008 1011
intro 1012
mp 948 954 1013
mp 255 946 1014
spec 97 1 674
mp 97 1015 1016
subst 683 55 1 684 1017
subst 182 59 551 679 1018
intro 1019
intro 1020
gen 1021
gen 1022
gen 1023
intro 1024
imp 229 399
imp 221 1026
all 1027
imp 1028 89
imp 233 1029
imp 1030 89
imp 1031 89
imp 221 1032
imp 1033 89
imp 1034 458
spec 545 5 674
spec 1035 1 1036
mp 244 674 674
intro 1038
intro 1039
mp 246 674 1040
intro 1041
dne 1042
mp 215 1043 674
mp 243 1037 1044
intro 1045
gen 1046
intro 1047
gen 1048
mp 550 1025 1049
intro 1050
spec 528 1 674
mp 525 674 674
intro 1053
intro 1054
mp 527 1052 1055
intro 1056
dne 1057
mp 221 674 674
mp 405 674 674
intro 1060
intro 1061
mp 407 674 1062
intro 1063
dne 1064
mp 402 674 674
intro 1066
intro 1067
mp 404 1065 1068
intro 1069
dne 1070
spec 401 1 1071
mp 221 1072 674
mp 229 1073 674
imp 538 450
imp 394 1075
spec 542 1 674
spec 541 5 1077
spec 1076 17 1078
mp 225 1079 674
mp 394 1080 674
mp 233 1074 1081
intro 1082
intro 1083
intro 1084
gen 1085
mp 520 1059 1086
intro 1087
mp 523 1058 1088
intro 1089
mp 237 674 674
intro 1091
intro 1092
mp 239 674 1093
intro 1094
dne 1095
mp 237 1090 1096
intro 1097
mp 225 674 674
intro 1099
intro 1100
mp 239 674 1101
intro 1102
dne 1103
mp 225 1098 1104
intro 1105
mp 240 674 674
intro 1107
intro 1108
mp 242 674 1109
intro 1110
dne 1111
mp 240 1106 1112
intro 1113
intro 1059
intro 1115
mp 242 674 1116
intro 1117
dne 1118
mp 221 1114 1119
intro 1120
mp 243 1121 674
intro 1122
gen 1123
gen 1124
mp 546 1051 1125
intro 1126
* 132 1
= 1128 17
imp 1129 89
all 1130
imp 1131 89
* 263 1
= 1133 117
imp 1134 89
all 1135
imp 1136 89
* 132 59
= 1138 17
spec 1135 59 674
* 263 69
= 1141 1
* 300 1
* 263 17
* 1144 5
= 1145 1
= 1145 64
refl 1143
law 1148
subst 1147 300 117 674 1149
subst 1146 530 17 674 1150
= 1 1145
* 1144 1
* 263 70
= 1153 1154
* 640 5
* 1156 1
* 640 59
= 1157 1158
all 1159
spec 86 132 674
spec 1160 5 1161
spec 1155 1 1162
subst 1152 1143 1138 1163 1149
subst 1142 1143 17 1151 1164
mp 1139 1140 1165
intro 1166
mp 1137 674 1167
intro 1168
gen 1169
mp 533 674 1170
intro 1171
dne 1172
mp 1132 674 1173
intro 1174
gen 1175
mp 533 674 1176
intro 1177
dne 1178
intro 1179
intro 1180
gen 1181
gen 1182
gen 1183
mp 543 1127 1184
intro 1185
mp 457 674 1116
intro 1187
dne 1188
mp 221 674 1189
imp 718 89
spec 468 1 674
spec 467 5 1192
mp 225 1193 674
mp 221 1194 674
mp 229 1195 674
mp 1191 1196 674
intro 1197
intro 1198
intro 1199
gen 1200
mp 520 1190 1201
intro 1202
intro 1203
mp 524 674 1204
spec 515 1 674
mp 221 1206 674
mp 459 1207 674
imp 365 234
imp 221 1209
spec 1210 1 674
mp 221 1211 674
mp 229 1212 674
mp 225 1213 674
intro 1214
mp 229 674 674
intro 1216
intro 1217
mp 506 674 1218
intro 1219
dne 1220
mp 229 1215 1221
intro 1222
mp 506 674 1116
intro 1224
dne 1225
mp 221 1223 1226
intro 1227
mp 507 674 674
intro 1229
intro 1230
mp 509 674 1231
intro 1232
dne 1233
mp 507 1228 1234
intro 1235
mp 509 674 1101
intro 1237
dne 1238
mp 225 1236 1239
intro 1240
mp 510 1241 674
mp 89 674 1242
intro 1243
gen 1244
mp 512 1208 1245
intro 1246
dne 1247
intro 1248
dne 1249
intro 1250
mp 520 674 674
intro 1252
intro 1253
mp 522 674 1254
intro 1255
dne 1256
mp 520 1251 1257
intro 1258
mp 522 674 1116
intro 1260
dne 1261
mp 221 1259 1262
intro 1263
mp 523 1264 674
intro 1265
mp 525 1205 1266
intro 1267
gen 1268
mp 529 1186 1269
intro 1270
spec 481 1 674
mp 221 1272 674
mp 459 1273 674
imp 365 89
imp 221 1275
imp 1276 89
imp 1277 89
imp 233 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
spec 1281 1 674
= 51 1
imp 1285 89
imp 1286 221
imp 255 1287
spec 206 51 674
spec 1288 1 1289
spec 492 1 674
spec 491 5 1291
mp 225 1292 674
= 0 5
spec 961 5 962
spec 973 5 978
spec 107 51 674
mp 971 1296 1297
mp 390 1298 674
mp 417 1295 1299
refl 5
law 1301
subst 713 5 0 674 1302
mp 1294 1300 1303
intro 1304
mp 489 1293 1305
mp 187 1306 1011
intro 1307
mp 948 954 1308
mp 255 1290 1309
refl 51
law 1311
subst 213 51 1 674 1312
mp 213 674 1313
intro 1314
mp 1286 1310 1315
mp 221 674 1316
spec 206 1 674
spec 205 5 1318
spec 503 1 674
spec 502 5 1320
mp 225 1321 674
mp 489 1322 1305
mp 200 1319 1323
mp 470 1324 674
mp 229 1317 1325
intro 1326
mp 507 1099 1327
intro 1328
mp 510 1284 1329
intro 1330
intro 1331
mp 470 674 674
intro 1333
intro 1334
mp 472 674 1335
intro 1336
dne 1337
mp 470 1332 1338
intro 1339
mp 451 674 674
intro 1341
intro 1342
mp 472 674 1343
intro 1344
dne 1345
mp 451 1340 1346
intro 1347
mp 473 674 674
intro 1349
intro 1350
mp 475 674 1351
intro 1352
dne 1353
mp 473 1348 1354
intro 1355
mp 475 674 1101
intro 1357
dne 1358
mp 225 1356 1359
intro 1360
mp 476 1361 674
mp 1283 674 1362
intro 1363
gen 1364
mp 478 1274 1365
intro 1366
dne 1367
intro 1368
intro 1369
gen 1370
mp 516 1271 1371
intro 1372
= 344 17
imp 1374 89
all 1375
imp 1376 89
= 118 153
imp 1378 89
all 1379
imp 1380 89
= 133 151
imp 1382 89
all 1383
imp 1384 89
= 152 5
imp 1386 89
all 1387
imp 1388 89
= 133 5
imp 1390 89
all 1391
imp 1392 89
imp 1389 1393
imp 1385 1394
+ 263 1
= 1396 17
imp 1397 89
all 1398
imp 1399 89
= 1396 5
imp 1401 89
all 1402
imp 1403 89
imp 113 1404
imp 1400 1405
all 1406
spec 130 17 674
spec 1407 70 1408
spec 1395 5 1409
= 133 300
imp 1411 89
all 1412
imp 1413 89
imp 255 1414
spec 499 17 674
spec 1415 1 1416
mp 187 674 1011
intro 1418
mp 948 954 1419
mp 255 1417 1420
mp 1381 1410 1421
= 153 1
imp 1423 1389
spec 115 70 674
spec 1424 5 1425
mp 447 1426 674
mp 1377 1422 1427
intro 1428
* 17 0
mul0 17
law 1431
= 153 530
refl 70
law 1434
subst 1433 1 0 674 1435
subst 1423 1430 0 1432 1436
= 1 153
subst 1438 70 5 674 1435
subst 307 70 0 1437 1439
mp 320 674 1440
intro 1441
mp 188 1429 1442
mp 122 674 1443
intro 1444
gen 1445
mp 449 674 1446
intro 1447
dne 1448
intro 1449
intro 1450
gen 1451
gen 1452
mp 504 1373 1453
intro 1454
* 17 51
+ 1456 1
= 1457 69
imp 1458 89
all 1459
imp 1460 89
= 25 1456
imp 1462 89
all 1463
imp 1464 89
* 117 51
= 118 1466
imp 1467 89
all 1468
imp 1469 89
+ 1466 1
= 1471 5
imp 1472 89
all 1473
imp 1474 89
imp 1475 126
imp 1470 1476
= 133 17
imp 1478 89
all 1479
imp 1480 89
imp 113 1393
imp 1481 1482
all 1483
* 5 51
spec 130 5 674
spec 1484 1485 1486
spec 1477 59 1487
= 5 1485
imp 307 126
spec 115 5 674
spec 1490 1485 1491
= 1 1456
spec 53 5 674
refl 1485
law 1495
subst 1493 1485 5 1494 1496
mp 1489 1492 1497
mp 1465 1488 1498
= 25 17
imp 1500 89
all 1501
imp 1502 89
= 118 117
imp 1504 89
all 1505
imp 1506 89
= 1471 153
imp 1508 89
all 1509
imp 1510 89
imp 255 1511
imp 1507 1512
= 133 132
imp 1514 89
all 1515
imp 1516 89
= 152 300
imp 1518 89
all 1519
imp 1520 89
imp 113 1521
imp 1517 1522
all 1523
= 1396 117
imp 1525 89
all 1526
imp 1527 89
+ 1144 1
= 1529 153
imp 1530 89
all 1531
imp 1532 89
imp 113 1533
imp 1528 1534
all 1535
all 1536
spec 162 5 674
spec 1537 5 1538
spec 1524 51 1539
spec 1513 1 1540
spec 97 5 674
mp 1503 1541 1542
mp 255 1543 674
mp 1461 1499 1544
intro 1545
gen 1546
gen 1547
mp 500 1455 1548
intro 1549
spec 487 1 674
subst 225 5 0 674 674
mp 486 1551 1552
mp 187 674 1553
intro 1554
intro 1555
intro 1556
gen 1557
gen 1558
mp 493 1550 1559
intro 1560
spec 49 1 674
* 0 5
= 1 1563
refl 48
law 1565
subst 1564 48 5 674 1566
subst 307 48 0 1562 1567
mp 320 674 1568
intro 1569
gen 1570
mp 485 674 1571
intro 1572
dne 1573
intro 1574
gen 1575
mp 488 1561 1576
intro 1577
imp 713 89
imp 1579 89
imp 451 1580
imp 1581 89
imp 1582 89
imp 233 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
spec 1586 1 674
mp 470 1341 674
intro 1590
mp 473 1099 1591
intro 1592
mp 476 1589 1593
intro 1594
mp 1588 674 1595
intro 1596
dne 1597
intro 1598
intro 1599
gen 1600
mp 455 1059 1601
intro 1602
mp 458 674 1603
intro 1604
dne 1605
intro 1606
intro 1607
gen 1608
mp 482 1578 1609
intro 1610
imp 308 459
imp 386 1612
imp 538 1613
spec 463 5 674
spec 1614 1 1615
mp 450 1616 674
= 51 5
imp 221 1286
spec 185 51 674
spec 1619 5 1620
mp 390 1621 674
subst 713 5 51 674 1302
mp 1618 1622 1623
intro 1624
mp 215 1617 1625
= 285 5
imp 1627 89
all 1628
imp 1629 89
imp 1630 308
spec 185 5 674
spec 1631 1 1632
mp 182 1633 674
mp 183 1626 1634
intro 1635
intro 1636
intro 1637
gen 1638
gen 1639
mp 469 1611 1640
intro 1641
mp 455 674 674
intro 1643
intro 1644
mp 457 674 1645
intro 1646
dne 1647
spec 454 5 1648
mp 450 1649 674
mp 215 1650 674
mp 109 674 1651
intro 1652
intro 1653
intro 1654
intro 1655
gen 1656
gen 1657
mp 464 1642 1658
intro 1659
* 261 17
+ 1661 1
= 1662 153
imp 1663 89
all 1664
imp 1665 89
= 435 1661
imp 1667 89
all 1668
imp 1669 89
* 263 117
s 1671
+ 1672 1
* 264 117
= 1673 1674
imp 1675 89
all 1676
imp 1677 89
+ 1674 1
= 1679 5
imp 1680 89
all 1681
imp 1682 89
= 1673 5
imp 1684 89
all 1685
imp 1686 89
imp 1683 1687
imp 1678 1688
* 640 132
s 1690
+ 1691 1
= 1692 17
imp 1693 89
all 1694
imp 1695 89
= 1692 5
imp 1697 89
all 1698
imp 1699 89
imp 113 1700
imp 1696 1701
all 1702
* 284 5
s 153
spec 130 1705 674
spec 1703 1704 1706
spec 1689 70 1707
+ 151 51
+ 1709 1
= 1710 1661
imp 1711 89
all 1712
imp 1713 89
= 435 1709
imp 1715 89
all 1716
imp 1717 89
+ 1671 51
= 1673 1719
imp 1720 89
all 1721
imp 1722 89
+ 1719 1
= 1724 5
imp 1725 89
all 1726
imp 1727 89
imp 1728 1687
imp 1723 1729
+ 153 51
spec 1703 1731 1706
spec 1730 1704 1732
= 1705 1731
= 434 1
imp 1735 1687
spec 115 1705 674
spec 1736 1731 1737
* 5 117
+ 51 1739
= 1 1709
= 1709 1
+ 1739 51
* 17 132
+ 1744 1
+ 1 1744
= 1745 1746
spec 15 1739 674
spec 1747 51 1748
+ 1 51
= 1709 1750
* 1 132
= 1128 1752
spec 66 117 674
spec 1753 5 1754
refl 1731
law 1756
subst 1751 153 1739 1755 1757
subst 1742 1743 1740 1749 1758
subst 1741 1731 1740 1759 1757
s 1739
+ 1744 51
= 1 1762
= 1762 1
+ 1739 0
s 1765
+ 1744 0
s 1767
= 1768 189
add0 1739
law 1770
refl 1766
law 1772
subst 1769 1765 1739 1771 1773
addS 1739 0
law 1775
subst 1764 1766 1761 1774 1776
refl 1743
law 1778
subst 1763 1743 1761 1777 1779
= 434 189
refl 1705
law 1782
subst 1781 153 1739 1755 1783
subst 1735 1761 1743 1780 1784
subst 1735 1743 1740 1749 1785
subst 1735 1740 1731 1760 1786
mp 1734 1738 1787
mp 1718 1733 1788
+ 151 17
+ 1790 1
= 1791 1661
imp 1792 89
all 1793
imp 1794 89
= 1710 1790
imp 1796 89
all 1797
imp 1798 89
+ 1671 117
= 1724 1800
imp 1801 89
all 1802
imp 1803 89
+ 1800 1
= 1805 5
imp 1806 89
all 1807
imp 1808 89
imp 1809 1728
imp 1804 1810
+ 1690 51
+ 1812 1
= 1813 17
imp 1814 89
all 1815
imp 1816 89
= 1813 5
imp 1818 89
all 1819
imp 1820 89
imp 113 1821
imp 1817 1822
all 1823
+ 153 5
spec 130 1731 674
spec 1824 1825 1826
spec 1811 1704 1827
= 152 151
imp 1829 89
all 1830
imp 1831 89
+ 1671 1
= 1833 1671
imp 1834 89
all 1835
imp 1836 89
+ 1671 5
= 1724 1838
imp 1839 89
all 1840
imp 1841 89
imp 255 1842
imp 1837 1843
+ 1690 1
= 1845 1690
imp 1846 89
all 1847
imp 1848 89
+ 1690 17
+ 1850 1
+ 1690 5
= 1851 1852
imp 1853 89
all 1854
imp 1855 89
imp 113 1856
imp 1849 1857
all 1858
v n7
* 1860 263
+ 1861 1
= 1862 117
imp 1863 89
all 1864
imp 1865 89
+ 1861 17
+ 1867 1
= 1868 140
imp 1869 89
all 1870
imp 1871 89
imp 113 1872
imp 1866 1873
all 1874
all 1875
spec 149 153 674
spec 1876 153 1877
spec 1859 51 1878
spec 1844 5 1879
spec 97 153 674
mp 1832 1880 1881
mp 417 1882 674
mp 1799 1828 1883
= 1825 1704
= 1790 1
imp 1886 1809
spec 115 1825 674
spec 1887 1704 1888
+ 5 1739
= 1 1661
= 1661 1
+ 51 117
* 1893 5
+ 51 132
* 1895 17
= 1896 1
* 51 5
+ 1898 153
+ 685 151
= 1900 1
+ 5 153
+ 17 151
= 1903 25
refl 1902
law 1905
subst 1904 153 1739 1755 1906
+ 1 151
= 1900 1908
spec 56 5 674
refl 1899
law 1911
subst 1909 1898 5 1910 1912
subst 1901 1902 1890 1907 1913
* 1895 1
+ 55 1128
= 1915 1916
* 917 1
+ 55 59
= 1918 1919
all 1920
spec 80 51 674
spec 1921 117 1922
spec 1917 5 1923
subst 1897 1899 1890 1914 1924
* 1 17
= 1661 1926
= 261 1
+ 1 132
= 133 1929
spec 15 117 674
spec 1930 51 1931
+ 132 51
= 1 1933
= 1933 1
+ 117 0
s 1936
+ 132 0
s 1938
= 1939 189
add0 117
law 1941
refl 1937
law 1943
subst 1940 1936 117 1942 1944
addS 117 0
law 1946
subst 1935 1937 284 1945 1947
refl 886
law 1949
subst 1934 886 284 1948 1950
subst 1928 886 1893 1932 1951
refl 1704
law 1953
subst 1927 284 1893 1952 1954
subst 1892 1894 1890 1925 1955
subst 1891 1704 1890 1956 1954
+ 1739 5
spec 1747 5 1748
= 1790 42
refl 1825
law 1961
subst 1960 153 1739 1755 1962
subst 1886 1958 1890 1959 1963
subst 1886 1890 1704 1957 1964
mp 1885 1889 1965
mp 1795 1884 1966
mp 1714 1789 1967
mp 1670 1708 1968
+ 264 1
= 1970 132
imp 1971 89
all 1972
imp 1973 89
= 1679 300
imp 1975 89
all 1976
imp 1977 89
imp 126 1978
imp 1974 1979
s 640
+ 1981 1
= 1982 263
imp 1983 89
all 1984
imp 1985 89
* 1981 17
+ 1987 1
* 263 5
= 1988 1989
imp 1990 89
all 1991
imp 1992 89
imp 113 1993
imp 1986 1994
all 1995
s 1860
+ 1997 1
= 1998 117
imp 1999 89
all 2000
imp 2001 89
* 1997 17
+ 2003 1
= 2004 153
imp 2005 89
all 2006
imp 2007 89
imp 113 2008
imp 2002 2009
all 2010
all 2011
spec 162 284 674
spec 2012 17 2013
spec 1996 5 2014
spec 1980 1 2015
mp 433 2016 674
mp 113 2017 674
mp 1666 1969 2018
intro 2019
intro 2020
intro 2021
gen 2022
gen 2023
gen 2024
gen 2025
mp 446 1660 2026
intro 2027
= 117 51
imp 2029 213
imp 2029 89
= 59 263
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 229 2036
imp 221 2037
all 2038
imp 2039 89
imp 398 2040
imp 2041 89
imp 2042 89
imp 221 2043
imp 2044 89
imp 2031 2045
imp 2046 89
imp 2030 2047
imp 2048 89
imp 2049 398
spec 249 17 674
spec 2050 5 2051
mp 412 2052 674
= 69 117
= 330 1
= 330 530
= 117 0
imp 2057 319
= 251 132
imp 2059 89
all 2060
imp 2061 89
+ 290 1
= 2063 263
imp 2064 89
imp 299 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2062 2070
imp 2071 89
imp 2058 2072
imp 2073 89
imp 2057 187
imp 305 89
all 2076
imp 2077 89
imp 2062 2078
imp 2079 89
imp 2075 2080
imp 2081 89
imp 2082 307
imp 2074 2083
= 132 0
imp 2085 320
= 251 263
imp 2087 89
all 2088
imp 2089 89
= 7 640
imp 2091 89
all 2092
imp 2093 89
= 1529 640
imp 2095 89
imp 2094 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2090 2101
imp 2102 89
imp 2086 2103
imp 2104 89
imp 2085 187
+ 1989 1
= 2107 640
imp 2108 89
imp 2094 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2090 2114
imp 2115 89
imp 2106 2116
imp 2117 89
imp 2118 109
imp 2105 2119
all 2120
= 331 1860
imp 2122 89
imp 329 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 325 2128
imp 2129 89
imp 321 2130
imp 2131 89
= 344 1860
imp 2133 89
imp 329 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 325 2139
imp 2140 89
imp 343 2141
imp 2142 89
imp 2143 109
imp 2132 2144
all 2145
all 2146
spec 360 117 674
spec 2147 17 2148
spec 2121 5 2149
spec 2084 1 2150
mp 342 2151 674
+ 70 0
= 2153 117
imp 2154 89
imp 325 2155
imp 2156 89
imp 2057 320
= 152 263
imp 2159 89
imp 299 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2062 2165
imp 2166 89
imp 2158 2167
imp 2168 89
imp 348 2169
imp 305 2105
all 2171
= 366 640
imp 2173 89
imp 365 2174
imp 2175 89
imp 2176 2132
all 2177
all 2178
spec 374 117 674
spec 2179 17 2180
spec 2172 1 2181
spec 2170 0 2182
imp 2029 384
= 530 132
imp 2185 89
all 2186
imp 2187 89
imp 329 2036
imp 221 2189
all 2190
imp 2191 89
imp 2188 2192
imp 2193 89
imp 2194 89
imp 596 2195
imp 2196 89
imp 2031 2197
imp 2198 89
imp 2184 2199
imp 2200 89
= 132 51
imp 2202 213
imp 2202 89
= 59 640
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 229 2209
imp 221 2210
all 2211
imp 2212 89
imp 2035 2213
imp 2214 89
imp 2215 89
imp 221 2216
imp 2217 89
imp 2204 2218
imp 2219 89
imp 2203 2220
imp 2221 89
imp 2222 255
spec 382 117 674
spec 2223 17 2224
mp 2201 2225 674
mp 325 674 2226
+ 153 0
= 2228 1
* 1 117
= 530 2230
spec 66 17 674
spec 2231 1 2232
subst 1438 70 1926 2233 1435
+ 1926 0
add0 1926
law 2236
= 2228 773
refl 2153
law 2239
subst 2238 70 1926 2233 2240
subst 2229 2235 1926 2237 2241
subst 2229 1926 70 2234 2242
subst 2229 70 117 674 2243
mp 2154 2227 2244
intro 2245
mp 2157 2183 2246
mp 355 2152 2247
refl 69
law 2249
subst 2056 5 1 2248 2250
subst 2055 70 117 674 2251
mp 2054 674 2252
intro 2253
gen 2254
mp 393 2053 2255
intro 2256
dne 2257
intro 2258
intro 2259
gen 2260
gen 2261
gen 2262
mp 429 2028 2263
intro 2264
spec 973 1 978
mp 971 2266 988
mp 242 1044 1116
intro 2268
dne 2269
mp 221 2267 2270
mp 255 674 2271
intro 2272
mp 214 674 674
intro 2274
intro 2275
mp 246 674 2276
intro 2277
dne 2278
mp 212 2279 674
refl 1
law 2281
subst 452 1 51 2280 2282
spec 379 0 674
subst 255 51 1 2283 2284
mp 255 674 2285
intro 2286
mp 215 2273 2287
intro 2288
dne 2289
intro 2290
gen 2291
gen 2292
mp 383 2265 2293
intro 2294
spec 984 1 985
mp 102 2296 953
gen 2297
mp 380 2295 2298
intro 2299
= 0 17
spec 961 17 962
= 251 164
imp 2303 89
all 2304
imp 2305 89
imp 182 255
imp 2306 2307
spec 976 189 977
spec 2308 17 2309
mp 379 2310 2297
mp 365 674 674
intro 2312
intro 2313
mp 369 674 2314
intro 2315
dne 2316
mp 365 2311 2317
mp 325 2302 2318
= 1 117
refl 17
law 2321
subst 2320 17 0 674 2322
mp 2301 2319 2323
intro 2324
dne 2325
intro 2326
mp 321 674 2327
spec 336 1 674
mp 370 2329 674
intro 2330
intro 2331
mp 339 2328 2332
intro 2333
intro 2334
gen 2335
gen 2336
gen 2337
gen 2338
mp 375 2300 2339
intro 2340
imp 319 89
mp 339 674 674
intro 2343
intro 2344
mp 341 674 2345
intro 2346
dne 2347
imp 2301 89
spec 950 17 951
mp 835 2350 869
subst 187 0 17 674 1010
mp 319 674 2352
intro 2353
mp 2349 2351 2354
mp 325 2348 2355
mp 2166 674 674
intro 2357
intro 2358
mp 2168 674 2359
intro 2360
dne 2361
= 0 117
imp 2363 89
= 2 132
imp 2365 89
all 2366
imp 2367 89
spec 950 117 951
spec 102 117 674
mp 2368 2369 2370
subst 187 0 117 674 1010
mp 2057 674 2372
intro 2373
mp 2364 2371 2374
mp 2062 2362 2375
= 117 17
imp 2377 183
= 165 263
imp 2379 89
all 2380
imp 2381 89
+ 290 5
= 2383 263
imp 2384 89
imp 2382 2385
imp 2386 89
= 285 640
imp 2388 89
all 2389
imp 2390 89
* 263 132
+ 2392 17
= 2393 640
imp 2394 89
imp 2391 2395
imp 2396 89
= 1833 640
imp 2398 89
imp 2094 2399
imp 2400 89
= 132 117
imp 2402 308
imp 2403 89
imp 2401 2404
imp 2397 2405
= 262 1860
imp 2407 89
all 2408
imp 2409 89
* 640 263
+ 2411 117
= 2412 1860
imp 2413 89
imp 2410 2414
imp 2415 89
= 7 1860
imp 2417 89
all 2418
imp 2419 89
+ 1156 1
= 2421 1860
imp 2422 89
imp 2420 2423
imp 2424 89
= 263 5
= 117 1
imp 2427 89
imp 2426 2428
imp 2429 89
imp 2425 2430
imp 2416 2431
all 2432
v n8
= 285 2434
imp 2435 89
all 2436
imp 2437 89
* 1860 640
+ 2439 17
= 2440 2434
imp 2441 89
imp 2438 2442
imp 2443 89
= 7 2434
imp 2445 89
all 2446
imp 2447 89
* 1860 5
+ 2449 1
= 2450 2434
imp 2451 89
imp 2448 2452
imp 2453 89
= 640 5
imp 2455 308
imp 2456 89
imp 2454 2457
imp 2444 2458
all 2459
all 2460
v n9
= 285 2462
imp 2463 89
all 2464
imp 2465 89
* 2434 117
+ 2467 17
= 2468 2462
imp 2469 89
imp 2466 2470
imp 2471 89
= 7 2462
imp 2473 89
all 2474
imp 2475 89
* 2434 5
+ 2477 1
= 2478 2462
imp 2479 89
imp 2476 2480
imp 2481 89
imp 2482 310
imp 2472 2483
all 2484
all 2485
all 2486
v n10
= 291 2488
imp 2489 89
imp 289 2490
imp 2491 89
= 301 2488
imp 2493 89
imp 299 2494
imp 2495 89
imp 2496 310
imp 2492 2497
all 2498
all 2499
all 2500
all 2501
spec 317 263 674
spec 2502 132 2503
spec 2487 117 2504
spec 2461 5 2505
spec 2433 17 2506
spec 2406 1 2507
mp 2387 2508 674
mp 2162 2509 674
mp 2377 674 674
intro 2511
intro 2512
mp 2378 2510 2513
intro 2514
dne 2515
intro 2516
mp 2159 674 674
intro 2518
intro 2519
mp 2161 674 2520
intro 2521
dne 2522
mp 2159 2517 2523
intro 2524
mp 299 674 674
intro 2526
intro 2527
mp 2161 674 2528
intro 2529
dne 2530
mp 299 2525 2531
intro 2532
mp 2162 2533 674
mp 2377 674 2534
intro 2535
gen 2536
mp 2164 2376 2537
intro 2538
dne 2539
intro 2540
mp 332 674 674
intro 2542
intro 2543
mp 334 674 2544
intro 2545
dne 2546
mp 332 2541 2547
intro 2548
mp 329 674 674
intro 2550
intro 2551
mp 334 674 2552
intro 2553
dne 2554
mp 329 2549 2555
intro 2556
mp 335 2557 674
mp 37 674 2558
intro 2559
gen 2560
mp 337 2356 2561
intro 2562
dne 2563
mp 109 674 2564
intro 2565
mp 343 674 674
intro 2567
intro 2568
mp 354 674 2569
intro 2570
dne 2571
mp 319 2572 674
subst 452 1 0 2573 2282
mp 321 674 674
intro 2575
intro 2576
mp 341 674 2577
intro 2578
dne 2579
mp 319 2580 674
subst 307 0 1 2574 2581
mp 109 674 2582
intro 2583
mp 2342 2566 2584
intro 2585
dne 2586
intro 2587
intro 2588
gen 2589
gen 2590
gen 2591
gen 2592
mp 361 2341 2593
intro 2594
= 263 189
imp 2596 89
all 2597
spec 256 132 674
= 251 284
imp 2600 89
all 2601
imp 2602 89
= 251 261
imp 2604 89
all 2605
imp 2606 89
= 262 5
imp 2608 89
all 2609
imp 2610 89
imp 2611 255
imp 2607 2612
spec 976 164 977
spec 2613 132 2614
spec 984 17 985
mp 835 2616 869
mp 2603 2615 2617
mp 289 674 674
intro 2619
intro 2620
mp 294 674 2621
intro 2622
dne 2623
mp 289 2618 2624
mp 2090 2599 2625
= 132 17
imp 306 89
imp 2627 2628
imp 2629 89
= 262 6
imp 2631 89
all 2632
imp 2633 89
* 189 132
+ 2635 117
= 2636 640
imp 2637 89
imp 2634 2638
imp 2639 89
* 189 17
+ 2641 5
= 2642 640
imp 2643 89
imp 169 2644
imp 2645 89
= 118 263
imp 2647 89
all 2648
imp 2649 89
+ 640 1
= 2651 5
imp 2652 89
all 2653
imp 2654 89
= 8 640
imp 2656 89
all 2657
imp 2658 89
= 263 1
imp 2659 2660
imp 2655 2661
spec 210 132 674
spec 2662 17 2663
= 285 164
imp 2665 89
all 2666
imp 2667 89
* 6 117
+ 2669 17
= 2670 1860
+ 58 132
= 2672 1860
= 8 132
imp 2674 89
all 2675
imp 2676 89
imp 2673 2677
imp 2671 2678
imp 2668 2679
= 262 284
imp 2681 89
all 2682
imp 2683 89
* 164 5
+ 2685 117
= 2686 2434
* 164 1
+ 2688 263
= 2689 2434
imp 2690 200
imp 2687 2691
imp 2684 2692
all 2693
= 1970 261
imp 2695 89
all 2696
imp 2697 89
+ 1704 132
= 2699 2462
* 284 1
+ 2701 17
= 2702 2462
imp 2703 200
imp 2700 2704
imp 2698 2705
all 2706
all 2707
= 270 2488
= 273 2488
imp 2710 200
imp 2709 2711
imp 268 2712
all 2713
all 2714
all 2715
v n11
= 270 2717
= 273 2717
imp 2719 200
imp 2718 2720
imp 268 2721
all 2722
all 2723
all 2724
all 2725
spec 282 640 674
spec 2726 1 2727
spec 2716 5 2728
spec 2708 117 2729
spec 2694 17 2730
spec 2680 132 2731
mp 169 2732 674
mp 2643 2733 674
mp 2637 2734 674
mp 1528 2664 2735
= 1970 164
imp 2737 89
all 2738
imp 2739 89
* 6 263
+ 2741 132
= 2742 1860
+ 58 17
= 2744 1860
imp 2745 2659
imp 2743 2746
imp 2740 2747
= 1982 284
imp 2749 89
all 2750
imp 2751 89
+ 2685 263
= 2753 2434
+ 2688 117
= 2755 2434
imp 2756 200
imp 2754 2757
imp 2752 2758
all 2759
= 1998 261
imp 2761 89
all 2762
imp 2763 89
+ 1704 640
= 2765 2462
imp 2766 2704
imp 2764 2767
all 2768
all 2769
spec 2716 117 2728
spec 2770 5 2771
spec 2760 132 2772
spec 2748 17 2773
mp 2634 2774 674
mp 2637 2775 674
mp 2643 2776 674
mp 2650 2736 2777
mp 2627 674 2778
+ 2635 5
= 2636 2780
= 1929 42
imp 2782 2627
+ 1 263
= 2784 13
imp 2785 2426
all 2786
spec 46 117 674
spec 2787 5 2788
spec 2783 2635 2789
= 2742 1
= 1860 1
= 2670 2744
= 1 263
refl 132
law 2795
subst 2794 132 17 2778 2796
refl 2642
law 2798
subst 2793 17 132 2797 2799
= 1 2670
subst 2801 2642 640 674 2799
subst 2792 2642 2780 2800 2802
subst 2791 640 2780 2803 674
mp 2781 2790 2804
mp 306 2779 2805
intro 2806
intro 2807
mp 2643 674 674
intro 2809
intro 2810
mp 2645 674 2811
intro 2812
dne 2813
mp 2643 2808 2814
intro 2815
mp 169 674 674
intro 2817
intro 2818
mp 2645 674 2819
intro 2820
dne 2821
mp 169 2816 2822
intro 2823
+ 2230 17
= 2825 1860
imp 2826 89
imp 1630 2827
imp 2828 89
subst 2829 263 189 674 674
mp 2646 2824 2830
intro 2831
mp 2637 674 674
intro 2833
intro 2834
mp 2639 674 2835
intro 2836
dne 2837
mp 2637 2832 2838
intro 2839
mp 2634 674 674
intro 2841
intro 2842
mp 2639 674 2843
intro 2844
dne 2845
mp 2634 2840 2846
intro 2847
= 1970 5
imp 2849 89
all 2850
imp 2851 89
* 1 263
+ 2853 132
= 2854 1860
imp 2855 89
imp 2852 2856
imp 2857 89
subst 2858 263 189 674 674
mp 2640 2848 2859
mp 2630 674 2860
intro 2861
gen 2862
mp 2598 2626 2863
intro 2864
dne 2865
intro 2866
intro 2867
gen 2868
gen 2869
gen 2870
gen 2871
gen 2872
gen 2873
mp 318 2595 2874
intro 2875
* 264 17
+ 2877 132
s 2878
+ 2879 1
= 2880 2878
imp 2881 89
all 2882
imp 2883 89
spec 177 270 674
* 264 5
+ 2886 117
+ 2887 1
= 2888 2878
imp 2889 89
all 2890
imp 2891 89
= 2880 2887
imp 2893 89
all 2894
imp 2895 89
* 1981 117
+ 2897 263
s 2898
+ 2899 1
+ 1987 132
= 2900 2901
imp 2902 89
all 2903
imp 2904 89
+ 2901 1
= 2906 5
imp 2907 89
all 2908
imp 2909 89
= 2900 5
imp 2911 89
all 2912
imp 2913 89
imp 2910 2914
imp 2905 2915
* 1997 132
+ 2917 640
s 2918
+ 2919 1
= 2920 17
imp 2921 89
all 2922
imp 2923 89
= 2920 5
imp 2925 89
all 2926
imp 2927 89
imp 113 2928
imp 2924 2929
all 2930
s 270
spec 130 2932 674
spec 2931 273 2933
spec 2916 270 2934
+ 2877 264
+ 2936 1
= 2937 2887
imp 2938 89
all 2939
imp 2940 89
= 2880 2936
imp 2942 89
all 2943
imp 2944 89
+ 2897 1981
= 2900 2946
imp 2947 89
all 2948
imp 2949 89
+ 2946 1
= 2951 5
imp 2952 89
all 2953
imp 2954 89
imp 2955 2914
imp 2950 2956
+ 269 261
spec 2931 2958 2933
spec 2957 273 2959
+ 2877 261
+ 2961 1
= 2962 2936
imp 2963 89
all 2964
imp 2965 89
= 2880 2961
imp 2967 89
all 2968
imp 2969 89
+ 2897 264
= 2900 2971
imp 2972 89
all 2973
imp 2974 89
+ 2971 1
= 2976 5
imp 2977 89
all 2978
imp 2979 89
imp 2980 2914
imp 2975 2981
+ 269 284
spec 2931 2983 2933
spec 2982 2958 2984
= 2932 2983
= 2879 1
imp 2987 2914
spec 115 2932 674
spec 2988 2983 2989
= 1 2961
addS 269 117
law 2992
refl 2983
law 2994
subst 2991 2983 2932 2993 2995
mp 2986 2990 2996
mp 2970 2985 2997
+ 2877 1
= 2999 2877
imp 3000 89
all 3001
imp 3002 89
+ 2897 1
= 3004 2897
imp 3005 89
all 3006
imp 3007 89
+ 2897 5
= 2976 3009
imp 3010 89
all 3011
imp 3012 89
imp 2852 3013
imp 3008 3014
+ 2917 1
= 3016 2917
imp 3017 89
all 3018
imp 3019 89
+ 2917 17
+ 3021 1
+ 2917 5
= 3022 3023
imp 3024 89
all 3025
imp 3026 89
imp 113 3027
imp 3020 3028
all 3029
s 2434
* 3031 263
+ 3032 1
= 3033 117
imp 3034 89
all 3035
imp 3036 89
+ 3032 17
+ 3038 1
= 3039 140
imp 3040 89
all 3041
imp 3042 89
imp 113 3043
imp 3037 3044
all 3045
all 3046
spec 149 269 674
spec 3047 269 3048
spec 3030 284 3049
spec 3015 261 3050
spec 97 269 674
mp 3003 3051 3052
mp 268 3053 674
mp 2966 2998 3054
mp 2945 2960 3055
+ 2886 1
= 3057 2887
imp 3058 89
all 3059
imp 3060 89
= 2937 2886
imp 3062 89
all 3063
imp 3064 89
= 2951 1987
imp 3066 89
all 3067
imp 3068 89
= 1988 5
imp 3070 89
all 3071
imp 3072 89
imp 3073 2955
imp 3069 3074
+ 2917 1997
+ 3076 1
= 3077 17
imp 3078 89
all 3079
imp 3080 89
= 3077 5
imp 3082 89
all 3083
imp 3084 89
imp 113 3085
imp 3081 3086
all 3087
spec 130 2958 674
spec 3088 272 3089
spec 3075 273 3090
* 264 164
+ 3092 1
= 3093 2886
imp 3094 89
all 3095
imp 3096 89
= 2937 3092
imp 3098 89
all 3099
imp 3100 89
* 1981 284
= 2951 3102
imp 3103 89
all 3104
imp 3105 89
+ 3102 1
= 3107 5
imp 3108 89
all 3109
imp 3110 89
imp 3111 2955
imp 3106 3112
* 261 6
spec 3088 3114 3089
spec 3113 272 3115
= 2958 3114
= 2936 1
imp 3118 2955
spec 115 2958 674
spec 3119 3114 3120
= 1 3092
mulS 261 5
law 3123
refl 3114
law 3125
subst 3122 3114 2958 3124 3126
mp 3117 3121 3127
mp 3101 3116 3128
= 1970 264
imp 3130 89
all 3131
imp 3132 89
= 1982 1981
imp 3134 89
all 3135
imp 3136 89
* 1981 5
= 3107 3138
imp 3139 89
all 3140
imp 3141 89
imp 1630 3142
imp 3137 3143
= 1998 1997
imp 3145 89
all 3146
imp 3147 89
* 1997 5
= 2004 3149
imp 3150 89
all 3151
imp 3152 89
imp 113 3153
imp 3148 3154
all 3155
+ 3031 1
= 3157 117
imp 3158 89
all 3159
imp 3160 89
* 3031 17
+ 3162 1
= 3163 153
imp 3164 89
all 3165
imp 3166 89
imp 113 3167
imp 3161 3168
all 3169
all 3170
spec 162 261 674
spec 3171 261 3172
spec 3156 6 3173
spec 3144 1 3174
spec 97 261 674
mp 3133 3175 3176
mp 182 3177 674
mp 3097 3129 3178
mp 3065 3091 3179
= 273 273
spec 3059 17 674
refl 273
law 3183
mp 3181 3182 3184
intro 3185
mp 3061 3180 3186
mp 2941 3056 3187
mp 2896 2935 3188
= 273 270
= 2887 1
imp 3191 2910
spec 115 273 674
spec 3192 270 3193
= 1 2878
refl 270
law 3196
subst 3195 270 263 674 3197
subst 3191 263 270 3198 674
mp 3190 3194 3199
mp 2892 3189 3200
mp 2884 2885 3201
intro 3202
imp 200 89
spec 259 1 674
spec 258 5 3205
mp 3204 3206 674
mp 182 3203 3207
intro 3208
dne 3209
intro 3210
intro 3211
intro 3212
gen 3213
gen 3214
gen 3215
gen 3216
gen 3217
gen 3218
mp 283 2876 3219
intro 3220
imp 126 89
= 8 117
imp 3223 89
all 3224
imp 3225 89
imp 3222 3226
spec 202 5 674
spec 3227 1 3228
mp 196 3229 674
mp 200 1319 3230
spec 1490 1 1491
subst 452 1 5 674 2282
mp 109 3232 3233
mp 113 674 3234
intro 3235
mp 470 3231 3236
intro 3237
gen 3238
gen 3239
mp 260 3221 3240
intro 3241
spec 194 1 674
spec 961 1 962
mp 255 3244 674
subst 452 1 0 674 2282
mp 947 3245 3246
intro 3247
mp 188 3243 3248
intro 3249
gen 3250
mp 257 3242 3251
intro 3252
mp 242 1044 1109
intro 3254
dne 3255
mp 239 3256 1101
intro 3257
dne 3258
mp 225 674 3259
intro 3260
spec 92 5 674
subst 233 51 1 2283 3262
mp 225 674 3263
intro 3264
mp 215 3261 3265
intro 3266
dne 3267
intro 3268
gen 3269
gen 3270
mp 250 3253 3271
intro 3272
= 165 17
imp 3274 89
all 3275
imp 3276 89
spec 177 5 674
= 285 17
imp 3279 89
all 3280
imp 3281 89
imp 113 1630
imp 3282 3283
= 262 17
imp 3285 89
all 3286
imp 3287 89
imp 113 2611
imp 3288 3289
all 3290
spec 130 6 674
spec 3291 1 3292
spec 3284 5 3293
imp 308 1630
imp 126 3295
spec 206 5 674
spec 3296 1 3297
mp 113 3298 674
mp 183 3299 674
mp 182 3294 3300
mp 200 3301 674
mp 3277 3278 3302
intro 3303
dne 3304
intro 3305
intro 3306
gen 3307
gen 3308
mp 211 3273 3309
intro 3310
mp 188 3243 674
spec 431 1 674
+ 261 5
= 3314 1
= 1 138
refl 140
law 3317
subst 3316 140 17 674 3318
subst 2320 17 140 3319 2322
= 3314 133
subst 713 5 189 674 1302
+ 51 889
+ 117 189
+ 132 6
= 1 3325
= 3325 1
+ 132 917
= 3328 1
+ 132 5
+ 51 3330
= 3331 251
spec 1930 1 1931
refl 897
law 3334
subst 3332 118 889 3333 3335
+ 132 251
+ 51 133
= 3337 3338
+ 263 8
+ 5 1396
= 3340 3341
all 3342
spec 34 117 674
spec 3343 51 3344
spec 3339 1 3345
subst 3329 897 3323 3336 3346
= 3325 133
= 6 1
spec 15 1 674
spec 14 51 3350
+ 5 51
= 1 3352
= 3352 1
s 773
+ 5 0
s 3356
= 3357 189
add0 1
law 3359
refl 3355
law 3361
subst 3358 773 1 3360 3362
addS 1 0
law 3364
subst 3354 3355 189 3363 3365
refl 1750
law 3367
subst 3353 1750 189 3366 3368
subst 3349 1750 251 3351 3369
refl 3324
law 3371
subst 3348 189 251 3370 3372
subst 3327 896 3323 3347 3373
subst 3326 3324 3323 3374 3372
+ 1893 1
+ 1895 5
= 3377 1
+ 1895 1
= 3379 3338
spec 921 117 922
spec 3380 1 3381
subst 3378 897 3323 3336 3382
= 3314 13
refl 285
law 3385
subst 3384 284 1893 1952 3386
subst 3315 3376 3323 3383 3387
subst 3315 3323 3324 3375 3388
subst 3321 189 5 3322 3389
subst 3315 140 17 3320 3390
mp 3279 3313 3391
intro 3392
mp 433 674 3393
intro 3394
gen 3395
mp 192 3312 3396
intro 3397
dne 3398
mp 3282 674 3399
intro 3400
= 117 118
= 1 1936
+ 17 0
add0 17
law 3405
refl 3404
law 3407
subst 3403 3404 17 3406 3408
subst 3402 0 1 3246 3409
subst 2427 25 5 674 3410
mp 37 674 3411
intro 3412
dne 3413
mp 3282 674 3414
intro 3415
mp 188 3401 3416
intro 3417
dne 3418
mp 3282 674 3419
intro 3420
gen 3421
mp 112 674 3422
intro 3423
dne 3424
intro 3425
intro 3426
gen 3427
gen 3428
mp 207 3311 3429
intro 3430
imp 182 89
= 8 164
imp 3433 89
all 3434
imp 3435 89
imp 3432 3436
all 3437
imp 202 3438
all 3439
imp 102 89
= 8 0
imp 3442 89
all 3443
imp 3444 89
imp 3441 3445
all 3446
ind 202
mp 102 674 953
intro 3449
dne 3450
intro 3451
gen 3452
mp 3447 3448 3453
= 25 284
imp 3455 89
all 3456
imp 3457 89
= 8 261
imp 3459 89
all 3460
imp 3461 89
spec 171 1 674
spec 170 17 3463
imp 1393 89
imp 3465 2677
spec 3466 1 674
imp 1393 2634
spec 171 17 674
spec 3468 1 3469
mp 126 3470 674
subst 2611 189 5 3322 3471
mp 3282 674 3472
intro 3473
mp 3222 3467 3474
mp 3226 3464 3475
subst 3462 189 5 3322 3476
mp 3458 674 3477
intro 3478
gen 3479
mp 192 3312 3480
intro 3481
dne 3482
mp 3436 674 3483
intro 3484
= 8 284
imp 3486 89
all 3487
imp 3488 89
spec 102 6 674
subst 3489 0 1 3246 3490
mp 3436 674 3491
intro 3492
mp 188 3485 3493
intro 3494
dne 3495
intro 3496
gen 3497
intro 3498
gen 3499
mp 3440 3454 3500
mp 203 3431 3501
intro 3502
= 189 0
imp 3504 89
= 6 189
imp 3506 89
all 3507
imp 3508 89
imp 3505 3509
imp 194 3510
all 3511
= 0 0
imp 3513 89
= 0 189
imp 3515 89
all 3516
imp 3517 89
imp 3514 3518
ind 194
mp 3513 674 1010
intro 3521
dne 3522
intro 3523
mp 3519 3520 3524
= 189 189
spec 3507 1 674
refl 189
law 3528
mp 3526 3527 3529
intro 3530
intro 3531
intro 3532
gen 3533
mp 3512 3525 3534
mp 195 3503 3535
intro 3536
mp 182 3294 674
spec 115 1 674
spec 114 5 3539
subst 713 5 1 674 1302
mp 452 3540 3541
mp 200 3538 3542
mp 3277 3278 3543
intro 3544
intro 3545
gen 3546
gen 3547
mp 186 3537 3548
intro 3549
nz 1
law 3551
+ 5 189
= 3553 3356
+ 1 6
= 3555 773
= 6 0
imp 3556 3557
+ 1 164
= 3559 13
= 164 5
imp 3560 3561
all 3562
spec 46 189 674
spec 3563 0 3564
spec 3558 5 3565
+ 17 6
= 3567 1
+ 164 5
= 3569 1
= 1 3404
add0 5
law 3572
refl 3356
law 3574
subst 3571 3356 5 3573 3575
subst 3570 5 3356 3576 674
+ 51 13
= 1 3569
+ 877 5
= 3580 1
+ 51 18
= 3582 251
= 25 42
spec 15 5 674
spec 3584 1 3585
refl 919
law 3587
subst 3583 8 13 3586 3588
+ 877 1
+ 51 25
= 3590 3591
spec 921 5 922
spec 3592 1 3593
subst 3581 919 3578 3589 3594
= 3569 13
= 164 1
spec 3584 51 3585
= 1 884
= 884 1
s 3404
= 3601 189
refl 3357
law 3603
subst 3602 3356 5 3573 3604
addS 5 0
law 3606
subst 3600 3357 6 3605 3607
refl 3352
law 3609
subst 3599 3352 6 3608 3610
subst 3597 3352 917 3598 3611
refl 7
law 3613
subst 3596 6 917 3612 3614
subst 3570 918 3578 3595 3615
subst 3579 7 3578 3616 3614
+ 5 251
+ 17 917
= 3619 1
+ 17 251
= 3621 3591
+ 117 8
+ 5 118
= 3623 3624
all 3625
spec 34 5 674
spec 3626 51 3627
spec 3622 1 3628
subst 3620 919 3578 3589 3629
= 3567 25
refl 3553
law 3632
subst 3631 189 251 3370 3633
subst 3568 3618 3578 3630 3634
subst 3568 3578 7 3617 3635
subst 3568 7 3356 3577 3636
mp 3554 3566 3637
mp 3504 3552 3638
mp 89 674 3639
intro 3640
gen 3641
mp 175 674 3642
intro 3643
dne 3644
intro 3645
gen 3646
mp 178 3550 3647
intro 3648
spec 2666 1 674
+ 284 5
= 3651 189
= 1 140
refl 25
law 3654
subst 3653 25 5 674 3655
subst 713 5 25 3656 1302
= 3651 1
+ 51 42
s 25
s 140
= 1 3661
= 3661 1
+ 42 51
+ 5 117
+ 3665 51
= 3666 1
+ 1 877
= 3618 919
spec 34 1 674
spec 33 51 3670
spec 3669 17 3671
+ 1 884
+ 5 886
= 3674 8
refl 3673
law 3676
subst 3675 884 877 892 3677
+ 3665 1
= 3679 3624
spec 23 1 674
spec 22 17 3681
spec 3680 51 3682
subst 3667 3673 3668 3678 3683
subst 3667 3668 3659 3672 3684
s 42
= 1 3666
+ 42 0
s 3688
+ 3665 0
s 3690
= 3691 189
add0 42
law 3693
refl 3689
law 3695
subst 3692 3688 42 3694 3696
addS 42 0
law 3698
subst 3667 3689 3686 3697 3699
refl 3664
law 3701
subst 3687 3664 3686 3700 3702
= 3661 189
spec 890 1 891
refl 3660
law 3706
subst 3704 25 42 3705 3707
subst 3663 3686 3664 3703 3708
subst 3663 3664 3659 3685 3709
subst 3662 3660 3659 3710 3707
+ 1893 5
= 3712 1
+ 51 140
= 3714 251
refl 3591
law 3716
subst 3715 25 42 3705 3717
= 3376 897
spec 921 17 922
spec 3719 1 3720
subst 3713 3591 3659 3718 3721
= 3651 13
= 284 1
= 1 886
= 886 1
= 1937 189
refl 3601
law 3728
subst 3727 3404 17 3406 3729
addS 17 0
law 3731
subst 3726 3601 164 3730 3732
refl 884
law 3734
subst 3725 884 164 3733 3735
subst 3724 884 877 892 3736
refl 165
law 3738
subst 3723 164 877 3737 3739
subst 3658 3590 3659 3722 3740
subst 3658 3659 3660 3711 3741
subst 3652 25 5 3657 3742
mp 166 3650 3743
intro 3744
mp 2668 674 3745
intro 3746
gen 3747
mp 112 674 3748
intro 3749
dne 3750
intro 3751
gen 3752
gen 3753
mp 172 3649 3754
intro 3755
= 1833 151
imp 3757 89
all 3758
imp 3759 89
= 1845 1671
imp 3761 89
all 3762
imp 3763 89
+ 1739 1128
+ 1671 3765
= 3766 151
spec 3762 3765 674
+ 1744 64
+ 1690 3769
= 3770 2230
+ 263 5
+ 640 17
= 1 3773
refl 3772
law 3775
subst 3774 3772 132 674 3776
subst 2794 132 3772 3777 2796
* 3773 5
+ 1744 3779
+ 1690 3780
* 3773 1
= 3781 3782
= 1 3330
refl 118
law 3785
subst 3784 118 17 674 3786
subst 2320 17 118 3787 2322
= 3781 1
* 117 263
+ 1739 3790
+ 2853 3791
+ 64 3792
* 3772 118
* 3773 3330
= 1 3795
= 3795 1
+ 5 263
* 3798 889
+ 17 640
+ 5 132
* 3800 3801
= 3802 1
+ 64 1739
+ 2853 3790
+ 3804 3805
* 5 17
+ 3807 1744
* 5 640
* 132 640
+ 3809 3810
+ 3808 3811
= 3812 1
+ 1739 3805
+ 64 3814
+ 1744 3811
+ 3807 3816
+ 3807 1
= 3817 3818
+ 3809 1
+ 1744 3820
+ 3809 1745
= 3821 3822
+ 3790 8
+ 3790 1
+ 5 3825
= 3824 3826
all 3827
spec 34 1739 674
spec 3828 2853 3829
spec 3823 3790 3830
refl 3815
law 3832
subst 3819 3814 3792 3831 3833
+ 3808 1
+ 3807 1745
= 3835 3836
* 17 117
+ 3838 5
+ 3839 1
+ 3838 8
= 3840 3841
all 3842
spec 23 64 674
spec 3843 1739 3844
spec 3837 3805 3845
subst 3813 3815 3793 3834 3846
* 5 889
* 263 889
+ 3848 3849
* 17 3801
* 640 3801
+ 3851 3852
= 3853 1
+ 3804 3849
+ 3808 3852
= 3856 3835
= 3852 1
+ 1133 1671
+ 1156 1690
= 3860 1
+ 2853 1671
+ 3809 1690
= 3863 3820
* 640 1
* 1 640
= 3865 3866
spec 66 263 674
spec 3867 117 3868
refl 3862
law 3870
subst 3864 1671 3790 3869 3871
+ 1 1690
= 3860 3873
spec 3867 1 3868
refl 3859
law 3876
subst 3874 1133 2853 3875 3877
subst 3861 3862 3805 3872 3878
* 640 8
+ 1156 3865
= 3880 3881
* 1860 8
* 1860 1
+ 2449 3884
= 3883 3885
all 3886
spec 74 263 674
spec 3887 1 3888
spec 3882 117 3889
subst 3858 3859 3805 3879 3890
refl 3855
law 3892
subst 3857 3849 3805 3891 3893
+ 1 3852
= 3853 3895
= 3851 1
+ 59 1739
+ 69 1744
= 3899 1746
= 70 1926
spec 66 5 674
spec 3901 1 3902
refl 3898
law 3904
subst 3900 59 64 3903 3905
* 117 8
+ 153 530
= 3907 3908
all 3909
spec 74 5 674
spec 3910 1 3911
spec 72 117 3912
subst 3897 3898 3804 3906 3913
refl 3850
law 3915
subst 3896 3848 3804 3914 3916
subst 3854 3855 3806 3894 3917
* 3800 1
+ 70 3865
= 3919 3920
* 140 1
+ 530 59
= 3922 3923
all 3924
spec 80 5 674
spec 3925 263 3926
spec 3921 889 3927
subst 3803 3850 3806 3918 3928
subst 3803 3806 3793 3847 3929
* 3798 118
* 3800 3330
= 3932 3919
refl 3931
law 3934
subst 3933 118 889 3333 3935
* 1 3330
= 3795 3937
+ 1 640
= 2651 3939
spec 15 263 674
spec 3940 5 3941
refl 3794
law 3943
subst 3938 3772 3798 3942 3944
subst 3797 3931 3799 3936 3945
subst 3797 3799 3793 3930 3946
subst 3796 3794 3793 3947 3944
+ 2853 1739
+ 64 3949
+ 3790 3950
+ 3809 1744
+ 3807 3952
+ 3810 3953
= 3954 1
+ 3790 3949
+ 64 3956
+ 3810 3952
+ 3807 3958
= 3959 3818
= 3958 1
+ 3790 1739
+ 2853 3962
+ 3810 1744
+ 3809 3964
= 3965 3820
+ 3810 1
+ 1 3810
= 3967 3968
spec 15 3790 674
spec 3969 1739 3970
refl 3963
law 3972
subst 3966 3962 3791 3971 3973
+ 3810 3820
+ 3809 3967
= 3975 3976
* 263 1860
+ 3978 8
+ 3978 1
+ 5 3980
= 3979 3981
all 3982
spec 34 3790 674
spec 3983 2853 3984
spec 3977 1739 3985
subst 3961 3963 3792 3974 3986
refl 3957
law 3988
subst 3960 3956 3792 3987 3989
+ 3810 3818
+ 3807 3967
= 3991 3992
spec 3983 64 3984
spec 3993 3949 3994
subst 3955 3957 3793 3990 3995
* 3772 1
+ 1739 3997
+ 3790 3998
+ 3810 3780
= 4000 3967
= 3780 1
+ 64 2853
+ 1739 4003
+ 3807 3809
+ 1744 4005
= 4006 1
+ 1739 2853
+ 64 4008
+ 1744 3809
+ 3807 4010
= 4011 3818
spec 1747 2853 1748
refl 4009
law 4014
subst 4012 4008 3949 4013 4015
+ 1744 3818
= 4017 3836
spec 3828 64 3829
spec 4018 2853 4019
subst 4007 4009 3950 4016 4020
= 3780 1745
= 3779 1
* 3798 1
* 3800 5
= 4025 1
+ 59 1133
+ 69 1156
= 4028 1
+ 64 1133
+ 3807 1156
= 4031 3818
refl 4030
law 4033
subst 4032 1133 2853 3875 4034
+ 1 1156
= 4028 4036
refl 4027
law 4038
subst 4037 59 64 3903 4039
subst 4029 4030 4003 4035 4040
spec 3921 1 3927
subst 4026 4027 4003 4041 4042
= 3779 64
refl 3997
law 4045
subst 4044 3772 3798 3942 4046
subst 4023 4024 4003 4043 4047
refl 3998
law 4049
subst 4022 3997 4003 4048 4050
subst 4002 4004 3950 4021 4051
refl 3999
law 4053
subst 4001 3998 3950 4052 4054
+ 1 3780
= 3781 4056
+ 1671 3998
refl 4058
law 4059
subst 4057 1671 3790 3869 4060
subst 3789 3999 3951 4055 4061
subst 3789 3951 3793 3996 4062
subst 3789 3793 3794 3948 4063
subst 3783 118 17 3788 4064
subst 3771 3772 132 3778 4065
mp 3767 3768 4066
intro 4067
mp 3764 674 4068
intro 4069
gen 4070
mp 121 674 4071
intro 4072
dne 4073
mp 3760 674 4074
intro 4075
gen 4076
mp 136 674 4077
intro 4078
dne 4079
intro 4080
intro 4081
gen 4082
gen 4083
gen 4084
gen 4085
mp 163 3756 4086
intro 4087
+ 263 117
+ 4089 1
= 4090 138
imp 4091 89
all 4092
imp 4093 89
+ 640 132
+ 4095 1
= 4096 4089
imp 4097 89
all 4098
imp 4099 89
+ 4089 8
= 4101 138
spec 4098 8 674
+ 4095 18
= 4104 889
+ 3773 1
= 4104 4106
= 4104 1
+ 117 263
+ 5 4109
+ 1 4110
+ 3772 118
+ 3773 3330
= 1 4113
= 4113 1
+ 3798 889
+ 3800 3801
= 4117 1
+ 1 4109
+ 5 4119
spec 3626 1 3627
spec 32 4109 4121
+ 263 889
+ 5 4123
+ 640 3801
+ 17 4125
= 4126 25
= 4125 1
+ 1 4089
+ 5 4095
= 4130 8
spec 3940 117 3941
refl 4129
law 4133
subst 4131 4089 4109 4132 4134
+ 640 8
+ 5 2651
= 4136 4137
+ 1860 8
+ 1860 1
+ 5 4140
= 4139 4141
all 4142
spec 34 263 674
spec 4143 1 4144
spec 4138 117 4145
subst 4128 4129 4119 4135 4146
refl 4124
law 4148
subst 4127 4123 4119 4147 4149
+ 3800 1
+ 17 2651
= 4151 4152
+ 140 1
= 4154 3623
all 4155
spec 23 5 674
spec 4156 263 4157
spec 4153 889 4158
subst 4118 4124 4120 4150 4159
subst 4118 4120 4111 4122 4160
+ 3798 118
+ 3800 3330
= 4163 4151
refl 4162
law 4165
subst 4164 118 889 3333 4166
+ 1 3330
= 4113 4168
refl 4112
law 4170
subst 4169 3772 3798 3942 4171
subst 4115 4162 4116 4167 4172
subst 4115 4116 4111 4161 4173
subst 4114 4112 4111 4174 4171
+ 4109 13
+ 132 640
+ 5 17
+ 4177 4178
= 4179 1
+ 1 3798
+ 117 4181
+ 5 3800
+ 132 4183
= 4184 1
+ 117 3798
+ 1 4186
+ 132 3800
+ 5 4188
= 4189 8
+ 132 25
+ 17 133
= 4191 4192
spec 3343 5 3344
spec 4193 263 4194
refl 4187
law 4196
subst 4190 4186 4110 4195 4197
spec 3343 1 3344
spec 901 3798 4199
subst 4185 4187 4111 4198 4200
+ 263 13
+ 117 4202
+ 640 4178
+ 132 4204
= 4205 133
= 4204 1
+ 1 3772
+ 5 3773
= 4209 8
refl 4208
law 4211
subst 4210 3772 3798 3942 4212
spec 4138 5 4145
subst 4207 4208 4181 4213 4214
refl 4203
law 4216
subst 4206 4202 4181 4215 4217
+ 4177 1
+ 132 2651
= 4219 4220
+ 3772 1
= 4222 3340
all 4223
spec 23 117 674
spec 4224 263 4225
spec 4221 13 4226
subst 4180 4203 4182 4218 4227
subst 4180 4182 4111 4201 4228
+ 4109 8
+ 4177 18
= 4231 4219
refl 4230
law 4233
subst 4232 8 13 3586 4234
+ 1 18
= 4104 4236
refl 4101
law 4238
subst 4237 4089 4109 4132 4239
subst 4108 4230 4176 4235 4240
subst 4108 4176 4111 4229 4241
subst 4108 4111 4112 4175 4242
subst 4107 118 17 3788 4243
subst 4105 3772 132 3778 4244
mp 4102 4103 4245
intro 4246
mp 4100 674 4247
intro 4248
gen 4249
mp 121 674 4250
intro 4251
dne 4252
mp 4094 674 4253
intro 4254
gen 4255
mp 136 674 4256
intro 4257
dne 4258
intro 4259
intro 4260
gen 4261
gen 4262
gen 4263
gen 4264
mp 150 4088 4265
intro 4266
= 899 17
spec 1526 8 674
+ 263 18
= 4270 1
= 4270 13
= 1 132
+ 263 17
= 1 4274
refl 3330
law 4276
subst 4275 3330 117 674 4277
refl 117
law 4279
subst 4273 117 3330 4278 4280
+ 1 3801
+ 3330 1
+ 4274 5
= 1 4284
= 4284 1
+ 3801 1
+ 17 263
+ 4288 5
= 4289 1
+ 5 1929
spec 32 132 4121
+ 17 3772
= 4293 25
= 1396 2784
spec 15 132 674
spec 4295 1 4296
refl 900
law 4298
subst 4294 133 1929 4297 4299
+ 4288 1
+ 17 1396
= 4301 4302
spec 4156 132 4157
spec 4303 1 4304
subst 4290 900 4291 4300 4305
subst 4290 4291 4282 4292 4306
= 4284 13
spec 4295 5 4296
refl 4283
law 4310
subst 4308 3330 3801 4309 4311
subst 4286 4287 4282 4307 4312
subst 4285 4283 4282 4313 4311
+ 132 13
+ 263 4178
= 4316 1
+ 5 4274
= 4318 8
refl 4168
law 4320
subst 4319 3330 3801 4309 4321
all 4138
spec 34 132 674
spec 4323 1 4324
spec 3342 5 4325
subst 4317 4168 4282 4322 4326
= 4270 1396
refl 899
law 4329
subst 4328 8 13 3586 4330
subst 4271 4315 4282 4327 4331
subst 4271 4282 4283 4314 4332
subst 4272 3330 117 4281 4333
subst 4271 118 17 3788 4334
mp 4268 4269 4335
intro 4336
mp 1528 674 4337
intro 4338
gen 4339
mp 121 674 4340
intro 4341
dne 4342
mp 1481 674 4343
intro 4344
gen 4345
mp 121 674 4346
intro 4347
dne 4348
intro 4349
intro 4350
gen 4351
gen 4352
gen 4353
mp 131 4267 4354
intro 4355
= 3356 1
spec 111 0 674
= 3404 1
subst 4359 5 1 674 3573
mp 4357 4358 4360
intro 4361
intro 4362
gen 4363
gen 4364
mp 116 4356 4365
intro 4366
= 1750 189
spec 105 51 674
= 1 6
subst 4370 189 251 3370 3529
subst 3354 251 189 4371 3351
mp 4368 4369 4372
intro 4373
gen 4374
mp 108 4367 4375
intro 4376
spec 100 1 674
spec 3 1 674
mp 3 4378 4379
intro 4380
gen 4381
mp 103 4377 4382
intro 4383
= 773 1
spec 95 0 674
mp 4385 4386 3360
intro 4387
gen 4388
mp 98 4384 4389
intro 4390
spec 90 1 674
mp 56 4392 684
intro 4393
gen 4394
mp 93 4391 4395
intro 4396
* 69 189
* 5 189
* 17 4399
= 4398 4400
imp 84 4401
all 4402
* 59 0
* 1 0
* 5 4405
= 4404 4406
ind 84
* 69 0
= 4409 1
= 1430 70
= 1 996
mul0 1
law 4413
refl 4405
law 4415
subst 4412 4405 0 4414 4416
refl 996
law 4418
subst 4411 0 4405 4417 4419
= 1 1430
subst 4421 996 0 998 4419
subst 947 996 4406 4420 4422
mul0 59
law 4424
subst 4410 0 4406 4423 4425
mp 4407 4408 4426
* 330 6
= 4428 1
+ 82 69
* 330 5
+ 4431 330
= 4432 1
+ 83 69
* 117 69
+ 4435 330
= 4436 1
+ 59 5
* 17 4438
+ 69 17
* 117 4440
= 4441 530
* 17 6
= 1 4443
mulS 5 1
law 4445
refl 4399
law 4447
subst 4444 4399 4438 4446 4448
refl 4439
law 4450
subst 4442 4438 4399 4449 4451
= 1 4441
* 117 366
+ 4435 530
= 4454 4455
* 132 8
+ 300 1128
= 4457 4458
all 4459
spec 74 17 674
spec 4460 59 4461
spec 4456 5 4462
subst 4453 4439 4434 4463 4451
subst 4437 4439 4400 4452 4464
+ 1 330
= 4432 4466
refl 4430
law 4468
subst 4467 82 83 674 4469
subst 4433 4434 4400 4465 4470
mulS 69 1
law 4472
subst 4429 4430 4400 4471 4473
intro 4474
gen 4475
mp 4403 4427 4476
gen 4477
gen 4478
mp 87 4397 4479
intro 4480
+ 117 17
* 4482 5
= 4483 1
* 1 18
* 5 4482
= 4486 1
+ 1926 64
+ 1739 3807
= 4489 1
+ 70 64
+ 153 3807
= 4492 344
spec 66 1 674
spec 65 5 4494
refl 4491
law 4496
subst 4493 64 59 4495 4497
+ 1 3807
= 4489 4499
spec 65 17 4494
refl 4488
law 4502
subst 4500 1926 70 4501 4503
subst 4490 4491 77 4498 4504
* 5 118
+ 1739 59
= 4506 4507
spec 74 1 674
spec 73 17 4509
spec 4508 5 4510
subst 4487 4488 77 4505 4511
* 4482 1
* 1 4482
= 4513 4514
spec 66 18 674
spec 4515 1 4516
subst 4484 4485 77 4512 4517
gen 4518
gen 4519
gen 4520
mp 81 4481 4521
intro 4522
* 17 3553
* 17 189
+ 69 4525
= 4524 4526
imp 72 4527
all 4528
* 5 773
+ 59 996
= 4530 4531
ind 72
* 17 3356
= 4534 1
+ 59 0
+ 69 0
= 4537 366
refl 4536
law 4539
subst 4538 0 996 4422 4540
= 1 4537
add0 59
law 4543
subst 4542 4536 59 4544 4540
subst 995 4536 4531 4541 4545
= 4534 70
refl 4530
law 4548
subst 4547 773 1 3360 4549
subst 4535 59 4531 4546 4550
mp 4532 4533 4551
* 117 3567
= 4553 1
* 17 9
s 18
* 117 4556
= 4557 1
+ 68 17
* 117 18
+ 4560 117
= 4561 1
+ 71 17
+ 330 153
+ 4564 117
= 4565 1
+ 70 17
+ 69 4567
+ 153 117
+ 330 4569
= 4570 331
* 117 6
= 1 4572
mulS 17 1
law 4574
refl 4525
law 4576
subst 4573 4525 4567 4575 4577
refl 4568
law 4579
subst 4571 4567 4525 4578 4580
+ 4564 1
+ 330 344
= 4582 4583
+ 2383 1
+ 290 8
= 4585 4586
all 4587
spec 23 69 674
spec 4588 70 4589
spec 4584 17 4590
subst 4566 4568 4526 4581 4591
= 4561 889
refl 4559
law 4594
subst 4593 68 71 674 4595
subst 4562 4563 4526 4592 4596
mulS 17 8
law 4598
subst 4558 4559 4526 4597 4599
= 4553 530
addS 5 1
law 4602
refl 4524
law 4604
subst 4601 3553 9 4603 4605
subst 4554 4555 4526 4600 4606
intro 4607
gen 4608
mp 4529 4552 4609
gen 4610
gen 4611
mp 75 4523 4612
intro 4613
* 189 5
= 4399 4615
imp 65 4616
all 4617
= 4405 48
ind 65
= 996 1
subst 1564 48 0 1562 1566
subst 4621 0 48 4622 4414
mp 4619 4620 4623
= 4443 1
= 4440 1
+ 64 5
* 6 17
= 1 4628
spec 62 1 674
spec 61 5 4630
refl 4615
law 4632
subst 4629 4615 4627 4631 4633
= 4440 42
refl 4438
law 4636
subst 4635 59 64 674 4637
subst 4626 4627 4615 4634 4638
subst 4625 4438 4615 4639 4446
intro 4640
gen 4641
mp 4618 4624 4642
gen 4643
mp 67 4614 4644
intro 4645
* 6 189
+ 4399 189
= 4647 4648
imp 61 4649
all 4650
* 189 0
+ 4405 0
= 4652 4653
ind 61
* 6 0
= 4656 1
+ 996 0
= 1 4658
add0 4405
law 4660
refl 4653
law 4662
subst 4659 4653 4405 4661 4663
subst 947 4405 4653 4664 4417
mul0 189
law 4666
subst 4657 0 4653 4665 4667
mp 4654 4655 4668
* 164 6
= 4670 1
+ 58 6
+ 2685 164
= 4673 1
+ 60 6
+ 69 5
+ 4676 164
= 4677 1
+ 60 5
s 4679
+ 4676 17
s 4681
= 4682 1
+ 4438 1
s 4684
+ 4440 5
s 4686
= 4687 1
+ 4438 189
+ 4440 6
= 4690 3555
refl 4689
law 4692
subst 4691 4438 4399 4449 4693
= 1 4690
addS 4438 1
law 4696
subst 4695 4689 4685 4697 4693
subst 4688 4689 4648 4694 4698
= 4682 189
+ 4676 1
+ 366 5
= 4701 4702
+ 330 5
+ 4704 1
+ 331 5
= 4705 4706
all 4707
spec 29 59 674
spec 4708 1 4709
spec 4703 5 4710
refl 4680
law 4712
subst 4700 4679 4684 4711 4713
subst 4683 4685 4648 4699 4714
addS 60 5
law 4716
subst 4678 4680 4648 4715 4717
= 4673 3559
refl 4672
law 4720
subst 4719 58 60 674 4721
subst 4674 4675 4648 4718 4722
mulS 6 1
law 4724
subst 4671 4672 4648 4723 4725
intro 4726
gen 4727
mp 4651 4669 4728
gen 4729
mp 63 4646 4730
intro 4731
* 51 189
= 4733 189
imp 56 4734
all 4735
* 51 0
= 4737 0
ind 56
mul0 51
law 4740
mp 4738 4739 4741
* 51 6
= 4743 1
+ 55 51
+ 1898 51
= 4746 1
+ 55 0
s 4748
+ 1898 0
s 4750
= 4751 1
s 55
s 1898
= 4754 189
refl 4753
law 4756
subst 4755 55 1 674 4757
= 4751 189
add0 55
law 4760
refl 4749
law 4762
subst 4759 4748 55 4761 4763
subst 4752 4753 189 4758 4764
addS 55 0
law 4766
subst 4747 4749 189 4765 4767
mulS 51 1
law 4769
subst 4744 4745 189 4768 4770
intro 4771
gen 4772
mp 4736 4742 4773
mp 57 4732 4774
intro 4775
= 1485 1
+ 4405 1
+ 996 5
= 4779 1
= 4779 13
refl 4778
law 4782
subst 4781 4405 0 4414 4783
subst 4780 2 1 4379 4784
mulS 1 0
law 4786
subst 4777 4778 1 4785 4787
gen 4788
mp 54 4776 4789
intro 4790
* 0 189
= 4792 0
imp 49 4793
all 4794
* 0 0
= 4796 0
ind 49
mul0 0
law 4799
mp 4797 4798 4800
* 0 6
= 4802 1
+ 48 0
+ 1563 0
= 4805 1
add0 48
law 4807
subst 4806 48 0 674 4808
mulS 0 1
law 4810
subst 4803 4804 0 4809 4811
intro 4812
gen 4813
mp 4795 4801 4814
mp 50 4791 4815
intro 4816
= 118 25
imp 4818 2377
= 133 8
= 132 5
imp 4820 4821
all 4822
spec 40 17 674
spec 4823 5 4824
spec 4819 1 4825
= 140 1
= 3665 1
spec 14 5 3350
subst 4828 13 8 4829 674
subst 4827 42 8 4830 3705
mp 36 4826 4831
intro 4832
gen 4833
gen 4834
gen 4835
mp 47 4817 4836
intro 4837
+ 17 189
= 4839 3553
imp 4840 37
imp 38 4841
all 4842
= 3356 773
imp 4844 109
ind 38
subst 4359 773 1 3360 674
subst 307 3356 1 4847 3576
intro 4848
mp 4845 4846 4849
= 3660 9
inj 25 8
law 4852
+ 117 6
= 4854 1
subst 4855 3553 9 4603 674
= 1 4854
addS 17 1
law 4858
refl 4839
law 4860
subst 4857 4839 3660 4859 4861
subst 3663 4839 9 4856 4862
mp 4851 4853 4863
mp 36 674 4864
intro 4865
intro 4866
gen 4867
mp 4843 4850 4868
gen 4869
gen 4870
mp 41 4838 4871
intro 4872
+ 117 18
= 4874 1
+ 4482 5
= 4876 1
+ 4178 1
+ 17 117
+ 4879 1
+ 17 118
= 4880 4881
spec 4156 17 4157
spec 4882 1 4883
= 4876 13
spec 890 5 891
refl 19
law 4887
subst 4885 18 4178 4886 4888
subst 4877 4878 31 4884 4889
= 1 4876
+ 4482 1
+ 117 25
= 4892 4893
= 4283 899
all 4895
spec 23 17 674
spec 4896 5 4897
spec 4894 1 4898
subst 4891 19 20 4899 4888
subst 4875 19 31 4890 4900
gen 4901
gen 4902
gen 4903
mp 35 4873 4904
intro 4905
+ 17 13
+ 140 17
= 1 4908
spec 4896 1 4897
spec 4155 5 4910
refl 26
law 4912
subst 4909 26 4907 4911 4913
= 4874 118
refl 20
law 4916
subst 4915 8 13 3586 4917
subst 4875 4907 26 4914 4918
subst 4877 20 26 4919 4899
gen 4920
gen 4921
gen 4922
mp 30 4906 4923
intro 4924
+ 18 189
+ 17 3553
= 4926 4927
imp 21 4928
all 4929
+ 8 0
+ 5 773
= 4931 4932
ind 21
+ 18 0
= 4935 1
= 18 25
= 1 3356
refl 773
law 4939
subst 4938 773 1 3360 4940
refl 8
law 4942
subst 4937 1 773 4941 4943
add0 8
law 4945
subst 4936 8 4932 4944 4946
mp 4933 4934 4947
+ 4482 6
= 4949 1
s 19
s 4876
= 4952 1
s 20
s 4874
= 4955 1
+ 17 9
+ 117 4556
= 4958 118
= 1 3567
subst 4960 3553 9 4603 3633
refl 4957
law 4962
subst 4959 9 3553 4961 4963
= 1 4958
addS 17 8
law 4966
subst 4965 4957 4954 4967 4963
subst 4956 4957 4927 4964 4968
= 4952 189
refl 4951
law 4971
subst 4970 19 20 674 4972
subst 4953 4954 4927 4969 4973
addS 18 1
law 4975
subst 4950 4951 4927 4974 4976
intro 4977
gen 4978
mp 4930 4948 4979
gen 4980
gen 4981
mp 24 4925 4982
intro 4983
+ 189 5
= 3553 4985
imp 14 4986
all 4987
= 773 2
ind 14
+ 0 5
= 1 4991
refl 2
law 4993
subst 4992 2 1 4379 4994
subst 4357 1 2 4995 3360
mp 4989 4990 4996
= 4556 1
s 13
+ 6 17
= 1 5000
spec 11 1 674
spec 10 5 5002
refl 4985
law 5004
subst 5001 4985 4999 5003 5005
= 4556 189
refl 9
law 5008
subst 5007 8 13 674 5009
subst 4998 4999 4985 5006 5010
subst 3568 9 4985 5011 4603
intro 5012
gen 5013
mp 4988 4997 5014
gen 5015
mp 16 4984 5016
intro 5017
+ 6 189
s 3553
= 5019 5020
imp 10 5021
all 5022
+ 189 0
= 5024 3355
ind 10
+ 6 0
= 5027 1
subst 3506 1 773 4941 3529
add0 189
law 5030
subst 5028 189 3355 5029 5031
mp 5025 5026 5032
+ 164 6
= 5034 1
s 7
s 3569
= 5037 1
s 9
s 4556
= 5040 189
refl 5039
law 5042
subst 5041 9 3553 4961 5043
= 5037 189
refl 5036
law 5046
subst 5045 7 9 674 5047
subst 5038 5039 5020 5044 5048
addS 6 1
law 5050
subst 5035 5036 5020 5049 5051
intro 5052
gen 5053
mp 5023 5033 5054
gen 5055
mp 12 5018 5056
intro 5057
+ 0 189
= 5059 189
imp 3 5060
all 5061
+ 0 0
= 5063 0
ind 3
add0 0
law 5066
mp 5064 5065 5067
+ 0 6
= 5069 1
s 2
s 4991
= 5072 189
refl 5071
law 5074
subst 5073 2 1 674 5075
addS 0 1
law 5077
subst 5070 5071 189 5076 5078
intro 5079
gen 5080
mp 5062 5068 5081
mp 4 5058 5082"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 5 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((n0 + (Nat.succ (Nat.succ 0))) = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → (((((n0 + (Nat.succ (Nat.succ 0))) = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, (((n1 * n3) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 + (Nat.succ (Nat.succ 0))) = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ ((((n0 + (Nat.succ (Nat.succ 0))) = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ ((∃ n3 : Nat, ((n1 * n3) = (n0 + (Nat.succ (Nat.succ 0))))) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = (n0 + (Nat.succ (Nat.succ 0))))) → False)))))))) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = (n0 + (Nat.succ (Nat.succ 0)))))))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = (n0 + (Nat.succ (Nat.succ 0)))))))))) :=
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
