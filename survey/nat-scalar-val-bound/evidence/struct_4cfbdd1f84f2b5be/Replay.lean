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
  peanis_table% "v n4
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
v n1
= 10 3
imp 9 11
v n2
= 13 3
imp 14 11
s 4
+ 16 1
* 4 10
s 18
= 17 19
imp 20 6
all 21
imp 22 6
* 1 19
+ 24 4
= 13 25
imp 26 6
all 27
imp 28 6
imp 29 6
imp 23 30
imp 31 6
s 13
+ 33 1
v n7
= 34 35
imp 36 6
all 37
imp 38 6
s 10
+ 40 1
v n3
* 33 42
s 43
= 41 44
imp 45 6
all 46
imp 47 6
* 1 44
+ 49 10
= 0 50
imp 51 6
all 52
imp 53 6
imp 54 6
imp 48 55
imp 56 6
v n9
* 10 58
s 59
+ 60 1
s 33
* 62 42
s 63
= 61 64
imp 65 6
all 66
imp 67 6
* 1 64
+ 69 59
= 0 70
imp 71 6
all 72
imp 73 6
imp 74 6
imp 68 75
imp 76 6
imp 57 77
imp 39 78
all 79
all 80
s 42
+ 82 1
v n5
s 84
* 85 10
s 86
= 83 87
imp 88 6
all 89
imp 90 6
* 1 87
+ 92 42
= 13 93
imp 94 6
all 95
imp 96 6
imp 97 6
imp 91 98
imp 99 6
imp 100 6
imp 81 101
imp 102 6
imp 103 6
imp 32 104
imp 105 6
imp 106 6
all 107
imp 108 6
imp 109 6
all 110
imp 111 6
* 1 10
= 113 42
imp 114 6
imp 112 115
imp 116 6
imp 117 6
all 118
imp 119 6
= 17 0
imp 121 6
all 122
imp 123 6
imp 14 6
* 0 1
= 126 10
imp 127 6
all 128
imp 129 6
imp 130 6
imp 125 131
imp 124 132
imp 133 6
imp 120 134
imp 135 6
imp 136 6
imp 15 137
imp 138 6
imp 139 6
imp 12 140
imp 141 6
imp 142 6
all 143
imp 144 6
= 1 3
imp 145 146
all 147
= 10 4
imp 149 6
imp 146 6
* 13 1
= 152 10
imp 153 6
all 154
imp 155 6
imp 156 6
imp 151 157
imp 150 158
imp 148 159
imp 159 148
imp 161 6
imp 160 162
imp 163 6
all 164
all 165"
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
imp 882 89
all 1021
imp 1022 89
all 1023
all 1024
= 70 5
imp 1026 89
all 1027
imp 1028 89
= 360 5
imp 1030 89
all 1031
imp 1032 89
imp 1029 1033
imp 364 1034
all 1035
all 1036
all 1037
* 5 611
s 1039
+ 1040 1
= 1041 281
imp 1042 89
all 1043
imp 1044 89
+ 286 1039
= 132 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1045 1051
imp 1052 89
imp 274 1053
imp 259 1054
all 1055
all 1056
= 759 242
imp 1058 89
all 1059
imp 1060 89
+ 247 117
= 17 1062
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
imp 1061 1067
imp 1068 89
imp 1069 89
imp 1057 1070
imp 1071 89
imp 1072 89
imp 255 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
= 1 51
imp 1081 1082
all 1083
all 1084
= 759 896
imp 1086 89
all 1087
imp 1088 89
+ 901 117
= 17 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1089 1095
imp 1096 89
imp 1097 89
imp 890 1098
imp 1099 89
imp 1100 89
imp 255 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
* 5 784
s 1110
+ 1111 1
= 1112 281
imp 1113 89
all 1114
imp 1115 89
+ 286 1110
= 132 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1116 1122
imp 1123 89
imp 274 1124
imp 937 1125
all 1126
all 1127
imp 1128 972
imp 1129 89
imp 1130 89
imp 255 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
* 1 117
= 5 1140
imp 1141 89
imp 1139 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1109 1147
all 1148
all 1149
all 1150
= 313 958
imp 1152 89
all 1153
imp 1154 89
+ 963 132
= 17 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1155 1161
imp 1162 89
imp 1163 89
imp 1128 1164
imp 1165 89
imp 1166 89
imp 255 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 1139 109
imp 1175 1176
all 1177
all 1178
all 1179
all 1180
imp 777 953
all 1182
all 1183
imp 1184 871
imp 1185 89
imp 1186 89
imp 255 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
+ 784 611
= 174 1196
imp 1197 89
all 1198
imp 1199 89
imp 1200 953
all 1201
all 1202
* 275 117
s 1204
+ 1205 1
+ 611 132
s 1207
* 1208 5
s 1209
= 1206 1210
imp 1211 89
all 1212
imp 1213 89
* 1 1210
+ 1215 1204
= 17 1216
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
imp 1214 1221
imp 1222 89
imp 1223 89
imp 1203 1224
imp 1225 89
imp 1226 89
imp 255 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1195 1235
all 1236
all 1237
imp 882 1238
all 1239
all 1240
all 1241
= 174 784
imp 1243 89
all 1244
imp 1245 89
imp 1246 953
all 1247
all 1248
* 883 5
s 1250
= 313 1251
imp 1252 89
all 1253
imp 1254 89
* 1 1251
+ 1256 132
= 17 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1255 1262
imp 1263 89
imp 1264 89
imp 1249 1265
imp 1266 89
imp 1267 89
imp 255 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 983 1029
imp 1276 1277
imp 137 1278
all 1279
all 1280
all 1281
all 1282
all 1283
* 452 1
= 1285 153
imp 1286 89
all 1287
imp 1288 89
imp 1289 1029
imp 995 1290
all 1291
all 1292
all 1293
= 240 275
imp 1295 89
all 1296
imp 1297 89
v n10
* 5 1299
s 1300
+ 1301 1
= 1302 281
imp 1303 89
all 1304
imp 1305 89
+ 286 1300
= 132 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 274 1314
imp 937 1315
all 1316
all 1317
imp 1318 972
imp 1319 89
imp 1320 89
imp 255 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1329 984
all 1330
* 275 1
= 1332 5
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
= 174 817
imp 1338 89
all 1339
imp 1340 89
imp 1341 1315
all 1342
all 1343
s 618
* 1345 5
s 1346
= 759 1347
imp 1348 89
all 1349
imp 1350 89
* 1 1347
+ 1352 117
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1351 1358
imp 1359 89
imp 1360 89
imp 1344 1361
imp 1362 89
imp 1363 89
imp 255 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 596
all 1373
= 133 17
imp 1375 89
all 1376
imp 1377 89
imp 1374 1378
imp 1378 1374
imp 1380 89
imp 1379 1381
imp 1382 89
imp 1337 1383
imp 1331 1384
imp 995 1385
imp 1298 1386
all 1387
all 1388
all 1389
all 1390
all 1391
+ 275 1
= 1393 51
imp 1394 89
all 1395
imp 1396 89
imp 1397 932
= 117 0
imp 1399 932
imp 1246 1315
all 1401
all 1402
= 759 1251
imp 1404 89
all 1405
imp 1406 89
+ 1256 117
= 17 1408
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 1407 1413
imp 1414 89
imp 1415 89
imp 1403 1416
imp 1417 89
imp 1418 89
imp 255 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
* 1 17
= 1428 132
imp 1429 89
imp 1427 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1399 89
= 1332 17
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
imp 1436 1441
imp 1298 1442
imp 1443 89
imp 1435 1444
imp 1445 89
imp 1446 89
imp 1400 1447
imp 1448 89
imp 1449 89
imp 1398 1450
imp 1451 89
imp 983 984
imp 1452 1453
all 1454
all 1455
all 1456
all 1457
all 1458
all 1453
imp 1012 1460
all 1461
all 1462
all 1463
all 1464
imp 1012 1003
all 1466
all 1467
all 1468
all 1469
= 240 117
imp 1471 89
all 1472
imp 1473 89
imp 1139 387
all 1475
imp 1397 930
imp 1329 985
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 995 1337
imp 1298 1483
imp 1484 89
imp 1482 1485
imp 1486 89
imp 1487 89
imp 933 1488
imp 1489 89
imp 1490 89
imp 1477 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 126
all 1497
imp 1476 1498
imp 1498 1476
imp 1500 89
imp 1499 1501
imp 1502 89
imp 197 1503
imp 1474 1504
all 1505
all 1506
all 1507
= 48 5
imp 1509 89
all 1510
imp 1511 89
imp 1512 196
all 1513
* 5 0
s 1515
+ 1516 1
= 1517 281
imp 1518 89
all 1519
imp 1520 89
+ 286 1515
= 132 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1521 1527
imp 1528 89
imp 274 1529
imp 887 1530
all 1531
all 1532
imp 1533 1098
imp 1534 89
imp 1535 89
imp 255 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1544 196
all 1545
all 1546
imp 221 89
all 1548
imp 1549 89
imp 1550 196
all 1551
imp 1012 931
all 1553
all 1554
all 1555
all 1556
= 17 51
imp 1558 89
imp 1559 1504
all 1560
all 1561
all 1562
= 174 51
imp 1564 89
all 1565
imp 1566 89
imp 1567 295
all 1568
all 1569
* 239 5
s 1571
= 759 1572
imp 1573 89
all 1574
imp 1575 89
* 1 1572
+ 1577 117
= 17 1578
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1576 1583
imp 1584 89
imp 1585 89
imp 1570 1586
imp 1587 89
imp 1588 89
imp 255 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
all 1597
imp 983 596
all 1599
imp 1012 1600
all 1601
all 1602
all 1603
all 1604
= 118 51
imp 1606 89
all 1607
imp 1608 89
imp 1609 930
= 0 0
imp 1611 930
= 64 0
imp 1613 89
imp 1139 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1611 89
imp 1033 89
imp 1620 1621
imp 1474 1622
imp 1623 89
imp 1619 1624
imp 1625 89
imp 1626 89
imp 1612 1627
imp 1628 89
imp 1629 89
imp 1610 1630
imp 1631 89
imp 1632 930
all 1633
all 1634
all 1635
+ 611 1
= 1637 51
imp 1638 89
all 1639
imp 1640 89
imp 1641 1399
= 132 0
imp 1643 1399
v n11
* 5 1645
s 1646
+ 1647 1
= 1648 281
imp 1649 89
all 1650
imp 1651 89
+ 286 1646
= 132 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
imp 274 1660
imp 1341 1661
all 1662
all 1663
imp 1664 1361
imp 1665 89
imp 1666 89
imp 255 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
= 1140 275
imp 1676 89
imp 1675 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
= 240 611
imp 1683 89
all 1684
imp 1685 89
imp 1643 89
* 611 1
= 1688 117
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1687 1693
imp 1686 1694
imp 1695 89
imp 1682 1696
imp 1697 89
imp 1698 89
imp 1644 1699
imp 1700 89
imp 1701 89
imp 1642 1702
imp 1703 89
imp 1641 930
imp 1643 930
imp 937 1661
all 1707
all 1708
imp 1709 972
imp 1710 89
imp 1711 89
imp 255 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
= 64 275
imp 1721 89
imp 1720 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
= 1688 5
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 1687 1732
imp 1686 1733
imp 1734 89
imp 1727 1735
imp 1736 89
imp 1737 89
imp 1706 1738
imp 1739 89
imp 1740 89
imp 1705 1741
imp 1742 89
= 117 5
imp 1743 1744
imp 1704 1745
all 1746
all 1747
all 1748
all 1749
all 1750
all 1751
imp 1029 89
imp 1015 196
all 1754
imp 1753 1755
all 1756
all 1757
imp 1632 89
all 1759
imp 1760 89
imp 1761 196
all 1762
all 1763
= 25 51
imp 1765 89
all 1766
imp 1767 89
imp 1768 1755
all 1769
all 1770
= 5 51
imp 1772 89
imp 197 1753
imp 1773 1774
imp 1775 1755
imp 1755 1775
hyp
imp 1496 89
all 1779
imp 1780 89
spec 1019 5 1778
spec 1781 1 1782
= 318 0
imp 1784 89
all 1785
imp 1786 89
spec 186 0 1778
imp 1399 930
= 64 132
imp 1790 89
imp 1329 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1436 1337
imp 1298 1797
imp 1798 89
imp 1796 1799
imp 1800 89
imp 1801 89
imp 1789 1802
imp 1803 89
imp 1804 89
imp 1477 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 196
spec 1811 1 1778
mp 1015 1812 1778
imp 1810 351
imp 1567 1125
all 1815
all 1816
imp 1817 1586
imp 1818 89
imp 1819 89
imp 255 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 515
all 1829
all 1814
imp 1830 1831
imp 1831 1830
imp 1833 89
imp 1832 1834
imp 930 89
= 117 51
imp 1837 89
imp 1567 953
all 1839
all 1840
imp 1841 1586
imp 1842 89
imp 1843 89
imp 255 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 387
all 1853
imp 1720 985
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 995 1732
imp 1686 1860
imp 1861 89
imp 1859 1862
imp 1863 89
imp 1864 89
imp 933 1865
imp 1866 89
imp 1867 89
imp 1705 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 351
all 1874
imp 1854 1875
imp 1875 1854
imp 1877 89
imp 1876 1878
imp 1879 89
imp 197 1880
imp 1838 1881
= 132 51
imp 1883 89
imp 1329 387
all 1885
+ 618 1
= 1887 51
imp 1888 89
all 1889
imp 1890 89
imp 1891 930
v n12
* 5 1893
s 1894
+ 1895 1
= 1896 281
imp 1897 89
all 1898
imp 1899 89
+ 286 1894
= 132 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1900 1906
imp 1907 89
imp 274 1908
imp 937 1909
all 1910
all 1911
imp 1912 972
imp 1913 89
imp 1914 89
imp 255 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 985
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
= 240 618
imp 1929 89
all 1930
imp 1931 89
* 618 1
= 1933 5
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
imp 995 1938
imp 1932 1939
imp 1940 89
imp 1928 1941
imp 1942 89
imp 1943 89
imp 933 1944
imp 1945 89
imp 1946 89
imp 1892 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1952 126
all 1953
imp 1886 1954
imp 1954 1886
imp 1956 89
imp 1955 1957
imp 1958 89
imp 197 1959
imp 1884 1960
all 1961
spec 1562 17 1778
spec 1962 51 1963
spec 1882 5 1964
mp 1559 1965 1778
mp 1836 1966 1778
mp 1832 1778 1778
intro 1968
intro 1969
mp 1835 1967 1970
intro 1971
dne 1972
= 1 5
+ 883 1
= 1975 1572
imp 1976 89
all 1977
imp 1978 89
+ 1577 611
= 17 1980
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 1979 1985
imp 1986 89
imp 1987 89
imp 1817 1988
imp 1989 89
imp 1990 89
imp 255 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
= 313 1572
imp 2000 89
all 2001
imp 2002 89
+ 1577 132
= 17 2004
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
imp 2003 2009
imp 2010 89
imp 2011 89
imp 1841 2012
imp 2013 89
imp 2014 89
imp 255 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 1852 109
imp 2023 2024
imp 1567 1315
all 2026
all 2027
imp 2028 2012
imp 2029 89
imp 2030 89
imp 255 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2028 1586
imp 2040 89
imp 2041 89
imp 255 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2050 109
imp 2039 2051
all 2052
imp 1709 1164
imp 2054 89
imp 2055 89
imp 255 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 1720 109
imp 2064 2065
all 2066
all 2067
spec 1180 117 1778
spec 2068 51 2069
spec 2053 1 2070
spec 2025 117 2071
mp 1828 2072 1778
spec 1597 117 1778
mp 1999 2073 2074
refl 1
law 2076
subst 1974 1 117 2075 2077
subst 596 117 1 2078 1778
intro 2079
gen 2080
mp 1830 1973 2081
spec 1814 1 2082
mp 1015 2083 1778
subst 351 1 0 1813 2084
mp 1787 1788 2085
mp 89 1778 2086
intro 2087
gen 2088
mp 1017 1783 2089
intro 2090
dne 2091
intro 2092
intro 2093
intro 2094
intro 2095
mp 1777 1778 2096
imp 1496 196
all 2098
imp 1621 2099
spec 1757 5 1778
spec 2100 1 2101
mp 1773 1778 1778
mp 197 2103 1778
mp 1753 2102 2104
mp 1755 1778 2105
intro 2106
imp 983 1614
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 1620 1001
imp 994 2113
imp 2114 89
imp 2112 2115
imp 2116 89
imp 2117 89
imp 1612 2118
imp 2119 89
imp 2120 89
imp 931 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 1329 1614
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 1620 1337
imp 1298 2132
imp 2133 89
imp 2131 2134
imp 2135 89
imp 2136 89
imp 1612 2137
imp 2138 89
imp 2139 89
imp 1477 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 196
spec 1763 17 1778
spec 2146 1 2147
imp 930 932
= 64 17
imp 2150 89
imp 1427 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 1836 1337
imp 1298 2157
imp 2158 89
imp 2156 2159
imp 2160 89
imp 2161 89
imp 2149 2162
imp 2163 89
imp 2164 89
imp 1398 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
subst 2170 5 0 1778 1778
mp 2126 2148 2171
intro 2172
gen 2173
mp 1755 1778 2174
intro 2175
mp 197 2107 2176
intro 2177
dne 2178
mp 1755 1778 2179
intro 2180
imp 1609 2099
spec 1770 5 1778
spec 2182 1 2183
= 17 1
imp 2185 126
spec 115 5 1778
spec 2186 51 2187
mp 1772 2188 1778
mp 1768 2184 2189
mp 1755 1778 2190
intro 2191
mp 1773 2181 2192
intro 2193
dne 2194
intro 2195
mp 1776 2097 2196
intro 2197
gen 2198
gen 2199
intro 2200
imp 1427 1791
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 1799
imp 2207 89
imp 2208 89
imp 1400 2209
imp 2210 89
imp 2211 89
imp 1398 2212
imp 2213 89
imp 2214 1398
imp 1743 1705
all 2216
imp 1949 1892
all 2218
all 2219
spec 1556 117 1778
spec 2220 17 2221
spec 2217 5 2222
spec 2215 1 2223
mp 1012 2224 1778
mp 929 2225 1778
mp 930 1778 2226
intro 2227
gen 2228
mp 1014 1778 2229
intro 2230
dne 2231
intro 2232
gen 2233
intro 2234
gen 2235
gen 2236
mp 1771 2201 2237
intro 2238
imp 929 932
imp 1611 932
imp 1249 1416
imp 2242 89
imp 2243 89
imp 255 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 1614
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 2115
imp 2258 89
imp 2259 89
imp 2241 2260
imp 2261 89
imp 2262 89
imp 2240 2263
imp 2264 89
imp 2265 932
imp 2142 930
all 2267
spec 1635 17 1778
spec 2268 5 2269
spec 2266 1 2270
mp 1632 2271 1778
mp 930 1778 2272
intro 2273
gen 2274
mp 1760 1778 2275
intro 2276
dne 2277
intro 2278
gen 2279
gen 2280
mp 1764 2239 2281
intro 2282
imp 929 1611
imp 932 1611
imp 259 953
all 2286
all 2287
imp 2288 1070
imp 2289 89
imp 2290 89
imp 255 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
= 1140 117
imp 2300 89
imp 2299 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
= 996 117
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 995 2311
imp 994 2312
imp 2313 89
imp 2306 2314
imp 2315 89
imp 2316 89
imp 2285 2317
imp 2318 89
imp 2319 89
imp 2284 2320
imp 2321 89
imp 1397 1611
imp 1399 1611
imp 259 1315
all 2325
all 2326
imp 2327 1070
imp 2328 89
imp 2329 89
imp 255 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 1791
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 1799
imp 2344 89
imp 2345 89
imp 2324 2346
imp 2347 89
imp 2348 89
imp 2323 2349
imp 2350 89
imp 2351 932
imp 1452 2352
imp 1891 1643
= 275 0
imp 2355 1643
= 174 1299
imp 2357 89
all 2358
imp 2359 89
imp 2360 1909
all 2361
all 2362
s 784
* 2364 5
s 2365
= 759 2366
imp 2367 89
all 2368
imp 2369 89
* 1 2366
+ 2371 117
= 17 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
imp 2370 2377
imp 2378 89
imp 2379 89
imp 2363 2380
imp 2381 89
imp 2382 89
imp 255 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
= 1140 611
imp 2392 89
imp 2391 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2355 89
= 1933 117
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 2399 2404
imp 1932 2405
imp 2406 89
imp 2398 2407
imp 2408 89
imp 2409 89
imp 2356 2410
imp 2411 89
imp 2412 89
imp 2354 2413
imp 2414 89
imp 2355 930
= 64 611
imp 2417 89
imp 1923 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2399 1938
imp 1932 2424
imp 2425 89
imp 2423 2426
imp 2427 89
imp 2428 89
imp 2416 2429
imp 2430 89
imp 2431 89
imp 1892 2432
imp 2433 89
= 132 5
imp 2434 2435
imp 2415 2436
all 2437
all 2438
+ 784 1
= 2440 51
imp 2441 89
all 2442
imp 2443 89
imp 2444 1399
= 611 0
imp 2446 1399
v n13
* 5 2448
s 2449
+ 2450 1
= 2451 281
imp 2452 89
all 2453
imp 2454 89
+ 286 2449
= 132 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2455 2461
imp 2462 89
imp 274 2463
imp 1341 2464
all 2465
all 2466
imp 2467 1361
imp 2468 89
imp 2469 89
imp 255 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
= 1140 618
imp 2479 89
imp 2478 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
= 240 784
imp 2486 89
all 2487
imp 2488 89
imp 2446 89
* 784 1
= 2491 117
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
imp 2490 2496
imp 2489 2497
imp 2498 89
imp 2485 2499
imp 2500 89
imp 2501 89
imp 2447 2502
imp 2503 89
imp 2504 89
imp 2445 2505
imp 2506 89
imp 2444 930
imp 2446 930
imp 937 2464
all 2510
all 2511
imp 2512 972
imp 2513 89
imp 2514 89
imp 255 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
= 64 618
imp 2524 89
imp 2523 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
= 2491 5
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2490 2535
imp 2489 2536
imp 2537 89
imp 2530 2538
imp 2539 89
imp 2540 89
imp 2509 2541
imp 2542 89
imp 2543 89
imp 2508 2544
imp 2545 89
imp 2546 1744
imp 2507 2547
all 2548
all 2549
all 2550
+ 817 1
= 2552 51
imp 2553 89
all 2554
imp 2555 89
imp 2556 1399
v n14
* 5 2558
s 2559
+ 2560 1
= 2561 281
imp 2562 89
all 2563
imp 2564 89
+ 286 2559
= 132 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2565 2571
imp 2572 89
imp 274 2573
imp 1341 2574
all 2575
all 2576
imp 2577 1361
imp 2578 89
imp 2579 89
imp 255 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 1677
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
= 240 817
imp 2594 89
all 2595
imp 2596 89
* 817 1
= 2598 117
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 1687 2603
imp 2597 2604
imp 2605 89
imp 2593 2606
imp 2607 89
imp 2608 89
imp 1644 2609
imp 2610 89
imp 2611 89
imp 2557 2612
imp 2613 89
imp 2556 930
imp 937 2574
all 2616
all 2617
imp 2618 972
imp 2619 89
imp 2620 89
imp 255 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 1722
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
= 2598 5
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 1687 2639
imp 2597 2640
imp 2641 89
imp 2634 2642
imp 2643 89
imp 2644 89
imp 1706 2645
imp 2646 89
imp 2647 89
imp 2615 2648
imp 2649 89
imp 2650 1744
imp 2614 2651
all 2652
all 2653
all 2654
all 2655
spec 1751 117 1778
spec 2656 17 2657
spec 2551 5 2658
spec 2439 1 2659
spec 1747 0 2660
spec 2353 17 2661
mp 1012 2662 1778
refl 0
law 2664
intro 2665
mp 2284 1778 2666
mp 2285 1778 2666
imp 259 1125
all 2669
all 2670
imp 2671 299
imp 2672 89
imp 2673 89
imp 255 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
* 51 17
= 2683 17
imp 2684 89
imp 2682 2685
imp 2686 89
spec 2304 51 1778
spec 310 117 1778
mp 2682 1778 2689
spec 56 17 1778
mp 2684 2690 2691
intro 2692
mp 2687 2688 2693
intro 2694
mp 2306 1778 2695
intro 1778
intro 2697
mp 2313 2696 2698
intro 2699
mp 2316 2668 2700
intro 2701
mp 2319 2667 2702
intro 2703
mp 2322 2663 2704
mp 930 1778 2705
intro 2706
gen 2707
mp 1014 1778 2708
intro 2709
dne 2710
intro 2711
gen 2712
intro 2713
gen 2714
gen 2715
mp 1758 2283 2716
intro 2717
imp 1641 89
= 25 132
imp 2720 89
all 2721
imp 2722 89
= 1393 5
imp 2724 89
all 2725
imp 2726 89
= 8 275
imp 2728 89
all 2729
imp 2730 89
= 132 1
imp 2731 2732
imp 2727 2733
spec 219 117 1778
spec 2734 5 2735
= 59 611
imp 2737 89
all 2738
imp 2739 89
imp 1675 2740
all 2741
imp 2742 1378
imp 1378 2742
imp 2744 89
imp 2743 2745
imp 1720 1721
all 2747
imp 1246 1909
all 2749
all 2750
imp 2751 1416
imp 2752 89
imp 2753 89
imp 255 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 2417
all 2763
= 59 618
imp 2765 89
all 2766
imp 2767 89
imp 2391 2768
all 2769
= 1393 117
imp 2771 89
all 2772
imp 2773 89
imp 2770 2774
imp 2774 2770
imp 2776 89
imp 2775 2777
imp 2778 89
imp 1938 2779
imp 2764 2780
imp 2399 2781
imp 1932 2782
imp 2523 2524
all 2784
= 174 1645
imp 2786 89
all 2787
imp 2788 89
imp 2789 2464
all 2790
all 2791
s 817
* 2793 5
s 2794
= 759 2795
imp 2796 89
all 2797
imp 2798 89
* 1 2795
+ 2800 117
= 17 2801
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
imp 2799 2806
imp 2807 89
imp 2808 89
imp 2792 2809
imp 2810 89
imp 2811 89
imp 255 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
= 59 784
imp 2821 89
all 2822
imp 2823 89
imp 2820 2824
all 2825
= 1637 17
imp 2827 89
all 2828
imp 2829 89
imp 2826 2830
imp 2830 2826
imp 2832 89
imp 2831 2833
imp 2834 89
imp 2535 2835
imp 2785 2836
imp 2490 2837
imp 2489 2838
all 2839
imp 2629 984
all 2841
= 174 1893
imp 2843 89
all 2844
imp 2845 89
imp 2846 2574
all 2847
all 2848
s 1299
* 2850 5
s 2851
= 759 2852
imp 2853 89
all 2854
imp 2855 89
* 1 2852
+ 2857 117
= 17 2858
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
imp 2856 2863
imp 2864 89
imp 2865 89
imp 2849 2866
imp 2867 89
imp 2868 89
imp 255 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 596
all 2878
= 1887 17
imp 2880 89
all 2881
imp 2882 89
imp 2879 2883
imp 2883 2879
imp 2885 89
imp 2884 2886
imp 2887 89
imp 2639 2888
imp 2842 2889
imp 995 2890
imp 2597 2891
all 2892
all 2893
= 240 1299
imp 2895 89
all 2896
imp 2897 89
v n15
* 5 2899
s 2900
+ 2901 1
= 2902 281
imp 2903 89
all 2904
imp 2905 89
+ 286 2900
= 132 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
imp 2906 2912
imp 2913 89
imp 274 2914
imp 937 2915
all 2916
all 2917
imp 2918 972
imp 2919 89
imp 2920 89
imp 255 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 984
all 2930
* 1299 1
= 2932 5
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 1341 2915
all 2938
all 2939
imp 2940 1361
imp 2941 89
imp 2942 89
imp 255 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 596
all 2952
imp 2953 1378
imp 1378 2953
imp 2955 89
imp 2954 2956
imp 2957 89
imp 2937 2958
imp 2931 2959
imp 995 2960
imp 2898 2961
all 2962
all 2963
all 2964
spec 1391 275 1778
spec 2965 117 2966
spec 2894 132 2967
spec 2840 5 2968
spec 2783 1 2969
= 1887 5
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
= 7 618
imp 2976 89
all 2977
imp 2978 89
imp 2975 2979
spec 341 275 1778
spec 2980 51 2981
mp 2719 2982 1778
mp 1686 2970 2983
mp 1687 2984 1778
imp 1891 932
imp 2355 932
imp 2762 2418
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 2426
imp 2993 89
imp 2994 89
imp 2987 2995
imp 2996 89
imp 2997 89
imp 2986 2998
imp 2999 89
imp 3000 2764
imp 2546 2785
all 3002
imp 2629 985
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 995 2639
imp 2597 3009
imp 3010 89
imp 3008 3011
imp 3012 89
imp 3013 89
imp 933 3014
imp 3015 89
imp 3016 89
imp 2615 3017
imp 3018 89
imp 3019 2842
all 3020
all 3021
spec 1464 275 1778
spec 3022 132 3023
spec 3003 5 3024
spec 3001 1 3025
mp 1743 3026 1778
mp 2748 2985 3027
imp 3000 2425
imp 2546 2537
all 3030
imp 3019 3010
all 3032
all 3033
spec 1469 275 1778
spec 3034 132 3035
spec 3031 5 3036
spec 3029 1 3037
mp 1743 3038 1778
mp 1686 3039 2983
mp 1687 3040 1778
mp 1732 3028 3041
mp 2743 1778 1778
intro 3043
intro 3044
mp 2746 3042 3045
intro 3046
dne 3047
imp 2391 2418
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 2426
imp 3054 89
imp 3055 89
imp 2356 3056
imp 3057 89
imp 3058 89
imp 2354 3059
imp 3060 89
imp 3061 2770
imp 2523 2824
all 3063
imp 2546 3064
all 3065
imp 2629 596
all 3067
imp 3019 3068
all 3069
all 3070
spec 1604 275 1778
spec 3071 132 3072
spec 3066 117 3073
spec 3062 17 3074
mp 1704 3075 1778
mp 2742 3048 3076
mp 1378 2736 3077
imp 1720 2740
all 3079
imp 3080 2723
imp 2723 3080
imp 3082 89
imp 3081 3083
imp 1675 1676
all 3085
imp 2391 2417
all 3087
imp 2762 2768
all 3089
= 118 275
imp 3091 89
all 3092
imp 3093 89
imp 3090 3094
imp 3094 3090
imp 3096 89
imp 3095 3097
imp 3098 89
imp 1938 3099
imp 3088 3100
imp 2399 3101
imp 1932 3102
imp 2478 2824
all 3104
imp 3105 1378
imp 1378 3105
imp 3107 89
imp 3106 3108
imp 3109 89
imp 2535 3110
imp 2785 3111
imp 2490 3112
imp 2489 3113
all 3114
imp 2360 2574
all 3116
all 3117
imp 3118 2380
imp 3119 89
imp 3120 89
imp 255 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 596
all 3130
= 1393 17
imp 3132 89
all 3133
imp 3134 89
imp 3131 3135
imp 3135 3131
imp 3137 89
imp 3136 3138
imp 3139 89
imp 2639 3140
imp 2842 3141
imp 995 3142
imp 2597 3143
all 3144
all 3145
spec 2965 5 2966
spec 3146 132 3147
spec 3115 117 3148
spec 3103 17 3149
mp 1686 3150 2983
mp 1687 3151 1778
imp 3061 3088
spec 3003 117 3024
spec 3153 17 3154
mp 1704 3155 1778
mp 3086 3152 3156
imp 3061 2425
spec 3031 117 3036
spec 3158 17 3159
mp 1704 3160 1778
mp 1686 3161 2983
mp 1687 3162 1778
mp 1693 3157 3163
mp 3081 1778 1778
intro 3165
intro 3166
mp 3084 3164 3167
intro 3168
dne 3169
imp 3000 3090
spec 3066 5 3073
spec 3171 1 3172
mp 1743 3173 1778
mp 3080 3170 3174
mp 2723 3078 3175
mp 1744 1778 3176
intro 3177
= 1 17
imp 1720 1614
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 1620 1732
imp 1686 3185
imp 3186 89
imp 3184 3187
imp 3188 89
imp 3189 89
imp 1612 3190
imp 3191 89
imp 3192 89
imp 1705 3193
imp 3194 89
imp 2762 1614
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 1620 1938
imp 1932 3201
imp 3202 89
imp 3200 3203
imp 3204 89
imp 3205 89
imp 2241 3206
imp 3207 89
imp 3208 89
imp 2986 3209
imp 3210 89
imp 3211 932
imp 2523 1614
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 1620 2535
imp 2489 3218
imp 3219 89
imp 3217 3220
imp 3221 89
imp 3222 89
imp 1612 3223
imp 3224 89
imp 3225 89
imp 2508 3226
imp 3227 89
imp 3228 930
all 3229
spec 1635 275 1778
spec 3230 5 3231
spec 3212 1 3232
imp 196 932
= 1428 5
imp 3235 89
imp 2762 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
= 1933 17
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
imp 197 3246
imp 1932 3247
imp 3248 89
imp 3241 3249
imp 3250 89
imp 3251 89
imp 3234 3252
imp 3253 89
imp 3254 89
imp 2986 3255
imp 3256 89
subst 3257 132 0 1778 1778
mp 3195 3233 3258
refl 5
law 3260
subst 3179 5 0 3259 3261
imp 1611 1399
= 1140 0
imp 3264 89
imp 1675 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 1620 1693
imp 1686 3271
imp 3272 89
imp 3270 3273
imp 3274 89
imp 3275 89
imp 3263 3276
imp 3277 89
imp 3278 89
imp 1642 3279
imp 3280 89
imp 1611 1643
imp 2391 1614
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 3203
imp 3288 89
imp 3289 89
imp 3282 3290
imp 3291 89
imp 3292 89
imp 2354 3293
imp 3294 89
imp 3295 1643
spec 3230 117 3231
spec 3296 17 3297
imp 196 1643
* 1 132
= 3300 5
imp 3301 89
imp 2391 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
= 1933 132
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
imp 197 3312
imp 1932 3313
imp 3314 89
imp 3307 3315
imp 3316 89
imp 3317 89
imp 3299 3318
imp 3319 89
imp 3320 89
imp 2354 3321
imp 3322 89
subst 3323 132 0 1778 1778
mp 3281 3298 3324
subst 2732 0 5 3262 3325
mp 1744 1778 3326
intro 3327
mp 1687 3178 3328
intro 3329
dne 3330
mp 1744 1778 3331
intro 3332
imp 3000 2986
imp 2546 2508
all 3335
imp 3019 2615
all 3337
all 3338
spec 1556 275 1778
spec 3339 132 3340
spec 3336 5 3341
spec 3334 1 3342
mp 1743 3343 1778
mp 1641 3344 1778
subst 3179 5 0 3345 3261
imp 3061 2354
spec 3336 117 3341
spec 3347 17 3348
mp 1704 3349 1778
mp 1641 3350 1778
subst 2732 0 5 3346 3351
mp 1744 1778 3352
intro 3353
mp 2719 3333 3354
intro 3355
dne 3356
intro 3357
intro 3358
gen 3359
gen 3360
gen 3361
gen 3362
gen 3363
gen 3364
mp 1752 2718 3365
intro 3366
mp 1611 1778 2665
intro 3368
mp 1623 1778 1778
intro 3370
intro 3371
mp 1625 1778 3372
intro 3373
dne 3374
mp 1623 3369 3375
intro 3376
mp 1619 1778 1778
intro 3378
intro 3379
mp 1625 1778 3380
intro 3381
dne 3382
mp 1619 3377 3383
intro 3384
mp 1626 1778 1778
intro 3386
intro 3387
mp 1628 1778 3388
intro 3389
dne 3390
mp 1626 3385 3391
intro 3392
mp 1612 1778 1778
intro 3394
intro 3395
mp 1628 1778 3396
intro 3397
dne 3398
mp 1612 3393 3399
intro 3400
mp 1629 1778 1778
intro 3402
intro 3403
mp 1631 1778 3404
intro 3405
dne 3406
mp 1629 3401 3407
intro 3408
mp 1610 1778 1778
intro 3410
intro 3411
mp 1631 1778 3412
intro 3413
dne 3414
mp 1610 3409 3415
intro 3416
mp 1632 3417 1778
intro 3418
gen 3419
gen 3420
gen 3421
mp 1636 3367 3422
intro 3423
spec 594 5 1778
imp 1427 1429
imp 1704 3426
= 1428 611
imp 3428 89
imp 2391 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 2399 3246
imp 1932 3435
imp 3436 89
imp 3434 3437
imp 3438 89
imp 3439 89
imp 2356 3440
imp 3441 89
imp 3442 89
imp 2354 3443
imp 3444 89
imp 1675 1721
imp 3445 3446
all 3447
imp 2444 932
imp 2446 932
imp 1246 2464
all 3451
all 3452
imp 3453 1416
imp 3454 89
imp 3455 89
imp 255 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
= 1428 618
imp 3465 89
imp 3464 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
= 2491 17
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 2490 3476
imp 2489 3477
imp 3478 89
imp 3471 3479
imp 3480 89
imp 3481 89
imp 3450 3482
imp 3483 89
imp 3484 89
imp 3449 3485
imp 3486 89
imp 1923 2417
imp 3487 3488
all 3489
all 3490
imp 2556 932
imp 1246 2574
all 3493
all 3494
imp 3495 1416
imp 3496 89
imp 3497 89
imp 255 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 1430
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
= 2598 17
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 1436 3516
imp 2597 3517
imp 3518 89
imp 3511 3519
imp 3520 89
imp 3521 89
imp 1400 3522
imp 3523 89
imp 3524 89
imp 3492 3525
imp 3526 89
imp 2523 984
imp 3527 3528
all 3529
all 3530
all 3531
spec 1458 132 1778
spec 3532 117 3533
spec 3491 17 3534
spec 3448 5 3535
spec 3427 1 3536
mp 1452 3537 1778
mp 983 3538 1778
mp 984 3425 3539
intro 3540
intro 3541
gen 3542
intro 3543
gen 3544
gen 3545
gen 3546
gen 3547
mp 1605 3424 3548
intro 3549
imp 1567 1054
all 3551
all 3552
imp 3553 1586
imp 3554 89
imp 3555 89
imp 255 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
spec 56 1 1778
* 117 132
s 3566
+ 3567 1
= 3568 1572
imp 3569 89
all 3570
imp 3571 89
+ 1577 3566
= 17 3573
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
imp 3572 3578
imp 3579 89
imp 3580 89
imp 3553 3581
imp 3582 89
imp 3583 89
imp 255 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 1081 3592
spec 924 1 1778
spec 923 0 3594
spec 3593 51 3595
spec 310 1 1778
mp 310 3596 3597
subst 3564 55 1 3565 3598
gen 3599
mp 1598 3550 3600
intro 3601
imp 2252 387
all 3603
imp 1873 729
all 3605
imp 3604 3606
imp 3606 3604
imp 3608 89
imp 3607 3609
imp 3610 89
imp 197 3611
imp 994 3612
imp 1298 1960
all 3614
spec 1507 17 1778
spec 3615 5 3616
spec 3613 1 3617
= 51 17
imp 3619 89
= 51 1
imp 3621 89
= 240 5
imp 3623 89
all 3624
imp 3625 89
imp 3622 3626
imp 351 3627
spec 215 51 1778
spec 3628 17 3629
= 0 17
imp 3631 89
= 2 117
imp 3633 89
all 3634
imp 3635 89
= 0 1
imp 3637 89
imp 3638 351
imp 102 3639
spec 215 0 1778
spec 3640 17 3641
spec 102 17 1778
mp 3636 3642 3643
subst 196 0 17 1778 2665
mp 932 1778 3645
intro 3646
mp 3632 3644 3647
mp 592 3630 3648
refl 51
law 3650
subst 1082 51 17 1778 3651
mp 1558 1778 3652
intro 3653
mp 3620 3649 3654
mp 1474 3618 3655
mp 197 3656 1778
mp 1503 1778 3657
intro 3658
= 17 198
imp 3660 89
all 3661
spec 203 5 1778
mp 1836 3663 1778
imp 2252 89
all 3665
imp 777 1315
all 3667
all 3668
imp 3669 871
imp 3670 89
imp 3671 89
imp 255 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
spec 1024 117 1778
spec 3683 17 3684
= 48 117
imp 3686 89
all 3687
imp 3688 89
spec 1513 17 1778
= 174 1345
imp 3691 89
all 3692
imp 3693 89
imp 3694 1530
all 3695
all 3696
s 657
* 3698 5
s 3699
= 759 3700
imp 3701 89
all 3702
imp 3703 89
* 1 3700
+ 3705 117
= 17 3706
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
imp 3704 3711
imp 3712 89
imp 3713 89
imp 3697 3714
imp 3715 89
imp 3716 89
imp 255 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 196
spec 1546 5 1778
spec 3726 1 3727
imp 3694 295
all 3729
all 3730
= 313 3700
imp 3732 89
all 3733
imp 3734 89
+ 3705 132
= 17 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3735 3741
imp 3742 89
imp 3743 89
imp 3731 3744
imp 3745 89
imp 3746 89
imp 255 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 610 1315
all 3756
all 3757
* 402 5
s 3759
= 313 3760
imp 3761 89
all 3762
imp 3763 89
* 1 3760
+ 3765 132
= 17 3766
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
imp 3764 3771
imp 3772 89
imp 3773 89
imp 3758 3774
imp 3775 89
imp 3776 89
imp 255 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
subst 3785 117 6 1778 1778
subst 3755 132 0 1778 3786
mp 1544 3728 3787
spec 1373 1 1778
mp 2252 3789 1778
subst 596 1 0 3788 3790
mp 3689 3690 3791
mp 932 1778 3792
mp 89 1778 3793
intro 3794
gen 3795
mp 3666 3685 3796
intro 3797
dne 3798
mp 89 1778 3799
intro 3800
gen 3801
mp 3662 3664 3802
intro 3803
dne 3804
intro 3805
dne 3806
intro 3807
mp 1499 1778 3808
imp 1873 89
all 3810
imp 3811 89
spec 1019 17 1778
spec 3812 1 3813
= 133 0
imp 3815 89
all 3816
imp 3817 89
spec 1551 117 1778
imp 1641 932
imp 1246 1661
all 3821
all 3822
imp 3823 1416
imp 3824 89
imp 3825 89
imp 255 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 1791
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 1436 1732
imp 1686 3840
imp 3841 89
imp 3839 3842
imp 3843 89
imp 3844 89
imp 1400 3845
imp 3846 89
imp 3847 89
imp 3820 3848
imp 3849 89
imp 3850 3820
imp 1923 1722
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 1687 1938
imp 1932 3857
imp 3858 89
imp 3856 3859
imp 3860 89
imp 3861 89
imp 1706 3862
imp 3863 89
imp 3864 89
imp 1892 3865
imp 3866 89
imp 3867 1892
all 3868
imp 2523 985
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 995 2535
imp 2489 3875
imp 3876 89
imp 3874 3877
imp 3878 89
imp 3879 89
imp 933 3880
imp 3881 89
imp 3882 89
imp 2508 3883
imp 3884 89
imp 3885 2508
all 3886
all 3887
spec 1556 132 1778
spec 3888 17 3889
spec 3869 5 3890
spec 3851 1 3891
mp 1493 3892 1778
= 8 51
imp 3894 89
all 3895
imp 3896 89
= 1 275
refl 132
law 3899
subst 3898 132 0 1778 3900
spec 102 51 1778
subst 3897 0 132 3901 3902
mp 1397 3893 3903
imp 3850 89
all 3905
imp 3906 89
imp 3867 89
all 3908
imp 3909 89
imp 3910 2727
spec 3911 5 1778
spec 3905 1 1778
mp 1493 3913 1778
intro 3914
mp 3907 3912 3915
subst 2727 5 0 3904 3916
mp 3818 3819 3917
mp 1399 1778 3918
mp 89 1778 3919
intro 3920
gen 3921
mp 1495 1778 3922
intro 3923
dne 3924
mp 89 1778 3925
intro 3926
gen 3927
mp 1780 3814 3928
intro 3929
dne 3930
intro 3931
dne 3932
intro 3933
mp 1500 3809 3934
intro 3935
mp 1503 1778 3936
intro 3937
= 1 117
refl 17
law 3940
subst 3939 17 0 1778 3941
spec 102 1 1778
subst 209 0 17 3942 3943
intro 3944
gen 3945
intro 3946
mp 1499 1778 3947
imp 2671 1070
imp 3949 89
imp 3950 89
imp 255 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 2299 1082
spec 1084 117 1778
spec 3960 1 3961
imp 610 953
all 3963
all 3964
imp 3965 3774
imp 3966 89
imp 3967 89
imp 255 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
subst 3976 17 0 1778 1778
mp 3959 3962 3977
subst 1974 1 51 3978 2077
spec 92 5 1778
subst 515 51 1 3979 3980
intro 3981
gen 3982
intro 3983
mp 1500 3948 3984
intro 3985
mp 1503 1778 3986
intro 3987
mp 1836 3938 3988
intro 3989
dne 3990
mp 1503 1778 3991
intro 3992
mp 995 3659 3993
intro 3994
dne 3995
intro 3996
intro 3997
gen 3998
gen 3999
gen 4000
mp 1563 3602 4001
intro 4002
mp 929 1778 1778
intro 4004
mp 1003 1778 1778
intro 4006
intro 4007
mp 1005 1778 4008
intro 4009
dne 4010
mp 1003 4005 4011
intro 4012
mp 990 1778 1778
intro 4014
intro 4015
mp 1005 1778 4016
intro 4017
dne 4018
mp 990 4013 4019
intro 4020
mp 1006 1778 1778
intro 4022
intro 4023
mp 1008 1778 4024
intro 4025
dne 4026
mp 1006 4021 4027
intro 4028
mp 933 1778 1778
intro 4030
intro 4031
mp 1008 1778 4032
intro 4033
dne 4034
mp 933 4029 4035
intro 4036
mp 1009 1778 1778
intro 4038
intro 4039
mp 1011 1778 4040
intro 4041
dne 4042
mp 1009 4037 4043
intro 4044
mp 931 1778 1778
intro 4046
intro 4047
mp 1011 1778 4048
intro 4049
dne 4050
mp 931 4045 4051
intro 4052
mp 1012 4053 1778
intro 4054
intro 4055
gen 4056
gen 4057
gen 4058
gen 4059
mp 1557 4003 4060
intro 4061
spec 219 1 1778
spec 218 0 4063
mp 1550 4064 1778
mp 102 4065 3943
intro 4066
gen 4067
mp 1552 4062 4068
intro 4069
imp 937 1530
all 4071
all 4072
imp 4073 972
imp 4074 89
imp 4075 89
imp 255 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
* 1 0
= 5 4085
imp 4086 89
imp 4084 4087
imp 4088 89
imp 4089 89
all 4090
imp 1246 1530
all 4092
all 4093
imp 4094 1416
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
imp 4105 4087
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 3725 4110
imp 4091 89
imp 1544 4112
all 4113
spec 1150 0 1778
spec 4114 5 4115
spec 4111 1 4116
mp 1544 4117 1778
mul0 1
law 4119
subst 2185 4085 0 4120 1778
intro 4121
mp 4086 1778 1778
intro 4123
intro 4124
mp 4088 1778 4125
intro 4126
dne 4127
mp 4086 4122 4128
intro 4129
mp 4084 1778 1778
intro 4131
intro 4132
mp 4088 1778 4133
intro 4134
dne 4135
mp 4084 4130 4136
intro 4137
mp 4089 4138 1778
mp 930 1778 4139
intro 4140
gen 4141
mp 4091 4118 4142
intro 4143
dne 4144
intro 4145
gen 4146
gen 4147
mp 1547 4070 4148
intro 4149
spec 49 1 1778
* 0 5
= 1 4152
refl 48
law 4154
subst 4153 48 5 1778 4155
subst 2185 48 0 4151 4156
mp 930 1778 4157
intro 4158
gen 4159
mp 1511 1778 4160
intro 4161
dne 4162
intro 4163
gen 4164
mp 1514 4150 4165
intro 4166
imp 3834 1790
all 4168
imp 2360 1661
all 4170
all 4171
imp 4172 2380
imp 4173 89
imp 4174 89
imp 255 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4183 471
all 4184
imp 4185 2774
imp 2774 4185
imp 4187 89
imp 4186 4188
imp 4189 89
imp 1732 4190
imp 4169 4191
imp 1436 4192
imp 1686 4193
imp 1923 1721
all 4195
imp 2789 1909
all 4197
all 4198
imp 4199 2809
imp 4200 89
imp 4201 89
imp 255 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 2740
all 4211
imp 4212 2830
imp 2830 4212
imp 4214 89
imp 4213 4215
imp 4216 89
imp 1938 4217
imp 4196 4218
imp 1687 4219
imp 1932 4220
all 4221
all 3528
imp 2846 2464
all 4224
all 4225
imp 4226 2866
imp 4227 89
imp 4228 89
imp 255 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 596
all 4238
imp 4239 2883
imp 2883 4239
imp 4241 89
imp 4240 4242
imp 4243 89
imp 2535 4244
imp 4223 4245
imp 995 4246
imp 2489 4247
all 4248
all 4249
imp 2588 596
all 4251
imp 4252 1378
imp 1378 4252
imp 4254 89
imp 4253 4255
imp 4256 89
imp 2639 4257
imp 2842 4258
imp 995 4259
imp 2597 4260
all 4261
all 4262
all 4263
spec 1391 132 1778
spec 4264 117 4265
spec 4250 17 4266
spec 4222 5 4267
spec 4194 1 4268
mp 1298 4269 1778
mp 995 4270 1778
imp 3850 4169
imp 3867 4196
all 4273
imp 3885 4223
all 4275
all 4276
spec 1464 132 1778
spec 4277 17 4278
spec 4274 5 4279
spec 4272 1 4280
mp 1493 4281 1778
mp 1331 4271 4282
imp 3850 3841
imp 3867 3858
all 4285
imp 3885 3876
all 4287
all 4288
spec 1469 132 1778
spec 4289 17 4290
spec 4286 5 4291
spec 4284 1 4292
mp 1493 4293 1778
mp 1298 4294 1778
mp 995 4295 1778
mp 1337 4283 4296
mp 1379 1778 1778
intro 4298
intro 4299
mp 1382 4297 4300
intro 4301
dne 4302
mp 1374 4303 1778
mp 1378 1778 4304
intro 4305
gen 4306
mp 1495 1778 4307
intro 4308
dne 4309
intro 4310
gen 4311
intro 4312
mp 1499 1778 4313
imp 2252 515
all 4315
mp 1380 1778 1778
intro 4317
intro 4318
mp 1382 4297 4319
intro 4320
dne 4321
mp 1378 4322 3916
mp 1374 1778 4323
intro 4324
gen 4325
mp 1495 1778 4326
intro 4327
dne 4328
mp 4316 1778 4329
intro 4330
gen 4331
mp 1780 3814 4332
intro 4333
dne 4334
intro 4335
mp 1500 4314 4336
intro 4337
intro 4338
intro 4339
gen 4340
gen 4341
gen 4342
mp 1508 4167 4343
intro 4344
mp 994 1778 1778
mp 995 4346 1778
intro 4347
mp 1003 4348 4011
intro 4349
mp 990 4350 4019
intro 4351
mp 1006 4352 4027
intro 4353
mp 933 4354 4035
intro 4355
mp 1009 4356 4043
intro 4357
mp 931 4358 4051
intro 4359
mp 1012 4360 1778
intro 4361
intro 4362
intro 4363
gen 4364
gen 4365
gen 4366
gen 4367
mp 1470 4345 4368
intro 4369
intro 3539
gen 4371
intro 4372
gen 4373
gen 4374
gen 4375
gen 4376
mp 1465 4370 4377
intro 4378
* 5 17
= 4380 132
imp 1403 1265
imp 4382 89
imp 4383 89
imp 255 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
= 313 1347
imp 4393 89
all 4394
imp 4395 89
+ 1352 132
= 17 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 4396 4402
imp 4403 89
imp 4404 89
imp 1664 4405
imp 4406 89
imp 4407 89
imp 255 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 1675 109
imp 4416 4417
= 313 2366
imp 4419 89
all 4420
imp 4421 89
+ 2371 132
= 17 4423
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 4422 4428
imp 4429 89
imp 4430 89
imp 2363 4431
imp 4432 89
imp 4433 89
imp 255 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 2391 109
imp 4442 4443
all 4444
imp 2512 1164
imp 4446 89
imp 4447 89
imp 255 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 2523 109
imp 4456 4457
all 4458
all 4459
spec 1180 275 1778
spec 4460 117 4461
spec 4445 1 4462
spec 4418 5 4463
mp 1427 4464 1778
mp 4392 4465 1778
subst 1676 1 5 4466 1778
intro 4467
mp 1429 1778 1778
intro 4469
intro 4470
mp 1431 1778 4471
intro 4472
dne 4473
mp 1429 4468 4474
intro 4475
mp 1427 1778 1778
intro 4477
intro 4478
mp 1431 1778 4479
intro 4480
dne 4481
mp 1427 4476 4482
intro 4483
mp 1432 4484 1778
mp 4381 1778 4485
intro 4486
gen 4487
mp 1434 1778 4488
intro 4489
dne 4490
intro 4491
mp 1443 1778 1778
intro 4493
intro 4494
mp 1445 1778 4495
intro 4496
dne 4497
mp 1443 4492 4498
intro 4499
mp 1435 1778 1778
intro 4501
intro 4502
mp 1445 1778 4503
intro 4504
dne 4505
mp 1435 4500 4506
intro 4507
mp 1446 1778 1778
intro 4509
intro 4510
mp 1448 1778 4511
intro 4512
dne 4513
mp 1446 4508 4514
intro 4515
mp 1400 1778 1778
intro 4517
intro 4518
mp 1448 1778 4519
intro 4520
dne 4521
mp 1400 4516 4522
intro 4523
mp 1449 1778 1778
intro 4525
intro 4526
mp 1451 1778 4527
intro 4528
dne 4529
mp 1449 4524 4530
intro 4531
mp 1398 1778 1778
intro 4533
intro 4534
mp 1451 1778 4535
intro 4536
dne 4537
mp 1398 4532 4538
intro 4539
mp 1452 4540 1778
intro 4541
intro 4542
gen 4543
gen 4544
gen 4545
gen 4546
gen 4547
mp 1459 4379 4548
intro 4549
imp 1329 89
all 4551
imp 777 1661
all 4553
all 4554
imp 4555 871
imp 4556 89
imp 4557 89
imp 255 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
spec 1024 132 1778
spec 4569 5 4570
imp 4183 89
all 4572
imp 777 1909
all 4574
all 4575
imp 4576 871
imp 4577 89
imp 4578 89
imp 255 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
spec 1024 275 1778
spec 4590 132 4591
* 17 618
* 4593 1
= 4594 275
imp 4595 89
all 4596
imp 4597 89
* 17 117
= 4594 4599
imp 4600 89
all 4601
imp 4602 89
* 117 784
* 4604 1
= 4605 153
imp 4606 89
all 4607
imp 4608 89
imp 4609 2534
imp 995 4610
* 151 1
* 132 5
= 4612 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 1029
imp 1436 4618
all 4619
spec 1293 5 1778
spec 4620 611 4621
spec 4611 17 4622
= 275 1
subst 3179 5 0 1778 3261
spec 49 17 1778
subst 3264 0 5 4625 4626
= 1 4599
refl 4380
law 4629
subst 4628 4380 132 1778 4630
subst 4624 4380 0 4627 4631
mp 1643 1778 4632
intro 4633
mp 1836 4623 4634
= 4605 5
imp 4636 89
all 4637
imp 4638 89
subst 4639 132 4380 4631 1778
mp 4603 4635 4640
mp 2403 1778 4641
intro 4642
= 4594 5
imp 4644 89
all 4645
imp 4646 89
= 4605 17
imp 4648 89
all 4649
imp 4650 89
imp 1029 4639
imp 4651 4652
* 132 817
* 4654 1
= 4655 17
imp 4656 89
all 4657
imp 4658 89
= 4655 5
imp 4660 89
all 4661
imp 4662 89
imp 1029 4663
imp 4659 4664
all 4665
spec 1037 1039 1778
spec 4666 1 4667
spec 4653 132 4668
= 174 2364
imp 4670 89
all 4671
imp 4672 89
imp 4673 1661
all 4674
all 4675
s 4654
+ 4677 1
s 883
* 4679 5
s 4680
= 4678 4681
imp 4682 89
all 4683
imp 4684 89
* 1 4681
+ 4686 4654
= 17 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 4685 4692
imp 4693 89
imp 4694 89
imp 4676 4695
imp 4696 89
imp 4697 89
imp 255 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
= 313 611
imp 4707 89
all 4708
imp 4709 89
+ 657 1
= 4711 618
imp 4712 89
all 4713
imp 4714 89
= 174 2793
imp 4716 89
all 4717
imp 4718 89
imp 4719 1909
all 4720
all 4721
* 275 1299
s 4723
+ 4724 1
s 1345
* 4726 5
s 4727
= 4725 4728
imp 4729 89
all 4730
imp 4731 89
* 1 4728
+ 4733 4723
= 17 4734
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
imp 4732 4739
imp 4740 89
imp 4741 89
imp 4722 4742
imp 4743 89
imp 4744 89
imp 255 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4210 4639
imp 4753 4754
imp 4715 4755
= 1975 784
imp 4757 89
all 4758
imp 4759 89
= 174 2850
imp 4761 89
all 4762
imp 4763 89
imp 4764 2464
all 4765
all 4766
s 2364
* 4768 5
s 4769
= 313 4770
imp 4771 89
all 4772
imp 4773 89
* 1 4770
+ 4775 132
= 17 4776
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
imp 4774 4781
imp 4782 89
imp 4783 89
imp 4767 4784
imp 4785 89
imp 4786 89
imp 255 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4237 1029
imp 4795 4796
imp 4760 4797
all 4798
+ 1345 1
= 4800 117
imp 4801 89
all 4802
imp 4803 89
s 1645
= 174 4805
imp 4806 89
all 4807
imp 4808 89
imp 4809 2574
all 4810
all 4811
s 2793
* 4813 5
s 4814
= 313 4815
imp 4816 89
all 4817
imp 4818 89
* 1 4815
+ 4820 132
= 17 4821
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
imp 4819 4826
imp 4827 89
imp 4828 89
imp 4812 4829
imp 4830 89
imp 4831 89
imp 255 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 2629 1029
imp 4840 4841
imp 4804 4842
all 4843
all 4844
imp 1246 2915
all 4846
all 4847
imp 4848 1265
imp 4849 89
imp 4850 89
imp 255 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 2929 1029
imp 4859 4860
imp 137 4861
all 4862
all 4863
all 4864
spec 1283 611 1778
spec 4865 402 4866
spec 4845 275 4867
spec 4799 1039 4868
spec 4756 1 4869
= 1637 132
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
spec 2980 117 2981
mp 4875 4876 1778
mp 4710 4870 4877
imp 3823 1265
imp 4879 89
imp 4880 89
imp 255 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 1341 1909
all 4890
all 4891
imp 4892 1361
imp 4893 89
imp 4894 89
imp 255 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
* 117 1299
s 4904
+ 4905 1
= 4906 4728
imp 4907 89
all 4908
imp 4909 89
+ 4733 4904
= 17 4911
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 4910 4916
imp 4917 89
imp 4918 89
imp 4722 4919
imp 4920 89
imp 4921 89
imp 255 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4903 4930
imp 777 2464
all 4932
all 4933
imp 4934 871
imp 4935 89
imp 4936 89
imp 255 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 887 2464
all 4946
all 4947
* 117 1645
s 4949
+ 4950 1
= 4951 896
imp 4952 89
all 4953
imp 4954 89
+ 901 4949
= 17 4956
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 4955 4961
imp 4962 89
imp 4963 89
imp 4948 4964
imp 4965 89
imp 4966 89
imp 255 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4945 4975
all 4976
spec 924 611 1778
spec 4977 117 4978
spec 4931 5 4979
mp 4889 4980 1778
mp 4706 4878 4981
mp 4183 4982 1778
mp 4647 4669 4983
spec 4211 1 1778
mp 4183 4985 1778
mp 471 4984 4986
mp 4598 4643 4987
intro 4988
imp 4903 1676
spec 4990 5 1778
mp 4889 4991 1778
mp 4381 4989 4992
mp 89 1778 4993
intro 4994
gen 4995
mp 4573 4592 4996
intro 4997
dne 4998
mp 89 1778 4999
intro 5000
gen 5001
mp 4552 4571 5002
intro 5003
dne 5004
intro 5005
dne 5006
intro 5007
mp 1379 1778 5008
imp 3834 89
all 5010
spec 4590 17 4591
= 70 275
imp 5013 89
all 5014
imp 5015 89
= 996 17
imp 5017 89
all 5018
imp 5019 89
imp 1029 1000
imp 5020 5021
all 5022
spec 1037 5 1778
spec 5023 1 5024
spec 1035 132 5025
imp 4172 4431
imp 5027 89
imp 5028 89
imp 255 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
= 1887 275
imp 5038 89
all 5039
imp 5040 89
= 4711 2795
imp 5042 89
all 5043
imp 5044 89
+ 2800 275
= 17 5046
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
imp 5045 5051
imp 5052 89
imp 5053 89
imp 4199 5054
imp 5055 89
imp 5056 89
imp 255 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 4903 1033
imp 5065 5066
imp 5041 5067
= 2440 611
imp 5069 89
all 5070
imp 5071 89
= 313 2852
imp 5073 89
all 5074
imp 5075 89
+ 2857 132
= 17 5077
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
imp 5076 5082
imp 5083 89
imp 5084 89
imp 4226 5085
imp 5086 89
imp 5087 89
imp 255 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 2360 2464
all 5097
all 5098
imp 5099 2380
imp 5100 89
imp 5101 89
imp 255 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 5110 1029
imp 5096 5111
imp 5072 5112
all 5113
= 2552 117
imp 5115 89
all 5116
imp 5117 89
= 174 2448
imp 5119 89
all 5120
imp 5121 89
imp 5122 2574
all 5123
all 5124
* 4805 5
s 5126
= 313 5127
imp 5128 89
all 5129
imp 5130 89
* 1 5127
+ 5132 132
= 17 5133
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 5131 5138
imp 5139 89
imp 5140 89
imp 5125 5141
imp 5142 89
imp 5143 89
imp 255 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 4841
imp 5118 5153
all 5154
all 5155
spec 4865 275 4866
spec 5156 117 5157
spec 5114 5 5158
spec 5068 1 5159
mp 4874 5160 1778
mp 5037 5161 1778
mp 3834 5162 1778
mp 1029 5026 5163
spec 469 17 1778
spec 4990 1 1778
mp 3834 5166 1778
mp 1429 5165 5167
intro 5168
mp 471 5164 5169
mp 5016 1778 5170
intro 5171
gen 5172
mp 5011 5012 5173
intro 5174
dne 5175
intro 5176
gen 5177
intro 5178
mp 1380 5009 5179
intro 5180
intro 5181
intro 5182
intro 5183
intro 5184
gen 5185
gen 5186
gen 5187
gen 5188
gen 5189
mp 1392 4550 5190
intro 5191
spec 362 1 1778
= 132 198
imp 5194 89
all 5195
spec 203 117 1778
mp 1436 5197 1778
= 153 17
* 153 198
= 5200 225
* 151 198
* 117 198
= 5202 5203
= 151 117
imp 5204 5205
* 1204 198
= 5207 226
= 1204 5
imp 5208 5209
all 5210
spec 234 153 1778
spec 5211 17 5212
spec 5206 1 5213
= 4612 360
* 151 275
= 5216 1
* 132 117
* 5218 5
* 17 132
* 275 132
* 5221 17
= 5222 1
* 1 275
= 1332 5224
spec 66 132 1778
spec 5225 17 5226
subst 5223 151 5220 5227 1778
* 5 3566
= 1 5222
* 3566 5
* 132 275
* 5232 17
= 5233 1
* 5 132
* 117 5235
* 17 275
* 132 5237
= 5238 1
* 5 117
* 5240 132
* 5220 1
* 17 996
= 5242 5243
* 153 1
* 117 59
= 5245 5246
all 5247
spec 86 5 1778
spec 5248 117 5249
spec 5244 132 5250
* 153 132
= 5216 5224
= 996 3300
spec 66 117 1778
spec 5254 5 5255
refl 5252
law 5257
subst 5253 153 5240 5256 5258
= 1 5216
* 132 70
= 4612 5261
* 275 5
* 5263 1
* 275 59
= 5264 5265
all 5266
spec 86 117 1778
spec 5267 5 5268
spec 5262 132 5269
subst 5260 5252 5236 5270 5258
subst 5239 5252 5241 5259 5271
subst 5239 5241 5229 5251 5272
* 117 4613
* 275 17
* 132 5275
= 5276 996
spec 5225 5 5226
refl 5274
law 5279
subst 5277 4613 5235 5278 5280
* 5232 1
* 132 1332
= 5282 5283
spec 5267 132 5268
spec 5284 5 5285
subst 5234 5274 5236 5281 5286
subst 5234 5236 5229 5273 5287
= 5222 1428
spec 5225 117 5226
refl 5219
law 5291
subst 5289 5218 3566 5290 5292
subst 5223 5231 5229 5288 5293
subst 5230 5219 5229 5294 5292
subst 5217 5241 5229 5251 5259
subst 5217 5229 5219 5295 5296
subst 5217 5219 5220 5228 5297
subst 5215 132 198 1778 5298
mp 5201 5214 5299
mp 5199 1778 5300
intro 5301
gen 5302
mp 5196 5198 5303
intro 5304
dne 5305
mp 1026 5193 5306
intro 5307
mp 364 1778 5308
intro 5309
gen 5310
mp 1288 1778 5311
intro 5312
dne 5313
intro 5314
intro 5315
gen 5316
gen 5317
gen 5318
mp 1294 5192 5319
intro 5320
spec 4590 1 4591
= 4711 1347
imp 5323 89
all 5324
imp 5325 89
+ 1352 275
= 17 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 5326 5332
imp 5333 89
imp 5334 89
imp 1664 5335
imp 5336 89
imp 5337 89
imp 255 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
* 611 117
s 5347
+ 5348 1
= 5349 1347
imp 5350 89
all 5351
imp 5352 89
+ 1352 5347
= 17 5354
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
imp 5353 5359
imp 5360 89
imp 5361 89
imp 1664 5362
imp 5363 89
imp 5364 89
imp 255 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
* 618 132
s 5374
+ 5375 1
= 5376 2366
imp 5377 89
all 5378
imp 5379 89
+ 2371 5374
= 17 5381
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
imp 5380 5386
imp 5387 89
imp 5388 89
imp 2363 5389
imp 5390 89
imp 5391 89
imp 255 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
= 4613 1
imp 2391 5401
imp 5400 5402
= 313 2795
imp 5404 89
all 5405
imp 5406 89
+ 2800 132
= 17 5408
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
imp 5407 5413
imp 5414 89
imp 5415 89
imp 2792 5416
imp 5417 89
imp 5418 89
imp 255 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 2820 109
imp 5427 5428
all 5429
imp 2618 1164
imp 5431 89
imp 5432 89
imp 255 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 2629 109
imp 5441 5442
all 5443
all 5444
spec 1180 611 1778
spec 5445 132 5446
spec 5430 360 5447
spec 5403 17 5448
imp 610 1909
all 5450
all 5451
= 5376 3760
imp 5453 89
all 5454
imp 5455 89
+ 3765 5374
= 17 5457
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 5456 5462
imp 5463 89
imp 5464 89
imp 5452 5465
imp 5466 89
imp 5467 89
imp 255 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
+ 1645 618
= 174 5477
imp 5478 89
all 5479
imp 5480 89
imp 5481 1909
all 5482
all 5483
* 618 117
s 5485
+ 5486 1
+ 817 275
s 5488
* 5489 5
s 5490
= 5487 5491
imp 5492 89
all 5493
imp 5494 89
* 1 5491
+ 5496 5485
= 17 5497
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 5495 5502
imp 5503 89
imp 5504 89
imp 5484 5505
imp 5506 89
imp 5507 89
imp 255 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 1923 5516
+ 1893 611
= 174 5518
imp 5519 89
all 5520
imp 5521 89
imp 5522 2464
all 5523
all 5524
* 784 117
s 5526
+ 5527 1
+ 1299 132
s 5529
* 5530 5
s 5531
= 5528 5532
imp 5533 89
all 5534
imp 5535 89
* 1 5532
+ 5537 5526
= 17 5538
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
imp 5536 5543
imp 5544 89
imp 5545 89
imp 5525 5546
imp 5547 89
imp 5548 89
imp 255 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 4945 5557
all 5558
= 1975 2366
imp 5560 89
all 5561
imp 5562 89
+ 2371 611
= 17 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 5563 5569
imp 5570 89
imp 5571 89
imp 4172 5572
imp 5573 89
imp 5574 89
imp 255 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 777 2574
all 5584
all 5585
imp 5586 871
imp 5587 89
imp 5588 89
imp 255 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
+ 2448 611
= 174 5598
imp 5599 89
all 5600
imp 5601 89
imp 5602 2574
all 5603
all 5604
+ 1645 132
s 5606
* 5607 5
s 5608
= 1206 5609
imp 5610 89
all 5611
imp 5612 89
* 1 5609
+ 5614 1204
= 17 5615
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
imp 5613 5620
imp 5621 89
imp 5622 89
imp 5605 5623
imp 5624 89
imp 5625 89
imp 255 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5597 5634
all 5635
all 5636
imp 4210 5637
imp 777 2915
all 5639
all 5640
imp 5641 871
imp 5642 89
imp 5643 89
imp 255 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 1200 2915
all 5653
all 5654
imp 5655 1224
imp 5656 89
imp 5657 89
imp 255 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5652 5666
all 5667
all 5668
imp 4945 5669
all 5670
spec 1241 611 1778
spec 5671 275 5672
spec 5638 117 5673
mp 5583 5674 1778
spec 5559 5 5675
spec 5517 1 5676
mp 4566 5677 1778
subst 5476 574 132 1778 5678
mp 5373 5449 5679
mp 5346 5680 1778
= 360 360
= 996 4613
imp 5683 89
spec 5684 1 1778
refl 360
law 5686
mp 5682 5685 5687
intro 5688
subst 1336 360 17 5681 5689
mp 2310 1778 5690
intro 5691
gen 5692
mp 4568 5322 5693
intro 5694
dne 5695
mp 364 1778 5696
intro 5697
gen 5698
mp 136 1778 5699
intro 5700
dne 5701
intro 5702
intro 5703
intro 5704
gen 5705
gen 5706
gen 5707
gen 5708
gen 5709
mp 1284 5321 5710
intro 5711
imp 887 953
all 5713
all 5714
imp 5715 1098
imp 5716 89
imp 5717 89
imp 255 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
+ 784 883
= 174 5727
imp 5728 89
all 5729
imp 5730 89
imp 5731 953
all 5732
all 5733
+ 611 312
s 5735
* 5736 5
s 5737
= 1206 5738
imp 5739 89
all 5740
imp 5741 89
* 1 5738
+ 5743 1204
= 17 5744
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
imp 5742 5749
imp 5750 89
imp 5751 89
imp 5734 5752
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
imp 5726 5763
all 5764
imp 1237 5765
all 5766
+ 618 0
= 174 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 1125
all 5773
all 5774
s 5218
+ 5776 1
+ 275 0
s 5778
* 5779 5
s 5780
= 5777 5781
imp 5782 89
all 5783
imp 5784 89
* 1 5781
+ 5786 5218
= 17 5787
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
imp 5785 5792
imp 5793 89
imp 5794 89
imp 5775 5795
imp 5796 89
imp 5797 89
imp 255 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 3959 5806
all 5807
ind 1237
+ 784 0
= 174 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 953
all 5815
all 5816
+ 611 0
s 5818
* 5819 5
s 5820
= 759 5821
imp 5822 89
all 5823
imp 5824 89
* 1 5821
+ 5826 117
= 17 5827
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
imp 5825 5832
imp 5833 89
imp 5834 89
imp 5817 5835
imp 5836 89
imp 5837 89
imp 255 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
= 1 69
= 70 17
mp 3959 3962 1778
subst 1974 1 51 5849 2077
spec 53 5 1778
subst 5848 51 1 5850 5851
refl 59
law 5853
subst 5847 59 5 5852 5854
= 4711 3760
imp 5856 89
all 5857
imp 5858 89
+ 3765 275
= 17 5860
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 5859 5865
imp 5866 89
imp 5867 89
imp 3965 5868
imp 5869 89
imp 5870 89
imp 255 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
+ 17 0
+ 117 0
= 1 5881
add0 17
law 5883
refl 5880
law 5885
subst 5882 5880 17 5884 5886
subst 5879 17 5880 5887 1778
subst 5846 5 59 5855 5888
intro 5889
gen 5890
mp 5808 5809 5891
= 5 5224
imp 5893 89
imp 1329 5894
imp 5895 89
imp 5896 89
all 5897
imp 3694 1315
all 5899
all 5900
imp 5901 3714
imp 5902 89
imp 5903 89
imp 255 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
* 1 611
= 5 5913
imp 5914 89
imp 3834 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 5912 5920
imp 887 1661
all 5922
all 5923
imp 5924 1098
imp 5925 89
imp 5926 89
imp 255 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
* 1 618
= 5 5936
imp 5937 89
imp 1923 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5935 5943
all 5944
spec 1150 132 1778
spec 5945 5 5946
spec 5921 1 5947
mp 5726 5948 1778
+ 817 1345
= 174 5950
imp 5951 89
all 5952
imp 5953 89
imp 5954 1315
all 5955
all 5956
* 611 132
s 5958
+ 5959 1
+ 618 657
s 5961
* 5962 5
s 5963
= 5960 5964
imp 5965 89
all 5966
imp 5967 89
* 1 5964
+ 5969 5958
= 17 5970
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 5968 5975
imp 5976 89
imp 5977 89
imp 5957 5978
imp 5979 89
imp 5980 89
imp 255 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
+ 1299 2364
= 174 5990
imp 5991 89
all 5992
imp 5993 89
imp 5994 1661
all 5995
all 5996
s 5727
* 5998 5
s 5999
= 759 6000
imp 6001 89
all 6002
imp 6003 89
* 1 6000
+ 6005 117
= 17 6006
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
imp 6004 6011
imp 6012 89
imp 6013 89
imp 5997 6014
imp 6015 89
imp 6016 89
imp 255 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
* 360 275
* 4613 611
= 6027 1
* 117 5224
* 132 1039
= 6030 996
subst 3179 5 5224 1778 3261
refl 6029
law 6033
subst 6031 5224 5 6032 6034
* 1 891
= 1 6030
= 6030 1
* 1140 275
* 5235 1
* 5 996
= 6040 6041
spec 86 1 1778
spec 85 117 6043
spec 6042 275 6044
= 6027 5913
spec 5254 1 5255
refl 6026
law 6048
subst 6046 360 1140 6047 6049
= 1 6027
* 4613 1
* 132 59
= 6052 6053
spec 5267 1 5268
spec 6054 275 6055
subst 6051 6026 6029 6056 6049
subst 6038 6026 6039 6050 6057
subst 6038 6039 6036 6045 6058
subst 6037 6029 6036 6059 6034
subst 6028 6039 6036 6045 6050
subst 6028 6036 6029 6060 6061
subst 6028 6029 153 6035 6062
imp 610 1661
all 6064
all 6065
* 5374 817
s 6067
+ 6068 1
= 6069 3760
imp 6070 89
all 6071
imp 6072 89
+ 3765 6067
= 17 6074
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
imp 6073 6079
imp 6080 89
imp 6081 89
imp 6066 6082
imp 6083 89
imp 6084 89
imp 255 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
s 138
+ 132 173
+ 275 117
s 6096
= 6097 1
+ 17 132
+ 51 6099
+ 275 402
= 1 6101
= 6101 1
+ 51 17
+ 132 6104
+ 51 117
+ 275 6106
= 6107 1
+ 51 138
+ 51 6096
= 6110 318
+ 1 275
= 1393 6112
spec 15 132 1778
spec 6113 17 6114
refl 6109
law 6116
subst 6111 138 6099 6115 6117
+ 275 318
+ 51 1393
= 6119 6120
+ 611 8
+ 5 1637
= 6122 6123
all 6124
spec 34 132 1778
spec 6125 51 6126
spec 6121 17 6127
subst 6108 6109 6100 6118 6128
= 6101 1393
= 402 1
+ 17 51
+ 1 117
= 118 6133
spec 15 17 1778
spec 6134 51 6135
+ 117 51
= 1 6137
= 6137 1
s 5880
s 5881
= 6141 198
refl 6140
law 6143
subst 6142 5880 17 5884 6144
addS 17 0
law 6146
subst 6139 6140 173 6145 6147
refl 6132
law 6149
subst 6138 6132 173 6148 6150
subst 6131 6132 6104 6136 6151
refl 6095
law 6153
subst 6130 173 6104 6152 6154
subst 6103 6105 6100 6129 6155
subst 6102 6095 6100 6156 6154
+ 6099 51
+ 117 275
+ 6159 51
= 6160 1
+ 51 132
+ 17 6162
+ 117 318
+ 51 118
= 6164 6165
+ 132 8
+ 5 133
= 6167 6168
all 6169
spec 34 17 1778
spec 6170 51 6171
spec 6166 132 6172
+ 132 51
+ 17 6174
+ 275 51
+ 117 6176
= 6177 118
spec 6113 51 6114
refl 6175
law 6180
subst 6178 6174 6162 6179 6181
+ 6159 1
+ 117 1393
= 6183 6184
+ 132 5
+ 6186 1
= 6187 6167
all 6188
spec 23 17 1778
spec 6189 132 6190
spec 6185 51 6191
subst 6161 6175 6163 6182 6192
subst 6161 6163 6100 6173 6193
s 6099
= 1 6160
+ 6099 0
s 6197
+ 6159 0
s 6199
= 6200 198
add0 6099
law 6202
refl 6198
law 6204
subst 6201 6197 6099 6203 6205
addS 6099 0
law 6207
subst 6161 6198 6195 6206 6208
refl 6158
law 6210
subst 6196 6158 6195 6209 6211
= 6097 198
refl 6094
law 6214
subst 6213 138 6099 6115 6215
subst 6098 6195 6158 6212 6216
subst 6098 6158 6100 6194 6217
subst 6098 6100 6095 6157 6218
+ 817 618
= 174 6220
imp 6221 89
all 6222
imp 6223 89
imp 6224 1315
all 6225
all 6226
+ 618 275
s 6228
* 6229 5
s 6230
= 5349 6231
imp 6232 89
all 6233
imp 6234 89
* 1 6231
+ 6236 5347
= 17 6237
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 6235 6242
imp 6243 89
imp 6244 89
imp 6227 6245
imp 6246 89
imp 6247 89
imp 255 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
+ 1299 784
= 174 6257
imp 6258 89
all 6259
imp 6260 89
imp 6261 1661
all 6262
all 6263
s 1196
* 6265 5
s 6266
= 759 6267
imp 6268 89
all 6269
imp 6270 89
* 1 6267
+ 6272 117
= 17 6273
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
imp 6271 6278
imp 6279 89
imp 6280 89
imp 6264 6281
imp 6282 89
imp 6283 89
imp 255 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
s 6257
= 174 6293
imp 6294 89
all 6295
imp 6296 89
imp 6297 1661
all 6298
all 6299
* 117 817
s 6301
+ 6302 1
s 6265
* 6304 5
s 6305
= 6303 6306
imp 6307 89
all 6308
imp 6309 89
* 1 6306
+ 6311 6301
= 17 6312
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
imp 6310 6317
imp 6318 89
imp 6319 89
imp 6300 6320
imp 6321 89
imp 6322 89
imp 255 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6292 6331
imp 887 1909
all 6333
all 6334
= 4906 896
imp 6336 89
all 6337
imp 6338 89
+ 901 4904
= 17 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 6339 6345
imp 6346 89
imp 6347 89
imp 6335 6348
imp 6349 89
imp 6350 89
imp 255 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 4587 6359
all 6360
spec 924 275 1778
spec 6361 138 6362
spec 6332 360 6363
= 5487 6267
imp 6365 89
all 6366
imp 6367 89
+ 6272 5485
= 17 6369
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
imp 6368 6374
imp 6375 89
imp 6376 89
imp 6264 6377
imp 6378 89
imp 6379 89
imp 255 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 3834 6388
spec 6389 1 1778
mp 1329 6390 1778
mp 6256 6364 6391
subst 6093 6094 6095 6219 6392
subst 6025 6026 153 6063 6393
intro 6394
mp 5893 1778 1778
intro 6396
intro 6397
mp 5895 1778 6398
intro 6399
dne 6400
mp 5893 6395 6401
intro 6402
mp 1329 1778 1778
intro 6404
intro 6405
mp 5895 1778 6406
intro 6407
dne 6408
mp 1329 6403 6409
intro 6410
mp 5896 6411 1778
mp 5989 1778 6412
intro 6413
gen 6414
mp 5898 5949 6415
intro 6416
dne 6417
intro 6418
gen 6419
intro 6420
gen 6421
mp 5767 5892 6422
intro 6423
gen 6424
gen 6425
gen 6426
mp 1242 5712 6427
intro 6428
imp 3694 1125
all 6430
all 6431
imp 6432 3744
imp 6433 89
imp 6434 89
imp 255 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 6432 3714
imp 6444 89
imp 6445 89
imp 255 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6454 109
imp 6443 6455
all 6456
all 6457
imp 1179 6458
all 6459
imp 259 867
all 6461
all 6462
= 313 242
imp 6464 89
all 6465
imp 6466 89
+ 247 132
= 17 6468
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
imp 6467 6473
imp 6474 89
imp 6475 89
imp 6463 6476
imp 6477 89
imp 6478 89
imp 255 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6463 1070
imp 6488 89
imp 6489 89
imp 255 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 6498 109
imp 6487 6499
all 6500
all 6501
ind 1179
imp 3959 1082
spec 1084 17 1778
spec 6504 1 6505
mp 6498 6506 1778
subst 1974 1 51 6507 2077
spec 6504 5 6505
mp 6487 6509 1778
subst 2185 51 1 6508 6510
intro 6511
intro 6512
gen 6513
gen 6514
mp 6502 6503 6515
= 17 3300
imp 6517 89
imp 2252 6518
imp 6519 89
imp 6520 89
all 6521
imp 4673 953
all 6523
all 6524
= 759 4681
imp 6526 89
all 6527
imp 6528 89
+ 4686 117
= 17 6530
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 6529 6535
imp 6536 89
imp 6537 89
imp 6525 6538
imp 6539 89
imp 6540 89
imp 255 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 1372 5894
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6549 6554
imp 887 1315
all 6556
all 6557
imp 6558 1098
imp 6559 89
imp 6560 89
imp 255 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 1720 5915
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6569 6574
all 6575
spec 1150 117 1778
spec 6576 17 6577
spec 6555 5 6578
mp 6443 6579 1778
= 17 5224
imp 6581 89
imp 1372 6582
imp 6583 89
imp 6584 89
all 6585
= 313 4681
imp 6587 89
all 6588
imp 6589 89
+ 4686 132
= 17 6591
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
imp 6590 6596
imp 6597 89
imp 6598 89
imp 6525 6599
imp 6600 89
imp 6601 89
imp 255 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 4719 1315
all 6611
all 6612
= 759 4728
imp 6614 89
all 6615
imp 6616 89
+ 4733 117
= 17 6618
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
imp 6617 6623
imp 6624 89
imp 6625 89
imp 6613 6626
imp 6627 89
imp 6628 89
imp 255 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
imp 4183 5915
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6637 6642
spec 5945 117 5946
spec 6643 5 6644
mp 6610 6645 1778
= 117 17
* 17 611
= 6648 1
mp 6581 1778 1778
intro 6650
intro 6651
mp 6583 1778 6652
intro 6653
dne 6654
subst 3939 17 5224 6655 3941
= 6648 5913
imp 1344 4405
imp 6658 89
imp 6659 89
imp 255 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
= 4711 2366
imp 6669 89
all 6670
imp 6671 89
+ 2371 275
= 17 6673
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
imp 6672 6678
imp 6679 89
imp 6680 89
imp 4172 6681
imp 6682 89
imp 6683 89
imp 255 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 4183 2185
imp 6692 6693
imp 4199 5416
imp 6695 89
imp 6696 89
imp 255 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 4210 109
imp 6705 6706
all 6707
spec 6708 5 1778
spec 6694 1 6709
= 117 276
imp 6711 89
imp 6668 6712
mp 6668 1778 1778
intro 6714
intro 6715
mp 6713 1778 6716
intro 6717
dne 6718
mp 6668 6710 6719
mp 1372 1778 1778
intro 6721
intro 6722
mp 6583 1778 6723
intro 6724
dne 6725
mp 1372 6720 6726
refl 276
law 6728
subst 6657 5 1 6727 6729
subst 6649 5224 17 6656 6730
mp 6711 1778 1778
intro 6732
intro 6733
mp 6713 1778 6734
intro 6735
dne 6736
subst 2732 276 17 6731 6737
mp 6647 1778 6738
intro 6739
gen 6740
mp 6586 6646 6741
intro 6742
dne 6743
mp 37 1778 6744
intro 6745
gen 6746
mp 6522 6580 6747
intro 6748
dne 6749
intro 6750
intro 6751
gen 6752
gen 6753
intro 6754
gen 6755
mp 6460 6516 6756
gen 6757
mp 1181 6429 6758
intro 6759
imp 6522 89
= 117 5224
imp 6762 89
imp 1372 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
* 657 17
s 6769
= 7 6770
imp 6771 89
all 6772
imp 6773 89
* 1 6770
+ 6775 5
= 117 6776
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
imp 6774 6781
imp 6782 89
imp 6783 89
all 6784
= 275 267
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 265 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
all 6795
spec 439 5 1778
spec 6796 1 6797
spec 437 117 6798
= 132 5913
imp 6800 89
imp 4183 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
spec 6804 1 1778
= 132 248
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
imp 246 6812
imp 6813 89
= 611 267
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
imp 265 6819
imp 6820 89
= 611 945
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
imp 944 6826
imp 6827 89
imp 6821 6828
imp 1246 6829
all 6830
all 6831
= 174 1251
imp 6833 89
all 6834
imp 6835 89
+ 1256 17
= 132 6837
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
imp 6836 6842
imp 6843 89
imp 6844 89
imp 6832 6845
imp 6846 89
imp 6847 89
imp 6814 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
spec 1370 17 1778
s 2683
= 240 6855
imp 6856 89
all 6857
imp 6858 89
* 1 6855
+ 6860 51
= 117 6861
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
imp 6859 6866
imp 6867 89
* 279 132
s 6869
= 1112 6870
imp 6871 89
all 6872
imp 6873 89
* 1 6870
+ 6875 1110
= 275 6876
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
imp 6874 6881
imp 6882 89
imp 841 6883
imp 937 6884
all 6885
all 6886
imp 6887 6784
imp 6888 89
imp 6889 89
imp 6868 6890
imp 6891 89
spec 6851 5 1778
mp 6868 1778 1778
= 759 2364
imp 6895 89
all 6896
imp 6897 89
= 7 483
imp 6899 89
all 6900
imp 6901 89
* 1 483
+ 6903 5
= 611 6904
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
imp 6902 6909
imp 6910 89
s 402
* 6912 275
s 6913
= 940 6914
imp 6915 89
all 6916
imp 6917 89
* 1 6914
+ 6919 938
= 611 6920
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 6918 6925
imp 6926 89
imp 6911 6927
imp 6898 6928
* 279 611
s 6930
= 1302 6931
imp 6932 89
all 6933
imp 6934 89
* 1 6931
+ 6936 1300
= 618 6937
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 6935 6942
imp 6943 89
imp 627 6944
imp 4719 6945
all 6946
spec 6947 5 1778
spec 6929 1 6948
= 1887 1345
imp 6950 89
all 6951
imp 6952 89
= 759 784
imp 6954 89
all 6955
imp 6956 89
= 2440 5
imp 6958 89
all 6959
imp 6960 89
= 759 5
imp 6962 89
all 6963
imp 6964 89
imp 6961 6965
imp 6957 6966
= 313 17
imp 6968 89
all 6969
imp 6970 89
= 313 5
imp 6972 89
all 6973
imp 6974 89
imp 113 6975
imp 6971 6976
all 6977
spec 130 6 1778
spec 6978 611 6979
spec 6967 883 6980
mp 937 6981 1778
spec 107 611 1778
mp 6953 6982 6983
mp 3694 6949 6984
mp 841 6985 1778
intro 6986
intro 6987
gen 6988
gen 6989
mp 6887 1778 6990
mp 6783 6991 1778
intro 6992
mp 6889 6894 6993
intro 6994
mp 6892 6893 6995
intro 6996
mp 6853 6854 6997
intro 6998
mp 1372 1778 6999
* 3698 17
s 7001
= 1041 7002
imp 7003 89
all 7004
imp 7005 89
* 1 7002
+ 7007 1039
= 117 7008
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 7006 7013
imp 7014 89
= 313 7002
imp 7016 89
all 7017
imp 7018 89
+ 7007 132
= 117 7020
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 7019 7025
imp 7026 89
* 4679 117
s 7028
= 4711 7029
imp 7030 89
all 7031
imp 7032 89
* 1 7029
+ 7034 275
= 132 7035
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 7033 7040
imp 7041 89
= 7 7029
imp 7043 89
all 7044
imp 7045 89
+ 7034 5
= 132 7047
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
imp 7046 7052
imp 7053 89
imp 7054 2732
imp 7042 7055
* 4726 132
s 7057
= 174 7058
imp 7059 89
all 7060
imp 7061 89
* 1 7058
+ 7063 17
= 275 7064
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
imp 7062 7069
imp 7070 89
= 7 7058
imp 7072 89
all 7073
imp 7074 89
+ 7063 5
= 275 7076
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
imp 7075 7081
imp 7082 89
imp 7083 109
imp 7071 7084
all 7085
= 174 483
imp 7087 89
all 7088
imp 7089 89
+ 6903 17
= 611 7091
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
imp 7090 7096
imp 7097 89
imp 6911 109
imp 7098 7099
all 7100
all 7101
= 618 561
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
imp 559 7107
imp 7108 89
= 618 711
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 710 7114
imp 7115 89
imp 7116 109
imp 7109 7117
all 7118
all 7119
all 7120
spec 724 17 1778
spec 7121 5 7122
spec 7102 312 7123
spec 7086 117 7124
spec 7056 5224 7125
mp 7027 7126 1778
= 4711 657
imp 7128 89
all 7129
imp 7130 89
= 1975 883
imp 7132 89
all 7133
imp 7134 89
* 883 117
s 7136
= 7 7137
imp 7138 89
all 7139
imp 7140 89
* 1 7137
+ 7142 5
= 132 7143
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
imp 7141 7148
imp 7149 89
= 854 7029
imp 7151 89
all 7152
imp 7153 89
+ 7034 852
= 132 7155
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
imp 7154 7160
imp 7161 89
imp 7150 7162
imp 7135 7163
imp 3694 6884
all 7165
spec 7166 132 1778
spec 7164 1 7167
spec 97 312 1778
mp 7131 7168 7169
mp 6783 7170 1778
mp 7015 7127 7171
mp 6762 7000 7172
intro 7173
mp 6765 6807 7174
intro 7175
mp 6806 1778 7176
intro 7177
gen 7178
mp 6785 6799 7179
intro 7180
dne 7181
intro 7182
mp 1097 1778 1778
intro 7184
intro 7185
mp 1099 1778 7186
intro 7187
dne 7188
mp 1097 7183 7189
intro 7190
mp 890 1778 1778
intro 7192
intro 7193
mp 1099 1778 7194
intro 7195
dne 7196
mp 890 7191 7197
intro 7198
mp 1100 1778 1778
intro 7200
intro 7201
mp 1102 1778 7202
intro 7203
dne 7204
mp 1100 7199 7205
intro 7206
mp 255 1778 1778
intro 7208
intro 7209
mp 1102 1778 7210
intro 7211
dne 7212
mp 255 7207 7213
intro 7214
mp 1103 7215 1778
mp 6768 1778 7216
intro 7217
gen 7218
mp 1105 1778 7219
intro 7220
dne 7221
mp 6761 1778 7222
intro 7223
gen 7224
mp 1108 1778 7225
intro 7226
dne 7227
intro 7228
gen 7229
gen 7230
gen 7231
mp 1151 6760 7232
intro 7233
= 313 6855
imp 7235 89
all 7236
imp 7237 89
+ 6860 132
= 117 7239
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
imp 7238 7244
imp 7245 89
= 7 6855
imp 7247 89
all 7248
imp 7249 89
+ 6860 5
= 117 7251
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
imp 7250 7256
imp 7257 89
= 117 1
imp 7258 7259
imp 7246 7260
* 51 117
s 7262
= 174 7263
imp 7264 89
all 7265
imp 7266 89
* 1 7263
+ 7268 17
= 132 7269
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
imp 7267 7274
imp 7275 89
= 7 7263
imp 7277 89
all 7278
imp 7279 89
+ 7268 5
= 132 7281
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
imp 7280 7286
imp 7287 89
imp 7288 109
imp 7276 7289
all 7290
= 611 561
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
imp 559 7296
imp 7297 89
= 611 711
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 710 7303
imp 7304 89
imp 7305 109
imp 7298 7306
all 7307
all 7308
all 7309
spec 724 5 1778
spec 7310 1 7311
spec 722 0 7312
spec 7291 17 7313
spec 7261 51 7314
mp 1069 7315 1778
mp 255 7316 1778
intro 7317
mp 1069 1778 1778
intro 7319
intro 7320
mp 1071 1778 7321
intro 7322
dne 7323
mp 1069 7318 7324
intro 7325
mp 1057 1778 1778
intro 7327
intro 7328
mp 1071 1778 7329
intro 7330
dne 7331
mp 1057 7326 7332
intro 7333
mp 1072 1778 1778
intro 7335
intro 7336
mp 1074 1778 7337
intro 7338
dne 7339
mp 1072 7334 7340
intro 7341
mp 1074 1778 7210
intro 7343
dne 7344
mp 255 7342 7345
intro 7346
mp 1075 7347 1778
mp 1558 1778 7348
intro 7349
gen 7350
mp 1077 1778 7351
intro 7352
dne 7353
mp 1772 1778 7354
intro 7355
gen 7356
mp 1080 1778 7357
intro 7358
dne 7359
intro 7360
gen 7361
gen 7362
mp 1085 7234 7363
intro 7364
= 1332 117
imp 7366 89
all 7367
imp 7368 89
= 6053 17
spec 7367 59 1778
* 275 69
= 7372 1
* 5275 5
= 7374 1
= 7374 64
refl 6052
law 7377
subst 7376 4613 117 1778 7378
subst 7375 360 17 1778 7379
= 1 7374
* 5275 1
* 275 70
= 7382 7383
* 611 5
* 7385 1
* 611 59
= 7386 7387
all 7388
spec 86 132 1778
spec 7389 5 7390
spec 7384 1 7391
subst 7381 6052 6053 7392 7378
subst 7373 6052 17 7380 7393
mp 7370 7371 7394
intro 7395
mp 7369 1778 7396
intro 7397
gen 7398
mp 363 1778 7399
intro 7400
dne 7401
mp 5020 1778 7402
intro 7403
gen 7404
mp 363 1778 7405
intro 7406
dne 7407
intro 7408
intro 7409
gen 7410
gen 7411
gen 7412
mp 1038 7365 7413
intro 7414
imp 1109 89
all 7416
imp 7417 89
imp 1023 7418
all 7419
imp 1081 89
all 7421
imp 7422 89
ind 1023
spec 7421 51 1778
mp 310 7425 3597
intro 7426
mp 7423 7424 7427
imp 6454 89
all 7429
imp 7430 89
spec 7429 1428 1778
* 117 611
s 7433
+ 7434 1
= 7435 3700
imp 7436 89
all 7437
imp 7438 89
+ 3705 7433
= 17 7440
imp 7441 89
all 7442
imp 7443 89
imp 7444 89
imp 7439 7445
imp 7446 89
imp 7447 89
imp 6432 7448
imp 7449 89
imp 7450 89
imp 255 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 1139 7459
* 117 618
s 7461
+ 7462 1
= 7463 896
imp 7464 89
all 7465
imp 7466 89
+ 901 7461
= 17 7468
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
imp 7467 7473
imp 7474 89
imp 7475 89
imp 5715 7476
imp 7477 89
imp 7478 89
imp 255 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 1195 7487
all 7488
spec 924 17 1778
spec 7489 5 7490
spec 7460 1 7491
mp 882 7492 1778
mp 921 7432 7493
intro 7494
mp 7431 1778 7495
intro 7496
gen 7497
mp 1022 1778 7498
intro 7499
dne 7500
intro 7501
gen 7502
mp 7420 7428 7503
gen 7504
mp 1025 7415 7505
intro 7506
imp 1810 89
all 7508
imp 7509 89
imp 1743 89
all 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 2214 89
all 7517
imp 7518 89
spec 7514 5 1778
spec 7517 1 1778
mp 1012 7521 1778
intro 7522
mp 7519 7520 7523
intro 7524
mp 7516 1778 7525
intro 7526
gen 7527
mp 1014 1778 7528
intro 7529
dne 7530
mp 7510 1778 7531
intro 7532
gen 7533
mp 1017 1783 7534
intro 7535
dne 7536
gen 7537
gen 7538
mp 1020 7507 7539
intro 7540
imp 339 1781
all 7542
all 7543
= 7 6
imp 7545 89
all 7546
imp 7547 89
= 7 173
imp 7549 89
all 7550
imp 7551 89
imp 7552 1781
imp 339 3812
all 7554
spec 7555 198 1778
spec 7553 1 7556
spec 97 198 1778
mp 7548 7557 7558
gen 7559
intro 7560
all 7553
imp 7543 7562
all 7563
= 7 0
imp 7565 89
all 7566
imp 7567 89
imp 7568 1018
all 7569
ind 7543
spec 186 1 1778
imp 102 191
imp 259 7573
= 759 17
imp 7575 89
all 7576
imp 7577 89
imp 113 6965
imp 7578 7579
all 7580
spec 130 198 1778
spec 7581 0 7582
spec 7574 1 7583
mp 7568 7584 1778
mp 102 7585 3943
mp 185 7572 7586
intro 7587
dne 7588
intro 7589
gen 7590
mp 7570 7571 7591
imp 1609 89
imp 930 1611
imp 2299 2151
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 1836 1001
imp 994 7600
imp 7601 89
imp 7599 7602
imp 7603 89
imp 7604 89
imp 7594 7605
imp 7606 89
imp 7607 89
imp 2284 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
spec 1779 0 1778
imp 1609 1611
imp 196 1611
= 64 5
imp 7617 89
imp 3959 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 197 1621
imp 1474 7624
imp 7625 89
imp 7623 7626
imp 7627 89
imp 7628 89
imp 7616 7629
imp 7630 89
imp 7631 89
imp 7615 7632
imp 7633 89
spec 7611 1 1778
mp 7615 1778 2666
mp 7616 1778 2666
imp 6463 299
imp 7638 89
imp 7639 89
imp 255 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
imp 56 89
imp 7648 7649
imp 7650 89
spec 7621 51 1778
spec 310 17 1778
mp 7648 1778 7653
mp 56 7654 3565
intro 7655
mp 7651 7652 7656
intro 7657
mp 7623 1778 7658
mp 7625 7659 2698
intro 7660
mp 7628 7637 7661
intro 7662
mp 7631 7636 7663
intro 7664
mp 7634 7635 7665
intro 7666
mp 7613 7614 7667
intro 7668
mp 1781 1778 7669
intro 7670
imp 1720 1791
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 7676 3842
imp 7677 89
imp 7678 89
imp 1789 7679
imp 7680 89
imp 7681 89
imp 1705 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 1952 89
all 7691
imp 7692 89
imp 522 7693
spec 7694 1 1778
+ 242 1
= 7696 17
imp 7697 89
all 7698
imp 7699 89
= 7 242
imp 7701 89
all 7702
imp 7703 89
= 174 6855
imp 7705 89
all 7706
imp 7707 89
+ 6855 1
= 7709 5
imp 7710 89
all 7711
imp 7712 89
imp 7713 191
imp 7708 7714
s 55
spec 7581 7716 7582
spec 7715 5 7717
= 198 7716
= 6 1
imp 7720 191
spec 115 198 1778
spec 7721 7716 7722
= 1 242
= 242 1
+ 1 51
spec 15 1 1778
spec 14 51 7727
+ 5 51
= 1 7729
= 7729 1
+ 1 0
s 7732
+ 5 0
s 7734
= 7735 198
add0 1
law 7737
refl 7733
law 7739
subst 7736 7732 1 7738 7740
addS 1 0
law 7742
subst 7731 7733 198 7741 7743
refl 7726
law 7745
subst 7730 7726 198 7744 7746
= 242 198
refl 7716
law 7749
subst 7748 55 1 3565 7750
subst 7725 198 7726 7747 7751
subst 7725 7726 318 7728 7752
subst 7724 7716 318 7753 7750
subst 7720 7726 318 7728 7747
subst 7720 318 7716 7754 7755
mp 7719 7723 7756
mp 7704 7718 7757
+ 4613 1
= 7759 17
imp 7760 89
all 7761
imp 7762 89
= 7696 4613
imp 7764 89
all 7765
imp 7766 89
= 7709 5275
imp 7768 89
all 7769
imp 7770 89
+ 5275 1
= 7772 5
imp 7773 89
all 7774
imp 7775 89
imp 7776 7713
imp 7771 7777
+ 7263 1
= 7779 17
imp 7780 89
all 7781
imp 7782 89
= 7779 5
imp 7784 89
all 7785
imp 7786 89
imp 113 7787
imp 7783 7788
all 7789
spec 130 7716 1778
spec 7790 360 7791
spec 7778 5 7792
= 7709 5263
imp 7794 89
all 7795
imp 7796 89
imp 113 7797
imp 322 7798
imp 1298 7799
= 7709 7385
imp 7801 89
all 7802
imp 7803 89
imp 113 7804
imp 322 7805
imp 1686 7806
all 7807
= 7709 153
imp 7809 89
all 7810
imp 7811 89
imp 113 7812
imp 322 7813
imp 1474 7814
all 7815
all 7816
spec 334 51 1778
spec 7817 117 7818
spec 7808 1 7819
spec 7800 1 7820
imp 929 89
imp 2727 89
= 7 275
imp 7824 89
all 7825
imp 7826 89
imp 7823 7827
spec 341 117 1778
spec 7828 51 7829
mp 7822 7830 1778
mp 994 7821 7831
spec 3640 1 3641
mp 102 7833 3943
= 996 0
subst 1974 1 0 1778 2077
mul0 117
law 7837
subst 7835 0 1 7836 7838
= 1 4613
subst 7840 360 5 1778 5687
subst 2185 360 0 7839 7841
mp 930 1778 7842
intro 7843
subst 196 0 1 1778 2665
mp 196 7844 7845
intro 7846
mp 3638 7834 7847
mp 351 7832 7848
spec 97 1 1778
mp 97 7849 7850
mp 7767 7793 7851
imp 5401 7776
spec 115 360 1778
spec 7853 5 7854
mp 1030 7855 1778
mp 7763 7852 7856
mp 7700 7758 7857
mp 339 7695 7858
imp 3910 89
all 7860
imp 7861 89
imp 2523 2418
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 2399 2535
imp 2489 7868
imp 7869 89
imp 7867 7870
imp 7871 89
imp 7872 89
imp 2416 7873
imp 7874 89
imp 7875 89
imp 2508 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
imp 2629 2525
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 2490 2639
imp 2597 7890
imp 7891 89
imp 7889 7892
imp 7893 89
imp 7894 89
imp 2509 7895
imp 7896 89
imp 7897 89
imp 2615 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
= 402 0
imp 2444 7907
imp 2355 7907
imp 4719 2464
all 7910
all 7911
imp 7912 6626
imp 7913 89
imp 7914 89
imp 255 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
imp 7923 2418
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 7928 7870
imp 7929 89
imp 7930 89
imp 7909 7931
imp 7932 89
imp 7933 89
imp 7908 7934
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
spec 7904 173 1778
= 173 0
imp 1891 7941
imp 1643 7941
imp 4673 1909
all 7944
all 7945
imp 7946 6538
imp 7947 89
imp 7948 89
imp 255 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
= 1428 275
imp 7958 89
imp 7957 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 1687 3246
imp 1932 7965
imp 7966 89
imp 7964 7967
imp 7968 89
imp 7969 89
imp 7943 7970
imp 7971 89
imp 7972 89
imp 7942 7973
imp 7974 89
spec 7937 5 1778
mp 1891 1778 1778
intro 7977
dne 7978
intro 7979
mp 7942 1778 7980
mp 1643 1778 1778
intro 7982
dne 7983
intro 7984
mp 7943 1778 7985
imp 3694 1661
all 7987
all 7988
= 6303 3700
imp 7990 89
all 7991
imp 7992 89
+ 3705 6301
= 17 7994
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
imp 7993 7999
imp 8000 89
imp 8001 89
imp 7989 8002
imp 8003 89
imp 8004 89
imp 255 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
* 5913 5
= 8014 132
imp 8015 89
imp 8013 8016
imp 8017 89
spec 7962 5913 1778
= 4906 4681
imp 8020 89
all 8021
imp 8022 89
+ 4686 4904
= 17 8024
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
imp 8023 8029
imp 8030 89
imp 8031 89
imp 7946 8032
imp 8033 89
imp 8034 89
imp 255 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
imp 2762 8043
spec 4977 17 4978
spec 8044 1 8045
mp 1720 8046 1778
mp 8013 1778 8047
* 852 17
= 8049 1
* 611 64
* 618 4380
= 8052 1
= 8052 1933
refl 8051
law 8055
subst 8054 64 117 1778 8056
subst 8053 5347 132 1778 8057
* 1 1039
= 1 8052
* 1 7385
* 618 17
* 5 8062
= 8063 59
= 1933 5936
spec 66 611 1778
spec 8065 5 8066
refl 8061
law 8068
subst 8064 7385 1039 8067 8069
* 852 1
* 5 1933
= 8071 8072
spec 85 611 6043
spec 8073 5 8074
* 1688 5
* 618 5
* 8077 17
= 8078 1428
spec 8065 1 8066
refl 8076
law 8081
subst 8079 1688 5913 8080 8082
= 1 8078
* 8077 1
* 618 59
= 8085 8086
* 784 5
* 8088 1
* 784 59
= 8089 8090
all 8091
spec 86 611 1778
spec 8092 1 8093
spec 8087 5 8094
subst 8084 8076 8051 8095 8082
subst 8053 8076 8014 8083 8096
subst 8053 8014 8061 8075 8097
subst 8053 8061 8059 8070 8098
subst 8060 8051 8059 8099 8056
subst 8050 8061 8059 8070 8075
subst 8050 8059 8051 8100 8101
subst 8050 8051 132 8058 8102
mp 8015 8048 8103
intro 8104
mp 8018 8019 8105
intro 8106
mp 7964 1778 8107
mp 1932 1778 1778
= 1933 0
= 1 132
refl 117
law 8112
subst 8111 117 0 1778 8113
mul0 611
law 8115
subst 8110 0 117 8114 8116
= 1 5374
refl 5347
law 8119
subst 8118 5347 132 1778 8120
subst 4624 5347 0 8117 8121
mp 1643 1778 8122
intro 8123
mp 1436 8109 8124
intro 8125
intro 8126
mp 7966 8108 8127
intro 8128
mp 7969 7986 8129
intro 8130
mp 7972 7981 8131
intro 8132
mp 7975 7976 8133
intro 8134
mp 7939 7940 8135
intro 8136
intro 8137
mp 984 1778 1778
intro 8139
intro 8140
mp 1855 1778 8141
intro 8142
dne 8143
mp 984 8138 8144
intro 8145
mp 1720 1778 1778
intro 8147
intro 8148
mp 1855 1778 8149
intro 8150
dne 8151
mp 1720 8146 8152
intro 8153
mp 1856 8154 1778
mp 7906 1778 8155
intro 8156
gen 8157
mp 1858 1778 8158
intro 8159
dne 8160
intro 8161
mp 1861 1778 1778
intro 8163
intro 8164
mp 1863 1778 8165
intro 8166
dne 8167
mp 1861 8162 8168
intro 8169
mp 1859 1778 1778
intro 8171
intro 8172
mp 1863 1778 8173
intro 8174
dne 8175
mp 1859 8170 8176
intro 8177
mp 1864 1778 1778
intro 8179
intro 8180
mp 1866 1778 8181
intro 8182
dne 8183
mp 1864 8178 8184
intro 8185
mp 1866 1778 4032
intro 8187
dne 8188
mp 933 8186 8189
intro 8190
mp 1867 1778 1778
intro 8192
intro 8193
mp 1869 1778 8194
intro 8195
dne 8196
mp 1867 8191 8197
intro 8198
mp 1705 1778 1778
intro 8200
intro 8201
mp 1869 1778 8202
intro 8203
dne 8204
mp 1705 8199 8205
intro 8206
mp 1870 8207 1778
mp 7884 1778 8208
intro 8209
gen 8210
mp 1872 1778 8211
intro 8212
dne 8213
mp 7862 1778 8214
intro 8215
gen 8216
mp 3811 7859 8217
intro 8218
dne 8219
mp 7690 1778 8220
intro 8221
gen 8222
mp 1032 1778 8223
intro 8224
dne 8225
mp 1781 1778 8226
intro 8227
mp 1621 7671 8228
intro 8229
dne 8230
mp 1781 1778 8231
intro 8232
mp 196 1778 1778
intro 8234
dne 8235
intro 8236
intro 8237
mp 7625 7659 8238
intro 8239
mp 7628 7637 8240
intro 8241
mp 7631 7636 8242
intro 8243
mp 7634 7635 8244
intro 8245
mp 7613 7614 8246
intro 8247
mp 1781 1778 8248
intro 8249
mp 197 8233 8250
intro 8251
dne 8252
mp 1781 1778 8253
intro 8254
= 240 51
imp 8256 89
all 8257
imp 8258 89
spec 186 51 1778
imp 729 3626
imp 994 8261
= 240 17
imp 8263 89
all 8264
imp 8265 89
imp 113 3626
imp 8266 8267
all 8268
spec 130 239 1778
spec 8269 17 8270
spec 8262 51 8271
mp 1474 8272 1778
mp 1609 8273 1778
mp 8259 8260 8274
intro 8275
dne 8276
intro 8277
intro 8278
mp 7625 7659 8279
intro 8280
mp 7628 7637 8281
intro 8282
mp 7631 7636 8283
intro 8284
mp 7634 7635 8285
intro 8286
mp 7613 7614 8287
intro 8288
mp 1781 1778 8289
intro 8290
mp 7593 8255 8291
intro 8292
dne 8293
intro 8294
= 7 132
imp 8296 89
all 8297
imp 8298 89
imp 8299 7693
spec 8300 1 1778
imp 126 191
imp 834 8302
spec 7581 5 7582
spec 8303 17 8304
mp 339 8305 1778
= 759 6
imp 8307 89
all 8308
imp 8309 89
imp 8310 126
spec 237 5 1778
spec 8311 17 8312
mp 680 8313 1778
mp 478 8306 8314
mp 522 8301 8315
intro 8316
gen 8317
mp 7555 8295 8318
intro 8319
gen 8320
intro 8321
gen 8322
mp 7564 7592 8323
mp 7544 7561 8324
gen 8325
mp 1020 7541 8326
intro 8327
* 132 611
s 8329
+ 8330 1
= 8331 3700
imp 8332 89
all 8333
imp 8334 89
+ 3705 8329
= 17 8336
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
imp 8335 8341
imp 8342 89
imp 8343 89
imp 6432 8344
imp 8345 89
imp 8346 89
imp 255 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
* 275 618
s 8356
+ 8357 1
= 8358 4681
imp 8359 89
all 8360
imp 8361 89
+ 4686 8356
= 17 8363
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
imp 8362 8368
imp 8369 89
imp 8370 89
imp 6525 8371
imp 8372 89
imp 8373 89
imp 255 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
= 7 480
imp 8383 89
all 8384
imp 8385 89
* 1 480
+ 8387 5
= 611 8388
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
imp 8386 8393
imp 8394 89
imp 8395 274
imp 4673 8396
all 8397
all 8398
imp 8399 89
imp 8370 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
all 8406
imp 627 274
imp 4719 8408
all 8409
all 8410
imp 8411 89
imp 6625 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
all 8418
imp 8419 89
= 817 786
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
imp 783 8425
imp 8426 89
imp 8427 274
imp 777 8428
all 8429
all 8430
imp 8431 89
imp 773 8432
imp 8433 89
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
all 8440
all 8441
spec 809 5 1778
spec 8442 1 8443
spec 807 402 8444
spec 8420 5220 8445
* 611 784
s 8447
+ 8448 1
= 8449 4728
imp 8450 89
all 8451
imp 8452 89
+ 4733 8447
= 17 8454
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
imp 8453 8459
imp 8460 89
imp 8461 89
imp 6613 8462
imp 8463 89
imp 8464 89
imp 255 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 4764 1661
all 8474
all 8475
* 618 817
s 8477
+ 8478 1
= 8479 4770
imp 8480 89
all 8481
imp 8482 89
+ 4775 8477
= 17 8484
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
imp 8483 8489
imp 8490 89
imp 8491 89
imp 8476 8492
imp 8493 89
imp 8494 89
imp 255 8495
imp 8496 89
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
= 117 248
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
imp 246 8508
imp 8509 89
= 275 1307
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
imp 1306 8515
imp 8516 89
imp 6792 8517
imp 4719 8518
all 8519
all 8520
= 117 8454
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
imp 8453 8526
imp 8527 89
imp 8528 89
imp 8521 8529
imp 8530 89
imp 8531 89
imp 8510 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
spec 8501 5 1778
spec 8535 1 1778
= 240 7263
imp 8540 89
all 8541
imp 8542 89
+ 7268 51
= 132 8544
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
imp 8543 8549
imp 8550 89
= 318 883
imp 8552 89
all 8553
imp 8554 89
= 318 1345
imp 8556 89
all 8557
imp 8558 89
* 51 132
s 8560
= 7 8561
imp 8562 89
all 8563
imp 8564 89
* 1 8561
+ 8566 5
= 275 8567
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
imp 8565 8572
imp 8573 89
imp 8574 7258
imp 8559 8575
spec 8398 0 1778
spec 8576 51 8577
spec 346 275 1778
mp 8555 8578 8579
mp 8551 8580 1778
mp 255 1778 8581
= 5 618
imp 8583 89
* 279 275
s 8585
= 940 8586
imp 8587 89
all 8588
imp 8589 89
* 1 8586
+ 8591 938
= 611 8592
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
imp 8590 8597
imp 8598 89
+ 279 1
= 8600 2364
imp 8601 89
all 8602
imp 8603 89
+ 6912 1
= 8605 2793
imp 8606 89
all 8607
imp 8608 89
* 6912 611
s 8610
= 7 8611
imp 8612 89
all 8613
imp 8614 89
* 1 8611
+ 8616 5
= 618 8617
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
imp 8615 8622
imp 8623 89
* 6912 132
s 8625
= 7 8626
imp 8627 89
all 8628
imp 8629 89
* 1 8626
+ 8631 5
= 275 8632
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
imp 8630 8637
imp 8638 89
imp 8624 8639
imp 8609 8640
* 1 784
imp 793 8395
imp 4764 8643
all 8644
spec 8645 6 1778
spec 8641 8642 8646
= 8605 6
imp 8648 89
all 8649
imp 8650 89
imp 6965 8651
spec 180 6 1778
spec 8652 618 8653
mp 1246 8654 1778
mp 8604 8647 8655
= 759 817
imp 8657 89
all 8658
imp 8659 89
* 402 611
s 8661
= 7 8662
imp 8663 89
all 8664
imp 8665 89
* 1 8662
+ 8667 5
= 618 8668
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
imp 8666 8673
imp 8674 89
= 1302 8611
imp 8676 89
all 8677
imp 8678 89
+ 8616 1300
= 618 8680
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
imp 8679 8685
imp 8686 89
imp 8675 8687
imp 8660 8688
* 279 618
s 8690
= 1648 8691
imp 8692 89
all 8693
imp 8694 89
* 1 8691
+ 8696 1646
= 784 8697
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
imp 8695 8702
imp 8703 89
imp 793 8704
imp 2360 8705
all 8706
spec 8707 5 1778
spec 8689 1 8708
mp 1246 8709 1778
all 8645
imp 4809 827
all 8712
all 8713
= 759 2793
imp 8715 89
all 8716
imp 8717 89
imp 718 8675
imp 8718 8719
imp 8714 8720
s 1893
= 174 8722
imp 8723 89
all 8724
imp 8725 89
* 173 817
s 8727
= 7 8728
imp 8729 89
all 8730
imp 8731 89
* 1 8728
+ 8733 5
= 1299 8734
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
imp 8732 8739
imp 8740 89
imp 8741 793
imp 8726 8742
all 8743
all 8744
imp 8395 793
imp 4764 8746
imp 8745 8747
all 8748
* 173 1299
s 8750
= 7 8751
imp 8752 89
all 8753
imp 8754 89
* 1 8751
+ 8756 5
= 1645 8757
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
imp 8755 8762
imp 8763 89
imp 8764 826
imp 610 8765
all 8766
all 8767
imp 627 826
imp 834 8769
imp 8768 8770
all 8771
all 8772
* 173 1645
s 8774
= 7 8775
imp 8776 89
all 8777
imp 8778 89
* 1 8775
+ 8780 5
= 1893 8781
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
imp 8779 8786
imp 8787 89
= 1299 620
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
imp 617 8793
imp 8794 89
imp 8788 8795
imp 610 8796
all 8797
all 8798
= 784 737
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 735 8804
imp 8805 89
imp 8806 8741
imp 834 8807
imp 8799 8808
all 8809
all 8810
all 8811
* 173 1893
s 8813
= 7 8814
imp 8815 89
all 8816
imp 8817 89
* 1 8814
+ 8819 5
= 2448 8820
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
imp 8818 8825
imp 8826 89
imp 8827 627
imp 610 8828
all 8829
all 8830
imp 841 8764
imp 834 8832
imp 8831 8833
all 8834
all 8835
all 8836
all 8837
= 2558 819
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
imp 816 8843
imp 8844 89
imp 8845 627
imp 610 8846
all 8847
all 8848
= 1893 620
imp 8850 89
all 8851
imp 8852 89
imp 8853 89
imp 617 8854
imp 8855 89
imp 841 8856
imp 834 8857
imp 8849 8858
all 8859
all 8860
all 8861
all 8862
all 8863
spec 850 275 1778
spec 8864 132 8865
spec 8838 117 8866
spec 8812 17 8867
spec 8773 1345 8868
spec 8749 5 8869
spec 8721 1 8870
mp 8711 8871 1778
mp 4673 8872 1778
mp 274 8873 1778
mp 8395 8710 8874
mp 8599 8656 8875
intro 8876
= 25 784
imp 8878 89
all 8879
imp 8880 89
imp 2185 89
imp 8882 6965
imp 126 8883
spec 215 5 1778
spec 8884 618 8885
spec 8311 618 8312
mp 4673 8887 1778
mp 8881 8886 8888
mp 8584 8889 1778
mp 1246 8877 8890
mp 952 1778 8891
intro 8892
* 17 1299
s 8894
+ 8895 1
s 6
* 8897 132
s 8898
= 8896 8899
imp 8900 89
all 8901
imp 8902 89
* 1 8899
+ 8904 8894
= 275 8905
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
imp 8903 8910
imp 8911 89
subst 3179 5 618 1778 3261
* 4813 132
s 8914
= 1302 8915
imp 8916 89
all 8917
imp 8918 89
* 1 8915
+ 8920 1300
= 275 8921
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
imp 8919 8926
imp 8927 89
* 2364 117
s 8929
= 7 8930
imp 8931 89
all 8932
imp 8933 89
* 1 8930
+ 8935 5
= 132 8936
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
imp 8934 8941
imp 8942 89
= 4800 8930
imp 8944 89
all 8945
imp 8946 89
+ 8935 618
= 132 8948
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
imp 8947 8953
imp 8954 89
+ 2364 1
* 2793 132
s 8957
= 8956 8958
imp 8959 89
all 8960
imp 8961 89
* 1 8958
+ 8963 784
= 275 8964
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
imp 8962 8969
imp 8970 89
= 7 8958
imp 8972 89
all 8973
imp 8974 89
+ 8963 5
= 275 8976
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
imp 8975 8981
imp 8982 89
= 618 1
imp 8983 8984
imp 8971 8985
* 2850 275
s 8987
= 174 8988
imp 8989 89
all 8990
imp 8991 89
* 1 8988
+ 8993 17
= 611 8994
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
imp 8992 8999
imp 9000 89
= 7 8988
imp 9002 89
all 9003
imp 9004 89
+ 8993 5
= 611 9006
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
imp 9005 9011
imp 9012 89
imp 9013 109
imp 9001 9014
all 9015
= 174 8662
imp 9017 89
all 9018
imp 9019 89
+ 8667 17
= 618 9021
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
imp 9020 9026
imp 9027 89
imp 8675 109
imp 9028 9029
all 9030
all 9031
= 784 561
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
imp 559 9037
imp 9038 89
= 784 711
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
imp 710 9044
imp 9045 89
imp 9046 109
imp 9039 9047
all 9048
all 9049
all 9050
spec 724 117 1778
spec 9051 17 9052
spec 9032 618 9053
spec 9016 611 9054
spec 8986 1 9055
* 2364 275
s 9057
= 4800 9058
imp 9059 89
all 9060
imp 9061 89
* 1 9058
+ 9063 618
= 611 9064
imp 9065 89
all 9066
imp 9067 89
imp 9068 89
imp 9062 9069
imp 9070 89
= 8956 2364
imp 9072 89
all 9073
imp 9074 89
+ 2793 1
= 9076 2793
imp 9077 89
all 9078
imp 9079 89
* 2793 611
s 9081
= 7 9082
imp 9083 89
all 9084
imp 9085 89
* 1 9082
+ 9087 5
= 618 9088
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
imp 9086 9093
imp 9094 89
imp 9095 8983
imp 9080 9096
spec 8645 618 1778
spec 9097 611 9098
spec 97 1345 1778
mp 9075 9099 9100
mp 9071 9101 1778
mp 8955 9056 9102
= 174 524
imp 9104 89
all 9105
imp 9106 89
* 1 524
+ 9108 17
= 275 9109
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
imp 9107 9114
imp 9115 89
subst 9116 5 618 1778 1778
mp 8943 9103 9117
subst 8928 611 1 9118 1778
subst 8912 618 5 8913 9119
mp 952 1778 9120
intro 9121
mp 8584 8893 9122
intro 9123
dne 9124
intro 9125
intro 9126
gen 9127
gen 9128
mp 6525 1778 9129
mp 8370 9130 1778
intro 9131
mp 8373 8582 9132
intro 9133
mp 8376 8539 9134
intro 9135
mp 8537 8538 9136
intro 9137
intro 9138
mp 8399 1778 1778
intro 9140
intro 9141
mp 8401 1778 9142
intro 9143
dne 9144
mp 8399 9139 9145
intro 9146
mp 8370 1778 1778
intro 9148
intro 9149
mp 8401 1778 9150
intro 9151
dne 9152
mp 8370 9147 9153
intro 9154
mp 8402 9155 1778
mp 8503 1778 9156
intro 9157
gen 9158
mp 8404 1778 9159
intro 9160
dne 9161
mp 8473 1778 9162
intro 9163
gen 9164
mp 8407 8446 9165
intro 9166
dne 9167
intro 9168
mp 773 1778 1778
intro 9170
intro 9171
mp 872 1778 9172
intro 9173
dne 9174
mp 773 9169 9175
intro 9176
mp 870 1778 1778
intro 9178
intro 9179
mp 872 1778 9180
intro 9181
dne 9182
mp 870 9177 9183
intro 9184
mp 873 1778 1778
intro 9186
intro 9187
mp 875 1778 9188
intro 9189
dne 9190
mp 873 9185 9191
intro 9192
mp 875 1778 7210
intro 9194
dne 9195
mp 255 9193 9196
intro 9197
mp 876 9198 1778
mp 8382 1778 9199
intro 9200
gen 9201
mp 878 1778 9202
intro 9203
dne 9204
mp 8355 1778 9205
intro 9206
gen 9207
mp 881 1778 9208
intro 9209
dne 9210
intro 9211
gen 9212
gen 9213
gen 9214
mp 925 8328 9215
intro 9216
* 402 618
s 9218
= 7 9219
imp 9220 89
all 9221
imp 9222 89
* 1 9219
+ 9224 5
= 784 9225
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
imp 9223 9230
imp 9231 89
imp 9232 89
all 9233
imp 826 89
all 9235
imp 9236 89
= 1299 267
imp 9238 89
all 9239
imp 9240 89
imp 9241 89
imp 265 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
all 9247
spec 439 611 1778
spec 9248 275 9249
spec 9237 5 9250
= 174 9219
imp 9252 89
all 9253
imp 9254 89
+ 9224 17
= 784 9256
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
imp 9255 9261
imp 9262 89
* 312 784
s 9264
= 7 9265
imp 9266 89
all 9267
imp 9268 89
* 1 9265
+ 9270 5
= 817 9271
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
imp 9269 9276
imp 9277 89
* 312 611
s 9279
= 174 9280
imp 9281 89
all 9282
imp 9283 89
* 1 9280
+ 9285 17
= 618 9286
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
imp 9284 9291
imp 9292 89
= 7 9280
imp 9294 89
all 9295
imp 9296 89
+ 9285 5
= 618 9298
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
imp 9297 9303
imp 9304 89
imp 9305 109
imp 9293 9306
* 657 618
s 9308
= 174 9309
imp 9310 89
all 9311
imp 9312 89
* 1 9309
+ 9314 17
= 784 9315
imp 9316 89
all 9317
imp 9318 89
imp 9319 89
imp 9313 9320
imp 9321 89
= 7 9309
imp 9323 89
all 9324
imp 9325 89
+ 9314 5
= 784 9327
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
imp 9326 9332
imp 9333 89
imp 9334 109
imp 9322 9335
all 9336
* 402 784
s 9338
= 174 9339
imp 9340 89
all 9341
imp 9342 89
* 1 9339
+ 9344 17
= 817 9345
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
imp 9343 9350
imp 9351 89
= 7 9339
imp 9353 89
all 9354
imp 9355 89
+ 9344 5
= 817 9357
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
imp 9356 9362
imp 9363 89
imp 9364 109
imp 9352 9365
all 9366
all 9367
= 1299 561
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
imp 559 9373
imp 9374 89
= 1299 711
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
imp 710 9380
imp 9381 89
imp 9382 109
imp 9375 9383
all 9384
all 9385
all 9386
spec 724 275 1778
spec 9387 132 9388
spec 9368 17 9389
spec 9337 1 9390
spec 9307 5 9391
= 759 132
imp 9393 89
all 9394
imp 9395 89
= 313 275
imp 9397 89
all 9398
imp 9399 89
imp 9278 9305
imp 9400 9401
imp 777 8742
all 9403
spec 9404 17 1778
spec 9402 1 9405
mp 9396 9406 1778
mp 9232 9407 1778
mp 6911 9392 9408
mp 7098 9409 1778
subst 9278 1 5 9410 1778
mp 9263 1778 9411
intro 9412
gen 9413
mp 9234 9251 9414
intro 9415
dne 9416
intro 9417
intro 9418
intro 9419
gen 9420
gen 9421
gen 9422
gen 9423
gen 9424
gen 9425
gen 9426
mp 851 9217 9427
intro 9428
imp 467 387
imp 351 9430
all 9431
+ 275 17
+ 9433 1
= 9434 5
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
imp 9432 9439
imp 9440 89
imp 9441 89
imp 351 9442
imp 9443 89
imp 9444 89
all 9445
+ 611 117
+ 9447 1
= 9448 5
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
imp 390 9453
imp 9454 89
imp 9455 89
imp 351 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
spec 400 118 1778
spec 9461 5 9462
imp 826 274
imp 937 9464
all 9465
all 9466
imp 9467 89
imp 1163 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 793 744
imp 777 9477
all 9478
all 9479
imp 9480 89
all 9481
imp 2731 387
imp 351 9483
all 9484
= 1637 5
imp 9486 89
all 9487
imp 9488 89
imp 826 744
imp 937 9490
all 9491
all 9492
imp 9493 89
all 9494
imp 9495 89
imp 9489 9496
imp 9485 9497
imp 351 9498
imp 8741 744
imp 610 9500
all 9501
all 9502
imp 9503 89
all 9504
imp 9505 89
imp 2974 9506
imp 390 9507
imp 351 9508
all 9509
= 1645 620
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
imp 617 9515
imp 9516 89
imp 9517 744
imp 610 9518
all 9519
all 9520
imp 9521 89
all 9522
imp 9523 89
imp 6961 9524
imp 390 9525
imp 351 9526
all 9527
all 9528
spec 757 132 1778
spec 9529 117 9530
spec 9510 17 9531
spec 9499 1 9532
mp 351 9533 1778
mp 9432 9534 1778
= 1393 9433
imp 9536 89
all 9537
imp 9538 89
= 1637 9447
imp 9540 89
all 9541
imp 9542 89
imp 9452 9489
imp 9543 9544
imp 113 2974
imp 2883 9546
all 9547
spec 130 132 1778
spec 9548 6186 9549
spec 9545 1 9550
= 6186 6186
spec 9537 5 1778
refl 6186
law 9554
mp 9552 9553 9555
intro 9556
mp 9539 9551 9557
mp 9438 9558 1778
mp 2727 9535 9559
= 4711 1251
imp 9561 89
all 9562
imp 9563 89
+ 1256 275
= 17 9565
imp 9566 89
all 9567
imp 9568 89
imp 9569 89
imp 9564 9570
imp 9571 89
imp 8741 274
imp 1246 9573
all 9574
all 9575
imp 9576 89
imp 9572 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
* 657 117
s 9586
= 313 9587
imp 9588 89
all 9589
imp 9590 89
* 1 9587
+ 9592 132
= 5 9593
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
imp 9591 9598
imp 9599 89
= 132 8388
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
imp 8386 9605
imp 9606 89
= 117 8388
imp 9608 89
all 9609
imp 9610 89
imp 9611 89
imp 8386 9612
imp 9613 89
imp 9607 9614
imp 937 9615
all 9616
all 9617
imp 9618 89
imp 9600 9619
imp 9620 89
imp 9621 89
all 9622
imp 2731 515
imp 351 9624
all 9625
= 8 611
imp 9627 89
all 9628
imp 9629 89
imp 9630 596
imp 351 9631
all 9632
* 883 132
s 9634
= 174 9635
imp 9636 89
all 9637
imp 9638 89
* 1 9635
+ 9640 17
= 5 9641
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
imp 9639 9646
imp 9647 89
= 275 620
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
imp 617 9653
imp 9654 89
imp 9655 634
imp 1246 9656
all 9657
all 9658
imp 9659 89
imp 9648 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
imp 383 9665
imp 9633 9666
imp 592 9667
imp 383 471
imp 351 9669
all 9670
= 5 7091
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
imp 7090 9676
imp 9677 89
= 611 786
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
imp 783 9683
imp 9684 89
= 117 786
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
imp 783 9690
imp 9691 89
imp 9685 9692
imp 610 9693
all 9694
all 9695
imp 9696 89
imp 9678 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
imp 467 9702
imp 9671 9703
imp 463 9704
all 9705
spec 650 1 1778
spec 649 5 9707
spec 9706 117 9708
spec 9668 17 9709
mp 322 9710 1778
mp 9626 9711 1778
= 9448 17
imp 9713 89
all 9714
imp 9715 89
= 118 9447
imp 9717 89
all 9718
imp 9719 89
+ 618 132
= 133 9721
imp 9722 89
all 9723
imp 9724 89
+ 9721 1
= 9726 5
imp 9727 89
all 9728
imp 9729 89
imp 9730 729
imp 9725 9731
imp 113 2727
imp 3135 9733
all 9734
spec 130 17 1778
spec 9735 9433 9736
spec 9732 5 9737
+ 17 275
= 9739 9433
spec 9718 275 1778
spec 6134 275 6135
mp 9740 9741 9742
intro 9743
mp 9720 9738 9744
mp 9716 9745 1778
mp 122 9712 9746
= 1975 1347
imp 9748 89
all 9749
imp 9750 89
+ 1352 611
= 17 9752
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
imp 9751 9757
imp 9758 89
imp 8764 274
imp 1341 9760
all 9761
all 9762
imp 9763 89
imp 9759 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
spec 9770 1 1778
imp 826 9614
imp 937 9774
all 9775
all 9776
imp 9777 89
imp 9600 9778
imp 9779 89
spec 9580 17 1778
mp 9600 1778 1778
= 275 8668
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
imp 8666 9787
imp 9788 89
= 132 8668
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
imp 8666 9794
imp 9795 89
imp 9789 9796
imp 6957 9797
= 275 786
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
imp 783 9803
imp 9804 89
imp 9685 9805
imp 1341 9806
all 9807
spec 9808 5 1778
spec 9798 1 9809
mp 937 9810 1778
* 402 817
s 9812
= 7 9813
imp 9814 89
all 9815
imp 9816 89
* 1 9813
+ 9818 5
= 1299 9819
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
imp 9817 9824
imp 9825 89
imp 9826 9789
imp 6957 9827
imp 8764 9685
imp 1341 9829
all 9830
spec 9831 5 1778
spec 9828 1 9832
mp 937 9833 1778
mp 826 9834 1778
mp 9607 9811 9835
intro 9836
intro 9837
gen 9838
gen 9839
mp 9777 9782 9840
intro 9841
mp 9780 9781 9842
intro 9843
mp 9582 9773 9844
intro 9845
intro 9846
mp 9618 1778 1778
intro 9848
intro 9849
mp 9620 1778 9850
intro 9851
dne 9852
mp 9618 9847 9853
intro 9854
intro 9782
intro 9856
mp 9620 1778 9857
intro 9858
dne 9859
mp 9600 9855 9860
intro 9861
mp 9621 9862 1778
mp 9772 1778 9863
intro 9864
gen 9865
mp 9623 9747 9866
intro 9867
dne 9868
mp 9585 1778 9869
intro 9870
gen 9871
mp 9482 9560 9872
intro 9873
dne 9874
intro 9875
mp 9438 1778 1778
intro 9877
intro 9878
mp 9440 1778 9879
intro 9880
dne 9881
mp 9438 9876 9882
intro 9883
mp 9432 1778 1778
intro 9885
intro 9886
mp 9440 1778 9887
intro 9888
dne 9889
mp 9432 9884 9890
intro 9891
mp 9441 1778 1778
intro 9893
intro 9894
mp 9443 1778 9895
intro 9896
dne 9897
mp 9441 9892 9898
intro 9899
mp 351 1778 1778
intro 9901
intro 9902
mp 9443 1778 9903
intro 9904
dne 9905
mp 351 9900 9906
intro 9907
mp 9444 9908 1778
mp 9476 1778 9909
intro 9910
gen 9911
mp 9446 9463 9912
intro 9913
dne 9914
gen 9915
gen 9916
gen 9917
gen 9918
mp 810 9429 9919
intro 9920
= 174 132
imp 9922 89
all 9923
imp 9924 89
imp 793 9614
imp 9925 9926
all 9927
all 9928
imp 9929 89
all 9930
imp 9931 89
imp 383 9932
all 9933
= 25 17
imp 9935 89
all 9936
imp 9937 89
spec 9933 5 1778
spec 97 5 1778
mp 9938 9939 9940
intro 9941
= 174 312
imp 9943 89
all 9944
imp 9945 89
imp 9946 9926
all 9947
all 9948
imp 9949 89
all 9950
imp 9951 89
imp 522 9952
imp 9933 9953
all 9954
= 2 17
imp 9956 89
all 9957
imp 9958 89
imp 259 745
all 9960
all 9961
imp 9962 89
all 9963
imp 9964 89
imp 9959 9965
ind 9933
= 0 267
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
imp 265 9972
imp 9973 89
imp 8395 9974
imp 259 9975
all 9976
all 9977
spec 9963 0 1778
= 174 17
imp 9980 89
all 9981
imp 9982 89
spec 186 5 1778
= 759 0
imp 9985 89
all 9986
imp 9987 89
imp 102 6965
imp 9988 9989
spec 6978 0 6979
spec 9990 5 9991
mp 259 9992 1778
spec 102 5 1778
mp 9959 9993 9994
mp 9983 9984 9995
intro 9996
dne 9997
intro 9998
intro 9999
gen 10000
gen 10001
mp 9978 9979 10002
intro 10003
intro 10004
mp 9966 9967 10005
mp 383 1778 1778
= 174 657
imp 10008 89
all 10009
imp 10010 89
imp 826 634
imp 10011 10012
all 10013
all 10014
imp 10015 89
all 10016
imp 10017 89
imp 8675 89
all 10019
imp 793 89
all 10021
imp 10022 89
= 817 267
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
imp 265 10028
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
all 10033
spec 439 275 1778
spec 10034 132 10035
spec 10023 5 10036
imp 8741 9692
imp 887 10038
all 10039
all 10040
imp 10041 89
all 10042
imp 10043 89
* 312 275
s 10045
= 174 10046
imp 10047 89
all 10048
imp 10049 89
* 1 10046
+ 10051 17
= 5 10052
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
imp 10050 10057
imp 10058 89
imp 9805 9692
imp 777 10060
all 10061
all 10062
imp 10063 89
imp 10059 10064
imp 10065 89
imp 10066 89
all 10067
= 318 275
imp 10069 89
all 10070
imp 10071 89
imp 2731 2740
imp 351 10073
all 10074
* 657 611
s 10076
= 174 10077
imp 10078 89
all 10079
imp 10080 89
* 1 10077
+ 10082 17
= 5 10083
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
imp 10081 10088
imp 10089 89
= 611 819
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
imp 816 10095
imp 10096 89
= 117 819
imp 10098 89
all 10099
imp 10100 89
imp 10101 89
imp 816 10102
imp 10103 89
imp 10097 10104
imp 937 10105
all 10106
all 10107
imp 10108 89
imp 10090 10109
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
imp 2731 10114
imp 10075 10115
imp 10072 10116
= 318 611
imp 10118 89
all 10119
imp 10120 89
imp 383 2768
imp 351 10122
all 10123
= 5 9256
imp 10125 89
all 10126
imp 10127 89
imp 10128 89
imp 9255 10129
imp 10130 89
= 618 8734
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
imp 8732 10136
imp 10137 89
= 117 8734
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
imp 8732 10143
imp 10144 89
imp 10138 10145
imp 610 10146
all 10147
all 10148
imp 10149 89
imp 10131 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
imp 9630 10155
imp 10124 10156
imp 10121 10157
all 10158
= 784 620
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
imp 617 10164
imp 10165 89
imp 10166 634
imp 610 10167
all 10168
all 10169
imp 10170 89
imp 606 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
imp 383 10176
imp 599 10177
imp 592 10178
all 10179
all 10180
spec 650 5 1778
spec 10181 117 10182
spec 10159 17 10183
spec 10117 1 10184
mp 463 10185 1778
= 8 618
imp 10187 89
all 10188
imp 10189 89
imp 10190 2740
imp 351 10191
spec 10192 1 1778
mp 351 10193 1778
= 133 611
imp 10195 89
all 10196
imp 10197 89
= 25 275
imp 10199 89
all 10200
imp 10201 89
imp 2727 113
imp 10202 10203
spec 130 1 1778
spec 129 117 10205
spec 10204 275 10206
mp 467 10207 1778
mp 10198 10208 1778
mp 9630 10194 10209
intro 10210
intro 10211
gen 10212
mp 474 10186 10213
= 1887 132
imp 10215 89
all 10216
imp 10217 89
imp 6961 113
imp 8881 10219
spec 129 611 10205
spec 10220 117 10221
* 312 618
s 10223
= 7 10224
imp 10225 89
all 10226
imp 10227 89
* 1 10224
+ 10229 5
= 784 10230
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
imp 10228 10235
imp 10236 89
= 8 784
imp 10238 89
all 10239
imp 10240 89
imp 10237 10241
= 8 817
imp 10243 89
all 10244
imp 10245 89
imp 826 10246
all 10247
= 8 1299
imp 10249 89
all 10250
imp 10251 89
imp 9244 10252
all 10253
all 10254
spec 655 611 1778
spec 10255 275 10256
spec 10248 17 10257
spec 10242 1 10258
mp 8675 10259 1778
mp 10190 10222 10260
mp 10218 10261 1778
mp 467 10214 10262
imp 8764 10104
imp 3694 10264
all 10265
all 10266
imp 10267 89
all 10268
imp 10269 89
spec 10268 1 1778
= 5 275
imp 10272 89
= 759 618
imp 10274 89
all 10275
imp 10276 89
= 611 9357
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
imp 9356 10282
imp 10283 89
= 132 9357
imp 10285 89
all 10286
imp 10287 89
imp 10288 89
imp 9356 10289
imp 10290 89
imp 10284 10291
imp 10277 10292
= 275 8734
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
imp 8732 10298
imp 10299 89
imp 10138 10300
imp 1246 10301
all 10302
spec 10303 5 1778
spec 10293 1 10304
mp 777 10305 1778
* 402 1299
s 10307
= 7 10308
imp 10309 89
all 10310
imp 10311 89
* 1 10308
+ 10313 5
= 1645 10314
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
imp 10312 10319
imp 10320 89
imp 10321 10284
imp 10277 10322
imp 8788 10138
imp 1246 10324
all 10325
spec 10326 5 1778
spec 10323 1 10327
mp 777 10328 1778
mp 8741 10329 1778
mp 9805 10306 10330
intro 10331
= 25 611
imp 10333 89
all 10334
imp 10335 89
spec 8884 275 8885
spec 8311 275 8312
mp 887 10338 1778
mp 10336 10337 10339
mp 10273 10340 1778
mp 777 10332 10341
mp 9692 1778 10342
intro 10343
* 6 784
s 10345
= 174 10346
imp 10347 89
all 10348
imp 10349 89
* 1 10346
+ 10351 17
= 132 10352
imp 10353 89
all 10354
imp 10355 89
imp 10356 89
imp 10350 10357
imp 10358 89
subst 3179 5 275 1778 3261
* 883 817
s 10361
= 7 10362
imp 10363 89
all 10364
imp 10365 89
* 1 10362
+ 10367 5
= 1299 10368
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
imp 10366 10373
imp 10374 89
* 1345 784
s 10376
= 7 10377
imp 10378 89
all 10379
imp 10380 89
* 1 10377
+ 10382 5
= 132 10383
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
imp 10381 10388
imp 10389 89
= 313 10362
imp 10391 89
all 10392
imp 10393 89
+ 10367 132
= 1299 10395
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
imp 10394 10400
imp 10401 89
* 1345 1299
s 10403
= 4711 10404
imp 10405 89
all 10406
imp 10407 89
* 1 10404
+ 10409 275
= 1645 10410
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
imp 10408 10415
imp 10416 89
= 7 10404
imp 10418 89
all 10419
imp 10420 89
+ 10409 5
= 1645 10422
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
imp 10421 10427
imp 10428 89
imp 10429 2732
imp 10417 10430
* 2364 1645
s 10432
= 174 10433
imp 10434 89
all 10435
imp 10436 89
* 1 10433
+ 10438 17
= 1893 10439
imp 10440 89
all 10441
imp 10442 89
imp 10443 89
imp 10437 10444
imp 10445 89
= 7 10433
imp 10447 89
all 10448
imp 10449 89
+ 10438 5
= 1893 10451
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
imp 10450 10456
imp 10457 89
imp 10458 109
imp 10446 10459
all 10460
* 402 1893
s 10462
= 174 10463
imp 10464 89
all 10465
imp 10466 89
* 1 10463
+ 10468 17
= 2448 10469
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
imp 10467 10474
imp 10475 89
= 7 10463
imp 10477 89
all 10478
imp 10479 89
+ 10468 5
= 2448 10481
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
imp 10480 10486
imp 10487 89
imp 10488 109
imp 10476 10489
all 10490
all 10491
= 2558 561
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
imp 559 10497
imp 10498 89
= 2558 711
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
imp 710 10504
imp 10505 89
imp 10506 109
imp 10499 10507
all 10508
all 10509
all 10510
spec 724 817 1778
spec 10511 784 10512
spec 10492 275 10513
spec 10461 117 10514
spec 10431 1 10515
mp 10402 10516 1778
mp 10375 10517 1778
subst 10390 117 1 10518 1778
intro 10519
* 6 1299
s 10521
= 174 10522
imp 10523 89
all 10524
imp 10525 89
* 1 10522
+ 10527 17
= 1645 10528
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
imp 10526 10533
imp 10534 89
= 1 611
refl 275
law 10537
subst 10536 275 5 10360 10538
subst 10535 5 275 10539 1778
mp 10375 10520 10540
subst 10359 275 5 10360 10541
mp 9692 1778 10542
intro 10543
mp 10273 10344 10544
intro 10545
dne 10546
intro 10547
intro 10548
gen 10549
gen 10550
mp 10041 10271 10551
intro 10552
intro 10553
mp 10063 1778 1778
intro 10555
intro 10556
mp 10065 1778 10557
intro 10558
dne 10559
mp 10063 10554 10560
intro 10561
mp 10059 1778 1778
intro 10563
intro 10564
mp 10065 1778 10565
intro 10566
dne 10567
mp 10059 10562 10568
intro 10569
mp 10066 10570 1778
mp 10270 1778 10571
intro 10572
gen 10573
mp 10068 10263 10574
intro 10575
dne 10576
mp 10044 1778 10577
intro 10578
gen 10579
mp 10020 10037 10580
intro 10581
dne 10582
mp 10018 1778 10583
intro 10584
gen 10585
mp 9931 10007 10586
intro 10587
dne 10588
intro 10589
= 25 173
imp 10591 89
all 10592
imp 10593 89
imp 191 113
imp 10594 10595
spec 129 198 10205
spec 10596 17 10597
spec 107 1 1778
mp 107 10598 10599
mp 522 10600 1778
mp 383 10590 10601
intro 10602
intro 10603
gen 10604
mp 9955 10006 10605
mp 9934 9942 10606
intro 10607
intro 10608
intro 10609
gen 10610
gen 10611
gen 10612
gen 10613
mp 758 9921 10614
intro 10615
+ 569 5
= 10617 275
imp 10618 89
all 10619
imp 10620 89
imp 10621 89
imp 710 10622
imp 10623 89
+ 569 17
= 10625 275
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
imp 559 10630
imp 10631 89
= 759 10046
imp 10633 89
all 10634
imp 10635 89
* 10046 1
+ 10637 117
= 10638 611
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
imp 10636 10643
imp 10644 89
= 7 10046
imp 10646 89
all 10647
imp 10648 89
+ 10637 5
= 10650 611
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
imp 10649 10655
imp 10656 89
imp 10657 2185
imp 10645 10658
* 10077 1
+ 10660 17
= 10661 618
imp 10662 89
all 10663
imp 10664 89
imp 10665 89
imp 10081 10666
imp 10667 89
= 7 10077
imp 10669 89
all 10670
imp 10671 89
+ 10660 5
= 10673 618
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
imp 10672 10678
imp 10679 89
imp 10680 109
imp 10668 10681
all 10682
= 681 784
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
imp 680 10688
imp 10689 89
= 408 784
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
imp 406 10695
imp 10696 89
imp 10697 109
imp 10690 10698
all 10699
all 10700
spec 700 132 1778
spec 10701 260 10702
spec 10683 5 10703
spec 10659 1 10704
+ 10051 5
= 611 10706
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
imp 10649 10711
imp 10712 89
imp 10713 10657
* 613 1
+ 10715 5
= 10716 618
imp 10717 89
all 10718
imp 10719 89
imp 10720 89
imp 617 10721
imp 10722 89
imp 627 10723
all 10724
= 784 267
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
imp 265 10730
imp 10731 89
= 422 784
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
imp 265 10737
imp 10738 89
imp 10732 10739
all 10740
all 10741
spec 705 132 1778
spec 10742 117 10743
spec 10725 17 10744
spec 10714 5 10745
mp 568 10746 1778
mp 10632 10705 10747
spec 10714 1 10745
mp 718 10749 1778
mp 10624 10748 10750
intro 10751
intro 10752
gen 10753
gen 10754
gen 10755
gen 10756
gen 10757
mp 725 10616 10758
intro 10759
mp 265 1778 1778
intro 10761
intro 10762
mp 273 1778 10763
intro 10764
dne 10765
mp 265 1778 10766
mp 271 1778 1778
intro 10768
intro 10769
mp 273 1778 10770
intro 10771
dne 10772
spec 10627 1 1778
* 527 5
+ 10775 17
= 10776 1
subst 3898 132 267 1778 3900
= 10776 42
= 569 560
spec 66 261 1778
spec 10780 1 10781
refl 422
law 10783
subst 10779 421 266 10782 10784
subst 10777 267 132 10778 10785
mp 423 10774 10786
intro 10787
mp 10629 1778 10788
intro 10789
gen 10790
mp 270 10773 10791
intro 10792
dne 10793
mp 426 10767 10794
intro 10795
intro 10796
gen 10797
gen 10798
gen 10799
gen 10800
mp 706 10760 10801
intro 10802
imp 667 89
all 10804
+ 662 17
= 663 10806
+ 1 132
= 10808 6133
= 132 117
imp 10809 10810
= 6112 13
= 275 5
imp 10812 10813
all 10814
spec 46 117 1778
spec 10815 17 10816
spec 10811 662 10817
+ 6769 132
= 10819 1
= 611 1
* 657 1
+ 10822 117
+ 6769 117
= 10823 10824
imp 383 2185
imp 126 10826
spec 219 5 1778
spec 10827 1 10828
= 759 657
imp 10830 89
all 10831
imp 10832 89
= 313 883
imp 10834 89
all 10835
imp 10836 89
+ 957 117
= 10838 611
+ 10822 132
= 10840 611
imp 10841 209
imp 10839 10842
imp 10837 10843
= 4711 1345
imp 10845 89
all 10846
imp 10847 89
+ 1250 132
= 10849 618
* 883 1
+ 10851 275
= 10852 618
imp 10853 209
imp 10850 10854
imp 10848 10855
all 10856
= 1975 2364
imp 10858 89
all 10859
imp 10860 89
+ 1346 275
= 10862 784
* 1345 1
+ 10864 17
= 10865 784
imp 10866 209
imp 10863 10867
imp 10861 10868
all 10869
all 10870
= 313 2793
imp 10872 89
all 10873
imp 10874 89
+ 2365 117
= 10876 817
* 2364 1
+ 10878 17
= 10879 817
imp 10880 209
imp 10877 10881
imp 10875 10882
all 10883
all 10884
all 10885
= 663 1299
= 666 1299
imp 10888 209
imp 10887 10889
imp 661 10890
all 10891
all 10892
all 10893
all 10894
spec 675 275 1778
spec 10895 132 10896
spec 10886 17 10897
spec 10871 117 10898
spec 10857 1 10899
spec 10844 5 10900
mp 10833 10901 1778
mp 667 10902 1778
mp 664 10903 1778
mp 113 10829 10904
= 4711 883
imp 10906 89
all 10907
imp 10908 89
= 10819 611
= 10823 611
imp 10911 383
imp 10910 10912
imp 10909 10913
= 1975 1345
imp 10915 89
all 10916
imp 10917 89
+ 1250 275
= 10919 618
+ 10851 132
= 10921 618
imp 10922 209
imp 10920 10923
imp 10918 10924
all 10925
= 4800 2364
imp 10927 89
all 10928
imp 10929 89
+ 1346 611
= 10931 784
imp 10932 10867
imp 10930 10933
all 10934
all 10935
spec 10886 117 10897
spec 10936 17 10937
spec 10926 5 10938
spec 10914 1 10939
mp 661 10940 1778
mp 664 10941 1778
mp 667 10942 1778
mp 209 10905 10943
subst 3179 5 1 10944 3261
subst 1974 1 5 10945 2077
refl 10806
law 10947
subst 10825 5 1 10946 10948
= 1 10838
refl 666
law 10951
subst 10950 666 275 1778 10952
subst 10821 666 10806 10949 10953
subst 10820 275 10806 10954 1778
mp 10807 10818 10955
mp 6647 1778 10956
intro 10957
gen 10958
mp 10805 1778 10959
intro 10960
dne 10961
mp 37 1778 10962
intro 10963
gen 10964
mp 684 1778 10965
intro 10966
dne 10967
intro 10968
mp 692 1778 1778
intro 10970
intro 10971
mp 694 1778 10972
intro 10973
dne 10974
mp 692 10969 10975
intro 10976
mp 406 1778 1778
intro 10978
intro 10979
mp 694 1778 10980
intro 10981
dne 10982
mp 406 10977 10983
intro 10984
mp 695 10985 1778
intro 10986
mp 685 1778 1778
intro 10988
intro 10989
mp 687 1778 10990
intro 10991
dne 10992
mp 685 10987 10993
intro 10994
mp 680 1778 1778
intro 10996
intro 10997
mp 687 1778 10998
intro 10999
dne 11000
mp 680 10995 11001
intro 11002
mp 688 11003 1778
intro 11004
intro 11005
gen 11006
gen 11007
gen 11008
gen 11009
mp 701 10803 11010
intro 11011
s 10819
+ 11013 1
= 11014 10819
imp 11015 89
all 11016
imp 11017 89
spec 186 663 1778
+ 10838 1
= 11020 10819
imp 11021 89
all 11022
imp 11023 89
= 11014 10838
imp 11025 89
all 11026
imp 11027 89
+ 7136 275
s 11029
+ 11030 1
* 883 17
+ 11032 132
= 11031 11033
imp 11034 89
all 11035
imp 11036 89
+ 11033 1
= 11038 5
imp 11039 89
all 11040
imp 11041 89
= 11031 5
imp 11043 89
all 11044
imp 11045 89
imp 11042 11046
imp 11037 11047
* 1345 132
+ 11049 611
s 11050
+ 11051 1
= 11052 17
imp 11053 89
all 11054
imp 11055 89
= 11052 5
imp 11057 89
all 11058
imp 11059 89
imp 113 11060
imp 11056 11061
all 11062
s 663
spec 130 11064 1778
spec 11063 666 11065
spec 11048 663 11066
+ 6769 657
+ 11068 1
= 11069 10838
imp 11070 89
all 11071
imp 11072 89
= 11014 11068
imp 11074 89
all 11075
imp 11076 89
+ 7136 883
= 11031 11078
imp 11079 89
all 11080
imp 11081 89
+ 11078 1
= 11083 5
imp 11084 89
all 11085
imp 11086 89
imp 11087 11046
imp 11082 11088
+ 662 312
spec 11063 11090 11065
spec 11089 666 11091
+ 6769 312
+ 11093 1
= 11094 11068
imp 11095 89
all 11096
imp 11097 89
= 11014 11093
imp 11099 89
all 11100
imp 11101 89
+ 7136 657
= 11031 11103
imp 11104 89
all 11105
imp 11106 89
+ 11103 1
= 11108 5
imp 11109 89
all 11110
imp 11111 89
imp 11112 11046
imp 11107 11113
+ 662 402
spec 11063 11115 11065
spec 11114 11090 11116
= 11064 11115
= 11013 1
imp 11119 11046
spec 115 11064 1778
spec 11120 11115 11121
= 1 11093
addS 662 117
law 11124
refl 11115
law 11126
subst 11123 11115 11064 11125 11127
mp 11118 11122 11128
mp 11102 11117 11129
+ 6769 1
= 11131 6769
imp 11132 89
all 11133
imp 11134 89
+ 7136 1
= 11136 7136
imp 11137 89
all 11138
imp 11139 89
= 4711 5
imp 11141 89
all 11142
imp 11143 89
+ 7136 5
= 11108 11145
imp 11146 89
all 11147
imp 11148 89
imp 11144 11149
imp 11140 11150
+ 11049 1
= 11152 11049
imp 11153 89
all 11154
imp 11155 89
+ 11049 17
+ 11157 1
+ 11049 5
= 11158 11159
imp 11160 89
all 11161
imp 11162 89
imp 113 11163
imp 11156 11164
all 11165
+ 9057 1
= 11167 117
imp 11168 89
all 11169
imp 11170 89
+ 9057 17
+ 11172 1
= 11173 140
imp 11174 89
all 11175
imp 11176 89
imp 113 11177
imp 11171 11178
all 11179
all 11180
spec 149 662 1778
spec 11181 662 11182
spec 11166 402 11183
spec 11151 312 11184
spec 97 662 1778
mp 11135 11185 11186
mp 661 11187 1778
mp 11098 11130 11188
mp 11077 11092 11189
+ 957 1
= 11191 10838
imp 11192 89
all 11193
imp 11194 89
= 11069 957
imp 11196 89
all 11197
imp 11198 89
= 11083 11032
imp 11200 89
all 11201
imp 11202 89
+ 11032 1
= 11204 5
imp 11205 89
all 11206
imp 11207 89
imp 11208 11087
imp 11203 11209
+ 11049 1345
+ 11211 1
= 11212 17
imp 11213 89
all 11214
imp 11215 89
= 11212 5
imp 11217 89
all 11218
imp 11219 89
imp 113 11220
imp 11216 11221
all 11222
spec 130 11090 1778
spec 11223 665 11224
spec 11210 666 11225
* 657 173
+ 11227 1
= 11228 957
imp 11229 89
all 11230
imp 11231 89
= 11069 11227
imp 11233 89
all 11234
imp 11235 89
* 883 402
= 11083 11237
imp 11238 89
all 11239
imp 11240 89
+ 11237 1
= 11242 5
imp 11243 89
all 11244
imp 11245 89
imp 11246 11087
imp 11241 11247
* 312 6
spec 11223 11249 11224
spec 11248 665 11250
= 11090 11249
= 11068 1
imp 11253 11087
spec 115 11090 1778
spec 11254 11249 11255
= 1 11227
mulS 312 5
law 11258
refl 11249
law 11260
subst 11257 11249 11090 11259 11261
mp 11252 11256 11262
mp 11236 11251 11263
= 11242 1250
imp 11265 89
all 11266
imp 11267 89
imp 6965 11268
imp 7135 11269
= 4800 1345
imp 11271 89
all 11272
imp 11273 89
* 1345 17
+ 11275 1
= 11276 1346
imp 11277 89
all 11278
imp 11279 89
imp 113 11280
imp 11274 11281
all 11282
= 8956 117
imp 11284 89
all 11285
imp 11286 89
* 2364 17
+ 11288 1
= 11289 153
imp 11290 89
all 11291
imp 11292 89
imp 113 11293
imp 11287 11294
all 11295
all 11296
spec 162 312 1778
spec 11297 312 11298
spec 11283 6 11299
spec 11270 1 11300
mp 7131 11301 7169
mp 191 11302 1778
mp 11232 11264 11303
mp 11199 11226 11304
= 666 666
spec 11193 17 1778
mp 11306 11307 10952
intro 11308
mp 11195 11305 11309
mp 11073 11190 11310
mp 11028 11067 11311
= 666 663
= 10838 1
imp 11314 11042
spec 115 666 1778
spec 11315 663 11316
= 1 10819
refl 663
law 11319
subst 11318 663 275 1778 11320
subst 11314 275 663 11321 1778
mp 11313 11317 11322
mp 11024 11312 11323
mp 11018 11019 11324
intro 11325
imp 209 89
spec 341 1 1778
spec 340 5 11328
mp 11327 11329 1778
mp 191 11326 11330
intro 11331
dne 11332
intro 11333
intro 11334
intro 11335
gen 11336
gen 11337
gen 11338
gen 11339
gen 11340
gen 11341
mp 676 11012 11342
intro 11343
+ 5 266
= 11345 132
spec 10200 266 1778
* 5 527
+ 17 11348
= 11349 1
= 25 42
spec 15 5 1778
spec 11351 266 11352
subst 11350 267 132 10778 11353
mp 11346 11347 11354
intro 11355
mp 10202 1778 11356
intro 11357
gen 11358
mp 270 10773 11359
intro 11360
dne 11361
intro 11362
gen 11363
gen 11364
gen 11365
gen 11366
mp 656 11344 11367
intro 11368
* 6 275
s 11370
* 11371 1
* 10046 17
s 11373
= 11372 11374
imp 11375 89
all 11376
imp 11377 89
imp 8299 11378
all 11379
imp 11380 89
all 11381
imp 209 471
imp 351 11383
all 11384
* 6 611
s 11386
* 11387 1
* 8662 17
s 11389
= 11388 11390
imp 11391 89
all 11392
imp 11393 89
imp 522 11394
all 11395
imp 11396 89
all 11397
imp 11398 89
imp 11385 11399
imp 463 11400
spec 541 17 1778
spec 11401 5 11402
mp 592 11403 1778
mp 599 11404 1778
+ 10051 117
= 5 11406
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
imp 10636 11411
imp 11412 89
imp 793 9692
imp 777 11414
all 11415
all 11416
imp 11417 89
imp 11413 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
s 10775
* 526 275
+ 11425 17
* 11424 11426
+ 275 11427
= 11428 561
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
imp 559 11433
imp 11434 89
* 10077 117
s 11436
* 10076 618
+ 11438 132
* 11437 11439
+ 618 11440
= 11441 620
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
imp 617 11446
imp 11447 89
imp 627 11448
imp 610 11449
all 11450
all 11451
imp 11452 89
imp 11435 11453
imp 11454 89
s 421
* 260 132
+ 11457 5
* 11456 11458
+ 132 11459
spec 11421 11460 1778
= 25 526
imp 11462 89
all 11463
imp 11464 89
imp 126 8310
spec 180 5 1778
spec 11466 260 11467
= 133 526
imp 11469 89
all 11470
imp 11471 89
imp 2727 126
imp 3094 11473
imp 113 729
imp 1378 11475
all 11476
spec 130 5 1778
spec 11477 117 11478
spec 11474 260 11479
mp 2723 11480 1778
+ 8560 1
= 11482 526
imp 11483 89
all 11484
imp 11485 89
= 133 8560
imp 11487 89
all 11488
imp 11489 89
* 51 275
= 1393 11491
imp 11492 89
all 11493
imp 11494 89
+ 11491 1
= 11496 5
imp 11497 89
all 11498
imp 11499 89
imp 11500 2727
imp 11495 11501
imp 113 9489
imp 2830 11503
all 11504
spec 130 117 1778
spec 11505 7262 11506
spec 11502 260 11507
= 117 7262
imp 2732 2727
spec 115 117 1778
spec 11510 7262 11511
= 1 8560
spec 56 117 1778
refl 7262
law 11515
subst 11513 7262 117 11514 11516
mp 11509 11512 11517
mp 11490 11508 11518
= 133 132
imp 11520 89
all 11521
imp 11522 89
= 318 402
imp 11524 89
all 11525
imp 11526 89
= 318 312
imp 11528 89
all 11529
imp 11530 89
= 11496 662
imp 11532 89
all 11533
imp 11534 89
imp 2727 11535
imp 11531 11536
= 318 657
imp 11538 89
all 11539
imp 11540 89
+ 2683 1
= 11542 957
imp 11543 89
all 11544
imp 11545 89
imp 113 11546
imp 11541 11547
all 11548
= 11542 153
imp 11550 89
all 11551
imp 11552 89
imp 113 11553
imp 592 11554
all 11555
all 11556
spec 162 51 1778
spec 11557 173 11558
spec 11549 117 11559
spec 11537 117 11560
spec 346 17 1778
mp 11527 11561 11562
spec 97 117 1778
mp 11523 11563 11564
mp 11486 11519 11565
mp 11472 11481 11566
mp 11465 11468 11567
mp 559 1778 11568
* 1 11458
+ 11570 132
* 11571 261
+ 11572 5
= 11460 11573
spec 11430 11571 1778
s 569
* 11576 11426
+ 275 11577
* 1 11426
+ 11579 275
* 11580 527
+ 11581 17
= 11578 11582
s 10637
* 10045 611
+ 11585 5
* 11584 11586
+ 611 11587
* 1 11586
+ 11589 611
* 11590 10046
+ 11591 5
= 11588 11592
all 11593
s 10660
* 10076 17
+ 11596 5
* 11595 11597
+ 17 11598
* 1 11597
+ 11600 17
* 11601 10077
+ 11602 5
= 11599 11603
all 11604
all 11605
spec 554 260 1778
spec 11606 132 11607
spec 11594 5 11608
spec 11583 1 11609
mp 11574 11575 11610
intro 11611
mp 11432 11569 11612
intro 11613
mp 11435 1778 11614
= 10715 11440
imp 11616 89
all 11617
imp 11618 89
* 9219 1
= 11620 5
imp 11621 89
all 11622
imp 11623 89
+ 784 5
= 11625 9256
imp 11626 89
all 11627
imp 11628 89
imp 11629 89
imp 9255 11630
imp 11631 89
imp 11624 11632
imp 9263 11633
+ 11585 117
* 11374 11635
= 174 9265
imp 11637 89
all 11638
imp 11639 89
+ 9270 17
= 817 11641
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
imp 11640 11646
imp 11647 89
* 9265 1
= 11649 5
imp 11650 89
all 11651
imp 11652 89
+ 817 5
= 11654 11641
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
imp 11640 11659
imp 11660 89
imp 11653 11661
imp 11648 11662
all 11663
= 174 9813
imp 11665 89
all 11666
imp 11667 89
+ 9818 17
= 1299 11669
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
imp 11668 11674
imp 11675 89
* 9813 1
= 11677 5
imp 11678 89
all 11679
imp 11680 89
+ 1299 5
= 11682 11669
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
imp 11668 11687
imp 11688 89
imp 11681 11689
imp 11676 11690
all 11691
all 11692
= 1645 561
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
imp 559 11698
imp 11699 89
+ 1645 5
= 11701 561
imp 11702 89
all 11703
imp 11704 89
imp 11705 89
imp 559 11706
imp 11707 89
imp 573 11708
imp 11700 11709
all 11710
all 11711
all 11712
spec 587 611 1778
spec 11713 275 11714
spec 11693 5 11715
spec 11664 1 11716
spec 11634 11636 11717
mp 627 11718 1778
= 10715 11437
imp 11720 89
all 11721
imp 11722 89
* 883 618
s 11724
* 11725 132
s 11726
= 11620 11727
imp 11728 89
all 11729
imp 11730 89
* 11727 5
= 11620 11732
imp 11733 89
all 11734
imp 11735 89
imp 11731 11736
= 11649 17
imp 11738 89
all 11739
imp 11740 89
= 11649 69
imp 11742 89
all 11743
imp 11744 89
imp 11741 11745
all 11746
spec 371 11371 1778
spec 11747 11374 11748
spec 11737 11635 11749
= 7 611
imp 11751 89
all 11752
imp 11753 89
* 6 618
s 11755
* 11756 1
= 11757 11727
imp 11758 89
all 11759
imp 11760 89
imp 11754 11761
spec 11762 5 1778
mp 610 11763 1778
mp 11723 11750 11764
mp 11619 11719 11765
intro 11766
intro 11767
gen 11768
gen 11769
mp 11452 11615 11770
intro 11771
mp 11455 11461 11772
intro 11773
mp 11423 1778 11774
intro 11775
gen 11776
mp 11382 11405 11777
intro 11778
dne 11779
intro 11780
intro 11781
intro 11782
gen 11783
gen 11784
gen 11785
gen 11786
mp 651 11369 11787
intro 11788
mp 559 1778 1778
intro 11790
intro 11791
mp 567 1778 11792
intro 11793
dne 11794
mp 559 1778 11795
mp 565 1778 1778
intro 11797
intro 11798
mp 567 1778 11799
intro 11800
dne 11801
+ 611 17
= 11803 11406
imp 11804 89
all 11805
imp 11806 89
= 10637 17
imp 11808 89
all 11809
+ 618 117
+ 10082 132
= 11811 11812
imp 11813 89
all 11814
imp 11815 89
* 8 10046
+ 11817 117
= 11803 11818
spec 11814 8 1778
* 18 10077
+ 11821 132
= 6133 11822
* 5 10046
+ 11824 117
= 1 618
refl 611
law 11827
subst 11826 611 11825 1778 11828
* 17 10077
+ 11830 132
+ 11831 1
= 11832 11822
* 10077 5
= 1 11834
refl 10637
law 11836
subst 11835 10637 17 1778 11837
subst 3939 17 10637 11838 3941
+ 11831 11834
= 11840 1
* 1 5232
* 5 5232
+ 276 117
+ 11843 11844
+ 5 11845
+ 5224 11846
+ 11842 11847
+ 1 11848
= 1 11822
= 11822 1
+ 11843 276
+ 5 11852
+ 5224 11853
+ 11842 11854
+ 1 11855
+ 11856 117
* 275 611
* 5 11858
* 17 11858
+ 11860 6648
+ 17 11861
+ 1039 11862
+ 11859 11863
+ 5 11864
+ 11865 132
= 11866 1
+ 11855 117
+ 1 11868
+ 11864 132
+ 5 11870
= 11871 8
= 11870 1
+ 11854 117
+ 11842 11874
+ 11863 132
+ 11859 11876
+ 11859 1
= 11877 11878
= 11876 1
+ 11853 117
+ 5224 11881
+ 11862 132
+ 1039 11883
+ 1039 1
= 11884 11885
= 11883 1
+ 11852 117
+ 5 11888
+ 11861 132
+ 17 11890
= 11891 25
+ 11861 1
+ 6648 1
+ 11860 11894
= 11893 11895
* 611 618
* 117 11897
+ 11898 5
+ 11899 1
+ 11898 8
= 11900 11901
all 11902
spec 23 11843 1778
spec 11903 276 11904
spec 11896 117 11905
refl 11889
law 11907
subst 11892 11888 11845 11906 11908
+ 11862 1
+ 17 11893
= 11910 11911
+ 117 8
= 164 11913
all 11914
spec 23 5 1778
spec 11915 11852 11916
spec 11912 117 11917
subst 11887 11889 11846 11909 11918
refl 11882
law 11920
subst 11886 11881 11846 11919 11921
+ 11863 1
+ 1039 11910
= 11923 11924
+ 4593 5
+ 11926 1
+ 4593 8
= 11927 11928
all 11929
spec 23 5224 1778
spec 11930 11853 11931
spec 11925 117 11932
subst 11880 11882 11847 11922 11933
refl 11875
law 11935
subst 11879 11874 11847 11934 11936
+ 11864 1
+ 11859 11923
= 11938 11939
* 17 11897
+ 11941 5
+ 11942 1
+ 11941 8
= 11943 11944
all 11945
spec 23 11842 1778
spec 11946 11854 11947
spec 11940 117 11948
subst 11873 11875 11848 11937 11949
refl 11869
law 11951
subst 11872 11868 11848 11950 11952
+ 11865 1
+ 5 11938
= 11954 11955
spec 23 1 1778
spec 22 11855 11957
spec 11956 117 11958
subst 11867 11869 11849 11953 11959
= 11822 10808
= 11821 1
+ 5232 275
+ 51 11963
* 13 11964
+ 5 17
+ 11858 611
+ 51 11967
* 11966 11968
= 11969 1
+ 11842 5224
+ 1 11971
+ 11972 11853
+ 11859 1039
+ 5 11974
+ 11975 11862
= 11976 1
+ 11971 11853
+ 1 11978
+ 11974 11862
+ 5 11980
= 11981 8
+ 11974 1
+ 11859 11885
= 11983 11984
spec 11946 5224 11947
spec 11985 11853 11986
refl 11979
law 11988
subst 11982 11978 11855 11987 11989
+ 11975 1
+ 5 11983
= 11991 11992
spec 22 11971 11957
spec 11993 11853 11994
subst 11977 11979 11856 11990 11995
* 1 11964
* 5 11964
+ 11997 11998
* 5 11968
* 17 11968
+ 12000 12001
= 12002 1
+ 11972 11998
+ 11975 12001
= 12005 11991
= 12001 1
* 5 51
* 5 11963
+ 12008 12009
* 17 51
* 17 11967
+ 12011 12012
= 12013 1
+ 5 12009
+ 17 12012
= 12016 25
+ 11858 1
* 17 12018
+ 11860 70
= 12019 12020
* 117 8
+ 153 360
= 12022 12023
all 12024
spec 74 5 1778
spec 12025 5232 12026
spec 12021 275 12027
refl 12015
law 12029
subst 12017 12009 11852 12028 12030
+ 1 12012
= 12013 12032
refl 12010
law 12034
subst 12033 12008 5 5851 12035
subst 12014 12015 11853 12031 12036
* 17 318
+ 12011 70
= 12038 12039
spec 12025 51 12026
spec 12040 11963 12041
subst 12007 12010 11853 12037 12042
refl 12004
law 12044
subst 12006 11998 11853 12043 12045
+ 1 12001
= 12002 12047
= 12000 1
* 1 11963
+ 52 12050
* 5 11967
+ 12008 12052
= 12053 1
+ 1 12050
+ 5 12052
= 12056 8
* 5 12018
+ 11859 59
= 12058 12059
spec 74 1 1778
spec 73 5232 12061
spec 12060 275 12062
refl 12055
law 12064
subst 12057 12050 11971 12063 12065
+ 1 12052
= 12053 12067
spec 53 1 1778
refl 12051
law 12070
subst 12068 52 1 12069 12071
subst 12054 12055 11972 12066 12072
* 5 318
+ 12008 59
= 12074 12075
spec 73 51 12061
spec 12076 11963 12077
subst 12049 12051 11972 12073 12078
refl 11999
law 12080
subst 12048 11997 11972 12079 12081
subst 12003 12004 11973 12046 12082
* 11966 1
+ 59 70
= 12084 12085
spec 80 1 1778
spec 79 5 12087
spec 12086 11964 12088
subst 11970 11999 11973 12083 12089
subst 11970 11973 11856 11996 12090
* 13 10046
* 11966 10077
= 12093 12084
= 10077 1
+ 11963 51
+ 11967 51
= 12097 1
+ 51 275
+ 5232 12099
+ 11858 318
+ 51 12018
= 12101 12102
+ 11897 8
+ 11897 1
+ 5 12105
= 12104 12106
all 12107
spec 34 5232 1778
spec 12108 51 12109
spec 12103 275 12110
+ 5232 6176
+ 611 51
+ 11858 12113
= 12114 12018
+ 1 611
= 1637 12116
spec 15 275 1778
spec 12117 51 12118
refl 12112
law 12120
subst 12115 6176 12099 12119 12121
+ 11967 1
+ 11858 1637
= 12123 12124
+ 11897 5
+ 12126 1
= 12127 12104
all 12128
spec 23 5232 1778
spec 12129 275 12130
spec 12125 51 12131
subst 12098 12112 12100 12122 12132
subst 12098 12100 11964 12111 12133
s 11963
= 1 12097
+ 11963 0
s 12137
+ 11967 0
s 12139
= 12140 198
add0 11963
law 12142
refl 12138
law 12144
subst 12141 12137 11963 12143 12145
addS 11963 0
law 12147
subst 12098 12138 12135 12146 12148
refl 12096
law 12150
subst 12136 12096 12135 12149 12151
= 10077 198
= 10076 1
* 6162 275
* 12099 611
= 12156 1
+ 275 5232
spec 12117 5232 12118
+ 11491 5232
* 51 611
+ 12161 11858
+ 1 11858
= 12162 12163
spec 56 275 1778
refl 12160
law 12166
subst 12164 11491 275 12165 12167
* 12099 1
+ 55 1332
= 12169 12170
+ 51 5
* 12172 1
+ 55 59
= 12173 12174
all 12175
spec 80 51 1778
spec 12176 132 12177
spec 12171 275 12178
subst 12157 12160 12158 12168 12179
subst 12157 12158 11963 12159 12180
= 10076 5913
= 657 1
= 1 6176
= 6176 1
+ 132 0
s 12186
= 5779 198
add0 132
law 12189
refl 12187
law 12191
subst 12188 12186 132 12190 12192
addS 132 0
law 12194
subst 12185 12187 312 12193 12195
refl 6174
law 12197
subst 12184 6174 312 12196 12198
subst 12183 6174 6162 6179 12199
refl 10045
law 12201
subst 12182 312 6162 12200 12202
subst 12154 12155 11963 12181 12203
refl 10046
law 12205
subst 12153 10045 11963 12204 12206
subst 12095 12135 12096 12152 12207
subst 12095 12096 11964 12134 12208
refl 12092
law 12210
subst 12094 10046 11964 12209 12211
= 11821 10082
spec 11351 1 11352
refl 11817
law 12215
subst 12213 8 13 12214 12216
subst 11962 12092 11965 12212 12217
subst 11962 11965 11856 12091 12218
refl 11818
law 12220
subst 11961 11817 11856 12219 12221
subst 11851 11857 11849 11960 12222
subst 11850 11818 11849 12223 12221
+ 11846 11972
+ 6648 132
+ 11860 12226
+ 17 12227
+ 12228 11975
= 12229 1
+ 5224 11845
+ 11842 12231
+ 1 12232
+ 5 12233
+ 1039 12227
+ 11859 12235
+ 5 12236
+ 17 12237
= 12238 1
+ 5 12232
+ 1 12240
+ 17 12236
+ 5 12242
= 12243 8
= 12242 1
+ 5 12231
+ 11842 12246
+ 17 12235
+ 11859 12248
= 12249 11878
+ 17 11885
+ 1039 25
= 12251 12252
+ 5 118
= 11913 12254
all 12255
spec 34 5 1778
spec 12256 5224 12257
spec 12253 11845 12258
refl 12247
law 12260
subst 12250 12246 11847 12259 12261
+ 17 11878
+ 11859 25
= 12263 12264
spec 12256 11842 12257
spec 12265 12231 12266
subst 12245 12247 11848 12262 12267
refl 12241
law 12269
subst 12244 12240 11848 12268 12270
spec 12256 1 12257
spec 32 12232 12272
subst 12239 12241 11849 12271 12273
+ 11845 11972
+ 5 12275
+ 12227 11975
+ 17 12277
= 12278 25
= 12277 1
+ 5224 11844
+ 11842 12281
+ 1 12282
+ 11843 12283
+ 1039 12226
+ 11859 12285
+ 5 12286
+ 11860 12287
= 12288 1
+ 11843 12282
+ 1 12290
+ 11860 12286
+ 5 12292
= 12293 8
= 12292 1
+ 11843 12281
+ 11842 12296
+ 11860 12285
+ 11859 12298
= 12299 11878
+ 11860 11885
+ 11860 1
+ 1039 12302
= 12301 12303
+ 11898 1
+ 5 12305
= 11901 12306
all 12307
spec 34 11843 1778
spec 12308 5224 12309
spec 12304 11844 12310
refl 12297
law 12312
subst 12300 12296 12231 12311 12313
+ 11860 11878
+ 11859 12302
= 12315 12316
spec 12308 11842 12309
spec 12317 12281 12318
subst 12295 12297 12232 12314 12319
refl 12291
law 12321
subst 12294 12290 12232 12320 12322
+ 11860 8
+ 5 12302
= 12324 12325
spec 12308 1 12309
spec 12326 12282 12327
subst 12289 12291 12233 12323 12328
+ 11844 11972
+ 11843 12330
+ 12226 11975
+ 11860 12332
= 12333 12302
= 12332 1
+ 5224 117
+ 11842 12336
+ 1 12337
+ 276 12338
+ 1039 132
+ 11859 12340
+ 5 12341
+ 6648 12342
= 12343 1
+ 276 12337
+ 1 12345
+ 6648 12341
+ 5 12347
= 12348 8
= 12347 1
+ 276 12336
+ 11842 12351
+ 6648 12340
+ 11859 12353
= 12354 11878
+ 6648 11885
+ 1039 11894
= 12356 12357
+ 7461 8
+ 7461 1
+ 5 12360
= 12359 12361
all 12362
spec 34 276 1778
spec 12363 5224 12364
spec 12358 117 12365
refl 12352
law 12367
subst 12355 12351 12281 12366 12368
+ 6648 11878
+ 11859 11894
= 12370 12371
spec 12363 11842 12364
spec 12372 12336 12373
subst 12350 12352 12282 12369 12374
refl 12346
law 12376
subst 12349 12345 12282 12375 12377
+ 6648 8
+ 5 11894
= 12379 12380
spec 12363 1 12364
spec 12381 12337 12382
subst 12344 12346 12283 12378 12383
+ 117 11972
+ 276 12385
+ 132 11975
+ 6648 12387
= 12388 11894
= 12387 1
+ 117 11971
+ 1 12391
+ 132 11974
+ 5 12393
= 12394 8
= 12393 1
+ 117 5224
+ 11842 12397
+ 132 1039
+ 11859 12399
= 12400 11878
= 133 10808
spec 15 117 1778
spec 12402 5224 12403
refl 12398
law 12405
subst 12401 12397 12336 12404 12406
+ 132 11878
+ 11859 133
= 12408 12409
+ 275 8
+ 5 1393
= 12411 12412
all 12413
spec 34 117 1778
spec 12414 11842 12415
spec 12410 5224 12416
subst 12396 12398 12337 12407 12417
refl 12392
law 12419
subst 12395 12391 12337 12418 12420
spec 12414 1 12415
spec 6169 11971 12422
subst 12390 12392 12338 12421 12423
refl 12386
law 12425
subst 12389 12385 12338 12424 12426
+ 12226 1
+ 6648 133
= 12428 12429
+ 7461 5
+ 12431 1
= 12432 12359
all 12433
spec 23 276 1778
spec 12434 117 12435
spec 12430 11972 12436
subst 12335 12386 12339 12427 12437
subst 12335 12339 12283 12384 12438
refl 12331
law 12440
subst 12334 12330 12283 12439 12441
+ 12227 1
+ 11860 12428
= 12443 12444
spec 11903 11844 11904
spec 12445 11972 12446
subst 12280 12331 12284 12442 12447
subst 12280 12284 12233 12329 12448
refl 12276
law 12450
subst 12279 12275 12233 12449 12451
+ 12228 1
+ 17 12443
= 12453 12454
spec 11915 11845 11916
spec 12455 11972 12456
subst 12230 12276 12234 12452 12457
subst 12230 12234 11849 12274 12458
+ 11846 10637
+ 12228 11834
= 12461 12453
= 11834 1
* 11964 1
* 11968 5
= 12465 1
* 11963 1
+ 55 12467
* 11967 5
+ 241 12469
= 12470 1
+ 1 12467
+ 5 12469
= 12473 8
= 12469 1
+ 5282 1332
* 11858 5
+ 12477 7385
= 12478 1
+ 11842 1332
+ 11859 7385
= 12481 11878
= 1688 5913
spec 66 275 1778
spec 12483 1 12484
refl 12480
law 12486
subst 12482 1332 5224 12485 12487
+ 1 7385
= 12478 12489
= 12477 1
* 132 5224
* 275 1039
= 12493 1
* 3300 275
* 276 1
* 5 1332
= 12496 12497
spec 85 132 6043
spec 12498 275 12499
* 996 275
* 5263 611
= 12502 5913
spec 5225 1 5226
refl 12501
law 12505
subst 12503 996 3300 12504 12506
= 1 12502
spec 7389 1 7390
spec 5266 275 12509
subst 12508 12501 12492 12510 12506
subst 12494 12501 12495 12507 12511
subst 12494 12495 11842 12500 12512
* 275 7385
= 12514 1332
refl 5283
law 12516
subst 12515 1332 5224 12485 12517
* 11858 1
* 275 1688
= 12519 12520
spec 7389 275 7390
spec 12521 1 12522
subst 12491 5283 12492 12518 12523
subst 12491 12492 11842 12513 12524
refl 12476
law 12526
subst 12490 5282 11842 12525 12527
subst 12479 12480 11971 12488 12528
* 11967 1
+ 12519 1688
= 12530 12531
* 12126 1
* 11897 1
+ 12534 59
= 12533 12535
all 12536
spec 80 5232 1778
spec 12537 275 12538
spec 12532 1 12539
subst 12475 12476 11971 12529 12540
refl 12472
law 12542
subst 12474 12467 11971 12541 12543
+ 1 12469
= 12470 12545
refl 12468
law 12547
subst 12546 55 1 3565 12548
subst 12471 12472 11972 12544 12549
* 11968 1
+ 55 12530
= 12551 12552
spec 12176 11963 12177
spec 12553 1 12554
subst 12466 12468 11972 12550 12555
= 11834 64
subst 12557 10046 11964 12209 11837
subst 12463 12464 11972 12556 12558
refl 12460
law 12560
subst 12462 10637 11972 12559 12561
+ 1 11834
= 11840 12563
= 11831 1
= 11831 10808
= 11830 1
= 11830 70
refl 11824
law 12569
subst 12568 10046 11964 12209 12570
subst 12567 11998 11853 12043 12571
refl 11825
law 12573
subst 12566 11824 11853 12572 12574
subst 12565 11881 11846 11919 12575
+ 11825 10637
refl 12577
law 12578
subst 12564 11825 11846 12576 12579
subst 11841 12460 12225 12562 12580
subst 11841 12225 11849 12459 12581
subst 11841 11849 11818 12224 12582
subst 11833 10637 17 11839 12583
subst 11823 11825 611 11829 12584
mp 11819 11820 12585
intro 12586
mp 11816 1778 12587
intro 12588
gen 12589
mp 11810 1778 12590
intro 12591
dne 12592
mp 11807 1778 12593
intro 12594
gen 12595
mp 564 11802 12596
intro 12597
dne 12598
mp 578 11796 12599
intro 12600
intro 12601
intro 12602
gen 12603
gen 12604
gen 12605
gen 12606
gen 12607
mp 588 11789 12608
intro 12609
+ 5218 17
* 760 12611
+ 117 12612
= 12613 1
* 1 5240
* 1 4599
* 117 117
* 17 12617
* 1 12618
+ 17 4599
+ 5 12620
+ 12619 12621
+ 12616 12622
+ 12615 12623
+ 64 12624
* 5 12611
+ 12626 117
* 12627 312
+ 12628 17
= 1 12629
= 12629 1
+ 12619 12620
+ 12616 12632
+ 12615 12633
+ 64 12634
+ 12635 5
* 5 5220
* 132 132
* 117 12638
* 5 12639
+ 117 3566
+ 12640 12641
+ 5229 12642
+ 12637 12643
+ 4380 12644
+ 12645 17
= 12646 1
+ 12634 5
+ 64 12648
+ 12644 17
+ 4380 12650
+ 4380 1
= 12651 12652
= 12650 1
+ 12633 5
+ 12615 12655
+ 12643 17
+ 12637 12657
+ 12637 1
= 12658 12659
= 12657 1
+ 12632 5
+ 12616 12662
+ 12642 17
+ 5229 12664
+ 5229 1
= 12665 12666
= 12664 1
+ 12620 5
+ 12619 12669
+ 12641 17
+ 12640 12671
+ 12640 1
= 12672 12673
= 12671 1
+ 5 4599
+ 17 12676
+ 117 25
+ 17 118
= 12678 12679
spec 6170 5 6171
spec 12680 4599 12681
+ 4599 5
+ 17 12683
+ 3566 17
+ 117 12685
= 12686 118
+ 3566 1
+ 1 3566
= 12688 12689
spec 15 4599 1778
spec 12690 5 12691
refl 12684
law 12693
subst 12687 12683 12676 12692 12694
+ 12641 1
+ 117 12688
= 12696 12697
spec 6189 4599 6190
spec 12698 5 12699
subst 12675 12684 12677 12695 12700
subst 12675 12677 12621 12682 12701
refl 12670
law 12703
subst 12674 12669 12621 12702 12704
+ 12642 1
+ 12640 12696
= 12706 12707
* 275 275
* 132 12709
* 17 12710
+ 12711 5
+ 12712 1
+ 12711 8
= 12713 12714
all 12715
spec 23 12619 1778
spec 12716 12620 12717
spec 12708 5 12718
subst 12668 12670 12622 12705 12719
refl 12663
law 12721
subst 12667 12662 12622 12720 12722
+ 12643 1
+ 5229 12706
= 12724 12725
* 17 5232
+ 12727 5
+ 12728 1
+ 12727 8
= 12729 12730
all 12731
spec 23 12616 1778
spec 12732 12632 12733
spec 12726 5 12734
subst 12661 12663 12623 12723 12735
refl 12656
law 12737
subst 12660 12655 12623 12736 12738
+ 12644 1
+ 12637 12724
= 12740 12741
* 17 891
+ 12743 5
+ 12744 1
+ 12743 8
= 12745 12746
all 12747
spec 23 12615 1778
spec 12748 12633 12749
spec 12742 5 12750
subst 12654 12656 12624 12739 12751
refl 12649
law 12753
subst 12653 12648 12624 12752 12754
+ 12645 1
+ 4380 12740
= 12756 12757
+ 12683 1
+ 4599 8
= 12759 12760
all 12761
spec 23 64 1778
spec 12762 12634 12763
spec 12758 5 12764
subst 12647 12649 12625 12755 12765
= 12629 42
= 12628 1
+ 12616 17
+ 64 12769
* 12770 6106
+ 5229 117
+ 4380 12772
* 12773 6162
= 12774 1
+ 64 12615
+ 12776 12633
+ 4380 12637
+ 12778 1
+ 4380 12659
= 12779 12780
spec 12762 12615 12763
spec 12781 12633 12782
* 64 6106
* 12769 6106
+ 12784 12785
* 4380 6162
* 12772 6162
+ 12787 12788
= 12789 1
+ 12776 12785
+ 12778 12788
= 12792 12779
= 12788 1
+ 12616 12619
+ 12795 12620
+ 5229 12640
+ 12797 1
+ 5229 12673
= 12798 12799
spec 12732 12619 12733
spec 12800 12620 12801
* 12616 6106
* 17 6106
+ 12803 12804
* 5229 6162
* 117 6162
+ 12806 12807
= 12808 1
+ 12795 12804
+ 12797 12807
= 12811 12798
= 12807 1
+ 12011 4599
* 117 51
+ 12815 3566
= 12816 12689
spec 53 17 1778
refl 12814
law 12819
subst 12817 12011 17 12818 12820
* 117 318
+ 12815 360
= 12822 12823
* 132 8
+ 4613 996
= 12825 12826
all 12827
spec 74 17 1778
spec 12828 51 12829
spec 12824 117 12830
subst 12813 12814 12620 12821 12831
refl 12810
law 12833
subst 12812 12804 12620 12832 12834
+ 1 12807
= 12808 12836
= 12806 1
* 12616 51
* 12616 117
+ 12839 12840
* 5229 51
* 5229 132
+ 12842 12843
= 12844 1
+ 12616 12840
+ 5229 12843
= 12847 12666
= 12843 1
* 4599 117
* 1 12850
* 3566 132
* 5 12852
= 12853 59
* 3566 1
* 117 996
= 12855 12856
all 6054
spec 86 17 1778
spec 12858 117 12859
spec 12857 117 12860
refl 12851
law 12862
subst 12854 12850 12618 12861 12863
* 5229 1
* 5 12855
= 12865 12866
spec 85 4599 6043
spec 12867 117 12868
subst 12849 12851 12619 12864 12869
refl 12846
law 12871
subst 12848 12840 12619 12870 12872
+ 1 12843
= 12844 12874
spec 53 12616 1778
refl 12841
law 12877
subst 12875 12839 12616 12876 12878
subst 12845 12846 12795 12873 12879
* 5229 318
+ 12842 12865
= 12881 12882
* 12727 8
* 12727 5
* 12727 1
+ 12885 12886
= 12884 12887
all 12888
spec 74 12616 1778
spec 12889 51 12890
spec 12883 117 12891
subst 12838 12841 12795 12880 12892
refl 12805
law 12894
subst 12837 12803 12795 12893 12895
subst 12809 12810 12796 12835 12896
* 12772 1
+ 12865 360
= 12898 12899
* 12728 1
+ 12886 59
= 12901 12902
all 12903
spec 80 12616 1778
spec 12904 17 12905
spec 12900 6106 12906
subst 12794 12805 12796 12897 12907
subst 12794 12796 12633 12802 12908
refl 12791
law 12910
subst 12793 12785 12633 12909 12911
+ 1 12788
= 12789 12913
= 12787 1
* 64 51
* 64 117
+ 12916 12917
* 4380 51
* 4380 132
+ 12919 12920
= 12921 1
+ 64 12917
+ 4380 12920
= 12924 12652
* 4380 1
* 5 70
= 12926 12927
spec 85 5 6043
spec 12928 117 12929
refl 12923
law 12931
subst 12925 12917 12615 12930 12932
+ 1 12920
= 12921 12934
spec 53 64 1778
refl 12918
law 12937
subst 12935 12916 64 12936 12938
subst 12922 12923 12776 12933 12939
* 4380 318
+ 12919 12926
= 12941 12942
* 4599 8
* 4599 5
* 4599 1
+ 12945 12946
= 12944 12947
all 12948
spec 74 64 1778
spec 12949 51 12950
spec 12943 117 12951
subst 12915 12918 12776 12940 12952
refl 12786
law 12954
subst 12914 12784 12776 12953 12955
subst 12790 12791 12777 12912 12956
* 12773 1
+ 12926 12898
= 12958 12959
* 12683 1
+ 12946 59
= 12961 12962
all 12963
spec 80 64 1778
spec 12964 12769 12965
spec 12960 6106 12966
subst 12775 12786 12777 12957 12967
subst 12775 12777 12635 12783 12968
* 12770 402
* 12773 312
= 12971 12958
= 312 1
spec 12402 51 12403
= 1 6174
= 6174 1
= 12187 198
add0 117
law 12978
refl 6141
law 12980
subst 12977 5881 117 12979 12981
addS 117 0
law 12983
subst 12976 6141 402 12982 12984
refl 6137
law 12986
subst 12975 6137 402 12985 12987
subst 12973 6137 6106 12974 12988
refl 12970
law 12990
subst 12972 402 6106 12989 12991
* 1 312
= 12628 12993
= 12627 1
+ 64 12616
+ 12996 17
+ 4380 5229
+ 12998 1
+ 4380 12666
= 12999 13000
spec 12762 12616 12763
spec 13001 17 13002
= 12627 6133
= 12626 1
* 1 12676
* 5 25
+ 4380 59
= 13007 13008
spec 73 5 12061
spec 13009 4599 13010
= 12626 59
= 12611 1
= 12611 42
spec 5254 17 5255
refl 544
law 13016
subst 13014 452 4599 13015 13017
subst 13013 12683 12676 12692 13018
refl 547
law 13020
subst 13012 544 12676 13019 13021
subst 13005 13006 12996 13011 13022
refl 548
law 13024
subst 13004 547 12996 13023 13025
subst 12995 12997 12770 13003 13026
refl 549
law 13028
subst 12994 548 12770 13027 13029
subst 12768 12970 12771 12992 13030
subst 12768 12771 12635 12969 13031
refl 550
law 13033
subst 12767 549 12635 13032 13034
subst 12631 12636 12625 12766 13035
subst 12630 550 12625 13036 13034
+ 12619 12676
+ 12616 13038
+ 12615 13039
+ 64 13040
+ 17 13041
+ 17 3566
+ 12640 13043
+ 5229 13044
+ 12637 13045
+ 4380 13046
+ 117 13047
= 13048 1
+ 17 13040
+ 64 13050
+ 117 13046
+ 4380 13052
= 13053 12652
= 13052 1
+ 17 13039
+ 12615 13056
+ 117 13045
+ 12637 13058
= 13059 12659
= 13058 1
+ 17 13038
+ 12616 13062
+ 117 13044
+ 5229 13064
= 13065 12666
= 13064 1
+ 12619 12677
+ 117 13043
+ 12640 13069
= 13070 12673
refl 13068
law 13072
subst 13071 12677 12621 12682 13073
+ 117 12673
+ 12640 118
= 13075 13076
spec 6170 12619 6171
spec 13077 12676 13078
subst 13067 13068 12622 13074 13079
refl 13063
law 13081
subst 13066 13062 12622 13080 13082
+ 117 12666
+ 5229 118
= 13084 13085
spec 6170 12616 6171
spec 13086 13038 13087
subst 13061 13063 12623 13083 13088
refl 13057
law 13090
subst 13060 13056 12623 13089 13091
+ 117 12659
+ 12637 118
= 13093 13094
spec 6170 12615 6171
spec 13095 13039 13096
subst 13055 13057 12624 13092 13097
refl 13051
law 13099
subst 13054 13050 12624 13098 13100
+ 117 12652
+ 4380 118
= 13102 13103
spec 6170 64 6171
spec 13104 13040 13105
subst 13049 13051 12625 13101 13106
= 12613 118
= 12612 1
+ 1 1140
+ 51 13110
* 13111 12676
+ 5 5235
+ 51 13113
* 13114 13043
= 13115 1
+ 12615 12795
+ 64 13117
+ 12676 13118
+ 12637 12797
+ 4380 13120
+ 13043 13121
= 13122 1
+ 12619 4599
+ 12616 13124
+ 12615 13125
+ 64 13126
+ 5 13127
+ 12640 3566
+ 5229 13129
+ 12637 13130
+ 4380 13131
+ 17 13132
= 13133 1
+ 5 13126
+ 64 13135
+ 17 13131
+ 4380 13137
= 13138 12652
= 13137 1
+ 5 13125
+ 12615 13141
+ 17 13130
+ 12637 13143
= 13144 12659
= 13143 1
+ 5 13124
+ 12616 13147
+ 17 13129
+ 5229 13149
= 13150 12666
+ 17 12673
+ 12640 25
= 13152 13153
spec 12256 12619 12257
spec 13154 4599 13155
refl 13148
law 13157
subst 13151 13147 13038 13156 13158
+ 17 12666
+ 5229 25
= 13160 13161
spec 12256 12616 12257
spec 13162 13124 13163
subst 13146 13148 13039 13159 13164
refl 13142
law 13166
subst 13145 13141 13039 13165 13167
+ 17 12659
+ 12637 25
= 13169 13170
spec 12256 12615 12257
spec 13171 13125 13172
subst 13140 13142 13040 13168 13173
refl 13136
law 13175
subst 13139 13135 13040 13174 13176
+ 17 12652
+ 4380 25
= 13178 13179
spec 12256 64 12257
spec 13180 13126 13181
subst 13134 13136 13041 13177 13182
+ 4599 13118
+ 5 13184
+ 3566 13121
+ 17 13186
= 13187 25
= 13186 1
+ 4599 13117
+ 64 13190
+ 3566 13120
+ 4380 13192
= 13193 12652
= 13192 1
+ 4599 12795
+ 12615 13196
+ 3566 12797
+ 12637 13198
= 13199 12659
= 13198 1
+ 4599 12619
+ 12616 13202
+ 3566 12640
+ 5229 13204
= 13205 12666
spec 12690 12619 12691
refl 13203
law 13208
subst 13206 13202 13124 13207 13209
+ 3566 12666
+ 5229 12688
= 13211 13212
+ 5232 8
+ 5232 1
+ 5 13215
= 13214 13216
all 13217
spec 34 4599 1778
spec 13218 12616 13219
spec 13213 12619 13220
subst 13201 13203 13125 13210 13221
refl 13197
law 13223
subst 13200 13196 13125 13222 13224
+ 3566 12659
+ 12637 12688
= 13226 13227
spec 13218 12615 13219
spec 13228 12795 13229
subst 13195 13197 13126 13225 13230
refl 13191
law 13232
subst 13194 13190 13126 13231 13233
+ 3566 12652
+ 4380 12688
= 13235 13236
spec 13218 64 13219
spec 13237 13117 13238
subst 13189 13191 13127 13234 13239
refl 13185
law 13241
subst 13188 13184 13127 13240 13242
+ 13043 1
+ 17 12688
= 13244 13245
spec 11915 4599 11916
spec 13246 13118 13247
subst 13123 13185 13128 13243 13248
subst 13123 13128 13041 13183 13249
* 51 12676
* 13110 12676
+ 13251 13252
* 51 13043
* 13113 13043
+ 13254 13255
= 13256 1
+ 12676 13252
+ 13043 13255
= 13259 13244
= 13255 1
+ 12615 12619
+ 12996 13262
+ 12637 12640
+ 12998 13264
= 13265 1
+ 12616 13262
+ 64 13267
+ 5229 13264
+ 4380 13269
= 13270 12652
+ 5229 12659
+ 12637 12666
= 13272 13273
+ 12727 1
+ 5 13275
= 12730 13276
all 13277
spec 34 12616 1778
spec 13278 12615 13279
spec 13274 12619 13280
refl 13268
law 13282
subst 13271 13267 13117 13281 13283
spec 13001 13262 13002
subst 13266 13268 13118 13284 13285
* 1140 12676
+ 13006 13287
* 5 13043
* 5235 13043
+ 13289 13290
= 13291 1
+ 12996 13287
+ 12998 13290
= 13294 12999
= 13290 1
* 1140 5
* 1140 4599
+ 13297 13298
* 5235 17
* 5235 3566
+ 13300 13301
= 13302 1
+ 12615 13298
+ 12637 13301
= 13305 12659
= 13301 1
* 117 4599
* 1 13308
* 132 3566
* 5 13310
= 13311 59
= 13310 1
* 452 117
* 5218 132
= 13315 3300
refl 13314
law 13317
subst 13316 452 4599 13015 13318
= 1 13315
* 5218 1
* 132 360
= 13321 13322
spec 5267 17 5268
spec 13323 117 13324
subst 13320 13314 13308 13325 13318
subst 13313 13314 12850 13319 13326
subst 13313 12850 12618 12861 13327
refl 13309
law 13329
subst 13312 13308 12618 13328 13330
spec 6042 4599 6044
subst 13307 13309 12619 13331 13332
refl 13304
law 13334
subst 13306 13298 12619 13333 13335
+ 1 13301
= 13302 13337
= 13300 1
* 1 153
* 5 151
= 13341 59
refl 13340
law 13343
subst 13342 153 5240 5256 13344
spec 6042 5 6044
subst 13339 13340 12615 13345 13346
refl 13299
law 13348
subst 13338 13297 12615 13347 13349
subst 13303 13304 13262 13336 13350
* 5235 25
+ 13300 6040
= 13352 13353
* 5237 8
* 5237 5
* 5237 1
+ 13356 13357
= 13355 13358
all 13359
spec 74 1140 1778
spec 13360 5 13361
spec 13354 4599 13362
subst 13296 13299 13262 13351 13363
refl 13293
law 13365
subst 13295 13287 13262 13364 13366
+ 1 13290
= 13291 13368
refl 13288
law 13370
subst 13369 13006 12996 13011 13371
subst 13292 13293 13263 13367 13372
* 13113 1
+ 59 6040
= 13374 13375
spec 79 1140 12087
spec 13376 12676 13377
subst 13261 13288 13263 13373 13378
subst 13261 13263 13118 13286 13379
refl 13258
law 13381
subst 13260 13252 13118 13380 13382
+ 1 13255
= 13256 13384
= 13254 1
* 51 4599
+ 241 13387
* 51 3566
+ 2683 13389
= 13390 1
+ 5 13387
+ 17 13389
= 13393 25
spec 56 4599 1778
refl 13392
law 13396
subst 13394 13387 4599 13395 13397
+ 1 13389
= 13390 13399
spec 56 5 1778
refl 13388
law 13402
subst 13400 241 5 13401 13403
subst 13391 13392 12676 13398 13404
* 51 25
+ 2683 55
= 13406 13407
* 51 8
+ 241 55
= 13409 13410
all 13411
spec 74 51 1778
spec 13412 5 13413
spec 13408 4599 13414
subst 13386 13388 12676 13405 13415
refl 13253
law 13417
subst 13385 13251 12676 13416 13418
subst 13257 13258 13119 13383 13419
* 13114 1
+ 55 13374
= 13421 13422
spec 12176 13110 12177
spec 13423 12676 13424
subst 13116 13253 13119 13420 13425
subst 13116 13119 13041 13250 13426
* 13111 544
* 13114 12611
= 13429 13421
refl 13428
law 13431
subst 13430 544 12676 13019 13432
* 1 12611
= 12612 13434
= 760 1
+ 13110 51
+ 13113 51
= 13438 1
+ 51 1140
+ 1 13440
+ 5 318
+ 51 8
= 13442 13443
spec 34 1 1778
spec 33 51 13445
spec 13444 1140 13446
+ 1140 51
+ 1 13448
+ 5235 51
+ 5 13450
= 13451 8
+ 5235 1
+ 1 5235
= 13453 13454
spec 15 1140 1778
spec 13455 51 13456
refl 13449
law 13458
subst 13452 13448 13440 13457 13459
+ 13113 1
+ 5 13453
= 13461 13462
spec 22 1140 11957
spec 13463 51 13464
subst 13439 13449 13441 13460 13465
subst 13439 13441 13111 13447 13466
s 13110
= 1 13438
+ 13110 0
s 13470
+ 13113 0
s 13472
= 13473 198
add0 13110
law 13475
refl 13471
law 13477
subst 13474 13470 13110 13476 13478
addS 13110 0
law 13480
subst 13439 13471 13468 13479 13481
refl 13437
law 13483
subst 13469 13437 13468 13482 13484
= 760 198
= 662 1
* 6106 1
* 6162 5
= 13489 1
+ 55 360
+ 241 4613
= 13492 1
+ 1 360
+ 5 4613
= 13495 8
refl 13494
law 13497
subst 13496 360 1140 6047 13498
+ 1 4613
= 13492 13500
refl 13491
law 13502
subst 13501 55 1 3565 13503
subst 13493 13494 13110 13499 13504
* 6162 1
+ 55 996
= 13506 13507
spec 12176 117 12177
spec 13508 1 13509
subst 13490 13491 13110 13505 13510
= 662 64
refl 407
law 13513
subst 13512 402 6106 12989 13514
subst 13487 13488 13110 13511 13515
refl 543
law 13517
subst 13486 407 13110 13516 13518
subst 13436 13468 13437 13485 13519
subst 13436 13437 13111 13467 13520
refl 545
law 13522
subst 13435 543 13111 13521 13523
subst 13109 13428 13112 13433 13524
subst 13109 13112 13041 13427 13525
refl 546
law 13527
subst 13108 545 13041 13526 13528
subst 12614 13042 12625 13107 13529
subst 12614 12625 550 13037 13530
gen 13531
gen 13532
gen 13533
gen 13534
mp 555 12610 13535
intro 13536
imp 522 11378
all 13538
imp 13539 89
all 13540
imp 13541 89
imp 209 13542
all 13543
spec 13543 1 1778
mp 97 13545 7850
intro 13546
imp 406 11378
all 13548
imp 13549 89
all 13550
imp 13551 89
imp 339 13552
imp 13543 13553
all 13554
imp 7568 533
all 13556
imp 13557 89
all 13558
imp 13559 89
imp 102 13560
ind 13543
* 6 117
s 13563
* 13564 1
* 261 0
s 13566
= 13565 13567
imp 13568 89
all 13569
imp 13570 89
imp 7568 13571
all 13572
spec 13558 0 1778
mp 13573 13574 7591
intro 13575
intro 13576
mp 13561 13562 13577
spec 10596 5 10597
mp 107 13579 10599
mp 339 13580 1778
mp 209 1778 13581
= 7 312
imp 13583 89
all 13584
imp 13585 89
* 10077 17
s 13587
= 11388 13588
imp 13589 89
all 13590
imp 13591 89
imp 13586 13592
all 13593
imp 13594 89
all 13595
imp 13596 89
* 483 5
= 13598 11584
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
all 13603
= 118 117
imp 13605 89
all 13606
imp 13607 89
* 613 5
= 13609 11595
imp 13610 89
all 13611
imp 13612 89
imp 13613 89
all 13614
imp 13615 89
imp 8299 13616
imp 11523 13617
imp 10075 13618
imp 10072 13619
imp 9630 2768
imp 351 13621
all 13622
* 779 5
s 11620
= 13624 13625
imp 13626 89
all 13627
imp 13628 89
imp 13629 89
all 13630
imp 13631 89
imp 339 13632
imp 10202 13633
imp 13623 13634
imp 10121 13635
all 13636
= 318 618
imp 13638 89
all 13639
imp 13640 89
imp 467 2824
imp 351 13642
all 13643
* 812 5
* 9339 1
s 13646
= 13645 13647
imp 13648 89
all 13649
imp 13650 89
imp 13651 89
all 13652
imp 13653 89
imp 339 13654
imp 478 13655
imp 13644 13656
imp 13641 13657
all 13658
all 13659
spec 499 117 1778
spec 13660 17 13661
spec 13637 17 13662
spec 13620 5 13663
mp 463 13664 1778
mp 474 13665 1778
spec 97 17 1778
mp 13608 13666 13667
mp 834 13668 1778
= 7 657
imp 13670 89
all 13671
imp 13672 89
* 11725 17
s 13674
= 11757 13675
imp 13676 89
all 13677
imp 13678 89
imp 13673 13679
all 13680
imp 13681 89
all 13682
imp 13683 89
= 7 883
imp 13685 89
all 13686
imp 13687 89
* 10346 1
* 10377 17
s 13690
= 13689 13691
imp 13692 89
all 13693
imp 13694 89
imp 13688 13695
all 13696
imp 13697 89
all 13698
imp 13699 89
* 132 13675
+ 13701 17
* 11725 13702
s 13703
= 11757 13704
imp 13705 89
all 13706
imp 13707 89
imp 13673 13708
all 13709
* 17 11584
+ 13711 1
spec 13698 13712 1778
* 812 1
= 13714 5
imp 13715 89
all 13716
imp 13717 89
s 11834
* 11437 13719
* 117 13719
+ 13721 5
* 10077 13722
s 13723
= 1 13704
* 11725 1
s 13726
* 132 13727
+ 13728 1
* 11725 13729
s 13730
* 11727 13727
= 13731 13732
* 10377 1
s 13734
* 5 13735
+ 13736 1
* 10377 13737
s 13738
* 10377 5
s 13740
* 13741 13735
= 13739 13742
all 13743
spec 510 10077 1778
spec 13744 117 13745
spec 13733 5 13746
refl 13724
law 13748
subst 13725 13724 13720 13747 13749
imp 8111 89
* 11727 13675
= 11757 13752
imp 13753 89
all 13754
imp 13755 89
* 10377 275
s 13757
= 13714 13758
imp 13759 89
all 13760
imp 13761 89
* 13758 5
= 13714 13763
imp 13764 89
all 13765
imp 13766 89
imp 13762 13767
= 11677 17
imp 13769 89
all 13770
imp 13771 89
= 11677 69
imp 13773 89
all 13774
imp 13775 89
imp 13772 13776
all 13777
* 198 611
s 13779
spec 371 13780 1778
spec 13778 11437 13781
spec 13768 13719 13782
= 13689 13758
imp 13784 89
all 13785
imp 13786 89
imp 11754 13787
spec 13788 1 1778
spec 215 1 1778
spec 214 132 13790
spec 237 1 1778
spec 236 132 13792
mp 13673 13793 1778
mp 2731 13791 13794
mp 13751 13795 1778
mp 7827 13789 13796
mp 11761 13783 13797
mp 13756 1778 13798
intro 13799
* 10377 117
s 13801
* 13758 13802
= 13689 13803
imp 13804 89
all 13805
imp 13806 89
subst 1974 1 132 1778 2077
* 883 784
s 13809
* 13810 1
= 13811 5
imp 13812 89
all 13813
imp 13814 89
* 13719 11437
= 1 13752
* 11727 1
* 1 11727
= 13818 13819
spec 66 11437 1778
spec 13820 13719 13821
refl 13720
law 13823
subst 13817 13720 13816 13822 13824
* 9309 1
= 13826 13675
imp 13827 89
all 13828
imp 13829 89
= 13811 13802
imp 13831 89
all 13832
imp 13833 89
* 13802 5
= 13811 13835
imp 13836 89
all 13837
imp 13838 89
imp 13834 13839
* 1345 817
s 13841
* 13842 1
= 13843 17
imp 13844 89
all 13845
imp 13846 89
= 13843 69
imp 13848 89
all 13849
imp 13850 89
imp 13847 13851
all 13852
spec 371 9280 1778
spec 13853 13719 13854
spec 13840 11437 13855
* 9280 17
= 13857 13719
spec 13828 17 1778
mp 13858 13859 1778
intro 13860
mp 13830 13856 13861
subst 13815 13816 13720 13825 13862
subst 13807 132 1 13808 13863
mp 13756 1778 13864
intro 13865
mp 13751 13800 13866
intro 13867
dne 13868
subst 13718 13720 13724 13750 13869
intro 13870
gen 13871
mp 13710 13713 13872
intro 13873
mp 13700 1778 13874
intro 13875
gen 13876
mp 13601 1778 13877
intro 13878
dne 13879
mp 13684 1778 13880
intro 13881
gen 13882
mp 13604 13669 13883
intro 13884
dne 13885
mp 13597 1778 13886
intro 13887
gen 13888
mp 13541 13582 13889
intro 13890
dne 13891
intro 13892
intro 13893
gen 13894
mp 13555 13578 13895
mp 13544 13547 13896
intro 13897
intro 13898
gen 13899
gen 13900
mp 542 13537 13901
intro 13902
s 153
* 17 13904
+ 13905 5
* 117 13906
s 13907
= 13908 1
* 17 17
* 5 13910
* 1 13911
+ 1428 4380
+ 13912 13913
+ 51 13914
s 452
* 13916 13904
= 1 13917
= 13917 1
+ 51 4380
+ 51 1428
* 13920 13921
+ 51 4599
+ 51 5240
* 13923 13924
= 13925 1
+ 13912 4380
+ 13921 13927
* 5 12618
+ 13929 4599
+ 13924 13930
= 13931 1
+ 1428 13927
+ 51 13933
+ 5240 13930
+ 51 13935
= 13936 318
+ 13929 1
+ 5240 13938
+ 5240 1
+ 13929 13940
= 13939 13941
+ 5220 8
+ 5220 1
+ 5 13944
= 13943 13945
all 13946
spec 34 1428 1778
spec 13947 13912 13948
spec 13942 4380 13949
refl 13934
law 13951
subst 13937 13933 13914 13950 13952
+ 13924 1
+ 51 13940
= 13954 13955
+ 12172 1
= 13957 13443
all 13958
spec 23 51 1778
spec 13959 1428 13960
spec 13956 13927 13961
subst 13932 13934 13915 13953 13962
* 51 13921
* 4380 13921
+ 13964 13965
* 51 13924
* 4599 13924
+ 13967 13968
= 13969 1
+ 13921 13965
+ 13924 13968
= 13972 13954
= 13968 1
+ 4380 13912
+ 4599 1
+ 1 4599
= 13976 13977
spec 15 4380 1778
spec 13978 13912 13979
* 4380 1428
+ 12919 13981
* 4599 51
* 4599 5240
+ 13983 13984
= 13985 1
+ 4380 13981
+ 4599 13984
= 13988 13976
= 13984 1
* 1 13910
* 5 13991
* 5 12617
* 17 13993
= 13994 1
* 64 13910
spec 12928 13910 12929
* 59 13910
* 69 12617
* 1 12617
= 13999 14000
= 70 1428
spec 66 5 1778
spec 14002 1 14003
refl 13998
law 14005
subst 14001 59 64 14004 14006
= 1 13999
spec 5248 1 5249
spec 84 13910 14009
subst 14008 13998 13992 14010 14006
subst 13995 13998 13996 14007 14011
subst 13995 13996 13912 13997 14012
* 17 1428
* 5 14014
* 117 5240
* 17 14016
= 14017 70
= 14016 1
* 1428 17
* 5240 1
* 5 360
= 14021 14022
spec 85 17 6043
spec 14023 17 14024
* 70 17
* 153 117
= 14027 1140
= 360 1140
spec 66 17 1778
spec 14029 1 14030
refl 14026
law 14032
subst 14028 70 1428 14031 14033
= 1 14027
spec 12858 1 12859
spec 5247 17 14036
subst 14035 14026 14014 14037 14033
subst 14019 14026 14020 14034 14038
subst 14019 14020 13991 14025 14039
refl 14015
law 14041
subst 14018 14014 13991 14040 14042
* 17 360
= 12946 14044
spec 5248 17 5249
spec 14045 1428 14046
subst 13990 14015 13992 14043 14047
subst 13990 13992 13912 14013 14048
refl 13987
law 14050
subst 13989 13981 13912 14049 14051
+ 1 13984
= 13985 14053
spec 53 4380 1778
refl 13982
law 14056
subst 14054 12919 4380 14055 14057
subst 13986 13987 13975 14052 14058
* 4599 318
+ 13983 12946
= 14060 14061
* 3566 8
+ 5231 12855
= 14063 14064
all 14065
spec 74 4380 1778
spec 14066 51 14067
spec 14062 1428 14068
subst 13974 13982 13975 14059 14069
subst 13974 13975 13927 13980 14070
refl 13971
law 14072
subst 13973 13965 13927 14071 14073
+ 1 13968
= 13969 14075
= 13967 1
* 51 51
* 51 1428
+ 14078 14079
* 51 5240
+ 14078 14081
= 14082 1
+ 51 14079
+ 51 14081
= 14085 318
spec 56 1428 1778
refl 14084
law 14088
subst 14086 14079 1428 14087 14089
+ 1 14081
= 14082 14091
spec 56 51 1778
refl 14080
law 14094
subst 14092 14078 51 14093 14095
subst 14083 14084 13921 14090 14096
* 51 318
+ 14078 55
= 14098 14099
spec 13412 51 13413
spec 14100 1428 14101
subst 14077 14080 13921 14097 14102
refl 13966
law 14104
subst 14076 13964 13921 14103 14105
subst 13970 13971 13928 14074 14106
* 13923 1
+ 55 12946
= 14108 14109
spec 12176 4380 12177
spec 14110 13921 14111
subst 13926 13966 13928 14107 14112
subst 13926 13928 13915 13963 14113
* 13920 501
* 13923 13904
= 14116 14108
= 13904 1
+ 1428 51
+ 1 5240
= 13940 14120
spec 15 1428 1778
spec 14121 51 14122
s 1428
+ 5240 51
= 1 14125
= 14125 1
+ 1428 0
s 14128
+ 5240 0
s 14130
= 14131 198
add0 1428
law 14133
refl 14129
law 14135
subst 14132 14128 1428 14134 14136
addS 1428 0
law 14138
subst 14127 14129 14124 14137 14139
refl 14119
law 14141
subst 14126 14119 14124 14140 14142
= 13904 198
refl 501
law 14145
subst 14144 70 1428 14031 14146
subst 14118 14124 14119 14143 14147
subst 14118 14119 13921 14123 14148
refl 14115
law 14150
subst 14117 501 13921 14149 14151
* 1 13904
= 13917 14153
= 13916 1
+ 4380 51
spec 13978 51 13979
s 4380
+ 4599 51
= 1 14159
= 14159 1
+ 4380 0
s 14162
+ 4599 0
s 14164
= 14165 198
add0 4380
law 14167
refl 14163
law 14169
subst 14166 14162 4380 14168 14170
addS 4380 0
law 14172
subst 14161 14163 14158 14171 14173
refl 14156
law 14175
subst 14160 14156 14158 14174 14176
= 13916 198
spec 14029 5 14030
refl 506
law 14180
subst 14178 69 4380 14179 14181
subst 14155 14158 14156 14177 14182
subst 14155 14156 13920 14157 14183
refl 507
law 14185
subst 14154 506 13920 14184 14186
subst 13919 14115 13922 14152 14187
subst 13919 13922 13915 14114 14188
subst 13918 507 13915 14189 14186
+ 13914 51
+ 5240 4599
+ 13929 14192
+ 14193 51
= 14194 1
+ 51 13913
+ 13912 14196
+ 13929 318
+ 51 13938
= 14198 14199
* 17 12639
+ 14201 8
+ 14201 1
+ 5 14203
= 14202 14204
all 14205
spec 34 13912 1778
spec 14206 51 14207
spec 14200 13913 14208
+ 13913 51
+ 13912 14210
+ 14192 51
+ 13929 14212
= 14213 13938
= 14212 1
+ 1428 13920
+ 5240 318
= 14217 13955
spec 13947 51 13948
spec 14218 4380 14219
+ 1428 14156
+ 5240 14159
= 14222 13940
refl 14221
law 14224
subst 14223 14156 13920 14157 14225
+ 14192 1
+ 5240 13976
= 14227 14228
+ 5220 5
+ 14230 1
= 14231 13943
all 14232
spec 23 1428 1778
spec 14233 4380 14234
spec 14229 51 14235
subst 14215 14221 14216 14226 14236
subst 14215 14216 14196 14220 14237
refl 14211
law 14239
subst 14214 14210 14196 14238 14240
+ 14193 1
+ 13929 14227
= 14242 14243
+ 14201 5
+ 14245 1
= 14246 14202
all 14247
spec 23 13912 1778
spec 14248 13913 14249
spec 14244 51 14250
subst 14195 14211 14197 14241 14251
subst 14195 14197 13915 14209 14252
s 13914
= 1 14194
+ 13914 0
s 14256
+ 14193 0
s 14258
= 14259 198
add0 13914
law 14261
refl 14257
law 14263
subst 14260 14256 13914 14262 14264
addS 13914 0
law 14266
subst 14195 14257 14254 14265 14267
refl 14191
law 14269
subst 14255 14191 14254 14268 14270
= 13908 198
= 13907 1
* 1 4380
+ 14274 5
+ 1 14275
* 17 14276
* 5 4599
+ 14278 17
+ 5 14279
* 117 14280
= 14281 1
* 17 14275
+ 70 14283
* 117 14279
+ 153 14285
= 14286 1
+ 1428 14283
+ 5240 14285
= 14289 13940
= 14285 1
* 17 14274
+ 14292 69
* 117 14278
+ 14294 452
= 14295 1
+ 13912 69
+ 13929 452
= 14298 13938
refl 14297
law 14300
subst 14299 69 4380 14179 14301
+ 1 452
= 14295 14303
= 14294 1
* 17 4380
* 1 14306
* 5 13308
= 14308 59
= 13308 1
* 4380 17
spec 14045 17 14046
* 69 17
= 13314 1140
refl 14313
law 14315
subst 14314 69 4380 14179 14316
= 1 13314
* 117 70
= 1285 14319
spec 12858 5 12859
spec 14320 17 14321
subst 14318 14313 14306 14322 14316
subst 14310 14313 14311 14317 14323
subst 14310 14311 13911 14312 14324
refl 14307
law 14326
subst 14309 14306 13911 14325 14327
* 1428 4380
spec 14023 4380 14024
* 70 4380
* 153 4599
= 14332 12616
refl 14331
law 14334
subst 14333 70 1428 14031 14335
= 1 14332
spec 5247 4380 14036
subst 14337 14331 14292 14338 14335
subst 14305 14331 14329 14336 14339
subst 14305 14329 14307 14330 14340
subst 14305 14307 13912 14328 14341
refl 14293
law 14343
subst 14304 14292 13912 14342 14344
subst 14296 14297 13927 14302 14345
+ 14278 1
* 117 14347
+ 14294 360
= 14348 14349
spec 12828 14274 12829
spec 14350 5 14351
subst 14291 14293 13927 14346 14352
refl 14288
law 14354
subst 14290 14283 13927 14353 14355
+ 1 14285
= 14286 14357
refl 14284
law 14359
subst 14358 70 1428 14031 14360
subst 14287 14288 13933 14356 14361
spec 12828 1 12829
spec 12024 14275 14363
subst 14282 14284 13933 14362 14364
subst 14282 13933 13914 13950 14365
= 13907 360
= 13906 1
+ 14275 1
+ 14279 5
= 14370 1
+ 14274 13
+ 14278 8
+ 5 14347
= 14373 14374
* 17 3566
+ 14376 8
+ 14376 1
+ 5 14378
= 14377 14379
all 14380
spec 34 14274 1778
spec 14381 1 14382
spec 14375 5 14383
+ 14274 8
+ 14278 18
= 14386 14347
refl 14385
law 14388
subst 14387 8 13 12214 14389
+ 14279 1
+ 14278 25
= 14391 14392
+ 14376 5
+ 14394 1
= 14395 14377
all 14396
spec 23 14274 1778
spec 14397 5 14398
spec 14393 1 14399
subst 14371 14385 14372 14390 14400
subst 14371 14372 14276 14384 14401
= 13906 13
= 13905 1
* 5 13921
* 17 13924
= 14406 1
+ 5 14274
spec 11351 14274 11352
* 5 1428
+ 12008 14410
* 17 5240
+ 12011 14412
= 14413 1
+ 5 14410
+ 17 14412
= 14416 25
= 14412 1
* 64 17
spec 12928 17 12929
* 59 17
* 69 117
= 14422 1140
refl 14421
law 14424
subst 14423 59 64 14004 14425
= 1 14422
spec 84 17 14009
subst 14427 14421 14410 14428 14425
subst 14418 14421 14419 14426 14429
subst 14418 14419 14274 14420 14430
refl 14415
law 14432
subst 14417 14410 14274 14431 14433
+ 1 14412
= 14413 14435
refl 14411
law 14437
subst 14436 12008 5 5851 14438
subst 14414 14415 14408 14434 14439
spec 12040 1428 12041
subst 14407 14411 14408 14440 14441
subst 14407 14408 14275 14409 14442
= 13905 70
refl 502
law 14445
subst 14444 501 13921 14149 14446
subst 14404 14405 14275 14443 14447
refl 503
law 14449
subst 14403 502 14275 14448 14450
subst 14368 14369 14276 14402 14451
refl 504
law 14453
subst 14367 503 14276 14452 14454
subst 14273 14277 13914 14366 14455
refl 505
law 14457
subst 14272 504 13914 14456 14458
subst 13909 14254 14191 14271 14459
subst 13909 14191 13915 14253 14460
subst 13909 13915 507 14190 14461
gen 14462
gen 14463
gen 14464
mp 511 13903 14465
intro 14466
* 8662 5
* 9280 1
s 14469
= 14468 14470
imp 14471 89
all 14472
imp 14473 89
imp 14474 89
all 14475
imp 14476 89
= 58 275
imp 14478 89
all 14479
spec 10074 198 1778
spec 346 1 1778
mp 346 14481 14482
= 118 132
imp 14484 89
all 14485
imp 14486 89
imp 729 191
imp 9925 14488
spec 7581 17 7582
spec 14489 117 14490
+ 198 5
= 14492 17
spec 520 5 1778
+ 6 17
= 14495 1
+ 51 13
+ 173 5
= 1 14498
= 14498 1
+ 6104 5
= 14501 1
+ 51 18
= 14503 318
refl 13443
law 14505
subst 14504 8 13 12214 14506
+ 6104 1
+ 51 25
= 14508 14509
spec 13959 5 13960
spec 14510 1 14511
subst 14502 13443 14497 14507 14512
= 14498 13
= 173 1
spec 11351 51 11352
= 1 6132
= 6132 1
= 6140 198
add0 5
law 14520
refl 7735
law 14522
subst 14519 7734 5 14521 14523
addS 5 0
law 14525
subst 14518 7735 6 14524 14526
refl 7729
law 14528
subst 14517 7729 6 14527 14529
subst 14515 7729 12172 14516 14530
refl 7
law 14532
subst 14514 6 12172 14531 14533
subst 14500 13957 14497 14513 14534
subst 14499 7 14497 14535 14533
+ 318 5
spec 13959 1 13960
spec 13958 5 14538
= 14495 42
refl 14492
law 14541
subst 14540 198 318 7755 14542
subst 14496 14537 14497 14539 14543
subst 14496 14497 7 14536 14544
subst 14496 7 17 1778 14545
mp 14493 14494 14546
intro 14547
mp 522 14491 14548
mp 14487 14549 1778
mp 8299 14483 14550
* 10224 5
s 13826
= 14552 14553
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
all 14558
imp 14559 89
* 8662 1
* 8661 8661
* 8661 14562
s 14563
= 14561 14564
imp 14565 89
all 14566
= 318 8661
imp 14568 89
all 14569
imp 14570 89
spec 450 479 1778
= 318 662
imp 14573 89
all 14574
imp 14575 89
imp 351 14576
imp 11531 14577
spec 358 173 1778
spec 14578 275 14579
mp 11527 14580 11562
mp 10121 14581 1778
mp 14571 14572 14582
* 657 784
s 14584
* 14585 5
s 13811
= 14586 14587
imp 14588 89
all 14589
imp 14590 89
imp 14591 89
all 14592
imp 14593 89
* 312 17
* 312 10223
* 14595 14596
+ 14597 5
* 10224 14598
= 14599 14553
imp 14600 89
all 14601
imp 14602 89
* 402 8661
* 3759 14604
+ 14605 1
spec 14592 14606 1778
* 8662 14606
* 9280 14605
s 14609
= 14608 14610
spec 14601 14605 1778
= 14599 1
* 8662 14605
+ 14614 14561
* 10224 14597
+ 14616 14552
= 14617 1
+ 14614 14564
* 10223 10223
* 10223 14620
s 14621
+ 14616 14622
= 14623 1
* 612 14605
s 14625
+ 14614 14626
* 9218 14597
s 14628
+ 14616 14629
= 14630 1
+ 8662 612
* 14632 14605
s 14633
+ 10224 9218
* 14635 14597
s 14636
* 1 14597
s 14638
= 14637 14639
= 1 9309
= 9309 1
+ 402 173
* 14643 611
s 14644
+ 312 402
* 14646 618
s 14647
= 14648 1
+ 8661 612
s 14650
= 1 14635
+ 10224 1
+ 10223 1
s 14654
= 14653 14655
spec 11 8661 1778
spec 14656 612 14657
refl 14632
law 14659
subst 14652 14632 14651 14658 14660
= 14648 198
* 14646 1
+ 665 407
= 14663 14664
+ 657 5
* 14666 1
+ 10822 59
= 14667 14668
all 14669
spec 80 402 1778
spec 14670 173 14671
spec 14665 611 14672
refl 14645
law 14674
subst 14662 14644 14650 14673 14675
subst 14649 14651 14632 14661 14676
s 5936
= 9309 14678
+ 402 17
s 14680
= 1 14646
addS 402 17
law 14683
refl 14643
law 14685
subst 14682 14643 14681 14684 14686
= 657 198
+ 312 117
= 1 14689
refl 14680
law 14691
subst 14690 14680 132 1778 14692
refl 312
law 14694
subst 14688 132 14680 14693 14695
subst 12183 14681 14643 14687 14696
refl 9280
law 14698
subst 14679 312 14643 14697 14699
subst 14642 14645 14632 14677 14700
subst 14641 9280 14632 14701 14699
refl 14634
law 14703
subst 14640 14632 9280 14702 14704
+ 14614 14625
s 14706
+ 14616 14628
s 14708
= 14709 198
= 1 14636
* 14635 1
* 10224 1
* 9218 1
+ 14713 14714
= 14712 14715
+ 14585 5
* 14717 1
* 14585 1
+ 14719 59
= 14718 14720
all 14721
spec 80 8662 1778
spec 14722 612 14723
spec 14716 14605 14724
refl 14633
law 14726
subst 14711 14633 14706 14725 14727
refl 14707
law 14729
subst 14710 14706 14633 14728 14730
addS 14614 14625
law 14732
subst 14631 14707 14634 14731 14733
subst 14631 14634 14610 14705 14734
+ 14616 198
= 14623 14736
= 1 14628
= 14628 1
* 173 3759
* 611 14604
* 14740 14741
* 618 14596
* 1 14743
= 14744 14621
* 402 14595
= 1 14746
= 14746 1
* 173 5
* 402 14749
* 402 17
* 312 14751
= 14752 665
refl 14750
law 14754
subst 14753 14749 611 1778 14755
+ 14278 5240
+ 4380 14757
+ 5 14758
= 1 14752
= 14752 1
+ 5 4380
* 6106 14762
* 6162 12620
= 14764 1
+ 14762 14757
+ 12620 1
+ 17 13976
= 14767 14768
spec 11915 4380 11916
spec 14769 14757 14770
* 51 14762
* 117 14762
+ 14772 14773
* 51 12620
* 132 12620
+ 14775 14776
= 14777 1
+ 14762 14773
+ 12620 14776
= 14780 14767
= 14776 1
+ 5240 14278
+ 1 5220
= 13944 14784
spec 15 5240 1778
spec 14785 14278 14786
* 117 4380
+ 153 14788
* 132 4599
+ 151 14790
= 14791 1
+ 5240 14788
+ 5220 14790
= 14794 13944
= 14790 1
* 5 452
* 17 5218
= 14798 70
refl 14797
law 14800
subst 14799 452 4599 13015 14801
* 5240 17
spec 5244 17 5250
* 153 17
* 151 117
= 14806 1140
refl 14805
law 14808
subst 14807 153 5240 5256 14809
= 1 14806
spec 5262 17 5269
subst 14811 14805 14788 14812 14809
subst 14796 14805 14803 14810 14813
subst 14796 14803 14797 14804 14814
subst 14796 14797 14278 14802 14815
refl 14793
law 14817
subst 14795 14788 14278 14816 14818
+ 1 14790
= 14791 14820
refl 14789
law 14822
subst 14821 153 5240 5256 14823
subst 14792 14793 14783 14819 14824
* 132 25
+ 151 996
= 14826 14827
* 275 8
+ 5263 1332
= 14829 14830
all 14831
spec 74 117 1778
spec 14832 5 14833
spec 14828 4380 14834
subst 14782 14789 14783 14825 14835
subst 14782 14783 14757 14787 14836
refl 14779
law 14838
subst 14781 14773 14757 14837 14839
+ 1 14776
= 14777 14841
= 14775 1
* 51 4380
+ 241 14844
+ 2683 13387
= 14846 1
+ 5 14844
+ 17 13387
= 14849 25
spec 56 4380 1778
refl 14848
law 14852
subst 14850 14844 4380 14851 14853
+ 1 13387
= 14846 14855
refl 14845
law 14857
subst 14856 241 5 13401 14858
subst 14847 14848 14762 14854 14859
spec 13408 4380 13414
subst 14843 14845 14762 14860 14861
refl 14774
law 14863
subst 14842 14772 14762 14862 14864
subst 14778 14779 14766 14840 14865
spec 13508 14762 13509
subst 14765 14774 14766 14866 14867
subst 14765 14766 14759 14771 14868
* 6106 14749
* 6162 14751
= 14871 13506
= 14751 1
* 6104 5
* 6106 17
= 14875 1
+ 241 69
+ 2683 452
= 14878 1
+ 5 69
+ 17 452
= 14881 25
refl 14880
law 14883
subst 14882 69 4380 14179 14884
= 14878 14303
refl 14877
law 14887
subst 14886 241 5 13401 14888
subst 14879 14880 14762 14885 14889
= 13488 13491
spec 12176 17 12177
spec 14891 5 14892
subst 14876 14877 14762 14890 14893
= 14751 1428
refl 14749
law 14896
subst 14895 173 6104 6152 14897
subst 14873 14874 14762 14894 14898
refl 14870
law 14900
subst 14872 14749 14762 14899 14901
* 1 14751
= 14752 14903
subst 14904 402 6106 12989 14755
subst 14761 14870 14763 14902 14905
subst 14761 14763 14759 14869 14906
subst 14760 14750 14759 14907 14755
+ 5 5240
* 6104 14909
+ 17 5220
* 6106 14911
= 14912 1
+ 4380 14278
+ 14909 14914
+ 4599 14376
+ 14911 14916
= 14917 1
+ 5240 14914
+ 5 14919
+ 5220 14916
+ 17 14921
= 14922 25
= 14921 1
+ 4380 14783
+ 5220 14376
+ 4599 14926
= 14927 13976
refl 14925
law 14929
subst 14928 14783 14757 14787 14930
+ 5220 13976
+ 4599 13944
= 14932 14933
+ 891 8
+ 891 1
+ 5 14936
= 14935 14937
all 14938
spec 34 5240 1778
spec 14939 4380 14940
spec 14934 14278 14941
subst 14924 14925 14758 14931 14942
refl 14920
law 14944
subst 14923 14919 14758 14943 14945
+ 14911 1
+ 17 13944
= 14947 14948
spec 11915 5240 11916
spec 14949 14914 14950
subst 14918 14920 14759 14946 14951
* 51 14909
* 17 14909
+ 14953 14954
* 51 14911
* 117 14911
+ 14956 14957
= 14958 1
+ 14909 14954
+ 14911 14957
= 14961 14947
= 14957 1
+ 69 14412
* 117 5220
+ 452 14965
= 14966 1
+ 4380 14412
+ 4599 14965
= 14969 13976
= 14965 1
* 4380 117
spec 14045 117 14046
* 452 132
= 14974 3300
refl 14422
law 14976
subst 14975 69 4380 14179 14977
= 1 14974
spec 14320 117 14321
subst 14979 14422 14412 14980 14977
subst 14971 14422 14972 14978 14981
subst 14971 14972 14278 14973 14982
refl 14968
law 14984
subst 14970 14412 14278 14983 14985
+ 1 14965
= 14966 14987
refl 14964
law 14989
subst 14988 69 4380 14179 14990
subst 14967 14968 14914 14986 14991
* 117 25
+ 452 360
= 14993 14994
spec 12828 5 12829
spec 14995 5240 14996
subst 14963 14964 14914 14992 14997
refl 14960
law 14999
subst 14962 14954 14914 14998 15000
+ 1 14957
= 14958 15002
= 14956 1
+ 241 14081
* 51 5220
+ 2683 15006
= 15007 1
+ 5 14081
+ 17 15006
= 15010 25
spec 56 5240 1778
refl 15009
law 15013
subst 15011 14081 5240 15012 15014
+ 1 15006
= 15007 15016
refl 15005
law 15018
subst 15017 241 5 13401 15019
subst 15008 15009 14909 15015 15020
spec 13408 5240 13414
subst 15004 15005 14909 15021 15022
refl 14955
law 15024
subst 15003 14953 14909 15023 15025
subst 14959 14960 14915 15001 15026
spec 14891 14909 14892
subst 14913 14955 14915 15027 15028
subst 14913 14915 14759 14952 15029
* 6104 3759
* 6106 14595
= 15032 13488
= 14595 1
* 6106 5
* 6162 17
= 15036 1
+ 241 153
+ 2683 151
= 15039 1
+ 5 153
+ 17 151
= 15042 25
refl 15041
law 15044
subst 15043 153 5240 5256 15045
+ 1 151
= 15039 15047
refl 15038
law 15049
subst 15048 241 5 13401 15050
subst 15040 15041 14909 15046 15051
spec 13508 5 13509
subst 15037 15038 14909 15052 15053
= 14595 1428
refl 3759
law 15056
subst 15055 402 6106 12989 15057
subst 15034 15035 14909 15054 15058
refl 15031
law 15060
subst 15033 3759 14909 15059 15061
* 1 14595
= 14746 15063
refl 14740
law 15065
subst 15064 173 6104 6152 15066
subst 14748 15031 14910 15062 15067
subst 14748 14910 14759 15030 15068
subst 14748 14759 14750 14908 15069
subst 14748 14750 8661 14756 15070
subst 14747 14740 8661 15071 15066
* 10223 1
= 15073 14621
= 1 14743
= 14743 1
* 611 402
* 15077 8661
* 618 312
* 15079 10223
* 1 10223
= 15080 15081
spec 8065 402 8066
refl 15078
law 15084
subst 15082 15077 8661 15083 15085
= 1 15080
* 15079 1
* 618 665
= 15088 15089
spec 8092 402 8093
spec 15090 8661 15091
subst 15087 15078 14741 15092 15085
subst 15076 15078 14562 15086 15093
refl 14741
law 15095
subst 15075 14741 14562 15094 15096
refl 14563
law 15098
subst 15074 14562 14741 15097 15099
subst 14745 8661 14740 15072 15100
* 14595 1
* 9218 15102
* 14746 1933
= 15103 15104
* 9264 59
* 662 2491
= 15106 15107
all 15108
* 6769 59
* 957 70
= 15110 15111
all 15112
all 15113
spec 458 173 1778
spec 15114 611 15115
spec 15109 3759 15116
spec 15105 14604 15117
subst 14739 14742 14563 15101 15118
refl 14625
law 15120
subst 14738 14625 14563 15119 15121
refl 14619
law 15123
subst 14737 14563 14625 15122 15124
subst 14624 14627 14610 14735 15125
+ 14616 1
= 14617 15127
refl 14615
law 15129
subst 15128 14561 14564 1778 15130
subst 14618 14619 14610 15126 15131
+ 14597 1
* 10224 15133
+ 14616 14713
= 15134 15135
* 14585 8
+ 14586 14719
= 15137 15138
all 15139
spec 74 8662 1778
spec 15140 14605 15141
spec 15136 1 15142
subst 14613 14615 14610 15132 15143
mp 14611 14612 15144
intro 15145
mp 14603 14607 15146
intro 15147
mp 14594 1778 15148
intro 15149
gen 15150
mp 14567 14583 15151
intro 15152
dne 15153
mp 14560 1778 15154
intro 15155
gen 15156
mp 14480 14551 15157
intro 15158
dne 15159
mp 14477 1778 15160
intro 15161
gen 15162
mp 338 1778 15163
intro 15164
dne 15165
intro 15166
intro 15167
intro 15168
intro 15169
gen 15170
gen 15171
gen 15172
gen 15173
mp 500 14467 15174
intro 15175
* 5218 69
= 15177 1
* 117 83
* 117 69
* 132 15180
= 15181 1
* 117 12927
* 151 153
= 1 15184
spec 5262 70 5269
refl 454
law 15187
subst 15185 454 15183 15186 15188
= 15181 996
= 15180 1
* 17 153
= 1 15192
= 15192 1
= 15192 70
refl 12927
law 15196
subst 15195 70 1428 14031 15197
subst 15194 14410 14274 14431 15198
subst 15193 12927 14274 15199 15197
* 17 64
= 14788 1
* 1 69
= 14797 59
refl 15203
law 15205
subst 15204 69 4380 14179 15206
* 1428 5
spec 14023 5 14024
* 70 5
= 14805 1428
refl 15210
law 15212
subst 15211 70 1428 14031 15213
= 1 14805
spec 5247 5 14036
subst 15215 15210 15201 15216 15213
subst 15202 15210 15208 15214 15217
subst 15202 15208 15203 15209 15218
subst 15202 15203 14274 15207 15219
= 15180 360
refl 83
law 15222
subst 15221 59 64 14004 15223
subst 15191 15201 14274 15220 15224
subst 15191 14274 12927 15200 15225
refl 15179
law 15227
subst 15190 83 12927 15226 15228
subst 15182 15183 454 15189 15229
spec 13323 59 13324
subst 15178 15179 454 15230 15231
gen 15232
gen 15233
gen 15234
gen 15235
mp 459 15176 15236
intro 15237
spec 441 1 1778
mp 351 15239 1778
* 173 1
* 17 13910
s 15242
= 15241 15243
imp 15244 89
all 15245
imp 15246 89
s 59
* 6 15248
= 15249 445
spec 15245 15248 1778
s 64
* 198 15252
* 1 1
* 1 15254
s 15255
= 15253 15256
subst 3179 5 198 1778 3261
* 6 5
s 15259
* 8897 15260
= 15261 1
+ 15254 15255
+ 15254 15263
+ 15254 15264
+ 1 15265
+ 1 15266
+ 1 15267
+ 51 15268
+ 51 15269
* 198 198
* 198 15271
s 15272
* 6 6
* 6 15274
s 15275
= 1 15276
= 15276 1
+ 15269 51
+ 443 444
+ 443 15280
+ 443 15281
+ 5 15282
+ 5 15283
+ 5 15284
+ 51 15285
+ 15286 51
= 15287 1
+ 15268 51
+ 51 15289
+ 15285 51
+ 51 15291
= 15292 318
= 15291 1
+ 51 15267
+ 1 15295
spec 13444 15267 13446
+ 15267 51
+ 1 15298
+ 15284 51
+ 5 15300
= 15301 8
= 15300 1
+ 51 15266
+ 1 15304
spec 13444 15266 13446
+ 15266 51
+ 1 15307
+ 15283 51
+ 5 15309
= 15310 8
= 15309 1
+ 51 15265
+ 1 15313
spec 13444 15265 13446
+ 15265 51
+ 1 15316
+ 15282 51
+ 5 15318
= 15319 8
= 15318 1
+ 51 15264
+ 15254 15322
+ 443 318
+ 443 1
+ 51 15325
= 15324 15326
+ 13910 8
+ 13910 1
+ 5 15329
= 15328 15330
all 15331
spec 34 15254 1778
spec 15332 51 15333
spec 15327 15264 15334
+ 15264 51
+ 15254 15336
+ 15281 51
+ 443 15338
= 15339 15325
= 15338 1
+ 51 15263
+ 15254 15342
spec 15327 15263 15334
+ 15263 51
+ 15254 15345
+ 15280 51
+ 443 15347
= 15348 15325
= 15347 1
+ 51 15255
+ 15254 15351
spec 15327 15255 15334
+ 15255 51
+ 15254 15354
+ 444 51
+ 443 15356
= 15357 15325
+ 444 1
+ 1 444
= 15359 15360
spec 15 15255 1778
spec 15361 51 15362
refl 15355
law 15364
subst 15358 15354 15351 15363 15365
+ 15280 1
+ 443 15359
= 15367 15368
+ 13910 5
+ 15370 1
= 15371 15328
all 15372
spec 23 15254 1778
spec 15373 15255 15374
spec 15369 51 15375
subst 15350 15355 15352 15366 15376
subst 15350 15352 15342 15353 15377
refl 15346
law 15379
subst 15349 15345 15342 15378 15380
+ 15281 1
+ 443 15367
= 15382 15383
spec 15373 15263 15374
spec 15384 51 15385
subst 15341 15346 15343 15381 15386
subst 15341 15343 15322 15344 15387
refl 15337
law 15389
subst 15340 15336 15322 15388 15390
+ 15282 1
+ 443 15382
= 15392 15393
spec 15373 15264 15374
spec 15394 51 15395
subst 15321 15337 15323 15391 15396
subst 15321 15323 15313 15335 15397
refl 15317
law 15399
subst 15320 15316 15313 15398 15400
+ 15283 1
+ 5 15392
= 15402 15403
spec 22 15265 11957
spec 15404 51 15405
subst 15312 15317 15314 15401 15406
subst 15312 15314 15304 15315 15407
refl 15308
law 15409
subst 15311 15307 15304 15408 15410
+ 15284 1
+ 5 15402
= 15412 15413
spec 22 15266 11957
spec 15414 51 15415
subst 15303 15308 15305 15411 15416
subst 15303 15305 15295 15306 15417
refl 15299
law 15419
subst 15302 15298 15295 15418 15420
+ 15285 1
+ 5 15412
= 15422 15423
spec 22 15267 11957
spec 15424 51 15425
subst 15294 15299 15296 15421 15426
subst 15294 15296 15269 15297 15427
refl 15290
law 15429
subst 15293 15289 15269 15428 15430
+ 15286 1
+ 51 15422
= 15432 15433
spec 13959 15268 13960
spec 15434 51 15435
subst 15288 15290 15270 15431 15436
s 15269
= 1 15287
+ 15269 0
s 15440
+ 15286 0
s 15442
= 15443 198
add0 15269
law 15445
refl 15441
law 15447
subst 15444 15440 15269 15446 15448
addS 15269 0
law 15450
subst 15288 15441 15438 15449 15451
refl 15279
law 15453
subst 15439 15279 15438 15452 15454
= 15276 198
= 15275 1
+ 1 15254
+ 1 15458
+ 51 15459
* 318 15460
+ 5 443
+ 5 15462
+ 51 15463
* 12172 15464
= 15465 1
+ 1 15264
+ 15460 15467
+ 5 15281
+ 15464 15469
= 15470 1
+ 15459 15467
+ 51 15472
+ 15463 15469
+ 51 15474
= 15475 318
= 15474 1
+ 15458 15467
+ 1 15478
+ 15462 15469
+ 5 15480
= 15481 8
= 15480 1
+ 15254 15467
+ 1 15484
+ 443 15469
+ 5 15486
= 15487 8
+ 443 8
+ 5 15325
= 15489 15490
spec 15332 1 15333
spec 15491 15264 15492
refl 15485
law 15494
subst 15488 15484 15266 15493 15495
+ 15462 1
= 15497 15490
spec 22 15254 11957
spec 15498 15467 15499
subst 15483 15485 15267 15496 15500
refl 15479
law 15502
subst 15482 15478 15267 15501 15503
+ 15463 1
+ 5 15497
= 15505 15506
spec 22 15458 11957
spec 15507 15467 15508
subst 15477 15479 15268 15504 15509
refl 15473
law 15511
subst 15476 15472 15268 15510 15512
+ 15464 1
+ 51 15505
= 15514 15515
spec 13959 15459 13960
spec 15516 15467 15517
subst 15471 15473 15269 15513 15518
* 51 15460
* 1 15460
+ 15520 15521
* 51 15464
* 5 15464
+ 15523 15524
= 15525 1
+ 15460 15521
+ 15464 15524
= 15528 15514
= 15524 1
* 1 15459
+ 52 15531
* 5 15463
+ 12008 15533
= 15534 1
+ 1 15531
+ 5 15533
= 15537 8
= 15533 1
* 1 15458
+ 15254 15540
* 5 15462
+ 443 15542
= 15543 15325
* 5 8
+ 443 59
= 15545 15546
spec 73 1 12061
spec 15547 15254 15548
refl 15541
law 15550
subst 15544 15540 15263 15549 15551
spec 15547 15458 15548
subst 15539 15541 15264 15552 15553
refl 15536
law 15555
subst 15538 15531 15264 15554 15556
+ 1 15533
= 15534 15558
refl 15532
law 15560
subst 15559 52 1 12069 15561
subst 15535 15536 15467 15557 15562
spec 12076 15459 12077
subst 15530 15532 15467 15563 15564
refl 15527
law 15566
subst 15529 15521 15467 15565 15567
+ 1 15524
= 15525 15569
= 15523 1
* 51 15459
+ 14078 15572
* 51 15463
+ 14078 15574
= 15575 1
+ 51 15572
+ 51 15574
= 15578 318
= 15574 1
* 51 15458
+ 55 15581
* 51 15462
+ 241 15583
= 15584 1
+ 1 15581
+ 5 15583
= 15587 8
= 15583 1
* 51 15254
+ 55 15590
* 51 443
+ 241 15592
= 15593 1
+ 1 15590
+ 5 15592
= 15596 8
spec 56 15254 1778
refl 15595
law 15599
subst 15597 15590 15254 15598 15600
+ 1 15592
= 15593 15602
refl 15591
law 15604
subst 15603 55 1 3565 15605
subst 15594 15595 15458 15601 15606
spec 13412 1 13413
spec 13411 15254 15608
subst 15589 15591 15458 15607 15609
refl 15586
law 15611
subst 15588 15581 15458 15610 15612
+ 1 15583
= 15584 15614
refl 15582
law 15616
subst 15615 55 1 3565 15617
subst 15585 15586 15459 15613 15618
spec 13411 15458 15608
subst 15580 15582 15459 15619 15620
refl 15577
law 15622
subst 15579 15572 15459 15621 15623
+ 1 15574
= 15575 15625
refl 15573
law 15627
subst 15626 14078 51 14093 15628
subst 15576 15577 15460 15624 15629
spec 14100 15459 14101
subst 15571 15573 15460 15630 15631
refl 15522
law 15633
subst 15570 15520 15460 15632 15634
subst 15526 15527 15468 15568 15635
spec 12176 1 12177
spec 12175 15460 15637
subst 15466 15522 15468 15636 15638
subst 15466 15468 15269 15519 15639
* 318 15271
* 12172 15274
= 15642 12173
= 15274 1
* 318 318
* 12172 12172
= 15646 1
+ 318 15458
spec 13958 15458 14538
* 1 318
+ 14098 15650
* 51 12172
* 5 12172
+ 15652 15653
= 15654 1
+ 318 15650
+ 12172 15653
= 15657 13957
= 15653 1
+ 52 15254
+ 12008 443
+ 1 443
= 15661 15662
refl 15660
law 15664
subst 15663 52 1 12069 15665
spec 12076 1 12077
subst 15659 15660 15458 15666 15667
refl 15656
law 15669
subst 15658 15650 15458 15668 15670
+ 1 15653
= 15654 15672
= 15652 1
+ 14078 241
= 15675 1
+ 51 55
+ 51 241
= 15678 318
refl 15677
law 15680
subst 15679 55 1 3565 15681
+ 1 241
= 15675 15683
refl 14099
law 15685
subst 15684 14078 51 14093 15686
subst 15676 15677 318 15682 15687
spec 14100 1 14101
subst 15674 14099 318 15688 15689
refl 15651
law 15691
subst 15673 14098 318 15690 15692
subst 15655 15656 15648 15671 15693
spec 12175 318 15637
subst 15647 15651 15648 15694 15695
subst 15647 15648 15460 15649 15696
* 318 198
* 12172 6
= 15699 12173
refl 15698
law 15701
subst 15700 198 318 7755 15702
* 1 6
= 15274 15704
refl 15271
law 15706
subst 15705 198 318 7755 15707
subst 15644 15698 15645 15703 15708
subst 15644 15645 15460 15697 15709
refl 15641
law 15711
subst 15643 15271 15460 15710 15712
* 1 15274
= 15275 15714
refl 15272
law 15716
subst 15715 198 318 7755 15717
subst 15457 15641 15461 15713 15718
subst 15457 15461 15269 15640 15719
refl 15273
law 15721
subst 15456 15272 15269 15720 15722
subst 15278 15438 15279 15455 15723
subst 15278 15279 15270 15437 15724
subst 15277 15273 15270 15725 15722
+ 51 318
+ 51 15458
* 15727 15728
+ 51 12172
+ 51 15462
* 15730 15731
= 15732 1
+ 1 15467
+ 51 15734
+ 15728 15735
+ 5 15469
+ 51 15737
+ 15731 15738
= 15739 1
+ 15458 15735
+ 51 15741
+ 15462 15738
+ 51 15743
= 15744 318
= 15743 1
+ 15254 15735
+ 1 15747
+ 443 15738
+ 5 15749
= 15750 8
= 15749 1
+ 15254 15734
+ 51 15753
+ 443 15737
+ 51 15755
= 15756 318
= 15755 1
spec 15491 15467 15492
subst 15758 15485 15267 15496 15759
refl 15754
law 15761
subst 15757 15753 15267 15760 15762
spec 15327 15734 15334
subst 15752 15754 15295 15763 15764
refl 15748
law 15766
subst 15751 15747 15295 15765 15767
spec 15498 15735 15499
subst 15746 15748 15296 15768 15769
subst 15746 15296 15269 15297 15770
refl 15742
law 15772
subst 15745 15741 15269 15771 15773
+ 15731 1
+ 51 15497
= 15775 15776
spec 13959 15458 13960
spec 15777 15735 15778
subst 15740 15742 15270 15774 15779
* 51 15728
* 318 15728
+ 15781 15782
* 51 15731
* 12172 15731
+ 15784 15785
= 15786 1
+ 15728 15782
+ 15731 15785
= 15789 15775
= 15785 1
+ 1 15263
+ 15728 15792
+ 5 15280
+ 15731 15794
= 15795 1
+ 15458 15792
+ 51 15797
+ 15462 15794
+ 51 15799
= 15800 318
= 15799 1
+ 15254 15792
+ 1 15803
+ 443 15794
+ 5 15805
= 15806 8
spec 15491 15263 15492
refl 15804
law 15809
subst 15807 15803 15467 15808 15810
spec 15498 15792 15499
subst 15802 15804 15734 15811 15812
refl 15798
law 15814
subst 15801 15797 15734 15813 15815
spec 15777 15792 15778
subst 15796 15798 15735 15816 15817
* 1 15728
+ 15781 15819
* 5 15731
+ 15784 15821
= 15822 1
+ 15728 15819
+ 15731 15821
= 15825 15775
= 15821 1
+ 52 15540
+ 12008 15542
= 15829 1
+ 1 15540
+ 5 15542
= 15832 8
refl 15831
law 15834
subst 15833 15540 15263 15549 15835
+ 1 15542
= 15829 15837
refl 15828
law 15839
subst 15838 52 1 12069 15840
subst 15830 15831 15792 15836 15841
spec 12076 15458 12077
subst 15827 15828 15792 15842 15843
refl 15824
law 15845
subst 15826 15819 15792 15844 15846
+ 1 15821
= 15822 15848
= 15784 1
+ 14078 15581
+ 14078 15583
= 15852 1
+ 51 15581
+ 51 15583
= 15855 318
refl 15854
law 15857
subst 15856 15581 15458 15610 15858
= 15852 15614
refl 15851
law 15861
subst 15860 14078 51 14093 15862
subst 15853 15854 15728 15859 15863
spec 14100 15458 14101
subst 15850 15851 15728 15864 15865
refl 15820
law 15867
subst 15849 15781 15728 15866 15868
subst 15823 15824 15793 15847 15869
spec 12175 15728 15637
subst 15791 15820 15793 15870 15871
subst 15791 15793 15735 15818 15872
refl 15788
law 15874
subst 15790 15782 15735 15873 15875
+ 1 15785
= 15786 15877
refl 15783
law 15879
subst 15878 15781 15728 15866 15880
subst 15787 15788 15736 15876 15881
* 15730 1
+ 55 12173
= 15883 15884
spec 12176 318 12177
spec 15885 15728 15886
subst 15733 15783 15736 15882 15887
subst 15733 15736 15270 15780 15888
* 198 1
s 15890
* 15727 15891
* 15730 15260
= 15893 15883
= 15260 1
+ 15458 51
+ 15462 51
= 15897 1
+ 51 15254
+ 1 15899
spec 13444 15254 13446
+ 15254 51
+ 1 15902
+ 443 51
+ 5 15904
= 15905 8
= 15325 15662
spec 15 15254 1778
spec 15907 51 15908
refl 15903
law 15910
subst 15906 15902 15899 15909 15911
spec 15498 51 15499
subst 15898 15903 15900 15912 15913
subst 15898 15900 15728 15901 15914
s 15458
= 1 15897
+ 15458 0
s 15918
+ 15462 0
s 15920
= 15921 198
add0 15458
law 15923
refl 15919
law 15925
subst 15922 15918 15458 15924 15926
addS 15458 0
law 15928
subst 15898 15919 15916 15927 15929
refl 15896
law 15931
subst 15917 15896 15916 15930 15932
= 15260 198
= 15259 1
* 318 1
* 12172 5
= 15937 1
+ 55 15254
+ 241 443
= 15940 15662
refl 15939
law 15942
subst 15941 55 1 3565 15943
spec 12175 1 15637
subst 15938 15939 15458 15944 15945
= 15259 64
refl 15890
law 15948
subst 15947 198 318 7755 15949
subst 15935 15936 15458 15946 15950
refl 15891
law 15952
subst 15934 15890 15458 15951 15953
subst 15895 15916 15896 15933 15954
subst 15895 15896 15728 15915 15955
refl 15892
law 15957
subst 15894 15891 15728 15956 15958
* 1 15260
= 15261 15960
s 198
= 8897 1
+ 318 51
+ 12172 51
= 15965 1
+ 51 7726
+ 51 7729
= 15968 318
refl 15967
law 15970
subst 15969 7726 318 7728 15971
spec 13958 51 14538
subst 15966 15967 15727 15972 15973
s 318
= 1 15965
+ 318 0
s 15977
+ 12172 0
s 15979
= 15980 198
add0 318
law 15982
refl 15978
law 15984
subst 15981 15977 318 15983 15985
addS 318 0
law 15987
subst 15966 15978 15975 15986 15988
refl 15964
law 15990
subst 15976 15964 15975 15989 15991
= 8897 198
refl 15962
law 15994
subst 15993 198 318 7755 15995
subst 15963 15975 15964 15992 15996
subst 15963 15964 15727 15974 15997
* 15962 15891
refl 15999
law 16000
subst 15961 15962 15727 15998 16001
subst 15262 15892 15729 15959 16002
subst 15262 15729 15270 15889 16003
subst 15262 15270 15273 15726 16004
subst 15257 198 5 15258 16005
mp 15250 15251 16006
intro 16007
mp 15247 1778 16008
intro 16009
gen 16010
mp 201 15240 16011
intro 16012
dne 16013
intro 16014
gen 16015
mp 451 15238 16016
intro 16017
spec 203 1 1778
imp 351 3638
spec 194 0 1778
spec 16020 1 16021
mp 351 16022 1778
mp 3637 16023 7836
intro 16024
mp 197 16019 16025
intro 16026
gen 16027
mp 442 16018 16028
intro 16029
imp 429 89
all 16031
= 10617 17
imp 16033 89
all 16034
imp 16035 89
imp 16036 89
imp 710 16037
imp 16038 89
imp 16039 89
all 16040
imp 16041 89
* 198 5
spec 419 16043 1778
spec 16042 17 16044
imp 718 89
all 16046
imp 16047 89
spec 16046 1 1778
imp 10624 718
* 480 1
+ 16051 5
= 16052 611
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
imp 8386 16057
imp 16058 89
imp 16059 8395
all 16060
= 422 618
imp 16062 89
all 16063
imp 16064 89
imp 16065 89
imp 265 16066
imp 16067 89
= 618 267
imp 16069 89
all 16070
imp 16071 89
imp 16072 89
imp 265 16073
imp 16074 89
imp 16068 16075
all 16076
all 16077
spec 433 117 1778
spec 16078 17 16079
spec 16061 5 16080
spec 16050 1 16081
mp 429 16082 1778
mp 274 16049 16083
intro 16084
mp 16048 1778 16085
intro 16086
gen 16087
mp 16032 16045 16088
intro 16089
dne 16090
gen 16091
gen 16092
gen 16093
mp 440 16030 16094
intro 16095
mp 428 1778 10763
intro 16097
dne 16098
mp 265 1778 16099
mp 426 1778 1778
intro 16101
intro 16102
mp 428 1778 16103
intro 16104
dne 16105
spec 563 1 1778
= 1 10776
subst 16108 422 132 1778 10784
subst 4624 422 267 10785 16109
mp 268 16107 16110
intro 16111
mp 565 1778 16112
intro 16113
gen 16114
mp 425 16106 16115
intro 16116
dne 16117
mp 271 16100 16118
intro 16119
intro 16120
gen 16121
gen 16122
gen 16123
gen 16124
mp 434 16096 16125
intro 16126
= 408 173
imp 16128 89
all 16129
imp 16130 89
imp 16131 89
imp 406 16132
imp 16133 89
imp 16134 89
all 16135
imp 16136 89
imp 418 16137
all 16138
+ 15241 5
= 16140 0
imp 16141 89
all 16142
imp 16143 89
imp 16144 89
imp 7552 16145
imp 16146 89
imp 16147 89
all 16148
imp 16149 89
ind 418
+ 58 0
= 16152 0
imp 16153 89
all 16154
imp 16155 89
imp 16156 89
imp 346 16157
imp 16158 89
spec 16148 0 1778
mp 346 1778 14482
* 198 0
+ 16162 0
= 16163 0
spec 16154 0 1778
* 6 0
+ 16166 0
= 16167 1
mul0 198
law 16169
add0 16162
law 16171
subst 16168 16162 0 16170 16172
mp 16164 16165 16173
intro 16174
mp 16156 16161 16175
intro 16176
mp 16159 16160 16177
intro 16178
mp 16150 16151 16179
+ 665 5
= 16181 402
imp 16182 89
all 16183
imp 16184 89
imp 16185 89
imp 13586 16186
imp 16187 89
imp 16188 89
all 16189
imp 16190 89
mp 412 1778 1778
intro 16192
intro 16193
mp 414 1778 16194
intro 16195
dne 16196
+ 10822 5
= 16198 312
imp 16199 89
all 16200
imp 16201 89
imp 16202 89
imp 13673 16203
imp 16204 89
imp 16205 89
all 16206
imp 16207 89
= 6 402
imp 16209 89
= 8600 312
imp 16211 89
all 16212
imp 16213 89
+ 665 173
= 16215 402
imp 16216 89
all 16217
imp 16218 89
imp 16219 89
imp 16214 16220
imp 16221 89
spec 16206 6 1778
imp 14515 89
= 8605 5
imp 16225 89
all 16226
imp 16227 89
imp 16224 16228
imp 6965 16229
spec 215 6 1778
spec 16230 402 16231
mp 9946 16232 1778
mp 16210 16233 1778
mp 16214 1778 16234
+ 407 6
= 16236 173
spec 16217 1 1778
+ 662 173
= 16239 1
s 408
s 10806
= 16242 198
refl 16241
law 16244
subst 16243 408 17 1778 16245
addS 407 5
law 16247
subst 16240 16241 173 16246 16248
mp 16237 16238 16249
intro 16250
mp 16219 16235 16251
intro 16252
mp 16222 16223 16253
intro 16254
mp 16208 1778 16255
intro 16256
+ 665 0
= 16258 402
imp 16259 89
all 16260
imp 16261 89
imp 16262 89
imp 11531 16263
imp 16264 89
spec 16206 0 1778
spec 346 117 1778
mp 11531 1778 16267
* 402 198
+ 16269 0
= 16270 173
spec 16260 198 1778
+ 11249 0
= 16273 1
+ 407 402
= 11090 1
+ 64 1
+ 64 173
= 16277 16278
= 1 312
= 1 173
refl 6
law 16282
subst 16281 6 402 1778 16283
refl 402
law 16285
subst 16280 402 6 16284 16286
+ 58 6
refl 16288
law 16289
subst 16279 6 402 16287 16290
subst 16276 16236 173 16249 16291
mulS 402 1
law 16293
add0 16269
law 16295
subst 16274 16269 16275 16294 16296
subst 16274 16275 173 16292 16297
mp 16271 16272 16298
intro 16299
mp 16262 16268 16300
intro 16301
mp 16265 16266 16302
intro 16303
mp 16208 1778 16304
intro 16305
mp 16210 16257 16306
intro 16307
dne 16308
mp 16208 1778 16309
intro 16310
gen 16311
mp 411 16197 16312
intro 16313
dne 16314
intro 16315
mp 414 1778 10980
intro 16317
dne 16318
mp 406 16316 16319
mp 16191 1778 16320
intro 16321
gen 16322
mp 417 1778 16323
intro 16324
dne 16325
intro 16326
gen 16327
mp 16139 16180 16328
gen 16329
mp 420 16127 16330
intro 16331
= 8 402
imp 16333 89
all 16334
imp 16335 89
imp 16336 387
imp 351 16337
all 16338
imp 16339 391
imp 16340 89
imp 16341 89
imp 351 16342
imp 16343 89
imp 16344 89
all 16345
imp 16346 89
imp 399 16347
all 16348
imp 1550 387
imp 351 16350
all 16351
imp 16352 205
imp 16353 89
imp 16354 89
imp 351 16355
imp 16356 89
imp 16357 89
all 16358
imp 16359 89
ind 399
= 59 173
imp 16362 89
all 16363
imp 16364 89
imp 1550 16365
imp 351 16366
all 16367
imp 107 89
imp 16368 16369
imp 16370 89
imp 16371 89
imp 346 16372
imp 16373 89
spec 16358 198 1778
imp 113 351
imp 322 16376
all 16377
spec 130 51 1778
spec 16378 1 16379
spec 16377 0 16380
mp 351 16381 1778
mp 1550 16382 1778
mp 1787 1788 16383
intro 16384
dne 16385
intro 16386
intro 16387
gen 16388
mp 16368 1778 16389
mp 107 16390 10599
intro 16391
mp 16371 16161 16392
intro 16393
mp 16374 16375 16394
intro 16395
mp 16360 16361 16396
= 8 312
imp 16398 89
all 16399
imp 16400 89
imp 16401 387
imp 351 16402
all 16403
imp 729 89
imp 16404 16405
imp 16406 89
imp 16407 89
imp 351 16408
imp 16409 89
imp 16410 89
all 16411
imp 16412 89
* 5 173
= 318 16414
imp 16415 89
all 16416
imp 16417 89
* 17 402
= 59 16419
imp 16420 89
all 16421
imp 16422 89
imp 16336 16423
imp 351 16424
all 16425
= 118 16414
imp 16427 89
all 16428
imp 16429 89
imp 16430 89
imp 16426 16431
imp 16432 89
imp 16433 89
imp 16418 16434
imp 16435 89
spec 16411 15704 1778
= 318 173
imp 16438 89
all 16439
imp 16440 89
spec 358 1 1778
spec 357 6 16442
mp 351 16443 1778
spec 346 5 1778
mp 16441 16444 16445
mp 16418 1778 16446
imp 16281 89
= 70 117
imp 16449 89
all 16450
imp 16451 89
= 70 153
imp 16453 89
all 16454
imp 16455 89
imp 16452 16456
spec 371 1 1778
spec 370 5 16458
spec 16457 173 16459
imp 467 515
imp 351 16461
spec 16462 1 1778
mp 351 16463 1778
spec 236 17 13792
spec 214 173 13790
mp 16336 16466 1778
mp 16448 16467 1778
mp 406 16465 16468
mp 383 16464 16469
mp 387 16460 16470
mp 16423 1778 16471
intro 16472
= 64 16414
spec 16421 5 1778
= 1428 16419
subst 1974 1 173 1778 2077
* 1 402
= 407 16478
spec 66 173 1778
spec 16479 5 16480
subst 16476 173 1 16477 16481
mp 16474 16475 16482
intro 16483
mp 16423 1778 16484
intro 16485
mp 16448 16473 16486
intro 16487
dne 16488
intro 16489
intro 16490
gen 16491
mp 16426 1778 16492
= 8 16414
imp 16494 89
all 16495
imp 16496 89
spec 9735 1 9736
spec 11476 15704 16498
mp 126 16499 1778
spec 378 1 1778
spec 377 6 16501
mp 16441 16502 16445
mp 16497 16500 16503
mp 16430 16493 16504
intro 16505
mp 16433 16447 16506
intro 16507
mp 16436 16437 16508
intro 16509
intro 16510
mp 126 1778 1778
intro 16512
intro 16513
mp 392 1778 16514
intro 16515
dne 16516
mp 126 16511 16517
intro 16518
mp 390 1778 1778
intro 16520
intro 16521
mp 392 1778 16522
intro 16523
dne 16524
mp 390 16519 16525
intro 16526
mp 393 1778 1778
intro 16528
intro 16529
mp 395 1778 16530
intro 16531
dne 16532
mp 393 16527 16533
intro 16534
mp 395 1778 9903
intro 16536
dne 16537
mp 351 16535 16538
intro 16539
mp 396 16540 1778
mp 16413 1778 16541
intro 16542
gen 16543
mp 398 1778 16544
intro 16545
dne 16546
intro 16547
gen 16548
mp 16349 16397 16549
gen 16550
mp 401 16332 16551
intro 16552
+ 12011 1
= 16554 69
imp 16555 89
all 16556
imp 16557 89
= 25 12011
imp 16559 89
all 16560
imp 16561 89
= 118 12815
imp 16563 89
all 16564
imp 16565 89
+ 12815 1
= 16567 5
imp 16568 89
all 16569
imp 16570 89
imp 16571 126
imp 16566 16572
spec 11477 12008 11478
spec 16573 59 16574
= 5 12008
spec 2186 12008 2187
= 1 12011
refl 12008
law 16579
subst 16578 12008 5 5851 16580
mp 16576 16577 16581
mp 16562 16575 16582
= 16567 153
imp 16584 89
all 16585
imp 16586 89
imp 351 16587
imp 13608 16588
= 152 4613
imp 16590 89
all 16591
imp 16592 89
imp 113 16593
imp 11523 16594
all 16595
= 7772 153
imp 16597 89
all 16598
imp 16599 89
imp 113 16600
imp 2774 16601
all 16602
all 16603
spec 162 5 1778
spec 16604 5 16605
spec 16596 51 16606
spec 16589 1 16607
mp 9938 16608 9940
mp 351 16609 1778
mp 16558 16583 16610
intro 16611
gen 16612
gen 16613
mp 379 16553 16614
intro 16615
= 996 452
imp 16617 89
all 16618
imp 16619 89
* 117 64
= 16621 69
spec 16618 64 1778
* 132 4380
= 16624 1
* 360 5
* 4613 17
= 16627 1428
refl 16626
law 16629
subst 16628 360 17 1778 16630
= 1 16627
spec 6054 5 6055
subst 16632 16626 16621 16633 16630
subst 16625 16626 69 16631 16634
mp 16622 16623 16635
intro 16636
mp 16620 1778 16637
intro 16638
gen 16639
mp 363 1778 16640
intro 16641
dne 16642
intro 16643
gen 16644
gen 16645
gen 16646
mp 372 16616 16647
intro 16648
+ 14078 1
= 16650 69
imp 16651 89
all 16652
imp 16653 89
= 318 14078
imp 16655 89
all 16656
imp 16657 89
= 16650 5
imp 16659 89
all 16660
imp 16661 89
imp 16662 351
imp 16658 16663
spec 16378 14078 16379
spec 16664 59 16665
= 51 14078
imp 3621 351
spec 115 51 1778
spec 16668 14078 16669
= 1 14078
refl 14078
law 16672
subst 16671 14078 51 14093 16673
mp 16667 16670 16674
mp 16658 16666 16675
= 16650 153
imp 16677 89
all 16678
imp 16679 89
imp 351 16680
imp 592 16681
= 11542 4613
imp 16683 89
all 16684
imp 16685 89
imp 113 16686
imp 463 16687
all 16688
spec 11557 5 11558
spec 16689 51 16690
spec 16682 1 16691
mp 322 16692 1778
mp 351 16693 1778
mp 16654 16676 16694
intro 16695
intro 16696
gen 16697
gen 16698
mp 359 16649 16699
intro 16700
imp 102 346
spec 180 0 1778
spec 16702 1 16703
mp 102 16704 3943
gen 16705
mp 347 16701 16706
intro 16707
imp 1974 89
spec 214 5 13790
imp 391 383
spec 211 5 1778
spec 16711 1 16712
mp 205 16713 1778
mp 209 16710 16714
spec 2186 1 2187
subst 1974 1 5 1778 2077
mp 109 16716 16717
mp 113 1778 16718
intro 16719
mp 16709 16715 16720
intro 16721
gen 16722
gen 16723
mp 342 16708 16724
intro 16725
+ 14595 1
= 16727 153
imp 16728 89
all 16729
imp 16730 89
= 324 14595
imp 16732 89
all 16733
imp 16734 89
= 1206 9586
imp 16736 89
all 16737
imp 16738 89
+ 9586 1
= 16740 5
imp 16741 89
all 16742
imp 16743 89
= 1206 5
imp 16745 89
all 16746
imp 16747 89
imp 16744 16748
imp 16739 16749
= 5960 17
imp 16751 89
all 16752
imp 16753 89
= 5960 5
imp 16755 89
all 16756
imp 16757 89
imp 113 16758
imp 16754 16759
all 16760
spec 130 13904 1778
spec 16761 3759 16762
spec 16750 70 16763
+ 151 51
+ 16765 1
= 16766 14595
imp 16767 89
all 16768
imp 16769 89
= 324 16765
imp 16771 89
all 16772
imp 16773 89
+ 1204 51
= 1206 16775
imp 16776 89
all 16777
imp 16778 89
+ 16775 1
= 16780 5
imp 16781 89
all 16782
imp 16783 89
imp 16784 16748
imp 16779 16785
+ 153 51
spec 16761 16787 16762
spec 16786 3759 16788
= 13904 16787
= 323 1
imp 16791 16748
spec 115 13904 1778
spec 16792 16787 16793
= 1 16765
= 16765 1
spec 14785 51 14786
= 16765 7726
refl 16787
law 16799
subst 16798 153 5240 5256 16800
subst 16796 14125 13924 16797 16801
subst 16795 16787 13924 16802 16800
s 5240
+ 5220 51
= 1 16805
= 16805 1
+ 5220 0
s 16808
= 16809 198
add0 5240
law 16811
refl 14131
law 16813
subst 16810 14130 5240 16812 16814
addS 5240 0
law 16816
subst 16807 14131 16804 16815 16817
refl 14125
law 16819
subst 16806 14125 16804 16818 16820
= 323 198
refl 13904
law 16823
subst 16822 153 5240 5256 16824
subst 16791 16804 14125 16821 16825
subst 16791 14125 13924 16797 16826
subst 16791 13924 16787 16803 16827
mp 16790 16794 16828
mp 16774 16789 16829
+ 151 17
+ 16831 1
= 16832 14595
imp 16833 89
all 16834
imp 16835 89
= 16766 16831
imp 16837 89
all 16838
imp 16839 89
+ 1204 117
= 16780 16841
imp 16842 89
all 16843
imp 16844 89
+ 16841 1
= 16846 5
imp 16847 89
all 16848
imp 16849 89
imp 16850 16784
imp 16845 16851
+ 5958 51
+ 16853 1
= 16854 17
imp 16855 89
all 16856
imp 16857 89
= 16854 5
imp 16859 89
all 16860
imp 16861 89
imp 113 16862
imp 16858 16863
all 16864
+ 153 5
spec 130 16787 1778
spec 16865 16866 16867
spec 16852 3759 16868
= 152 151
imp 16870 89
all 16871
imp 16872 89
+ 1204 1
= 16874 1204
imp 16875 89
all 16876
imp 16877 89
+ 1204 5
= 16780 16879
imp 16880 89
all 16881
imp 16882 89
imp 351 16883
imp 16878 16884
+ 5958 1
= 16886 5958
imp 16887 89
all 16888
imp 16889 89
+ 5958 17
+ 16891 1
+ 5958 5
= 16892 16893
imp 16894 89
all 16895
imp 16896 89
imp 113 16897
imp 16890 16898
all 16899
* 618 275
+ 16901 1
= 16902 117
imp 16903 89
all 16904
imp 16905 89
+ 16901 17
+ 16907 1
= 16908 140
imp 16909 89
all 16910
imp 16911 89
imp 113 16912
imp 16906 16913
all 16914
all 16915
spec 149 153 1778
spec 16916 153 16917
spec 16900 51 16918
spec 16885 5 16919
spec 97 153 1778
mp 16873 16920 16921
mp 322 16922 1778
mp 16840 16869 16923
= 16866 3759
= 16831 1
imp 16926 16850
spec 115 16866 1778
spec 16927 3759 16928
= 1 14595
subst 16930 3759 14909 15059 15057
+ 5240 5
spec 14785 5 14786
= 16831 42
refl 16866
law 16935
subst 16934 153 5240 5256 16936
subst 16926 16932 14909 16933 16937
subst 16926 14909 3759 16931 16938
mp 16925 16929 16939
mp 16836 16924 16940
mp 16770 16830 16941
mp 16735 16764 16942
= 4711 132
imp 16944 89
all 16945
imp 16946 89
= 16740 4613
imp 16948 89
all 16949
imp 16950 89
imp 126 16951
imp 16947 16952
= 1975 275
imp 16954 89
all 16955
imp 16956 89
= 11204 5263
imp 16958 89
all 16959
imp 16960 89
imp 113 16961
imp 16957 16962
all 16963
= 11276 153
imp 16965 89
all 16966
imp 16967 89
imp 113 16968
imp 4804 16969
all 16970
all 16971
spec 162 402 1778
spec 16972 17 16973
spec 16964 5 16974
spec 16953 1 16975
mp 317 16976 1778
mp 113 16977 1778
mp 16731 16943 16978
intro 16979
intro 16980
intro 16981
gen 16982
gen 16983
gen 16984
gen 16985
mp 335 16726 16986
intro 16987
= 51 248
imp 16989 89
all 16990
imp 16991 89
imp 16992 89
imp 246 16993
imp 16994 89
= 51 267
imp 16996 89
all 16997
imp 16998 89
imp 16999 89
imp 265 17000
imp 17001 89
s 5235
+ 17003 1
= 17004 281
imp 17005 89
all 17006
imp 17007 89
+ 286 5235
= 51 17009
imp 17010 89
all 17011
imp 17012 89
imp 17013 89
imp 17008 17014
imp 17015 89
imp 17002 17016
imp 259 17017
all 17018
all 17019
imp 16995 89
imp 17020 17021
imp 17022 89
imp 17023 89
imp 16995 17024
imp 17025 89
imp 17026 89
all 17027
imp 17028 89
spec 308 51 1778
s 14078
= 240 17031
imp 17032 89
all 17033
imp 17034 89
* 1 17031
+ 17036 51
= 51 17037
imp 17038 89
all 17039
imp 17040 89
imp 17041 89
imp 17035 17042
imp 17043 89
* 173 51
s 17045
= 7 17046
imp 17047 89
all 17048
imp 17049 89
* 1 17046
+ 17051 5
= 51 17052
imp 17053 89
all 17054
imp 17055 89
imp 17056 89
imp 17050 17057
imp 17058 89
+ 16804 1
* 279 51
s 17061
= 17060 17062
imp 17063 89
all 17064
imp 17065 89
* 1 17062
+ 17067 5240
= 51 17068
imp 17069 89
all 17070
imp 17071 89
imp 17072 89
imp 17066 17073
imp 17074 89
imp 17059 17075
imp 259 17076
all 17077
all 17078
imp 17044 89
imp 17079 17080
imp 17081 89
imp 17082 89
imp 17044 17083
imp 17084 89
spec 17027 51 1778
+ 239 0
= 17087 17031
spec 17033 0 1778
= 17087 1
+ 51 51
= 1 17031
= 17031 1
= 1 17091
= 17091 1
+ 51 0
s 17096
= 17097 198
add0 51
law 17099
refl 17097
law 17101
subst 17098 17096 51 17100 17102
addS 51 0
law 17104
subst 17095 17097 239 17103 17105
refl 17091
law 17107
subst 17094 17091 239 17106 17108
= 17031 198
refl 17031
law 17111
subst 17110 14078 51 14093 17112
subst 17093 239 17091 17109 17113
subst 17092 17031 17091 17114 17112
+ 17091 0
add0 17091
law 17117
= 17087 7732
refl 17087
law 17120
subst 17119 239 17091 17109 17121
subst 17090 17116 17091 17118 17122
subst 17090 17091 17031 17115 17123
mp 17088 17089 17124
intro 17125
mp 17035 1778 17126
* 0 17031
+ 17128 51
= 51 17129
spec 17039 0 1778
= 1 17129
= 17129 1
+ 0 51
spec 3 51 1778
= 17129 7726
= 17128 1
* 0 17091
spec 49 17091 1778
= 17128 48
refl 17128
law 17141
subst 17140 17031 17091 17114 17142
subst 17137 17138 0 17139 17143
refl 17129
law 17145
subst 17136 17128 0 17144 17146
subst 17133 17134 51 17135 17147
subst 17132 17129 51 17148 17146
mp 17130 17131 17149
intro 17150
mp 17041 17127 17151
intro 17152
mp 17044 1778 17153
mp 17079 1778 10002
mp 17044 17155 17153
intro 17156
mp 17082 17154 17157
intro 17158
mp 17085 17086 17159
intro 17160
mp 17029 17030 17161
intro 17162
gen 17163
mp 311 16988 17164
intro 17165
+ 6132 1
= 17167 7729
imp 17168 89
all 17169
imp 17170 89
= 6187 18
imp 17172 89
all 17173
imp 17174 89
imp 17175 1378
all 17176
spec 171 5 1778
spec 17177 1 17178
spec 169 51 17179
= 174 7729
imp 17181 89
all 17182
imp 17183 89
= 17167 173
imp 17185 89
all 17186
imp 17187 89
+ 6137 1
= 17189 402
imp 17190 89
all 17191
imp 17192 89
= 17189 5
imp 17194 89
all 17195
imp 17196 89
imp 6965 17197
imp 17193 17198
+ 6174 1
= 17200 17
imp 17201 89
all 17202
imp 17203 89
= 17200 5
imp 17205 89
all 17206
imp 17207 89
imp 113 17208
imp 17204 17209
all 17210
spec 130 7729 1778
spec 17211 6 17212
spec 17199 7726 17213
= 7729 6
imp 14518 17197
spec 115 7729 1778
spec 17216 6 17217
subst 16281 6 12172 14531 16283
subst 14518 12172 6 17219 14516
mp 17215 17218 17220
mp 17188 17214 17221
= 7 7729
imp 17223 89
all 17224
imp 17225 89
= 759 173
imp 17227 89
all 17228
imp 17229 89
imp 191 6965
imp 17230 17231
spec 6978 198 6979
spec 17232 7726 17233
mp 178 17234 1778
= 198 7726
spec 7721 7726 7722
subst 7730 7726 318 7728 7746
subst 7720 318 7726 17238 7755
mp 17236 17237 17239
mp 17226 17235 17240
mp 17184 17222 17241
mp 17171 17180 17242
intro 17243
gen 17244
gen 17245
mp 238 17166 17246
intro 17247
imp 122 89
= 226 225
= 225 5203
= 17 117
imp 17251 17252
imp 14487 17253
= 5203 226
imp 17255 1744
imp 1378 17256
all 17257
spec 231 5 1778
spec 17258 17 17259
spec 17254 1 17260
imp 16405 467
spec 211 17 1778
spec 17262 5 17263
mp 17249 17264 1778
mp 478 17261 17265
* 117 6
= 1 17267
refl 225
law 17269
subst 17268 225 226 1778 17270
mp 17250 17266 17271
subst 3179 5 17 17272 3261
mp 37 1778 17273
intro 17274
= 5203 225
imp 17276 6647
imp 137 17277
* 132 198
= 17279 226
imp 17280 2435
imp 3135 17281
all 17282
spec 231 17 1778
spec 17283 5 17284
spec 17278 1 17285
mp 122 17286 1778
mp 227 17287 1778
mp 37 1778 17288
intro 17289
mp 17249 17275 17290
intro 17291
dne 17292
intro 17293
gen 17294
gen 17295
gen 17296
mp 235 17248 17297
intro 17298
= 15704 0
= 132 133
= 1 12186
refl 5881
law 17303
subst 17302 5881 117 12979 17304
subst 17301 0 1 7836 17305
subst 2732 118 17 1778 17306
intro 17307
= 16277 0
= 12652 0
imp 17310 196
spec 223 64 1778
spec 17311 1 17312
+ 4380 5
= 17314 1
= 1 16414
mulS 1 5
law 17317
refl 15704
law 17319
subst 17316 15704 16277 17318 17320
subst 17315 15704 0 1778 17321
mp 17309 17313 17322
mp 196 17308 17323
intro 17324
+ 17267 15704
+ 17267 0
= 17326 17327
+ 1 16414
= 17329 7732
= 16414 0
imp 17330 17331
+ 1 16419
= 17333 13
= 16419 5
imp 17334 17335
all 17336
spec 46 15704 1778
spec 17337 0 17338
spec 17332 17267 17339
* 132 173
+ 17341 16414
= 17342 1
* 118 6
* 6186 173
= 17345 1
* 17 6
* 117 173
= 17348 1
+ 17341 0
= 1 17350
add0 17267
law 17352
refl 17327
law 17354
subst 17351 17327 17267 17353 17355
= 1 17341
refl 17267
law 17358
subst 17357 17267 17347 1778 17359
subst 17349 17267 17327 17356 17360
* 1 173
= 17345 17362
refl 17344
law 17364
subst 17363 118 17 1778 17365
subst 17346 17347 17327 17361 17366
+ 5240 117
+ 64 17368
+ 1 17369
= 1 17345
* 6133 12172
+ 5 132
* 17373 6104
= 17374 1
+ 1 64
+ 17376 17368
+ 14762 1
+ 5 12652
= 17378 17379
spec 22 64 11957
spec 17380 17368 17381
* 1 12172
* 117 12172
+ 17383 17384
* 5 6104
* 132 6104
+ 17386 17387
= 17388 1
+ 17376 17384
+ 14762 17387
= 17391 17378
= 17387 1
+ 117 5240
spec 12402 5240 12403
+ 12815 153
* 132 51
+ 17397 151
= 17398 1
+ 117 153
+ 132 151
= 17401 133
refl 17400
law 17403
subst 17402 153 5240 5256 17404
= 17398 15047
spec 53 117 1778
refl 17396
law 17408
subst 17406 12815 117 17407 17409
subst 17399 17400 17394 17405 17410
* 132 318
+ 17397 996
= 17412 17413
spec 14832 51 14833
spec 17414 5 17415
subst 17393 17396 17394 17411 17416
subst 17393 17394 17368 17395 17417
refl 17390
law 17419
subst 17392 17384 17368 17418 17420
+ 1 17387
= 17388 17422
= 17386 1
+ 52 64
+ 12008 4380
+ 1 4380
= 17426 17427
refl 17425
law 17429
subst 17428 52 1 12069 17430
spec 12076 5 12077
subst 17424 17425 17376 17431 17432
refl 17385
law 17434
subst 17423 17383 17376 17433 17435
subst 17389 17390 17377 17421 17436
* 17373 1
+ 59 996
= 17438 17439
spec 79 117 12087
spec 17440 12172 17441
subst 17375 17385 17377 17437 17442
subst 17375 17377 17370 17382 17443
* 6133 6
* 17373 173
= 17446 17438
refl 17445
law 17448
subst 17447 6 12172 14531 17449
spec 12402 1 12403
subst 17363 118 6133 17451 17365
subst 17346 17445 17372 17450 17452
subst 17346 17372 17370 17444 17453
subst 17371 17344 17370 17454 17365
+ 17368 17376
+ 5220 132
+ 17457 14762
= 17458 1
+ 64 117
+ 1 17460
+ 5240 17461
+ 4380 132
+ 5 17463
+ 5220 17464
= 17465 1
+ 5240 17460
+ 1 17467
+ 5220 17463
+ 5 17469
= 17470 8
+ 5220 12652
+ 4380 13944
= 17472 17473
spec 14939 64 14940
spec 17474 117 17475
refl 17468
law 17477
subst 17471 17467 17369 17476 17478
spec 14939 1 14940
spec 13946 17460 17480
subst 17466 17468 17370 17479 17481
+ 117 17376
+ 5240 17483
+ 132 14762
+ 5220 17485
= 17486 13944
= 17485 1
+ 117 64
+ 1 17489
+ 132 4380
+ 5 17491
= 17492 8
spec 12402 64 12403
refl 17490
law 17495
subst 17493 17489 17460 17494 17496
spec 6169 64 12422
subst 17488 17490 17461 17497 17498
refl 17484
law 17500
subst 17487 17483 17461 17499 17501
+ 17457 1
+ 5220 133
= 17503 17504
+ 891 5
+ 17506 1
= 17507 14935
all 17508
spec 23 5240 1778
spec 17509 117 17510
spec 17505 17376 17511
subst 17459 17484 17462 17502 17512
subst 17459 17462 17370 17482 17513
+ 17368 15704
+ 17457 16414
= 17516 17503
= 16414 1
= 16414 59
subst 17519 6 12172 14531 17320
subst 17518 17383 17376 17433 17520
refl 17515
law 17522
subst 17517 15704 17376 17521 17523
= 17342 17329
= 17341 1
= 17341 996
subst 17527 6 12172 14531 17359
subst 17526 17384 17368 17418 17528
refl 17326
law 17530
subst 17525 17267 17368 17529 17531
subst 17343 17515 17456 17524 17532
subst 17343 17456 17370 17514 17533
subst 17343 17370 17344 17455 17534
subst 17343 17344 17327 17367 17535
mp 17328 17340 17536
mp 17300 17325 17537
mp 6647 1778 17538
intro 17539
gen 17540
mp 121 1778 17541
intro 17542
dne 17543
intro 17544
intro 17545
gen 17546
gen 17547
gen 17548
mp 232 17299 17549
intro 17550
+ 5 198
= 17552 0
= 198 0
imp 17553 17554
imp 222 17555
all 17556
= 7732 0
imp 17558 1611
ind 222
mp 17559 17560 2666
= 9 0
nz 8
law 17563
s 18
= 17565 1
+ 17 6
= 1 17567
addS 5 1
law 17569
refl 17552
law 17571
subst 17568 17552 9 17570 17572
subst 17566 17552 0 1778 17573
mp 17562 17564 17574
intro 17575
dne 17576
intro 17577
intro 17578
gen 17579
mp 17557 17561 17580
gen 17581
mp 224 17551 17582
intro 17583
spec 6978 1 6979
spec 7580 5 17585
spec 8884 1 8885
mp 113 17587 1778
mp 192 17588 1778
mp 191 17586 17589
mp 209 17590 1778
mp 9983 9984 17591
intro 17592
dne 17593
intro 17594
intro 17595
gen 17596
gen 17597
mp 220 17584 17598
intro 17599
mp 197 16019 1778
spec 315 1 1778
+ 312 5
= 17603 1
= 1 138
refl 140
law 17606
subst 17605 140 17 1778 17607
subst 3939 17 140 17608 3941
= 17603 133
+ 51 6133
+ 117 198
+ 132 6
= 1 17613
= 17613 1
+ 132 12172
= 17616 1
+ 51 6186
= 17618 318
refl 6165
law 17620
subst 17619 118 6133 17451 17621
+ 132 318
+ 51 133
= 17623 17624
spec 12414 51 12415
spec 17625 1 17626
subst 17617 6165 17611 17622 17627
= 17613 133
refl 17612
law 17630
subst 17629 198 318 7755 17631
subst 17615 6164 17611 17628 17632
subst 17614 17612 17611 17633 17631
+ 6106 1
+ 6162 5
= 17636 1
+ 6162 1
= 17638 17624
spec 13959 117 13960
spec 17639 1 17640
subst 17637 6165 17611 17622 17641
= 17603 13
refl 759
law 17644
subst 17643 402 6106 12989 17645
subst 17604 17635 17611 17642 17646
subst 17604 17611 17612 17634 17647
subst 17610 198 5 15258 17648
subst 17604 140 17 17609 17649
mp 7575 17602 17650
intro 17651
mp 317 1778 17652
intro 17653
gen 17654
mp 201 17601 17655
intro 17656
dne 17657
mp 7578 1778 17658
intro 17659
= 117 118
subst 17661 0 1 7836 5887
subst 7259 25 5 1778 17662
mp 37 1778 17663
intro 17664
dne 17665
mp 7578 1778 17666
intro 17667
mp 197 17660 17668
intro 17669
dne 17670
mp 7578 1778 17671
intro 17672
gen 17673
mp 112 1778 17674
intro 17675
dne 17676
intro 17677
intro 17678
gen 17679
gen 17680
mp 216 17600 17681
intro 17682
imp 191 89
= 8 173
imp 17685 89
all 17686
imp 17687 89
imp 17684 17688
all 17689
imp 211 17690
all 17691
imp 102 89
imp 17693 1550
all 17694
ind 211
mp 102 1778 3943
intro 17697
dne 17698
intro 17699
gen 17700
mp 17695 17696 17701
= 25 402
imp 17703 89
all 17704
imp 17705 89
spec 180 1 1778
spec 179 17 17707
spec 17262 1 1778
= 313 6
imp 17710 89
all 17711
imp 17712 89
imp 729 17713
spec 180 17 1778
spec 17714 1 17715
mp 126 17716 1778
subst 6975 198 5 15258 17717
mp 7578 1778 17718
intro 17719
mp 391 17709 17720
mp 383 17708 17721
subst 16401 198 5 15258 17722
mp 17706 1778 17723
intro 17724
gen 17725
mp 201 17601 17726
intro 17727
dne 17728
mp 17688 1778 17729
intro 17730
spec 102 6 1778
subst 16336 0 1 7836 17732
mp 17688 1778 17733
intro 17734
mp 197 17731 17735
intro 17736
dne 17737
intro 17738
gen 17739
intro 17740
gen 17741
mp 17692 17702 17742
mp 212 17683 17743
intro 17744
imp 17554 89
= 6 198
imp 17747 89
all 17748
imp 17749 89
imp 17746 17750
imp 203 17751
all 17752
= 0 198
imp 17754 89
all 17755
imp 17756 89
imp 1620 17757
ind 203
dne 3369
intro 17760
mp 17758 17759 17761
= 198 198
spec 17748 1 1778
refl 198
law 17765
mp 17763 17764 17766
intro 17767
intro 17768
intro 17769
gen 17770
mp 17753 17762 17771
mp 204 17745 17772
intro 17773
mp 191 17586 1778
spec 115 1 1778
spec 114 5 17776
subst 3179 5 1 1778 3261
mp 1974 17777 17778
mp 209 17775 17779
mp 9983 9984 17780
intro 17781
intro 17782
gen 17783
gen 17784
mp 195 17774 17785
intro 17786
nz 1
law 17788
= 17552 7734
+ 1 6
= 17791 7732
= 6 0
imp 17792 17793
+ 1 173
= 17795 13
= 173 5
imp 17796 17797
all 17798
spec 46 198 1778
spec 17799 0 17800
spec 17794 5 17801
= 17567 1
= 1 5880
refl 7734
law 17805
subst 17804 7734 5 14521 17806
subst 14500 5 7734 17807 1778
+ 17 12172
= 17809 1
+ 17 318
= 17811 14509
spec 12256 51 12257
spec 17812 1 17813
subst 17810 13443 14497 14507 17814
= 17567 25
subst 17816 198 318 7755 17572
subst 17803 13442 14497 17815 17817
subst 17803 14497 7 14536 17818
subst 17803 7 7734 17808 17819
mp 17790 17802 17820
mp 17554 17789 17821
mp 89 1778 17822
intro 17823
gen 17824
mp 184 1778 17825
intro 17826
dne 17827
intro 17828
gen 17829
mp 187 17787 17830
intro 17831
spec 17228 1 1778
+ 402 5
= 17834 198
= 1 140
refl 25
law 17837
subst 17836 25 5 1778 17838
subst 3179 5 25 17839 3261
= 17834 1
+ 51 42
s 25
s 140
= 1 17844
= 17844 1
+ 42 51
+ 5 117
+ 17848 51
= 17849 1
+ 1 6104
spec 13444 17 13446
+ 1 6132
+ 5 6137
= 17854 8
refl 17853
law 17856
subst 17855 6132 6104 6136 17857
+ 17848 1
= 17859 12254
spec 22 17 11957
spec 17860 51 17861
subst 17850 17853 17851 17858 17862
subst 17850 17851 17842 17852 17863
s 42
= 1 17849
+ 42 0
s 17867
+ 17848 0
s 17869
= 17870 198
add0 42
law 17872
refl 17868
law 17874
subst 17871 17867 42 17873 17875
addS 42 0
law 17877
subst 17850 17868 17865 17876 17878
refl 17847
law 17880
subst 17866 17847 17865 17879 17881
= 17844 198
spec 6134 1 6135
refl 17843
law 17885
subst 17883 25 42 17884 17886
subst 17846 17865 17847 17882 17887
subst 17846 17847 17842 17864 17888
subst 17845 17843 17842 17889 17886
+ 6106 5
= 17891 1
+ 51 140
= 17893 318
refl 14509
law 17895
subst 17894 25 42 17884 17896
= 17635 6165
spec 13959 17 13960
spec 17898 1 17899
subst 17892 14509 17842 17897 17900
= 17834 13
refl 174
law 17903
subst 17902 173 6104 6152 17904
subst 17841 14508 17842 17901 17905
subst 17841 17842 17843 17890 17906
subst 17835 25 5 17840 17907
mp 175 17833 17908
intro 17909
mp 17230 1778 17910
intro 17911
gen 17912
mp 112 1778 17913
intro 17914
dne 17915
intro 17916
gen 17917
gen 17918
mp 181 17832 17919
intro 17920
spec 135 1 1778
+ 118 5
= 17923 18
= 6187 118
= 6186 117
imp 17925 17926
= 9434 8
= 9433 5
imp 17928 17929
all 17930
spec 40 118 1778
spec 17931 17 17932
spec 17927 5 17933
+ 6186 17
= 17935 1
+ 1 17848
+ 138 5
= 1 17938
= 17938 1
+ 6099 5
= 17941 1
+ 5 6133
spec 32 117 12272
+ 17 6186
= 17945 25
refl 12254
law 17947
subst 17946 118 6133 17451 17948
+ 6099 1
+ 17 133
= 17950 17951
spec 11915 117 11916
spec 17952 1 17953
subst 17942 12254 17943 17949 17954
subst 17942 17943 17937 17944 17955
= 17938 13
spec 12402 5 12403
refl 164
law 17959
subst 17957 140 17848 17958 17960
subst 17940 17859 17937 17956 17961
subst 17939 164 17937 17962 17960
+ 6133 5
+ 17373 17
= 17965 1
+ 1 140
+ 5 138
= 17968 8
refl 17967
law 17970
subst 17969 140 17848 17958 17971
+ 17373 1
= 17973 6168
spec 22 117 11957
spec 17974 5 17975
subst 17966 17967 17937 17972 17976
= 17935 42
refl 17923
law 17979
subst 17978 118 6133 17451 17980
subst 17936 17964 17937 17977 17981
subst 17936 17937 164 17963 17982
subst 17936 164 18 1778 17983
mp 17924 17934 17984
mp 119 17922 17985
intro 17986
mp 137 1778 17987
intro 17988
gen 17989
mp 167 1778 17990
intro 17991
dne 17992
intro 17993
gen 17994
gen 17995
gen 17996
mp 172 17921 17997
intro 17998
= 16874 151
imp 18000 89
all 18001
imp 18002 89
= 16886 1204
imp 18004 89
all 18005
imp 18006 89
+ 5240 996
+ 1204 18008
= 18009 151
spec 18005 18008 1778
+ 5220 64
+ 5958 18012
= 18013 1140
= 1 11803
refl 574
law 18016
subst 18015 574 132 1778 18017
subst 3898 132 574 18018 3900
* 11803 5
+ 5220 18020
+ 5958 18021
* 11803 1
= 18022 18023
= 1 6186
refl 118
law 18026
subst 18025 118 17 1778 18027
subst 3939 17 118 18028 3941
= 18022 1
+ 5240 891
+ 5224 18031
+ 64 18032
* 574 118
* 11803 6186
= 1 18035
= 18035 1
+ 5 275
* 18038 6133
+ 17 611
* 18040 17373
= 18041 1
+ 64 5240
+ 5224 891
+ 18043 18044
+ 4380 5220
+ 1039 8329
+ 18046 18047
= 18048 1
+ 5240 18044
+ 64 18050
+ 5220 18047
+ 4380 18052
= 18053 12652
+ 5220 11885
+ 1039 13944
= 18055 18056
spec 14939 5224 14940
spec 18057 891 18058
refl 18051
law 18060
subst 18054 18050 18032 18059 18061
+ 18046 1
= 18063 17473
spec 12762 5240 12763
spec 18064 18044 18065
subst 18049 18051 18033 18062 18066
* 5 6133
* 275 6133
+ 18068 18069
* 17 17373
* 611 17373
+ 18071 18072
= 18073 1
+ 18043 18069
+ 18046 18072
= 18076 18063
= 18072 1
+ 1332 1204
+ 7385 5958
= 18080 1
+ 5224 1204
+ 1039 5958
= 18083 11885
spec 12483 117 12484
refl 18082
law 18086
subst 18084 1204 891 18085 18087
+ 1 5958
= 18080 18089
refl 18079
law 18091
subst 18090 1332 5224 12485 18092
subst 18081 18082 18044 18088 18093
* 611 8
+ 7385 1688
= 18095 18096
* 618 8
+ 8077 1933
= 18098 18099
all 18100
spec 74 275 1778
spec 18101 1 18102
spec 18097 117 18103
subst 18078 18079 18044 18094 18104
refl 18075
law 18106
subst 18077 18069 18044 18105 18107
+ 1 18072
= 18073 18109
= 18071 1
+ 59 5240
+ 69 5220
= 18113 14784
refl 18112
law 18115
subst 18114 59 64 14004 18116
spec 12025 1 12026
spec 72 117 18118
subst 18111 18112 18043 18117 18119
refl 18070
law 18121
subst 18110 18068 18043 18120 18122
subst 18074 18075 18045 18108 18123
* 18040 1
+ 70 1688
= 18125 18126
* 140 1
+ 360 59
= 18128 18129
all 18130
spec 80 5 1778
spec 18131 275 18132
spec 18127 6133 18133
subst 18042 18070 18045 18124 18134
subst 18042 18045 18033 18067 18135
* 18038 118
* 18040 6186
= 18138 18125
refl 18137
law 18140
subst 18139 118 6133 17451 18141
* 1 6186
= 18035 18143
spec 12117 5 12118
refl 18034
law 18146
subst 18144 574 18038 18145 18147
subst 18037 18137 18039 18142 18148
subst 18037 18039 18033 18136 18149
subst 18036 18034 18033 18150 18147
+ 5224 5240
+ 64 18152
+ 891 18153
+ 1039 5220
+ 4380 18155
+ 8329 18156
= 18157 1
+ 891 18152
+ 64 18159
+ 8329 18155
+ 4380 18161
= 18162 12652
= 18161 1
+ 891 5240
+ 5224 18165
+ 8329 5220
+ 1039 18167
= 18168 11885
+ 8329 1
+ 1 8329
= 18170 18171
spec 15 891 1778
spec 18172 5240 18173
refl 18166
law 18175
subst 18169 18165 18031 18174 18176
+ 8329 11885
+ 1039 18170
= 18178 18179
+ 8356 8
+ 8356 1
+ 5 18182
= 18181 18183
all 18184
spec 34 891 1778
spec 18185 5224 18186
spec 18180 5240 18187
subst 18164 18166 18032 18177 18188
refl 18160
law 18190
subst 18163 18159 18032 18189 18191
+ 8329 12652
+ 4380 18170
= 18193 18194
spec 18185 64 18186
spec 18195 18152 18196
subst 18158 18160 18033 18192 18197
* 574 1
+ 5240 18199
+ 891 18200
+ 8329 18021
= 18202 18170
= 18021 1
+ 64 5224
+ 5240 18205
+ 4380 1039
+ 5220 18207
= 18208 1
+ 5240 5224
+ 64 18210
+ 5220 1039
+ 4380 18212
= 18213 12652
spec 14785 5224 14786
refl 18211
law 18216
subst 18214 18210 18152 18215 18217
spec 17474 5224 17475
subst 18209 18211 18153 18218 18219
= 18021 13944
= 18020 1
* 18038 1
* 18040 5
= 18224 1
+ 59 1332
+ 69 7385
= 18227 1
+ 64 1332
+ 4380 7385
= 18230 12652
refl 18229
law 18232
subst 18231 1332 5224 12485 18233
= 18227 12489
refl 18226
law 18236
subst 18235 59 64 14004 18237
subst 18228 18229 18205 18234 18238
spec 18127 1 18133
subst 18225 18226 18205 18239 18240
= 18020 64
refl 18199
law 18243
subst 18242 574 18038 18145 18244
subst 18222 18223 18205 18241 18245
refl 18200
law 18247
subst 18221 18199 18205 18246 18248
subst 18204 18206 18153 18220 18249
refl 18201
law 18251
subst 18203 18200 18153 18250 18252
+ 1 18021
= 18022 18254
+ 1204 18200
refl 18256
law 18257
subst 18255 1204 891 18085 18258
subst 18030 18201 18154 18253 18259
subst 18030 18154 18033 18198 18260
subst 18030 18033 18034 18151 18261
subst 18024 118 17 18029 18262
subst 18014 574 132 18019 18263
mp 18010 18011 18264
intro 18265
mp 18007 1778 18266
intro 18267
gen 18268
mp 121 1778 18269
intro 18270
dne 18271
mp 18003 1778 18272
intro 18273
gen 18274
mp 136 1778 18275
intro 18276
dne 18277
intro 18278
intro 18279
gen 18280
gen 18281
gen 18282
gen 18283
mp 163 17999 18284
intro 18285
+ 6096 1
= 18287 138
imp 18288 89
all 18289
imp 18290 89
+ 1207 1
= 18292 6096
imp 18293 89
all 18294
imp 18295 89
+ 6096 8
= 18297 138
spec 18294 8 1778
+ 1207 18
= 18300 6133
+ 11803 1
= 18300 18302
= 18300 1
+ 5 6159
+ 1 18305
+ 574 118
+ 11803 6186
= 1 18308
= 18308 1
+ 18038 6133
+ 18040 17373
= 18312 1
+ 1 6159
+ 5 18314
spec 32 6159 12272
+ 275 6133
+ 5 18317
+ 611 17373
+ 17 18319
= 18320 25
= 18319 1
+ 1 6096
+ 5 1207
= 18324 8
spec 12117 117 12118
refl 18323
law 18327
subst 18325 6096 6159 18326 18328
+ 618 8
+ 5 1887
= 18330 18331
all 18332
spec 34 275 1778
spec 18333 1 18334
spec 6124 117 18335
subst 18322 18323 18314 18329 18336
refl 18318
law 18338
subst 18321 18317 18314 18337 18339
+ 18040 1
+ 17 1637
= 18341 18342
spec 11915 275 11916
spec 18343 6133 18344
subst 18313 18318 18315 18340 18345
subst 18313 18315 18306 18316 18346
+ 18038 118
+ 18040 6186
= 18349 18341
refl 18348
law 18351
subst 18350 118 6133 17451 18352
+ 1 6186
= 18308 18354
refl 18307
law 18356
subst 18355 574 18038 18145 18357
subst 18310 18348 18311 18353 18358
subst 18310 18311 18306 18347 18359
subst 18309 18307 18306 18360 18357
+ 6159 13
+ 132 611
+ 18363 11966
= 18364 1
+ 1 18038
+ 117 18366
+ 5 18040
+ 132 18368
= 18369 1
+ 117 18038
+ 1 18371
+ 132 18040
+ 5 18373
= 18374 8
+ 132 25
= 18376 17951
spec 12414 5 12415
spec 18377 275 18378
refl 18372
law 18380
subst 18375 18371 18305 18379 18381
spec 6169 18038 12422
subst 18370 18372 18306 18382 18383
+ 275 13
+ 117 18385
+ 611 11966
+ 132 18387
= 18388 133
= 18387 1
+ 1 574
+ 5 11803
= 18392 8
refl 18391
law 18394
subst 18393 574 18038 18145 18395
spec 6124 5 18335
subst 18390 18391 18366 18396 18397
refl 18386
law 18399
subst 18389 18385 18366 18398 18400
+ 18363 1
+ 132 1637
= 18402 18403
+ 574 1
= 18405 12411
all 18406
spec 23 117 1778
spec 18407 275 18408
spec 18404 13 18409
subst 18365 18386 18367 18401 18410
subst 18365 18367 18306 18384 18411
+ 6159 8
+ 18363 18
= 18414 18402
refl 18413
law 18416
subst 18415 8 13 12214 18417
+ 1 18
= 18300 18419
refl 18297
law 18421
subst 18420 6096 6159 18326 18422
subst 18304 18413 18362 18418 18423
subst 18304 18362 18306 18412 18424
subst 18304 18306 18307 18361 18425
subst 18303 118 17 18029 18426
subst 18301 574 132 18019 18427
mp 18298 18299 18428
intro 18429
mp 18296 1778 18430
intro 18431
gen 18432
mp 121 1778 18433
intro 18434
dne 18435
mp 18291 1778 18436
intro 18437
gen 18438
mp 136 1778 18439
intro 18440
dne 18441
intro 18442
intro 18443
gen 18444
gen 18445
gen 18446
gen 18447
mp 150 18286 18448
intro 18449
= 6167 17
spec 2772 8 1778
+ 275 18
= 18453 1
= 18453 13
= 1 9433
subst 18456 6186 117 1778 9555
subst 8111 117 6186 18457 8113
+ 1 17373
+ 9433 5
= 1 18460
= 18460 1
+ 9739 5
= 18463 1
+ 5 10808
spec 32 132 12272
+ 17 574
= 18467 25
spec 6113 1 6114
refl 6168
law 18470
subst 18468 133 10808 18469 18471
+ 9739 1
+ 17 1393
= 18473 18474
spec 11915 132 11916
spec 18475 1 18476
subst 18464 6168 18465 18472 18477
subst 18464 18465 18459 18466 18478
= 18460 13
spec 6113 5 6114
refl 6187
law 18482
subst 18480 6186 17373 18481 18483
subst 18462 17973 18459 18479 18484
subst 18461 6187 18459 18485 18483
+ 132 13
+ 275 11966
= 18488 1
+ 5 9433
= 18490 8
refl 18354
law 18492
subst 18491 6186 17373 18481 18493
spec 6125 1 6126
spec 12413 5 18495
subst 18489 18354 18459 18494 18496
= 18453 1393
refl 6167
law 18499
subst 18498 8 13 12214 18500
subst 18454 18487 18459 18497 18501
subst 18454 18459 6187 18486 18502
subst 18455 6186 117 18458 18503
subst 18454 118 17 18029 18504
mp 18451 18452 18505
intro 18506
mp 2774 1778 18507
intro 18508
gen 18509
mp 121 1778 18510
intro 18511
dne 18512
mp 1378 1778 18513
intro 18514
gen 18515
mp 121 1778 18516
intro 18517
dne 18518
intro 18519
intro 18520
gen 18521
gen 18522
gen 18523
mp 131 18450 18524
intro 18525
= 7734 1
spec 111 0 1778
= 5880 1
subst 18529 5 1 1778 14521
mp 18527 18528 18530
intro 18531
intro 18532
gen 18533
gen 18534
mp 116 18526 18535
intro 18536
= 7726 198
spec 105 51 1778
= 1 6
subst 18540 198 318 7755 17766
subst 7731 318 198 18541 7728
mp 18538 18539 18542
intro 18543
gen 18544
mp 108 18537 18545
intro 18546
spec 100 1 1778
spec 3 1 1778
mp 3 18548 18549
intro 18550
gen 18551
mp 103 18547 18552
intro 18553
= 7732 1
spec 95 0 1778
mp 18555 18556 7738
intro 18557
gen 18558
mp 98 18554 18559
intro 18560
spec 90 1 1778
mp 56 18562 3565
intro 18563
gen 18564
mp 93 18561 18565
intro 18566
* 69 198
* 17 226
= 18568 18569
imp 84 18570
all 18571
* 59 0
* 5 4085
= 18573 18574
ind 84
* 69 0
= 18577 1
* 17 0
= 18579 70
= 1 1515
refl 4085
law 18582
subst 18581 4085 0 4120 18583
refl 1515
law 18585
subst 18580 0 4085 18584 18586
= 1 18579
mul0 5
law 18589
subst 18588 1515 0 18590 18586
subst 3637 1515 18574 18587 18591
mul0 59
law 18593
subst 18578 0 18574 18592 18594
mp 18575 18576 18595
* 452 6
= 18597 1
+ 82 69
* 452 5
+ 18600 452
= 18601 1
+ 83 69
+ 15180 452
= 18604 1
+ 59 5
* 17 18606
+ 69 17
* 117 18608
= 18609 360
= 1 17347
mulS 5 1
law 18612
refl 226
law 18614
subst 18611 226 18606 18613 18615
refl 18607
law 18617
subst 18610 18606 226 18616 18618
= 1 18609
+ 69 1
* 117 18621
+ 15180 360
= 18622 18623
spec 12828 59 12829
spec 18624 5 18625
subst 18620 18607 18603 18626 18618
subst 18605 18607 18569 18619 18627
= 18601 14303
refl 18599
law 18630
subst 18629 82 83 1778 18631
subst 18602 18603 18569 18628 18632
mulS 69 1
law 18634
subst 18598 18599 18569 18633 18635
intro 18636
gen 18637
mp 18572 18596 18638
gen 18639
gen 18640
mp 87 18567 18641
intro 18642
+ 117 17
* 18644 5
= 18645 1
* 1 18
* 5 18644
= 18648 1
+ 1428 64
+ 5240 4380
= 18651 1
+ 70 64
+ 153 4380
+ 153 1
= 18654 18655
spec 66 1 1778
spec 65 5 18657
refl 18653
law 18659
subst 18656 64 59 18658 18660
= 18651 17427
spec 65 17 18657
refl 18650
law 18664
subst 18662 1428 70 18663 18665
subst 18652 18653 77 18661 18666
* 5 118
+ 5240 59
= 18668 18669
spec 73 17 12061
spec 18670 5 18671
subst 18649 18650 77 18667 18672
* 18644 1
* 1 18644
= 18674 18675
spec 66 18 1778
spec 18676 1 18677
subst 18646 18647 77 18673 18678
gen 18679
gen 18680
gen 18681
mp 81 18643 18682
intro 18683
* 17 17552
+ 69 225
= 18685 18686
imp 72 18687
all 18688
* 5 7732
+ 59 1515
= 18690 18691
ind 72
* 17 7734
= 18694 1
= 69 1
+ 59 0
+ 69 0
= 18698 18621
refl 18697
law 18700
subst 18699 0 1515 18591 18701
= 1 18698
add0 59
law 18704
subst 18703 18697 59 18705 18701
subst 18696 18697 18691 18702 18706
= 18694 70
refl 18690
law 18709
subst 18708 7732 1 7738 18710
subst 18695 59 18691 18707 18711
mp 18692 18693 18712
* 117 17567
= 18714 1
* 17 9
* 117 17565
= 18717 1
+ 68 17
* 117 18
+ 18720 117
= 18721 1
+ 71 17
+ 452 153
+ 18724 117
= 18725 1
+ 70 17
+ 69 18727
+ 153 117
+ 452 18729
+ 452 1
= 18730 18731
mulS 17 1
law 18733
subst 17268 225 18727 18734 17270
refl 18728
law 18736
subst 18732 18727 225 18735 18737
+ 18724 1
+ 452 18655
= 18739 18740
+ 5218 5
+ 18742 1
+ 5218 8
= 18743 18744
all 18745
spec 23 69 1778
spec 18746 70 18747
spec 18741 17 18748
subst 18726 18728 18686 18738 18749
= 18721 6133
refl 18719
law 18752
subst 18751 68 71 1778 18753
subst 18722 18723 18686 18750 18754
mulS 17 8
law 18756
subst 18718 18719 18686 18755 18757
= 18714 360
refl 18685
law 18760
subst 18759 17552 9 17570 18761
subst 18715 18716 18686 18758 18762
intro 18763
gen 18764
mp 18689 18713 18765
gen 18766
gen 18767
mp 75 18684 18768
intro 18769
= 226 16043
imp 65 18771
all 18772
= 4085 48
ind 65
= 1515 1
subst 4153 48 0 4151 4155
subst 18776 0 48 18777 4120
mp 18774 18775 18778
= 17347 1
= 18608 1
+ 64 5
* 6 17
= 1 18783
spec 62 1 1778
spec 61 5 18785
refl 16043
law 18787
subst 18784 16043 18782 18786 18788
= 18608 42
refl 18606
law 18791
subst 18790 59 64 1778 18792
subst 18781 18782 16043 18789 18793
subst 18780 18606 16043 18794 18613
intro 18795
gen 18796
mp 18773 18779 18797
gen 18798
mp 67 18770 18799
intro 18800
* 6 198
+ 226 198
= 18802 18803
imp 61 18804
all 18805
+ 4085 0
= 16162 18807
ind 61
= 16166 1
+ 1515 0
= 1 18811
add0 4085
law 18813
refl 18807
law 18815
subst 18812 18807 4085 18814 18816
subst 3637 4085 18807 18817 18584
subst 18810 0 18807 18818 16170
mp 18808 18809 18819
* 173 6
= 18821 1
+ 14749 173
= 18823 1
+ 60 6
+ 69 5
+ 18826 173
= 18827 1
+ 60 5
s 18829
+ 18826 17
s 18831
= 18832 1
+ 18606 1
s 18834
+ 18608 5
s 18836
= 18837 1
+ 18606 198
+ 18608 6
= 18840 17791
refl 18839
law 18842
subst 18841 18606 226 18616 18843
= 1 18840
addS 18606 1
law 18846
subst 18845 18839 18835 18847 18843
subst 18838 18839 18803 18844 18848
= 18832 198
+ 18826 1
+ 18621 5
= 18851 18852
+ 544 1
+ 18731 5
= 18854 18855
all 18856
spec 29 59 1778
spec 18857 1 18858
spec 18853 5 18859
refl 18830
law 18861
subst 18850 18829 18834 18860 18862
subst 18833 18835 18803 18849 18863
addS 60 5
law 18865
subst 18828 18830 18803 18864 18866
= 18823 17795
subst 18868 58 60 1778 16290
subst 18824 18825 18803 18867 18869
mulS 6 1
law 18871
subst 18822 16288 18803 18870 18872
intro 18873
gen 18874
mp 18806 18820 18875
gen 18876
mp 63 18801 18877
intro 18878
* 51 198
= 18880 198
imp 56 18881
all 18882
* 51 0
= 18884 0
ind 56
mul0 51
law 18887
mp 18885 18886 18888
* 51 6
= 18890 1
+ 55 51
+ 241 51
= 18893 1
+ 55 0
s 18895
+ 241 0
s 18897
= 18898 1
subst 7748 55 1 1778 7750
= 18898 198
add0 55
law 18902
refl 18896
law 18904
subst 18901 18895 55 18903 18905
subst 18899 7716 198 18900 18906
addS 55 0
law 18908
subst 18894 18896 198 18907 18909
mulS 51 1
law 18911
subst 18891 18892 198 18910 18912
intro 18913
gen 18914
mp 18883 18889 18915
mp 57 18879 18916
intro 18917
= 12008 1
+ 4085 1
+ 1515 5
= 18921 1
= 18921 13
refl 18920
law 18924
subst 18923 4085 0 4120 18925
subst 18922 2 1 18549 18926
mulS 1 0
law 18928
subst 18919 18920 1 18927 18929
gen 18930
mp 54 18918 18931
intro 18932
* 0 198
= 18934 0
imp 49 18935
all 18936
* 0 0
= 18938 0
ind 49
mul0 0
law 18941
mp 18939 18940 18942
* 0 6
= 18944 1
+ 48 0
+ 4152 0
= 18947 1
add0 48
law 18949
subst 18948 48 0 1778 18950
mulS 0 1
law 18952
subst 18945 18946 0 18951 18953
intro 18954
gen 18955
mp 18937 18943 18956
mp 50 18933 18957
intro 18958
= 118 25
imp 18960 6647
= 133 8
imp 18962 2435
all 18963
spec 40 17 1778
spec 18964 5 18965
spec 18961 1 18966
= 140 1
= 17848 1
spec 14 5 7727
subst 18969 13 8 18970 1778
subst 18968 42 8 18971 17884
mp 36 18967 18972
intro 18973
gen 18974
gen 18975
gen 18976
mp 47 18959 18977
intro 18978
+ 17 198
= 18980 17552
imp 18981 37
imp 38 18982
all 18983
= 7734 7732
imp 18985 109
ind 38
subst 18529 7732 1 7738 1778
subst 2185 7734 1 18988 17807
intro 18989
mp 18986 18987 18990
= 17843 9
inj 25 8
law 18993
+ 117 6
= 18995 1
subst 18996 17552 9 17570 1778
= 1 18995
addS 17 1
law 18999
refl 18980
law 19001
subst 18998 18980 17843 19000 19002
subst 17846 18980 9 18997 19003
mp 18992 18994 19004
mp 36 1778 19005
intro 19006
intro 19007
gen 19008
mp 18984 18991 19009
gen 19010
gen 19011
mp 41 18979 19012
intro 19013
+ 117 18
= 19015 1
+ 18644 5
= 19017 1
+ 11966 1
+ 17 117
+ 19020 1
= 19021 12679
spec 11915 17 11916
spec 19022 1 19023
= 19017 13
spec 6134 5 6135
refl 19
law 19027
subst 19025 18 11966 19026 19028
subst 19018 19019 31 19024 19029
= 1 19017
+ 18644 1
= 19032 12678
spec 6189 5 6190
spec 19033 1 19034
subst 19031 19 20 19035 19028
subst 19016 19 31 19030 19036
gen 19037
gen 19038
gen 19039
mp 35 19014 19040
intro 19041
+ 17 13
+ 140 17
= 1 19044
spec 6189 1 6190
spec 11914 5 19046
refl 26
law 19048
subst 19045 26 19043 19047 19049
= 19015 118
refl 20
law 19052
subst 19051 8 13 12214 19053
subst 19016 19043 26 19050 19054
subst 19018 20 26 19055 19035
gen 19056
gen 19057
gen 19058
mp 30 19042 19059
intro 19060
+ 18 198
+ 17 17552
= 19062 19063
imp 21 19064
all 19065
+ 8 0
+ 5 7732
= 19067 19068
ind 21
+ 18 0
= 19071 1
= 18 25
= 1 7734
refl 7732
law 19075
subst 19074 7732 1 7738 19076
refl 8
law 19078
subst 19073 1 7732 19077 19079
add0 8
law 19081
subst 19072 8 19068 19080 19082
mp 19069 19070 19083
+ 18644 6
= 19085 1
s 19
s 19017
= 19088 1
s 20
s 19015
= 19091 1
+ 17 9
+ 117 17565
= 19094 118
refl 19093
law 19096
subst 19095 9 17552 17573 19097
= 1 19094
addS 17 8
law 19100
subst 19099 19093 19090 19101 19097
subst 19092 19093 19063 19098 19102
= 19088 198
refl 19087
law 19105
subst 19104 19 20 1778 19106
subst 19089 19090 19063 19103 19107
addS 18 1
law 19109
subst 19086 19087 19063 19108 19110
intro 19111
gen 19112
mp 19066 19084 19113
gen 19114
gen 19115
mp 24 19061 19116
intro 19117
= 17552 14492
imp 14 19119
all 19120
= 7732 2
ind 14
+ 0 5
= 1 19124
refl 2
law 19126
subst 19125 2 1 18549 19127
subst 18527 1 2 19128 7738
mp 19122 19123 19129
s 13
= 1 14495
spec 11 1 1778
spec 10 5 19133
subst 19132 14492 19131 19134 14542
= 17565 198
refl 9
law 19137
subst 19136 8 13 1778 19138
subst 17566 19131 14492 19135 19139
subst 17803 9 14492 19140 17570
intro 19141
gen 19142
mp 19121 19130 19143
gen 19144
mp 16 19118 19145
intro 19146
+ 6 198
s 17552
= 19148 19149
imp 10 19150
all 19151
+ 198 0
= 19153 7733
ind 10
+ 6 0
= 19156 1
subst 17747 1 7732 19077 17766
add0 198
law 19159
subst 19157 198 7733 19158 19160
mp 19154 19155 19161
+ 173 6
= 19163 1
s 7
s 14498
= 19166 1
s 9
s 17565
= 19169 198
refl 19168
law 19171
subst 19170 9 17552 17573 19172
= 19166 198
refl 19165
law 19175
subst 19174 7 9 1778 19176
subst 19167 19168 19149 19173 19177
addS 6 1
law 19179
subst 19164 19165 19149 19178 19180
intro 19181
gen 19182
mp 19152 19162 19183
gen 19184
mp 12 19147 19185
intro 19186
+ 0 198
= 19188 198
imp 3 19189
all 19190
+ 0 0
= 19192 0
ind 3
add0 0
law 19195
mp 19193 19194 19196
+ 0 6
= 19198 1
s 2
s 19124
= 19201 198
refl 19200
law 19203
subst 19202 2 1 1778 19204
addS 0 1
law 19206
subst 19199 19200 198 19205 19207
intro 19208
gen 19209
mp 19191 19197 19210
mp 4 19187 19211"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 8 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = 0))) → (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → False)))) → (((((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → False))) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = 0)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → False))))))) → (n2 = 0))) → (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → ((∃ n2 : Nat, ((n0 * n2) = n1)) → False)))) ∧ ((((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → ((∃ n2 : Nat, ((n0 * n2) = n1)) → False))) → (∀ n2 : Nat, ((∃ n3 : Nat, (((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n1))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (((n1 = 0) → False) → ((∃ n4 : Nat, ((n0 * n4) = n3)) → False))))))) → (n2 = 0))))))) :=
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
