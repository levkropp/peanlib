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
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n4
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
* 1 11
s 27
= 4 28
imp 29 7
all 30
imp 31 7
v n2
* 3 28
+ 34 1
= 33 35
imp 36 7
all 37
imp 38 7
imp 39 7
imp 32 40
imp 41 7
s 33
+ 43 3
v n7
= 44 45
imp 46 7
all 47
imp 48 7
s 11
+ 50 3
* 43 5
s 52
= 51 53
imp 54 7
all 55
imp 56 7
* 3 53
+ 58 11
= 13 59
imp 60 7
all 61
imp 62 7
imp 63 7
imp 57 64
imp 65 7
v n8
* 11 67
s 68
+ 69 3
s 43
* 71 5
s 72
= 70 73
imp 74 7
all 75
imp 76 7
* 3 73
+ 78 68
= 13 79
imp 80 7
all 81
imp 82 7
imp 83 7
imp 77 84
imp 85 7
imp 66 86
imp 49 87
all 88
all 89
s 5
+ 91 3
v n5
s 93
* 94 11
s 95
= 92 96
imp 97 7
all 98
imp 99 7
* 3 96
+ 101 5
= 33 102
imp 103 7
all 104
imp 105 7
imp 106 7
imp 100 107
imp 108 7
imp 109 7
imp 90 110
imp 111 7
imp 112 7
imp 42 113
imp 114 7
imp 115 7
all 116
imp 117 7
imp 118 7
all 119
imp 120 7
= 12 33
imp 122 7
all 123
imp 124 7
imp 121 125
all 126
= 3 0
imp 128 7
+ 93 3
= 130 1
imp 131 7
all 132
imp 133 7
= 11 0
imp 134 135
= 33 0
imp 137 135
v n10
* 11 139
s 140
+ 141 3
= 142 73
imp 143 7
all 144
imp 145 7
+ 78 140
= 13 147
imp 148 7
all 149
imp 150 7
imp 151 7
imp 146 152
imp 153 7
imp 66 154
imp 49 155
all 156
all 157
imp 158 110
imp 159 7
imp 160 7
imp 42 161
imp 162 7
imp 163 7
all 164
imp 165 7
imp 166 7
all 167
imp 168 7
* 3 11
= 170 5
imp 171 7
imp 169 172
imp 173 7
imp 174 7
all 175
imp 176 7
= 4 93
imp 178 7
all 179
imp 180 7
imp 137 7
* 93 3
= 183 11
imp 184 7
all 185
imp 186 7
imp 187 7
imp 182 188
imp 181 189
imp 190 7
imp 177 191
imp 192 7
imp 193 7
imp 138 194
imp 195 7
imp 196 7
imp 136 197
imp 198 7
imp 199 7
all 200
imp 201 7
+ 5 3
= 203 11
imp 204 7
all 205
imp 206 7
imp 202 207
all 208
imp 129 209
imp 127 210
imp 210 127
imp 212 7
imp 211 213
imp 214 7
imp 26 215
all 216
all 217
all 218"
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
= 639 117
imp 1446 89
all 1447
imp 1448 89
s 151
+ 1450 1
= 1451 153
imp 1452 89
all 1453
imp 1454 89
imp 113 1455
imp 318 1456
imp 1449 1457
all 1458
all 1459
all 1460
all 1461
imp 1434 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
all 1468
all 1469
= 237 117
imp 1471 89
all 1472
imp 1473 89
imp 1047 361
all 1475
imp 1338 1405
imp 1269 1408
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1224 1278
imp 1238 1483
imp 1484 89
imp 1482 1485
imp 1486 89
imp 1487 89
imp 1407 1488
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
= 1517 278
imp 1518 89
all 1519
imp 1520 89
+ 283 1515
= 132 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1521 1527
imp 1528 89
imp 271 1529
imp 870 1530
all 1531
all 1532
imp 1533 986
imp 1534 89
imp 1535 89
imp 252 1536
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
imp 1434 1406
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
imp 197 1498
imp 1476 1564
imp 1564 1476
imp 1566 89
imp 1565 1567
imp 1568 89
imp 1559 1569
all 1570
all 1571
all 1572
= 117 51
imp 1574 89
imp 1173 1357
imp 1576 89
imp 1577 89
imp 252 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 361
all 1587
+ 589 1
= 1589 51
imp 1590 89
all 1591
imp 1592 89
imp 1593 1405
v n11
* 5 1595
s 1596
+ 1597 1
= 1598 278
imp 1599 89
all 1600
imp 1601 89
+ 283 1596
= 132 1603
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
imp 1602 1608
imp 1609 89
imp 271 1610
imp 1001 1611
all 1612
all 1613
imp 1614 1036
imp 1615 89
imp 1616 89
imp 252 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 1625 1408
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
= 237 589
imp 1631 89
all 1632
imp 1633 89
* 589 1
= 1635 5
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1224 1640
imp 1634 1641
imp 1642 89
imp 1630 1643
imp 1644 89
imp 1645 89
imp 1407 1646
imp 1647 89
imp 1648 89
imp 1594 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 712
all 1655
imp 197 1656
imp 1588 1657
imp 1657 1588
imp 1659 89
imp 1658 1660
imp 1661 89
imp 1575 1662
= 132 51
imp 1664 89
imp 1269 361
all 1666
+ 596 1
= 1668 51
imp 1669 89
all 1670
imp 1671 89
imp 1672 1405
v n12
* 5 1674
s 1675
+ 1676 1
= 1677 278
imp 1678 89
all 1679
imp 1680 89
+ 283 1675
= 132 1682
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
imp 1681 1687
imp 1688 89
imp 271 1689
imp 1001 1690
all 1691
all 1692
imp 1693 1036
imp 1694 89
imp 1695 89
imp 252 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 1408
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
= 237 596
imp 1710 89
all 1711
imp 1712 89
* 596 1
= 1714 5
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1224 1719
imp 1713 1720
imp 1721 89
imp 1709 1722
imp 1723 89
imp 1724 89
imp 1407 1725
imp 1726 89
imp 1727 89
imp 1673 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 126
all 1734
imp 197 1735
imp 1667 1736
imp 1736 1667
imp 1738 89
imp 1737 1739
imp 1740 89
imp 1665 1741
all 1742
hyp
spec 1572 17 1744
spec 1743 5 1745
spec 1663 1 1746
= 237 51
imp 1748 89
all 1749
imp 1750 89
spec 186 51 1744
= 237 5
imp 1753 89
all 1754
imp 1755 89
imp 970 89
= 1 117
imp 1757 1758
imp 574 1759
all 1760
imp 1761 89
imp 1474 1762
mp 1474 1744 1744
intro 1764
intro 1765
mp 1763 1744 1766
intro 1767
dne 1768
subst 1756 17 51 1744 1769
mp 1751 1752 1770
intro 1771
mp 1559 1747 1772
intro 1773
gen 1774
gen 1775
gen 1776
intro 1777
imp 1588 1656
imp 1656 1588
imp 1780 89
imp 1779 1781
imp 1782 89
imp 197 1783
imp 1575 1784
imp 1667 1735
imp 1735 1667
imp 1787 89
imp 1786 1788
imp 1789 89
imp 197 1790
imp 1665 1791
all 1792
spec 1562 17 1744
spec 1793 5 1794
spec 1785 1 1795
mp 1559 1796 1744
mp 197 1797 1744
mp 1499 1744 1744
intro 1799
intro 1800
mp 1502 1798 1801
intro 1802
dne 1803
mp 1476 1804 1744
intro 1805
intro 1806
mp 1565 1744 1807
mp 1500 1744 1744
intro 1809
intro 1810
mp 1502 1798 1811
intro 1812
dne 1813
mp 197 1744 1744
mp 1498 1814 1815
mp 1476 1744 1816
intro 1817
= 1 17
refl 5
law 1820
subst 1819 5 0 1744 1821
* 1 0
= 1823 0
= 59 0
imp 1825 89
spec 1826 0 1744
mul0 1
law 1828
mp 1824 1827 1829
intro 1830
subst 917 0 5 1822 1831
intro 1832
gen 1833
mp 1476 1744 1834
intro 1835
mp 197 1818 1836
intro 1837
dne 1838
intro 1839
mp 1566 1808 1840
intro 1841
intro 1842
gen 1843
gen 1844
gen 1845
mp 1573 1778 1846
intro 1847
imp 1417 1784
imp 1238 1791
all 1850
spec 1507 17 1744
spec 1851 5 1852
spec 1849 1 1853
= 51 17
imp 1855 89
= 51 1
imp 1857 89
imp 1858 1756
imp 322 1859
spec 215 51 1744
spec 1860 17 1861
= 0 17
imp 1863 89
= 2 117
imp 1865 89
all 1866
imp 1867 89
= 0 1
imp 1869 89
imp 1870 322
imp 102 1871
spec 215 0 1744
spec 1872 17 1873
spec 102 17 1744
mp 1868 1874 1875
refl 0
law 1877
subst 196 0 17 1744 1878
mp 1223 1744 1879
intro 1880
mp 1864 1876 1881
mp 570 1862 1882
refl 51
law 1884
subst 970 51 17 1744 1885
mp 1558 1744 1886
intro 1887
mp 1856 1883 1888
mp 1474 1854 1889
mp 197 1890 1744
mp 1503 1744 1891
intro 1892
imp 1405 89
= 17 198
imp 1895 89
all 1896
spec 203 5 1744
mp 1894 1898 1744
imp 1586 89
all 1900
imp 760 1255
all 1902
all 1903
imp 1904 854
imp 1905 89
imp 1906 89
imp 252 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
spec 912 117 1744
spec 1918 17 1919
= 48 117
imp 1921 89
all 1922
imp 1923 89
spec 1513 17 1744
= 174 1286
imp 1926 89
all 1927
imp 1928 89
imp 1929 1530
all 1930
all 1931
s 640
* 1933 5
s 1934
= 742 1935
imp 1936 89
all 1937
imp 1938 89
* 1 1935
+ 1940 117
= 17 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
imp 1939 1946
imp 1947 89
imp 1948 89
imp 1932 1949
imp 1950 89
imp 1951 89
imp 252 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 196
spec 1546 5 1744
spec 1961 1 1962
imp 1929 292
all 1964
all 1965
= 639 1935
imp 1967 89
all 1968
imp 1969 89
+ 1940 132
= 17 1971
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
imp 1970 1976
imp 1977 89
imp 1978 89
imp 1966 1979
imp 1980 89
imp 1981 89
imp 252 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 588 1255
all 1991
all 1992
* 376 5
s 1994
= 639 1995
imp 1996 89
all 1997
imp 1998 89
* 1 1995
+ 2000 132
= 17 2001
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
imp 1999 2006
imp 2007 89
imp 2008 89
imp 1993 2009
imp 2010 89
imp 2011 89
imp 252 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
subst 2020 117 6 1744 1744
subst 1990 132 0 1744 2021
mp 1544 1963 2022
spec 1314 1 1744
mp 1586 2024 1744
subst 574 1 0 2023 2025
mp 1924 1925 2026
mp 1223 1744 2027
mp 89 1744 2028
intro 2029
gen 2030
mp 1901 1920 2031
intro 2032
dne 2033
mp 89 1744 2034
intro 2035
gen 2036
mp 1897 1899 2037
intro 2038
dne 2039
intro 2040
dne 2041
intro 2042
mp 1499 1744 2043
imp 1496 89
all 2045
imp 1654 89
all 2047
imp 2048 89
spec 1469 17 1744
spec 2049 1 2050
= 133 0
imp 2052 89
all 2053
imp 2054 89
spec 1551 117 1744
= 1334 5
imp 2057 89
all 2058
imp 2059 89
imp 1593 1223
imp 1170 1611
all 2062
all 2063
imp 2064 1357
imp 2065 89
imp 2066 89
imp 252 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
= 64 132
imp 2076 89
imp 2075 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 1377 1640
imp 1634 2083
imp 2084 89
imp 2082 2085
imp 2086 89
imp 2087 89
imp 1341 2088
imp 2089 89
imp 2090 89
imp 2061 2091
imp 2092 89
imp 2093 2061
= 132 0
imp 2095 1405
= 64 272
imp 2097 89
imp 1704 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2095 89
imp 2104 1719
imp 1713 2105
imp 2106 89
imp 2103 2107
imp 2108 89
imp 2109 89
imp 2096 2110
imp 2111 89
imp 2112 89
imp 1673 2113
imp 2114 89
imp 2115 1673
all 2116
+ 767 1
= 2118 51
imp 2119 89
all 2120
imp 2121 89
imp 2122 1405
v n13
* 5 2124
s 2125
+ 2126 1
= 2127 278
imp 2128 89
all 2129
imp 2130 89
+ 283 2125
= 132 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2131 2137
imp 2138 89
imp 271 2139
imp 1001 2140
all 2141
all 2142
imp 2143 1036
imp 2144 89
imp 2145 89
imp 252 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 1408
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
= 237 767
imp 2160 89
all 2161
imp 2162 89
* 767 1
= 2164 5
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 1224 2169
imp 2163 2170
imp 2171 89
imp 2159 2172
imp 2173 89
imp 2174 89
imp 1407 2175
imp 2176 89
imp 2177 89
imp 2123 2178
imp 2179 89
imp 2180 2123
all 2181
all 2182
spec 1556 132 1744
spec 2183 17 2184
spec 2117 5 2185
spec 2094 1 2186
mp 1493 2187 1744
= 8 51
imp 2189 89
all 2190
imp 2191 89
= 1 272
refl 132
law 2194
subst 2193 132 0 1744 2195
spec 102 51 1744
subst 2192 0 132 2196 2197
mp 1338 2188 2198
imp 2093 89
all 2200
imp 2201 89
imp 2115 89
all 2203
imp 2204 89
imp 2205 2060
spec 2206 5 1744
spec 2200 1 1744
mp 1493 2208 1744
intro 2209
mp 2202 2207 2210
subst 2060 5 0 2199 2211
mp 2055 2056 2212
mp 1340 1744 2213
mp 89 1744 2214
intro 2215
gen 2216
mp 1495 1744 2217
intro 2218
dne 2219
mp 89 1744 2220
intro 2221
gen 2222
mp 2046 2051 2223
intro 2224
dne 2225
intro 2226
dne 2227
intro 2228
mp 1500 2044 2229
intro 2230
mp 1503 1744 2231
intro 2232
refl 17
law 2234
subst 1758 17 0 1744 2235
spec 102 1 1744
subst 209 0 17 2236 2237
intro 2238
gen 2239
intro 2240
mp 1499 1744 2241
= 1 5
imp 256 1017
all 2244
all 2245
imp 2246 958
imp 2247 89
imp 2248 89
imp 252 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 256 1105
all 2258
all 2259
imp 2260 958
imp 2261 89
imp 2262 89
imp 252 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 970
spec 972 117 1744
spec 2272 1 2273
imp 588 1105
all 2275
all 2276
imp 2277 2009
imp 2278 89
imp 2279 89
imp 252 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
subst 2288 17 0 1744 1744
mp 2257 2274 2289
refl 1
law 2291
subst 2243 1 51 2290 2292
spec 92 5 1744
subst 493 51 1 2293 2294
intro 2295
gen 2296
intro 2297
mp 1500 2242 2298
intro 2299
mp 1503 1744 2300
intro 2301
mp 1894 2233 2302
intro 2303
dne 2304
mp 1503 1744 2305
intro 2306
mp 1224 1893 2307
intro 2308
dne 2309
intro 2310
intro 2311
gen 2312
gen 2313
gen 2314
mp 1563 1848 2315
intro 2316
mp 1404 1744 1744
intro 2318
mp 1425 1744 1744
intro 2320
intro 2321
mp 1427 1744 2322
intro 2323
dne 2324
mp 1425 2319 2325
intro 2326
mp 1413 1744 1744
intro 2328
intro 2329
mp 1427 1744 2330
intro 2331
dne 2332
mp 1413 2327 2333
intro 2334
mp 1428 1744 1744
intro 2336
intro 2337
mp 1430 1744 2338
intro 2339
dne 2340
mp 1428 2335 2341
intro 2342
mp 1407 1744 1744
intro 2344
intro 2345
mp 1430 1744 2346
intro 2347
dne 2348
mp 1407 2343 2349
intro 2350
mp 1431 1744 1744
intro 2352
intro 2353
mp 1433 1744 2354
intro 2355
dne 2356
mp 1431 2351 2357
intro 2358
mp 1406 1744 1744
intro 2360
intro 2361
mp 1433 1744 2362
intro 2363
dne 2364
mp 1406 2359 2365
intro 2366
mp 1434 2367 1744
intro 2368
intro 2369
gen 2370
gen 2371
gen 2372
gen 2373
mp 1557 2317 2374
intro 2375
spec 219 1 1744
spec 218 0 2377
mp 1550 2378 1744
mp 102 2379 2237
intro 2380
gen 2381
mp 1552 2376 2382
intro 2383
imp 1001 1530
all 2385
all 2386
imp 2387 1036
imp 2388 89
imp 2389 89
imp 252 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
= 5 1823
imp 2399 89
imp 2398 2400
imp 2401 89
imp 2402 89
all 2403
imp 1170 1530
all 2405
all 2406
imp 2407 1357
imp 2408 89
imp 2409 89
imp 252 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 2400
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 1960 2423
imp 2404 89
imp 1544 2425
all 2426
spec 1058 0 1744
spec 2427 5 2428
spec 2424 1 2429
mp 1544 2430 1744
= 17 1
subst 2432 1823 0 1829 1744
intro 2433
mp 2399 1744 1744
intro 2435
intro 2436
mp 2401 1744 2437
intro 2438
dne 2439
mp 2399 2434 2440
intro 2441
mp 2398 1744 1744
intro 2443
intro 2444
mp 2401 1744 2445
intro 2446
dne 2447
mp 2398 2442 2448
intro 2449
mp 2402 2450 1744
mp 1405 1744 2451
intro 2452
gen 2453
mp 2404 2431 2454
intro 2455
dne 2456
intro 2457
gen 2458
gen 2459
mp 1547 2384 2460
intro 2461
spec 49 1 1744
* 0 5
= 1 2464
refl 48
law 2466
subst 2465 48 5 1744 2467
subst 2432 48 0 2463 2468
mp 1405 1744 2469
intro 2470
gen 2471
mp 1511 1744 2472
intro 2473
dne 2474
intro 2475
gen 2476
mp 1514 2462 2477
intro 2478
imp 2075 2076
all 2480
= 174 1239
imp 2482 89
all 2483
imp 2484 89
imp 2485 1611
all 2486
all 2487
s 767
* 2489 5
s 2490
= 742 2491
imp 2492 89
all 2493
imp 2494 89
* 1 2491
+ 2496 117
= 17 2497
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 2495 2502
imp 2503 89
imp 2504 89
imp 2488 2505
imp 2506 89
imp 2507 89
imp 252 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 445
all 2517
= 1334 117
imp 2519 89
all 2520
imp 2521 89
imp 2518 2522
imp 2522 2518
imp 2524 89
imp 2523 2525
imp 2526 89
imp 1640 2527
imp 2481 2528
imp 1377 2529
imp 1634 2530
imp 1704 2097
all 2532
= 174 1595
imp 2534 89
all 2535
imp 2536 89
imp 2537 1690
all 2538
all 2539
s 800
* 2541 5
s 2542
= 742 2543
imp 2544 89
all 2545
imp 2546 89
* 1 2543
+ 2548 117
= 17 2549
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 2547 2554
imp 2555 89
imp 2556 89
imp 2540 2557
imp 2558 89
imp 2559 89
imp 252 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
= 59 589
imp 2569 89
all 2570
imp 2571 89
imp 2568 2572
all 2573
= 1589 17
imp 2575 89
all 2576
imp 2577 89
imp 2574 2578
imp 2578 2574
imp 2580 89
imp 2579 2581
imp 2582 89
imp 1719 2583
imp 2533 2584
imp 2104 2585
imp 1713 2586
all 2587
imp 2154 1270
all 2589
= 174 1674
imp 2591 89
all 2592
imp 2593 89
imp 2594 2140
all 2595
all 2596
s 1239
* 2598 5
s 2599
= 742 2600
imp 2601 89
all 2602
imp 2603 89
* 1 2600
+ 2605 117
= 17 2606
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
imp 2604 2611
imp 2612 89
imp 2613 89
imp 2597 2614
imp 2615 89
imp 2616 89
imp 252 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 574
all 2626
= 1668 17
imp 2628 89
all 2629
imp 2630 89
imp 2627 2631
imp 2631 2627
imp 2633 89
imp 2632 2634
imp 2635 89
imp 2169 2636
imp 2590 2637
imp 1224 2638
imp 2163 2639
all 2640
all 2641
= 237 800
imp 2643 89
all 2644
imp 2645 89
v n14
* 5 2647
s 2648
+ 2649 1
= 2650 278
imp 2651 89
all 2652
imp 2653 89
+ 283 2648
= 132 2655
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 2654 2660
imp 2661 89
imp 271 2662
imp 1001 2663
all 2664
all 2665
imp 2666 1036
imp 2667 89
imp 2668 89
imp 252 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 1270
all 2678
* 800 1
= 2680 5
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 1282 2663
all 2686
all 2687
imp 2688 1302
imp 2689 89
imp 2690 89
imp 252 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 574
all 2700
imp 2701 1319
imp 1319 2701
imp 2703 89
imp 2702 2704
imp 2705 89
imp 2685 2706
imp 2679 2707
imp 1224 2708
imp 2646 2709
all 2710
all 2711
all 2712
spec 1332 132 1744
spec 2713 117 2714
spec 2642 17 2715
spec 2588 5 2716
spec 2531 1 2717
mp 1238 2718 1744
mp 1224 2719 1744
imp 2093 2481
imp 2115 2533
all 2722
imp 2180 2590
all 2724
all 2725
spec 1439 132 1744
spec 2726 17 2727
spec 2723 5 2728
spec 2721 1 2729
mp 1493 2730 1744
mp 1272 2720 2731
imp 2093 2084
imp 2115 2106
all 2734
imp 2180 2171
all 2736
all 2737
spec 1444 132 1744
spec 2738 17 2739
spec 2735 5 2740
spec 2733 1 2741
mp 1493 2742 1744
mp 1238 2743 1744
mp 1224 2744 1744
mp 1278 2732 2745
mp 1320 1744 1744
intro 2747
intro 2748
mp 1323 2746 2749
intro 2750
dne 2751
mp 1315 2752 1744
mp 1319 1744 2753
intro 2754
gen 2755
mp 1495 1744 2756
intro 2757
dne 2758
intro 2759
gen 2760
intro 2761
mp 1499 1744 2762
imp 1586 493
all 2764
mp 1321 1744 1744
intro 2766
intro 2767
mp 1323 2746 2768
intro 2769
dne 2770
mp 1319 2771 2211
mp 1315 1744 2772
intro 2773
gen 2774
mp 1495 1744 2775
intro 2776
dne 2777
mp 2765 1744 2778
intro 2779
gen 2780
mp 2046 2051 2781
intro 2782
dne 2783
intro 2784
mp 1500 2763 2785
intro 2786
intro 2787
intro 2788
gen 2789
gen 2790
gen 2791
mp 1508 2479 2792
intro 2793
imp 2046 89
imp 456 2795
all 2796
all 2797
= 7 6
imp 2799 89
all 2800
imp 2801 89
= 7 173
imp 2803 89
all 2804
imp 2805 89
imp 2806 2795
imp 456 2049
all 2808
spec 2809 198 1744
spec 2807 1 2810
spec 97 198 1744
mp 2802 2811 2812
gen 2813
intro 2814
all 2807
imp 2797 2816
all 2817
= 7 0
imp 2819 89
all 2820
imp 2821 89
imp 2822 1468
all 2823
ind 2797
spec 186 1 1744
imp 102 191
imp 256 2827
= 742 17
imp 2829 89
all 2830
imp 2831 89
= 742 5
imp 2833 89
all 2834
imp 2835 89
imp 113 2836
imp 2832 2837
all 2838
spec 130 198 1744
spec 2839 0 2840
spec 2828 1 2841
mp 2822 2842 1744
mp 102 2843 2237
mp 185 2826 2844
intro 2845
dne 2846
intro 2847
gen 2848
mp 2824 2825 2849
= 118 51
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 921 89
= 0 0
imp 1404 2857
imp 1405 2857
= 64 17
imp 2860 89
imp 2271 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 1894 1423
imp 1417 2867
imp 2868 89
imp 2866 2869
imp 2870 89
imp 2871 89
imp 2859 2872
imp 2873 89
imp 2874 89
imp 2858 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
spec 2045 0 1744
imp 2854 2857
imp 196 2857
= 64 5
imp 2884 89
imp 2257 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 197 2856
imp 1474 2891
imp 2892 89
imp 2890 2893
imp 2894 89
imp 2895 89
imp 2883 2896
imp 2897 89
imp 2898 89
imp 2882 2899
imp 2900 89
spec 2878 1 1744
intro 1878
mp 2882 1744 2903
mp 2883 1744 2903
imp 256 850
all 2906
all 2907
imp 2908 296
imp 2909 89
imp 2910 89
imp 252 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 56 89
imp 2919 2920
imp 2921 89
spec 2888 51 1744
spec 307 17 1744
mp 2919 1744 2924
spec 56 1 1744
mp 56 2925 2926
intro 2927
mp 2922 2923 2928
intro 2929
mp 2890 1744 2930
intro 1744
intro 2932
mp 2892 2931 2933
intro 2934
mp 2895 2905 2935
intro 2936
mp 2898 2904 2937
intro 2938
mp 2901 2902 2939
intro 2940
mp 2880 2881 2941
intro 2942
mp 2795 1744 2943
intro 2944
imp 1340 1405
imp 1625 2077
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 2085
imp 2952 89
imp 2953 89
imp 2946 2954
imp 2955 89
imp 2956 89
imp 1594 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 1733 89
all 2966
imp 2967 89
imp 500 2968
spec 2969 1 1744
+ 239 1
= 2971 17
imp 2972 89
all 2973
imp 2974 89
= 7 239
imp 2976 89
all 2977
imp 2978 89
* 51 17
s 2980
= 174 2981
imp 2982 89
all 2983
imp 2984 89
+ 2981 1
= 2986 5
imp 2987 89
all 2988
imp 2989 89
imp 2990 191
imp 2985 2991
s 55
spec 2839 2993 2840
spec 2992 5 2994
= 198 2993
= 6 1
imp 2997 191
spec 115 198 1744
spec 2998 2993 2999
= 1 239
= 239 1
+ 1 51
spec 15 1 1744
spec 14 51 3004
+ 5 51
= 1 3006
= 3006 1
+ 1 0
s 3009
+ 5 0
s 3011
= 3012 198
add0 1
law 3014
refl 3010
law 3016
subst 3013 3009 1 3015 3017
addS 1 0
law 3019
subst 3008 3010 198 3018 3020
refl 3003
law 3022
subst 3007 3003 198 3021 3023
= 239 198
refl 2993
law 3026
subst 3025 55 1 2926 3027
subst 3002 198 3003 3024 3028
subst 3002 3003 309 3005 3029
subst 3001 2993 309 3030 3027
subst 2997 3003 309 3005 3024
subst 2997 309 2993 3031 3032
mp 2996 3000 3033
mp 2979 2995 3034
* 132 5
+ 3036 1
= 3037 17
imp 3038 89
all 3039
imp 3040 89
= 2971 3036
imp 3042 89
all 3043
imp 3044 89
* 272 17
= 2986 3046
imp 3047 89
all 3048
imp 3049 89
+ 3046 1
= 3051 5
imp 3052 89
all 3053
imp 3054 89
imp 3055 2990
imp 3050 3056
* 51 117
s 3058
+ 3059 1
= 3060 17
imp 3061 89
all 3062
imp 3063 89
= 3060 5
imp 3065 89
all 3066
imp 3067 89
imp 113 3068
imp 3064 3069
all 3070
spec 130 2993 1744
spec 3071 331 3072
spec 3057 5 3073
* 272 5
= 2986 3075
imp 3076 89
all 3077
imp 3078 89
imp 113 3079
imp 318 3080
imp 1238 3081
* 589 5
= 2986 3083
imp 3084 89
all 3085
imp 3086 89
imp 113 3087
imp 318 3088
imp 1634 3089
all 3090
= 2986 153
imp 3092 89
all 3093
imp 3094 89
imp 113 3095
imp 318 3096
imp 1474 3097
all 3098
all 3099
spec 1461 51 1744
spec 3100 117 3101
spec 3091 1 3102
spec 3082 1 3103
imp 1404 89
imp 2060 89
= 7 272
imp 3107 89
all 3108
imp 3109 89
imp 3106 3110
spec 636 117 1744
spec 3111 51 3112
mp 3105 3113 1744
mp 1417 3104 3114
spec 1872 1 1873
mp 102 3116 2237
= 1418 0
subst 2243 1 0 1744 2292
mul0 117
law 3120
subst 3118 0 1 3119 3121
= 1 3036
refl 331
law 3124
subst 3123 331 5 1744 3125
subst 2432 331 0 3122 3126
mp 1405 1744 3127
intro 3128
subst 196 0 1 1744 1878
mp 196 3129 3130
intro 3131
mp 1870 3117 3132
mp 322 3115 3133
spec 97 1 1744
mp 97 3134 3135
mp 3045 3074 3136
= 3036 1
imp 3138 3055
spec 115 331 1744
spec 3139 5 3140
mp 918 3141 1744
mp 3041 3137 3142
mp 2975 3035 3143
mp 456 2970 3144
imp 2205 89
all 3146
imp 3147 89
= 272 0
imp 3149 1405
= 64 589
imp 3151 89
imp 2154 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3149 89
imp 3158 2169
imp 2163 3159
imp 3160 89
imp 3157 3161
imp 3162 89
imp 3163 89
imp 3150 3164
imp 3165 89
imp 3166 89
imp 2123 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
+ 800 1
= 3176 51
imp 3177 89
all 3178
imp 3179 89
imp 3180 1405
= 589 0
imp 3182 1405
= 64 596
imp 3184 89
imp 2677 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3182 89
imp 3191 2685
imp 2646 3192
imp 3193 89
imp 3190 3194
imp 3195 89
imp 3196 89
imp 3183 3197
imp 3198 89
imp 3199 89
imp 3181 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
= 376 0
imp 2122 3209
imp 3149 3209
= 174 2541
imp 3212 89
all 3213
imp 3214 89
imp 3215 2140
all 3216
all 3217
s 1286
* 3219 5
s 3220
= 742 3221
imp 3222 89
all 3223
imp 3224 89
* 1 3221
+ 3226 117
= 17 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 3225 3232
imp 3233 89
imp 3234 89
imp 3218 3235
imp 3236 89
imp 3237 89
imp 252 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 3152
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 3161
imp 3252 89
imp 3253 89
imp 3211 3254
imp 3255 89
imp 3256 89
imp 3210 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
spec 3206 173 1744
= 173 0
imp 1672 3264
imp 2095 3264
= 174 2489
imp 3267 89
all 3268
imp 3269 89
imp 3270 1690
all 3271
all 3272
s 866
* 3274 5
s 3275
= 742 3276
imp 3277 89
all 3278
imp 3279 89
* 1 3276
+ 3281 117
= 17 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 3280 3287
imp 3288 89
imp 3289 89
imp 3273 3290
imp 3291 89
imp 3292 89
imp 252 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
= 1369 272
imp 3302 89
imp 3301 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
= 1714 17
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 2104 3313
imp 1713 3314
imp 3315 89
imp 3308 3316
imp 3317 89
imp 3318 89
imp 3266 3319
imp 3320 89
imp 3321 89
imp 3265 3322
imp 3323 89
spec 3260 5 1744
mp 1672 1744 1744
intro 3326
dne 3327
intro 3328
mp 3265 1744 3329
mp 2095 1744 1744
intro 3331
dne 3332
intro 3333
mp 3266 1744 3334
imp 1929 1611
all 3336
all 3337
* 117 800
s 3339
+ 3340 1
= 3341 1935
imp 3342 89
all 3343
imp 3344 89
+ 1940 3339
= 17 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3345 3351
imp 3352 89
imp 3353 89
imp 3338 3354
imp 3355 89
imp 3356 89
imp 252 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
* 1 589
* 3366 5
= 3367 132
imp 3368 89
imp 3365 3369
imp 3370 89
spec 3306 3366 1744
imp 1170 1690
all 3373
all 3374
imp 3375 1357
imp 3376 89
imp 3377 89
imp 252 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
* 117 1239
s 3387
+ 3388 1
= 3389 3276
imp 3390 89
all 3391
imp 3392 89
+ 3281 3387
= 17 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3393 3399
imp 3400 89
imp 3401 89
imp 3273 3402
imp 3403 89
imp 3404 89
imp 252 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3386 3413
imp 760 2140
all 3415
all 3416
imp 3417 854
imp 3418 89
imp 3419 89
imp 252 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 870 2140
all 3429
all 3430
* 117 1595
s 3432
+ 3433 1
= 3434 879
imp 3435 89
all 3436
imp 3437 89
+ 884 3432
= 17 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3438 3444
imp 3445 89
imp 3446 89
imp 3431 3447
imp 3448 89
imp 3449 89
imp 252 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3428 3458
all 3459
spec 907 589 1744
spec 3460 17 3461
spec 3414 1 3462
mp 1625 3463 1744
mp 3365 1744 3464
* 835 17
= 3466 1
* 589 64
* 5 17
* 596 3469
= 3470 1
* 589 117
= 3470 1714
refl 3468
law 3474
subst 3473 64 117 1744 3475
subst 3471 3472 132 1744 3476
* 1 927
= 1 3470
* 1 3083
* 596 17
* 5 3481
= 3482 59
* 1 596
= 1714 3484
spec 66 589 1744
spec 3485 5 3486
refl 3480
law 3488
subst 3483 3083 927 3487 3489
* 835 1
* 5 1714
= 3491 3492
spec 86 1 1744
spec 85 589 3494
spec 3493 5 3495
* 1635 5
* 596 5
* 3498 17
= 3499 1369
spec 3485 1 3486
refl 3497
law 3502
subst 3500 1635 3366 3501 3503
= 1 3499
* 3498 1
* 596 59
= 3506 3507
* 767 5
* 3509 1
* 767 59
= 3510 3511
all 3512
spec 86 589 1744
spec 3513 1 3514
spec 3508 5 3515
subst 3505 3497 3468 3516 3503
subst 3471 3497 3367 3504 3517
subst 3471 3367 3480 3496 3518
subst 3471 3480 3478 3490 3519
subst 3479 3468 3478 3520 3475
subst 3467 3480 3478 3490 3496
subst 3467 3478 3468 3521 3522
subst 3467 3468 132 3477 3523
mp 3368 3465 3524
intro 3525
mp 3371 3372 3526
intro 3527
mp 3308 1744 3528
mp 1713 1744 1744
= 272 1
= 1714 0
= 1 132
refl 117
law 3534
subst 3533 117 0 1744 3535
mul0 589
law 3537
subst 3532 0 117 3536 3538
* 596 132
= 1 3540
refl 3472
law 3542
subst 3541 3472 132 1744 3543
subst 3531 3472 0 3539 3544
mp 2095 1744 3545
intro 3546
mp 1377 3530 3547
intro 3548
intro 3549
mp 3315 3529 3550
intro 3551
mp 3318 3335 3552
intro 3553
mp 3321 3330 3554
intro 3555
mp 3324 3325 3556
intro 3557
mp 3262 3263 3558
intro 3559
intro 3560
mp 1270 1744 1744
intro 3562
intro 3563
mp 1626 1744 3564
intro 3565
dne 3566
mp 1270 3561 3567
intro 3568
mp 1625 1744 1744
intro 3570
intro 3571
mp 1626 1744 3572
intro 3573
dne 3574
mp 1625 3569 3575
intro 3576
mp 1627 3577 1744
mp 3208 1744 3578
intro 3579
gen 3580
mp 1629 1744 3581
intro 3582
dne 3583
intro 3584
mp 1642 1744 1744
intro 3586
intro 3587
mp 1644 1744 3588
intro 3589
dne 3590
mp 1642 3585 3591
intro 3592
mp 1630 1744 1744
intro 3594
intro 3595
mp 1644 1744 3596
intro 3597
dne 3598
mp 1630 3593 3599
intro 3600
mp 1645 1744 1744
intro 3602
intro 3603
mp 1647 1744 3604
intro 3605
dne 3606
mp 1645 3601 3607
intro 3608
mp 1647 1744 2346
intro 3610
dne 3611
mp 1407 3609 3612
intro 3613
mp 1648 1744 1744
intro 3615
intro 3616
mp 1650 1744 3617
intro 3618
dne 3619
mp 1648 3614 3620
intro 3621
mp 1594 1744 1744
intro 3623
intro 3624
mp 1650 1744 3625
intro 3626
dne 3627
mp 1594 3622 3628
intro 3629
mp 1651 3630 1744
mp 3175 1744 3631
intro 3632
gen 3633
mp 1653 1744 3634
intro 3635
dne 3636
mp 3148 1744 3637
intro 3638
gen 3639
mp 2048 3145 3640
intro 3641
dne 3642
mp 2965 1744 3643
intro 3644
gen 3645
mp 920 1744 3646
intro 3647
dne 3648
mp 2795 1744 3649
intro 3650
mp 2856 2945 3651
intro 3652
dne 3653
mp 2795 1744 3654
intro 3655
mp 196 1744 1744
intro 3657
dne 3658
intro 3659
intro 3660
mp 2892 2931 3661
intro 3662
mp 2895 2905 3663
intro 3664
mp 2898 2904 3665
intro 3666
mp 2901 2902 3667
intro 3668
mp 2880 2881 3669
intro 3670
mp 2795 1744 3671
intro 3672
mp 197 3656 3673
intro 3674
dne 3675
mp 2795 1744 3676
intro 3677
imp 712 1756
imp 1417 3679
= 237 17
imp 3681 89
all 3682
imp 3683 89
imp 113 1756
imp 3684 3685
all 3686
spec 130 236 1744
spec 3687 17 3688
spec 3680 51 3689
mp 1474 3690 1744
mp 2854 3691 1744
mp 1751 1752 3692
intro 3693
dne 3694
intro 3695
intro 3696
mp 2892 2931 3697
intro 3698
mp 2895 2905 3699
intro 3700
mp 2898 2904 3701
intro 3702
mp 2901 2902 3703
intro 3704
mp 2880 2881 3705
intro 3706
mp 2795 1744 3707
intro 3708
mp 2855 3678 3709
intro 3710
dne 3711
intro 3712
= 7 132
imp 3714 89
all 3715
imp 3716 89
imp 3717 2968
spec 3718 1 1744
imp 126 191
imp 817 3720
spec 2839 5 2840
spec 3721 17 3722
mp 456 3723 1744
= 742 6
imp 3725 89
all 3726
imp 3727 89
imp 3728 126
spec 345 5 1744
spec 3729 17 3730
mp 663 3731 1744
mp 452 3724 3732
mp 500 3719 3733
intro 3734
gen 3735
mp 2809 3713 3736
intro 3737
gen 3738
intro 3739
gen 3740
mp 2818 2850 3741
mp 2798 2815 3742
gen 3743
mp 1470 2794 3744
intro 3745
* 638 17
+ 3747 1
= 3748 153
imp 3749 89
all 3750
imp 3751 89
= 1451 3747
imp 3753 89
all 3754
imp 3755 89
* 640 117
= 1130 3757
imp 3758 89
all 3759
imp 3760 89
+ 3757 1
= 3762 5
imp 3763 89
all 3764
imp 3765 89
= 1130 5
imp 3767 89
all 3768
imp 3769 89
imp 3766 3770
imp 3761 3771
* 589 132
s 3773
+ 3774 1
= 3775 17
imp 3776 89
all 3777
imp 3778 89
= 3775 5
imp 3780 89
all 3781
imp 3782 89
imp 113 3783
imp 3779 3784
all 3785
s 153
spec 130 3787 1744
spec 3786 1994 3788
spec 3772 70 3789
+ 151 51
+ 3791 1
= 3792 3747
imp 3793 89
all 3794
imp 3795 89
= 1451 3791
imp 3797 89
all 3798
imp 3799 89
+ 1128 51
= 1130 3801
imp 3802 89
all 3803
imp 3804 89
+ 3801 1
= 3806 5
imp 3807 89
all 3808
imp 3809 89
imp 3810 3770
imp 3805 3811
+ 153 51
spec 3786 3813 3788
spec 3812 1994 3814
= 3787 3813
= 1450 1
imp 3817 3770
spec 115 3787 1744
spec 3818 3813 3819
* 5 117
+ 51 3821
= 1 3791
= 3791 1
+ 3821 51
* 17 132
+ 3826 1
+ 1 3826
= 3827 3828
spec 15 3821 1744
spec 3829 51 3830
= 3791 3003
* 1 132
= 1418 3833
spec 66 117 1744
spec 3834 5 3835
refl 3813
law 3837
subst 3832 153 3821 3836 3838
subst 3824 3825 3822 3831 3839
subst 3823 3813 3822 3840 3838
s 3821
+ 3826 51
= 1 3843
= 3843 1
+ 3821 0
s 3846
+ 3826 0
s 3848
= 3849 198
add0 3821
law 3851
refl 3847
law 3853
subst 3850 3846 3821 3852 3854
addS 3821 0
law 3856
subst 3845 3847 3842 3855 3857
refl 3825
law 3859
subst 3844 3825 3842 3858 3860
= 1450 198
refl 3787
law 3863
subst 3862 153 3821 3836 3864
subst 3817 3842 3825 3861 3865
subst 3817 3825 3822 3831 3866
subst 3817 3822 3813 3841 3867
mp 3816 3820 3868
mp 3800 3815 3869
+ 151 17
+ 3871 1
= 3872 3747
imp 3873 89
all 3874
imp 3875 89
= 3792 3871
imp 3877 89
all 3878
imp 3879 89
+ 1128 117
= 3806 3881
imp 3882 89
all 3883
imp 3884 89
+ 3881 1
= 3886 5
imp 3887 89
all 3888
imp 3889 89
imp 3890 3810
imp 3885 3891
+ 3773 51
+ 3893 1
= 3894 17
imp 3895 89
all 3896
imp 3897 89
= 3894 5
imp 3899 89
all 3900
imp 3901 89
imp 113 3902
imp 3898 3903
all 3904
+ 153 5
spec 130 3813 1744
spec 3905 3906 3907
spec 3892 1994 3908
= 152 151
imp 3910 89
all 3911
imp 3912 89
+ 1128 1
= 3914 1128
imp 3915 89
all 3916
imp 3917 89
+ 1128 5
= 3806 3919
imp 3920 89
all 3921
imp 3922 89
imp 322 3923
imp 3918 3924
+ 3773 1
= 3926 3773
imp 3927 89
all 3928
imp 3929 89
+ 3773 17
+ 3931 1
+ 3773 5
= 3932 3933
imp 3934 89
all 3935
imp 3936 89
imp 113 3937
imp 3930 3938
all 3939
* 596 272
+ 3941 1
= 3942 117
imp 3943 89
all 3944
imp 3945 89
+ 3941 17
+ 3947 1
= 3948 140
imp 3949 89
all 3950
imp 3951 89
imp 113 3952
imp 3946 3953
all 3954
all 3955
spec 149 153 1744
spec 3956 153 3957
spec 3940 51 3958
spec 3925 5 3959
spec 97 153 1744
mp 3913 3960 3961
mp 318 3962 1744
mp 3880 3909 3963
= 3906 1994
= 3871 1
imp 3966 3890
spec 115 3906 1744
spec 3967 1994 3968
+ 5 3821
= 1 3747
= 3747 1
+ 51 117
* 3973 5
+ 51 132
* 3975 17
= 3976 1
+ 238 153
+ 2980 151
= 3979 1
+ 5 153
+ 17 151
= 3982 25
refl 3981
law 3984
subst 3983 153 3821 3836 3985
+ 1 151
= 3979 3987
spec 56 5 1744
refl 3978
law 3990
subst 3988 238 5 3989 3991
subst 3980 3981 3970 3986 3992
* 3975 1
+ 55 1418
= 3994 3995
+ 51 5
* 3997 1
+ 55 59
= 3998 3999
all 4000
spec 80 51 1744
spec 4001 117 4002
spec 3996 5 4003
subst 3977 3978 3970 3993 4004
= 3747 1369
= 638 1
+ 117 51
+ 1 132
= 133 4009
spec 15 117 1744
spec 4010 51 4011
+ 132 51
= 1 4013
= 4013 1
+ 117 0
s 4016
+ 132 0
s 4018
= 4019 198
add0 117
law 4021
refl 4017
law 4023
subst 4020 4016 117 4022 4024
addS 117 0
law 4026
subst 4015 4017 376 4025 4027
refl 4008
law 4029
subst 4014 4008 376 4028 4030
subst 4007 4008 3973 4012 4031
refl 1994
law 4033
subst 4006 376 3973 4032 4034
subst 3972 3974 3970 4005 4035
subst 3971 1994 3970 4036 4034
+ 3821 5
spec 3829 5 3830
= 3871 42
refl 3906
law 4041
subst 4040 153 3821 3836 4042
subst 3966 4038 3970 4039 4043
subst 3966 3970 1994 4037 4044
mp 3965 3969 4045
mp 3876 3964 4046
mp 3796 3870 4047
mp 3756 3790 4048
+ 640 1
= 4050 132
imp 4051 89
all 4052
imp 4053 89
= 3762 3036
imp 4055 89
all 4056
imp 4057 89
imp 126 4058
imp 4054 4059
+ 866 1
= 4061 272
imp 4062 89
all 4063
imp 4064 89
* 866 17
+ 4066 1
= 4067 3075
imp 4068 89
all 4069
imp 4070 89
imp 113 4071
imp 4065 4072
all 4073
+ 1286 1
= 4075 117
imp 4076 89
all 4077
imp 4078 89
* 1286 17
+ 4080 1
= 4081 153
imp 4082 89
all 4083
imp 4084 89
imp 113 4085
imp 4079 4086
all 4087
all 4088
spec 162 376 1744
spec 4089 17 4090
spec 4074 5 4091
spec 4060 1 4092
mp 1449 4093 1744
mp 113 4094 1744
mp 3752 4049 4095
intro 4096
intro 4097
intro 4098
gen 4099
gen 4100
gen 4101
gen 4102
mp 1462 3746 4103
intro 4104
mp 1417 1744 1744
mp 1224 4106 1744
intro 4107
mp 1425 4108 2325
intro 4109
mp 1413 4110 2333
intro 4111
mp 1428 4112 2341
intro 4113
mp 1407 4114 2349
intro 4115
mp 1431 4116 2357
intro 4117
mp 1406 4118 2365
intro 4119
mp 1434 4120 1744
intro 4121
intro 4122
intro 4123
gen 4124
gen 4125
gen 4126
gen 4127
mp 1445 4105 4128
intro 4129
imp 1593 1340
imp 2095 1340
imp 1282 1611
all 4133
all 4134
imp 4135 1302
imp 4136 89
imp 4137 89
imp 252 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
= 1048 272
imp 4147 89
imp 4146 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
= 1635 117
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
imp 2104 4158
imp 1634 4159
imp 4160 89
imp 4153 4161
imp 4162 89
imp 4163 89
imp 4132 4164
imp 4165 89
imp 4166 89
imp 4131 4167
imp 4168 89
imp 1368 1370
imp 4169 4170
imp 1672 2095
imp 3149 2095
imp 2485 1690
all 4174
all 4175
imp 4176 2505
imp 4177 89
imp 4178 89
imp 252 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
= 1369 589
imp 4188 89
imp 4187 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 3158 3313
imp 1713 4195
imp 4196 89
imp 4194 4197
imp 4198 89
imp 4199 89
imp 4173 4200
imp 4201 89
imp 4202 89
imp 4172 4203
imp 4204 89
imp 4146 2097
imp 4205 4206
all 4207
imp 2122 1223
imp 3182 1223
imp 1170 2140
all 4211
all 4212
imp 4213 1357
imp 4214 89
imp 4215 89
imp 252 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
= 1369 596
imp 4225 89
imp 4224 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
= 2164 17
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
imp 3191 4236
imp 2163 4237
imp 4238 89
imp 4231 4239
imp 4240 89
imp 4241 89
imp 4210 4242
imp 4243 89
imp 4244 89
imp 4209 4245
imp 4246 89
imp 1704 3151
imp 4247 4248
all 4249
all 4250
imp 3180 1223
imp 1170 2663
all 4253
all 4254
imp 4255 1357
imp 4256 89
imp 4257 89
imp 252 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 1371
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
= 2680 17
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 1377 4276
imp 2646 4277
imp 4278 89
imp 4271 4279
imp 4280 89
imp 4281 89
imp 1341 4282
imp 4283 89
imp 4284 89
imp 4252 4285
imp 4286 89
imp 4287 2589
all 4288
all 4289
all 4290
spec 1399 132 1744
spec 4291 117 4292
spec 4251 17 4293
spec 4208 5 4294
spec 4171 1 4295
mp 1393 4296 1744
mp 1214 4297 1744
intro 4298
gen 4299
intro 4300
gen 4301
gen 4302
gen 4303
gen 4304
mp 1440 4130 4305
intro 4306
= 3469 132
imp 1344 1189
imp 4309 89
imp 4310 89
imp 252 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
= 639 1288
imp 4320 89
all 4321
imp 4322 89
+ 1293 132
= 17 4324
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
imp 4323 4329
imp 4330 89
imp 4331 89
imp 4135 4332
imp 4333 89
imp 4334 89
imp 252 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4146 109
imp 4343 4344
= 639 2491
imp 4346 89
all 4347
imp 4348 89
+ 2496 132
= 17 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4349 4355
imp 4356 89
imp 4357 89
imp 4176 4358
imp 4359 89
imp 4360 89
imp 252 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4187 109
imp 4369 4370
all 4371
imp 2143 1072
imp 4373 89
imp 4374 89
imp 252 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 2154 109
imp 4383 4384
all 4385
all 4386
spec 1088 272 1744
spec 4387 117 4388
spec 4372 1 4389
spec 4345 5 4390
mp 1368 4391 1744
mp 4319 4392 1744
subst 4147 1 5 4393 1744
intro 4394
mp 1370 1744 1744
intro 4396
intro 4397
mp 1372 1744 4398
intro 4399
dne 4400
mp 1370 4395 4401
intro 4402
mp 1368 1744 1744
intro 4404
intro 4405
mp 1372 1744 4406
intro 4407
dne 4408
mp 1368 4403 4409
intro 4410
mp 1373 4411 1744
mp 4308 1744 4412
intro 4413
gen 4414
mp 1375 1744 4415
intro 4416
dne 4417
intro 4418
mp 1384 1744 1744
intro 4420
intro 4421
mp 1386 1744 4422
intro 4423
dne 4424
mp 1384 4419 4425
intro 4426
mp 1376 1744 1744
intro 4428
intro 4429
mp 1386 1744 4430
intro 4431
dne 4432
mp 1376 4427 4433
intro 4434
mp 1387 1744 1744
intro 4436
intro 4437
mp 1389 1744 4438
intro 4439
dne 4440
mp 1387 4435 4441
intro 4442
mp 1341 1744 1744
intro 4444
intro 4445
mp 1389 1744 4446
intro 4447
dne 4448
mp 1341 4443 4449
intro 4450
mp 1390 1744 1744
intro 4452
intro 4453
mp 1392 1744 4454
intro 4455
dne 4456
mp 1390 4451 4457
intro 4458
mp 1339 1744 1744
intro 4460
intro 4461
mp 1392 1744 4462
intro 4463
dne 4464
mp 1339 4459 4465
intro 4466
mp 1393 4467 1744
intro 4468
intro 4469
gen 4470
gen 4471
gen 4472
gen 4473
gen 4474
mp 1400 4307 4475
intro 4476
imp 1269 89
all 4478
imp 760 1611
all 4480
all 4481
imp 4482 854
imp 4483 89
imp 4484 89
imp 252 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
spec 912 132 1744
spec 4496 5 4497
imp 2516 89
all 4499
imp 760 1690
all 4501
all 4502
imp 4503 854
imp 4504 89
imp 4505 89
imp 252 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
spec 912 272 1744
spec 4517 132 4518
* 17 596
* 4520 1
= 4521 272
imp 4522 89
all 4523
imp 4524 89
= 1714 117
imp 4526 89
all 4527
imp 4528 89
* 17 117
= 4521 4530
imp 4531 89
all 4532
imp 4533 89
* 117 767
* 4535 1
= 4536 153
imp 4537 89
all 4538
imp 4539 89
imp 4540 2168
imp 1224 4541
* 151 1
= 4543 3036
imp 4544 89
all 4545
imp 4546 89
imp 4547 917
imp 1377 4548
all 4549
spec 1233 5 1744
spec 4550 589 4551
spec 4542 17 4552
= 1048 0
spec 49 17 1744
subst 4554 0 5 1822 4555
= 1 4530
refl 3469
law 4558
subst 4557 3469 132 1744 4559
subst 3531 3469 0 4556 4560
mp 2095 1744 4561
intro 4562
mp 1894 4553 4563
= 4536 5
imp 4565 89
all 4566
imp 4567 89
subst 4568 132 3469 4560 1744
mp 4534 4564 4569
mp 4529 1744 4570
intro 4571
= 4521 5
imp 4573 89
all 4574
imp 4575 89
= 4536 17
imp 4577 89
all 4578
imp 4579 89
imp 917 4568
imp 4580 4581
* 132 800
* 4583 1
= 4584 17
imp 4585 89
all 4586
imp 4587 89
= 4584 5
imp 4589 89
all 4590
imp 4591 89
imp 917 4592
imp 4588 4593
all 4594
spec 925 927 1744
spec 4595 1 4596
spec 4582 132 4597
imp 3270 1611
all 4599
all 4600
s 4583
+ 4602 1
= 4603 3276
imp 4604 89
all 4605
imp 4606 89
+ 3281 4583
= 17 4608
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
imp 4607 4613
imp 4614 89
imp 4615 89
imp 4601 4616
imp 4617 89
imp 4618 89
imp 252 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
= 639 589
imp 4628 89
all 4629
imp 4630 89
= 4050 596
imp 4632 89
all 4633
imp 4634 89
imp 3215 1690
all 4636
all 4637
* 272 1239
s 4639
+ 4640 1
= 4641 3221
imp 4642 89
all 4643
imp 4644 89
+ 3226 4639
= 17 4646
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
imp 4645 4651
imp 4652 89
imp 4653 89
imp 4638 4654
imp 4655 89
imp 4656 89
imp 252 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 2568 4568
imp 4665 4666
imp 4635 4667
= 4061 767
imp 4669 89
all 4670
imp 4671 89
= 174 2598
imp 4673 89
all 4674
imp 4675 89
imp 4676 2140
all 4677
all 4678
s 2489
* 4680 5
s 4681
= 639 4682
imp 4683 89
all 4684
imp 4685 89
* 1 4682
+ 4687 132
= 17 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4686 4693
imp 4694 89
imp 4695 89
imp 4679 4696
imp 4697 89
imp 4698 89
imp 252 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 2625 917
imp 4707 4708
imp 4672 4709
all 4710
s 1595
= 174 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 2663
all 4717
all 4718
s 2541
* 4720 5
s 4721
= 639 4722
imp 4723 89
all 4724
imp 4725 89
* 1 4722
+ 4727 132
= 17 4728
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 4726 4733
imp 4734 89
imp 4735 89
imp 4719 4736
imp 4737 89
imp 4738 89
imp 252 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 2677 917
imp 4747 4748
imp 4079 4749
all 4750
all 4751
v n15
* 5 4753
s 4754
+ 4755 1
= 4756 278
imp 4757 89
all 4758
imp 4759 89
+ 283 4754
= 132 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 4760 4766
imp 4767 89
imp 271 4768
imp 1170 4769
all 4770
all 4771
imp 4772 1189
imp 4773 89
imp 4774 89
imp 252 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 1001 4769
all 4784
all 4785
imp 4786 1036
imp 4787 89
imp 4788 89
imp 252 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 917
imp 4783 4798
imp 137 4799
all 4800
all 4801
all 4802
spec 1221 589 1744
spec 4803 376 4804
spec 4752 272 4805
spec 4711 927 4806
spec 4668 1 4807
= 1589 132
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
= 1668 5
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
= 7 596
imp 4819 89
all 4820
imp 4821 89
imp 4818 4822
spec 636 272 1744
spec 4823 117 4824
mp 4813 4825 1744
mp 4631 4808 4826
imp 2064 1189
imp 4828 89
imp 4829 89
imp 252 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 1282 1690
all 4839
all 4840
imp 4841 1302
imp 4842 89
imp 4843 89
imp 252 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
= 3389 3221
imp 4853 89
all 4854
imp 4855 89
+ 3226 3387
= 17 4857
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
imp 4856 4862
imp 4863 89
imp 4864 89
imp 4638 4865
imp 4866 89
imp 4867 89
imp 252 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4852 4876
spec 3460 117 3461
spec 4877 5 4878
mp 4838 4879 1744
mp 4627 4827 4880
mp 2516 4881 1744
mp 4576 4598 4882
spec 2573 1 1744
mp 2516 4884 1744
mp 445 4883 4885
mp 4525 4572 4886
intro 4887
imp 4852 4147
spec 4889 5 1744
mp 4838 4890 1744
mp 4308 4888 4891
mp 89 1744 4892
intro 4893
gen 4894
mp 4500 4519 4895
intro 4896
dne 4897
mp 89 1744 4898
intro 4899
gen 4900
mp 4479 4498 4901
intro 4902
dne 4903
intro 4904
dne 4905
intro 4906
mp 1320 1744 4907
imp 2075 89
all 4909
spec 4517 17 4518
= 70 272
imp 4912 89
all 4913
imp 4914 89
= 1418 17
imp 4916 89
all 4917
imp 4918 89
imp 917 1422
imp 4919 4920
all 4921
spec 925 5 1744
spec 4922 1 4923
spec 923 132 4924
imp 2488 4358
imp 4926 89
imp 4927 89
imp 252 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
= 1668 272
imp 4937 89
all 4938
imp 4939 89
= 4050 2543
imp 4941 89
all 4942
imp 4943 89
+ 2548 272
= 17 4945
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 4944 4950
imp 4951 89
imp 4952 89
imp 2540 4953
imp 4954 89
imp 4955 89
imp 252 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4852 921
imp 4964 4965
imp 4940 4966
= 2118 589
imp 4968 89
all 4969
imp 4970 89
= 639 2600
imp 4972 89
all 4973
imp 4974 89
+ 2605 132
= 17 4976
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
imp 4975 4981
imp 4982 89
imp 4983 89
imp 2597 4984
imp 4985 89
imp 4986 89
imp 252 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 2485 2140
all 4996
all 4997
imp 4998 2505
imp 4999 89
imp 5000 89
imp 252 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 917
imp 4995 5010
imp 4971 5011
all 5012
= 3176 117
imp 5014 89
all 5015
imp 5016 89
= 174 2124
imp 5018 89
all 5019
imp 5020 89
imp 5021 2663
all 5022
all 5023
* 4712 5
s 5025
= 639 5026
imp 5027 89
all 5028
imp 5029 89
* 1 5026
+ 5031 132
= 17 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5030 5037
imp 5038 89
imp 5039 89
imp 5024 5040
imp 5041 89
imp 5042 89
imp 252 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 4748
imp 5017 5052
all 5053
all 5054
spec 4803 272 4804
spec 5055 117 5056
spec 5013 5 5057
spec 4967 1 5058
mp 4812 5059 1744
mp 4936 5060 1744
mp 2075 5061 1744
mp 917 4925 5062
spec 443 17 1744
spec 4889 1 1744
mp 2075 5065 1744
mp 1370 5064 5066
intro 5067
mp 445 5063 5068
mp 4915 1744 5069
intro 5070
gen 5071
mp 4910 4911 5072
intro 5073
dne 5074
intro 5075
gen 5076
intro 5077
mp 1321 4908 5078
intro 5079
intro 5080
intro 5081
intro 5082
intro 5083
gen 5084
gen 5085
gen 5086
gen 5087
gen 5088
mp 1333 4477 5089
intro 5090
spec 333 1 1744
= 132 198
imp 5093 89
all 5094
spec 203 117 1744
mp 1377 5096 1744
= 153 17
* 153 198
= 5099 225
* 151 198
* 117 198
= 5101 5102
= 151 117
imp 5103 5104
* 1128 198
= 5106 226
= 1128 5
imp 5107 5108
all 5109
spec 234 153 1744
spec 5110 17 5111
spec 5105 1 5112
= 4543 331
* 151 272
= 5115 1
* 132 117
* 5117 5
* 272 132
* 5119 17
= 5120 1
* 1 272
= 1273 5122
spec 66 132 1744
spec 5123 17 5124
subst 5121 151 3826 5125 1744
* 117 132
* 5 5127
= 1 5120
* 5127 5
* 132 272
* 5131 17
= 5132 1
* 5 132
* 117 5134
* 17 272
* 132 5136
= 5137 1
* 3821 132
* 3826 1
* 17 1418
= 5140 5141
* 153 1
* 117 59
= 5143 5144
all 5145
spec 86 5 1744
spec 5146 117 5147
spec 5142 132 5148
* 153 132
= 5115 5122
refl 5150
law 5152
subst 5151 153 3821 3836 5153
= 1 5115
* 132 70
= 4543 5156
* 3075 1
* 272 59
= 5158 5159
all 5160
spec 86 117 1744
spec 5161 5 5162
spec 5157 132 5163
subst 5155 5150 5135 5164 5153
subst 5138 5150 5139 5154 5165
subst 5138 5139 5128 5149 5166
* 117 3036
* 132 3046
= 5169 1418
spec 5123 5 5124
refl 5168
law 5172
subst 5170 3036 5134 5171 5173
* 5131 1
* 132 1273
= 5175 5176
spec 5161 132 5162
spec 5177 5 5178
subst 5133 5168 5135 5174 5179
subst 5133 5135 5128 5167 5180
= 5120 1369
spec 5123 117 5124
refl 5118
law 5184
subst 5182 5117 5127 5183 5185
subst 5121 5130 5128 5181 5186
subst 5129 5118 5128 5187 5185
subst 5116 5139 5128 5149 5154
subst 5116 5128 5118 5188 5189
subst 5116 5118 3826 5126 5190
subst 5114 132 198 1744 5191
mp 5100 5113 5192
mp 5098 1744 5193
intro 5194
gen 5195
mp 5095 5097 5196
intro 5197
dne 5198
mp 914 5092 5199
intro 5200
mp 335 1744 5201
intro 5202
gen 5203
mp 1228 1744 5204
intro 5205
dne 5206
intro 5207
intro 5208
gen 5209
gen 5210
gen 5211
mp 1234 5091 5212
intro 5213
spec 4517 1 4518
= 1418 117
imp 5216 89
all 5217
imp 5218 89
= 4050 1288
imp 5220 89
all 5221
imp 5222 89
+ 1293 272
= 17 5224
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
imp 5223 5229
imp 5230 89
imp 5231 89
imp 4135 5232
imp 5233 89
imp 5234 89
imp 252 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
s 3472
+ 5244 1
= 5245 1288
imp 5246 89
all 5247
imp 5248 89
+ 1293 3472
= 17 5250
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
imp 5249 5255
imp 5256 89
imp 5257 89
imp 4135 5258
imp 5259 89
imp 5260 89
imp 252 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
s 3540
+ 5270 1
= 5271 2491
imp 5272 89
all 5273
imp 5274 89
+ 2496 3540
= 17 5276
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
imp 5275 5281
imp 5282 89
imp 5283 89
imp 4176 5284
imp 5285 89
imp 5286 89
imp 252 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 4187 3138
imp 5295 5296
imp 2537 2140
all 5298
all 5299
= 639 2543
imp 5301 89
all 5302
imp 5303 89
+ 2548 132
= 17 5305
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 5304 5310
imp 5311 89
imp 5312 89
imp 5300 5313
imp 5314 89
imp 5315 89
imp 252 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 5300 2557
imp 5325 89
imp 5326 89
imp 252 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5335 109
imp 5324 5336
all 5337
imp 2666 1072
imp 5339 89
imp 5340 89
imp 252 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 2677 109
imp 5349 5350
all 5351
all 5352
spec 1088 589 1744
spec 5353 132 5354
spec 5338 331 5355
spec 5297 17 5356
imp 588 1690
all 5358
all 5359
= 5271 1995
imp 5361 89
all 5362
imp 5363 89
+ 2000 3540
= 17 5365
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
imp 5364 5370
imp 5371 89
imp 5372 89
imp 5360 5373
imp 5374 89
imp 5375 89
imp 252 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
+ 1595 596
= 174 5385
imp 5386 89
all 5387
imp 5388 89
imp 5389 1690
all 5390
all 5391
* 596 117
s 5393
+ 5394 1
+ 800 272
s 5396
* 5397 5
s 5398
= 5395 5399
imp 5400 89
all 5401
imp 5402 89
* 1 5399
+ 5404 5393
= 17 5405
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
imp 5403 5410
imp 5411 89
imp 5412 89
imp 5392 5413
imp 5414 89
imp 5415 89
imp 252 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 1704 5424
+ 1674 589
= 174 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 2140
all 5431
all 5432
* 767 117
s 5434
+ 5435 1
+ 1239 132
s 5437
* 5438 5
s 5439
= 5436 5440
imp 5441 89
all 5442
imp 5443 89
* 1 5440
+ 5445 5434
= 17 5446
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
imp 5444 5451
imp 5452 89
imp 5453 89
imp 5433 5454
imp 5455 89
imp 5456 89
imp 252 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 3428 5465
all 5466
= 4061 2491
imp 5468 89
all 5469
imp 5470 89
+ 2496 589
= 17 5472
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
imp 5471 5477
imp 5478 89
imp 5479 89
imp 2488 5480
imp 5481 89
imp 5482 89
imp 252 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 760 2663
all 5492
all 5493
imp 5494 854
imp 5495 89
imp 5496 89
imp 252 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
+ 2124 589
= 174 5506
imp 5507 89
all 5508
imp 5509 89
imp 5510 2663
all 5511
all 5512
+ 1595 132
s 5514
* 5515 5
s 5516
= 1130 5517
imp 5518 89
all 5519
imp 5520 89
* 1 5517
+ 5522 1128
= 17 5523
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
imp 5521 5528
imp 5529 89
imp 5530 89
imp 5513 5531
imp 5532 89
imp 5533 89
imp 252 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5505 5542
all 5543
all 5544
imp 2568 5545
imp 760 4769
all 5547
all 5548
imp 5549 854
imp 5550 89
imp 5551 89
imp 252 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 1124 4769
all 5561
all 5562
imp 5563 1148
imp 5564 89
imp 5565 89
imp 252 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
imp 5560 5574
all 5575
all 5576
imp 3428 5577
all 5578
spec 1165 589 1744
spec 5579 272 5580
spec 5546 117 5581
mp 5491 5582 1744
spec 5467 5 5583
spec 5425 1 5584
mp 4493 5585 1744
subst 5384 552 132 1744 5586
mp 5269 5357 5587
mp 5243 5588 1744
= 331 331
= 1418 3036
imp 5591 89
spec 5592 1 1744
mp 5590 5593 3125
intro 5594
subst 1277 331 17 5589 5595
mp 5219 1744 5596
intro 5597
gen 5598
mp 4495 5215 5599
intro 5600
dne 5601
mp 335 1744 5602
intro 5603
gen 5604
mp 136 1744 5605
intro 5606
dne 5607
intro 5608
intro 5609
intro 5610
gen 5611
gen 5612
gen 5613
gen 5614
gen 5615
mp 1222 5214 5616
intro 5617
imp 870 1105
all 5619
all 5620
imp 5621 986
imp 5622 89
imp 5623 89
imp 252 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
+ 767 866
= 174 5633
imp 5634 89
all 5635
imp 5636 89
imp 5637 1105
all 5638
all 5639
+ 589 638
s 5641
* 5642 5
s 5643
= 1130 5644
imp 5645 89
all 5646
imp 5647 89
* 1 5644
+ 5649 1128
= 17 5650
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
imp 5648 5655
imp 5656 89
imp 5657 89
imp 5640 5658
imp 5659 89
imp 5660 89
imp 252 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5632 5669
all 5670
imp 1161 5671
all 5672
+ 596 0
= 174 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 1017
all 5679
all 5680
s 5117
+ 5682 1
+ 272 0
s 5684
* 5685 5
s 5686
= 5683 5687
imp 5688 89
all 5689
imp 5690 89
* 1 5687
+ 5692 5117
= 17 5693
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
imp 5691 5698
imp 5699 89
imp 5700 89
imp 5681 5701
imp 5702 89
imp 5703 89
imp 252 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 2257 5712
all 5713
ind 1161
+ 767 0
= 174 5716
imp 5717 89
all 5718
imp 5719 89
imp 5720 1105
all 5721
all 5722
+ 589 0
s 5724
* 5725 5
s 5726
= 742 5727
imp 5728 89
all 5729
imp 5730 89
* 1 5727
+ 5732 117
= 17 5733
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 5731 5738
imp 5739 89
imp 5740 89
imp 5723 5741
imp 5742 89
imp 5743 89
imp 252 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
= 1 69
= 70 17
mp 2257 2274 1744
subst 2243 1 51 5755 2292
spec 53 5 1744
subst 5754 51 1 5756 5757
refl 59
law 5759
subst 5753 59 5 5758 5760
= 4050 1995
imp 5762 89
all 5763
imp 5764 89
+ 2000 272
= 17 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5765 5771
imp 5772 89
imp 5773 89
imp 2277 5774
imp 5775 89
imp 5776 89
imp 252 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
+ 17 0
= 1 4016
add0 17
law 5788
refl 5786
law 5790
subst 5787 5786 17 5789 5791
subst 5785 17 5786 5792 1744
subst 5752 5 59 5761 5793
intro 5794
gen 5795
mp 5714 5715 5796
= 5 5122
imp 5798 89
imp 1269 5799
imp 5800 89
imp 5801 89
all 5802
imp 1929 1255
all 5804
all 5805
imp 5806 1949
imp 5807 89
imp 5808 89
imp 252 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
= 5 3366
imp 5818 89
imp 2075 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5817 5824
imp 870 1611
all 5826
all 5827
imp 5828 986
imp 5829 89
imp 5830 89
imp 252 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
= 5 3484
imp 5840 89
imp 1704 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5839 5846
all 5847
spec 1058 132 1744
spec 5848 5 5849
spec 5825 1 5850
mp 5632 5851 1744
+ 800 1286
= 174 5853
imp 5854 89
all 5855
imp 5856 89
imp 5857 1255
all 5858
all 5859
+ 596 640
s 5861
* 5862 5
s 5863
= 3775 5864
imp 5865 89
all 5866
imp 5867 89
* 1 5864
+ 5869 3773
= 17 5870
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
imp 5868 5875
imp 5876 89
imp 5877 89
imp 5860 5878
imp 5879 89
imp 5880 89
imp 252 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
+ 1239 2489
= 174 5890
imp 5891 89
all 5892
imp 5893 89
imp 5894 1611
all 5895
all 5896
s 5633
* 5898 5
s 5899
= 742 5900
imp 5901 89
all 5902
imp 5903 89
* 1 5900
+ 5905 117
= 17 5906
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
imp 5904 5911
imp 5912 89
imp 5913 89
imp 5897 5914
imp 5915 89
imp 5916 89
imp 252 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
* 331 272
* 3036 589
= 5927 1
* 117 5122
* 132 927
= 5930 1418
subst 1819 5 5122 1744 1821
refl 5929
law 5933
subst 5931 5122 5 5932 5934
* 1 874
= 1 5930
= 5930 1
* 1048 272
* 5134 1
* 5 1418
= 5940 5941
spec 85 117 3494
spec 5942 272 5943
= 5927 3366
spec 3834 1 3835
refl 5926
law 5947
subst 5945 331 1048 5946 5948
= 1 5927
* 3036 1
* 132 59
= 5951 5952
spec 5161 1 5162
spec 5953 272 5954
subst 5950 5926 5929 5955 5948
subst 5938 5926 5939 5949 5956
subst 5938 5939 5936 5944 5957
subst 5937 5929 5936 5958 5934
subst 5928 5939 5936 5944 5949
subst 5928 5936 5929 5959 5960
subst 5928 5929 153 5935 5961
imp 588 1611
all 5963
all 5964
* 3540 800
s 5966
+ 5967 1
= 5968 1995
imp 5969 89
all 5970
imp 5971 89
+ 2000 5966
= 17 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 5972 5978
imp 5979 89
imp 5980 89
imp 5965 5981
imp 5982 89
imp 5983 89
imp 252 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
s 138
+ 132 173
+ 272 117
s 5995
= 5996 1
+ 17 132
+ 51 5998
+ 272 376
= 1 6000
= 6000 1
+ 51 17
+ 132 6003
+ 272 3973
= 6005 1
+ 51 138
+ 51 5995
= 6008 309
+ 1 272
= 1334 6010
spec 15 132 1744
spec 6011 17 6012
refl 6007
law 6014
subst 6009 138 5998 6013 6015
+ 272 309
+ 51 1334
= 6017 6018
+ 589 8
+ 5 1589
= 6020 6021
all 6022
spec 34 132 1744
spec 6023 51 6024
spec 6019 17 6025
subst 6006 6007 5999 6016 6026
= 6000 1334
= 376 1
+ 17 51
+ 1 117
= 118 6031
spec 15 17 1744
spec 6032 51 6033
= 1 4008
= 4008 1
s 5786
= 4017 198
refl 6037
law 6039
subst 6038 5786 17 5789 6040
addS 17 0
law 6042
subst 6036 6037 173 6041 6043
refl 6030
law 6045
subst 6035 6030 173 6044 6046
subst 6029 6030 6003 6034 6047
refl 5994
law 6049
subst 6028 173 6003 6048 6050
subst 6002 6004 5999 6027 6051
subst 6001 5994 5999 6052 6050
+ 5998 51
+ 117 272
+ 6055 51
= 6056 1
+ 17 3975
+ 117 309
+ 51 118
= 6059 6060
+ 132 8
+ 5 133
= 6062 6063
all 6064
spec 34 17 1744
spec 6065 51 6066
spec 6061 132 6067
+ 17 4013
+ 272 51
+ 117 6070
= 6071 118
spec 6011 51 6012
refl 6069
law 6074
subst 6072 4013 3975 6073 6075
+ 6055 1
+ 117 1334
= 6077 6078
+ 132 5
+ 6080 1
= 6081 6062
all 6082
spec 23 17 1744
spec 6083 132 6084
spec 6079 51 6085
subst 6057 6069 6058 6076 6086
subst 6057 6058 5999 6068 6087
s 5998
= 1 6056
+ 5998 0
s 6091
+ 6055 0
s 6093
= 6094 198
add0 5998
law 6096
refl 6092
law 6098
subst 6095 6091 5998 6097 6099
addS 5998 0
law 6101
subst 6057 6092 6089 6100 6102
refl 6054
law 6104
subst 6090 6054 6089 6103 6105
= 5996 198
refl 5993
law 6108
subst 6107 138 5998 6013 6109
subst 5997 6089 6054 6106 6110
subst 5997 6054 5999 6088 6111
subst 5997 5999 5994 6053 6112
+ 800 596
= 174 6114
imp 6115 89
all 6116
imp 6117 89
imp 6118 1255
all 6119
all 6120
+ 596 272
s 6122
* 6123 5
s 6124
= 5245 6125
imp 6126 89
all 6127
imp 6128 89
* 1 6125
+ 6130 3472
= 17 6131
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 6129 6136
imp 6137 89
imp 6138 89
imp 6121 6139
imp 6140 89
imp 6141 89
imp 252 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
+ 1239 767
= 174 6151
imp 6152 89
all 6153
imp 6154 89
imp 6155 1611
all 6156
all 6157
s 1120
* 6159 5
s 6160
= 742 6161
imp 6162 89
all 6163
imp 6164 89
* 1 6161
+ 6166 117
= 17 6167
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
imp 6165 6172
imp 6173 89
imp 6174 89
imp 6158 6175
imp 6176 89
imp 6177 89
imp 252 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
s 6151
= 174 6187
imp 6188 89
all 6189
imp 6190 89
imp 6191 1611
all 6192
all 6193
s 6159
* 6195 5
s 6196
= 3341 6197
imp 6198 89
all 6199
imp 6200 89
* 1 6197
+ 6202 3339
= 17 6203
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
imp 6201 6208
imp 6209 89
imp 6210 89
imp 6194 6211
imp 6212 89
imp 6213 89
imp 252 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 6186 6222
imp 870 1690
all 6224
all 6225
= 3389 879
imp 6227 89
all 6228
imp 6229 89
+ 884 3387
= 17 6231
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 6230 6236
imp 6237 89
imp 6238 89
imp 6226 6239
imp 6240 89
imp 6241 89
imp 252 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 4514 6250
all 6251
spec 907 272 1744
spec 6252 138 6253
spec 6223 331 6254
= 5395 6161
imp 6256 89
all 6257
imp 6258 89
+ 6166 5393
= 17 6260
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
imp 6259 6265
imp 6266 89
imp 6267 89
imp 6158 6268
imp 6269 89
imp 6270 89
imp 252 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 2075 6279
spec 6280 1 1744
mp 1269 6281 1744
mp 6150 6255 6282
subst 5992 5993 5994 6113 6283
subst 5925 5926 153 5962 6284
intro 6285
mp 5798 1744 1744
intro 6287
intro 6288
mp 5800 1744 6289
intro 6290
dne 6291
mp 5798 6286 6292
intro 6293
mp 1269 1744 1744
intro 6295
intro 6296
mp 5800 1744 6297
intro 6298
dne 6299
mp 1269 6294 6300
intro 6301
mp 5801 6302 1744
mp 5889 1744 6303
intro 6304
gen 6305
mp 5803 5852 6306
intro 6307
dne 6308
intro 6309
gen 6310
intro 6311
gen 6312
mp 5673 5797 6313
intro 6314
gen 6315
gen 6316
gen 6317
mp 1166 5618 6318
intro 6319
imp 1929 1017
all 6321
all 6322
imp 6323 1979
imp 6324 89
imp 6325 89
imp 252 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6323 1949
imp 6335 89
imp 6336 89
imp 252 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 109
imp 6334 6346
all 6347
all 6348
imp 1087 6349
all 6350
= 639 239
imp 6352 89
all 6353
imp 6354 89
+ 244 132
= 17 6356
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
imp 6355 6361
imp 6362 89
imp 6363 89
imp 2908 6364
imp 6365 89
imp 6366 89
imp 252 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 2908 958
imp 6376 89
imp 6377 89
imp 252 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 109
imp 6375 6387
all 6388
all 6389
ind 1087
imp 2257 970
spec 972 17 1744
spec 6392 1 6393
mp 6386 6394 1744
subst 2243 1 51 6395 2292
spec 6392 5 6393
mp 6375 6397 1744
subst 2432 51 1 6396 6398
intro 6399
intro 6400
gen 6401
gen 6402
mp 6390 6391 6403
= 17 3833
imp 6405 89
imp 1586 6406
imp 6407 89
imp 6408 89
all 6409
imp 3270 1105
all 6411
all 6412
imp 6413 3290
imp 6414 89
imp 6415 89
imp 252 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 1313 5799
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6424 6429
imp 870 1255
all 6431
all 6432
imp 6433 986
imp 6434 89
imp 6435 89
imp 252 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 1625 5819
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6444 6449
all 6450
spec 1058 117 1744
spec 6451 17 6452
spec 6430 5 6453
mp 6334 6454 1744
= 17 5122
imp 6456 89
imp 1313 6457
imp 6458 89
imp 6459 89
all 6460
= 639 3276
imp 6462 89
all 6463
imp 6464 89
+ 3281 132
= 17 6466
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
imp 6465 6471
imp 6472 89
imp 6473 89
imp 6413 6474
imp 6475 89
imp 6476 89
imp 252 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 3215 1255
all 6486
all 6487
imp 6488 3235
imp 6489 89
imp 6490 89
imp 252 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 2516 5819
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6499 6504
spec 5848 117 5849
spec 6505 5 6506
mp 6485 6507 1744
= 117 17
= 132 1
* 17 589
= 6511 1
mp 6456 1744 1744
intro 6513
intro 6514
mp 6458 1744 6515
intro 6516
dne 6517
subst 1758 17 5122 6518 2235
= 6511 3366
imp 1285 4332
imp 6521 89
imp 6522 89
imp 252 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
= 4050 2491
imp 6532 89
all 6533
imp 6534 89
+ 2496 272
= 17 6536
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
imp 6535 6541
imp 6542 89
imp 6543 89
imp 2488 6544
imp 6545 89
imp 6546 89
imp 252 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 2516 2432
imp 6555 6556
imp 2540 5313
imp 6558 89
imp 6559 89
imp 252 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 2568 109
imp 6568 6569
all 6570
spec 6571 5 1744
spec 6557 1 6572
= 117 273
imp 6574 89
imp 6531 6575
mp 6531 1744 1744
intro 6577
intro 6578
mp 6576 1744 6579
intro 6580
dne 6581
mp 6531 6573 6582
mp 1313 1744 1744
intro 6584
intro 6585
mp 6458 1744 6586
intro 6587
dne 6588
mp 1313 6583 6589
refl 273
law 6591
subst 6520 5 1 6590 6592
subst 6512 5122 17 6519 6593
mp 6574 1744 1744
intro 6595
intro 6596
mp 6576 1744 6597
intro 6598
dne 6599
subst 6510 273 17 6594 6600
mp 6509 1744 6601
intro 6602
gen 6603
mp 6461 6508 6604
intro 6605
dne 6606
mp 37 1744 6607
intro 6608
gen 6609
mp 6410 6455 6610
intro 6611
dne 6612
intro 6613
intro 6614
gen 6615
gen 6616
intro 6617
gen 6618
mp 6351 6404 6619
gen 6620
mp 1089 6320 6621
intro 6622
imp 6410 89
= 117 5122
imp 6625 89
imp 1313 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
* 640 17
s 6632
= 7 6633
imp 6634 89
all 6635
imp 6636 89
* 1 6633
+ 6638 5
= 117 6639
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
imp 6637 6644
imp 6645 89
imp 6646 89
all 6647
= 272 264
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
imp 262 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
all 6658
spec 413 5 1744
spec 6659 1 6660
spec 411 117 6661
= 132 3366
imp 6663 89
imp 2516 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
spec 6667 1 1744
= 132 245
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
imp 243 6675
imp 6676 89
= 589 264
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 262 6682
imp 6683 89
= 589 1097
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 1096 6689
imp 6690 89
imp 6684 6691
imp 1170 6692
all 6693
all 6694
= 174 1175
imp 6696 89
all 6697
imp 6698 89
+ 1180 17
= 132 6700
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
imp 6699 6705
imp 6706 89
imp 6707 89
imp 6695 6708
imp 6709 89
imp 6710 89
imp 6677 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
spec 1311 17 1744
= 237 2981
imp 6718 89
all 6719
imp 6720 89
* 1 2981
+ 6722 51
= 117 6723
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
imp 6721 6728
imp 6729 89
* 276 132
s 6731
= 1004 6732
imp 6733 89
all 6734
imp 6735 89
* 1 6732
+ 6737 1002
= 272 6738
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 6736 6743
imp 6744 89
imp 824 6745
imp 1001 6746
all 6747
all 6748
imp 6749 6647
imp 6750 89
imp 6751 89
imp 6730 6752
imp 6753 89
spec 6714 5 1744
mp 6730 1744 1744
= 742 2489
imp 6757 89
all 6758
imp 6759 89
= 7 461
imp 6761 89
all 6762
imp 6763 89
* 1 461
+ 6765 5
= 589 6766
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
imp 6764 6771
imp 6772 89
s 376
* 6774 272
s 6775
= 1092 6776
imp 6777 89
all 6778
imp 6779 89
* 1 6776
+ 6781 1090
= 589 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6780 6787
imp 6788 89
imp 6773 6789
imp 6760 6790
* 276 589
s 6792
= 1242 6793
imp 6794 89
all 6795
imp 6796 89
* 1 6793
+ 6798 1240
= 596 6799
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 6797 6804
imp 6805 89
imp 605 6806
imp 3215 6807
all 6808
spec 6809 5 1744
spec 6791 1 6810
= 1668 1286
imp 6812 89
all 6813
imp 6814 89
= 742 767
imp 6816 89
all 6817
imp 6818 89
= 2118 5
imp 6820 89
all 6821
imp 6822 89
imp 6823 2836
imp 6819 6824
= 639 17
imp 6826 89
all 6827
imp 6828 89
= 639 5
imp 6830 89
all 6831
imp 6832 89
imp 113 6833
imp 6829 6834
all 6835
spec 130 6 1744
spec 6836 589 6837
spec 6825 866 6838
mp 1001 6839 1744
spec 107 589 1744
mp 6815 6840 6841
mp 1929 6811 6842
mp 824 6843 1744
intro 6844
intro 6845
gen 6846
gen 6847
mp 6749 1744 6848
mp 6646 6849 1744
intro 6850
mp 6751 6756 6851
intro 6852
mp 6754 6755 6853
intro 6854
mp 6716 6717 6855
intro 6856
mp 1313 1744 6857
* 1933 17
s 6859
= 929 6860
imp 6861 89
all 6862
imp 6863 89
* 1 6860
+ 6865 927
= 117 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6864 6871
imp 6872 89
= 639 6860
imp 6874 89
all 6875
imp 6876 89
+ 6865 132
= 117 6878
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
imp 6877 6883
imp 6884 89
* 3274 117
s 6886
= 4050 6887
imp 6888 89
all 6889
imp 6890 89
* 1 6887
+ 6892 272
= 132 6893
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 6891 6898
imp 6899 89
= 7 6887
imp 6901 89
all 6902
imp 6903 89
+ 6892 5
= 132 6905
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
imp 6904 6910
imp 6911 89
imp 6912 6510
imp 6900 6913
* 3219 132
s 6915
= 174 6916
imp 6917 89
all 6918
imp 6919 89
* 1 6916
+ 6921 17
= 272 6922
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
imp 6920 6927
imp 6928 89
= 7 6916
imp 6930 89
all 6931
imp 6932 89
+ 6921 5
= 272 6934
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
imp 6933 6939
imp 6940 89
imp 6941 109
imp 6929 6942
all 6943
= 174 461
imp 6945 89
all 6946
imp 6947 89
+ 6765 17
= 589 6949
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
imp 6948 6954
imp 6955 89
imp 6773 109
imp 6956 6957
all 6958
all 6959
= 596 539
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
imp 537 6965
imp 6966 89
= 596 694
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
imp 693 6972
imp 6973 89
imp 6974 109
imp 6967 6975
all 6976
all 6977
all 6978
spec 707 17 1744
spec 6979 5 6980
spec 6960 638 6981
spec 6944 117 6982
spec 6914 5122 6983
mp 6885 6984 1744
= 4050 640
imp 6986 89
all 6987
imp 6988 89
= 4061 866
imp 6990 89
all 6991
imp 6992 89
* 866 117
s 6994
= 7 6995
imp 6996 89
all 6997
imp 6998 89
* 1 6995
+ 7000 5
= 132 7001
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 6999 7006
imp 7007 89
= 837 6887
imp 7009 89
all 7010
imp 7011 89
+ 6892 835
= 132 7013
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
imp 7012 7018
imp 7019 89
imp 7008 7020
imp 6993 7021
imp 1929 6746
all 7023
spec 7024 132 1744
spec 7022 1 7025
spec 97 638 1744
mp 6989 7026 7027
mp 6646 7028 1744
mp 6873 6985 7029
mp 6625 6858 7030
intro 7031
mp 6628 6670 7032
intro 7033
mp 6669 1744 7034
intro 7035
gen 7036
mp 6648 6662 7037
intro 7038
dne 7039
intro 7040
mp 985 1744 1744
intro 7042
intro 7043
mp 987 1744 7044
intro 7045
dne 7046
mp 985 7041 7047
intro 7048
mp 873 1744 1744
intro 7050
intro 7051
mp 987 1744 7052
intro 7053
dne 7054
mp 873 7049 7055
intro 7056
mp 988 1744 1744
intro 7058
intro 7059
mp 990 1744 7060
intro 7061
dne 7062
mp 988 7057 7063
intro 7064
mp 252 1744 1744
intro 7066
intro 7067
mp 990 1744 7068
intro 7069
dne 7070
mp 252 7065 7071
intro 7072
mp 991 7073 1744
mp 6631 1744 7074
intro 7075
gen 7076
mp 993 1744 7077
intro 7078
dne 7079
mp 6624 1744 7080
intro 7081
gen 7082
mp 996 1744 7083
intro 7084
dne 7085
intro 7086
gen 7087
gen 7088
gen 7089
mp 1059 6623 7090
intro 7091
= 5 51
= 639 2981
imp 7094 89
all 7095
imp 7096 89
+ 6722 132
= 117 7098
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
imp 7097 7103
imp 7104 89
= 7 2981
imp 7106 89
all 7107
imp 7108 89
+ 6722 5
= 117 7110
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
imp 7109 7115
imp 7116 89
= 117 1
imp 7117 7118
imp 7105 7119
= 174 3059
imp 7121 89
all 7122
imp 7123 89
* 1 3059
+ 7125 17
= 132 7126
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 7124 7131
imp 7132 89
= 7 3059
imp 7134 89
all 7135
imp 7136 89
+ 7125 5
= 132 7138
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 7137 7143
imp 7144 89
imp 7145 109
imp 7133 7146
all 7147
= 589 539
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
imp 537 7153
imp 7154 89
= 589 694
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
imp 693 7160
imp 7161 89
imp 7162 109
imp 7155 7163
all 7164
all 7165
all 7166
spec 707 5 1744
spec 7167 1 7168
spec 705 0 7169
spec 7148 17 7170
spec 7120 51 7171
mp 957 7172 1744
mp 252 7173 1744
intro 7174
mp 957 1744 1744
intro 7176
intro 7177
mp 959 1744 7178
intro 7179
dne 7180
mp 957 7175 7181
intro 7182
mp 945 1744 1744
intro 7184
intro 7185
mp 959 1744 7186
intro 7187
dne 7188
mp 945 7183 7189
intro 7190
mp 960 1744 1744
intro 7192
intro 7193
mp 962 1744 7194
intro 7195
dne 7196
mp 960 7191 7197
intro 7198
mp 962 1744 7068
intro 7200
dne 7201
mp 252 7199 7202
intro 7203
mp 963 7204 1744
mp 1558 1744 7205
intro 7206
gen 7207
mp 965 1744 7208
intro 7209
dne 7210
mp 7093 1744 7211
intro 7212
gen 7213
mp 968 1744 7214
intro 7215
dne 7216
intro 7217
gen 7218
gen 7219
mp 973 7092 7220
intro 7221
= 1273 117
imp 7223 89
all 7224
imp 7225 89
= 5952 17
spec 7224 59 1744
* 272 69
= 7229 1
* 3046 5
= 7231 1
= 7231 64
refl 5951
law 7234
subst 7233 3036 117 1744 7235
subst 7232 331 17 1744 7236
= 1 7231
* 3046 1
* 272 70
= 7239 7240
* 3083 1
* 589 59
= 7242 7243
all 7244
spec 86 132 1744
spec 7245 5 7246
spec 7241 1 7247
subst 7238 5951 5952 7248 7235
subst 7230 5951 17 7237 7249
mp 7227 7228 7250
intro 7251
mp 7226 1744 7252
intro 7253
gen 7254
mp 334 1744 7255
intro 7256
dne 7257
mp 4919 1744 7258
intro 7259
gen 7260
mp 334 1744 7261
intro 7262
dne 7263
intro 7264
intro 7265
gen 7266
gen 7267
gen 7268
mp 926 7222 7269
intro 7270
imp 997 89
all 7272
imp 7273 89
imp 911 7274
all 7275
imp 969 89
all 7277
imp 7278 89
ind 911
spec 7277 51 1744
spec 307 1 1744
mp 307 7281 7282
intro 7283
mp 7279 7280 7284
imp 6345 89
all 7286
imp 7287 89
spec 7286 1369 1744
* 117 589
s 7290
+ 7291 1
= 7292 1935
imp 7293 89
all 7294
imp 7295 89
+ 1940 7290
= 17 7297
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
imp 7296 7302
imp 7303 89
imp 7304 89
imp 6323 7305
imp 7306 89
imp 7307 89
imp 252 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
imp 1047 7316
* 117 596
s 7318
+ 7319 1
= 7320 879
imp 7321 89
all 7322
imp 7323 89
+ 884 7318
= 17 7325
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 7324 7330
imp 7331 89
imp 7332 89
imp 5621 7333
imp 7334 89
imp 7335 89
imp 252 7336
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 1119 7344
all 7345
spec 907 17 1744
spec 7346 5 7347
spec 7317 1 7348
mp 865 7349 1744
mp 904 7289 7350
intro 7351
mp 7288 1744 7352
intro 7353
gen 7354
mp 910 1744 7355
intro 7356
dne 7357
intro 7358
gen 7359
mp 7276 7285 7360
gen 7361
mp 913 7271 7362
intro 7363
* 132 589
s 7365
+ 7366 1
= 7367 1935
imp 7368 89
all 7369
imp 7370 89
+ 1940 7365
= 17 7372
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
imp 7371 7377
imp 7378 89
imp 7379 89
imp 6323 7380
imp 7381 89
imp 7382 89
imp 252 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
* 272 596
s 7392
+ 7393 1
= 7394 3276
imp 7395 89
all 7396
imp 7397 89
+ 3281 7392
= 17 7399
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 7398 7404
imp 7405 89
imp 7406 89
imp 6413 7407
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
= 7 458
imp 7419 89
all 7420
imp 7421 89
* 1 458
+ 7423 5
= 589 7424
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
imp 7422 7429
imp 7430 89
imp 7431 271
imp 3270 7432
all 7433
all 7434
imp 7435 89
imp 7406 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
all 7442
imp 605 271
imp 3215 7444
all 7445
all 7446
imp 7447 89
imp 3234 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
= 800 769
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 766 7461
imp 7462 89
imp 7463 271
imp 760 7464
all 7465
all 7466
imp 7467 89
imp 756 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
all 7476
all 7477
spec 792 5 1744
spec 7478 1 7479
spec 790 376 7480
spec 7456 3826 7481
* 589 767
s 7483
+ 7484 1
= 7485 3221
imp 7486 89
all 7487
imp 7488 89
+ 3226 7483
= 17 7490
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 7489 7495
imp 7496 89
imp 7497 89
imp 6488 7498
imp 7499 89
imp 7500 89
imp 252 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 4676 1611
all 7510
all 7511
* 596 800
s 7513
+ 7514 1
= 7515 4682
imp 7516 89
all 7517
imp 7518 89
+ 4687 7513
= 17 7520
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
imp 7519 7525
imp 7526 89
imp 7527 89
imp 7512 7528
imp 7529 89
imp 7530 89
imp 252 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
= 117 245
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
imp 243 7544
imp 7545 89
= 272 1247
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
imp 1246 7551
imp 7552 89
imp 6655 7553
imp 3215 7554
all 7555
all 7556
= 117 7490
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
imp 7489 7562
imp 7563 89
imp 7564 89
imp 7557 7565
imp 7566 89
imp 7567 89
imp 7546 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
spec 7537 5 1744
spec 7571 1 1744
= 237 3059
imp 7576 89
all 7577
imp 7578 89
+ 7125 51
= 132 7580
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
imp 7579 7585
imp 7586 89
= 309 866
imp 7588 89
all 7589
imp 7590 89
= 309 1286
imp 7592 89
all 7593
imp 7594 89
* 51 132
s 7596
= 7 7597
imp 7598 89
all 7599
imp 7600 89
* 1 7597
+ 7602 5
= 272 7603
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
imp 7601 7608
imp 7609 89
imp 7610 7117
imp 7595 7611
spec 7434 0 1744
spec 7612 51 7613
spec 313 272 1744
mp 7591 7614 7615
mp 7587 7616 1744
mp 252 1744 7617
= 5 596
imp 7619 89
* 276 272
s 7621
= 1092 7622
imp 7623 89
all 7624
imp 7625 89
* 1 7622
+ 7627 1090
= 589 7628
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
imp 7626 7633
imp 7634 89
+ 276 1
= 7636 2489
imp 7637 89
all 7638
imp 7639 89
+ 6774 1
= 7641 2541
imp 7642 89
all 7643
imp 7644 89
* 6774 589
s 7646
= 7 7647
imp 7648 89
all 7649
imp 7650 89
* 1 7647
+ 7652 5
= 596 7653
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
imp 7651 7658
imp 7659 89
* 6774 132
s 7661
= 7 7662
imp 7663 89
all 7664
imp 7665 89
* 1 7662
+ 7667 5
= 272 7668
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
imp 7666 7673
imp 7674 89
imp 7660 7675
imp 7645 7676
* 1 767
imp 776 7431
imp 4676 7679
all 7680
spec 7681 6 1744
spec 7677 7678 7682
= 7641 6
imp 7684 89
all 7685
imp 7686 89
imp 2836 7687
spec 180 6 1744
spec 7688 596 7689
mp 1170 7690 1744
mp 7640 7683 7691
= 742 800
imp 7693 89
all 7694
imp 7695 89
* 376 589
s 7697
= 7 7698
imp 7699 89
all 7700
imp 7701 89
* 1 7698
+ 7703 5
= 596 7704
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
imp 7702 7709
imp 7710 89
= 1242 7647
imp 7712 89
all 7713
imp 7714 89
+ 7652 1240
= 596 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7715 7721
imp 7722 89
imp 7711 7723
imp 7696 7724
* 276 596
s 7726
= 1598 7727
imp 7728 89
all 7729
imp 7730 89
* 1 7727
+ 7732 1596
= 767 7733
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
imp 7731 7738
imp 7739 89
imp 776 7740
imp 2485 7741
all 7742
spec 7743 5 1744
spec 7725 1 7744
mp 1170 7745 1744
all 7681
imp 4716 810
all 7748
all 7749
= 742 2541
imp 7751 89
all 7752
imp 7753 89
imp 701 7711
imp 7754 7755
imp 7750 7756
s 1674
= 174 7758
imp 7759 89
all 7760
imp 7761 89
* 173 800
s 7763
= 7 7764
imp 7765 89
all 7766
imp 7767 89
* 1 7764
+ 7769 5
= 1239 7770
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 7768 7775
imp 7776 89
imp 7777 776
imp 7762 7778
all 7779
all 7780
imp 7431 776
imp 4676 7782
imp 7781 7783
all 7784
* 173 1239
s 7786
= 7 7787
imp 7788 89
all 7789
imp 7790 89
* 1 7787
+ 7792 5
= 1595 7793
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
imp 7791 7798
imp 7799 89
imp 7800 809
imp 588 7801
all 7802
all 7803
imp 605 809
imp 817 7805
imp 7804 7806
all 7807
all 7808
* 173 1595
s 7810
= 7 7811
imp 7812 89
all 7813
imp 7814 89
* 1 7811
+ 7816 5
= 1674 7817
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 7815 7822
imp 7823 89
= 1239 598
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
imp 595 7829
imp 7830 89
imp 7824 7831
imp 588 7832
all 7833
all 7834
= 767 720
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
imp 718 7840
imp 7841 89
imp 7842 7777
imp 817 7843
imp 7835 7844
all 7845
all 7846
all 7847
* 173 1674
s 7849
= 7 7850
imp 7851 89
all 7852
imp 7853 89
* 1 7850
+ 7855 5
= 2124 7856
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
imp 7854 7861
imp 7862 89
imp 7863 605
imp 588 7864
all 7865
all 7866
imp 824 7800
imp 817 7868
imp 7867 7869
all 7870
all 7871
all 7872
all 7873
= 2647 802
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 799 7879
imp 7880 89
imp 7881 605
imp 588 7882
all 7883
all 7884
= 1674 598
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 595 7890
imp 7891 89
imp 824 7892
imp 817 7893
imp 7885 7894
all 7895
all 7896
all 7897
all 7898
all 7899
spec 833 272 1744
spec 7900 132 7901
spec 7874 117 7902
spec 7848 17 7903
spec 7809 1286 7904
spec 7785 5 7905
spec 7757 1 7906
mp 7747 7907 1744
mp 3270 7908 1744
mp 271 7909 1744
mp 7431 7746 7910
mp 7635 7692 7911
intro 7912
= 25 767
imp 7914 89
all 7915
imp 7916 89
imp 2432 89
imp 7918 2836
imp 126 7919
spec 215 5 1744
spec 7920 596 7921
spec 3729 596 3730
mp 3270 7923 1744
mp 7917 7922 7924
mp 7620 7925 1744
mp 1170 7913 7926
mp 1104 1744 7927
intro 7928
* 17 1239
s 7930
+ 7931 1
s 6
* 7933 132
s 7934
= 7932 7935
imp 7936 89
all 7937
imp 7938 89
* 1 7935
+ 7940 7930
= 272 7941
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 7939 7946
imp 7947 89
subst 1819 5 596 1744 1821
* 4720 132
s 7950
= 1242 7951
imp 7952 89
all 7953
imp 7954 89
* 1 7951
+ 7956 1240
= 272 7957
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 7955 7962
imp 7963 89
* 2489 117
s 7965
= 7 7966
imp 7967 89
all 7968
imp 7969 89
* 1 7966
+ 7971 5
= 132 7972
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
imp 7970 7977
imp 7978 89
= 4075 7966
imp 7980 89
all 7981
imp 7982 89
+ 7971 596
= 132 7984
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
imp 7983 7989
imp 7990 89
+ 2489 1
* 2541 132
s 7993
= 7992 7994
imp 7995 89
all 7996
imp 7997 89
* 1 7994
+ 7999 767
= 272 8000
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
imp 7998 8005
imp 8006 89
= 7 7994
imp 8008 89
all 8009
imp 8010 89
+ 7999 5
= 272 8012
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
imp 8011 8017
imp 8018 89
= 596 1
imp 8019 8020
imp 8007 8021
* 2598 272
s 8023
= 174 8024
imp 8025 89
all 8026
imp 8027 89
* 1 8024
+ 8029 17
= 589 8030
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
imp 8028 8035
imp 8036 89
= 7 8024
imp 8038 89
all 8039
imp 8040 89
+ 8029 5
= 589 8042
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
imp 8041 8047
imp 8048 89
imp 8049 109
imp 8037 8050
all 8051
= 174 7698
imp 8053 89
all 8054
imp 8055 89
+ 7703 17
= 596 8057
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
imp 8056 8062
imp 8063 89
imp 7711 109
imp 8064 8065
all 8066
all 8067
= 767 539
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 537 8073
imp 8074 89
= 767 694
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
imp 693 8080
imp 8081 89
imp 8082 109
imp 8075 8083
all 8084
all 8085
all 8086
spec 707 117 1744
spec 8087 17 8088
spec 8068 596 8089
spec 8052 589 8090
spec 8022 1 8091
* 2489 272
s 8093
= 4075 8094
imp 8095 89
all 8096
imp 8097 89
* 1 8094
+ 8099 596
= 589 8100
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
imp 8098 8105
imp 8106 89
= 7992 2489
imp 8108 89
all 8109
imp 8110 89
+ 2541 1
= 8112 2541
imp 8113 89
all 8114
imp 8115 89
* 2541 589
s 8117
= 7 8118
imp 8119 89
all 8120
imp 8121 89
* 1 8118
+ 8123 5
= 596 8124
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 8122 8129
imp 8130 89
imp 8131 8019
imp 8116 8132
spec 7681 596 1744
spec 8133 589 8134
spec 97 1286 1744
mp 8111 8135 8136
mp 8107 8137 1744
mp 7991 8092 8138
= 174 502
imp 8140 89
all 8141
imp 8142 89
* 1 502
+ 8144 17
= 272 8145
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
imp 8143 8150
imp 8151 89
subst 8152 5 596 1744 1744
mp 7979 8139 8153
subst 7964 589 1 8154 1744
subst 7948 596 5 7949 8155
mp 1104 1744 8156
intro 8157
mp 7620 7929 8158
intro 8159
dne 8160
intro 8161
intro 8162
gen 8163
gen 8164
mp 6413 1744 8165
mp 7406 8166 1744
intro 8167
mp 7409 7618 8168
intro 8169
mp 7412 7575 8170
intro 8171
mp 7573 7574 8172
intro 8173
intro 8174
mp 7435 1744 1744
intro 8176
intro 8177
mp 7437 1744 8178
intro 8179
dne 8180
mp 7435 8175 8181
intro 8182
mp 7406 1744 1744
intro 8184
intro 8185
mp 7437 1744 8186
intro 8187
dne 8188
mp 7406 8183 8189
intro 8190
mp 7438 8191 1744
mp 7539 1744 8192
intro 8193
gen 8194
mp 7440 1744 8195
intro 8196
dne 8197
mp 7509 1744 8198
intro 8199
gen 8200
mp 7443 7482 8201
intro 8202
dne 8203
intro 8204
mp 756 1744 1744
intro 8206
intro 8207
mp 855 1744 8208
intro 8209
dne 8210
mp 756 8205 8211
intro 8212
mp 853 1744 1744
intro 8214
intro 8215
mp 855 1744 8216
intro 8217
dne 8218
mp 853 8213 8219
intro 8220
mp 856 1744 1744
intro 8222
intro 8223
mp 858 1744 8224
intro 8225
dne 8226
mp 856 8221 8227
intro 8228
mp 858 1744 7068
intro 8230
dne 8231
mp 252 8229 8232
intro 8233
mp 859 8234 1744
mp 7418 1744 8235
intro 8236
gen 8237
mp 861 1744 8238
intro 8239
dne 8240
mp 7391 1744 8241
intro 8242
gen 8243
mp 864 1744 8244
intro 8245
dne 8246
intro 8247
gen 8248
gen 8249
gen 8250
mp 908 7364 8251
intro 8252
* 376 596
s 8254
= 7 8255
imp 8256 89
all 8257
imp 8258 89
* 1 8255
+ 8260 5
= 767 8261
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
imp 8259 8266
imp 8267 89
imp 8268 89
all 8269
imp 809 89
all 8271
imp 8272 89
= 1239 264
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
imp 262 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
all 8283
spec 413 589 1744
spec 8284 272 8285
spec 8273 5 8286
= 174 8255
imp 8288 89
all 8289
imp 8290 89
+ 8260 17
= 767 8292
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
imp 8291 8297
imp 8298 89
* 638 767
s 8300
= 7 8301
imp 8302 89
all 8303
imp 8304 89
* 1 8301
+ 8306 5
= 800 8307
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
imp 8305 8312
imp 8313 89
* 638 589
s 8315
= 174 8316
imp 8317 89
all 8318
imp 8319 89
* 1 8316
+ 8321 17
= 596 8322
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
imp 8320 8327
imp 8328 89
= 7 8316
imp 8330 89
all 8331
imp 8332 89
+ 8321 5
= 596 8334
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
imp 8333 8339
imp 8340 89
imp 8341 109
imp 8329 8342
* 640 596
s 8344
= 174 8345
imp 8346 89
all 8347
imp 8348 89
* 1 8345
+ 8350 17
= 767 8351
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
imp 8349 8356
imp 8357 89
= 7 8345
imp 8359 89
all 8360
imp 8361 89
+ 8350 5
= 767 8363
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
imp 8362 8368
imp 8369 89
imp 8370 109
imp 8358 8371
all 8372
* 376 767
s 8374
= 174 8375
imp 8376 89
all 8377
imp 8378 89
* 1 8375
+ 8380 17
= 800 8381
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
imp 8379 8386
imp 8387 89
= 7 8375
imp 8389 89
all 8390
imp 8391 89
+ 8380 5
= 800 8393
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
imp 8392 8398
imp 8399 89
imp 8400 109
imp 8388 8401
all 8402
all 8403
= 1239 539
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
imp 537 8409
imp 8410 89
= 1239 694
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
imp 693 8416
imp 8417 89
imp 8418 109
imp 8411 8419
all 8420
all 8421
all 8422
spec 707 272 1744
spec 8423 132 8424
spec 8404 17 8425
spec 8373 1 8426
spec 8343 5 8427
= 742 132
imp 8429 89
all 8430
imp 8431 89
= 639 272
imp 8433 89
all 8434
imp 8435 89
imp 8314 8341
imp 8436 8437
imp 760 7778
all 8439
spec 8440 17 1744
spec 8438 1 8441
mp 8432 8442 1744
mp 8268 8443 1744
mp 6773 8428 8444
mp 6956 8445 1744
subst 8314 1 5 8446 1744
mp 8299 1744 8447
intro 8448
gen 8449
mp 8270 8287 8450
intro 8451
dne 8452
intro 8453
intro 8454
intro 8455
gen 8456
gen 8457
gen 8458
gen 8459
gen 8460
gen 8461
gen 8462
mp 834 8253 8463
intro 8464
imp 441 361
imp 322 8466
all 8467
+ 272 17
+ 8469 1
= 8470 5
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
imp 8468 8475
imp 8476 89
imp 8477 89
imp 322 8478
imp 8479 89
imp 8480 89
all 8481
+ 589 117
+ 8483 1
= 8484 5
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
imp 364 8489
imp 8490 89
imp 8491 89
imp 322 8492
imp 8493 89
imp 8494 89
all 8495
imp 8496 89
spec 374 118 1744
spec 8497 5 8498
imp 809 271
imp 1001 8500
all 8501
all 8502
imp 8503 89
imp 1071 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
all 8510
imp 8511 89
imp 776 727
imp 760 8513
all 8514
all 8515
imp 8516 89
all 8517
= 8 272
imp 8519 89
all 8520
imp 8521 89
imp 8522 361
imp 322 8523
all 8524
= 1589 5
imp 8526 89
all 8527
imp 8528 89
imp 809 727
imp 1001 8530
all 8531
all 8532
imp 8533 89
all 8534
imp 8535 89
imp 8529 8536
imp 8525 8537
imp 322 8538
imp 7777 727
imp 588 8540
all 8541
all 8542
imp 8543 89
all 8544
imp 8545 89
imp 4817 8546
imp 364 8547
imp 322 8548
all 8549
= 1595 598
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
imp 595 8555
imp 8556 89
imp 8557 727
imp 588 8558
all 8559
all 8560
imp 8561 89
all 8562
imp 8563 89
imp 6823 8564
imp 364 8565
imp 322 8566
all 8567
all 8568
spec 740 132 1744
spec 8569 117 8570
spec 8550 17 8571
spec 8539 1 8572
mp 322 8573 1744
mp 8468 8574 1744
= 1334 8469
imp 8576 89
all 8577
imp 8578 89
= 1589 8483
imp 8580 89
all 8581
imp 8582 89
imp 8488 8529
imp 8583 8584
imp 113 4817
imp 2631 8586
all 8587
spec 130 132 1744
spec 8588 6080 8589
spec 8585 1 8590
= 6080 6080
spec 8577 5 1744
refl 6080
law 8594
mp 8592 8593 8595
intro 8596
mp 8579 8591 8597
mp 8474 8598 1744
mp 2060 8575 8599
= 4050 1175
imp 8601 89
all 8602
imp 8603 89
+ 1180 272
= 17 8605
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
imp 8604 8610
imp 8611 89
imp 7777 271
imp 1170 8613
all 8614
all 8615
imp 8616 89
imp 8612 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
s 3757
= 639 8626
imp 8627 89
all 8628
imp 8629 89
* 1 8626
+ 8631 132
= 5 8632
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
imp 8630 8637
imp 8638 89
= 132 7424
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
imp 7422 8644
imp 8645 89
= 117 7424
imp 8647 89
all 8648
imp 8649 89
imp 8650 89
imp 7422 8651
imp 8652 89
imp 8646 8653
imp 1001 8654
all 8655
all 8656
imp 8657 89
imp 8639 8658
imp 8659 89
imp 8660 89
all 8661
imp 8522 493
imp 322 8663
all 8664
= 8 589
imp 8666 89
all 8667
imp 8668 89
imp 8669 574
imp 322 8670
all 8671
* 866 132
s 8673
= 174 8674
imp 8675 89
all 8676
imp 8677 89
* 1 8674
+ 8679 17
= 5 8680
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
imp 8678 8685
imp 8686 89
= 272 598
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
imp 595 8692
imp 8693 89
imp 8694 612
imp 1170 8695
all 8696
all 8697
imp 8698 89
imp 8687 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 357 8704
imp 8672 8705
imp 570 8706
imp 357 445
imp 322 8708
all 8709
= 5 6949
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
imp 6948 8715
imp 8716 89
= 589 769
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
imp 766 8722
imp 8723 89
= 117 769
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
imp 766 8729
imp 8730 89
imp 8724 8731
imp 588 8732
all 8733
all 8734
imp 8735 89
imp 8717 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 441 8741
imp 8710 8742
imp 437 8743
all 8744
spec 628 1 1744
spec 627 5 8746
spec 8745 117 8747
spec 8707 17 8748
mp 318 8749 1744
mp 8665 8750 1744
= 8484 17
imp 8752 89
all 8753
imp 8754 89
= 118 8483
imp 8756 89
all 8757
imp 8758 89
+ 596 132
= 133 8760
imp 8761 89
all 8762
imp 8763 89
+ 8760 1
= 8765 5
imp 8766 89
all 8767
imp 8768 89
imp 8769 712
imp 8764 8770
= 1334 17
imp 8772 89
all 8773
imp 8774 89
imp 113 2060
imp 8775 8776
all 8777
spec 130 17 1744
spec 8778 8469 8779
spec 8771 5 8780
+ 17 272
= 8782 8469
spec 8757 272 1744
spec 6032 272 6033
mp 8783 8784 8785
intro 8786
mp 8759 8781 8787
mp 8755 8788 1744
mp 122 8751 8789
= 4061 1288
imp 8791 89
all 8792
imp 8793 89
+ 1293 589
= 17 8795
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
imp 8794 8800
imp 8801 89
imp 7800 271
imp 1282 8803
all 8804
all 8805
imp 8806 89
imp 8802 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
spec 8813 1 1744
imp 809 8653
imp 1001 8817
all 8818
all 8819
imp 8820 89
imp 8639 8821
imp 8822 89
spec 8620 17 1744
mp 8639 1744 1744
= 272 7704
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 7702 8830
imp 8831 89
= 132 7704
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
imp 7702 8837
imp 8838 89
imp 8832 8839
imp 6819 8840
= 272 769
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
imp 766 8846
imp 8847 89
imp 8724 8848
imp 1282 8849
all 8850
spec 8851 5 1744
spec 8841 1 8852
mp 1001 8853 1744
* 376 800
s 8855
= 7 8856
imp 8857 89
all 8858
imp 8859 89
* 1 8856
+ 8861 5
= 1239 8862
imp 8863 89
all 8864
imp 8865 89
imp 8866 89
imp 8860 8867
imp 8868 89
imp 8869 8832
imp 6819 8870
imp 7800 8724
imp 1282 8872
all 8873
spec 8874 5 1744
spec 8871 1 8875
mp 1001 8876 1744
mp 809 8877 1744
mp 8646 8854 8878
intro 8879
intro 8880
gen 8881
gen 8882
mp 8820 8825 8883
intro 8884
mp 8823 8824 8885
intro 8886
mp 8622 8816 8887
intro 8888
intro 8889
mp 8657 1744 1744
intro 8891
intro 8892
mp 8659 1744 8893
intro 8894
dne 8895
mp 8657 8890 8896
intro 8897
intro 8825
intro 8899
mp 8659 1744 8900
intro 8901
dne 8902
mp 8639 8898 8903
intro 8904
mp 8660 8905 1744
mp 8815 1744 8906
intro 8907
gen 8908
mp 8662 8790 8909
intro 8910
dne 8911
mp 8625 1744 8912
intro 8913
gen 8914
mp 8518 8600 8915
intro 8916
dne 8917
intro 8918
mp 8474 1744 1744
intro 8920
intro 8921
mp 8476 1744 8922
intro 8923
dne 8924
mp 8474 8919 8925
intro 8926
mp 8468 1744 1744
intro 8928
intro 8929
mp 8476 1744 8930
intro 8931
dne 8932
mp 8468 8927 8933
intro 8934
mp 8477 1744 1744
intro 8936
intro 8937
mp 8479 1744 8938
intro 8939
dne 8940
mp 8477 8935 8941
intro 8942
mp 322 1744 1744
intro 8944
intro 8945
mp 8479 1744 8946
intro 8947
dne 8948
mp 322 8943 8949
intro 8950
mp 8480 8951 1744
mp 8512 1744 8952
intro 8953
gen 8954
mp 8482 8499 8955
intro 8956
dne 8957
gen 8958
gen 8959
gen 8960
gen 8961
mp 793 8465 8962
intro 8963
= 174 132
imp 8965 89
all 8966
imp 8967 89
imp 776 8653
imp 8968 8969
all 8970
all 8971
imp 8972 89
all 8973
imp 8974 89
imp 357 8975
all 8976
= 25 17
imp 8978 89
all 8979
imp 8980 89
spec 8976 5 1744
spec 97 5 1744
mp 8981 8982 8983
intro 8984
= 174 638
imp 8986 89
all 8987
imp 8988 89
imp 8989 8969
all 8990
all 8991
imp 8992 89
all 8993
imp 8994 89
imp 500 8995
imp 8976 8996
all 8997
= 2 17
imp 8999 89
all 9000
imp 9001 89
imp 256 728
all 9003
all 9004
imp 9005 89
all 9006
imp 9007 89
imp 9002 9008
ind 8976
= 0 264
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
imp 262 9015
imp 9016 89
imp 7431 9017
imp 256 9018
all 9019
all 9020
spec 9006 0 1744
= 174 17
imp 9023 89
all 9024
imp 9025 89
spec 186 5 1744
= 742 0
imp 9028 89
all 9029
imp 9030 89
imp 102 2836
imp 9031 9032
spec 6836 0 6837
spec 9033 5 9034
mp 256 9035 1744
spec 102 5 1744
mp 9002 9036 9037
mp 9026 9027 9038
intro 9039
dne 9040
intro 9041
intro 9042
gen 9043
gen 9044
mp 9021 9022 9045
intro 9046
intro 9047
mp 9009 9010 9048
mp 357 1744 1744
= 174 640
imp 9051 89
all 9052
imp 9053 89
imp 809 612
imp 9054 9055
all 9056
all 9057
imp 9058 89
all 9059
imp 9060 89
imp 7711 89
all 9062
imp 776 89
all 9064
imp 9065 89
= 800 264
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
imp 262 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
all 9076
spec 413 272 1744
spec 9077 132 9078
spec 9066 5 9079
imp 7777 8731
imp 870 9081
all 9082
all 9083
imp 9084 89
all 9085
imp 9086 89
* 638 272
s 9088
= 174 9089
imp 9090 89
all 9091
imp 9092 89
* 1 9089
+ 9094 17
= 5 9095
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
imp 9093 9100
imp 9101 89
imp 8848 8731
imp 760 9103
all 9104
all 9105
imp 9106 89
imp 9102 9107
imp 9108 89
imp 9109 89
all 9110
= 309 272
imp 9112 89
all 9113
imp 9114 89
imp 8522 2572
imp 322 9116
all 9117
* 640 589
s 9119
= 174 9120
imp 9121 89
all 9122
imp 9123 89
* 1 9120
+ 9125 17
= 5 9126
imp 9127 89
all 9128
imp 9129 89
imp 9130 89
imp 9124 9131
imp 9132 89
= 589 802
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
imp 799 9138
imp 9139 89
= 117 802
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
imp 799 9145
imp 9146 89
imp 9140 9147
imp 1001 9148
all 9149
all 9150
imp 9151 89
imp 9133 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 8522 9157
imp 9118 9158
imp 9115 9159
= 309 589
imp 9161 89
all 9162
imp 9163 89
= 59 596
imp 9165 89
all 9166
imp 9167 89
imp 357 9168
imp 322 9169
all 9170
= 5 8292
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
imp 8291 9176
imp 9177 89
= 596 7770
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
imp 7768 9183
imp 9184 89
= 117 7770
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
imp 7768 9190
imp 9191 89
imp 9185 9192
imp 588 9193
all 9194
all 9195
imp 9196 89
imp 9178 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
imp 8669 9202
imp 9171 9203
imp 9164 9204
all 9205
= 767 598
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
imp 595 9211
imp 9212 89
imp 9213 612
imp 588 9214
all 9215
all 9216
imp 9217 89
imp 584 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
imp 357 9223
imp 577 9224
imp 570 9225
all 9226
all 9227
spec 628 5 1744
spec 9228 117 9229
spec 9206 17 9230
spec 9160 1 9231
mp 437 9232 1744
= 8 596
imp 9234 89
all 9235
imp 9236 89
imp 9237 2572
imp 322 9238
spec 9239 1 1744
mp 322 9240 1744
= 133 589
imp 9242 89
all 9243
imp 9244 89
= 25 272
imp 9246 89
all 9247
imp 9248 89
imp 2060 113
imp 9249 9250
spec 130 1 1744
spec 129 117 9252
spec 9251 272 9253
mp 441 9254 1744
mp 9245 9255 1744
mp 8669 9241 9256
intro 9257
intro 9258
gen 9259
mp 448 9233 9260
= 1668 132
imp 9262 89
all 9263
imp 9264 89
imp 6823 113
imp 7917 9266
spec 129 589 9252
spec 9267 117 9268
* 638 596
s 9270
= 7 9271
imp 9272 89
all 9273
imp 9274 89
* 1 9271
+ 9276 5
= 767 9277
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
imp 9275 9282
imp 9283 89
= 8 767
imp 9285 89
all 9286
imp 9287 89
imp 9284 9288
= 8 800
imp 9290 89
all 9291
imp 9292 89
imp 809 9293
all 9294
= 8 1239
imp 9296 89
all 9297
imp 9298 89
imp 8280 9299
all 9300
all 9301
spec 633 589 1744
spec 9302 272 9303
spec 9295 17 9304
spec 9289 1 9305
mp 7711 9306 1744
mp 9237 9269 9307
mp 9265 9308 1744
mp 441 9261 9309
imp 7800 9147
imp 1929 9311
all 9312
all 9313
imp 9314 89
all 9315
imp 9316 89
spec 9315 1 1744
= 5 272
imp 9319 89
= 742 596
imp 9321 89
all 9322
imp 9323 89
= 589 8393
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
imp 8392 9329
imp 9330 89
= 132 8393
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
imp 8392 9336
imp 9337 89
imp 9331 9338
imp 9324 9339
= 272 7770
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
imp 7768 9345
imp 9346 89
imp 9185 9347
imp 1170 9348
all 9349
spec 9350 5 1744
spec 9340 1 9351
mp 760 9352 1744
* 376 1239
s 9354
= 7 9355
imp 9356 89
all 9357
imp 9358 89
* 1 9355
+ 9360 5
= 1595 9361
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
imp 9359 9366
imp 9367 89
imp 9368 9331
imp 9324 9369
imp 7824 9185
imp 1170 9371
all 9372
spec 9373 5 1744
spec 9370 1 9374
mp 760 9375 1744
mp 7777 9376 1744
mp 8848 9353 9377
intro 9378
= 25 589
imp 9380 89
all 9381
imp 9382 89
spec 7920 272 7921
spec 3729 272 3730
mp 870 9385 1744
mp 9383 9384 9386
mp 9320 9387 1744
mp 760 9379 9388
mp 8731 1744 9389
intro 9390
* 6 767
s 9392
= 174 9393
imp 9394 89
all 9395
imp 9396 89
* 1 9393
+ 9398 17
= 132 9399
imp 9400 89
all 9401
imp 9402 89
imp 9403 89
imp 9397 9404
imp 9405 89
subst 1819 5 272 1744 1821
* 866 800
s 9408
= 7 9409
imp 9410 89
all 9411
imp 9412 89
* 1 9409
+ 9414 5
= 1239 9415
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
imp 9413 9420
imp 9421 89
* 1286 767
s 9423
= 7 9424
imp 9425 89
all 9426
imp 9427 89
* 1 9424
+ 9429 5
= 132 9430
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
imp 9428 9435
imp 9436 89
= 639 9409
imp 9438 89
all 9439
imp 9440 89
+ 9414 132
= 1239 9442
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
imp 9441 9447
imp 9448 89
* 1286 1239
s 9450
= 4050 9451
imp 9452 89
all 9453
imp 9454 89
* 1 9451
+ 9456 272
= 1595 9457
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
imp 9455 9462
imp 9463 89
= 7 9451
imp 9465 89
all 9466
imp 9467 89
+ 9456 5
= 1595 9469
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
imp 9468 9474
imp 9475 89
imp 9476 6510
imp 9464 9477
* 2489 1595
s 9479
= 174 9480
imp 9481 89
all 9482
imp 9483 89
* 1 9480
+ 9485 17
= 1674 9486
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
imp 9484 9491
imp 9492 89
= 7 9480
imp 9494 89
all 9495
imp 9496 89
+ 9485 5
= 1674 9498
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
imp 9497 9503
imp 9504 89
imp 9505 109
imp 9493 9506
all 9507
* 376 1674
s 9509
= 174 9510
imp 9511 89
all 9512
imp 9513 89
* 1 9510
+ 9515 17
= 2124 9516
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
imp 9514 9521
imp 9522 89
= 7 9510
imp 9524 89
all 9525
imp 9526 89
+ 9515 5
= 2124 9528
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
imp 9527 9533
imp 9534 89
imp 9535 109
imp 9523 9536
all 9537
all 9538
= 2647 539
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
imp 537 9544
imp 9545 89
= 2647 694
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
imp 693 9551
imp 9552 89
imp 9553 109
imp 9546 9554
all 9555
all 9556
all 9557
spec 707 800 1744
spec 9558 767 9559
spec 9539 272 9560
spec 9508 117 9561
spec 9478 1 9562
mp 9449 9563 1744
mp 9422 9564 1744
subst 9437 117 1 9565 1744
intro 9566
* 6 1239
s 9568
= 174 9569
imp 9570 89
all 9571
imp 9572 89
* 1 9569
+ 9574 17
= 1595 9575
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
imp 9573 9580
imp 9581 89
= 1 589
refl 272
law 9584
subst 9583 272 5 9407 9585
subst 9582 5 272 9586 1744
mp 9422 9567 9587
subst 9406 272 5 9407 9588
mp 8731 1744 9589
intro 9590
mp 9320 9391 9591
intro 9592
dne 9593
intro 9594
intro 9595
gen 9596
gen 9597
mp 9084 9318 9598
intro 9599
intro 9600
mp 9106 1744 1744
intro 9602
intro 9603
mp 9108 1744 9604
intro 9605
dne 9606
mp 9106 9601 9607
intro 9608
mp 9102 1744 1744
intro 9610
intro 9611
mp 9108 1744 9612
intro 9613
dne 9614
mp 9102 9609 9615
intro 9616
mp 9109 9617 1744
mp 9317 1744 9618
intro 9619
gen 9620
mp 9111 9310 9621
intro 9622
dne 9623
mp 9087 1744 9624
intro 9625
gen 9626
mp 9063 9080 9627
intro 9628
dne 9629
mp 9061 1744 9630
intro 9631
gen 9632
mp 8974 9050 9633
intro 9634
dne 9635
intro 9636
= 25 173
imp 9638 89
all 9639
imp 9640 89
imp 191 113
imp 9641 9642
spec 129 198 9252
spec 9643 17 9644
spec 107 1 1744
mp 107 9645 9646
mp 500 9647 1744
mp 357 9637 9648
intro 9649
intro 9650
gen 9651
mp 8998 9049 9652
mp 8977 8985 9653
intro 9654
intro 9655
intro 9656
gen 9657
gen 9658
gen 9659
gen 9660
mp 741 8964 9661
intro 9662
+ 547 5
= 9664 272
imp 9665 89
all 9666
imp 9667 89
imp 9668 89
imp 693 9669
imp 9670 89
+ 547 17
= 9672 272
imp 9673 89
all 9674
imp 9675 89
imp 9676 89
imp 537 9677
imp 9678 89
= 742 9089
imp 9680 89
all 9681
imp 9682 89
* 9089 1
+ 9684 117
= 9685 589
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
imp 9683 9690
imp 9691 89
= 7 9089
imp 9693 89
all 9694
imp 9695 89
+ 9684 5
= 9697 589
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
imp 9696 9702
imp 9703 89
imp 9704 2432
imp 9692 9705
* 9120 1
+ 9707 17
= 9708 596
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
imp 9124 9713
imp 9714 89
= 7 9120
imp 9716 89
all 9717
imp 9718 89
+ 9707 5
= 9720 596
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
imp 9719 9725
imp 9726 89
imp 9727 109
imp 9715 9728
all 9729
= 664 767
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
imp 663 9735
imp 9736 89
= 382 767
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
imp 380 9742
imp 9743 89
imp 9744 109
imp 9737 9745
all 9746
all 9747
spec 683 132 1744
spec 9748 257 9749
spec 9730 5 9750
spec 9706 1 9751
+ 9094 5
= 589 9753
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
imp 9696 9758
imp 9759 89
imp 9760 9704
* 591 1
+ 9762 5
= 9763 596
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
imp 595 9768
imp 9769 89
imp 605 9770
all 9771
= 767 264
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
imp 262 9777
imp 9778 89
= 396 767
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
imp 262 9784
imp 9785 89
imp 9779 9786
all 9787
all 9788
spec 688 132 1744
spec 9789 117 9790
spec 9772 17 9791
spec 9761 5 9792
mp 546 9793 1744
mp 9679 9752 9794
spec 9761 1 9792
mp 701 9796 1744
mp 9671 9795 9797
intro 9798
intro 9799
gen 9800
gen 9801
gen 9802
gen 9803
gen 9804
mp 708 9663 9805
intro 9806
mp 262 1744 1744
intro 9808
intro 9809
mp 270 1744 9810
intro 9811
dne 9812
mp 262 1744 9813
mp 268 1744 1744
intro 9815
intro 9816
mp 270 1744 9817
intro 9818
dne 9819
spec 9674 1 1744
* 505 5
+ 9822 17
= 9823 1
subst 2193 132 264 1744 2195
= 9823 42
= 547 538
spec 66 258 1744
spec 9827 1 9828
refl 396
law 9830
subst 9826 395 263 9829 9831
subst 9824 264 132 9825 9832
mp 397 9821 9833
intro 9834
mp 9676 1744 9835
intro 9836
gen 9837
mp 267 9820 9838
intro 9839
dne 9840
mp 400 9814 9841
intro 9842
intro 9843
gen 9844
gen 9845
gen 9846
gen 9847
mp 689 9807 9848
intro 9849
imp 650 89
all 9851
+ 645 17
= 646 9853
= 4009 6031
= 132 117
imp 9855 9856
= 6010 13
= 272 5
imp 9858 9859
all 9860
spec 46 117 1744
spec 9861 17 9862
spec 9857 645 9863
+ 6632 132
= 9865 1
= 589 1
* 640 1
+ 9868 117
+ 6632 117
= 9869 9870
imp 357 2432
imp 126 9872
spec 219 5 1744
spec 9873 1 9874
= 742 640
imp 9876 89
all 9877
imp 9878 89
= 639 866
imp 9880 89
all 9881
imp 9882 89
+ 1021 117
= 9884 589
+ 9868 132
= 9886 589
imp 9887 209
imp 9885 9888
imp 9883 9889
= 4050 1286
imp 9891 89
all 9892
imp 9893 89
+ 1174 132
= 9895 596
* 866 1
+ 9897 272
= 9898 596
imp 9899 209
imp 9896 9900
imp 9894 9901
all 9902
= 4061 2489
imp 9904 89
all 9905
imp 9906 89
+ 1287 272
= 9908 767
* 1286 1
+ 9910 17
= 9911 767
imp 9912 209
imp 9909 9913
imp 9907 9914
all 9915
all 9916
= 639 2541
imp 9918 89
all 9919
imp 9920 89
+ 2490 117
= 9922 800
* 2489 1
+ 9924 17
= 9925 800
imp 9926 209
imp 9923 9927
imp 9921 9928
all 9929
all 9930
all 9931
= 646 1239
= 649 1239
imp 9934 209
imp 9933 9935
imp 644 9936
all 9937
all 9938
all 9939
all 9940
spec 658 272 1744
spec 9941 132 9942
spec 9932 17 9943
spec 9917 117 9944
spec 9903 1 9945
spec 9890 5 9946
mp 9879 9947 1744
mp 650 9948 1744
mp 647 9949 1744
mp 113 9875 9950
= 4050 866
imp 9952 89
all 9953
imp 9954 89
= 9865 589
= 9869 589
imp 9957 357
imp 9956 9958
imp 9955 9959
= 4061 1286
imp 9961 89
all 9962
imp 9963 89
+ 1174 272
= 9965 596
+ 9897 132
= 9967 596
imp 9968 209
imp 9966 9969
imp 9964 9970
all 9971
= 4075 2489
imp 9973 89
all 9974
imp 9975 89
+ 1287 589
= 9977 767
imp 9978 9913
imp 9976 9979
all 9980
all 9981
spec 9932 117 9943
spec 9982 17 9983
spec 9972 5 9984
spec 9960 1 9985
mp 644 9986 1744
mp 647 9987 1744
mp 650 9988 1744
mp 209 9951 9989
subst 1819 5 1 9990 1821
subst 2243 1 5 9991 2292
refl 9853
law 9993
subst 9871 5 1 9992 9994
= 1 9884
refl 649
law 9997
subst 9996 649 272 1744 9998
subst 9867 649 9853 9995 9999
subst 9866 272 9853 10000 1744
mp 9854 9864 10001
mp 6509 1744 10002
intro 10003
gen 10004
mp 9852 1744 10005
intro 10006
dne 10007
mp 37 1744 10008
intro 10009
gen 10010
mp 667 1744 10011
intro 10012
dne 10013
intro 10014
mp 675 1744 1744
intro 10016
intro 10017
mp 677 1744 10018
intro 10019
dne 10020
mp 675 10015 10021
intro 10022
mp 380 1744 1744
intro 10024
intro 10025
mp 677 1744 10026
intro 10027
dne 10028
mp 380 10023 10029
intro 10030
mp 678 10031 1744
intro 10032
mp 668 1744 1744
intro 10034
intro 10035
mp 670 1744 10036
intro 10037
dne 10038
mp 668 10033 10039
intro 10040
mp 663 1744 1744
intro 10042
intro 10043
mp 670 1744 10044
intro 10045
dne 10046
mp 663 10041 10047
intro 10048
mp 671 10049 1744
intro 10050
intro 10051
gen 10052
gen 10053
gen 10054
gen 10055
mp 684 9850 10056
intro 10057
s 9865
+ 10059 1
= 10060 9865
imp 10061 89
all 10062
imp 10063 89
spec 186 646 1744
+ 9884 1
= 10066 9865
imp 10067 89
all 10068
imp 10069 89
= 10060 9884
imp 10071 89
all 10072
imp 10073 89
+ 6994 272
s 10075
+ 10076 1
+ 4066 132
= 10077 10078
imp 10079 89
all 10080
imp 10081 89
+ 10078 1
= 10083 5
imp 10084 89
all 10085
imp 10086 89
= 10077 5
imp 10088 89
all 10089
imp 10090 89
imp 10087 10091
imp 10082 10092
* 1286 132
+ 10094 589
s 10095
+ 10096 1
= 10097 17
imp 10098 89
all 10099
imp 10100 89
= 10097 5
imp 10102 89
all 10103
imp 10104 89
imp 113 10105
imp 10101 10106
all 10107
s 646
spec 130 10109 1744
spec 10108 649 10110
spec 10093 646 10111
+ 6632 640
+ 10113 1
= 10114 9884
imp 10115 89
all 10116
imp 10117 89
= 10060 10113
imp 10119 89
all 10120
imp 10121 89
+ 6994 866
= 10077 10123
imp 10124 89
all 10125
imp 10126 89
+ 10123 1
= 10128 5
imp 10129 89
all 10130
imp 10131 89
imp 10132 10091
imp 10127 10133
+ 645 638
spec 10108 10135 10110
spec 10134 649 10136
+ 6632 638
+ 10138 1
= 10139 10113
imp 10140 89
all 10141
imp 10142 89
= 10060 10138
imp 10144 89
all 10145
imp 10146 89
+ 6994 640
= 10077 10148
imp 10149 89
all 10150
imp 10151 89
+ 10148 1
= 10153 5
imp 10154 89
all 10155
imp 10156 89
imp 10157 10091
imp 10152 10158
+ 645 376
spec 10108 10160 10110
spec 10159 10135 10161
= 10109 10160
= 10059 1
imp 10164 10091
spec 115 10109 1744
spec 10165 10160 10166
= 1 10138
addS 645 117
law 10169
refl 10160
law 10171
subst 10168 10160 10109 10170 10172
mp 10163 10167 10173
mp 10147 10162 10174
+ 6632 1
= 10176 6632
imp 10177 89
all 10178
imp 10179 89
+ 6994 1
= 10181 6994
imp 10182 89
all 10183
imp 10184 89
= 4050 5
imp 10186 89
all 10187
imp 10188 89
+ 6994 5
= 10153 10190
imp 10191 89
all 10192
imp 10193 89
imp 10189 10194
imp 10185 10195
+ 10094 1
= 10197 10094
imp 10198 89
all 10199
imp 10200 89
+ 10094 17
+ 10202 1
+ 10094 5
= 10203 10204
imp 10205 89
all 10206
imp 10207 89
imp 113 10208
imp 10201 10209
all 10210
+ 8093 1
= 10212 117
imp 10213 89
all 10214
imp 10215 89
+ 8093 17
+ 10217 1
= 10218 140
imp 10219 89
all 10220
imp 10221 89
imp 113 10222
imp 10216 10223
all 10224
all 10225
spec 149 645 1744
spec 10226 645 10227
spec 10211 376 10228
spec 10196 638 10229
spec 97 645 1744
mp 10180 10230 10231
mp 644 10232 1744
mp 10143 10175 10233
mp 10122 10137 10234
+ 1021 1
= 10236 9884
imp 10237 89
all 10238
imp 10239 89
= 10114 1021
imp 10241 89
all 10242
imp 10243 89
= 10128 4066
imp 10245 89
all 10246
imp 10247 89
= 4067 5
imp 10249 89
all 10250
imp 10251 89
imp 10252 10132
imp 10248 10253
+ 10094 1286
+ 10255 1
= 10256 17
imp 10257 89
all 10258
imp 10259 89
= 10256 5
imp 10261 89
all 10262
imp 10263 89
imp 113 10264
imp 10260 10265
all 10266
spec 130 10135 1744
spec 10267 648 10268
spec 10254 649 10269
* 640 173
+ 10271 1
= 10272 1021
imp 10273 89
all 10274
imp 10275 89
= 10114 10271
imp 10277 89
all 10278
imp 10279 89
* 866 376
= 10128 10281
imp 10282 89
all 10283
imp 10284 89
+ 10281 1
= 10286 5
imp 10287 89
all 10288
imp 10289 89
imp 10290 10132
imp 10285 10291
* 638 6
spec 10267 10293 10268
spec 10292 648 10294
= 10135 10293
= 10113 1
imp 10297 10132
spec 115 10135 1744
spec 10298 10293 10299
= 1 10271
mulS 638 5
law 10302
refl 10293
law 10304
subst 10301 10293 10135 10303 10305
mp 10296 10300 10306
mp 10280 10295 10307
= 10286 1174
imp 10309 89
all 10310
imp 10311 89
imp 2836 10312
imp 6993 10313
= 4075 1286
imp 10315 89
all 10316
imp 10317 89
= 4081 1287
imp 10319 89
all 10320
imp 10321 89
imp 113 10322
imp 10318 10323
all 10324
= 7992 117
imp 10326 89
all 10327
imp 10328 89
* 2489 17
+ 10330 1
= 10331 153
imp 10332 89
all 10333
imp 10334 89
imp 113 10335
imp 10329 10336
all 10337
all 10338
spec 162 638 1744
spec 10339 638 10340
spec 10325 6 10341
spec 10314 1 10342
mp 6989 10343 7027
mp 191 10344 1744
mp 10276 10308 10345
mp 10244 10270 10346
= 649 649
spec 10238 17 1744
mp 10348 10349 9998
intro 10350
mp 10240 10347 10351
mp 10118 10235 10352
mp 10074 10112 10353
= 649 646
= 9884 1
imp 10356 10087
spec 115 649 1744
spec 10357 646 10358
= 1 9865
refl 646
law 10361
subst 10360 646 272 1744 10362
subst 10356 272 646 10363 1744
mp 10355 10359 10364
mp 10070 10354 10365
mp 10064 10065 10366
intro 10367
imp 209 89
spec 636 1 1744
spec 635 5 10370
mp 10369 10371 1744
mp 191 10368 10372
intro 10373
dne 10374
intro 10375
intro 10376
intro 10377
gen 10378
gen 10379
gen 10380
gen 10381
gen 10382
gen 10383
mp 659 10058 10384
intro 10385
imp 2243 89
spec 215 1 1744
spec 214 5 10388
imp 365 357
spec 211 5 1744
spec 10390 1 10391
mp 205 10392 1744
mp 209 10389 10393
imp 2432 126
spec 115 5 1744
spec 10395 1 10396
subst 2243 1 5 1744 2292
mp 109 10397 10398
mp 113 1744 10399
intro 10400
mp 10387 10394 10401
intro 10402
gen 10403
gen 10404
mp 637 10386 10405
intro 10406
+ 5 263
= 10408 132
spec 9247 263 1744
* 5 505
+ 17 10411
= 10412 1
= 25 42
spec 15 5 1744
spec 10414 263 10415
subst 10413 264 132 9825 10416
mp 10409 10410 10417
intro 10418
mp 9249 1744 10419
intro 10420
gen 10421
mp 267 9820 10422
intro 10423
dne 10424
intro 10425
gen 10426
gen 10427
gen 10428
gen 10429
mp 634 10407 10430
intro 10431
* 6 272
s 10433
* 10434 1
* 9089 17
s 10436
= 10435 10437
imp 10438 89
all 10439
imp 10440 89
imp 3717 10441
all 10442
imp 10443 89
all 10444
imp 209 445
imp 322 10446
all 10447
* 6 589
s 10449
* 10450 1
* 7698 17
s 10452
= 10451 10453
imp 10454 89
all 10455
imp 10456 89
imp 500 10457
all 10458
imp 10459 89
all 10460
imp 10461 89
imp 10448 10462
imp 437 10463
spec 519 17 1744
spec 10464 5 10465
mp 570 10466 1744
mp 577 10467 1744
+ 9094 117
= 5 10469
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
imp 9683 10474
imp 10475 89
imp 776 8731
imp 760 10477
all 10478
all 10479
imp 10480 89
imp 10476 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
s 9822
* 504 272
+ 10488 17
* 10487 10489
+ 272 10490
= 10491 539
imp 10492 89
all 10493
imp 10494 89
imp 10495 89
imp 537 10496
imp 10497 89
* 9120 117
s 10499
* 9119 596
+ 10501 132
* 10500 10502
+ 596 10503
= 10504 598
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
imp 595 10509
imp 10510 89
imp 605 10511
imp 588 10512
all 10513
all 10514
imp 10515 89
imp 10498 10516
imp 10517 89
s 395
* 257 132
+ 10520 5
* 10519 10521
+ 132 10522
spec 10484 10523 1744
= 25 504
imp 10525 89
all 10526
imp 10527 89
imp 126 3728
spec 180 5 1744
spec 10529 257 10530
= 133 504
imp 10532 89
all 10533
imp 10534 89
= 25 132
imp 10536 89
all 10537
imp 10538 89
= 118 272
imp 10540 89
all 10541
imp 10542 89
imp 2060 126
imp 10543 10544
imp 113 712
imp 1319 10546
all 10547
spec 130 5 1744
spec 10548 117 10549
spec 10545 257 10550
mp 10539 10551 1744
+ 7596 1
= 10553 504
imp 10554 89
all 10555
imp 10556 89
= 133 7596
imp 10558 89
all 10559
imp 10560 89
* 51 272
= 1334 10562
imp 10563 89
all 10564
imp 10565 89
+ 10562 1
= 10567 5
imp 10568 89
all 10569
imp 10570 89
imp 10571 2060
imp 10566 10572
imp 113 8529
imp 2578 10574
all 10575
spec 130 117 1744
spec 10576 3058 10577
spec 10573 257 10578
= 117 3058
imp 6510 2060
spec 115 117 1744
spec 10581 3058 10582
= 1 7596
spec 56 117 1744
refl 3058
law 10586
subst 10584 3058 117 10585 10587
mp 10580 10583 10588
mp 10561 10579 10589
= 133 132
imp 10591 89
all 10592
imp 10593 89
= 309 376
imp 10595 89
all 10596
imp 10597 89
= 309 638
imp 10599 89
all 10600
imp 10601 89
= 10567 645
imp 10603 89
all 10604
imp 10605 89
imp 2060 10606
imp 10602 10607
= 309 640
imp 10609 89
all 10610
imp 10611 89
+ 2980 1
= 10613 1021
imp 10614 89
all 10615
imp 10616 89
imp 113 10617
imp 10612 10618
all 10619
= 10613 153
imp 10621 89
all 10622
imp 10623 89
imp 113 10624
imp 570 10625
all 10626
all 10627
spec 162 51 1744
spec 10628 173 10629
spec 10620 117 10630
spec 10608 117 10631
spec 313 17 1744
mp 10598 10632 10633
spec 97 117 1744
mp 10594 10634 10635
mp 10557 10590 10636
mp 10535 10552 10637
mp 10528 10531 10638
mp 537 1744 10639
* 1 10521
+ 10641 132
* 10642 258
+ 10643 5
= 10523 10644
spec 10493 10642 1744
s 547
* 10647 10489
+ 272 10648
* 1 10489
+ 10650 272
* 10651 505
+ 10652 17
= 10649 10653
s 9684
* 9088 589
+ 10656 5
* 10655 10657
+ 589 10658
* 1 10657
+ 10660 589
* 10661 9089
+ 10662 5
= 10659 10663
all 10664
s 9707
* 9119 17
+ 10667 5
* 10666 10668
+ 17 10669
* 1 10668
+ 10671 17
* 10672 9120
+ 10673 5
= 10670 10674
all 10675
all 10676
spec 532 257 1744
spec 10677 132 10678
spec 10665 5 10679
spec 10654 1 10680
mp 10645 10646 10681
intro 10682
mp 10495 10640 10683
intro 10684
mp 10498 1744 10685
= 9762 10503
imp 10687 89
all 10688
imp 10689 89
* 8255 1
= 10691 5
imp 10692 89
all 10693
imp 10694 89
+ 767 5
= 10696 8292
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
imp 8291 10701
imp 10702 89
imp 10695 10703
imp 8299 10704
+ 10656 117
* 10437 10706
= 174 8301
imp 10708 89
all 10709
imp 10710 89
+ 8306 17
= 800 10712
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
imp 10711 10717
imp 10718 89
* 8301 1
= 10720 5
imp 10721 89
all 10722
imp 10723 89
+ 800 5
= 10725 10712
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
imp 10711 10730
imp 10731 89
imp 10724 10732
imp 10719 10733
all 10734
= 174 8856
imp 10736 89
all 10737
imp 10738 89
+ 8861 17
= 1239 10740
imp 10741 89
all 10742
imp 10743 89
imp 10744 89
imp 10739 10745
imp 10746 89
* 8856 1
= 10748 5
imp 10749 89
all 10750
imp 10751 89
+ 1239 5
= 10753 10740
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
imp 10739 10758
imp 10759 89
imp 10752 10760
imp 10747 10761
all 10762
all 10763
= 1595 539
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
imp 537 10769
imp 10770 89
+ 1595 5
= 10772 539
imp 10773 89
all 10774
imp 10775 89
imp 10776 89
imp 537 10777
imp 10778 89
imp 551 10779
imp 10771 10780
all 10781
all 10782
all 10783
spec 565 589 1744
spec 10784 272 10785
spec 10764 5 10786
spec 10735 1 10787
spec 10705 10707 10788
mp 605 10789 1744
= 9762 10500
imp 10791 89
all 10792
imp 10793 89
* 866 596
s 10795
* 10796 132
s 10797
= 10691 10798
imp 10799 89
all 10800
imp 10801 89
* 10798 5
= 10691 10803
imp 10804 89
all 10805
imp 10806 89
imp 10802 10807
= 10720 17
imp 10809 89
all 10810
imp 10811 89
= 10720 69
imp 10813 89
all 10814
imp 10815 89
imp 10812 10816
all 10817
spec 342 10434 1744
spec 10818 10437 10819
spec 10808 10706 10820
= 7 589
imp 10822 89
all 10823
imp 10824 89
* 6 596
s 10826
* 10827 1
= 10828 10798
imp 10829 89
all 10830
imp 10831 89
imp 10825 10832
spec 10833 5 1744
mp 588 10834 1744
mp 10794 10821 10835
mp 10690 10790 10836
intro 10837
intro 10838
gen 10839
gen 10840
mp 10515 10686 10841
intro 10842
mp 10518 10524 10843
intro 10844
mp 10486 1744 10845
intro 10846
gen 10847
mp 10445 10468 10848
intro 10849
dne 10850
intro 10851
intro 10852
intro 10853
gen 10854
gen 10855
gen 10856
gen 10857
mp 629 10432 10858
intro 10859
mp 537 1744 1744
intro 10861
intro 10862
mp 545 1744 10863
intro 10864
dne 10865
mp 537 1744 10866
mp 543 1744 1744
intro 10868
intro 10869
mp 545 1744 10870
intro 10871
dne 10872
+ 589 17
= 10874 10469
imp 10875 89
all 10876
imp 10877 89
= 9684 17
imp 10879 89
all 10880
+ 596 117
+ 9125 132
= 10882 10883
imp 10884 89
all 10885
imp 10886 89
* 8 9089
+ 10888 117
= 10874 10889
spec 10885 8 1744
* 18 9120
+ 10892 132
= 6031 10893
* 5 9089
+ 10895 117
= 1 596
refl 589
law 10898
subst 10897 589 10896 1744 10899
* 17 9120
+ 10901 132
+ 10902 1
= 10903 10893
* 9120 5
= 1 10905
refl 9684
law 10907
subst 10906 9684 17 1744 10908
subst 1758 17 9684 10909 2235
+ 10902 10905
= 10911 1
* 1 5131
* 5 5131
+ 273 117
+ 10914 10915
+ 5 10916
+ 5122 10917
+ 10913 10918
+ 1 10919
= 1 10893
= 10893 1
+ 10914 273
+ 5 10923
+ 5122 10924
+ 10913 10925
+ 1 10926
+ 10927 117
* 272 589
* 5 10929
* 17 10929
+ 10931 6511
+ 17 10932
+ 927 10933
+ 10930 10934
+ 5 10935
+ 10936 132
= 10937 1
+ 10926 117
+ 1 10939
+ 10935 132
+ 5 10941
= 10942 8
= 10941 1
+ 10925 117
+ 10913 10945
+ 10934 132
+ 10930 10947
+ 10930 1
= 10948 10949
= 10947 1
+ 10924 117
+ 5122 10952
+ 10933 132
+ 927 10954
+ 927 1
= 10955 10956
= 10954 1
+ 10923 117
+ 5 10959
+ 10932 132
+ 17 10961
= 10962 25
+ 10932 1
+ 6511 1
+ 10931 10965
= 10964 10966
* 589 596
* 117 10968
+ 10969 5
+ 10970 1
+ 10969 8
= 10971 10972
all 10973
spec 23 10914 1744
spec 10974 273 10975
spec 10967 117 10976
refl 10960
law 10978
subst 10963 10959 10916 10977 10979
+ 10933 1
+ 17 10964
= 10981 10982
+ 117 8
= 164 10984
all 10985
spec 23 5 1744
spec 10986 10923 10987
spec 10983 117 10988
subst 10958 10960 10917 10980 10989
refl 10953
law 10991
subst 10957 10952 10917 10990 10992
+ 10934 1
+ 927 10981
= 10994 10995
+ 4520 5
+ 10997 1
+ 4520 8
= 10998 10999
all 11000
spec 23 5122 1744
spec 11001 10924 11002
spec 10996 117 11003
subst 10951 10953 10918 10993 11004
refl 10946
law 11006
subst 10950 10945 10918 11005 11007
+ 10935 1
+ 10930 10994
= 11009 11010
* 17 10968
+ 11012 5
+ 11013 1
+ 11012 8
= 11014 11015
all 11016
spec 23 10913 1744
spec 11017 10925 11018
spec 11011 117 11019
subst 10944 10946 10919 11008 11020
refl 10940
law 11022
subst 10943 10939 10919 11021 11023
+ 10936 1
+ 5 11009
= 11025 11026
spec 23 1 1744
spec 22 10926 11028
spec 11027 117 11029
subst 10938 10940 10920 11024 11030
= 10893 4009
= 10892 1
+ 5131 272
+ 51 11034
* 13 11035
+ 5 17
+ 10929 589
+ 51 11038
* 11037 11039
= 11040 1
+ 10913 5122
+ 1 11042
+ 11043 10924
+ 10930 927
+ 5 11045
+ 11046 10933
= 11047 1
+ 11042 10924
+ 1 11049
+ 11045 10933
+ 5 11051
= 11052 8
+ 11045 1
+ 10930 10956
= 11054 11055
spec 11017 5122 11018
spec 11056 10924 11057
refl 11050
law 11059
subst 11053 11049 10926 11058 11060
+ 11046 1
+ 5 11054
= 11062 11063
spec 22 11042 11028
spec 11064 10924 11065
subst 11048 11050 10927 11061 11066
* 1 11035
* 5 11035
+ 11068 11069
* 5 11039
* 17 11039
+ 11071 11072
= 11073 1
+ 11043 11069
+ 11046 11072
= 11076 11062
= 11072 1
* 5 51
* 5 11034
+ 11079 11080
* 17 51
* 17 11038
+ 11082 11083
= 11084 1
+ 5 11080
+ 17 11083
= 11087 25
+ 10929 1
* 17 11089
+ 10931 70
= 11090 11091
* 117 8
+ 153 331
= 11093 11094
all 11095
spec 74 5 1744
spec 11096 5131 11097
spec 11092 272 11098
refl 11086
law 11100
subst 11088 11080 10923 11099 11101
+ 1 11083
= 11084 11103
refl 11081
law 11105
subst 11104 11079 5 5757 11106
subst 11085 11086 10924 11102 11107
* 17 309
+ 11082 70
= 11109 11110
spec 11096 51 11097
spec 11111 11034 11112
subst 11078 11081 10924 11108 11113
refl 11075
law 11115
subst 11077 11069 10924 11114 11116
+ 1 11072
= 11073 11118
= 11071 1
* 1 11034
+ 52 11121
* 5 11038
+ 11079 11123
= 11124 1
+ 1 11121
+ 5 11123
= 11127 8
* 5 11089
+ 10930 59
= 11129 11130
spec 74 1 1744
spec 73 5131 11132
spec 11131 272 11133
refl 11126
law 11135
subst 11128 11121 11042 11134 11136
+ 1 11123
= 11124 11138
spec 53 1 1744
refl 11122
law 11141
subst 11139 52 1 11140 11142
subst 11125 11126 11043 11137 11143
* 5 309
+ 11079 59
= 11145 11146
spec 73 51 11132
spec 11147 11034 11148
subst 11120 11122 11043 11144 11149
refl 11070
law 11151
subst 11119 11068 11043 11150 11152
subst 11074 11075 11044 11117 11153
* 11037 1
+ 59 70
= 11155 11156
spec 80 1 1744
spec 79 5 11158
spec 11157 11035 11159
subst 11041 11070 11044 11154 11160
subst 11041 11044 10927 11067 11161
* 13 9089
* 11037 9120
= 11164 11155
= 9120 1
+ 11034 51
+ 11038 51
= 11168 1
+ 51 272
+ 5131 11170
+ 10929 309
+ 51 11089
= 11172 11173
+ 10968 8
+ 10968 1
+ 5 11176
= 11175 11177
all 11178
spec 34 5131 1744
spec 11179 51 11180
spec 11174 272 11181
+ 5131 6070
+ 589 51
+ 10929 11184
= 11185 11089
+ 1 589
= 1589 11187
spec 15 272 1744
spec 11188 51 11189
refl 11183
law 11191
subst 11186 6070 11170 11190 11192
+ 11038 1
+ 10929 1589
= 11194 11195
+ 10968 5
+ 11197 1
= 11198 11175
all 11199
spec 23 5131 1744
spec 11200 272 11201
spec 11196 51 11202
subst 11169 11183 11171 11193 11203
subst 11169 11171 11035 11182 11204
s 11034
= 1 11168
+ 11034 0
s 11208
+ 11038 0
s 11210
= 11211 198
add0 11034
law 11213
refl 11209
law 11215
subst 11212 11208 11034 11214 11216
addS 11034 0
law 11218
subst 11169 11209 11206 11217 11219
refl 11167
law 11221
subst 11207 11167 11206 11220 11222
= 9120 198
= 9119 1
* 3975 272
* 11170 589
= 11227 1
+ 272 5131
spec 11188 5131 11189
+ 10562 5131
* 51 589
+ 11232 10929
+ 1 10929
= 11233 11234
spec 56 272 1744
refl 11231
law 11237
subst 11235 10562 272 11236 11238
* 11170 1
+ 55 1273
= 11240 11241
spec 4001 132 4002
spec 11242 272 11243
subst 11228 11231 11229 11239 11244
subst 11228 11229 11034 11230 11245
= 9119 3366
= 640 1
= 1 6070
= 6070 1
= 5685 198
add0 132
law 11252
refl 4019
law 11254
subst 11251 4018 132 11253 11255
addS 132 0
law 11257
subst 11250 4019 638 11256 11258
refl 4013
law 11260
subst 11249 4013 638 11259 11261
subst 11248 4013 3975 6073 11262
refl 9088
law 11264
subst 11247 638 3975 11263 11265
subst 11225 11226 11034 11246 11266
refl 9089
law 11268
subst 11224 9088 11034 11267 11269
subst 11166 11206 11167 11223 11270
subst 11166 11167 11035 11205 11271
refl 11163
law 11273
subst 11165 9089 11035 11272 11274
= 10892 9125
spec 10414 1 10415
refl 10888
law 11278
subst 11276 8 13 11277 11279
subst 11033 11163 11036 11275 11280
subst 11033 11036 10927 11162 11281
refl 10889
law 11283
subst 11032 10888 10927 11282 11284
subst 10922 10928 10920 11031 11285
subst 10921 10889 10920 11286 11284
+ 10917 11043
+ 6511 132
+ 10931 11289
+ 17 11290
+ 11291 11046
= 11292 1
+ 5122 10916
+ 10913 11294
+ 1 11295
+ 5 11296
+ 927 11290
+ 10930 11298
+ 5 11299
+ 17 11300
= 11301 1
+ 5 11295
+ 1 11303
+ 17 11299
+ 5 11305
= 11306 8
= 11305 1
+ 5 11294
+ 10913 11309
+ 17 11298
+ 10930 11311
= 11312 10949
+ 17 10956
+ 927 25
= 11314 11315
+ 5 118
= 10984 11317
all 11318
spec 34 5 1744
spec 11319 5122 11320
spec 11316 10916 11321
refl 11310
law 11323
subst 11313 11309 10918 11322 11324
+ 17 10949
+ 10930 25
= 11326 11327
spec 11319 10913 11320
spec 11328 11294 11329
subst 11308 11310 10919 11325 11330
refl 11304
law 11332
subst 11307 11303 10919 11331 11333
spec 11319 1 11320
spec 32 11295 11335
subst 11302 11304 10920 11334 11336
+ 10916 11043
+ 5 11338
+ 11290 11046
+ 17 11340
= 11341 25
= 11340 1
+ 5122 10915
+ 10913 11344
+ 1 11345
+ 10914 11346
+ 927 11289
+ 10930 11348
+ 5 11349
+ 10931 11350
= 11351 1
+ 10914 11345
+ 1 11353
+ 10931 11349
+ 5 11355
= 11356 8
= 11355 1
+ 10914 11344
+ 10913 11359
+ 10931 11348
+ 10930 11361
= 11362 10949
+ 10931 10956
+ 10931 1
+ 927 11365
= 11364 11366
+ 10969 1
+ 5 11368
= 10972 11369
all 11370
spec 34 10914 1744
spec 11371 5122 11372
spec 11367 10915 11373
refl 11360
law 11375
subst 11363 11359 11294 11374 11376
+ 10931 10949
+ 10930 11365
= 11378 11379
spec 11371 10913 11372
spec 11380 11344 11381
subst 11358 11360 11295 11377 11382
refl 11354
law 11384
subst 11357 11353 11295 11383 11385
+ 10931 8
+ 5 11365
= 11387 11388
spec 11371 1 11372
spec 11389 11345 11390
subst 11352 11354 11296 11386 11391
+ 10915 11043
+ 10914 11393
+ 11289 11046
+ 10931 11395
= 11396 11365
= 11395 1
+ 5122 117
+ 10913 11399
+ 1 11400
+ 273 11401
+ 927 132
+ 10930 11403
+ 5 11404
+ 6511 11405
= 11406 1
+ 273 11400
+ 1 11408
+ 6511 11404
+ 5 11410
= 11411 8
= 11410 1
+ 273 11399
+ 10913 11414
+ 6511 11403
+ 10930 11416
= 11417 10949
+ 6511 10956
+ 927 10965
= 11419 11420
+ 7318 8
+ 7318 1
+ 5 11423
= 11422 11424
all 11425
spec 34 273 1744
spec 11426 5122 11427
spec 11421 117 11428
refl 11415
law 11430
subst 11418 11414 11344 11429 11431
+ 6511 10949
+ 10930 10965
= 11433 11434
spec 11426 10913 11427
spec 11435 11399 11436
subst 11413 11415 11345 11432 11437
refl 11409
law 11439
subst 11412 11408 11345 11438 11440
+ 6511 8
+ 5 10965
= 11442 11443
spec 11426 1 11427
spec 11444 11400 11445
subst 11407 11409 11346 11441 11446
+ 117 11043
+ 273 11448
+ 132 11046
+ 6511 11450
= 11451 10965
= 11450 1
+ 117 11042
+ 1 11454
+ 132 11045
+ 5 11456
= 11457 8
= 11456 1
+ 117 5122
+ 10913 11460
+ 132 927
+ 10930 11462
= 11463 10949
spec 4010 5122 4011
refl 11461
law 11466
subst 11464 11460 11399 11465 11467
+ 132 10949
+ 10930 133
= 11469 11470
+ 272 8
+ 5 1334
= 11472 11473
all 11474
spec 34 117 1744
spec 11475 10913 11476
spec 11471 5122 11477
subst 11459 11461 11400 11468 11478
refl 11455
law 11480
subst 11458 11454 11400 11479 11481
spec 11475 1 11476
spec 6064 11042 11483
subst 11453 11455 11401 11482 11484
refl 11449
law 11486
subst 11452 11448 11401 11485 11487
+ 11289 1
+ 6511 133
= 11489 11490
+ 7318 5
+ 11492 1
= 11493 11422
all 11494
spec 23 273 1744
spec 11495 117 11496
spec 11491 11043 11497
subst 11398 11449 11402 11488 11498
subst 11398 11402 11346 11447 11499
refl 11394
law 11501
subst 11397 11393 11346 11500 11502
+ 11290 1
+ 10931 11489
= 11504 11505
spec 10974 10915 10975
spec 11506 11043 11507
subst 11343 11394 11347 11503 11508
subst 11343 11347 11296 11392 11509
refl 11339
law 11511
subst 11342 11338 11296 11510 11512
+ 11291 1
+ 17 11504
= 11514 11515
spec 10986 10916 10987
spec 11516 11043 11517
subst 11293 11339 11297 11513 11518
subst 11293 11297 10920 11337 11519
+ 10917 9684
+ 11291 10905
= 11522 11514
= 10905 1
* 11035 1
* 11039 5
= 11526 1
* 11034 1
+ 55 11528
* 11038 5
+ 238 11530
= 11531 1
+ 1 11528
+ 5 11530
= 11534 8
= 11530 1
+ 5175 1273
* 10929 5
+ 11538 3083
= 11539 1
+ 10913 1273
+ 10930 3083
= 11542 10949
= 1635 3366
spec 66 272 1744
spec 11544 1 11545
refl 11541
law 11547
subst 11543 1273 5122 11546 11548
+ 1 3083
= 11539 11550
= 11538 1
* 132 5122
* 272 927
= 11554 1
* 3833 272
* 273 1
* 5 1273
= 11557 11558
spec 85 132 3494
spec 11559 272 11560
* 1418 272
* 3075 589
= 11563 3366
spec 5123 1 5124
refl 11562
law 11566
subst 11564 1418 3833 11565 11567
= 1 11563
spec 7245 1 7246
spec 5160 272 11570
subst 11569 11562 11553 11571 11567
subst 11555 11562 11556 11568 11572
subst 11555 11556 10913 11561 11573
* 272 3083
= 11575 1273
refl 5176
law 11577
subst 11576 1273 5122 11546 11578
* 10929 1
* 272 1635
= 11580 11581
spec 7245 272 7246
spec 11582 1 11583
subst 11552 5176 11553 11579 11584
subst 11552 11553 10913 11574 11585
refl 11537
law 11587
subst 11551 5175 10913 11586 11588
subst 11540 11541 11042 11549 11589
* 11038 1
+ 11580 1635
= 11591 11592
* 11197 1
* 10968 1
+ 11595 59
= 11594 11596
all 11597
spec 80 5131 1744
spec 11598 272 11599
spec 11593 1 11600
subst 11536 11537 11042 11590 11601
refl 11533
law 11603
subst 11535 11528 11042 11602 11604
+ 1 11530
= 11531 11606
refl 11529
law 11608
subst 11607 55 1 2926 11609
subst 11532 11533 11043 11605 11610
* 11039 1
+ 55 11591
= 11612 11613
spec 4001 11034 4002
spec 11614 1 11615
subst 11527 11529 11043 11611 11616
= 10905 64
subst 11618 9089 11035 11272 10908
subst 11524 11525 11043 11617 11619
refl 11521
law 11621
subst 11523 9684 11043 11620 11622
+ 1 10905
= 10911 11624
= 10902 1
= 10902 4009
= 10901 1
= 10901 70
refl 10895
law 11630
subst 11629 9089 11035 11272 11631
subst 11628 11069 10924 11114 11632
refl 10896
law 11634
subst 11627 10895 10924 11633 11635
subst 11626 10952 10917 10990 11636
+ 10896 9684
refl 11638
law 11639
subst 11625 10896 10917 11637 11640
subst 10912 11521 11288 11623 11641
subst 10912 11288 10920 11520 11642
subst 10912 10920 10889 11287 11643
subst 10904 9684 17 10910 11644
subst 10894 10896 589 10900 11645
mp 10890 10891 11646
intro 11647
mp 10887 1744 11648
intro 11649
gen 11650
mp 10881 1744 11651
intro 11652
dne 11653
mp 10878 1744 11654
intro 11655
gen 11656
mp 542 10873 11657
intro 11658
dne 11659
mp 556 10867 11660
intro 11661
intro 11662
intro 11663
gen 11664
gen 11665
gen 11666
gen 11667
gen 11668
mp 566 10860 11669
intro 11670
+ 5117 17
* 743 11672
+ 117 11673
= 11674 1
* 1 3821
* 1 4530
* 117 117
* 17 11678
* 1 11679
+ 17 4530
+ 5 11681
+ 11680 11682
+ 11677 11683
+ 11676 11684
+ 64 11685
* 5 11672
+ 11687 117
* 11688 638
+ 11689 17
= 1 11690
= 11690 1
+ 11680 11681
+ 11677 11693
+ 11676 11694
+ 64 11695
+ 11696 5
* 5 3826
* 132 132
* 117 11699
* 5 11700
+ 117 5127
+ 11701 11702
+ 5128 11703
+ 11698 11704
+ 3469 11705
+ 11706 17
= 11707 1
+ 11695 5
+ 64 11709
+ 11705 17
+ 3469 11711
+ 3469 1
= 11712 11713
= 11711 1
+ 11694 5
+ 11676 11716
+ 11704 17
+ 11698 11718
+ 11698 1
= 11719 11720
= 11718 1
+ 11693 5
+ 11677 11723
+ 11703 17
+ 5128 11725
+ 5128 1
= 11726 11727
= 11725 1
+ 11681 5
+ 11680 11730
+ 11702 17
+ 11701 11732
+ 11701 1
= 11733 11734
= 11732 1
+ 5 4530
+ 17 11737
+ 117 25
+ 17 118
= 11739 11740
spec 6065 5 6066
spec 11741 4530 11742
+ 4530 5
+ 17 11744
+ 5127 17
+ 117 11746
= 11747 118
+ 5127 1
+ 1 5127
= 11749 11750
spec 15 4530 1744
spec 11751 5 11752
refl 11745
law 11754
subst 11748 11744 11737 11753 11755
+ 11702 1
+ 117 11749
= 11757 11758
spec 6083 4530 6084
spec 11759 5 11760
subst 11736 11745 11738 11756 11761
subst 11736 11738 11682 11743 11762
refl 11731
law 11764
subst 11735 11730 11682 11763 11765
+ 11703 1
+ 11701 11757
= 11767 11768
* 272 272
* 132 11770
* 17 11771
+ 11772 5
+ 11773 1
+ 11772 8
= 11774 11775
all 11776
spec 23 11680 1744
spec 11777 11681 11778
spec 11769 5 11779
subst 11729 11731 11683 11766 11780
refl 11724
law 11782
subst 11728 11723 11683 11781 11783
+ 11704 1
+ 5128 11767
= 11785 11786
* 17 5131
+ 11788 5
+ 11789 1
+ 11788 8
= 11790 11791
all 11792
spec 23 11677 1744
spec 11793 11693 11794
spec 11787 5 11795
subst 11722 11724 11684 11784 11796
refl 11717
law 11798
subst 11721 11716 11684 11797 11799
+ 11705 1
+ 11698 11785
= 11801 11802
* 17 874
+ 11804 5
+ 11805 1
+ 11804 8
= 11806 11807
all 11808
spec 23 11676 1744
spec 11809 11694 11810
spec 11803 5 11811
subst 11715 11717 11685 11800 11812
refl 11710
law 11814
subst 11714 11709 11685 11813 11815
+ 11706 1
+ 3469 11801
= 11817 11818
+ 11744 1
+ 4530 8
= 11820 11821
all 11822
spec 23 64 1744
spec 11823 11695 11824
spec 11819 5 11825
subst 11708 11710 11686 11816 11826
= 11690 42
= 11689 1
+ 11677 17
+ 64 11830
* 11831 3973
+ 5128 117
+ 3469 11833
* 11834 3975
= 11835 1
+ 64 11676
+ 11837 11694
+ 3469 11698
+ 11839 1
+ 3469 11720
= 11840 11841
spec 11823 11676 11824
spec 11842 11694 11843
* 64 3973
* 11830 3973
+ 11845 11846
* 3469 3975
* 11833 3975
+ 11848 11849
= 11850 1
+ 11837 11846
+ 11839 11849
= 11853 11840
= 11849 1
+ 11677 11680
+ 11856 11681
+ 5128 11701
+ 11858 1
+ 5128 11734
= 11859 11860
spec 11793 11680 11794
spec 11861 11681 11862
* 11677 3973
* 17 3973
+ 11864 11865
* 5128 3975
* 117 3975
+ 11867 11868
= 11869 1
+ 11856 11865
+ 11858 11868
= 11872 11859
= 11868 1
+ 11082 4530
* 117 51
+ 11876 5127
= 11877 11750
spec 53 17 1744
refl 11875
law 11880
subst 11878 11082 17 11879 11881
* 117 309
+ 11876 331
= 11883 11884
* 132 8
+ 3036 1418
= 11886 11887
all 11888
spec 74 17 1744
spec 11889 51 11890
spec 11885 117 11891
subst 11874 11875 11681 11882 11892
refl 11871
law 11894
subst 11873 11865 11681 11893 11895
+ 1 11868
= 11869 11897
= 11867 1
* 11677 51
* 11677 117
+ 11900 11901
* 5128 51
* 5128 132
+ 11903 11904
= 11905 1
+ 11677 11901
+ 5128 11904
= 11908 11727
= 11904 1
* 4530 117
* 1 11911
* 5127 132
* 5 11913
= 11914 59
* 5127 1
* 117 1418
= 11916 11917
all 5953
spec 86 17 1744
spec 11919 117 11920
spec 11918 117 11921
refl 11912
law 11923
subst 11915 11911 11679 11922 11924
* 5128 1
* 5 11916
= 11926 11927
spec 85 4530 3494
spec 11928 117 11929
subst 11910 11912 11680 11925 11930
refl 11907
law 11932
subst 11909 11901 11680 11931 11933
+ 1 11904
= 11905 11935
spec 53 11677 1744
refl 11902
law 11938
subst 11936 11900 11677 11937 11939
subst 11906 11907 11856 11934 11940
* 5128 309
+ 11903 11926
= 11942 11943
* 11788 8
* 11788 5
* 11788 1
+ 11946 11947
= 11945 11948
all 11949
spec 74 11677 1744
spec 11950 51 11951
spec 11944 117 11952
subst 11899 11902 11856 11941 11953
refl 11866
law 11955
subst 11898 11864 11856 11954 11956
subst 11870 11871 11857 11896 11957
* 11833 1
+ 11926 331
= 11959 11960
* 11789 1
+ 11947 59
= 11962 11963
all 11964
spec 80 11677 1744
spec 11965 17 11966
spec 11961 3973 11967
subst 11855 11866 11857 11958 11968
subst 11855 11857 11694 11863 11969
refl 11852
law 11971
subst 11854 11846 11694 11970 11972
+ 1 11849
= 11850 11974
= 11848 1
* 64 51
* 64 117
+ 11977 11978
* 3469 51
* 3469 132
+ 11980 11981
= 11982 1
+ 64 11978
+ 3469 11981
= 11985 11713
* 3469 1
* 5 70
= 11987 11988
spec 85 5 3494
spec 11989 117 11990
refl 11984
law 11992
subst 11986 11978 11676 11991 11993
+ 1 11981
= 11982 11995
spec 53 64 1744
refl 11979
law 11998
subst 11996 11977 64 11997 11999
subst 11983 11984 11837 11994 12000
* 3469 309
+ 11980 11987
= 12002 12003
* 4530 8
* 4530 5
* 4530 1
+ 12006 12007
= 12005 12008
all 12009
spec 74 64 1744
spec 12010 51 12011
spec 12004 117 12012
subst 11976 11979 11837 12001 12013
refl 11847
law 12015
subst 11975 11845 11837 12014 12016
subst 11851 11852 11838 11973 12017
* 11834 1
+ 11987 11959
= 12019 12020
* 11744 1
+ 12007 59
= 12022 12023
all 12024
spec 80 64 1744
spec 12025 11830 12026
spec 12021 3973 12027
subst 11836 11847 11838 12018 12028
subst 11836 11838 11696 11844 12029
* 11831 376
* 11834 638
= 12032 12019
refl 12031
law 12034
subst 12033 376 3973 4032 12035
* 1 638
= 11689 12037
= 11688 1
+ 64 11677
+ 12040 17
+ 3469 5128
+ 12042 1
+ 3469 11727
= 12043 12044
spec 11823 11677 11824
spec 12045 17 12046
= 11688 6031
= 11687 1
* 1 11737
* 5 25
+ 3469 59
= 12051 12052
spec 73 5 11132
spec 12053 4530 12054
= 11687 59
= 11672 1
= 11672 42
spec 3834 17 3835
refl 522
law 12060
subst 12058 426 4530 12059 12061
subst 12057 11744 11737 11753 12062
refl 525
law 12064
subst 12056 522 11737 12063 12065
subst 12049 12050 12040 12055 12066
refl 526
law 12068
subst 12048 525 12040 12067 12069
subst 12039 12041 11831 12047 12070
refl 527
law 12072
subst 12038 526 11831 12071 12073
subst 11829 12031 11832 12036 12074
subst 11829 11832 11696 12030 12075
refl 528
law 12077
subst 11828 527 11696 12076 12078
subst 11692 11697 11686 11827 12079
subst 11691 528 11686 12080 12078
+ 11680 11737
+ 11677 12082
+ 11676 12083
+ 64 12084
+ 17 12085
+ 17 5127
+ 11701 12087
+ 5128 12088
+ 11698 12089
+ 3469 12090
+ 117 12091
= 12092 1
+ 17 12084
+ 64 12094
+ 117 12090
+ 3469 12096
= 12097 11713
= 12096 1
+ 17 12083
+ 11676 12100
+ 117 12089
+ 11698 12102
= 12103 11720
= 12102 1
+ 17 12082
+ 11677 12106
+ 117 12088
+ 5128 12108
= 12109 11727
= 12108 1
+ 11680 11738
+ 117 12087
+ 11701 12113
= 12114 11734
refl 12112
law 12116
subst 12115 11738 11682 11743 12117
+ 117 11734
+ 11701 118
= 12119 12120
spec 6065 11680 6066
spec 12121 11737 12122
subst 12111 12112 11683 12118 12123
refl 12107
law 12125
subst 12110 12106 11683 12124 12126
+ 117 11727
+ 5128 118
= 12128 12129
spec 6065 11677 6066
spec 12130 12082 12131
subst 12105 12107 11684 12127 12132
refl 12101
law 12134
subst 12104 12100 11684 12133 12135
+ 117 11720
+ 11698 118
= 12137 12138
spec 6065 11676 6066
spec 12139 12083 12140
subst 12099 12101 11685 12136 12141
refl 12095
law 12143
subst 12098 12094 11685 12142 12144
+ 117 11713
+ 3469 118
= 12146 12147
spec 6065 64 6066
spec 12148 12084 12149
subst 12093 12095 11686 12145 12150
= 11674 118
= 11673 1
+ 1 1048
+ 51 12154
* 12155 11737
+ 5 5134
+ 51 12157
* 12158 12087
= 12159 1
+ 11676 11856
+ 64 12161
+ 11737 12162
+ 11698 11858
+ 3469 12164
+ 12087 12165
= 12166 1
+ 11680 4530
+ 11677 12168
+ 11676 12169
+ 64 12170
+ 5 12171
+ 11701 5127
+ 5128 12173
+ 11698 12174
+ 3469 12175
+ 17 12176
= 12177 1
+ 5 12170
+ 64 12179
+ 17 12175
+ 3469 12181
= 12182 11713
= 12181 1
+ 5 12169
+ 11676 12185
+ 17 12174
+ 11698 12187
= 12188 11720
= 12187 1
+ 5 12168
+ 11677 12191
+ 17 12173
+ 5128 12193
= 12194 11727
+ 17 11734
+ 11701 25
= 12196 12197
spec 11319 11680 11320
spec 12198 4530 12199
refl 12192
law 12201
subst 12195 12191 12082 12200 12202
+ 17 11727
+ 5128 25
= 12204 12205
spec 11319 11677 11320
spec 12206 12168 12207
subst 12190 12192 12083 12203 12208
refl 12186
law 12210
subst 12189 12185 12083 12209 12211
+ 17 11720
+ 11698 25
= 12213 12214
spec 11319 11676 11320
spec 12215 12169 12216
subst 12184 12186 12084 12212 12217
refl 12180
law 12219
subst 12183 12179 12084 12218 12220
+ 17 11713
+ 3469 25
= 12222 12223
spec 11319 64 11320
spec 12224 12170 12225
subst 12178 12180 12085 12221 12226
+ 4530 12162
+ 5 12228
+ 5127 12165
+ 17 12230
= 12231 25
= 12230 1
+ 4530 12161
+ 64 12234
+ 5127 12164
+ 3469 12236
= 12237 11713
= 12236 1
+ 4530 11856
+ 11676 12240
+ 5127 11858
+ 11698 12242
= 12243 11720
= 12242 1
+ 4530 11680
+ 11677 12246
+ 5127 11701
+ 5128 12248
= 12249 11727
spec 11751 11680 11752
refl 12247
law 12252
subst 12250 12246 12168 12251 12253
+ 5127 11727
+ 5128 11749
= 12255 12256
+ 5131 8
+ 5131 1
+ 5 12259
= 12258 12260
all 12261
spec 34 4530 1744
spec 12262 11677 12263
spec 12257 11680 12264
subst 12245 12247 12169 12254 12265
refl 12241
law 12267
subst 12244 12240 12169 12266 12268
+ 5127 11720
+ 11698 11749
= 12270 12271
spec 12262 11676 12263
spec 12272 11856 12273
subst 12239 12241 12170 12269 12274
refl 12235
law 12276
subst 12238 12234 12170 12275 12277
+ 5127 11713
+ 3469 11749
= 12279 12280
spec 12262 64 12263
spec 12281 12161 12282
subst 12233 12235 12171 12278 12283
refl 12229
law 12285
subst 12232 12228 12171 12284 12286
+ 12087 1
+ 17 11749
= 12288 12289
spec 10986 4530 10987
spec 12290 12162 12291
subst 12167 12229 12172 12287 12292
subst 12167 12172 12085 12227 12293
* 51 11737
* 12154 11737
+ 12295 12296
* 51 12087
* 12157 12087
+ 12298 12299
= 12300 1
+ 11737 12296
+ 12087 12299
= 12303 12288
= 12299 1
+ 11676 11680
+ 12040 12306
+ 11698 11701
+ 12042 12308
= 12309 1
+ 11677 12306
+ 64 12311
+ 5128 12308
+ 3469 12313
= 12314 11713
+ 5128 11720
+ 11698 11727
= 12316 12317
+ 11788 1
+ 5 12319
= 11791 12320
all 12321
spec 34 11677 1744
spec 12322 11676 12323
spec 12318 11680 12324
refl 12312
law 12326
subst 12315 12311 12161 12325 12327
spec 12045 12306 12046
subst 12310 12312 12162 12328 12329
* 1048 11737
+ 12050 12331
* 5 12087
* 5134 12087
+ 12333 12334
= 12335 1
+ 12040 12331
+ 12042 12334
= 12338 12043
= 12334 1
* 1048 5
* 1048 4530
+ 12341 12342
* 5134 17
* 5134 5127
+ 12344 12345
= 12346 1
+ 11676 12342
+ 11698 12345
= 12349 11720
= 12345 1
* 117 4530
* 1 12352
* 132 5127
* 5 12354
= 12355 59
= 12354 1
* 426 117
* 5117 132
= 12359 3833
refl 12358
law 12361
subst 12360 426 4530 12059 12362
= 1 12359
* 5117 1
* 132 331
= 12365 12366
spec 5161 17 5162
spec 12367 117 12368
subst 12364 12358 12352 12369 12362
subst 12357 12358 11911 12363 12370
subst 12357 11911 11679 11922 12371
refl 12353
law 12373
subst 12356 12352 11679 12372 12374
spec 5942 4530 5943
subst 12351 12353 11680 12375 12376
refl 12348
law 12378
subst 12350 12342 11680 12377 12379
+ 1 12345
= 12346 12381
= 12344 1
* 1 153
* 5 151
= 12385 59
refl 12384
law 12387
subst 12386 153 3821 3836 12388
spec 5942 5 5943
subst 12383 12384 11676 12389 12390
refl 12343
law 12392
subst 12382 12341 11676 12391 12393
subst 12347 12348 12306 12380 12394
* 5134 25
+ 12344 5940
= 12396 12397
* 5136 8
* 5136 5
* 5136 1
+ 12400 12401
= 12399 12402
all 12403
spec 74 1048 1744
spec 12404 5 12405
spec 12398 4530 12406
subst 12340 12343 12306 12395 12407
refl 12337
law 12409
subst 12339 12331 12306 12408 12410
+ 1 12334
= 12335 12412
refl 12332
law 12414
subst 12413 12050 12040 12055 12415
subst 12336 12337 12307 12411 12416
* 12157 1
+ 59 5940
= 12418 12419
spec 79 1048 11158
spec 12420 11737 12421
subst 12305 12332 12307 12417 12422
subst 12305 12307 12162 12330 12423
refl 12302
law 12425
subst 12304 12296 12162 12424 12426
+ 1 12299
= 12300 12428
= 12298 1
* 51 4530
+ 238 12431
* 51 5127
+ 2980 12433
= 12434 1
+ 5 12431
+ 17 12433
= 12437 25
spec 56 4530 1744
refl 12436
law 12440
subst 12438 12431 4530 12439 12441
+ 1 12433
= 12434 12443
refl 12432
law 12445
subst 12444 238 5 3989 12446
subst 12435 12436 11737 12442 12447
* 51 25
+ 2980 55
= 12449 12450
* 51 8
+ 238 55
= 12452 12453
all 12454
spec 74 51 1744
spec 12455 5 12456
spec 12451 4530 12457
subst 12430 12432 11737 12448 12458
refl 12297
law 12460
subst 12429 12295 11737 12459 12461
subst 12301 12302 12163 12427 12462
* 12158 1
+ 55 12418
= 12464 12465
spec 4001 12154 4002
spec 12466 11737 12467
subst 12160 12297 12163 12463 12468
subst 12160 12163 12085 12294 12469
* 12155 522
* 12158 11672
= 12472 12464
refl 12471
law 12474
subst 12473 522 11737 12063 12475
* 1 11672
= 11673 12477
= 743 1
+ 12154 51
+ 12157 51
= 12481 1
+ 51 1048
+ 1 12483
+ 5 309
+ 51 8
= 12485 12486
spec 34 1 1744
spec 33 51 12488
spec 12487 1048 12489
+ 1048 51
+ 1 12491
+ 5134 51
+ 5 12493
= 12494 8
+ 5134 1
+ 1 5134
= 12496 12497
spec 15 1048 1744
spec 12498 51 12499
refl 12492
law 12501
subst 12495 12491 12483 12500 12502
+ 12157 1
+ 5 12496
= 12504 12505
spec 22 1048 11028
spec 12506 51 12507
subst 12482 12492 12484 12503 12508
subst 12482 12484 12155 12490 12509
s 12154
= 1 12481
+ 12154 0
s 12513
+ 12157 0
s 12515
= 12516 198
add0 12154
law 12518
refl 12514
law 12520
subst 12517 12513 12154 12519 12521
addS 12154 0
law 12523
subst 12482 12514 12511 12522 12524
refl 12480
law 12526
subst 12512 12480 12511 12525 12527
= 743 198
= 645 1
* 3973 1
* 3975 5
= 12532 1
+ 55 331
+ 238 3036
= 12535 1
+ 1 331
+ 5 3036
= 12538 8
refl 12537
law 12540
subst 12539 331 1048 5946 12541
+ 1 3036
= 12535 12543
refl 12534
law 12545
subst 12544 55 1 2926 12546
subst 12536 12537 12154 12542 12547
spec 3996 1 4003
subst 12533 12534 12154 12548 12549
= 645 64
refl 381
law 12552
subst 12551 376 3973 4032 12553
subst 12530 12531 12154 12550 12554
refl 521
law 12556
subst 12529 381 12154 12555 12557
subst 12479 12511 12480 12528 12558
subst 12479 12480 12155 12510 12559
refl 523
law 12561
subst 12478 521 12155 12560 12562
subst 12153 12471 12156 12476 12563
subst 12153 12156 12085 12470 12564
refl 524
law 12566
subst 12152 523 12085 12565 12567
subst 11675 12086 11686 12151 12568
subst 11675 11686 528 12081 12569
gen 12570
gen 12571
gen 12572
gen 12573
mp 533 11671 12574
intro 12575
imp 500 10441
all 12577
imp 12578 89
all 12579
imp 12580 89
imp 209 12581
all 12582
spec 12582 1 1744
mp 97 12584 3135
intro 12585
imp 380 10441
all 12587
imp 12588 89
all 12589
imp 12590 89
imp 456 12591
imp 12582 12592
all 12593
imp 2822 511
all 12595
imp 12596 89
all 12597
imp 12598 89
imp 102 12599
ind 12582
* 6 117
s 12602
* 12603 1
* 258 0
s 12605
= 12604 12606
imp 12607 89
all 12608
imp 12609 89
imp 2822 12610
all 12611
spec 12597 0 1744
mp 12612 12613 2849
intro 12614
intro 12615
mp 12600 12601 12616
spec 9643 5 9644
mp 107 12618 9646
mp 456 12619 1744
mp 209 1744 12620
= 7 638
imp 12622 89
all 12623
imp 12624 89
* 9120 17
s 12626
= 10451 12627
imp 12628 89
all 12629
imp 12630 89
imp 12625 12631
all 12632
imp 12633 89
all 12634
imp 12635 89
* 461 5
= 12637 10655
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
all 12642
= 118 117
imp 12644 89
all 12645
imp 12646 89
* 591 5
= 12648 10666
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 3717 12655
imp 10594 12656
imp 9118 12657
imp 9115 12658
imp 8669 9168
imp 322 12660
all 12661
* 762 5
s 10691
= 12663 12664
imp 12665 89
all 12666
imp 12667 89
imp 12668 89
all 12669
imp 12670 89
imp 456 12671
imp 9249 12672
imp 12662 12673
imp 9164 12674
all 12675
= 309 596
imp 12677 89
all 12678
imp 12679 89
= 59 767
imp 12681 89
all 12682
imp 12683 89
imp 441 12684
imp 322 12685
all 12686
* 795 5
* 8375 1
s 12689
= 12688 12690
imp 12691 89
all 12692
imp 12693 89
imp 12694 89
all 12695
imp 12696 89
imp 456 12697
imp 452 12698
imp 12687 12699
imp 12680 12700
all 12701
all 12702
spec 477 117 1744
spec 12703 17 12704
spec 12676 17 12705
spec 12659 5 12706
mp 437 12707 1744
mp 448 12708 1744
spec 97 17 1744
mp 12647 12709 12710
mp 817 12711 1744
= 7 640
imp 12713 89
all 12714
imp 12715 89
* 10796 17
s 12717
= 10828 12718
imp 12719 89
all 12720
imp 12721 89
imp 12716 12722
all 12723
imp 12724 89
all 12725
imp 12726 89
= 7 866
imp 12728 89
all 12729
imp 12730 89
* 9393 1
* 9424 17
s 12733
= 12732 12734
imp 12735 89
all 12736
imp 12737 89
imp 12731 12738
all 12739
imp 12740 89
all 12741
imp 12742 89
* 132 12718
+ 12744 17
* 10796 12745
s 12746
= 10828 12747
imp 12748 89
all 12749
imp 12750 89
imp 12716 12751
all 12752
* 17 10655
+ 12754 1
spec 12741 12755 1744
* 795 1
= 12757 5
imp 12758 89
all 12759
imp 12760 89
s 10905
* 10500 12762
* 117 12762
+ 12764 5
* 9120 12765
s 12766
= 1 12747
* 10796 1
s 12769
* 132 12770
+ 12771 1
* 10796 12772
s 12773
* 10798 12770
= 12774 12775
* 9424 1
s 12777
* 5 12778
+ 12779 1
* 9424 12780
s 12781
* 9424 5
s 12783
* 12784 12778
= 12782 12785
all 12786
spec 488 9120 1744
spec 12787 117 12788
spec 12776 5 12789
refl 12767
law 12791
subst 12768 12767 12763 12790 12792
imp 3533 89
* 10798 12718
= 10828 12795
imp 12796 89
all 12797
imp 12798 89
* 9424 272
s 12800
= 12757 12801
imp 12802 89
all 12803
imp 12804 89
* 12801 5
= 12757 12806
imp 12807 89
all 12808
imp 12809 89
imp 12805 12810
= 10748 17
imp 12812 89
all 12813
imp 12814 89
= 10748 69
imp 12816 89
all 12817
imp 12818 89
imp 12815 12819
all 12820
* 198 589
s 12822
spec 342 12823 1744
spec 12821 10500 12824
spec 12811 12762 12825
= 12732 12801
imp 12827 89
all 12828
imp 12829 89
imp 10825 12830
spec 12831 1 1744
spec 214 132 10388
spec 345 1 1744
spec 344 132 12834
mp 12716 12835 1744
mp 8522 12833 12836
mp 12794 12837 1744
mp 3110 12832 12838
mp 10832 12826 12839
mp 12799 1744 12840
intro 12841
* 9424 117
s 12843
* 12801 12844
= 12732 12845
imp 12846 89
all 12847
imp 12848 89
subst 2243 1 132 1744 2292
* 866 767
s 12851
* 12852 1
= 12853 5
imp 12854 89
all 12855
imp 12856 89
* 12762 10500
= 1 12795
* 10798 1
* 1 10798
= 12860 12861
spec 66 10500 1744
spec 12862 12762 12863
refl 12763
law 12865
subst 12859 12763 12858 12864 12866
* 8345 1
= 12868 12718
imp 12869 89
all 12870
imp 12871 89
= 12853 12844
imp 12873 89
all 12874
imp 12875 89
* 12844 5
= 12853 12877
imp 12878 89
all 12879
imp 12880 89
imp 12876 12881
* 1286 800
s 12883
* 12884 1
= 12885 17
imp 12886 89
all 12887
imp 12888 89
= 12885 69
imp 12890 89
all 12891
imp 12892 89
imp 12889 12893
all 12894
spec 342 8316 1744
spec 12895 12762 12896
spec 12882 10500 12897
* 8316 17
= 12899 12762
spec 12870 17 1744
mp 12900 12901 1744
intro 12902
mp 12872 12898 12903
subst 12857 12858 12763 12867 12904
subst 12849 132 1 12850 12905
mp 12799 1744 12906
intro 12907
mp 12794 12842 12908
intro 12909
dne 12910
subst 12761 12763 12767 12793 12911
intro 12912
gen 12913
mp 12753 12756 12914
intro 12915
mp 12743 1744 12916
intro 12917
gen 12918
mp 12640 1744 12919
intro 12920
dne 12921
mp 12727 1744 12922
intro 12923
gen 12924
mp 12643 12712 12925
intro 12926
dne 12927
mp 12636 1744 12928
intro 12929
gen 12930
mp 12580 12621 12931
intro 12932
dne 12933
intro 12934
intro 12935
gen 12936
mp 12594 12617 12937
mp 12583 12586 12938
intro 12939
intro 12940
gen 12941
gen 12942
mp 520 12576 12943
intro 12944
* 17 3787
+ 12946 5
* 117 12947
s 12948
= 12949 1
* 17 17
* 5 12951
* 1 12952
+ 1369 3469
+ 12953 12954
+ 51 12955
s 426
* 12957 3787
= 1 12958
= 12958 1
+ 51 3469
+ 51 1369
* 12961 12962
+ 51 4530
* 12964 3822
= 12965 1
+ 12953 3469
+ 12962 12967
* 5 11679
+ 12969 4530
+ 3822 12970
= 12971 1
+ 1369 12967
+ 51 12973
+ 3821 12970
+ 51 12975
= 12976 309
+ 12969 1
+ 3821 12978
+ 3821 1
+ 12969 12980
= 12979 12981
+ 3826 8
+ 5 3827
= 12983 12984
all 12985
spec 34 1369 1744
spec 12986 12953 12987
spec 12982 3469 12988
refl 12974
law 12990
subst 12977 12973 12955 12989 12991
+ 3822 1
+ 51 12980
= 12993 12994
+ 3997 1
= 12996 12486
all 12997
spec 23 51 1744
spec 12998 1369 12999
spec 12995 12967 13000
subst 12972 12974 12956 12992 13001
* 51 12962
* 3469 12962
+ 13003 13004
* 51 3822
* 4530 3822
+ 13006 13007
= 13008 1
+ 12962 13004
+ 3822 13007
= 13011 12993
= 13007 1
+ 3469 12953
+ 4530 1
+ 1 4530
= 13015 13016
spec 15 3469 1744
spec 13017 12953 13018
* 3469 1369
+ 11980 13020
* 4530 51
* 4530 3821
+ 13022 13023
= 13024 1
+ 3469 13020
+ 4530 13023
= 13027 13015
= 13023 1
* 1 12951
* 5 13030
* 5 11678
* 17 13032
= 13033 1
* 64 12951
spec 11989 12951 11990
* 59 12951
* 69 11678
* 1 11678
= 13038 13039
= 70 1369
spec 66 5 1744
spec 13041 1 13042
refl 13037
law 13044
subst 13040 59 64 13043 13045
= 1 13038
spec 5146 1 5147
spec 84 12951 13048
subst 13047 13037 13031 13049 13045
subst 13034 13037 13035 13046 13050
subst 13034 13035 12953 13036 13051
* 17 1369
* 5 13053
* 117 3821
* 17 13055
= 13056 70
= 13055 1
* 1369 17
* 3821 1
* 5 331
= 13060 13061
spec 85 17 3494
spec 13062 17 13063
* 70 17
* 153 117
= 13066 1048
= 331 1048
spec 66 17 1744
spec 13068 1 13069
refl 13065
law 13071
subst 13067 70 1369 13070 13072
= 1 13066
spec 11919 1 11920
spec 5145 17 13075
subst 13074 13065 13053 13076 13072
subst 13058 13065 13059 13073 13077
subst 13058 13059 13030 13064 13078
refl 13054
law 13080
subst 13057 13053 13030 13079 13081
* 17 331
= 12007 13083
spec 5146 17 5147
spec 13084 1369 13085
subst 13029 13054 13031 13082 13086
subst 13029 13031 12953 13052 13087
refl 13026
law 13089
subst 13028 13020 12953 13088 13090
+ 1 13023
= 13024 13092
spec 53 3469 1744
refl 13021
law 13095
subst 13093 11980 3469 13094 13096
subst 13025 13026 13014 13091 13097
* 4530 309
+ 13022 12007
= 13099 13100
* 5127 8
+ 5130 11916
= 13102 13103
all 13104
spec 74 3469 1744
spec 13105 51 13106
spec 13101 1369 13107
subst 13013 13021 13014 13098 13108
subst 13013 13014 12967 13019 13109
refl 13010
law 13111
subst 13012 13004 12967 13110 13112
+ 1 13007
= 13008 13114
= 13006 1
* 51 51
* 51 1369
+ 13117 13118
* 51 3821
+ 13117 13120
= 13121 1
+ 51 13118
+ 51 13120
= 13124 309
spec 56 1369 1744
refl 13123
law 13127
subst 13125 13118 1369 13126 13128
+ 1 13120
= 13121 13130
spec 56 51 1744
refl 13119
law 13133
subst 13131 13117 51 13132 13134
subst 13122 13123 12962 13129 13135
* 51 309
+ 13117 55
= 13137 13138
spec 12455 51 12456
spec 13139 1369 13140
subst 13116 13119 12962 13136 13141
refl 13005
law 13143
subst 13115 13003 12962 13142 13144
subst 13009 13010 12968 13113 13145
* 12964 1
+ 55 12007
= 13147 13148
spec 4001 3469 4002
spec 13149 12962 13150
subst 12966 13005 12968 13146 13151
subst 12966 12968 12956 13002 13152
* 12961 479
* 12964 3787
= 13155 13147
= 3787 1
+ 1369 51
+ 1 3821
= 12980 13159
spec 15 1369 1744
spec 13160 51 13161
s 1369
= 1 3825
= 3825 1
+ 1369 0
s 13166
= 3847 198
add0 1369
law 13169
refl 13167
law 13171
subst 13168 13166 1369 13170 13172
addS 1369 0
law 13174
subst 13165 13167 13163 13173 13175
refl 13158
law 13177
subst 13164 13158 13163 13176 13178
= 3787 198
refl 479
law 13181
subst 13180 70 1369 13070 13182
subst 13157 13163 13158 13179 13183
subst 13157 13158 12962 13162 13184
refl 13154
law 13186
subst 13156 479 12962 13185 13187
* 1 3787
= 12958 13189
= 12957 1
+ 3469 51
spec 13017 51 13018
s 3469
+ 4530 51
= 1 13195
= 13195 1
+ 3469 0
s 13198
+ 4530 0
s 13200
= 13201 198
add0 3469
law 13203
refl 13199
law 13205
subst 13202 13198 3469 13204 13206
addS 3469 0
law 13208
subst 13197 13199 13194 13207 13209
refl 13192
law 13211
subst 13196 13192 13194 13210 13212
= 12957 198
spec 13068 5 13069
refl 484
law 13216
subst 13214 69 3469 13215 13217
subst 13191 13194 13192 13213 13218
subst 13191 13192 12961 13193 13219
refl 485
law 13221
subst 13190 484 12961 13220 13222
subst 12960 13154 12963 13188 13223
subst 12960 12963 12956 13153 13224
subst 12959 485 12956 13225 13222
+ 12955 51
+ 3821 4530
+ 12969 13228
+ 13229 51
= 13230 1
+ 51 12954
+ 12953 13232
+ 12969 309
+ 51 12978
= 13234 13235
* 17 11700
+ 13237 8
+ 13237 1
+ 5 13239
= 13238 13240
all 13241
spec 34 12953 1744
spec 13242 51 13243
spec 13236 12954 13244
+ 12954 51
+ 12953 13246
+ 13228 51
+ 12969 13248
= 13249 12978
= 13248 1
+ 1369 12961
+ 3821 309
= 13253 12994
spec 12986 51 12987
spec 13254 3469 13255
+ 1369 13192
+ 3821 13195
= 13258 12980
refl 13257
law 13260
subst 13259 13192 12961 13193 13261
+ 13228 1
+ 3821 13015
= 13263 13264
+ 3826 5
+ 13266 1
= 13267 12983
all 13268
spec 23 1369 1744
spec 13269 3469 13270
spec 13265 51 13271
subst 13251 13257 13252 13262 13272
subst 13251 13252 13232 13256 13273
refl 13247
law 13275
subst 13250 13246 13232 13274 13276
+ 13229 1
+ 12969 13263
= 13278 13279
+ 13237 5
+ 13281 1
= 13282 13238
all 13283
spec 23 12953 1744
spec 13284 12954 13285
spec 13280 51 13286
subst 13231 13247 13233 13277 13287
subst 13231 13233 12956 13245 13288
s 12955
= 1 13230
+ 12955 0
s 13292
+ 13229 0
s 13294
= 13295 198
add0 12955
law 13297
refl 13293
law 13299
subst 13296 13292 12955 13298 13300
addS 12955 0
law 13302
subst 13231 13293 13290 13301 13303
refl 13227
law 13305
subst 13291 13227 13290 13304 13306
= 12949 198
= 12948 1
* 1 3469
+ 13310 5
+ 1 13311
* 17 13312
* 5 4530
+ 13314 17
+ 5 13315
* 117 13316
= 13317 1
* 17 13311
+ 70 13319
* 117 13315
+ 153 13321
= 13322 1
+ 1369 13319
+ 3821 13321
= 13325 12980
= 13321 1
* 17 13310
+ 13328 69
* 117 13314
+ 13330 426
= 13331 1
+ 12953 69
+ 12969 426
= 13334 12978
refl 13333
law 13336
subst 13335 69 3469 13215 13337
+ 1 426
= 13331 13339
= 13330 1
* 17 3469
* 1 13342
* 5 12352
= 13344 59
= 12352 1
* 3469 17
spec 13084 17 13085
* 69 17
= 12358 1048
refl 13349
law 13351
subst 13350 69 3469 13215 13352
= 1 12358
* 117 70
= 1225 13355
spec 11919 5 11920
spec 13356 17 13357
subst 13354 13349 13342 13358 13352
subst 13346 13349 13347 13353 13359
subst 13346 13347 12952 13348 13360
refl 13343
law 13362
subst 13345 13342 12952 13361 13363
* 1369 3469
spec 13062 3469 13063
* 70 3469
* 153 4530
= 13368 11677
refl 13367
law 13370
subst 13369 70 1369 13070 13371
= 1 13368
spec 5145 3469 13075
subst 13373 13367 13328 13374 13371
subst 13341 13367 13365 13372 13375
subst 13341 13365 13343 13366 13376
subst 13341 13343 12953 13364 13377
refl 13329
law 13379
subst 13340 13328 12953 13378 13380
subst 13332 13333 12967 13338 13381
+ 13314 1
* 117 13383
+ 13330 331
= 13384 13385
spec 11889 13310 11890
spec 13386 5 13387
subst 13327 13329 12967 13382 13388
refl 13324
law 13390
subst 13326 13319 12967 13389 13391
+ 1 13321
= 13322 13393
refl 13320
law 13395
subst 13394 70 1369 13070 13396
subst 13323 13324 12973 13392 13397
spec 11889 1 11890
spec 11095 13311 13399
subst 13318 13320 12973 13398 13400
subst 13318 12973 12955 12989 13401
= 12948 331
= 12947 1
+ 13311 1
+ 13315 5
= 13406 1
+ 13310 13
+ 13314 8
+ 5 13383
= 13409 13410
* 17 5127
+ 13412 8
+ 13412 1
+ 5 13414
= 13413 13415
all 13416
spec 34 13310 1744
spec 13417 1 13418
spec 13411 5 13419
+ 13310 8
+ 13314 18
= 13422 13383
refl 13421
law 13424
subst 13423 8 13 11277 13425
+ 13315 1
+ 13314 25
= 13427 13428
+ 13412 5
+ 13430 1
= 13431 13413
all 13432
spec 23 13310 1744
spec 13433 5 13434
spec 13429 1 13435
subst 13407 13421 13408 13426 13436
subst 13407 13408 13312 13420 13437
= 12947 13
= 12946 1
* 5 12962
* 17 3822
= 13442 1
+ 5 13310
spec 10414 13310 10415
* 5 1369
+ 11079 13446
* 17 3821
+ 11082 13448
= 13449 1
+ 5 13446
+ 17 13448
= 13452 25
= 13448 1
* 64 17
spec 11989 17 11990
* 59 17
* 69 117
= 13458 1048
refl 13457
law 13460
subst 13459 59 64 13043 13461
= 1 13458
spec 84 17 13048
subst 13463 13457 13446 13464 13461
subst 13454 13457 13455 13462 13465
subst 13454 13455 13310 13456 13466
refl 13451
law 13468
subst 13453 13446 13310 13467 13469
+ 1 13448
= 13449 13471
refl 13447
law 13473
subst 13472 11079 5 5757 13474
subst 13450 13451 13444 13470 13475
spec 11111 1369 11112
subst 13443 13447 13444 13476 13477
subst 13443 13444 13311 13445 13478
= 12946 70
refl 480
law 13481
subst 13480 479 12962 13185 13482
subst 13440 13441 13311 13479 13483
refl 481
law 13485
subst 13439 480 13311 13484 13486
subst 13404 13405 13312 13438 13487
refl 482
law 13489
subst 13403 481 13312 13488 13490
subst 13309 13313 12955 13402 13491
refl 483
law 13493
subst 13308 482 12955 13492 13494
subst 12950 13290 13227 13307 13495
subst 12950 13227 12956 13289 13496
subst 12950 12956 485 13226 13497
gen 13498
gen 13499
gen 13500
mp 489 12945 13501
intro 13502
* 7698 5
* 8316 1
s 13505
= 13504 13506
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
all 13511
imp 13512 89
= 58 272
imp 13514 89
all 13515
spec 9117 198 1744
spec 313 1 1744
mp 313 13517 13518
= 118 132
imp 13520 89
all 13521
imp 13522 89
imp 712 191
imp 8968 13524
spec 2839 17 2840
spec 13525 117 13526
+ 198 5
= 13528 17
spec 498 5 1744
+ 6 17
= 13531 1
+ 51 13
+ 173 5
= 1 13534
= 13534 1
+ 6003 5
= 13537 1
+ 51 18
= 13539 309
refl 12486
law 13541
subst 13540 8 13 11277 13542
+ 6003 1
+ 51 25
= 13544 13545
spec 12998 5 12999
spec 13546 1 13547
subst 13538 12486 13533 13543 13548
= 13534 13
= 173 1
spec 10414 51 10415
= 1 6030
= 6030 1
= 6037 198
add0 5
law 13556
refl 3012
law 13558
subst 13555 3011 5 13557 13559
addS 5 0
law 13561
subst 13554 3012 6 13560 13562
refl 3006
law 13564
subst 13553 3006 6 13563 13565
subst 13551 3006 3997 13552 13566
refl 7
law 13568
subst 13550 6 3997 13567 13569
subst 13536 12996 13533 13549 13570
subst 13535 7 13533 13571 13569
+ 309 5
spec 12998 1 12999
spec 12997 5 13574
= 13531 42
refl 13528
law 13577
subst 13576 198 309 3032 13578
subst 13532 13573 13533 13575 13579
subst 13532 13533 7 13572 13580
subst 13532 7 17 1744 13581
mp 13529 13530 13582
intro 13583
mp 500 13527 13584
mp 13523 13585 1744
mp 3717 13519 13586
* 9271 5
s 12868
= 13588 13589
imp 13590 89
all 13591
imp 13592 89
imp 13593 89
all 13594
imp 13595 89
* 7698 1
* 7697 7697
* 7697 13598
s 13599
= 13597 13600
imp 13601 89
all 13602
= 309 7697
imp 13604 89
all 13605
imp 13606 89
spec 424 457 1744
= 309 645
imp 13609 89
all 13610
imp 13611 89
imp 322 13612
imp 10602 13613
spec 329 173 1744
spec 13614 272 13615
mp 10598 13616 10633
mp 9164 13617 1744
mp 13607 13608 13618
* 640 767
s 13620
* 13621 5
s 12853
= 13622 13623
imp 13624 89
all 13625
imp 13626 89
imp 13627 89
all 13628
imp 13629 89
* 638 9270
* 3747 13631
+ 13632 5
* 9271 13633
= 13634 13589
imp 13635 89
all 13636
imp 13637 89
* 376 7697
* 1994 13639
+ 13640 1
spec 13628 13641 1744
* 7698 13641
* 8316 13640
s 13644
= 13643 13645
spec 13636 13640 1744
= 13634 1
* 7698 13640
+ 13649 13597
* 9271 13632
+ 13651 13588
= 13652 1
+ 13649 13600
* 9270 9270
* 9270 13655
s 13656
+ 13651 13657
= 13658 1
* 590 13640
s 13660
+ 13649 13661
* 8254 13632
s 13663
+ 13651 13664
= 13665 1
+ 7698 590
* 13667 13640
s 13668
+ 9271 8254
* 13670 13632
s 13671
* 1 13632
s 13673
= 13672 13674
= 1 8345
= 8345 1
+ 376 173
* 13678 589
s 13679
+ 638 376
* 13681 596
s 13682
= 13683 1
+ 7697 590
s 13685
= 1 13670
+ 9271 1
+ 9270 1
s 13689
= 13688 13690
spec 11 7697 1744
spec 13691 590 13692
refl 13667
law 13694
subst 13687 13667 13686 13693 13695
= 13683 198
* 13681 1
+ 648 381
= 13698 13699
+ 640 5
* 13701 1
+ 9868 59
= 13702 13703
all 13704
spec 80 376 1744
spec 13705 173 13706
spec 13700 589 13707
refl 13680
law 13709
subst 13697 13679 13685 13708 13710
subst 13684 13686 13667 13696 13711
s 3484
= 8345 13713
+ 376 17
s 13715
= 1 13681
addS 376 17
law 13718
refl 13678
law 13720
subst 13717 13678 13716 13719 13721
= 640 198
+ 638 117
= 1 13724
refl 13715
law 13726
subst 13725 13715 132 1744 13727
refl 638
law 13729
subst 13723 132 13715 13728 13730
subst 11248 13716 13678 13722 13731
refl 8316
law 13733
subst 13714 638 13678 13732 13734
subst 13677 13680 13667 13712 13735
subst 13676 8316 13667 13736 13734
refl 13669
law 13738
subst 13675 13667 8316 13737 13739
+ 13649 13660
s 13741
+ 13651 13663
s 13743
= 13744 198
= 1 13671
* 13670 1
* 9271 1
* 8254 1
+ 13748 13749
= 13747 13750
+ 13621 5
* 13752 1
* 13621 1
+ 13754 59
= 13753 13755
all 13756
spec 80 7698 1744
spec 13757 590 13758
spec 13751 13640 13759
refl 13668
law 13761
subst 13746 13668 13741 13760 13762
refl 13742
law 13764
subst 13745 13741 13668 13763 13765
addS 13649 13660
law 13767
subst 13666 13742 13669 13766 13768
subst 13666 13669 13645 13740 13769
+ 13651 198
= 13658 13771
= 1 13663
= 13663 1
* 173 1994
* 589 13639
* 13775 13776
* 596 13631
* 1 13778
= 13779 13656
* 376 3747
= 1 13781
= 13781 1
* 173 5
* 376 13784
* 376 17
* 638 13786
= 13787 648
refl 13785
law 13789
subst 13788 13784 589 1744 13790
+ 13314 3821
+ 3469 13792
+ 5 13793
= 1 13787
= 13787 1
+ 5 3469
* 3973 13797
* 3975 11681
= 13799 1
+ 13797 13792
+ 11681 1
+ 17 13015
= 13802 13803
spec 10986 3469 10987
spec 13804 13792 13805
* 51 13797
* 117 13797
+ 13807 13808
* 51 11681
* 132 11681
+ 13810 13811
= 13812 1
+ 13797 13808
+ 11681 13811
= 13815 13802
= 13811 1
+ 3821 13314
spec 3829 13314 3830
* 117 3469
+ 153 13820
* 132 4530
+ 151 13822
= 13823 1
+ 3821 13820
+ 3826 13822
= 13826 3827
= 13822 1
* 5 426
* 17 5117
= 13830 70
refl 13829
law 13832
subst 13831 426 4530 12059 13833
* 3821 17
spec 5142 17 5148
* 153 17
* 151 117
= 13838 1048
refl 13837
law 13840
subst 13839 153 3821 3836 13841
= 1 13838
spec 5157 17 5163
subst 13843 13837 13820 13844 13841
subst 13828 13837 13835 13842 13845
subst 13828 13835 13829 13836 13846
subst 13828 13829 13314 13834 13847
refl 13825
law 13849
subst 13827 13820 13314 13848 13850
+ 1 13822
= 13823 13852
refl 13821
law 13854
subst 13853 153 3821 3836 13855
subst 13824 13825 13818 13851 13856
* 132 25
+ 151 1418
= 13858 13859
* 272 8
+ 3075 1273
= 13861 13862
all 13863
spec 74 117 1744
spec 13864 5 13865
spec 13860 3469 13866
subst 13817 13821 13818 13857 13867
subst 13817 13818 13792 13819 13868
refl 13814
law 13870
subst 13816 13808 13792 13869 13871
+ 1 13811
= 13812 13873
= 13810 1
* 51 3469
+ 238 13876
+ 2980 12431
= 13878 1
+ 5 13876
+ 17 12431
= 13881 25
spec 56 3469 1744
refl 13880
law 13884
subst 13882 13876 3469 13883 13885
+ 1 12431
= 13878 13887
refl 13877
law 13889
subst 13888 238 5 3989 13890
subst 13879 13880 13797 13886 13891
spec 12451 3469 12457
subst 13875 13877 13797 13892 13893
refl 13809
law 13895
subst 13874 13807 13797 13894 13896
subst 13813 13814 13801 13872 13897
spec 3996 13797 4003
subst 13800 13809 13801 13898 13899
subst 13800 13801 13794 13806 13900
* 3973 13784
* 3975 13786
= 13903 3994
= 13786 1
* 6003 5
* 3973 17
= 13907 1
+ 238 69
+ 2980 426
= 13910 1
+ 5 69
+ 17 426
= 13913 25
refl 13912
law 13915
subst 13914 69 3469 13215 13916
= 13910 13339
refl 13909
law 13919
subst 13918 238 5 3989 13920
subst 13911 13912 13797 13917 13921
= 12531 12534
spec 4001 17 4002
spec 13923 5 13924
subst 13908 13909 13797 13922 13925
= 13786 1369
refl 13784
law 13928
subst 13927 173 6003 6048 13929
subst 13905 13906 13797 13926 13930
refl 13902
law 13932
subst 13904 13784 13797 13931 13933
* 1 13786
= 13787 13935
subst 13936 376 3973 4032 13790
subst 13796 13902 13798 13934 13937
subst 13796 13798 13794 13901 13938
subst 13795 13785 13794 13939 13790
* 6003 3970
+ 17 3826
* 3973 13942
= 13943 1
+ 3469 13314
+ 3970 13945
+ 4530 13412
+ 13942 13947
= 13948 1
+ 3821 13945
+ 5 13950
+ 3826 13947
+ 17 13952
= 13953 25
= 13952 1
+ 3469 13818
+ 3826 13412
+ 4530 13957
= 13958 13015
refl 13956
law 13960
subst 13959 13818 13792 13819 13961
+ 3826 13015
+ 4530 3827
= 13963 13964
+ 874 8
+ 874 1
+ 5 13967
= 13966 13968
all 13969
spec 34 3821 1744
spec 13970 3469 13971
spec 13965 13314 13972
subst 13955 13956 13793 13962 13973
refl 13951
law 13975
subst 13954 13950 13793 13974 13976
+ 13942 1
+ 17 3827
= 13978 13979
spec 10986 3821 10987
spec 13980 13945 13981
subst 13949 13951 13794 13977 13982
* 51 3970
* 17 3970
+ 13984 13985
* 51 13942
* 117 13942
+ 13987 13988
= 13989 1
+ 3970 13985
+ 13942 13988
= 13992 13978
= 13988 1
+ 69 13448
* 117 3826
+ 426 13996
= 13997 1
+ 3469 13448
+ 4530 13996
= 14000 13015
= 13996 1
* 3469 117
spec 13084 117 13085
* 426 132
= 14005 3833
refl 13458
law 14007
subst 14006 69 3469 13215 14008
= 1 14005
spec 13356 117 13357
subst 14010 13458 13448 14011 14008
subst 14002 13458 14003 14009 14012
subst 14002 14003 13314 14004 14013
refl 13999
law 14015
subst 14001 13448 13314 14014 14016
+ 1 13996
= 13997 14018
refl 13995
law 14020
subst 14019 69 3469 13215 14021
subst 13998 13999 13945 14017 14022
* 117 25
+ 426 331
= 14024 14025
spec 11889 5 11890
spec 14026 3821 14027
subst 13994 13995 13945 14023 14028
refl 13991
law 14030
subst 13993 13985 13945 14029 14031
+ 1 13988
= 13989 14033
= 13987 1
+ 238 13120
* 51 3826
+ 2980 14037
= 14038 1
+ 5 13120
+ 17 14037
= 14041 25
spec 56 3821 1744
refl 14040
law 14044
subst 14042 13120 3821 14043 14045
+ 1 14037
= 14038 14047
refl 14036
law 14049
subst 14048 238 5 3989 14050
subst 14039 14040 3970 14046 14051
spec 12451 3821 12457
subst 14035 14036 3970 14052 14053
refl 13986
law 14055
subst 14034 13984 3970 14054 14056
subst 13990 13991 13946 14032 14057
spec 13923 3970 13924
subst 13944 13986 13946 14058 14059
subst 13944 13946 13794 13983 14060
* 6003 1994
* 3973 3747
= 14063 12531
refl 14062
law 14065
subst 14064 1994 3970 4036 14066
* 1 3747
= 13781 14068
refl 13775
law 14070
subst 14069 173 6003 6048 14071
subst 13783 14062 13941 14067 14072
subst 13783 13941 13794 14061 14073
subst 13783 13794 13785 13940 14074
subst 13783 13785 7697 13791 14075
subst 13782 13775 7697 14076 14071
* 9270 1
= 14078 13656
= 1 13778
= 13778 1
* 589 376
* 14082 7697
* 596 638
* 14084 9270
* 1 9270
= 14085 14086
spec 3485 376 3486
refl 14083
law 14089
subst 14087 14082 7697 14088 14090
= 1 14085
* 14084 1
* 596 648
= 14093 14094
spec 3513 376 3514
spec 14095 7697 14096
subst 14092 14083 13776 14097 14090
subst 14081 14083 13598 14091 14098
refl 13776
law 14100
subst 14080 13776 13598 14099 14101
refl 13599
law 14103
subst 14079 13598 13776 14102 14104
subst 13780 7697 13775 14077 14105
* 3747 1
* 8254 14107
* 13781 1714
= 14108 14109
* 8300 59
* 645 2164
= 14111 14112
all 14113
* 6632 59
* 1021 70
= 14115 14116
all 14117
all 14118
spec 432 173 1744
spec 14119 589 14120
spec 14114 1994 14121
spec 14110 13639 14122
subst 13774 13777 13599 14106 14123
refl 13660
law 14125
subst 13773 13660 13599 14124 14126
refl 13654
law 14128
subst 13772 13599 13660 14127 14129
subst 13659 13662 13645 13770 14130
+ 13651 1
= 13652 14132
refl 13650
law 14134
subst 14133 13597 13600 1744 14135
subst 13653 13654 13645 14131 14136
+ 13632 1
* 9271 14138
+ 13651 13748
= 14139 14140
* 13621 8
+ 13622 13754
= 14142 14143
all 14144
spec 74 7698 1744
spec 14145 13640 14146
spec 14141 1 14147
subst 13648 13650 13645 14137 14148
mp 13646 13647 14149
intro 14150
mp 13638 13642 14151
intro 14152
mp 13630 1744 14153
intro 14154
gen 14155
mp 13603 13619 14156
intro 14157
dne 14158
mp 13596 1744 14159
intro 14160
gen 14161
mp 13516 13587 14162
intro 14163
dne 14164
mp 13513 1744 14165
intro 14166
gen 14167
mp 455 1744 14168
intro 14169
dne 14170
intro 14171
intro 14172
intro 14173
intro 14174
gen 14175
gen 14176
gen 14177
gen 14178
mp 478 13503 14179
intro 14180
* 5117 69
= 14182 1
* 117 83
* 117 69
* 132 14185
= 14186 1
* 117 11988
* 151 153
= 1 14189
spec 5157 70 5163
refl 428
law 14192
subst 14190 428 14188 14191 14193
= 14186 1418
= 14185 1
* 17 153
= 1 14197
= 14197 1
= 14197 70
refl 11988
law 14201
subst 14200 70 1369 13070 14202
subst 14199 13446 13310 13467 14203
subst 14198 11988 13310 14204 14202
* 17 64
= 13820 1
* 1 69
= 13829 59
refl 14208
law 14210
subst 14209 69 3469 13215 14211
* 1369 5
spec 13062 5 13063
* 70 5
= 13837 1369
refl 14215
law 14217
subst 14216 70 1369 13070 14218
= 1 13837
spec 5145 5 13075
subst 14220 14215 14206 14221 14218
subst 14207 14215 14213 14219 14222
subst 14207 14213 14208 14214 14223
subst 14207 14208 13310 14212 14224
= 14185 331
refl 83
law 14227
subst 14226 59 64 13043 14228
subst 14196 14206 13310 14225 14229
subst 14196 13310 11988 14205 14230
refl 14184
law 14232
subst 14195 83 11988 14231 14233
subst 14187 14188 428 14194 14234
spec 12367 59 12368
subst 14183 14184 428 14235 14236
gen 14237
gen 14238
gen 14239
gen 14240
mp 433 14181 14241
intro 14242
spec 415 1 1744
mp 322 14244 1744
* 173 1
* 17 12951
s 14247
= 14246 14248
imp 14249 89
all 14250
imp 14251 89
s 59
* 6 14253
= 14254 419
spec 14250 14253 1744
s 64
* 198 14257
* 1 1
* 1 14259
s 14260
= 14258 14261
subst 1819 5 198 1744 1821
* 6 5
s 14264
* 7933 14265
= 14266 1
+ 14259 14260
+ 14259 14268
+ 14259 14269
+ 1 14270
+ 1 14271
+ 1 14272
+ 51 14273
+ 51 14274
* 198 198
* 198 14276
s 14277
* 6 6
* 6 14279
s 14280
= 1 14281
= 14281 1
+ 14274 51
+ 417 418
+ 417 14285
+ 417 14286
+ 5 14287
+ 5 14288
+ 5 14289
+ 51 14290
+ 14291 51
= 14292 1
+ 14273 51
+ 51 14294
+ 14290 51
+ 51 14296
= 14297 309
= 14296 1
+ 51 14272
+ 1 14300
spec 12487 14272 12489
+ 14272 51
+ 1 14303
+ 14289 51
+ 5 14305
= 14306 8
= 14305 1
+ 51 14271
+ 1 14309
spec 12487 14271 12489
+ 14271 51
+ 1 14312
+ 14288 51
+ 5 14314
= 14315 8
= 14314 1
+ 51 14270
+ 1 14318
spec 12487 14270 12489
+ 14270 51
+ 1 14321
+ 14287 51
+ 5 14323
= 14324 8
= 14323 1
+ 51 14269
+ 14259 14327
+ 417 309
+ 417 1
+ 51 14330
= 14329 14331
+ 12951 8
+ 12951 1
+ 5 14334
= 14333 14335
all 14336
spec 34 14259 1744
spec 14337 51 14338
spec 14332 14269 14339
+ 14269 51
+ 14259 14341
+ 14286 51
+ 417 14343
= 14344 14330
= 14343 1
+ 51 14268
+ 14259 14347
spec 14332 14268 14339
+ 14268 51
+ 14259 14350
+ 14285 51
+ 417 14352
= 14353 14330
= 14352 1
+ 51 14260
+ 14259 14356
spec 14332 14260 14339
+ 14260 51
+ 14259 14359
+ 418 51
+ 417 14361
= 14362 14330
+ 418 1
+ 1 418
= 14364 14365
spec 15 14260 1744
spec 14366 51 14367
refl 14360
law 14369
subst 14363 14359 14356 14368 14370
+ 14285 1
+ 417 14364
= 14372 14373
+ 12951 5
+ 14375 1
= 14376 14333
all 14377
spec 23 14259 1744
spec 14378 14260 14379
spec 14374 51 14380
subst 14355 14360 14357 14371 14381
subst 14355 14357 14347 14358 14382
refl 14351
law 14384
subst 14354 14350 14347 14383 14385
+ 14286 1
+ 417 14372
= 14387 14388
spec 14378 14268 14379
spec 14389 51 14390
subst 14346 14351 14348 14386 14391
subst 14346 14348 14327 14349 14392
refl 14342
law 14394
subst 14345 14341 14327 14393 14395
+ 14287 1
+ 417 14387
= 14397 14398
spec 14378 14269 14379
spec 14399 51 14400
subst 14326 14342 14328 14396 14401
subst 14326 14328 14318 14340 14402
refl 14322
law 14404
subst 14325 14321 14318 14403 14405
+ 14288 1
+ 5 14397
= 14407 14408
spec 22 14270 11028
spec 14409 51 14410
subst 14317 14322 14319 14406 14411
subst 14317 14319 14309 14320 14412
refl 14313
law 14414
subst 14316 14312 14309 14413 14415
+ 14289 1
+ 5 14407
= 14417 14418
spec 22 14271 11028
spec 14419 51 14420
subst 14308 14313 14310 14416 14421
subst 14308 14310 14300 14311 14422
refl 14304
law 14424
subst 14307 14303 14300 14423 14425
+ 14290 1
+ 5 14417
= 14427 14428
spec 22 14272 11028
spec 14429 51 14430
subst 14299 14304 14301 14426 14431
subst 14299 14301 14274 14302 14432
refl 14295
law 14434
subst 14298 14294 14274 14433 14435
+ 14291 1
+ 51 14427
= 14437 14438
spec 12998 14273 12999
spec 14439 51 14440
subst 14293 14295 14275 14436 14441
s 14274
= 1 14292
+ 14274 0
s 14445
+ 14291 0
s 14447
= 14448 198
add0 14274
law 14450
refl 14446
law 14452
subst 14449 14445 14274 14451 14453
addS 14274 0
law 14455
subst 14293 14446 14443 14454 14456
refl 14284
law 14458
subst 14444 14284 14443 14457 14459
= 14281 198
= 14280 1
+ 1 14259
+ 1 14463
+ 51 14464
* 309 14465
+ 5 417
+ 5 14467
+ 51 14468
* 3997 14469
= 14470 1
+ 1 14269
+ 14465 14472
+ 5 14286
+ 14469 14474
= 14475 1
+ 14464 14472
+ 51 14477
+ 14468 14474
+ 51 14479
= 14480 309
= 14479 1
+ 14463 14472
+ 1 14483
+ 14467 14474
+ 5 14485
= 14486 8
= 14485 1
+ 14259 14472
+ 1 14489
+ 417 14474
+ 5 14491
= 14492 8
+ 417 8
+ 5 14330
= 14494 14495
spec 14337 1 14338
spec 14496 14269 14497
refl 14490
law 14499
subst 14493 14489 14271 14498 14500
+ 14467 1
= 14502 14495
spec 22 14259 11028
spec 14503 14472 14504
subst 14488 14490 14272 14501 14505
refl 14484
law 14507
subst 14487 14483 14272 14506 14508
+ 14468 1
+ 5 14502
= 14510 14511
spec 22 14463 11028
spec 14512 14472 14513
subst 14482 14484 14273 14509 14514
refl 14478
law 14516
subst 14481 14477 14273 14515 14517
+ 14469 1
+ 51 14510
= 14519 14520
spec 12998 14464 12999
spec 14521 14472 14522
subst 14476 14478 14274 14518 14523
* 51 14465
* 1 14465
+ 14525 14526
* 51 14469
* 5 14469
+ 14528 14529
= 14530 1
+ 14465 14526
+ 14469 14529
= 14533 14519
= 14529 1
* 1 14464
+ 52 14536
* 5 14468
+ 11079 14538
= 14539 1
+ 1 14536
+ 5 14538
= 14542 8
= 14538 1
* 1 14463
+ 14259 14545
* 5 14467
+ 417 14547
= 14548 14330
* 5 8
+ 417 59
= 14550 14551
spec 73 1 11132
spec 14552 14259 14553
refl 14546
law 14555
subst 14549 14545 14268 14554 14556
spec 14552 14463 14553
subst 14544 14546 14269 14557 14558
refl 14541
law 14560
subst 14543 14536 14269 14559 14561
+ 1 14538
= 14539 14563
refl 14537
law 14565
subst 14564 52 1 11140 14566
subst 14540 14541 14472 14562 14567
spec 11147 14464 11148
subst 14535 14537 14472 14568 14569
refl 14532
law 14571
subst 14534 14526 14472 14570 14572
+ 1 14529
= 14530 14574
= 14528 1
* 51 14464
+ 13117 14577
* 51 14468
+ 13117 14579
= 14580 1
+ 51 14577
+ 51 14579
= 14583 309
= 14579 1
* 51 14463
+ 55 14586
* 51 14467
+ 238 14588
= 14589 1
+ 1 14586
+ 5 14588
= 14592 8
= 14588 1
* 51 14259
+ 55 14595
* 51 417
+ 238 14597
= 14598 1
+ 1 14595
+ 5 14597
= 14601 8
spec 56 14259 1744
refl 14600
law 14604
subst 14602 14595 14259 14603 14605
+ 1 14597
= 14598 14607
refl 14596
law 14609
subst 14608 55 1 2926 14610
subst 14599 14600 14463 14606 14611
spec 12455 1 12456
spec 12454 14259 14613
subst 14594 14596 14463 14612 14614
refl 14591
law 14616
subst 14593 14586 14463 14615 14617
+ 1 14588
= 14589 14619
refl 14587
law 14621
subst 14620 55 1 2926 14622
subst 14590 14591 14464 14618 14623
spec 12454 14463 14613
subst 14585 14587 14464 14624 14625
refl 14582
law 14627
subst 14584 14577 14464 14626 14628
+ 1 14579
= 14580 14630
refl 14578
law 14632
subst 14631 13117 51 13132 14633
subst 14581 14582 14465 14629 14634
spec 13139 14464 13140
subst 14576 14578 14465 14635 14636
refl 14527
law 14638
subst 14575 14525 14465 14637 14639
subst 14531 14532 14473 14573 14640
spec 4001 1 4002
spec 4000 14465 14642
subst 14471 14527 14473 14641 14643
subst 14471 14473 14274 14524 14644
* 309 14276
* 3997 14279
= 14647 3998
= 14279 1
* 309 309
* 3997 3997
= 14651 1
+ 309 14463
spec 12997 14463 13574
* 1 309
+ 13137 14655
* 51 3997
* 5 3997
+ 14657 14658
= 14659 1
+ 309 14655
+ 3997 14658
= 14662 12996
= 14658 1
+ 52 14259
+ 11079 417
+ 1 417
= 14666 14667
refl 14665
law 14669
subst 14668 52 1 11140 14670
spec 11147 1 11148
subst 14664 14665 14463 14671 14672
refl 14661
law 14674
subst 14663 14655 14463 14673 14675
+ 1 14658
= 14659 14677
= 14657 1
+ 13117 238
= 14680 1
+ 51 55
+ 51 238
= 14683 309
refl 14682
law 14685
subst 14684 55 1 2926 14686
+ 1 238
= 14680 14688
refl 13138
law 14690
subst 14689 13117 51 13132 14691
subst 14681 14682 309 14687 14692
spec 13139 1 13140
subst 14679 13138 309 14693 14694
refl 14656
law 14696
subst 14678 13137 309 14695 14697
subst 14660 14661 14653 14676 14698
spec 4000 309 14642
subst 14652 14656 14653 14699 14700
subst 14652 14653 14465 14654 14701
* 309 198
* 3997 6
= 14704 3998
refl 14703
law 14706
subst 14705 198 309 3032 14707
* 1 6
= 14279 14709
refl 14276
law 14711
subst 14710 198 309 3032 14712
subst 14649 14703 14650 14708 14713
subst 14649 14650 14465 14702 14714
refl 14646
law 14716
subst 14648 14276 14465 14715 14717
* 1 14279
= 14280 14719
refl 14277
law 14721
subst 14720 198 309 3032 14722
subst 14462 14646 14466 14718 14723
subst 14462 14466 14274 14645 14724
refl 14278
law 14726
subst 14461 14277 14274 14725 14727
subst 14283 14443 14284 14460 14728
subst 14283 14284 14275 14442 14729
subst 14282 14278 14275 14730 14727
+ 51 309
+ 51 14463
* 14732 14733
+ 51 3997
+ 51 14467
* 14735 14736
= 14737 1
+ 1 14472
+ 51 14739
+ 14733 14740
+ 5 14474
+ 51 14742
+ 14736 14743
= 14744 1
+ 14463 14740
+ 51 14746
+ 14467 14743
+ 51 14748
= 14749 309
= 14748 1
+ 14259 14740
+ 1 14752
+ 417 14743
+ 5 14754
= 14755 8
= 14754 1
+ 14259 14739
+ 51 14758
+ 417 14742
+ 51 14760
= 14761 309
= 14760 1
spec 14496 14472 14497
subst 14763 14490 14272 14501 14764
refl 14759
law 14766
subst 14762 14758 14272 14765 14767
spec 14332 14739 14339
subst 14757 14759 14300 14768 14769
refl 14753
law 14771
subst 14756 14752 14300 14770 14772
spec 14503 14740 14504
subst 14751 14753 14301 14773 14774
subst 14751 14301 14274 14302 14775
refl 14747
law 14777
subst 14750 14746 14274 14776 14778
+ 14736 1
+ 51 14502
= 14780 14781
spec 12998 14463 12999
spec 14782 14740 14783
subst 14745 14747 14275 14779 14784
* 51 14733
* 309 14733
+ 14786 14787
* 51 14736
* 3997 14736
+ 14789 14790
= 14791 1
+ 14733 14787
+ 14736 14790
= 14794 14780
= 14790 1
+ 1 14268
+ 14733 14797
+ 5 14285
+ 14736 14799
= 14800 1
+ 14463 14797
+ 51 14802
+ 14467 14799
+ 51 14804
= 14805 309
= 14804 1
+ 14259 14797
+ 1 14808
+ 417 14799
+ 5 14810
= 14811 8
spec 14496 14268 14497
refl 14809
law 14814
subst 14812 14808 14472 14813 14815
spec 14503 14797 14504
subst 14807 14809 14739 14816 14817
refl 14803
law 14819
subst 14806 14802 14739 14818 14820
spec 14782 14797 14783
subst 14801 14803 14740 14821 14822
* 1 14733
+ 14786 14824
* 5 14736
+ 14789 14826
= 14827 1
+ 14733 14824
+ 14736 14826
= 14830 14780
= 14826 1
+ 52 14545
+ 11079 14547
= 14834 1
+ 1 14545
+ 5 14547
= 14837 8
refl 14836
law 14839
subst 14838 14545 14268 14554 14840
+ 1 14547
= 14834 14842
refl 14833
law 14844
subst 14843 52 1 11140 14845
subst 14835 14836 14797 14841 14846
spec 11147 14463 11148
subst 14832 14833 14797 14847 14848
refl 14829
law 14850
subst 14831 14824 14797 14849 14851
+ 1 14826
= 14827 14853
= 14789 1
+ 13117 14586
+ 13117 14588
= 14857 1
+ 51 14586
+ 51 14588
= 14860 309
refl 14859
law 14862
subst 14861 14586 14463 14615 14863
= 14857 14619
refl 14856
law 14866
subst 14865 13117 51 13132 14867
subst 14858 14859 14733 14864 14868
spec 13139 14463 13140
subst 14855 14856 14733 14869 14870
refl 14825
law 14872
subst 14854 14786 14733 14871 14873
subst 14828 14829 14798 14852 14874
spec 4000 14733 14642
subst 14796 14825 14798 14875 14876
subst 14796 14798 14740 14823 14877
refl 14793
law 14879
subst 14795 14787 14740 14878 14880
+ 1 14790
= 14791 14882
refl 14788
law 14884
subst 14883 14786 14733 14871 14885
subst 14792 14793 14741 14881 14886
* 14735 1
+ 55 3998
= 14888 14889
spec 4001 309 4002
spec 14890 14733 14891
subst 14738 14788 14741 14887 14892
subst 14738 14741 14275 14785 14893
* 198 1
s 14895
* 14732 14896
* 14735 14265
= 14898 14888
= 14265 1
+ 14463 51
+ 14467 51
= 14902 1
+ 51 14259
+ 1 14904
spec 12487 14259 12489
+ 14259 51
+ 1 14907
+ 417 51
+ 5 14909
= 14910 8
= 14330 14667
spec 15 14259 1744
spec 14912 51 14913
refl 14908
law 14915
subst 14911 14907 14904 14914 14916
spec 14503 51 14504
subst 14903 14908 14905 14917 14918
subst 14903 14905 14733 14906 14919
s 14463
= 1 14902
+ 14463 0
s 14923
+ 14467 0
s 14925
= 14926 198
add0 14463
law 14928
refl 14924
law 14930
subst 14927 14923 14463 14929 14931
addS 14463 0
law 14933
subst 14903 14924 14921 14932 14934
refl 14901
law 14936
subst 14922 14901 14921 14935 14937
= 14265 198
= 14264 1
* 309 1
* 3997 5
= 14942 1
+ 55 14259
+ 238 417
= 14945 14667
refl 14944
law 14947
subst 14946 55 1 2926 14948
spec 4000 1 14642
subst 14943 14944 14463 14949 14950
= 14264 64
refl 14895
law 14953
subst 14952 198 309 3032 14954
subst 14940 14941 14463 14951 14955
refl 14896
law 14957
subst 14939 14895 14463 14956 14958
subst 14900 14921 14901 14938 14959
subst 14900 14901 14733 14920 14960
refl 14897
law 14962
subst 14899 14896 14733 14961 14963
* 1 14265
= 14266 14965
s 198
= 7933 1
+ 309 51
+ 3997 51
= 14970 1
+ 51 3003
+ 51 3006
= 14973 309
refl 14972
law 14975
subst 14974 3003 309 3005 14976
spec 12997 51 13574
subst 14971 14972 14732 14977 14978
s 309
= 1 14970
+ 309 0
s 14982
+ 3997 0
s 14984
= 14985 198
add0 309
law 14987
refl 14983
law 14989
subst 14986 14982 309 14988 14990
addS 309 0
law 14992
subst 14971 14983 14980 14991 14993
refl 14969
law 14995
subst 14981 14969 14980 14994 14996
= 7933 198
refl 14967
law 14999
subst 14998 198 309 3032 15000
subst 14968 14980 14969 14997 15001
subst 14968 14969 14732 14979 15002
* 14967 14896
refl 15004
law 15005
subst 14966 14967 14732 15003 15006
subst 14267 14897 14734 14964 15007
subst 14267 14734 14275 14894 15008
subst 14267 14275 14278 14731 15009
subst 14262 198 5 14263 15010
mp 14255 14256 15011
intro 15012
mp 14252 1744 15013
intro 15014
gen 15015
mp 201 14245 15016
intro 15017
dne 15018
intro 15019
gen 15020
mp 425 14243 15021
intro 15022
spec 203 1 1744
imp 322 1870
spec 194 0 1744
spec 15025 1 15026
mp 322 15027 1744
mp 1869 15028 3119
intro 15029
mp 197 15024 15030
intro 15031
gen 15032
mp 416 15023 15033
intro 15034
imp 403 89
all 15036
= 9664 17
imp 15038 89
all 15039
imp 15040 89
imp 15041 89
imp 693 15042
imp 15043 89
imp 15044 89
all 15045
imp 15046 89
* 198 5
spec 393 15048 1744
spec 15047 17 15049
imp 701 89
all 15051
imp 15052 89
spec 15051 1 1744
imp 9671 701
* 458 1
+ 15056 5
= 15057 589
imp 15058 89
all 15059
imp 15060 89
imp 15061 89
imp 7422 15062
imp 15063 89
imp 15064 7431
all 15065
= 396 596
imp 15067 89
all 15068
imp 15069 89
imp 15070 89
imp 262 15071
imp 15072 89
= 596 264
imp 15074 89
all 15075
imp 15076 89
imp 15077 89
imp 262 15078
imp 15079 89
imp 15073 15080
all 15081
all 15082
spec 407 117 1744
spec 15083 17 15084
spec 15066 5 15085
spec 15055 1 15086
mp 403 15087 1744
mp 271 15054 15088
intro 15089
mp 15053 1744 15090
intro 15091
gen 15092
mp 15037 15050 15093
intro 15094
dne 15095
gen 15096
gen 15097
gen 15098
mp 414 15035 15099
intro 15100
mp 402 1744 9810
intro 15102
dne 15103
mp 262 1744 15104
mp 400 1744 1744
intro 15106
intro 15107
mp 402 1744 15108
intro 15109
dne 15110
spec 541 1 1744
= 1 9823
subst 15113 396 132 1744 9831
subst 3531 396 264 9832 15114
mp 265 15112 15115
intro 15116
mp 543 1744 15117
intro 15118
gen 15119
mp 399 15111 15120
intro 15121
dne 15122
mp 268 15105 15123
intro 15124
intro 15125
gen 15126
gen 15127
gen 15128
gen 15129
mp 408 15101 15130
intro 15131
= 382 173
imp 15133 89
all 15134
imp 15135 89
imp 15136 89
imp 380 15137
imp 15138 89
imp 15139 89
all 15140
imp 15141 89
imp 392 15142
all 15143
+ 14246 5
= 15145 0
imp 15146 89
all 15147
imp 15148 89
imp 15149 89
imp 2806 15150
imp 15151 89
imp 15152 89
all 15153
imp 15154 89
ind 392
+ 58 0
= 15157 0
imp 15158 89
all 15159
imp 15160 89
imp 15161 89
imp 313 15162
imp 15163 89
spec 15153 0 1744
mp 313 1744 13518
* 198 0
+ 15167 0
= 15168 0
spec 15159 0 1744
* 6 0
+ 15171 0
= 15172 1
mul0 198
law 15174
add0 15167
law 15176
subst 15173 15167 0 15175 15177
mp 15169 15170 15178
intro 15179
mp 15161 15166 15180
intro 15181
mp 15164 15165 15182
intro 15183
mp 15155 15156 15184
+ 648 5
= 15186 376
imp 15187 89
all 15188
imp 15189 89
imp 15190 89
imp 12625 15191
imp 15192 89
imp 15193 89
all 15194
imp 15195 89
mp 386 1744 1744
intro 15197
intro 15198
mp 388 1744 15199
intro 15200
dne 15201
+ 9868 5
= 15203 638
imp 15204 89
all 15205
imp 15206 89
imp 15207 89
imp 12716 15208
imp 15209 89
imp 15210 89
all 15211
imp 15212 89
= 6 376
imp 15214 89
= 7636 638
imp 15216 89
all 15217
imp 15218 89
+ 648 173
= 15220 376
imp 15221 89
all 15222
imp 15223 89
imp 15224 89
imp 15219 15225
imp 15226 89
spec 15211 6 1744
imp 13551 89
= 7641 5
imp 15230 89
all 15231
imp 15232 89
imp 15229 15233
imp 2836 15234
spec 215 6 1744
spec 15235 376 15236
mp 8989 15237 1744
mp 15215 15238 1744
mp 15219 1744 15239
+ 381 6
= 15241 173
spec 15222 1 1744
+ 645 173
= 15244 1
s 382
s 9853
= 15247 198
refl 15246
law 15249
subst 15248 382 17 1744 15250
addS 381 5
law 15252
subst 15245 15246 173 15251 15253
mp 15242 15243 15254
intro 15255
mp 15224 15240 15256
intro 15257
mp 15227 15228 15258
intro 15259
mp 15213 1744 15260
intro 15261
+ 648 0
= 15263 376
imp 15264 89
all 15265
imp 15266 89
imp 15267 89
imp 10602 15268
imp 15269 89
spec 15211 0 1744
spec 313 117 1744
mp 10602 1744 15272
* 376 198
+ 15274 0
= 15275 173
spec 15265 198 1744
+ 10293 0
= 15278 1
+ 381 376
= 10135 1
+ 64 1
+ 64 173
= 15282 15283
= 1 638
= 1 173
refl 6
law 15287
subst 15286 6 376 1744 15288
refl 376
law 15290
subst 15285 376 6 15289 15291
+ 58 6
refl 15293
law 15294
subst 15284 6 376 15292 15295
subst 15281 15241 173 15254 15296
mulS 376 1
law 15298
add0 15274
law 15300
subst 15279 15274 15280 15299 15301
subst 15279 15280 173 15297 15302
mp 15276 15277 15303
intro 15304
mp 15267 15273 15305
intro 15306
mp 15270 15271 15307
intro 15308
mp 15213 1744 15309
intro 15310
mp 15215 15262 15311
intro 15312
dne 15313
mp 15213 1744 15314
intro 15315
gen 15316
mp 385 15202 15317
intro 15318
dne 15319
intro 15320
mp 388 1744 10026
intro 15322
dne 15323
mp 380 15321 15324
mp 15196 1744 15325
intro 15326
gen 15327
mp 391 1744 15328
intro 15329
dne 15330
intro 15331
gen 15332
mp 15144 15185 15333
gen 15334
mp 394 15132 15335
intro 15336
= 8 376
imp 15338 89
all 15339
imp 15340 89
imp 15341 361
imp 322 15342
all 15343
imp 15344 365
imp 15345 89
imp 15346 89
imp 322 15347
imp 15348 89
imp 15349 89
all 15350
imp 15351 89
imp 373 15352
all 15353
imp 1550 361
imp 322 15355
all 15356
imp 15357 205
imp 15358 89
imp 15359 89
imp 322 15360
imp 15361 89
imp 15362 89
all 15363
imp 15364 89
ind 373
= 59 173
imp 15367 89
all 15368
imp 15369 89
imp 1550 15370
imp 322 15371
all 15372
imp 107 89
imp 15373 15374
imp 15375 89
imp 15376 89
imp 313 15377
imp 15378 89
spec 15363 198 1744
= 309 0
imp 15381 89
all 15382
imp 15383 89
spec 186 0 1744
imp 113 322
imp 318 15386
all 15387
spec 130 51 1744
spec 15388 1 15389
spec 15387 0 15390
mp 322 15391 1744
mp 1550 15392 1744
mp 15384 15385 15393
intro 15394
dne 15395
intro 15396
intro 15397
gen 15398
mp 15373 1744 15399
mp 107 15400 9646
intro 15401
mp 15376 15166 15402
intro 15403
mp 15379 15380 15404
intro 15405
mp 15365 15366 15406
= 8 638
imp 15408 89
all 15409
imp 15410 89
imp 15411 361
imp 322 15412
all 15413
imp 712 89
imp 15414 15415
imp 15416 89
imp 15417 89
imp 322 15418
imp 15419 89
imp 15420 89
all 15421
imp 15422 89
* 5 173
= 309 15424
imp 15425 89
all 15426
imp 15427 89
* 17 376
= 59 15429
imp 15430 89
all 15431
imp 15432 89
imp 15341 15433
imp 322 15434
all 15435
= 118 15424
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
imp 15436 15441
imp 15442 89
imp 15443 89
imp 15428 15444
imp 15445 89
spec 15421 14709 1744
= 309 173
imp 15448 89
all 15449
imp 15450 89
spec 329 1 1744
spec 328 6 15452
mp 322 15453 1744
spec 313 5 1744
mp 15451 15454 15455
mp 15428 1744 15456
imp 15286 89
= 70 117
imp 15459 89
all 15460
imp 15461 89
= 70 153
imp 15463 89
all 15464
imp 15465 89
imp 15462 15466
spec 342 1 1744
spec 341 5 15468
spec 15467 173 15469
imp 441 493
imp 322 15471
spec 15472 1 1744
mp 322 15473 1744
spec 344 17 12834
spec 214 173 10388
mp 15341 15476 1744
mp 15458 15477 1744
mp 380 15475 15478
mp 357 15474 15479
mp 361 15470 15480
mp 15433 1744 15481
intro 15482
= 64 15424
spec 15431 5 1744
= 1369 15429
subst 2243 1 173 1744 2292
* 1 376
= 381 15488
spec 66 173 1744
spec 15489 5 15490
subst 15486 173 1 15487 15491
mp 15484 15485 15492
intro 15493
mp 15433 1744 15494
intro 15495
mp 15458 15483 15496
intro 15497
dne 15498
intro 15499
intro 15500
gen 15501
mp 15436 1744 15502
= 8 15424
imp 15504 89
all 15505
imp 15506 89
spec 8778 1 8779
spec 10547 14709 15508
mp 126 15509 1744
spec 352 1 1744
spec 351 6 15511
mp 15451 15512 15455
mp 15507 15510 15513
mp 15440 15503 15514
intro 15515
mp 15443 15457 15516
intro 15517
mp 15446 15447 15518
intro 15519
intro 15520
mp 126 1744 1744
intro 15522
intro 15523
mp 366 1744 15524
intro 15525
dne 15526
mp 126 15521 15527
intro 15528
mp 364 1744 1744
intro 15530
intro 15531
mp 366 1744 15532
intro 15533
dne 15534
mp 364 15529 15535
intro 15536
mp 367 1744 1744
intro 15538
intro 15539
mp 369 1744 15540
intro 15541
dne 15542
mp 367 15537 15543
intro 15544
mp 369 1744 8946
intro 15546
dne 15547
mp 322 15545 15548
intro 15549
mp 370 15550 1744
mp 15423 1744 15551
intro 15552
gen 15553
mp 372 1744 15554
intro 15555
dne 15556
intro 15557
gen 15558
mp 15354 15407 15559
gen 15560
mp 375 15337 15561
intro 15562
+ 11082 1
= 15564 69
imp 15565 89
all 15566
imp 15567 89
= 25 11082
imp 15569 89
all 15570
imp 15571 89
= 118 11876
imp 15573 89
all 15574
imp 15575 89
+ 11876 1
= 15577 5
imp 15578 89
all 15579
imp 15580 89
imp 15581 126
imp 15576 15582
spec 10548 11079 10549
spec 15583 59 15584
= 5 11079
spec 10395 11079 10396
= 1 11082
refl 11079
law 15589
subst 15588 11079 5 5757 15590
mp 15586 15587 15591
mp 15572 15585 15592
= 15577 153
imp 15594 89
all 15595
imp 15596 89
imp 322 15597
imp 12647 15598
= 152 3036
imp 15600 89
all 15601
imp 15602 89
imp 113 15603
imp 10594 15604
all 15605
= 3051 153
imp 15607 89
all 15608
imp 15609 89
imp 113 15610
imp 2522 15611
all 15612
all 15613
spec 162 5 1744
spec 15614 5 15615
spec 15606 51 15616
spec 15599 1 15617
mp 8981 15618 8983
mp 322 15619 1744
mp 15568 15593 15620
intro 15621
gen 15622
gen 15623
mp 353 15563 15624
intro 15625
+ 6030 1
= 15627 3006
imp 15628 89
all 15629
imp 15630 89
= 6081 18
imp 15632 89
all 15633
imp 15634 89
imp 15635 1319
all 15636
spec 171 5 1744
spec 15637 1 15638
spec 169 51 15639
= 174 3006
imp 15641 89
all 15642
imp 15643 89
= 15627 173
imp 15645 89
all 15646
imp 15647 89
+ 4008 1
= 15649 376
imp 15650 89
all 15651
imp 15652 89
= 15649 5
imp 15654 89
all 15655
imp 15656 89
imp 2836 15657
imp 15653 15658
+ 4013 1
= 15660 17
imp 15661 89
all 15662
imp 15663 89
= 15660 5
imp 15665 89
all 15666
imp 15667 89
imp 113 15668
imp 15664 15669
all 15670
spec 130 3006 1744
spec 15671 6 15672
spec 15659 3003 15673
= 3006 6
imp 13554 15657
spec 115 3006 1744
spec 15676 6 15677
subst 15286 6 3997 13567 15288
subst 13554 3997 6 15679 13552
mp 15675 15678 15680
mp 15648 15674 15681
= 7 3006
imp 15683 89
all 15684
imp 15685 89
= 742 173
imp 15687 89
all 15688
imp 15689 89
imp 191 2836
imp 15690 15691
spec 6836 198 6837
spec 15692 3003 15693
mp 178 15694 1744
= 198 3003
spec 2998 3003 2999
subst 3007 3003 309 3005 3023
subst 2997 309 3003 15698 3032
mp 15696 15697 15699
mp 15686 15695 15700
mp 15644 15682 15701
mp 15631 15640 15702
intro 15703
gen 15704
gen 15705
mp 346 15626 15706
intro 15707
= 1418 426
imp 15709 89
all 15710
imp 15711 89
* 117 64
= 15713 69
spec 15710 64 1744
* 132 3469
= 15716 1
* 331 5
* 3036 17
= 15719 1369
refl 15718
law 15721
subst 15720 331 17 1744 15722
= 1 15719
spec 5953 5 5954
subst 15724 15718 15713 15725 15722
subst 15717 15718 69 15723 15726
mp 15714 15715 15727
intro 15728
mp 15712 1744 15729
intro 15730
gen 15731
mp 334 1744 15732
intro 15733
dne 15734
intro 15735
gen 15736
gen 15737
gen 15738
mp 343 15708 15739
intro 15740
+ 13117 1
= 15742 69
imp 15743 89
all 15744
imp 15745 89
= 309 13117
imp 15747 89
all 15748
imp 15749 89
= 15742 5
imp 15751 89
all 15752
imp 15753 89
imp 15754 322
imp 15750 15755
spec 15388 13117 15389
spec 15756 59 15757
= 51 13117
imp 1857 322
spec 115 51 1744
spec 15760 13117 15761
= 1 13117
refl 13117
law 15764
subst 15763 13117 51 13132 15765
mp 15759 15762 15766
mp 15750 15758 15767
= 15742 153
imp 15769 89
all 15770
imp 15771 89
imp 322 15772
imp 570 15773
= 10613 3036
imp 15775 89
all 15776
imp 15777 89
imp 113 15778
imp 437 15779
all 15780
spec 10628 5 10629
spec 15781 51 15782
spec 15774 1 15783
mp 318 15784 1744
mp 322 15785 1744
mp 15746 15768 15786
intro 15787
intro 15788
gen 15789
gen 15790
mp 330 15741 15791
intro 15792
imp 102 313
spec 180 0 1744
spec 15794 1 15795
mp 102 15796 2237
gen 15797
mp 314 15793 15798
intro 15799
= 51 245
imp 15801 89
all 15802
imp 15803 89
imp 15804 89
imp 243 15805
imp 15806 89
= 51 264
imp 15808 89
all 15809
imp 15810 89
imp 15811 89
imp 262 15812
imp 15813 89
s 5134
+ 15815 1
= 15816 278
imp 15817 89
all 15818
imp 15819 89
+ 283 5134
= 51 15821
imp 15822 89
all 15823
imp 15824 89
imp 15825 89
imp 15820 15826
imp 15827 89
imp 15814 15828
imp 256 15829
all 15830
all 15831
imp 15807 89
imp 15832 15833
imp 15834 89
imp 15835 89
imp 15807 15836
imp 15837 89
imp 15838 89
all 15839
imp 15840 89
spec 305 51 1744
s 13117
= 237 15843
imp 15844 89
all 15845
imp 15846 89
* 1 15843
+ 15848 51
= 51 15849
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
imp 15847 15854
imp 15855 89
* 173 51
s 15857
= 7 15858
imp 15859 89
all 15860
imp 15861 89
* 1 15858
+ 15863 5
= 51 15864
imp 15865 89
all 15866
imp 15867 89
imp 15868 89
imp 15862 15869
imp 15870 89
+ 3842 1
* 276 51
s 15873
= 15872 15874
imp 15875 89
all 15876
imp 15877 89
* 1 15874
+ 15879 3821
= 51 15880
imp 15881 89
all 15882
imp 15883 89
imp 15884 89
imp 15878 15885
imp 15886 89
imp 15871 15887
imp 256 15888
all 15889
all 15890
imp 15856 89
imp 15891 15892
imp 15893 89
imp 15894 89
imp 15856 15895
imp 15896 89
spec 15839 51 1744
+ 236 0
= 15899 15843
spec 15845 0 1744
= 15899 1
+ 51 51
= 1 15843
= 15843 1
= 1 15903
= 15903 1
+ 51 0
s 15908
= 15909 198
add0 51
law 15911
refl 15909
law 15913
subst 15910 15908 51 15912 15914
addS 51 0
law 15916
subst 15907 15909 236 15915 15917
refl 15903
law 15919
subst 15906 15903 236 15918 15920
= 15843 198
refl 15843
law 15923
subst 15922 13117 51 13132 15924
subst 15905 236 15903 15921 15925
subst 15904 15843 15903 15926 15924
+ 15903 0
add0 15903
law 15929
= 15899 3009
refl 15899
law 15932
subst 15931 236 15903 15921 15933
subst 15902 15928 15903 15930 15934
subst 15902 15903 15843 15927 15935
mp 15900 15901 15936
intro 15937
mp 15847 1744 15938
* 0 15843
+ 15940 51
= 51 15941
spec 15851 0 1744
= 1 15941
= 15941 1
+ 0 51
spec 3 51 1744
= 15941 3003
= 15940 1
* 0 15903
spec 49 15903 1744
= 15940 48
refl 15940
law 15953
subst 15952 15843 15903 15926 15954
subst 15949 15950 0 15951 15955
refl 15941
law 15957
subst 15948 15940 0 15956 15958
subst 15945 15946 51 15947 15959
subst 15944 15941 51 15960 15958
mp 15942 15943 15961
intro 15962
mp 15853 15939 15963
intro 15964
mp 15856 1744 15965
mp 15891 1744 9045
mp 15856 15967 15965
intro 15968
mp 15894 15966 15969
intro 15970
mp 15897 15898 15971
intro 15972
mp 15841 15842 15973
intro 15974
gen 15975
mp 308 15800 15976
intro 15977
imp 122 89
= 226 225
= 225 5102
= 17 117
imp 15981 15982
imp 13523 15983
= 5102 226
= 117 5
imp 15985 15986
imp 1319 15987
all 15988
spec 231 5 1744
spec 15989 17 15990
spec 15984 1 15991
imp 15415 441
spec 211 17 1744
spec 15993 5 15994
mp 15979 15995 1744
mp 452 15992 15996
* 117 6
= 1 15998
refl 225
law 16000
subst 15999 225 226 1744 16001
mp 15980 15997 16002
subst 1819 5 17 16003 1821
mp 37 1744 16004
intro 16005
= 5102 225
imp 16007 6509
imp 137 16008
* 132 198
= 16010 226
= 132 5
imp 16011 16012
imp 8775 16013
all 16014
spec 231 17 1744
spec 16015 5 16016
spec 16009 1 16017
mp 122 16018 1744
mp 227 16019 1744
mp 37 1744 16020
intro 16021
mp 15979 16006 16022
intro 16023
dne 16024
intro 16025
gen 16026
gen 16027
gen 16028
mp 235 15978 16029
intro 16030
= 14709 0
= 132 133
= 1 4018
refl 4016
law 16035
subst 16034 4016 117 4022 16036
subst 16033 0 1 3119 16037
subst 6510 118 17 1744 16038
intro 16039
= 15282 0
= 11713 0
imp 16042 196
spec 223 64 1744
spec 16043 1 16044
+ 3469 5
= 16046 1
= 1 15424
mulS 1 5
law 16049
refl 14709
law 16051
subst 16048 14709 15282 16050 16052
subst 16047 14709 0 1744 16053
mp 16041 16045 16054
mp 196 16040 16055
intro 16056
+ 15998 14709
+ 15998 0
= 16058 16059
+ 1 15424
= 16061 3009
= 15424 0
imp 16062 16063
+ 1 15429
= 16065 13
= 15429 5
imp 16066 16067
all 16068
spec 46 14709 1744
spec 16069 0 16070
spec 16064 15998 16071
* 132 173
+ 16073 15424
= 16074 1
* 118 6
* 6080 173
= 16077 1
* 17 6
* 117 173
= 16080 1
+ 16073 0
= 1 16082
add0 15998
law 16084
refl 16059
law 16086
subst 16083 16059 15998 16085 16087
= 1 16073
refl 15998
law 16090
subst 16089 15998 16079 1744 16091
subst 16081 15998 16059 16088 16092
* 1 173
= 16077 16094
refl 16076
law 16096
subst 16095 118 17 1744 16097
subst 16078 16079 16059 16093 16098
+ 3821 117
+ 64 16100
+ 1 16101
= 1 16077
* 6031 3997
+ 5 132
* 16105 6003
= 16106 1
+ 1 64
+ 16108 16100
+ 13797 1
+ 5 11713
= 16110 16111
spec 22 64 11028
spec 16112 16100 16113
* 1 3997
* 117 3997
+ 16115 16116
* 5 6003
* 132 6003
+ 16118 16119
= 16120 1
+ 16108 16116
+ 13797 16119
= 16123 16110
= 16119 1
+ 117 3821
spec 4010 3821 4011
+ 11876 153
* 132 51
+ 16129 151
= 16130 1
+ 117 153
+ 132 151
= 16133 133
refl 16132
law 16135
subst 16134 153 3821 3836 16136
= 16130 3987
spec 53 117 1744
refl 16128
law 16140
subst 16138 11876 117 16139 16141
subst 16131 16132 16126 16137 16142
* 132 309
+ 16129 1418
= 16144 16145
spec 13864 51 13865
spec 16146 5 16147
subst 16125 16128 16126 16143 16148
subst 16125 16126 16100 16127 16149
refl 16122
law 16151
subst 16124 16116 16100 16150 16152
+ 1 16119
= 16120 16154
= 16118 1
+ 52 64
+ 11079 3469
+ 1 3469
= 16158 16159
refl 16157
law 16161
subst 16160 52 1 11140 16162
spec 11147 5 11148
subst 16156 16157 16108 16163 16164
refl 16117
law 16166
subst 16155 16115 16108 16165 16167
subst 16121 16122 16109 16153 16168
* 16105 1
+ 59 1418
= 16170 16171
spec 79 117 11158
spec 16172 3997 16173
subst 16107 16117 16109 16169 16174
subst 16107 16109 16102 16114 16175
* 6031 6
* 16105 173
= 16178 16170
refl 16177
law 16180
subst 16179 6 3997 13567 16181
spec 4010 1 4011
subst 16095 118 6031 16183 16097
subst 16078 16177 16104 16182 16184
subst 16078 16104 16102 16176 16185
subst 16103 16076 16102 16186 16097
+ 16100 16108
+ 3826 132
+ 16189 13797
= 16190 1
+ 64 117
+ 1 16192
+ 3821 16193
+ 3469 132
+ 5 16195
+ 3826 16196
= 16197 1
+ 3821 16192
+ 1 16199
+ 3826 16195
+ 5 16201
= 16202 8
+ 3826 11713
+ 3469 3827
= 16204 16205
spec 13970 64 13971
spec 16206 117 16207
refl 16200
law 16209
subst 16203 16199 16101 16208 16210
spec 13970 1 13971
spec 12985 16192 16212
subst 16198 16200 16102 16211 16213
+ 117 16108
+ 3821 16215
+ 132 13797
+ 3826 16217
= 16218 3827
= 16217 1
+ 117 64
+ 1 16221
+ 132 3469
+ 5 16223
= 16224 8
spec 4010 64 4011
refl 16222
law 16227
subst 16225 16221 16192 16226 16228
spec 6064 64 11483
subst 16220 16222 16193 16229 16230
refl 16216
law 16232
subst 16219 16215 16193 16231 16233
+ 16189 1
+ 3826 133
= 16235 16236
+ 874 5
+ 16238 1
= 16239 13966
all 16240
spec 23 3821 1744
spec 16241 117 16242
spec 16237 16108 16243
subst 16191 16216 16194 16234 16244
subst 16191 16194 16102 16214 16245
+ 16100 14709
+ 16189 15424
= 16248 16235
= 15424 1
= 15424 59
subst 16251 6 3997 13567 16052
subst 16250 16115 16108 16165 16252
refl 16247
law 16254
subst 16249 14709 16108 16253 16255
= 16074 16061
= 16073 1
= 16073 1418
subst 16259 6 3997 13567 16091
subst 16258 16116 16100 16150 16260
refl 16058
law 16262
subst 16257 15998 16100 16261 16263
subst 16075 16247 16188 16256 16264
subst 16075 16188 16102 16246 16265
subst 16075 16102 16076 16187 16266
subst 16075 16076 16059 16099 16267
mp 16060 16072 16268
mp 16032 16057 16269
mp 6509 1744 16270
intro 16271
gen 16272
mp 121 1744 16273
intro 16274
dne 16275
intro 16276
intro 16277
gen 16278
gen 16279
gen 16280
mp 232 16031 16281
intro 16282
+ 5 198
= 16284 0
= 198 0
imp 16285 16286
imp 222 16287
all 16288
= 3009 0
imp 16290 2857
ind 222
mp 16291 16292 2903
= 9 0
nz 8
law 16295
s 18
= 16297 1
+ 17 6
= 1 16299
addS 5 1
law 16301
refl 16284
law 16303
subst 16300 16284 9 16302 16304
subst 16298 16284 0 1744 16305
mp 16294 16296 16306
intro 16307
dne 16308
intro 16309
intro 16310
gen 16311
mp 16289 16293 16312
gen 16313
mp 224 16283 16314
intro 16315
spec 6836 1 6837
spec 2838 5 16317
spec 7920 1 7921
mp 113 16319 1744
mp 192 16320 1744
mp 191 16318 16321
mp 209 16322 1744
mp 9026 9027 16323
intro 16324
dne 16325
intro 16326
intro 16327
gen 16328
gen 16329
mp 220 16316 16330
intro 16331
mp 197 15024 1744
spec 1447 1 1744
+ 638 5
= 16335 1
= 1 138
refl 140
law 16338
subst 16337 140 17 1744 16339
subst 1758 17 140 16340 2235
= 16335 133
+ 51 6031
+ 117 198
+ 132 6
= 1 16345
= 16345 1
+ 132 3997
= 16348 1
+ 51 6080
= 16350 309
refl 6060
law 16352
subst 16351 118 6031 16183 16353
+ 132 309
+ 51 133
= 16355 16356
spec 11475 51 11476
spec 16357 1 16358
subst 16349 6060 16343 16354 16359
= 16345 133
refl 16344
law 16362
subst 16361 198 309 3032 16363
subst 16347 6059 16343 16360 16364
subst 16346 16344 16343 16365 16363
+ 3973 1
+ 3975 5
= 16368 1
+ 3975 1
= 16370 16356
spec 12998 117 12999
spec 16371 1 16372
subst 16369 6060 16343 16354 16373
= 16335 13
refl 742
law 16376
subst 16375 376 3973 4032 16377
subst 16336 16367 16343 16374 16378
subst 16336 16343 16344 16366 16379
subst 16342 198 5 14263 16380
subst 16336 140 17 16341 16381
mp 2829 16334 16382
intro 16383
mp 1449 1744 16384
intro 16385
gen 16386
mp 201 16333 16387
intro 16388
dne 16389
mp 2832 1744 16390
intro 16391
= 117 118
subst 16393 0 1 3119 5792
subst 7118 25 5 1744 16394
mp 37 1744 16395
intro 16396
dne 16397
mp 2832 1744 16398
intro 16399
mp 197 16392 16400
intro 16401
dne 16402
mp 2832 1744 16403
intro 16404
gen 16405
mp 112 1744 16406
intro 16407
dne 16408
intro 16409
intro 16410
gen 16411
gen 16412
mp 216 16332 16413
intro 16414
imp 191 89
= 8 173
imp 16417 89
all 16418
imp 16419 89
imp 16416 16420
all 16421
imp 211 16422
all 16423
imp 102 89
imp 16425 1550
all 16426
ind 211
mp 102 1744 2237
intro 16429
dne 16430
intro 16431
gen 16432
mp 16427 16428 16433
= 25 376
imp 16435 89
all 16436
imp 16437 89
spec 180 1 1744
spec 179 17 16439
spec 15993 1 1744
= 639 6
imp 16442 89
all 16443
imp 16444 89
imp 712 16445
spec 180 17 1744
spec 16446 1 16447
mp 126 16448 1744
subst 6833 198 5 14263 16449
mp 2832 1744 16450
intro 16451
mp 365 16441 16452
mp 357 16440 16453
subst 15411 198 5 14263 16454
mp 16438 1744 16455
intro 16456
gen 16457
mp 201 16333 16458
intro 16459
dne 16460
mp 16420 1744 16461
intro 16462
spec 102 6 1744
subst 15341 0 1 3119 16464
mp 16420 1744 16465
intro 16466
mp 197 16463 16467
intro 16468
dne 16469
intro 16470
gen 16471
intro 16472
gen 16473
mp 16424 16434 16474
mp 212 16415 16475
intro 16476
imp 16286 89
= 6 198
imp 16479 89
all 16480
imp 16481 89
imp 16478 16482
imp 203 16483
all 16484
imp 2857 89
= 0 198
imp 16487 89
all 16488
imp 16489 89
imp 16486 16490
ind 203
mp 2857 1744 1878
intro 16493
dne 16494
intro 16495
mp 16491 16492 16496
= 198 198
spec 16480 1 1744
refl 198
law 16500
mp 16498 16499 16501
intro 16502
intro 16503
intro 16504
gen 16505
mp 16485 16497 16506
mp 204 16477 16507
intro 16508
mp 191 16318 1744
spec 115 1 1744
spec 114 5 16511
subst 1819 5 1 1744 1821
mp 2243 16512 16513
mp 209 16510 16514
mp 9026 9027 16515
intro 16516
intro 16517
gen 16518
gen 16519
mp 195 16509 16520
intro 16521
nz 1
law 16523
= 16284 3011
+ 1 6
= 16526 3009
= 6 0
imp 16527 16528
+ 1 173
= 16530 13
= 173 5
imp 16531 16532
all 16533
spec 46 198 1744
spec 16534 0 16535
spec 16529 5 16536
= 16299 1
= 1 5786
refl 3011
law 16540
subst 16539 3011 5 13557 16541
subst 13536 5 3011 16542 1744
+ 17 3997
= 16544 1
+ 17 309
= 16546 13545
spec 11319 51 11320
spec 16547 1 16548
subst 16545 12486 13533 13543 16549
= 16299 25
subst 16551 198 309 3032 16304
subst 16538 12485 13533 16550 16552
subst 16538 13533 7 13572 16553
subst 16538 7 3011 16543 16554
mp 16525 16537 16555
mp 16286 16524 16556
mp 89 1744 16557
intro 16558
gen 16559
mp 184 1744 16560
intro 16561
dne 16562
intro 16563
gen 16564
mp 187 16522 16565
intro 16566
spec 15688 1 1744
+ 376 5
= 16569 198
= 1 140
refl 25
law 16572
subst 16571 25 5 1744 16573
subst 1819 5 25 16574 1821
= 16569 1
+ 51 42
s 25
s 140
= 1 16579
= 16579 1
+ 42 51
+ 5 117
+ 16583 51
= 16584 1
+ 1 6003
spec 12487 17 12489
+ 1 6030
+ 5 4008
= 16589 8
refl 16588
law 16591
subst 16590 6030 6003 6034 16592
+ 16583 1
= 16594 11317
spec 22 17 11028
spec 16595 51 16596
subst 16585 16588 16586 16593 16597
subst 16585 16586 16577 16587 16598
s 42
= 1 16584
+ 42 0
s 16602
+ 16583 0
s 16604
= 16605 198
add0 42
law 16607
refl 16603
law 16609
subst 16606 16602 42 16608 16610
addS 42 0
law 16612
subst 16585 16603 16600 16611 16613
refl 16582
law 16615
subst 16601 16582 16600 16614 16616
= 16579 198
spec 6032 1 6033
refl 16578
law 16620
subst 16618 25 42 16619 16621
subst 16581 16600 16582 16617 16622
subst 16581 16582 16577 16599 16623
subst 16580 16578 16577 16624 16621
+ 3973 5
= 16626 1
+ 51 140
= 16628 309
refl 13545
law 16630
subst 16629 25 42 16619 16631
= 16367 6060
spec 12998 17 12999
spec 16633 1 16634
subst 16627 13545 16577 16632 16635
= 16569 13
refl 174
law 16638
subst 16637 173 6003 6048 16639
subst 16576 13544 16577 16636 16640
subst 16576 16577 16578 16625 16641
subst 16570 25 5 16575 16642
mp 175 16568 16643
intro 16644
mp 15690 1744 16645
intro 16646
gen 16647
mp 112 1744 16648
intro 16649
dne 16650
intro 16651
gen 16652
gen 16653
mp 181 16567 16654
intro 16655
spec 135 1 1744
+ 118 5
= 16658 18
= 6081 118
= 6080 117
imp 16660 16661
= 8470 8
= 8469 5
imp 16663 16664
all 16665
spec 40 118 1744
spec 16666 17 16667
spec 16662 5 16668
+ 6080 17
= 16670 1
+ 1 16583
+ 138 5
= 1 16673
= 16673 1
+ 5998 5
= 16676 1
+ 5 6031
spec 32 117 11335
+ 17 6080
= 16680 25
refl 11317
law 16682
subst 16681 118 6031 16183 16683
+ 5998 1
+ 17 133
= 16685 16686
spec 10986 117 10987
spec 16687 1 16688
subst 16677 11317 16678 16684 16689
subst 16677 16678 16672 16679 16690
= 16673 13
spec 4010 5 4011
refl 164
law 16694
subst 16692 140 16583 16693 16695
subst 16675 16594 16672 16691 16696
subst 16674 164 16672 16697 16695
+ 6031 5
+ 16105 17
= 16700 1
+ 1 140
+ 5 138
= 16703 8
refl 16702
law 16705
subst 16704 140 16583 16693 16706
+ 16105 1
= 16708 6063
spec 22 117 11028
spec 16709 5 16710
subst 16701 16702 16672 16707 16711
= 16670 42
refl 16658
law 16714
subst 16713 118 6031 16183 16715
subst 16671 16699 16672 16712 16716
subst 16671 16672 164 16698 16717
subst 16671 164 18 1744 16718
mp 16659 16669 16719
mp 119 16657 16720
intro 16721
mp 137 1744 16722
intro 16723
gen 16724
mp 167 1744 16725
intro 16726
dne 16727
intro 16728
gen 16729
gen 16730
gen 16731
mp 172 16656 16732
intro 16733
= 3914 151
imp 16735 89
all 16736
imp 16737 89
= 3926 1128
imp 16739 89
all 16740
imp 16741 89
+ 3821 1418
+ 1128 16743
= 16744 151
spec 16740 16743 1744
+ 3826 64
+ 3773 16747
= 16748 1048
= 1 10874
refl 552
law 16751
subst 16750 552 132 1744 16752
subst 2193 132 552 16753 2195
* 10874 5
+ 3826 16755
+ 3773 16756
* 10874 1
= 16757 16758
= 1 6080
refl 118
law 16761
subst 16760 118 17 1744 16762
subst 1758 17 118 16763 2235
= 16757 1
+ 3821 874
+ 5122 16766
+ 64 16767
* 552 118
* 10874 6080
= 1 16770
= 16770 1
+ 5 272
* 16773 6031
+ 17 589
* 16775 16105
= 16776 1
+ 64 3821
+ 5122 874
+ 16778 16779
+ 3469 3826
+ 927 7365
+ 16781 16782
= 16783 1
+ 3821 16779
+ 64 16785
+ 3826 16782
+ 3469 16787
= 16788 11713
+ 3826 10956
+ 927 3827
= 16790 16791
spec 13970 5122 13971
spec 16792 874 16793
refl 16786
law 16795
subst 16789 16785 16767 16794 16796
+ 16781 1
= 16798 16205
spec 11823 3821 11824
spec 16799 16779 16800
subst 16784 16786 16768 16797 16801
* 5 6031
* 272 6031
+ 16803 16804
* 17 16105
* 589 16105
+ 16806 16807
= 16808 1
+ 16778 16804
+ 16781 16807
= 16811 16798
= 16807 1
+ 1273 1128
+ 3083 3773
= 16815 1
+ 5122 1128
+ 927 3773
= 16818 10956
spec 11544 117 11545
refl 16817
law 16821
subst 16819 1128 874 16820 16822
+ 1 3773
= 16815 16824
refl 16814
law 16826
subst 16825 1273 5122 11546 16827
subst 16816 16817 16779 16823 16828
* 589 8
+ 3083 1635
= 16830 16831
* 596 8
+ 3498 1714
= 16833 16834
all 16835
spec 74 272 1744
spec 16836 1 16837
spec 16832 117 16838
subst 16813 16814 16779 16829 16839
refl 16810
law 16841
subst 16812 16804 16779 16840 16842
+ 1 16807
= 16808 16844
= 16806 1
+ 59 3821
+ 69 3826
= 16848 3828
refl 16847
law 16850
subst 16849 59 64 13043 16851
spec 11096 1 11097
spec 72 117 16853
subst 16846 16847 16778 16852 16854
refl 16805
law 16856
subst 16845 16803 16778 16855 16857
subst 16809 16810 16780 16843 16858
* 16775 1
+ 70 1635
= 16860 16861
* 140 1
+ 331 59
= 16863 16864
all 16865
spec 80 5 1744
spec 16866 272 16867
spec 16862 6031 16868
subst 16777 16805 16780 16859 16869
subst 16777 16780 16768 16802 16870
* 16773 118
* 16775 6080
= 16873 16860
refl 16872
law 16875
subst 16874 118 6031 16183 16876
* 1 6080
= 16770 16878
spec 11188 5 11189
refl 16769
law 16881
subst 16879 552 16773 16880 16882
subst 16772 16872 16774 16877 16883
subst 16772 16774 16768 16871 16884
subst 16771 16769 16768 16885 16882
+ 5122 3821
+ 64 16887
+ 874 16888
+ 927 3826
+ 3469 16890
+ 7365 16891
= 16892 1
+ 874 16887
+ 64 16894
+ 7365 16890
+ 3469 16896
= 16897 11713
= 16896 1
+ 874 3821
+ 5122 16900
+ 7365 3826
+ 927 16902
= 16903 10956
+ 7365 1
+ 1 7365
= 16905 16906
spec 15 874 1744
spec 16907 3821 16908
refl 16901
law 16910
subst 16904 16900 16766 16909 16911
+ 7365 10956
+ 927 16905
= 16913 16914
+ 7392 8
+ 7392 1
+ 5 16917
= 16916 16918
all 16919
spec 34 874 1744
spec 16920 5122 16921
spec 16915 3821 16922
subst 16899 16901 16767 16912 16923
refl 16895
law 16925
subst 16898 16894 16767 16924 16926
+ 7365 11713
+ 3469 16905
= 16928 16929
spec 16920 64 16921
spec 16930 16887 16931
subst 16893 16895 16768 16927 16932
* 552 1
+ 3821 16934
+ 874 16935
+ 7365 16756
= 16937 16905
= 16756 1
+ 64 5122
+ 3821 16940
+ 3469 927
+ 3826 16942
= 16943 1
+ 3821 5122
+ 64 16945
+ 3826 927
+ 3469 16947
= 16948 11713
spec 3829 5122 3830
refl 16946
law 16951
subst 16949 16945 16887 16950 16952
spec 16206 5122 16207
subst 16944 16946 16888 16953 16954
= 16756 3827
= 16755 1
* 16773 1
* 16775 5
= 16959 1
+ 59 1273
+ 69 3083
= 16962 1
+ 64 1273
+ 3469 3083
= 16965 11713
refl 16964
law 16967
subst 16966 1273 5122 11546 16968
= 16962 11550
refl 16961
law 16971
subst 16970 59 64 13043 16972
subst 16963 16964 16940 16969 16973
spec 16862 1 16868
subst 16960 16961 16940 16974 16975
= 16755 64
refl 16934
law 16978
subst 16977 552 16773 16880 16979
subst 16957 16958 16940 16976 16980
refl 16935
law 16982
subst 16956 16934 16940 16981 16983
subst 16939 16941 16888 16955 16984
refl 16936
law 16986
subst 16938 16935 16888 16985 16987
+ 1 16756
= 16757 16989
+ 1128 16935
refl 16991
law 16992
subst 16990 1128 874 16820 16993
subst 16765 16936 16889 16988 16994
subst 16765 16889 16768 16933 16995
subst 16765 16768 16769 16886 16996
subst 16759 118 17 16764 16997
subst 16749 552 132 16754 16998
mp 16745 16746 16999
intro 17000
mp 16742 1744 17001
intro 17002
gen 17003
mp 121 1744 17004
intro 17005
dne 17006
mp 16738 1744 17007
intro 17008
gen 17009
mp 136 1744 17010
intro 17011
dne 17012
intro 17013
intro 17014
gen 17015
gen 17016
gen 17017
gen 17018
mp 163 16734 17019
intro 17020
+ 5995 1
= 17022 138
imp 17023 89
all 17024
imp 17025 89
+ 1131 1
= 17027 5995
imp 17028 89
all 17029
imp 17030 89
+ 5995 8
= 17032 138
spec 17029 8 1744
+ 1131 18
= 17035 6031
+ 10874 1
= 17035 17037
= 17035 1
+ 5 6055
+ 1 17040
+ 552 118
+ 10874 6080
= 1 17043
= 17043 1
+ 16773 6031
+ 16775 16105
= 17047 1
+ 1 6055
+ 5 17049
spec 32 6055 11335
+ 272 6031
+ 5 17052
+ 589 16105
+ 17 17054
= 17055 25
= 17054 1
+ 1 5995
+ 5 1131
= 17059 8
spec 11188 117 11189
refl 17058
law 17062
subst 17060 5995 6055 17061 17063
+ 596 8
+ 5 1668
= 17065 17066
all 17067
spec 34 272 1744
spec 17068 1 17069
spec 6022 117 17070
subst 17057 17058 17049 17064 17071
refl 17053
law 17073
subst 17056 17052 17049 17072 17074
+ 16775 1
+ 17 1589
= 17076 17077
spec 10986 272 10987
spec 17078 6031 17079
subst 17048 17053 17050 17075 17080
subst 17048 17050 17041 17051 17081
+ 16773 118
+ 16775 6080
= 17084 17076
refl 17083
law 17086
subst 17085 118 6031 16183 17087
+ 1 6080
= 17043 17089
refl 17042
law 17091
subst 17090 552 16773 16880 17092
subst 17045 17083 17046 17088 17093
subst 17045 17046 17041 17082 17094
subst 17044 17042 17041 17095 17092
+ 6055 13
+ 132 589
+ 17098 11037
= 17099 1
+ 1 16773
+ 117 17101
+ 5 16775
+ 132 17103
= 17104 1
+ 117 16773
+ 1 17106
+ 132 16775
+ 5 17108
= 17109 8
+ 132 25
= 17111 16686
spec 11475 5 11476
spec 17112 272 17113
refl 17107
law 17115
subst 17110 17106 17040 17114 17116
spec 6064 16773 11483
subst 17105 17107 17041 17117 17118
+ 272 13
+ 117 17120
+ 589 11037
+ 132 17122
= 17123 133
= 17122 1
+ 1 552
+ 5 10874
= 17127 8
refl 17126
law 17129
subst 17128 552 16773 16880 17130
spec 6022 5 17070
subst 17125 17126 17101 17131 17132
refl 17121
law 17134
subst 17124 17120 17101 17133 17135
+ 17098 1
+ 132 1589
= 17137 17138
+ 552 1
= 17140 11472
all 17141
spec 23 117 1744
spec 17142 272 17143
spec 17139 13 17144
subst 17100 17121 17102 17136 17145
subst 17100 17102 17041 17119 17146
+ 6055 8
+ 17098 18
= 17149 17137
refl 17148
law 17151
subst 17150 8 13 11277 17152
+ 1 18
= 17035 17154
refl 17032
law 17156
subst 17155 5995 6055 17061 17157
subst 17039 17148 17097 17153 17158
subst 17039 17097 17041 17147 17159
subst 17039 17041 17042 17096 17160
subst 17038 118 17 16764 17161
subst 17036 552 132 16754 17162
mp 17033 17034 17163
intro 17164
mp 17031 1744 17165
intro 17166
gen 17167
mp 121 1744 17168
intro 17169
dne 17170
mp 17026 1744 17171
intro 17172
gen 17173
mp 136 1744 17174
intro 17175
dne 17176
intro 17177
intro 17178
gen 17179
gen 17180
gen 17181
gen 17182
mp 150 17021 17183
intro 17184
= 6062 17
spec 2520 8 1744
+ 272 18
= 17188 1
= 17188 13
= 1 8469
subst 17191 6080 117 1744 8595
subst 3533 117 6080 17192 3535
+ 1 16105
+ 8469 5
= 1 17195
= 17195 1
+ 8782 5
= 17198 1
+ 5 4009
spec 32 132 11335
+ 17 552
= 17202 25
spec 6011 1 6012
refl 6063
law 17205
subst 17203 133 4009 17204 17206
+ 8782 1
+ 17 1334
= 17208 17209
spec 10986 132 10987
spec 17210 1 17211
subst 17199 6063 17200 17207 17212
subst 17199 17200 17194 17201 17213
= 17195 13
spec 6011 5 6012
refl 6081
law 17217
subst 17215 6080 16105 17216 17218
subst 17197 16708 17194 17214 17219
subst 17196 6081 17194 17220 17218
+ 132 13
+ 272 11037
= 17223 1
+ 5 8469
= 17225 8
refl 17089
law 17227
subst 17226 6080 16105 17216 17228
spec 6023 1 6024
spec 11474 5 17230
subst 17224 17089 17194 17229 17231
= 17188 1334
refl 6062
law 17234
subst 17233 8 13 11277 17235
subst 17189 17222 17194 17232 17236
subst 17189 17194 6081 17221 17237
subst 17190 6080 117 17193 17238
subst 17189 118 17 16764 17239
mp 17186 17187 17240
intro 17241
mp 2522 1744 17242
intro 17243
gen 17244
mp 121 1744 17245
intro 17246
dne 17247
mp 1319 1744 17248
intro 17249
gen 17250
mp 121 1744 17251
intro 17252
dne 17253
intro 17254
intro 17255
gen 17256
gen 17257
gen 17258
mp 131 17185 17259
intro 17260
= 3011 1
spec 111 0 1744
= 5786 1
subst 17264 5 1 1744 13557
mp 17262 17263 17265
intro 17266
intro 17267
gen 17268
gen 17269
mp 116 17261 17270
intro 17271
= 3003 198
spec 105 51 1744
= 1 6
subst 17275 198 309 3032 16501
subst 3008 309 198 17276 3005
mp 17273 17274 17277
intro 17278
gen 17279
mp 108 17272 17280
intro 17281
spec 100 1 1744
spec 3 1 1744
mp 3 17283 17284
intro 17285
gen 17286
mp 103 17282 17287
intro 17288
= 3009 1
spec 95 0 1744
mp 17290 17291 3015
intro 17292
gen 17293
mp 98 17289 17294
intro 17295
spec 90 1 1744
mp 56 17297 2926
intro 17298
gen 17299
mp 93 17296 17300
intro 17301
* 69 198
* 17 226
= 17303 17304
imp 84 17305
all 17306
* 59 0
* 5 1823
= 17308 17309
ind 84
* 69 0
= 17312 1
* 17 0
= 17314 70
= 1 1515
refl 1823
law 17317
subst 17316 1823 0 1829 17318
refl 1515
law 17320
subst 17315 0 1823 17319 17321
= 1 17314
mul0 5
law 17324
subst 17323 1515 0 17325 17321
subst 1869 1515 17309 17322 17326
mul0 59
law 17328
subst 17313 0 17309 17327 17329
mp 17310 17311 17330
* 426 6
= 17332 1
+ 82 69
* 426 5
+ 17335 426
= 17336 1
+ 83 69
+ 14185 426
= 17339 1
+ 59 5
* 17 17341
+ 69 17
* 117 17343
= 17344 331
= 1 16079
mulS 5 1
law 17347
refl 226
law 17349
subst 17346 226 17341 17348 17350
refl 17342
law 17352
subst 17345 17341 226 17351 17353
= 1 17344
+ 69 1
* 117 17356
+ 14185 331
= 17357 17358
spec 11889 59 11890
spec 17359 5 17360
subst 17355 17342 17338 17361 17353
subst 17340 17342 17304 17354 17362
= 17336 13339
refl 17334
law 17365
subst 17364 82 83 1744 17366
subst 17337 17338 17304 17363 17367
mulS 69 1
law 17369
subst 17333 17334 17304 17368 17370
intro 17371
gen 17372
mp 17307 17331 17373
gen 17374
gen 17375
mp 87 17302 17376
intro 17377
+ 117 17
* 17379 5
= 17380 1
* 1 18
* 5 17379
= 17383 1
+ 1369 64
+ 3821 3469
= 17386 1
+ 70 64
+ 153 3469
+ 153 1
= 17389 17390
spec 66 1 1744
spec 65 5 17392
refl 17388
law 17394
subst 17391 64 59 17393 17395
= 17386 16159
spec 65 17 17392
refl 17385
law 17399
subst 17397 1369 70 17398 17400
subst 17387 17388 77 17396 17401
* 5 118
+ 3821 59
= 17403 17404
spec 73 17 11132
spec 17405 5 17406
subst 17384 17385 77 17402 17407
* 17379 1
* 1 17379
= 17409 17410
spec 66 18 1744
spec 17411 1 17412
subst 17381 17382 77 17408 17413
gen 17414
gen 17415
gen 17416
mp 81 17378 17417
intro 17418
* 17 16284
+ 69 225
= 17420 17421
imp 72 17422
all 17423
* 5 3009
+ 59 1515
= 17425 17426
ind 72
* 17 3011
= 17429 1
= 69 1
+ 59 0
+ 69 0
= 17433 17356
refl 17432
law 17435
subst 17434 0 1515 17326 17436
= 1 17433
add0 59
law 17439
subst 17438 17432 59 17440 17436
subst 17431 17432 17426 17437 17441
= 17429 70
refl 17425
law 17444
subst 17443 3009 1 3015 17445
subst 17430 59 17426 17442 17446
mp 17427 17428 17447
* 117 16299
= 17449 1
* 17 9
* 117 16297
= 17452 1
+ 68 17
* 117 18
+ 17455 117
= 17456 1
+ 71 17
+ 426 153
+ 17459 117
= 17460 1
+ 70 17
+ 69 17462
+ 153 117
+ 426 17464
+ 426 1
= 17465 17466
mulS 17 1
law 17468
subst 15999 225 17462 17469 16001
refl 17463
law 17471
subst 17467 17462 225 17470 17472
+ 17459 1
+ 426 17390
= 17474 17475
+ 5117 5
+ 17477 1
+ 5117 8
= 17478 17479
all 17480
spec 23 69 1744
spec 17481 70 17482
spec 17476 17 17483
subst 17461 17463 17421 17473 17484
= 17456 6031
refl 17454
law 17487
subst 17486 68 71 1744 17488
subst 17457 17458 17421 17485 17489
mulS 17 8
law 17491
subst 17453 17454 17421 17490 17492
= 17449 331
refl 17420
law 17495
subst 17494 16284 9 16302 17496
subst 17450 17451 17421 17493 17497
intro 17498
gen 17499
mp 17424 17448 17500
gen 17501
gen 17502
mp 75 17419 17503
intro 17504
= 226 15048
imp 65 17506
all 17507
= 1823 48
ind 65
= 1515 1
subst 2465 48 0 2463 2467
subst 17511 0 48 17512 1829
mp 17509 17510 17513
= 16079 1
= 17343 1
+ 64 5
* 6 17
= 1 17518
spec 62 1 1744
spec 61 5 17520
refl 15048
law 17522
subst 17519 15048 17517 17521 17523
= 17343 42
refl 17341
law 17526
subst 17525 59 64 1744 17527
subst 17516 17517 15048 17524 17528
subst 17515 17341 15048 17529 17348
intro 17530
gen 17531
mp 17508 17514 17532
gen 17533
mp 67 17505 17534
intro 17535
* 6 198
+ 226 198
= 17537 17538
imp 61 17539
all 17540
+ 1823 0
= 15167 17542
ind 61
= 15171 1
+ 1515 0
= 1 17546
add0 1823
law 17548
refl 17542
law 17550
subst 17547 17542 1823 17549 17551
subst 1869 1823 17542 17552 17319
subst 17545 0 17542 17553 15175
mp 17543 17544 17554
* 173 6
= 17556 1
+ 13784 173
= 17558 1
+ 60 6
+ 69 5
+ 17561 173
= 17562 1
+ 60 5
s 17564
+ 17561 17
s 17566
= 17567 1
+ 17341 1
s 17569
+ 17343 5
s 17571
= 17572 1
+ 17341 198
+ 17343 6
= 17575 16526
refl 17574
law 17577
subst 17576 17341 226 17351 17578
= 1 17575
addS 17341 1
law 17581
subst 17580 17574 17570 17582 17578
subst 17573 17574 17538 17579 17583
= 17567 198
+ 17561 1
+ 17356 5
= 17586 17587
+ 522 1
+ 17466 5
= 17589 17590
all 17591
spec 29 59 1744
spec 17592 1 17593
spec 17588 5 17594
refl 17565
law 17596
subst 17585 17564 17569 17595 17597
subst 17568 17570 17538 17584 17598
addS 60 5
law 17600
subst 17563 17565 17538 17599 17601
= 17558 16530
subst 17603 58 60 1744 15295
subst 17559 17560 17538 17602 17604
mulS 6 1
law 17606
subst 17557 15293 17538 17605 17607
intro 17608
gen 17609
mp 17541 17555 17610
gen 17611
mp 63 17536 17612
intro 17613
* 51 198
= 17615 198
imp 56 17616
all 17617
* 51 0
= 17619 0
ind 56
mul0 51
law 17622
mp 17620 17621 17623
* 51 6
= 17625 1
+ 55 51
+ 238 51
= 17628 1
+ 55 0
s 17630
+ 238 0
s 17632
= 17633 1
subst 3025 55 1 1744 3027
= 17633 198
add0 55
law 17637
refl 17631
law 17639
subst 17636 17630 55 17638 17640
subst 17634 2993 198 17635 17641
addS 55 0
law 17643
subst 17629 17631 198 17642 17644
mulS 51 1
law 17646
subst 17626 17627 198 17645 17647
intro 17648
gen 17649
mp 17618 17624 17650
mp 57 17614 17651
intro 17652
= 11079 1
+ 1823 1
+ 1515 5
= 17656 1
= 17656 13
refl 17655
law 17659
subst 17658 1823 0 1829 17660
subst 17657 2 1 17284 17661
mulS 1 0
law 17663
subst 17654 17655 1 17662 17664
gen 17665
mp 54 17653 17666
intro 17667
* 0 198
= 17669 0
imp 49 17670
all 17671
* 0 0
= 17673 0
ind 49
mul0 0
law 17676
mp 17674 17675 17677
* 0 6
= 17679 1
+ 48 0
+ 2464 0
= 17682 1
add0 48
law 17684
subst 17683 48 0 1744 17685
mulS 0 1
law 17687
subst 17680 17681 0 17686 17688
intro 17689
gen 17690
mp 17672 17678 17691
mp 50 17668 17692
intro 17693
= 118 25
imp 17695 6509
= 133 8
imp 17697 16012
all 17698
spec 40 17 1744
spec 17699 5 17700
spec 17696 1 17701
= 140 1
= 16583 1
spec 14 5 3004
subst 17704 13 8 17705 1744
subst 17703 42 8 17706 16619
mp 36 17702 17707
intro 17708
gen 17709
gen 17710
gen 17711
mp 47 17694 17712
intro 17713
+ 17 198
= 17715 16284
imp 17716 37
imp 38 17717
all 17718
= 3011 3009
imp 17720 109
ind 38
subst 17264 3009 1 3015 1744
subst 2432 3011 1 17723 16542
intro 17724
mp 17721 17722 17725
= 16578 9
inj 25 8
law 17728
+ 117 6
= 17730 1
subst 17731 16284 9 16302 1744
= 1 17730
addS 17 1
law 17734
refl 17715
law 17736
subst 17733 17715 16578 17735 17737
subst 16581 17715 9 17732 17738
mp 17727 17729 17739
mp 36 1744 17740
intro 17741
intro 17742
gen 17743
mp 17719 17726 17744
gen 17745
gen 17746
mp 41 17714 17747
intro 17748
+ 117 18
= 17750 1
+ 17379 5
= 17752 1
+ 11037 1
+ 17 117
+ 17755 1
= 17756 11740
spec 10986 17 10987
spec 17757 1 17758
= 17752 13
spec 6032 5 6033
refl 19
law 17762
subst 17760 18 11037 17761 17763
subst 17753 17754 31 17759 17764
= 1 17752
+ 17379 1
= 17767 11739
spec 6083 5 6084
spec 17768 1 17769
subst 17766 19 20 17770 17763
subst 17751 19 31 17765 17771
gen 17772
gen 17773
gen 17774
mp 35 17749 17775
intro 17776
+ 17 13
+ 140 17
= 1 17779
spec 6083 1 6084
spec 10985 5 17781
refl 26
law 17783
subst 17780 26 17778 17782 17784
= 17750 118
refl 20
law 17787
subst 17786 8 13 11277 17788
subst 17751 17778 26 17785 17789
subst 17753 20 26 17790 17770
gen 17791
gen 17792
gen 17793
mp 30 17777 17794
intro 17795
+ 18 198
+ 17 16284
= 17797 17798
imp 21 17799
all 17800
+ 8 0
+ 5 3009
= 17802 17803
ind 21
+ 18 0
= 17806 1
= 18 25
= 1 3011
refl 3009
law 17810
subst 17809 3009 1 3015 17811
refl 8
law 17813
subst 17808 1 3009 17812 17814
add0 8
law 17816
subst 17807 8 17803 17815 17817
mp 17804 17805 17818
+ 17379 6
= 17820 1
s 19
s 17752
= 17823 1
s 20
s 17750
= 17826 1
+ 17 9
+ 117 16297
= 17829 118
refl 17828
law 17831
subst 17830 9 16284 16305 17832
= 1 17829
addS 17 8
law 17835
subst 17834 17828 17825 17836 17832
subst 17827 17828 17798 17833 17837
= 17823 198
refl 17822
law 17840
subst 17839 19 20 1744 17841
subst 17824 17825 17798 17838 17842
addS 18 1
law 17844
subst 17821 17822 17798 17843 17845
intro 17846
gen 17847
mp 17801 17819 17848
gen 17849
gen 17850
mp 24 17796 17851
intro 17852
= 16284 13528
imp 14 17854
all 17855
= 3009 2
ind 14
+ 0 5
= 1 17859
refl 2
law 17861
subst 17860 2 1 17284 17862
subst 17262 1 2 17863 3015
mp 17857 17858 17864
s 13
= 1 13531
spec 11 1 1744
spec 10 5 17868
subst 17867 13528 17866 17869 13578
= 16297 198
refl 9
law 17872
subst 17871 8 13 1744 17873
subst 16298 17866 13528 17870 17874
subst 16538 9 13528 17875 16302
intro 17876
gen 17877
mp 17856 17865 17878
gen 17879
mp 16 17853 17880
intro 17881
+ 6 198
s 16284
= 17883 17884
imp 10 17885
all 17886
+ 198 0
= 17888 3010
ind 10
+ 6 0
= 17891 1
subst 16479 1 3009 17812 16501
add0 198
law 17894
subst 17892 198 3010 17893 17895
mp 17889 17890 17896
+ 173 6
= 17898 1
s 7
s 13534
= 17901 1
s 9
s 16297
= 17904 198
refl 17903
law 17906
subst 17905 9 16284 16305 17907
= 17901 198
refl 17900
law 17910
subst 17909 7 9 1744 17911
subst 17902 17903 17884 17908 17912
addS 6 1
law 17914
subst 17899 17900 17884 17913 17915
intro 17916
gen 17917
mp 17887 17897 17918
gen 17919
mp 12 17882 17920
intro 17921
+ 0 198
= 17923 198
imp 3 17924
all 17925
+ 0 0
= 17927 0
ind 3
add0 0
law 17930
mp 17928 17929 17931
+ 0 6
= 17933 1
s 2
s 17859
= 17936 198
refl 17935
law 17938
subst 17937 2 1 1744 17939
addS 0 1
law 17941
subst 17934 17935 198 17940 17942
intro 17943
gen 17944
mp 17926 17932 17945
mp 4 17922 17946"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 3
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
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 3 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False))) → (((n2 = 0) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n2) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False))))) → (((((n2 = 0) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n2) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False)))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n2)))) → (((n2 = 0) → False) → (∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n2 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (∃ n4 : Nat, ((n1 + n4) = n3)))))) ∧ ((((n2 = 0) → False) → (∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n2 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (∃ n4 : Nat, ((n1 + n4) = n3))))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n2)))))))))) :=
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
