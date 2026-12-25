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
= 0 2
bot
imp 3 4
s 2
v n0
+ 6 7
v n1
* 2 9
s 10
= 8 11
imp 12 4
all 13
imp 14 4
* 7 11
+ 16 2
= 0 17
imp 18 4
all 19
imp 20 4
imp 21 4
imp 15 22
imp 23 4
s 0
+ 25 7
v n7
= 26 27
imp 28 4
all 29
imp 30 4
s 9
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
+ 42 9
= 41 43
imp 44 4
all 45
imp 46 4
imp 47 4
imp 40 48
imp 49 4
v n8
* 9 51
s 52
+ 53 7
s 25
* 55 34
s 56
= 54 57
imp 58 4
all 59
imp 60 4
* 7 57
+ 62 52
= 41 63
imp 64 4
all 65
imp 66 4
imp 67 4
imp 61 68
imp 69 4
imp 50 70
imp 31 71
all 72
all 73
s 34
+ 75 7
v n5
s 77
* 78 9
s 79
= 76 80
imp 81 4
all 82
imp 83 4
* 7 80
+ 85 34
= 0 86
imp 87 4
all 88
imp 89 4
imp 90 4
imp 84 91
imp 92 4
imp 93 4
imp 74 94
imp 95 4
imp 96 4
imp 24 97
imp 98 4
imp 99 4
all 100
imp 101 4
imp 102 4
all 103
imp 104 4
* 9 7
= 106 0
imp 107 4
all 108
imp 109 4
imp 105 110
all 111
= 7 1
imp 113 4
+ 77 7
= 115 2
imp 116 4
all 117
imp 118 4
= 9 1
imp 119 120
= 0 1
imp 122 120
v n10
* 9 124
s 125
+ 126 7
= 127 57
imp 128 4
all 129
imp 130 4
+ 62 125
= 41 132
imp 133 4
all 134
imp 135 4
imp 136 4
imp 131 137
imp 138 4
imp 50 139
imp 31 140
all 141
all 142
imp 143 94
imp 144 4
imp 145 4
imp 24 146
imp 147 4
imp 148 4
all 149
imp 150 4
imp 151 4
all 152
imp 153 4
* 7 9
= 155 34
imp 156 4
imp 154 157
imp 158 4
imp 159 4
all 160
imp 161 4
= 8 77
imp 163 4
all 164
imp 165 4
imp 122 4
* 77 7
= 168 9
imp 169 4
all 170
imp 171 4
imp 172 4
imp 167 173
imp 166 174
imp 175 4
imp 162 176
imp 177 4
imp 178 4
imp 123 179
imp 180 4
imp 181 4
imp 121 182
imp 183 4
imp 184 4
all 185
imp 186 4
+ 34 7
= 188 9
imp 189 4
all 190
imp 191 4
imp 187 192
all 193
imp 114 194
imp 112 195
imp 195 112
imp 197 4
imp 196 198
imp 199 4
imp 5 200
all 201
all 202
all 203"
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
imp 1564 1476
imp 1476 1564
hyp
= 117 51
imp 1568 89
imp 1173 1357
imp 1570 89
imp 1571 89
imp 252 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 361
all 1581
+ 589 1
= 1583 51
imp 1584 89
all 1585
imp 1586 89
imp 1587 1405
v n11
* 5 1589
s 1590
+ 1591 1
= 1592 278
imp 1593 89
all 1594
imp 1595 89
+ 283 1590
= 132 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1596 1602
imp 1603 89
imp 271 1604
imp 1001 1605
all 1606
all 1607
imp 1608 1036
imp 1609 89
imp 1610 89
imp 252 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 1408
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
= 237 589
imp 1625 89
all 1626
imp 1627 89
* 589 1
= 1629 5
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1224 1634
imp 1628 1635
imp 1636 89
imp 1624 1637
imp 1638 89
imp 1639 89
imp 1407 1640
imp 1641 89
imp 1642 89
imp 1588 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1648 712
all 1649
imp 1582 1650
imp 1650 1582
imp 1652 89
imp 1651 1653
imp 1654 89
imp 197 1655
imp 1569 1656
= 132 51
imp 1658 89
imp 1269 361
all 1660
+ 596 1
= 1662 51
imp 1663 89
all 1664
imp 1665 89
imp 1666 1405
v n12
* 5 1668
s 1669
+ 1670 1
= 1671 278
imp 1672 89
all 1673
imp 1674 89
+ 283 1669
= 132 1676
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
imp 1675 1681
imp 1682 89
imp 271 1683
imp 1001 1684
all 1685
all 1686
imp 1687 1036
imp 1688 89
imp 1689 89
imp 252 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1698 1408
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
= 237 596
imp 1704 89
all 1705
imp 1706 89
* 596 1
= 1708 5
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
imp 1224 1713
imp 1707 1714
imp 1715 89
imp 1703 1716
imp 1717 89
imp 1718 89
imp 1407 1719
imp 1720 89
imp 1721 89
imp 1667 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 126
all 1728
imp 1661 1729
imp 1729 1661
imp 1731 89
imp 1730 1732
imp 1733 89
imp 197 1734
imp 1659 1735
all 1736
spec 1562 17 1567
spec 1737 5 1738
spec 1657 1 1739
mp 1559 1740 1567
mp 197 1741 1567
mp 1499 1567 1567
intro 1743
intro 1744
mp 1502 1742 1745
intro 1746
dne 1747
mp 1476 1748 1567
intro 1749
intro 1750
mp 1566 1567 1751
mp 1500 1567 1567
intro 1753
intro 1754
mp 1502 1742 1755
intro 1756
dne 1757
mp 197 1567 1567
mp 1498 1758 1759
mp 1476 1567 1760
intro 1761
= 1 17
refl 5
law 1764
subst 1763 5 0 1567 1765
* 1 0
= 1767 0
= 59 0
imp 1769 89
spec 1770 0 1567
mul0 1
law 1772
mp 1768 1771 1773
intro 1774
subst 917 0 5 1766 1775
intro 1776
gen 1777
mp 1476 1567 1778
intro 1779
mp 197 1762 1780
intro 1781
dne 1782
intro 1783
mp 1565 1752 1784
intro 1785
intro 1786
gen 1787
gen 1788
gen 1789
intro 1790
imp 1417 1656
imp 1238 1735
all 1793
spec 1507 17 1567
spec 1794 5 1795
spec 1792 1 1796
= 51 17
imp 1798 89
= 51 1
imp 1800 89
= 237 5
imp 1802 89
all 1803
imp 1804 89
imp 1801 1805
imp 322 1806
spec 215 51 1567
spec 1807 17 1808
= 0 17
imp 1810 89
= 2 117
imp 1812 89
all 1813
imp 1814 89
= 0 1
imp 1816 89
imp 1817 322
imp 102 1818
spec 215 0 1567
spec 1819 17 1820
spec 102 17 1567
mp 1815 1821 1822
refl 0
law 1824
subst 196 0 17 1567 1825
mp 1223 1567 1826
intro 1827
mp 1811 1823 1828
mp 570 1809 1829
refl 51
law 1831
subst 970 51 17 1567 1832
mp 1558 1567 1833
intro 1834
mp 1799 1830 1835
mp 1474 1797 1836
mp 197 1837 1567
mp 1503 1567 1838
intro 1839
imp 1405 89
= 17 198
imp 1842 89
all 1843
spec 203 5 1567
mp 1841 1845 1567
imp 1580 89
all 1847
imp 760 1255
all 1849
all 1850
imp 1851 854
imp 1852 89
imp 1853 89
imp 252 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
spec 912 117 1567
spec 1865 17 1866
= 48 117
imp 1868 89
all 1869
imp 1870 89
spec 1513 17 1567
= 174 1286
imp 1873 89
all 1874
imp 1875 89
imp 1876 1530
all 1877
all 1878
s 640
* 1880 5
s 1881
= 742 1882
imp 1883 89
all 1884
imp 1885 89
* 1 1882
+ 1887 117
= 17 1888
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 1886 1893
imp 1894 89
imp 1895 89
imp 1879 1896
imp 1897 89
imp 1898 89
imp 252 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1907 196
spec 1546 5 1567
spec 1908 1 1909
imp 1876 292
all 1911
all 1912
= 639 1882
imp 1914 89
all 1915
imp 1916 89
+ 1887 132
= 17 1918
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 1917 1923
imp 1924 89
imp 1925 89
imp 1913 1926
imp 1927 89
imp 1928 89
imp 252 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 588 1255
all 1938
all 1939
* 376 5
s 1941
= 639 1942
imp 1943 89
all 1944
imp 1945 89
* 1 1942
+ 1947 132
= 17 1948
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
imp 1946 1953
imp 1954 89
imp 1955 89
imp 1940 1956
imp 1957 89
imp 1958 89
imp 252 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
subst 1967 117 6 1567 1567
subst 1937 132 0 1567 1968
mp 1544 1910 1969
spec 1314 1 1567
mp 1580 1971 1567
subst 574 1 0 1970 1972
mp 1871 1872 1973
mp 1223 1567 1974
mp 89 1567 1975
intro 1976
gen 1977
mp 1848 1867 1978
intro 1979
dne 1980
mp 89 1567 1981
intro 1982
gen 1983
mp 1844 1846 1984
intro 1985
dne 1986
intro 1987
dne 1988
intro 1989
mp 1499 1567 1990
imp 1496 89
all 1992
imp 1648 89
all 1994
imp 1995 89
spec 1469 17 1567
spec 1996 1 1997
= 133 0
imp 1999 89
all 2000
imp 2001 89
spec 1551 117 1567
= 1334 5
imp 2004 89
all 2005
imp 2006 89
imp 1587 1223
imp 1170 1605
all 2009
all 2010
imp 2011 1357
imp 2012 89
imp 2013 89
imp 252 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
= 64 132
imp 2023 89
imp 2022 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 1377 1634
imp 1628 2030
imp 2031 89
imp 2029 2032
imp 2033 89
imp 2034 89
imp 1341 2035
imp 2036 89
imp 2037 89
imp 2008 2038
imp 2039 89
imp 2040 2008
= 132 0
imp 2042 1405
= 64 272
imp 2044 89
imp 1698 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2042 89
imp 2051 1713
imp 1707 2052
imp 2053 89
imp 2050 2054
imp 2055 89
imp 2056 89
imp 2043 2057
imp 2058 89
imp 2059 89
imp 1667 2060
imp 2061 89
imp 2062 1667
all 2063
+ 767 1
= 2065 51
imp 2066 89
all 2067
imp 2068 89
imp 2069 1405
v n13
* 5 2071
s 2072
+ 2073 1
= 2074 278
imp 2075 89
all 2076
imp 2077 89
+ 283 2072
= 132 2079
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 2078 2084
imp 2085 89
imp 271 2086
imp 1001 2087
all 2088
all 2089
imp 2090 1036
imp 2091 89
imp 2092 89
imp 252 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 1408
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
= 237 767
imp 2107 89
all 2108
imp 2109 89
* 767 1
= 2111 5
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
imp 1224 2116
imp 2110 2117
imp 2118 89
imp 2106 2119
imp 2120 89
imp 2121 89
imp 1407 2122
imp 2123 89
imp 2124 89
imp 2070 2125
imp 2126 89
imp 2127 2070
all 2128
all 2129
spec 1556 132 1567
spec 2130 17 2131
spec 2064 5 2132
spec 2041 1 2133
mp 1493 2134 1567
= 8 51
imp 2136 89
all 2137
imp 2138 89
= 1 272
refl 132
law 2141
subst 2140 132 0 1567 2142
spec 102 51 1567
subst 2139 0 132 2143 2144
mp 1338 2135 2145
imp 2040 89
all 2147
imp 2148 89
imp 2062 89
all 2150
imp 2151 89
imp 2152 2007
spec 2153 5 1567
spec 2147 1 1567
mp 1493 2155 1567
intro 2156
mp 2149 2154 2157
subst 2007 5 0 2146 2158
mp 2002 2003 2159
mp 1340 1567 2160
mp 89 1567 2161
intro 2162
gen 2163
mp 1495 1567 2164
intro 2165
dne 2166
mp 89 1567 2167
intro 2168
gen 2169
mp 1993 1998 2170
intro 2171
dne 2172
intro 2173
dne 2174
intro 2175
mp 1500 1991 2176
intro 2177
mp 1503 1567 2178
intro 2179
= 1 117
refl 17
law 2182
subst 2181 17 0 1567 2183
spec 102 1 1567
subst 209 0 17 2184 2185
intro 2186
gen 2187
intro 2188
mp 1499 1567 2189
= 1 5
imp 256 1017
all 2192
all 2193
imp 2194 958
imp 2195 89
imp 2196 89
imp 252 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 256 1105
all 2206
all 2207
imp 2208 958
imp 2209 89
imp 2210 89
imp 252 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 970
spec 972 117 1567
spec 2220 1 2221
imp 588 1105
all 2223
all 2224
imp 2225 1956
imp 2226 89
imp 2227 89
imp 252 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
subst 2236 17 0 1567 1567
mp 2205 2222 2237
refl 1
law 2239
subst 2191 1 51 2238 2240
spec 92 5 1567
subst 493 51 1 2241 2242
intro 2243
gen 2244
intro 2245
mp 1500 2190 2246
intro 2247
mp 1503 1567 2248
intro 2249
mp 1841 2180 2250
intro 2251
dne 2252
mp 1503 1567 2253
intro 2254
mp 1224 1840 2255
intro 2256
dne 2257
intro 2258
intro 2259
gen 2260
gen 2261
gen 2262
mp 1563 1791 2263
intro 2264
mp 1404 1567 1567
intro 2266
mp 1425 1567 1567
intro 2268
intro 2269
mp 1427 1567 2270
intro 2271
dne 2272
mp 1425 2267 2273
intro 2274
mp 1413 1567 1567
intro 2276
intro 2277
mp 1427 1567 2278
intro 2279
dne 2280
mp 1413 2275 2281
intro 2282
mp 1428 1567 1567
intro 2284
intro 2285
mp 1430 1567 2286
intro 2287
dne 2288
mp 1428 2283 2289
intro 2290
mp 1407 1567 1567
intro 2292
intro 2293
mp 1430 1567 2294
intro 2295
dne 2296
mp 1407 2291 2297
intro 2298
mp 1431 1567 1567
intro 2300
intro 2301
mp 1433 1567 2302
intro 2303
dne 2304
mp 1431 2299 2305
intro 2306
mp 1406 1567 1567
intro 2308
intro 2309
mp 1433 1567 2310
intro 2311
dne 2312
mp 1406 2307 2313
intro 2314
mp 1434 2315 1567
intro 2316
intro 2317
gen 2318
gen 2319
gen 2320
gen 2321
mp 1557 2265 2322
intro 2323
spec 219 1 1567
spec 218 0 2325
mp 1550 2326 1567
mp 102 2327 2185
intro 2328
gen 2329
mp 1552 2324 2330
intro 2331
imp 1001 1530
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
= 5 1767
imp 2347 89
imp 2346 2348
imp 2349 89
imp 2350 89
all 2351
imp 1170 1530
all 2353
all 2354
imp 2355 1357
imp 2356 89
imp 2357 89
imp 252 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 2348
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 1907 2371
imp 2352 89
imp 1544 2373
all 2374
spec 1058 0 1567
spec 2375 5 2376
spec 2372 1 2377
mp 1544 2378 1567
= 17 1
subst 2380 1767 0 1773 1567
intro 2381
mp 2347 1567 1567
intro 2383
intro 2384
mp 2349 1567 2385
intro 2386
dne 2387
mp 2347 2382 2388
intro 2389
mp 2346 1567 1567
intro 2391
intro 2392
mp 2349 1567 2393
intro 2394
dne 2395
mp 2346 2390 2396
intro 2397
mp 2350 2398 1567
mp 1405 1567 2399
intro 2400
gen 2401
mp 2352 2379 2402
intro 2403
dne 2404
intro 2405
gen 2406
gen 2407
mp 1547 2332 2408
intro 2409
spec 49 1 1567
* 0 5
= 1 2412
refl 48
law 2414
subst 2413 48 5 1567 2415
subst 2380 48 0 2411 2416
mp 1405 1567 2417
intro 2418
gen 2419
mp 1511 1567 2420
intro 2421
dne 2422
intro 2423
gen 2424
mp 1514 2410 2425
intro 2426
imp 2022 2023
all 2428
= 174 1239
imp 2430 89
all 2431
imp 2432 89
imp 2433 1605
all 2434
all 2435
s 767
* 2437 5
s 2438
= 742 2439
imp 2440 89
all 2441
imp 2442 89
* 1 2439
+ 2444 117
= 17 2445
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
imp 2443 2450
imp 2451 89
imp 2452 89
imp 2436 2453
imp 2454 89
imp 2455 89
imp 252 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 445
all 2465
= 1334 117
imp 2467 89
all 2468
imp 2469 89
imp 2466 2470
imp 2470 2466
imp 2472 89
imp 2471 2473
imp 2474 89
imp 1634 2475
imp 2429 2476
imp 1377 2477
imp 1628 2478
imp 1698 2044
all 2480
= 174 1589
imp 2482 89
all 2483
imp 2484 89
imp 2485 1684
all 2486
all 2487
s 800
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
= 59 589
imp 2517 89
all 2518
imp 2519 89
imp 2516 2520
all 2521
= 1583 17
imp 2523 89
all 2524
imp 2525 89
imp 2522 2526
imp 2526 2522
imp 2528 89
imp 2527 2529
imp 2530 89
imp 1713 2531
imp 2481 2532
imp 2051 2533
imp 1707 2534
all 2535
imp 2101 1270
all 2537
= 174 1668
imp 2539 89
all 2540
imp 2541 89
imp 2542 2087
all 2543
all 2544
s 1239
* 2546 5
s 2547
= 742 2548
imp 2549 89
all 2550
imp 2551 89
* 1 2548
+ 2553 117
= 17 2554
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
imp 2552 2559
imp 2560 89
imp 2561 89
imp 2545 2562
imp 2563 89
imp 2564 89
imp 252 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2573 574
all 2574
= 1662 17
imp 2576 89
all 2577
imp 2578 89
imp 2575 2579
imp 2579 2575
imp 2581 89
imp 2580 2582
imp 2583 89
imp 2116 2584
imp 2538 2585
imp 1224 2586
imp 2110 2587
all 2588
all 2589
= 237 800
imp 2591 89
all 2592
imp 2593 89
v n14
* 5 2595
s 2596
+ 2597 1
= 2598 278
imp 2599 89
all 2600
imp 2601 89
+ 283 2596
= 132 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2602 2608
imp 2609 89
imp 271 2610
imp 1001 2611
all 2612
all 2613
imp 2614 1036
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
imp 2625 1270
all 2626
* 800 1
= 2628 5
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
imp 1282 2611
all 2634
all 2635
imp 2636 1302
imp 2637 89
imp 2638 89
imp 252 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 574
all 2648
imp 2649 1319
imp 1319 2649
imp 2651 89
imp 2650 2652
imp 2653 89
imp 2633 2654
imp 2627 2655
imp 1224 2656
imp 2594 2657
all 2658
all 2659
all 2660
spec 1332 132 1567
spec 2661 117 2662
spec 2590 17 2663
spec 2536 5 2664
spec 2479 1 2665
mp 1238 2666 1567
mp 1224 2667 1567
imp 2040 2429
imp 2062 2481
all 2670
imp 2127 2538
all 2672
all 2673
spec 1439 132 1567
spec 2674 17 2675
spec 2671 5 2676
spec 2669 1 2677
mp 1493 2678 1567
mp 1272 2668 2679
imp 2040 2031
imp 2062 2053
all 2682
imp 2127 2118
all 2684
all 2685
spec 1444 132 1567
spec 2686 17 2687
spec 2683 5 2688
spec 2681 1 2689
mp 1493 2690 1567
mp 1238 2691 1567
mp 1224 2692 1567
mp 1278 2680 2693
mp 1320 1567 1567
intro 2695
intro 2696
mp 1323 2694 2697
intro 2698
dne 2699
mp 1315 2700 1567
mp 1319 1567 2701
intro 2702
gen 2703
mp 1495 1567 2704
intro 2705
dne 2706
intro 2707
gen 2708
intro 2709
mp 1499 1567 2710
imp 1580 493
all 2712
mp 1321 1567 1567
intro 2714
intro 2715
mp 1323 2694 2716
intro 2717
dne 2718
mp 1319 2719 2158
mp 1315 1567 2720
intro 2721
gen 2722
mp 1495 1567 2723
intro 2724
dne 2725
mp 2713 1567 2726
intro 2727
gen 2728
mp 1993 1998 2729
intro 2730
dne 2731
intro 2732
mp 1500 2711 2733
intro 2734
intro 2735
intro 2736
gen 2737
gen 2738
gen 2739
mp 1508 2427 2740
intro 2741
imp 1993 89
imp 456 2743
all 2744
all 2745
= 7 6
imp 2747 89
all 2748
imp 2749 89
= 7 173
imp 2751 89
all 2752
imp 2753 89
imp 2754 2743
imp 456 1996
all 2756
spec 2757 198 1567
spec 2755 1 2758
spec 97 198 1567
mp 2750 2759 2760
gen 2761
intro 2762
all 2755
imp 2745 2764
all 2765
= 7 0
imp 2767 89
all 2768
imp 2769 89
imp 2770 1468
all 2771
ind 2745
spec 186 1 1567
imp 102 191
imp 256 2775
= 742 17
imp 2777 89
all 2778
imp 2779 89
= 742 5
imp 2781 89
all 2782
imp 2783 89
imp 113 2784
imp 2780 2785
all 2786
spec 130 198 1567
spec 2787 0 2788
spec 2776 1 2789
mp 2770 2790 1567
mp 102 2791 2185
mp 185 2774 2792
intro 2793
dne 2794
intro 2795
gen 2796
mp 2772 2773 2797
= 118 51
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 921 89
= 0 0
imp 1404 2805
imp 1405 2805
= 64 17
imp 2808 89
imp 2219 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 1841 1423
imp 1417 2815
imp 2816 89
imp 2814 2817
imp 2818 89
imp 2819 89
imp 2807 2820
imp 2821 89
imp 2822 89
imp 2806 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
spec 1992 0 1567
imp 2802 2805
imp 196 2805
= 64 5
imp 2832 89
imp 2205 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 197 2804
imp 1474 2839
imp 2840 89
imp 2838 2841
imp 2842 89
imp 2843 89
imp 2831 2844
imp 2845 89
imp 2846 89
imp 2830 2847
imp 2848 89
spec 2826 1 1567
intro 1825
mp 2830 1567 2851
mp 2831 1567 2851
imp 256 850
all 2854
all 2855
imp 2856 296
imp 2857 89
imp 2858 89
imp 252 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 56 89
imp 2867 2868
imp 2869 89
spec 2836 51 1567
spec 307 17 1567
mp 2867 1567 2872
spec 56 1 1567
mp 56 2873 2874
intro 2875
mp 2870 2871 2876
intro 2877
mp 2838 1567 2878
intro 1567
intro 2880
mp 2840 2879 2881
intro 2882
mp 2843 2853 2883
intro 2884
mp 2846 2852 2885
intro 2886
mp 2849 2850 2887
intro 2888
mp 2828 2829 2889
intro 2890
mp 2743 1567 2891
intro 2892
imp 1340 1405
imp 1619 2024
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 2032
imp 2900 89
imp 2901 89
imp 2894 2902
imp 2903 89
imp 2904 89
imp 1588 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 1727 89
all 2914
imp 2915 89
imp 500 2916
spec 2917 1 1567
+ 239 1
= 2919 17
imp 2920 89
all 2921
imp 2922 89
= 7 239
imp 2924 89
all 2925
imp 2926 89
* 51 17
s 2928
= 174 2929
imp 2930 89
all 2931
imp 2932 89
+ 2929 1
= 2934 5
imp 2935 89
all 2936
imp 2937 89
imp 2938 191
imp 2933 2939
s 55
spec 2787 2941 2788
spec 2940 5 2942
= 198 2941
= 6 1
imp 2945 191
spec 115 198 1567
spec 2946 2941 2947
= 1 239
= 239 1
+ 1 51
spec 15 1 1567
spec 14 51 2952
+ 5 51
= 1 2954
= 2954 1
+ 1 0
s 2957
+ 5 0
s 2959
= 2960 198
add0 1
law 2962
refl 2958
law 2964
subst 2961 2957 1 2963 2965
addS 1 0
law 2967
subst 2956 2958 198 2966 2968
refl 2951
law 2970
subst 2955 2951 198 2969 2971
= 239 198
refl 2941
law 2974
subst 2973 55 1 2874 2975
subst 2950 198 2951 2972 2976
subst 2950 2951 309 2953 2977
subst 2949 2941 309 2978 2975
subst 2945 2951 309 2953 2972
subst 2945 309 2941 2979 2980
mp 2944 2948 2981
mp 2927 2943 2982
* 132 5
+ 2984 1
= 2985 17
imp 2986 89
all 2987
imp 2988 89
= 2919 2984
imp 2990 89
all 2991
imp 2992 89
* 272 17
= 2934 2994
imp 2995 89
all 2996
imp 2997 89
+ 2994 1
= 2999 5
imp 3000 89
all 3001
imp 3002 89
imp 3003 2938
imp 2998 3004
* 51 117
s 3006
+ 3007 1
= 3008 17
imp 3009 89
all 3010
imp 3011 89
= 3008 5
imp 3013 89
all 3014
imp 3015 89
imp 113 3016
imp 3012 3017
all 3018
spec 130 2941 1567
spec 3019 331 3020
spec 3005 5 3021
* 272 5
= 2934 3023
imp 3024 89
all 3025
imp 3026 89
imp 113 3027
imp 318 3028
imp 1238 3029
* 589 5
= 2934 3031
imp 3032 89
all 3033
imp 3034 89
imp 113 3035
imp 318 3036
imp 1628 3037
all 3038
= 2934 153
imp 3040 89
all 3041
imp 3042 89
imp 113 3043
imp 318 3044
imp 1474 3045
all 3046
all 3047
spec 1461 51 1567
spec 3048 117 3049
spec 3039 1 3050
spec 3030 1 3051
imp 1404 89
imp 2007 89
= 7 272
imp 3055 89
all 3056
imp 3057 89
imp 3054 3058
spec 636 117 1567
spec 3059 51 3060
mp 3053 3061 1567
mp 1417 3052 3062
spec 1819 1 1820
mp 102 3064 2185
= 1418 0
subst 2191 1 0 1567 2240
mul0 117
law 3068
subst 3066 0 1 3067 3069
= 1 2984
refl 331
law 3072
subst 3071 331 5 1567 3073
subst 2380 331 0 3070 3074
mp 1405 1567 3075
intro 3076
subst 196 0 1 1567 1825
mp 196 3077 3078
intro 3079
mp 1817 3065 3080
mp 322 3063 3081
spec 97 1 1567
mp 97 3082 3083
mp 2993 3022 3084
= 2984 1
imp 3086 3003
spec 115 331 1567
spec 3087 5 3088
mp 918 3089 1567
mp 2989 3085 3090
mp 2923 2983 3091
mp 456 2918 3092
imp 2152 89
all 3094
imp 3095 89
= 272 0
imp 3097 1405
= 64 589
imp 3099 89
imp 2101 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3097 89
imp 3106 2116
imp 2110 3107
imp 3108 89
imp 3105 3109
imp 3110 89
imp 3111 89
imp 3098 3112
imp 3113 89
imp 3114 89
imp 2070 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
+ 800 1
= 3124 51
imp 3125 89
all 3126
imp 3127 89
imp 3128 1405
= 589 0
imp 3130 1405
= 64 596
imp 3132 89
imp 2625 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3130 89
imp 3139 2633
imp 2594 3140
imp 3141 89
imp 3138 3142
imp 3143 89
imp 3144 89
imp 3131 3145
imp 3146 89
imp 3147 89
imp 3129 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
= 376 0
imp 2069 3157
imp 3097 3157
= 174 2489
imp 3160 89
all 3161
imp 3162 89
imp 3163 2087
all 3164
all 3165
s 1286
* 3167 5
s 3168
= 742 3169
imp 3170 89
all 3171
imp 3172 89
* 1 3169
+ 3174 117
= 17 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 3173 3180
imp 3181 89
imp 3182 89
imp 3166 3183
imp 3184 89
imp 3185 89
imp 252 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 3100
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 3109
imp 3200 89
imp 3201 89
imp 3159 3202
imp 3203 89
imp 3204 89
imp 3158 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
spec 3154 173 1567
= 173 0
imp 1666 3212
imp 2042 3212
= 174 2437
imp 3215 89
all 3216
imp 3217 89
imp 3218 1684
all 3219
all 3220
s 866
* 3222 5
s 3223
= 742 3224
imp 3225 89
all 3226
imp 3227 89
* 1 3224
+ 3229 117
= 17 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3228 3235
imp 3236 89
imp 3237 89
imp 3221 3238
imp 3239 89
imp 3240 89
imp 252 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
= 1369 272
imp 3250 89
imp 3249 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
= 1708 17
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 2051 3261
imp 1707 3262
imp 3263 89
imp 3256 3264
imp 3265 89
imp 3266 89
imp 3214 3267
imp 3268 89
imp 3269 89
imp 3213 3270
imp 3271 89
spec 3208 5 1567
mp 1666 1567 1567
intro 3274
dne 3275
intro 3276
mp 3213 1567 3277
mp 2042 1567 1567
intro 3279
dne 3280
intro 3281
mp 3214 1567 3282
imp 1876 1605
all 3284
all 3285
* 117 800
s 3287
+ 3288 1
= 3289 1882
imp 3290 89
all 3291
imp 3292 89
+ 1887 3287
= 17 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3293 3299
imp 3300 89
imp 3301 89
imp 3286 3302
imp 3303 89
imp 3304 89
imp 252 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
* 1 589
* 3314 5
= 3315 132
imp 3316 89
imp 3313 3317
imp 3318 89
spec 3254 3314 1567
imp 1170 1684
all 3321
all 3322
imp 3323 1357
imp 3324 89
imp 3325 89
imp 252 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
* 117 1239
s 3335
+ 3336 1
= 3337 3224
imp 3338 89
all 3339
imp 3340 89
+ 3229 3335
= 17 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3341 3347
imp 3348 89
imp 3349 89
imp 3221 3350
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
imp 3334 3361
imp 760 2087
all 3363
all 3364
imp 3365 854
imp 3366 89
imp 3367 89
imp 252 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 870 2087
all 3377
all 3378
* 117 1589
s 3380
+ 3381 1
= 3382 879
imp 3383 89
all 3384
imp 3385 89
+ 884 3380
= 17 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 3386 3392
imp 3393 89
imp 3394 89
imp 3379 3395
imp 3396 89
imp 3397 89
imp 252 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3376 3406
all 3407
spec 907 589 1567
spec 3408 17 3409
spec 3362 1 3410
mp 1619 3411 1567
mp 3313 1567 3412
* 835 17
= 3414 1
* 589 64
* 5 17
* 596 3417
= 3418 1
* 589 117
= 3418 1708
refl 3416
law 3422
subst 3421 64 117 1567 3423
subst 3419 3420 132 1567 3424
* 1 927
= 1 3418
* 1 3031
* 596 17
* 5 3429
= 3430 59
* 1 596
= 1708 3432
spec 66 589 1567
spec 3433 5 3434
refl 3428
law 3436
subst 3431 3031 927 3435 3437
* 835 1
* 5 1708
= 3439 3440
spec 86 1 1567
spec 85 589 3442
spec 3441 5 3443
* 1629 5
* 596 5
* 3446 17
= 3447 1369
spec 3433 1 3434
refl 3445
law 3450
subst 3448 1629 3314 3449 3451
= 1 3447
* 3446 1
* 596 59
= 3454 3455
* 767 5
* 3457 1
* 767 59
= 3458 3459
all 3460
spec 86 589 1567
spec 3461 1 3462
spec 3456 5 3463
subst 3453 3445 3416 3464 3451
subst 3419 3445 3315 3452 3465
subst 3419 3315 3428 3444 3466
subst 3419 3428 3426 3438 3467
subst 3427 3416 3426 3468 3423
subst 3415 3428 3426 3438 3444
subst 3415 3426 3416 3469 3470
subst 3415 3416 132 3425 3471
mp 3316 3413 3472
intro 3473
mp 3319 3320 3474
intro 3475
mp 3256 1567 3476
mp 1707 1567 1567
= 272 1
= 1708 0
= 1 132
refl 117
law 3482
subst 3481 117 0 1567 3483
mul0 589
law 3485
subst 3480 0 117 3484 3486
* 596 132
= 1 3488
refl 3420
law 3490
subst 3489 3420 132 1567 3491
subst 3479 3420 0 3487 3492
mp 2042 1567 3493
intro 3494
mp 1377 3478 3495
intro 3496
intro 3497
mp 3263 3477 3498
intro 3499
mp 3266 3283 3500
intro 3501
mp 3269 3278 3502
intro 3503
mp 3272 3273 3504
intro 3505
mp 3210 3211 3506
intro 3507
intro 3508
mp 1270 1567 1567
intro 3510
intro 3511
mp 1620 1567 3512
intro 3513
dne 3514
mp 1270 3509 3515
intro 3516
mp 1619 1567 1567
intro 3518
intro 3519
mp 1620 1567 3520
intro 3521
dne 3522
mp 1619 3517 3523
intro 3524
mp 1621 3525 1567
mp 3156 1567 3526
intro 3527
gen 3528
mp 1623 1567 3529
intro 3530
dne 3531
intro 3532
mp 1636 1567 1567
intro 3534
intro 3535
mp 1638 1567 3536
intro 3537
dne 3538
mp 1636 3533 3539
intro 3540
mp 1624 1567 1567
intro 3542
intro 3543
mp 1638 1567 3544
intro 3545
dne 3546
mp 1624 3541 3547
intro 3548
mp 1639 1567 1567
intro 3550
intro 3551
mp 1641 1567 3552
intro 3553
dne 3554
mp 1639 3549 3555
intro 3556
mp 1641 1567 2294
intro 3558
dne 3559
mp 1407 3557 3560
intro 3561
mp 1642 1567 1567
intro 3563
intro 3564
mp 1644 1567 3565
intro 3566
dne 3567
mp 1642 3562 3568
intro 3569
mp 1588 1567 1567
intro 3571
intro 3572
mp 1644 1567 3573
intro 3574
dne 3575
mp 1588 3570 3576
intro 3577
mp 1645 3578 1567
mp 3123 1567 3579
intro 3580
gen 3581
mp 1647 1567 3582
intro 3583
dne 3584
mp 3096 1567 3585
intro 3586
gen 3587
mp 1995 3093 3588
intro 3589
dne 3590
mp 2913 1567 3591
intro 3592
gen 3593
mp 920 1567 3594
intro 3595
dne 3596
mp 2743 1567 3597
intro 3598
mp 2804 2893 3599
intro 3600
dne 3601
mp 2743 1567 3602
intro 3603
mp 196 1567 1567
intro 3605
dne 3606
intro 3607
intro 3608
mp 2840 2879 3609
intro 3610
mp 2843 2853 3611
intro 3612
mp 2846 2852 3613
intro 3614
mp 2849 2850 3615
intro 3616
mp 2828 2829 3617
intro 3618
mp 2743 1567 3619
intro 3620
mp 197 3604 3621
intro 3622
dne 3623
mp 2743 1567 3624
intro 3625
= 237 51
imp 3627 89
all 3628
imp 3629 89
spec 186 51 1567
imp 712 1805
imp 1417 3632
= 237 17
imp 3634 89
all 3635
imp 3636 89
imp 113 1805
imp 3637 3638
all 3639
spec 130 236 1567
spec 3640 17 3641
spec 3633 51 3642
mp 1474 3643 1567
mp 2802 3644 1567
mp 3630 3631 3645
intro 3646
dne 3647
intro 3648
intro 3649
mp 2840 2879 3650
intro 3651
mp 2843 2853 3652
intro 3653
mp 2846 2852 3654
intro 3655
mp 2849 2850 3656
intro 3657
mp 2828 2829 3658
intro 3659
mp 2743 1567 3660
intro 3661
mp 2803 3626 3662
intro 3663
dne 3664
intro 3665
= 7 132
imp 3667 89
all 3668
imp 3669 89
imp 3670 2916
spec 3671 1 1567
imp 126 191
imp 817 3673
spec 2787 5 2788
spec 3674 17 3675
mp 456 3676 1567
= 742 6
imp 3678 89
all 3679
imp 3680 89
imp 3681 126
spec 345 5 1567
spec 3682 17 3683
mp 663 3684 1567
mp 452 3677 3685
mp 500 3672 3686
intro 3687
gen 3688
mp 2757 3666 3689
intro 3690
gen 3691
intro 3692
gen 3693
mp 2766 2798 3694
mp 2746 2763 3695
gen 3696
mp 1470 2742 3697
intro 3698
* 638 17
+ 3700 1
= 3701 153
imp 3702 89
all 3703
imp 3704 89
= 1451 3700
imp 3706 89
all 3707
imp 3708 89
* 640 117
= 1130 3710
imp 3711 89
all 3712
imp 3713 89
+ 3710 1
= 3715 5
imp 3716 89
all 3717
imp 3718 89
= 1130 5
imp 3720 89
all 3721
imp 3722 89
imp 3719 3723
imp 3714 3724
* 589 132
s 3726
+ 3727 1
= 3728 17
imp 3729 89
all 3730
imp 3731 89
= 3728 5
imp 3733 89
all 3734
imp 3735 89
imp 113 3736
imp 3732 3737
all 3738
s 153
spec 130 3740 1567
spec 3739 1941 3741
spec 3725 70 3742
+ 151 51
+ 3744 1
= 3745 3700
imp 3746 89
all 3747
imp 3748 89
= 1451 3744
imp 3750 89
all 3751
imp 3752 89
+ 1128 51
= 1130 3754
imp 3755 89
all 3756
imp 3757 89
+ 3754 1
= 3759 5
imp 3760 89
all 3761
imp 3762 89
imp 3763 3723
imp 3758 3764
+ 153 51
spec 3739 3766 3741
spec 3765 1941 3767
= 3740 3766
= 1450 1
imp 3770 3723
spec 115 3740 1567
spec 3771 3766 3772
* 5 117
+ 51 3774
= 1 3744
= 3744 1
+ 3774 51
* 17 132
+ 3779 1
+ 1 3779
= 3780 3781
spec 15 3774 1567
spec 3782 51 3783
= 3744 2951
* 1 132
= 1418 3786
spec 66 117 1567
spec 3787 5 3788
refl 3766
law 3790
subst 3785 153 3774 3789 3791
subst 3777 3778 3775 3784 3792
subst 3776 3766 3775 3793 3791
s 3774
+ 3779 51
= 1 3796
= 3796 1
+ 3774 0
s 3799
+ 3779 0
s 3801
= 3802 198
add0 3774
law 3804
refl 3800
law 3806
subst 3803 3799 3774 3805 3807
addS 3774 0
law 3809
subst 3798 3800 3795 3808 3810
refl 3778
law 3812
subst 3797 3778 3795 3811 3813
= 1450 198
refl 3740
law 3816
subst 3815 153 3774 3789 3817
subst 3770 3795 3778 3814 3818
subst 3770 3778 3775 3784 3819
subst 3770 3775 3766 3794 3820
mp 3769 3773 3821
mp 3753 3768 3822
+ 151 17
+ 3824 1
= 3825 3700
imp 3826 89
all 3827
imp 3828 89
= 3745 3824
imp 3830 89
all 3831
imp 3832 89
+ 1128 117
= 3759 3834
imp 3835 89
all 3836
imp 3837 89
+ 3834 1
= 3839 5
imp 3840 89
all 3841
imp 3842 89
imp 3843 3763
imp 3838 3844
+ 3726 51
+ 3846 1
= 3847 17
imp 3848 89
all 3849
imp 3850 89
= 3847 5
imp 3852 89
all 3853
imp 3854 89
imp 113 3855
imp 3851 3856
all 3857
+ 153 5
spec 130 3766 1567
spec 3858 3859 3860
spec 3845 1941 3861
= 152 151
imp 3863 89
all 3864
imp 3865 89
+ 1128 1
= 3867 1128
imp 3868 89
all 3869
imp 3870 89
+ 1128 5
= 3759 3872
imp 3873 89
all 3874
imp 3875 89
imp 322 3876
imp 3871 3877
+ 3726 1
= 3879 3726
imp 3880 89
all 3881
imp 3882 89
+ 3726 17
+ 3884 1
+ 3726 5
= 3885 3886
imp 3887 89
all 3888
imp 3889 89
imp 113 3890
imp 3883 3891
all 3892
* 596 272
+ 3894 1
= 3895 117
imp 3896 89
all 3897
imp 3898 89
+ 3894 17
+ 3900 1
= 3901 140
imp 3902 89
all 3903
imp 3904 89
imp 113 3905
imp 3899 3906
all 3907
all 3908
spec 149 153 1567
spec 3909 153 3910
spec 3893 51 3911
spec 3878 5 3912
spec 97 153 1567
mp 3866 3913 3914
mp 318 3915 1567
mp 3833 3862 3916
= 3859 1941
= 3824 1
imp 3919 3843
spec 115 3859 1567
spec 3920 1941 3921
+ 5 3774
= 1 3700
= 3700 1
+ 51 117
* 3926 5
+ 51 132
* 3928 17
= 3929 1
+ 238 153
+ 2928 151
= 3932 1
+ 5 153
+ 17 151
= 3935 25
refl 3934
law 3937
subst 3936 153 3774 3789 3938
+ 1 151
= 3932 3940
spec 56 5 1567
refl 3931
law 3943
subst 3941 238 5 3942 3944
subst 3933 3934 3923 3939 3945
* 3928 1
+ 55 1418
= 3947 3948
+ 51 5
* 3950 1
+ 55 59
= 3951 3952
all 3953
spec 80 51 1567
spec 3954 117 3955
spec 3949 5 3956
subst 3930 3931 3923 3946 3957
= 3700 1369
= 638 1
+ 117 51
+ 1 132
= 133 3962
spec 15 117 1567
spec 3963 51 3964
+ 132 51
= 1 3966
= 3966 1
+ 117 0
s 3969
+ 132 0
s 3971
= 3972 198
add0 117
law 3974
refl 3970
law 3976
subst 3973 3969 117 3975 3977
addS 117 0
law 3979
subst 3968 3970 376 3978 3980
refl 3961
law 3982
subst 3967 3961 376 3981 3983
subst 3960 3961 3926 3965 3984
refl 1941
law 3986
subst 3959 376 3926 3985 3987
subst 3925 3927 3923 3958 3988
subst 3924 1941 3923 3989 3987
+ 3774 5
spec 3782 5 3783
= 3824 42
refl 3859
law 3994
subst 3993 153 3774 3789 3995
subst 3919 3991 3923 3992 3996
subst 3919 3923 1941 3990 3997
mp 3918 3922 3998
mp 3829 3917 3999
mp 3749 3823 4000
mp 3709 3743 4001
+ 640 1
= 4003 132
imp 4004 89
all 4005
imp 4006 89
= 3715 2984
imp 4008 89
all 4009
imp 4010 89
imp 126 4011
imp 4007 4012
+ 866 1
= 4014 272
imp 4015 89
all 4016
imp 4017 89
* 866 17
+ 4019 1
= 4020 3023
imp 4021 89
all 4022
imp 4023 89
imp 113 4024
imp 4018 4025
all 4026
+ 1286 1
= 4028 117
imp 4029 89
all 4030
imp 4031 89
* 1286 17
+ 4033 1
= 4034 153
imp 4035 89
all 4036
imp 4037 89
imp 113 4038
imp 4032 4039
all 4040
all 4041
spec 162 376 1567
spec 4042 17 4043
spec 4027 5 4044
spec 4013 1 4045
mp 1449 4046 1567
mp 113 4047 1567
mp 3705 4002 4048
intro 4049
intro 4050
intro 4051
gen 4052
gen 4053
gen 4054
gen 4055
mp 1462 3699 4056
intro 4057
mp 1417 1567 1567
mp 1224 4059 1567
intro 4060
mp 1425 4061 2273
intro 4062
mp 1413 4063 2281
intro 4064
mp 1428 4065 2289
intro 4066
mp 1407 4067 2297
intro 4068
mp 1431 4069 2305
intro 4070
mp 1406 4071 2313
intro 4072
mp 1434 4073 1567
intro 4074
intro 4075
intro 4076
gen 4077
gen 4078
gen 4079
gen 4080
mp 1445 4058 4081
intro 4082
imp 1587 1340
imp 2042 1340
imp 1282 1605
all 4086
all 4087
imp 4088 1302
imp 4089 89
imp 4090 89
imp 252 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
= 1048 272
imp 4100 89
imp 4099 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
= 1629 117
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 2051 4111
imp 1628 4112
imp 4113 89
imp 4106 4114
imp 4115 89
imp 4116 89
imp 4085 4117
imp 4118 89
imp 4119 89
imp 4084 4120
imp 4121 89
imp 1368 1370
imp 4122 4123
imp 1666 2042
imp 3097 2042
imp 2433 1684
all 4127
all 4128
imp 4129 2453
imp 4130 89
imp 4131 89
imp 252 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
= 1369 589
imp 4141 89
imp 4140 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 3106 3261
imp 1707 4148
imp 4149 89
imp 4147 4150
imp 4151 89
imp 4152 89
imp 4126 4153
imp 4154 89
imp 4155 89
imp 4125 4156
imp 4157 89
imp 4099 2044
imp 4158 4159
all 4160
imp 2069 1223
imp 3130 1223
imp 1170 2087
all 4164
all 4165
imp 4166 1357
imp 4167 89
imp 4168 89
imp 252 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
= 1369 596
imp 4178 89
imp 4177 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
= 2111 17
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 3139 4189
imp 2110 4190
imp 4191 89
imp 4184 4192
imp 4193 89
imp 4194 89
imp 4163 4195
imp 4196 89
imp 4197 89
imp 4162 4198
imp 4199 89
imp 1698 3099
imp 4200 4201
all 4202
all 4203
imp 3128 1223
imp 1170 2611
all 4206
all 4207
imp 4208 1357
imp 4209 89
imp 4210 89
imp 252 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 1371
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
= 2628 17
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
imp 1377 4229
imp 2594 4230
imp 4231 89
imp 4224 4232
imp 4233 89
imp 4234 89
imp 1341 4235
imp 4236 89
imp 4237 89
imp 4205 4238
imp 4239 89
imp 4240 2537
all 4241
all 4242
all 4243
spec 1399 132 1567
spec 4244 117 4245
spec 4204 17 4246
spec 4161 5 4247
spec 4124 1 4248
mp 1393 4249 1567
mp 1214 4250 1567
intro 4251
gen 4252
intro 4253
gen 4254
gen 4255
gen 4256
gen 4257
mp 1440 4083 4258
intro 4259
= 3417 132
imp 1344 1189
imp 4262 89
imp 4263 89
imp 252 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
= 639 1288
imp 4273 89
all 4274
imp 4275 89
+ 1293 132
= 17 4277
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
imp 4276 4282
imp 4283 89
imp 4284 89
imp 4088 4285
imp 4286 89
imp 4287 89
imp 252 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4099 109
imp 4296 4297
= 639 2439
imp 4299 89
all 4300
imp 4301 89
+ 2444 132
= 17 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
imp 4302 4308
imp 4309 89
imp 4310 89
imp 4129 4311
imp 4312 89
imp 4313 89
imp 252 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4140 109
imp 4322 4323
all 4324
imp 2090 1072
imp 4326 89
imp 4327 89
imp 252 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 2101 109
imp 4336 4337
all 4338
all 4339
spec 1088 272 1567
spec 4340 117 4341
spec 4325 1 4342
spec 4298 5 4343
mp 1368 4344 1567
mp 4272 4345 1567
subst 4100 1 5 4346 1567
intro 4347
mp 1370 1567 1567
intro 4349
intro 4350
mp 1372 1567 4351
intro 4352
dne 4353
mp 1370 4348 4354
intro 4355
mp 1368 1567 1567
intro 4357
intro 4358
mp 1372 1567 4359
intro 4360
dne 4361
mp 1368 4356 4362
intro 4363
mp 1373 4364 1567
mp 4261 1567 4365
intro 4366
gen 4367
mp 1375 1567 4368
intro 4369
dne 4370
intro 4371
mp 1384 1567 1567
intro 4373
intro 4374
mp 1386 1567 4375
intro 4376
dne 4377
mp 1384 4372 4378
intro 4379
mp 1376 1567 1567
intro 4381
intro 4382
mp 1386 1567 4383
intro 4384
dne 4385
mp 1376 4380 4386
intro 4387
mp 1387 1567 1567
intro 4389
intro 4390
mp 1389 1567 4391
intro 4392
dne 4393
mp 1387 4388 4394
intro 4395
mp 1341 1567 1567
intro 4397
intro 4398
mp 1389 1567 4399
intro 4400
dne 4401
mp 1341 4396 4402
intro 4403
mp 1390 1567 1567
intro 4405
intro 4406
mp 1392 1567 4407
intro 4408
dne 4409
mp 1390 4404 4410
intro 4411
mp 1339 1567 1567
intro 4413
intro 4414
mp 1392 1567 4415
intro 4416
dne 4417
mp 1339 4412 4418
intro 4419
mp 1393 4420 1567
intro 4421
intro 4422
gen 4423
gen 4424
gen 4425
gen 4426
gen 4427
mp 1400 4260 4428
intro 4429
imp 1269 89
all 4431
imp 760 1605
all 4433
all 4434
imp 4435 854
imp 4436 89
imp 4437 89
imp 252 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
spec 912 132 1567
spec 4449 5 4450
imp 2464 89
all 4452
imp 760 1684
all 4454
all 4455
imp 4456 854
imp 4457 89
imp 4458 89
imp 252 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
spec 912 272 1567
spec 4470 132 4471
* 17 596
* 4473 1
= 4474 272
imp 4475 89
all 4476
imp 4477 89
= 1708 117
imp 4479 89
all 4480
imp 4481 89
* 17 117
= 4474 4483
imp 4484 89
all 4485
imp 4486 89
* 117 767
* 4488 1
= 4489 153
imp 4490 89
all 4491
imp 4492 89
imp 4493 2115
imp 1224 4494
* 151 1
= 4496 2984
imp 4497 89
all 4498
imp 4499 89
imp 4500 917
imp 1377 4501
all 4502
spec 1233 5 1567
spec 4503 589 4504
spec 4495 17 4505
= 1048 0
spec 49 17 1567
subst 4507 0 5 1766 4508
= 1 4483
refl 3417
law 4511
subst 4510 3417 132 1567 4512
subst 3479 3417 0 4509 4513
mp 2042 1567 4514
intro 4515
mp 1841 4506 4516
= 4489 5
imp 4518 89
all 4519
imp 4520 89
subst 4521 132 3417 4513 1567
mp 4487 4517 4522
mp 4482 1567 4523
intro 4524
= 4474 5
imp 4526 89
all 4527
imp 4528 89
= 4489 17
imp 4530 89
all 4531
imp 4532 89
imp 917 4521
imp 4533 4534
* 132 800
* 4536 1
= 4537 17
imp 4538 89
all 4539
imp 4540 89
= 4537 5
imp 4542 89
all 4543
imp 4544 89
imp 917 4545
imp 4541 4546
all 4547
spec 925 927 1567
spec 4548 1 4549
spec 4535 132 4550
imp 3218 1605
all 4552
all 4553
s 4536
+ 4555 1
= 4556 3224
imp 4557 89
all 4558
imp 4559 89
+ 3229 4536
= 17 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4560 4566
imp 4567 89
imp 4568 89
imp 4554 4569
imp 4570 89
imp 4571 89
imp 252 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
= 639 589
imp 4581 89
all 4582
imp 4583 89
= 4003 596
imp 4585 89
all 4586
imp 4587 89
imp 3163 1684
all 4589
all 4590
* 272 1239
s 4592
+ 4593 1
= 4594 3169
imp 4595 89
all 4596
imp 4597 89
+ 3174 4592
= 17 4599
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
imp 4598 4604
imp 4605 89
imp 4606 89
imp 4591 4607
imp 4608 89
imp 4609 89
imp 252 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 2516 4521
imp 4618 4619
imp 4588 4620
= 4014 767
imp 4622 89
all 4623
imp 4624 89
= 174 2546
imp 4626 89
all 4627
imp 4628 89
imp 4629 2087
all 4630
all 4631
s 2437
* 4633 5
s 4634
= 639 4635
imp 4636 89
all 4637
imp 4638 89
* 1 4635
+ 4640 132
= 17 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4639 4646
imp 4647 89
imp 4648 89
imp 4632 4649
imp 4650 89
imp 4651 89
imp 252 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 2573 917
imp 4660 4661
imp 4625 4662
all 4663
s 1589
= 174 4665
imp 4666 89
all 4667
imp 4668 89
imp 4669 2611
all 4670
all 4671
s 2489
* 4673 5
s 4674
= 639 4675
imp 4676 89
all 4677
imp 4678 89
* 1 4675
+ 4680 132
= 17 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 4679 4686
imp 4687 89
imp 4688 89
imp 4672 4689
imp 4690 89
imp 4691 89
imp 252 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 2625 917
imp 4700 4701
imp 4032 4702
all 4703
all 4704
v n15
* 5 4706
s 4707
+ 4708 1
= 4709 278
imp 4710 89
all 4711
imp 4712 89
+ 283 4707
= 132 4714
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 4713 4719
imp 4720 89
imp 271 4721
imp 1170 4722
all 4723
all 4724
imp 4725 1189
imp 4726 89
imp 4727 89
imp 252 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 1001 4722
all 4737
all 4738
imp 4739 1036
imp 4740 89
imp 4741 89
imp 252 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 917
imp 4736 4751
imp 137 4752
all 4753
all 4754
all 4755
spec 1221 589 1567
spec 4756 376 4757
spec 4705 272 4758
spec 4664 927 4759
spec 4621 1 4760
= 1583 132
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
= 1662 5
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
= 7 596
imp 4772 89
all 4773
imp 4774 89
imp 4771 4775
spec 636 272 1567
spec 4776 117 4777
mp 4766 4778 1567
mp 4584 4761 4779
imp 2011 1189
imp 4781 89
imp 4782 89
imp 252 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 1282 1684
all 4792
all 4793
imp 4794 1302
imp 4795 89
imp 4796 89
imp 252 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
= 3337 3169
imp 4806 89
all 4807
imp 4808 89
+ 3174 3335
= 17 4810
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 4809 4815
imp 4816 89
imp 4817 89
imp 4591 4818
imp 4819 89
imp 4820 89
imp 252 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4805 4829
spec 3408 117 3409
spec 4830 5 4831
mp 4791 4832 1567
mp 4580 4780 4833
mp 2464 4834 1567
mp 4529 4551 4835
spec 2521 1 1567
mp 2464 4837 1567
mp 445 4836 4838
mp 4478 4525 4839
intro 4840
imp 4805 4100
spec 4842 5 1567
mp 4791 4843 1567
mp 4261 4841 4844
mp 89 1567 4845
intro 4846
gen 4847
mp 4453 4472 4848
intro 4849
dne 4850
mp 89 1567 4851
intro 4852
gen 4853
mp 4432 4451 4854
intro 4855
dne 4856
intro 4857
dne 4858
intro 4859
mp 1320 1567 4860
imp 2022 89
all 4862
spec 4470 17 4471
= 70 272
imp 4865 89
all 4866
imp 4867 89
= 1418 17
imp 4869 89
all 4870
imp 4871 89
imp 917 1422
imp 4872 4873
all 4874
spec 925 5 1567
spec 4875 1 4876
spec 923 132 4877
imp 2436 4311
imp 4879 89
imp 4880 89
imp 252 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
= 1662 272
imp 4890 89
all 4891
imp 4892 89
= 4003 2491
imp 4894 89
all 4895
imp 4896 89
+ 2496 272
= 17 4898
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 4897 4903
imp 4904 89
imp 4905 89
imp 2488 4906
imp 4907 89
imp 4908 89
imp 252 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4805 921
imp 4917 4918
imp 4893 4919
= 2065 589
imp 4921 89
all 4922
imp 4923 89
= 639 2548
imp 4925 89
all 4926
imp 4927 89
+ 2553 132
= 17 4929
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 4928 4934
imp 4935 89
imp 4936 89
imp 2545 4937
imp 4938 89
imp 4939 89
imp 252 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 2433 2087
all 4949
all 4950
imp 4951 2453
imp 4952 89
imp 4953 89
imp 252 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 917
imp 4948 4963
imp 4924 4964
all 4965
= 3124 117
imp 4967 89
all 4968
imp 4969 89
= 174 2071
imp 4971 89
all 4972
imp 4973 89
imp 4974 2611
all 4975
all 4976
* 4665 5
s 4978
= 639 4979
imp 4980 89
all 4981
imp 4982 89
* 1 4979
+ 4984 132
= 17 4985
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 4983 4990
imp 4991 89
imp 4992 89
imp 4977 4993
imp 4994 89
imp 4995 89
imp 252 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 4701
imp 4970 5005
all 5006
all 5007
spec 4756 272 4757
spec 5008 117 5009
spec 4966 5 5010
spec 4920 1 5011
mp 4765 5012 1567
mp 4889 5013 1567
mp 2022 5014 1567
mp 917 4878 5015
spec 443 17 1567
spec 4842 1 1567
mp 2022 5018 1567
mp 1370 5017 5019
intro 5020
mp 445 5016 5021
mp 4868 1567 5022
intro 5023
gen 5024
mp 4863 4864 5025
intro 5026
dne 5027
intro 5028
gen 5029
intro 5030
mp 1321 4861 5031
intro 5032
intro 5033
intro 5034
intro 5035
intro 5036
gen 5037
gen 5038
gen 5039
gen 5040
gen 5041
mp 1333 4430 5042
intro 5043
spec 333 1 1567
= 132 198
imp 5046 89
all 5047
spec 203 117 1567
mp 1377 5049 1567
= 153 17
* 153 198
= 5052 225
* 151 198
* 117 198
= 5054 5055
= 151 117
imp 5056 5057
* 1128 198
= 5059 226
= 1128 5
imp 5060 5061
all 5062
spec 234 153 1567
spec 5063 17 5064
spec 5058 1 5065
= 4496 331
* 151 272
= 5068 1
* 132 117
* 5070 5
* 272 132
* 5072 17
= 5073 1
* 1 272
= 1273 5075
spec 66 132 1567
spec 5076 17 5077
subst 5074 151 3779 5078 1567
* 117 132
* 5 5080
= 1 5073
* 5080 5
* 132 272
* 5084 17
= 5085 1
* 5 132
* 117 5087
* 17 272
* 132 5089
= 5090 1
* 3774 132
* 3779 1
* 17 1418
= 5093 5094
* 153 1
* 117 59
= 5096 5097
all 5098
spec 86 5 1567
spec 5099 117 5100
spec 5095 132 5101
* 153 132
= 5068 5075
refl 5103
law 5105
subst 5104 153 3774 3789 5106
= 1 5068
* 132 70
= 4496 5109
* 3023 1
* 272 59
= 5111 5112
all 5113
spec 86 117 1567
spec 5114 5 5115
spec 5110 132 5116
subst 5108 5103 5088 5117 5106
subst 5091 5103 5092 5107 5118
subst 5091 5092 5081 5102 5119
* 117 2984
* 132 2994
= 5122 1418
spec 5076 5 5077
refl 5121
law 5125
subst 5123 2984 5087 5124 5126
* 5084 1
* 132 1273
= 5128 5129
spec 5114 132 5115
spec 5130 5 5131
subst 5086 5121 5088 5127 5132
subst 5086 5088 5081 5120 5133
= 5073 1369
spec 5076 117 5077
refl 5071
law 5137
subst 5135 5070 5080 5136 5138
subst 5074 5083 5081 5134 5139
subst 5082 5071 5081 5140 5138
subst 5069 5092 5081 5102 5107
subst 5069 5081 5071 5141 5142
subst 5069 5071 3779 5079 5143
subst 5067 132 198 1567 5144
mp 5053 5066 5145
mp 5051 1567 5146
intro 5147
gen 5148
mp 5048 5050 5149
intro 5150
dne 5151
mp 914 5045 5152
intro 5153
mp 335 1567 5154
intro 5155
gen 5156
mp 1228 1567 5157
intro 5158
dne 5159
intro 5160
intro 5161
gen 5162
gen 5163
gen 5164
mp 1234 5044 5165
intro 5166
spec 4470 1 4471
= 1418 117
imp 5169 89
all 5170
imp 5171 89
= 4003 1288
imp 5173 89
all 5174
imp 5175 89
+ 1293 272
= 17 5177
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
imp 5176 5182
imp 5183 89
imp 5184 89
imp 4088 5185
imp 5186 89
imp 5187 89
imp 252 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
s 3420
+ 5197 1
= 5198 1288
imp 5199 89
all 5200
imp 5201 89
+ 1293 3420
= 17 5203
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
imp 5202 5208
imp 5209 89
imp 5210 89
imp 4088 5211
imp 5212 89
imp 5213 89
imp 252 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
s 3488
+ 5223 1
= 5224 2439
imp 5225 89
all 5226
imp 5227 89
+ 2444 3488
= 17 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5228 5234
imp 5235 89
imp 5236 89
imp 4129 5237
imp 5238 89
imp 5239 89
imp 252 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 4140 3086
imp 5248 5249
imp 2485 2087
all 5251
all 5252
= 639 2491
imp 5254 89
all 5255
imp 5256 89
+ 2496 132
= 17 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5257 5263
imp 5264 89
imp 5265 89
imp 5253 5266
imp 5267 89
imp 5268 89
imp 252 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5253 2505
imp 5278 89
imp 5279 89
imp 252 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 109
imp 5277 5289
all 5290
imp 2614 1072
imp 5292 89
imp 5293 89
imp 252 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 2625 109
imp 5302 5303
all 5304
all 5305
spec 1088 589 1567
spec 5306 132 5307
spec 5291 331 5308
spec 5250 17 5309
imp 588 1684
all 5311
all 5312
= 5224 1942
imp 5314 89
all 5315
imp 5316 89
+ 1947 3488
= 17 5318
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 5317 5323
imp 5324 89
imp 5325 89
imp 5313 5326
imp 5327 89
imp 5328 89
imp 252 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
+ 1589 596
= 174 5338
imp 5339 89
all 5340
imp 5341 89
imp 5342 1684
all 5343
all 5344
* 596 117
s 5346
+ 5347 1
+ 800 272
s 5349
* 5350 5
s 5351
= 5348 5352
imp 5353 89
all 5354
imp 5355 89
* 1 5352
+ 5357 5346
= 17 5358
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
imp 5356 5363
imp 5364 89
imp 5365 89
imp 5345 5366
imp 5367 89
imp 5368 89
imp 252 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 1698 5377
+ 1668 589
= 174 5379
imp 5380 89
all 5381
imp 5382 89
imp 5383 2087
all 5384
all 5385
* 767 117
s 5387
+ 5388 1
+ 1239 132
s 5390
* 5391 5
s 5392
= 5389 5393
imp 5394 89
all 5395
imp 5396 89
* 1 5393
+ 5398 5387
= 17 5399
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 5397 5404
imp 5405 89
imp 5406 89
imp 5386 5407
imp 5408 89
imp 5409 89
imp 252 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 3376 5418
all 5419
= 4014 2439
imp 5421 89
all 5422
imp 5423 89
+ 2444 589
= 17 5425
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
imp 5424 5430
imp 5431 89
imp 5432 89
imp 2436 5433
imp 5434 89
imp 5435 89
imp 252 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 760 2611
all 5445
all 5446
imp 5447 854
imp 5448 89
imp 5449 89
imp 252 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
+ 2071 589
= 174 5459
imp 5460 89
all 5461
imp 5462 89
imp 5463 2611
all 5464
all 5465
+ 1589 132
s 5467
* 5468 5
s 5469
= 1130 5470
imp 5471 89
all 5472
imp 5473 89
* 1 5470
+ 5475 1128
= 17 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 5474 5481
imp 5482 89
imp 5483 89
imp 5466 5484
imp 5485 89
imp 5486 89
imp 252 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5458 5495
all 5496
all 5497
imp 2516 5498
imp 760 4722
all 5500
all 5501
imp 5502 854
imp 5503 89
imp 5504 89
imp 252 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 1124 4722
all 5514
all 5515
imp 5516 1148
imp 5517 89
imp 5518 89
imp 252 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5513 5527
all 5528
all 5529
imp 3376 5530
all 5531
spec 1165 589 1567
spec 5532 272 5533
spec 5499 117 5534
mp 5444 5535 1567
spec 5420 5 5536
spec 5378 1 5537
mp 4446 5538 1567
subst 5337 552 132 1567 5539
mp 5222 5310 5540
mp 5196 5541 1567
= 331 331
= 1418 2984
imp 5544 89
spec 5545 1 1567
mp 5543 5546 3073
intro 5547
subst 1277 331 17 5542 5548
mp 5172 1567 5549
intro 5550
gen 5551
mp 4448 5168 5552
intro 5553
dne 5554
mp 335 1567 5555
intro 5556
gen 5557
mp 136 1567 5558
intro 5559
dne 5560
intro 5561
intro 5562
intro 5563
gen 5564
gen 5565
gen 5566
gen 5567
gen 5568
mp 1222 5167 5569
intro 5570
imp 870 1105
all 5572
all 5573
imp 5574 986
imp 5575 89
imp 5576 89
imp 252 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
+ 767 866
= 174 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 1105
all 5591
all 5592
+ 589 638
s 5594
* 5595 5
s 5596
= 1130 5597
imp 5598 89
all 5599
imp 5600 89
* 1 5597
+ 5602 1128
= 17 5603
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
imp 5601 5608
imp 5609 89
imp 5610 89
imp 5593 5611
imp 5612 89
imp 5613 89
imp 252 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5585 5622
all 5623
imp 1161 5624
all 5625
+ 596 0
= 174 5627
imp 5628 89
all 5629
imp 5630 89
imp 5631 1017
all 5632
all 5633
s 5070
+ 5635 1
+ 272 0
s 5637
* 5638 5
s 5639
= 5636 5640
imp 5641 89
all 5642
imp 5643 89
* 1 5640
+ 5645 5070
= 17 5646
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
imp 5644 5651
imp 5652 89
imp 5653 89
imp 5634 5654
imp 5655 89
imp 5656 89
imp 252 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 2205 5665
all 5666
ind 1161
+ 767 0
= 174 5669
imp 5670 89
all 5671
imp 5672 89
imp 5673 1105
all 5674
all 5675
+ 589 0
s 5677
* 5678 5
s 5679
= 742 5680
imp 5681 89
all 5682
imp 5683 89
* 1 5680
+ 5685 117
= 17 5686
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 5684 5691
imp 5692 89
imp 5693 89
imp 5676 5694
imp 5695 89
imp 5696 89
imp 252 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
= 1 69
= 70 17
mp 2205 2222 1567
subst 2191 1 51 5708 2240
spec 53 5 1567
subst 5707 51 1 5709 5710
refl 59
law 5712
subst 5706 59 5 5711 5713
= 4003 1942
imp 5715 89
all 5716
imp 5717 89
+ 1947 272
= 17 5719
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
imp 5718 5724
imp 5725 89
imp 5726 89
imp 2225 5727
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
+ 17 0
= 1 3969
add0 17
law 5741
refl 5739
law 5743
subst 5740 5739 17 5742 5744
subst 5738 17 5739 5745 1567
subst 5705 5 59 5714 5746
intro 5747
gen 5748
mp 5667 5668 5749
= 5 5075
imp 5751 89
imp 1269 5752
imp 5753 89
imp 5754 89
all 5755
imp 1876 1255
all 5757
all 5758
imp 5759 1896
imp 5760 89
imp 5761 89
imp 252 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
= 5 3314
imp 5771 89
imp 2022 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5770 5777
imp 870 1605
all 5779
all 5780
imp 5781 986
imp 5782 89
imp 5783 89
imp 252 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
= 5 3432
imp 5793 89
imp 1698 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5792 5799
all 5800
spec 1058 132 1567
spec 5801 5 5802
spec 5778 1 5803
mp 5585 5804 1567
+ 800 1286
= 174 5806
imp 5807 89
all 5808
imp 5809 89
imp 5810 1255
all 5811
all 5812
+ 596 640
s 5814
* 5815 5
s 5816
= 3728 5817
imp 5818 89
all 5819
imp 5820 89
* 1 5817
+ 5822 3726
= 17 5823
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 5821 5828
imp 5829 89
imp 5830 89
imp 5813 5831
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
+ 1239 2437
= 174 5843
imp 5844 89
all 5845
imp 5846 89
imp 5847 1605
all 5848
all 5849
s 5586
* 5851 5
s 5852
= 742 5853
imp 5854 89
all 5855
imp 5856 89
* 1 5853
+ 5858 117
= 17 5859
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
imp 5857 5864
imp 5865 89
imp 5866 89
imp 5850 5867
imp 5868 89
imp 5869 89
imp 252 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
* 331 272
* 2984 589
= 5880 1
* 117 5075
* 132 927
= 5883 1418
subst 1763 5 5075 1567 1765
refl 5882
law 5886
subst 5884 5075 5 5885 5887
* 1 874
= 1 5883
= 5883 1
* 1048 272
* 5087 1
* 5 1418
= 5893 5894
spec 85 117 3442
spec 5895 272 5896
= 5880 3314
spec 3787 1 3788
refl 5879
law 5900
subst 5898 331 1048 5899 5901
= 1 5880
* 2984 1
* 132 59
= 5904 5905
spec 5114 1 5115
spec 5906 272 5907
subst 5903 5879 5882 5908 5901
subst 5891 5879 5892 5902 5909
subst 5891 5892 5889 5897 5910
subst 5890 5882 5889 5911 5887
subst 5881 5892 5889 5897 5902
subst 5881 5889 5882 5912 5913
subst 5881 5882 153 5888 5914
imp 588 1605
all 5916
all 5917
* 3488 800
s 5919
+ 5920 1
= 5921 1942
imp 5922 89
all 5923
imp 5924 89
+ 1947 5919
= 17 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 5925 5931
imp 5932 89
imp 5933 89
imp 5918 5934
imp 5935 89
imp 5936 89
imp 252 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
s 138
+ 132 173
+ 272 117
s 5948
= 5949 1
+ 17 132
+ 51 5951
+ 272 376
= 1 5953
= 5953 1
+ 51 17
+ 132 5956
+ 272 3926
= 5958 1
+ 51 138
+ 51 5948
= 5961 309
+ 1 272
= 1334 5963
spec 15 132 1567
spec 5964 17 5965
refl 5960
law 5967
subst 5962 138 5951 5966 5968
+ 272 309
+ 51 1334
= 5970 5971
+ 589 8
+ 5 1583
= 5973 5974
all 5975
spec 34 132 1567
spec 5976 51 5977
spec 5972 17 5978
subst 5959 5960 5952 5969 5979
= 5953 1334
= 376 1
+ 17 51
+ 1 117
= 118 5984
spec 15 17 1567
spec 5985 51 5986
= 1 3961
= 3961 1
s 5739
= 3970 198
refl 5990
law 5992
subst 5991 5739 17 5742 5993
addS 17 0
law 5995
subst 5989 5990 173 5994 5996
refl 5983
law 5998
subst 5988 5983 173 5997 5999
subst 5982 5983 5956 5987 6000
refl 5947
law 6002
subst 5981 173 5956 6001 6003
subst 5955 5957 5952 5980 6004
subst 5954 5947 5952 6005 6003
+ 5951 51
+ 117 272
+ 6008 51
= 6009 1
+ 17 3928
+ 117 309
+ 51 118
= 6012 6013
+ 132 8
+ 5 133
= 6015 6016
all 6017
spec 34 17 1567
spec 6018 51 6019
spec 6014 132 6020
+ 17 3966
+ 272 51
+ 117 6023
= 6024 118
spec 5964 51 5965
refl 6022
law 6027
subst 6025 3966 3928 6026 6028
+ 6008 1
+ 117 1334
= 6030 6031
+ 132 5
+ 6033 1
= 6034 6015
all 6035
spec 23 17 1567
spec 6036 132 6037
spec 6032 51 6038
subst 6010 6022 6011 6029 6039
subst 6010 6011 5952 6021 6040
s 5951
= 1 6009
+ 5951 0
s 6044
+ 6008 0
s 6046
= 6047 198
add0 5951
law 6049
refl 6045
law 6051
subst 6048 6044 5951 6050 6052
addS 5951 0
law 6054
subst 6010 6045 6042 6053 6055
refl 6007
law 6057
subst 6043 6007 6042 6056 6058
= 5949 198
refl 5946
law 6061
subst 6060 138 5951 5966 6062
subst 5950 6042 6007 6059 6063
subst 5950 6007 5952 6041 6064
subst 5950 5952 5947 6006 6065
+ 800 596
= 174 6067
imp 6068 89
all 6069
imp 6070 89
imp 6071 1255
all 6072
all 6073
+ 596 272
s 6075
* 6076 5
s 6077
= 5198 6078
imp 6079 89
all 6080
imp 6081 89
* 1 6078
+ 6083 3420
= 17 6084
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 6082 6089
imp 6090 89
imp 6091 89
imp 6074 6092
imp 6093 89
imp 6094 89
imp 252 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
+ 1239 767
= 174 6104
imp 6105 89
all 6106
imp 6107 89
imp 6108 1605
all 6109
all 6110
s 1120
* 6112 5
s 6113
= 742 6114
imp 6115 89
all 6116
imp 6117 89
* 1 6114
+ 6119 117
= 17 6120
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 6118 6125
imp 6126 89
imp 6127 89
imp 6111 6128
imp 6129 89
imp 6130 89
imp 252 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
s 6104
= 174 6140
imp 6141 89
all 6142
imp 6143 89
imp 6144 1605
all 6145
all 6146
s 6112
* 6148 5
s 6149
= 3289 6150
imp 6151 89
all 6152
imp 6153 89
* 1 6150
+ 6155 3287
= 17 6156
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
imp 6154 6161
imp 6162 89
imp 6163 89
imp 6147 6164
imp 6165 89
imp 6166 89
imp 252 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6139 6175
imp 870 1684
all 6177
all 6178
= 3337 879
imp 6180 89
all 6181
imp 6182 89
+ 884 3335
= 17 6184
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
imp 6183 6189
imp 6190 89
imp 6191 89
imp 6179 6192
imp 6193 89
imp 6194 89
imp 252 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 4467 6203
all 6204
spec 907 272 1567
spec 6205 138 6206
spec 6176 331 6207
= 5348 6114
imp 6209 89
all 6210
imp 6211 89
+ 6119 5346
= 17 6213
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 6212 6218
imp 6219 89
imp 6220 89
imp 6111 6221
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
imp 2022 6232
spec 6233 1 1567
mp 1269 6234 1567
mp 6103 6208 6235
subst 5945 5946 5947 6066 6236
subst 5878 5879 153 5915 6237
intro 6238
mp 5751 1567 1567
intro 6240
intro 6241
mp 5753 1567 6242
intro 6243
dne 6244
mp 5751 6239 6245
intro 6246
mp 1269 1567 1567
intro 6248
intro 6249
mp 5753 1567 6250
intro 6251
dne 6252
mp 1269 6247 6253
intro 6254
mp 5754 6255 1567
mp 5842 1567 6256
intro 6257
gen 6258
mp 5756 5805 6259
intro 6260
dne 6261
intro 6262
gen 6263
intro 6264
gen 6265
mp 5626 5750 6266
intro 6267
gen 6268
gen 6269
gen 6270
mp 1166 5571 6271
intro 6272
imp 1876 1017
all 6274
all 6275
imp 6276 1926
imp 6277 89
imp 6278 89
imp 252 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6276 1896
imp 6288 89
imp 6289 89
imp 252 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6298 109
imp 6287 6299
all 6300
all 6301
imp 1087 6302
all 6303
= 639 239
imp 6305 89
all 6306
imp 6307 89
+ 244 132
= 17 6309
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
imp 6308 6314
imp 6315 89
imp 6316 89
imp 2856 6317
imp 6318 89
imp 6319 89
imp 252 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 2856 958
imp 6329 89
imp 6330 89
imp 252 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 109
imp 6328 6340
all 6341
all 6342
ind 1087
imp 2205 970
spec 972 17 1567
spec 6345 1 6346
mp 6339 6347 1567
subst 2191 1 51 6348 2240
spec 6345 5 6346
mp 6328 6350 1567
subst 2380 51 1 6349 6351
intro 6352
intro 6353
gen 6354
gen 6355
mp 6343 6344 6356
= 17 3786
imp 6358 89
imp 1580 6359
imp 6360 89
imp 6361 89
all 6362
imp 3218 1105
all 6364
all 6365
imp 6366 3238
imp 6367 89
imp 6368 89
imp 252 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 1313 5752
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6377 6382
imp 870 1255
all 6384
all 6385
imp 6386 986
imp 6387 89
imp 6388 89
imp 252 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 1619 5772
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6397 6402
all 6403
spec 1058 117 1567
spec 6404 17 6405
spec 6383 5 6406
mp 6287 6407 1567
= 17 5075
imp 6409 89
imp 1313 6410
imp 6411 89
imp 6412 89
all 6413
= 639 3224
imp 6415 89
all 6416
imp 6417 89
+ 3229 132
= 17 6419
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
imp 6418 6424
imp 6425 89
imp 6426 89
imp 6366 6427
imp 6428 89
imp 6429 89
imp 252 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
imp 3163 1255
all 6439
all 6440
imp 6441 3183
imp 6442 89
imp 6443 89
imp 252 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 2464 5772
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6452 6457
spec 5801 117 5802
spec 6458 5 6459
mp 6438 6460 1567
= 117 17
= 132 1
* 17 589
= 6464 1
mp 6409 1567 1567
intro 6466
intro 6467
mp 6411 1567 6468
intro 6469
dne 6470
subst 2181 17 5075 6471 2183
= 6464 3314
imp 1285 4285
imp 6474 89
imp 6475 89
imp 252 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
= 4003 2439
imp 6485 89
all 6486
imp 6487 89
+ 2444 272
= 17 6489
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
imp 6488 6494
imp 6495 89
imp 6496 89
imp 2436 6497
imp 6498 89
imp 6499 89
imp 252 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 2464 2380
imp 6508 6509
imp 2488 5266
imp 6511 89
imp 6512 89
imp 252 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 2516 109
imp 6521 6522
all 6523
spec 6524 5 1567
spec 6510 1 6525
= 117 273
imp 6527 89
imp 6484 6528
mp 6484 1567 1567
intro 6530
intro 6531
mp 6529 1567 6532
intro 6533
dne 6534
mp 6484 6526 6535
mp 1313 1567 1567
intro 6537
intro 6538
mp 6411 1567 6539
intro 6540
dne 6541
mp 1313 6536 6542
refl 273
law 6544
subst 6473 5 1 6543 6545
subst 6465 5075 17 6472 6546
mp 6527 1567 1567
intro 6548
intro 6549
mp 6529 1567 6550
intro 6551
dne 6552
subst 6463 273 17 6547 6553
mp 6462 1567 6554
intro 6555
gen 6556
mp 6414 6461 6557
intro 6558
dne 6559
mp 37 1567 6560
intro 6561
gen 6562
mp 6363 6408 6563
intro 6564
dne 6565
intro 6566
intro 6567
gen 6568
gen 6569
intro 6570
gen 6571
mp 6304 6357 6572
gen 6573
mp 1089 6273 6574
intro 6575
imp 6363 89
= 117 5075
imp 6578 89
imp 1313 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
* 640 17
s 6585
= 7 6586
imp 6587 89
all 6588
imp 6589 89
* 1 6586
+ 6591 5
= 117 6592
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
imp 6590 6597
imp 6598 89
imp 6599 89
all 6600
= 272 264
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
imp 262 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
all 6611
spec 413 5 1567
spec 6612 1 6613
spec 411 117 6614
= 132 3314
imp 6616 89
imp 2464 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
spec 6620 1 1567
= 132 245
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 243 6628
imp 6629 89
= 589 264
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 262 6635
imp 6636 89
= 589 1097
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
imp 1096 6642
imp 6643 89
imp 6637 6644
imp 1170 6645
all 6646
all 6647
= 174 1175
imp 6649 89
all 6650
imp 6651 89
+ 1180 17
= 132 6653
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 6652 6658
imp 6659 89
imp 6660 89
imp 6648 6661
imp 6662 89
imp 6663 89
imp 6630 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
spec 1311 17 1567
= 237 2929
imp 6671 89
all 6672
imp 6673 89
* 1 2929
+ 6675 51
= 117 6676
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
imp 6674 6681
imp 6682 89
* 276 132
s 6684
= 1004 6685
imp 6686 89
all 6687
imp 6688 89
* 1 6685
+ 6690 1002
= 272 6691
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
imp 6689 6696
imp 6697 89
imp 824 6698
imp 1001 6699
all 6700
all 6701
imp 6702 6600
imp 6703 89
imp 6704 89
imp 6683 6705
imp 6706 89
spec 6667 5 1567
mp 6683 1567 1567
= 742 2437
imp 6710 89
all 6711
imp 6712 89
= 7 461
imp 6714 89
all 6715
imp 6716 89
* 1 461
+ 6718 5
= 589 6719
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 6717 6724
imp 6725 89
s 376
* 6727 272
s 6728
= 1092 6729
imp 6730 89
all 6731
imp 6732 89
* 1 6729
+ 6734 1090
= 589 6735
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
imp 6733 6740
imp 6741 89
imp 6726 6742
imp 6713 6743
* 276 589
s 6745
= 1242 6746
imp 6747 89
all 6748
imp 6749 89
* 1 6746
+ 6751 1240
= 596 6752
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
imp 6750 6757
imp 6758 89
imp 605 6759
imp 3163 6760
all 6761
spec 6762 5 1567
spec 6744 1 6763
= 1662 1286
imp 6765 89
all 6766
imp 6767 89
= 742 767
imp 6769 89
all 6770
imp 6771 89
= 2065 5
imp 6773 89
all 6774
imp 6775 89
imp 6776 2784
imp 6772 6777
= 639 17
imp 6779 89
all 6780
imp 6781 89
= 639 5
imp 6783 89
all 6784
imp 6785 89
imp 113 6786
imp 6782 6787
all 6788
spec 130 6 1567
spec 6789 589 6790
spec 6778 866 6791
mp 1001 6792 1567
spec 107 589 1567
mp 6768 6793 6794
mp 1876 6764 6795
mp 824 6796 1567
intro 6797
intro 6798
gen 6799
gen 6800
mp 6702 1567 6801
mp 6599 6802 1567
intro 6803
mp 6704 6709 6804
intro 6805
mp 6707 6708 6806
intro 6807
mp 6669 6670 6808
intro 6809
mp 1313 1567 6810
* 1880 17
s 6812
= 929 6813
imp 6814 89
all 6815
imp 6816 89
* 1 6813
+ 6818 927
= 117 6819
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
imp 6817 6824
imp 6825 89
= 639 6813
imp 6827 89
all 6828
imp 6829 89
+ 6818 132
= 117 6831
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
imp 6830 6836
imp 6837 89
* 3222 117
s 6839
= 4003 6840
imp 6841 89
all 6842
imp 6843 89
* 1 6840
+ 6845 272
= 132 6846
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
imp 6844 6851
imp 6852 89
= 7 6840
imp 6854 89
all 6855
imp 6856 89
+ 6845 5
= 132 6858
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 6857 6863
imp 6864 89
imp 6865 6463
imp 6853 6866
* 3167 132
s 6868
= 174 6869
imp 6870 89
all 6871
imp 6872 89
* 1 6869
+ 6874 17
= 272 6875
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
imp 6873 6880
imp 6881 89
= 7 6869
imp 6883 89
all 6884
imp 6885 89
+ 6874 5
= 272 6887
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
imp 6886 6892
imp 6893 89
imp 6894 109
imp 6882 6895
all 6896
= 174 461
imp 6898 89
all 6899
imp 6900 89
+ 6718 17
= 589 6902
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 6901 6907
imp 6908 89
imp 6726 109
imp 6909 6910
all 6911
all 6912
= 596 539
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
imp 537 6918
imp 6919 89
= 596 694
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 693 6925
imp 6926 89
imp 6927 109
imp 6920 6928
all 6929
all 6930
all 6931
spec 707 17 1567
spec 6932 5 6933
spec 6913 638 6934
spec 6897 117 6935
spec 6867 5075 6936
mp 6838 6937 1567
= 4003 640
imp 6939 89
all 6940
imp 6941 89
= 4014 866
imp 6943 89
all 6944
imp 6945 89
* 866 117
s 6947
= 7 6948
imp 6949 89
all 6950
imp 6951 89
* 1 6948
+ 6953 5
= 132 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 6952 6959
imp 6960 89
= 837 6840
imp 6962 89
all 6963
imp 6964 89
+ 6845 835
= 132 6966
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
imp 6965 6971
imp 6972 89
imp 6961 6973
imp 6946 6974
imp 1876 6699
all 6976
spec 6977 132 1567
spec 6975 1 6978
spec 97 638 1567
mp 6942 6979 6980
mp 6599 6981 1567
mp 6826 6938 6982
mp 6578 6811 6983
intro 6984
mp 6581 6623 6985
intro 6986
mp 6622 1567 6987
intro 6988
gen 6989
mp 6601 6615 6990
intro 6991
dne 6992
intro 6993
mp 985 1567 1567
intro 6995
intro 6996
mp 987 1567 6997
intro 6998
dne 6999
mp 985 6994 7000
intro 7001
mp 873 1567 1567
intro 7003
intro 7004
mp 987 1567 7005
intro 7006
dne 7007
mp 873 7002 7008
intro 7009
mp 988 1567 1567
intro 7011
intro 7012
mp 990 1567 7013
intro 7014
dne 7015
mp 988 7010 7016
intro 7017
mp 252 1567 1567
intro 7019
intro 7020
mp 990 1567 7021
intro 7022
dne 7023
mp 252 7018 7024
intro 7025
mp 991 7026 1567
mp 6584 1567 7027
intro 7028
gen 7029
mp 993 1567 7030
intro 7031
dne 7032
mp 6577 1567 7033
intro 7034
gen 7035
mp 996 1567 7036
intro 7037
dne 7038
intro 7039
gen 7040
gen 7041
gen 7042
mp 1059 6576 7043
intro 7044
= 5 51
= 639 2929
imp 7047 89
all 7048
imp 7049 89
+ 6675 132
= 117 7051
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
imp 7050 7056
imp 7057 89
= 7 2929
imp 7059 89
all 7060
imp 7061 89
+ 6675 5
= 117 7063
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
imp 7062 7068
imp 7069 89
= 117 1
imp 7070 7071
imp 7058 7072
= 174 3007
imp 7074 89
all 7075
imp 7076 89
* 1 3007
+ 7078 17
= 132 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 7077 7084
imp 7085 89
= 7 3007
imp 7087 89
all 7088
imp 7089 89
+ 7078 5
= 132 7091
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
imp 7090 7096
imp 7097 89
imp 7098 109
imp 7086 7099
all 7100
= 589 539
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
imp 537 7106
imp 7107 89
= 589 694
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 693 7113
imp 7114 89
imp 7115 109
imp 7108 7116
all 7117
all 7118
all 7119
spec 707 5 1567
spec 7120 1 7121
spec 705 0 7122
spec 7101 17 7123
spec 7073 51 7124
mp 957 7125 1567
mp 252 7126 1567
intro 7127
mp 957 1567 1567
intro 7129
intro 7130
mp 959 1567 7131
intro 7132
dne 7133
mp 957 7128 7134
intro 7135
mp 945 1567 1567
intro 7137
intro 7138
mp 959 1567 7139
intro 7140
dne 7141
mp 945 7136 7142
intro 7143
mp 960 1567 1567
intro 7145
intro 7146
mp 962 1567 7147
intro 7148
dne 7149
mp 960 7144 7150
intro 7151
mp 962 1567 7021
intro 7153
dne 7154
mp 252 7152 7155
intro 7156
mp 963 7157 1567
mp 1558 1567 7158
intro 7159
gen 7160
mp 965 1567 7161
intro 7162
dne 7163
mp 7046 1567 7164
intro 7165
gen 7166
mp 968 1567 7167
intro 7168
dne 7169
intro 7170
gen 7171
gen 7172
mp 973 7045 7173
intro 7174
= 1273 117
imp 7176 89
all 7177
imp 7178 89
= 5905 17
spec 7177 59 1567
* 272 69
= 7182 1
* 2994 5
= 7184 1
= 7184 64
refl 5904
law 7187
subst 7186 2984 117 1567 7188
subst 7185 331 17 1567 7189
= 1 7184
* 2994 1
* 272 70
= 7192 7193
* 3031 1
* 589 59
= 7195 7196
all 7197
spec 86 132 1567
spec 7198 5 7199
spec 7194 1 7200
subst 7191 5904 5905 7201 7188
subst 7183 5904 17 7190 7202
mp 7180 7181 7203
intro 7204
mp 7179 1567 7205
intro 7206
gen 7207
mp 334 1567 7208
intro 7209
dne 7210
mp 4872 1567 7211
intro 7212
gen 7213
mp 334 1567 7214
intro 7215
dne 7216
intro 7217
intro 7218
gen 7219
gen 7220
gen 7221
mp 926 7175 7222
intro 7223
imp 997 89
all 7225
imp 7226 89
imp 911 7227
all 7228
imp 969 89
all 7230
imp 7231 89
ind 911
spec 7230 51 1567
spec 307 1 1567
mp 307 7234 7235
intro 7236
mp 7232 7233 7237
imp 6298 89
all 7239
imp 7240 89
spec 7239 1369 1567
* 117 589
s 7243
+ 7244 1
= 7245 1882
imp 7246 89
all 7247
imp 7248 89
+ 1887 7243
= 17 7250
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 7249 7255
imp 7256 89
imp 7257 89
imp 6276 7258
imp 7259 89
imp 7260 89
imp 252 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
imp 1047 7269
* 117 596
s 7271
+ 7272 1
= 7273 879
imp 7274 89
all 7275
imp 7276 89
+ 884 7271
= 17 7278
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 7277 7283
imp 7284 89
imp 7285 89
imp 5574 7286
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
imp 1119 7297
all 7298
spec 907 17 1567
spec 7299 5 7300
spec 7270 1 7301
mp 865 7302 1567
mp 904 7242 7303
intro 7304
mp 7241 1567 7305
intro 7306
gen 7307
mp 910 1567 7308
intro 7309
dne 7310
intro 7311
gen 7312
mp 7229 7238 7313
gen 7314
mp 913 7224 7315
intro 7316
* 132 589
s 7318
+ 7319 1
= 7320 1882
imp 7321 89
all 7322
imp 7323 89
+ 1887 7318
= 17 7325
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 7324 7330
imp 7331 89
imp 7332 89
imp 6276 7333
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
* 272 596
s 7345
+ 7346 1
= 7347 3224
imp 7348 89
all 7349
imp 7350 89
+ 3229 7345
= 17 7352
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 7351 7357
imp 7358 89
imp 7359 89
imp 6366 7360
imp 7361 89
imp 7362 89
imp 252 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
= 7 458
imp 7372 89
all 7373
imp 7374 89
* 1 458
+ 7376 5
= 589 7377
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
imp 7375 7382
imp 7383 89
imp 7384 271
imp 3218 7385
all 7386
all 7387
imp 7388 89
imp 7359 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
all 7395
imp 605 271
imp 3163 7397
all 7398
all 7399
imp 7400 89
imp 3182 7401
imp 7402 89
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
= 800 769
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
imp 766 7414
imp 7415 89
imp 7416 271
imp 760 7417
all 7418
all 7419
imp 7420 89
imp 756 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
all 7429
all 7430
spec 792 5 1567
spec 7431 1 7432
spec 790 376 7433
spec 7409 3779 7434
* 589 767
s 7436
+ 7437 1
= 7438 3169
imp 7439 89
all 7440
imp 7441 89
+ 3174 7436
= 17 7443
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
imp 7442 7448
imp 7449 89
imp 7450 89
imp 6441 7451
imp 7452 89
imp 7453 89
imp 252 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 4629 1605
all 7463
all 7464
* 596 800
s 7466
+ 7467 1
= 7468 4635
imp 7469 89
all 7470
imp 7471 89
+ 4640 7466
= 17 7473
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
imp 7472 7478
imp 7479 89
imp 7480 89
imp 7465 7481
imp 7482 89
imp 7483 89
imp 252 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
= 117 245
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
imp 243 7497
imp 7498 89
= 272 1247
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 1246 7504
imp 7505 89
imp 6608 7506
imp 3163 7507
all 7508
all 7509
= 117 7443
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
imp 7442 7515
imp 7516 89
imp 7517 89
imp 7510 7518
imp 7519 89
imp 7520 89
imp 7499 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
spec 7490 5 1567
spec 7524 1 1567
= 237 3007
imp 7529 89
all 7530
imp 7531 89
+ 7078 51
= 132 7533
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 7532 7538
imp 7539 89
= 309 866
imp 7541 89
all 7542
imp 7543 89
= 309 1286
imp 7545 89
all 7546
imp 7547 89
* 51 132
s 7549
= 7 7550
imp 7551 89
all 7552
imp 7553 89
* 1 7550
+ 7555 5
= 272 7556
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
imp 7554 7561
imp 7562 89
imp 7563 7070
imp 7548 7564
spec 7387 0 1567
spec 7565 51 7566
spec 313 272 1567
mp 7544 7567 7568
mp 7540 7569 1567
mp 252 1567 7570
= 5 596
imp 7572 89
* 276 272
s 7574
= 1092 7575
imp 7576 89
all 7577
imp 7578 89
* 1 7575
+ 7580 1090
= 589 7581
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7579 7586
imp 7587 89
+ 276 1
= 7589 2437
imp 7590 89
all 7591
imp 7592 89
+ 6727 1
= 7594 2489
imp 7595 89
all 7596
imp 7597 89
* 6727 589
s 7599
= 7 7600
imp 7601 89
all 7602
imp 7603 89
* 1 7600
+ 7605 5
= 596 7606
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 7604 7611
imp 7612 89
* 6727 132
s 7614
= 7 7615
imp 7616 89
all 7617
imp 7618 89
* 1 7615
+ 7620 5
= 272 7621
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
imp 7619 7626
imp 7627 89
imp 7613 7628
imp 7598 7629
* 1 767
imp 776 7384
imp 4629 7632
all 7633
spec 7634 6 1567
spec 7630 7631 7635
= 7594 6
imp 7637 89
all 7638
imp 7639 89
imp 2784 7640
spec 180 6 1567
spec 7641 596 7642
mp 1170 7643 1567
mp 7593 7636 7644
= 742 800
imp 7646 89
all 7647
imp 7648 89
* 376 589
s 7650
= 7 7651
imp 7652 89
all 7653
imp 7654 89
* 1 7651
+ 7656 5
= 596 7657
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
imp 7655 7662
imp 7663 89
= 1242 7600
imp 7665 89
all 7666
imp 7667 89
+ 7605 1240
= 596 7669
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
imp 7668 7674
imp 7675 89
imp 7664 7676
imp 7649 7677
* 276 596
s 7679
= 1592 7680
imp 7681 89
all 7682
imp 7683 89
* 1 7680
+ 7685 1590
= 767 7686
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
imp 7684 7691
imp 7692 89
imp 776 7693
imp 2433 7694
all 7695
spec 7696 5 1567
spec 7678 1 7697
mp 1170 7698 1567
all 7634
imp 4669 810
all 7701
all 7702
= 742 2489
imp 7704 89
all 7705
imp 7706 89
imp 701 7664
imp 7707 7708
imp 7703 7709
s 1668
= 174 7711
imp 7712 89
all 7713
imp 7714 89
* 173 800
s 7716
= 7 7717
imp 7718 89
all 7719
imp 7720 89
* 1 7717
+ 7722 5
= 1239 7723
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
imp 7721 7728
imp 7729 89
imp 7730 776
imp 7715 7731
all 7732
all 7733
imp 7384 776
imp 4629 7735
imp 7734 7736
all 7737
* 173 1239
s 7739
= 7 7740
imp 7741 89
all 7742
imp 7743 89
* 1 7740
+ 7745 5
= 1589 7746
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
imp 7744 7751
imp 7752 89
imp 7753 809
imp 588 7754
all 7755
all 7756
imp 605 809
imp 817 7758
imp 7757 7759
all 7760
all 7761
* 173 1589
s 7763
= 7 7764
imp 7765 89
all 7766
imp 7767 89
* 1 7764
+ 7769 5
= 1668 7770
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 7768 7775
imp 7776 89
= 1239 598
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
imp 595 7782
imp 7783 89
imp 7777 7784
imp 588 7785
all 7786
all 7787
= 767 720
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
imp 718 7793
imp 7794 89
imp 7795 7730
imp 817 7796
imp 7788 7797
all 7798
all 7799
all 7800
* 173 1668
s 7802
= 7 7803
imp 7804 89
all 7805
imp 7806 89
* 1 7803
+ 7808 5
= 2071 7809
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
imp 7807 7814
imp 7815 89
imp 7816 605
imp 588 7817
all 7818
all 7819
imp 824 7753
imp 817 7821
imp 7820 7822
all 7823
all 7824
all 7825
all 7826
= 2595 802
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
imp 799 7832
imp 7833 89
imp 7834 605
imp 588 7835
all 7836
all 7837
= 1668 598
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
imp 595 7843
imp 7844 89
imp 824 7845
imp 817 7846
imp 7838 7847
all 7848
all 7849
all 7850
all 7851
all 7852
spec 833 272 1567
spec 7853 132 7854
spec 7827 117 7855
spec 7801 17 7856
spec 7762 1286 7857
spec 7738 5 7858
spec 7710 1 7859
mp 7700 7860 1567
mp 3218 7861 1567
mp 271 7862 1567
mp 7384 7699 7863
mp 7588 7645 7864
intro 7865
= 25 767
imp 7867 89
all 7868
imp 7869 89
imp 2380 89
imp 7871 2784
imp 126 7872
spec 215 5 1567
spec 7873 596 7874
spec 3682 596 3683
mp 3218 7876 1567
mp 7870 7875 7877
mp 7573 7878 1567
mp 1170 7866 7879
mp 1104 1567 7880
intro 7881
* 17 1239
s 7883
+ 7884 1
s 6
* 7886 132
s 7887
= 7885 7888
imp 7889 89
all 7890
imp 7891 89
* 1 7888
+ 7893 7883
= 272 7894
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
imp 7892 7899
imp 7900 89
subst 1763 5 596 1567 1765
* 4673 132
s 7903
= 1242 7904
imp 7905 89
all 7906
imp 7907 89
* 1 7904
+ 7909 1240
= 272 7910
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
imp 7908 7915
imp 7916 89
* 2437 117
s 7918
= 7 7919
imp 7920 89
all 7921
imp 7922 89
* 1 7919
+ 7924 5
= 132 7925
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
imp 7923 7930
imp 7931 89
= 4028 7919
imp 7933 89
all 7934
imp 7935 89
+ 7924 596
= 132 7937
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
imp 7936 7942
imp 7943 89
+ 2437 1
* 2489 132
s 7946
= 7945 7947
imp 7948 89
all 7949
imp 7950 89
* 1 7947
+ 7952 767
= 272 7953
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
imp 7951 7958
imp 7959 89
= 7 7947
imp 7961 89
all 7962
imp 7963 89
+ 7952 5
= 272 7965
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
imp 7964 7970
imp 7971 89
= 596 1
imp 7972 7973
imp 7960 7974
* 2546 272
s 7976
= 174 7977
imp 7978 89
all 7979
imp 7980 89
* 1 7977
+ 7982 17
= 589 7983
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
imp 7981 7988
imp 7989 89
= 7 7977
imp 7991 89
all 7992
imp 7993 89
+ 7982 5
= 589 7995
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
imp 7994 8000
imp 8001 89
imp 8002 109
imp 7990 8003
all 8004
= 174 7651
imp 8006 89
all 8007
imp 8008 89
+ 7656 17
= 596 8010
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
imp 8009 8015
imp 8016 89
imp 7664 109
imp 8017 8018
all 8019
all 8020
= 767 539
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
imp 537 8026
imp 8027 89
= 767 694
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 693 8033
imp 8034 89
imp 8035 109
imp 8028 8036
all 8037
all 8038
all 8039
spec 707 117 1567
spec 8040 17 8041
spec 8021 596 8042
spec 8005 589 8043
spec 7975 1 8044
* 2437 272
s 8046
= 4028 8047
imp 8048 89
all 8049
imp 8050 89
* 1 8047
+ 8052 596
= 589 8053
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
imp 8051 8058
imp 8059 89
= 7945 2437
imp 8061 89
all 8062
imp 8063 89
+ 2489 1
= 8065 2489
imp 8066 89
all 8067
imp 8068 89
* 2489 589
s 8070
= 7 8071
imp 8072 89
all 8073
imp 8074 89
* 1 8071
+ 8076 5
= 596 8077
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
imp 8075 8082
imp 8083 89
imp 8084 7972
imp 8069 8085
spec 7634 596 1567
spec 8086 589 8087
spec 97 1286 1567
mp 8064 8088 8089
mp 8060 8090 1567
mp 7944 8045 8091
= 174 502
imp 8093 89
all 8094
imp 8095 89
* 1 502
+ 8097 17
= 272 8098
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 8096 8103
imp 8104 89
subst 8105 5 596 1567 1567
mp 7932 8092 8106
subst 7917 589 1 8107 1567
subst 7901 596 5 7902 8108
mp 1104 1567 8109
intro 8110
mp 7573 7882 8111
intro 8112
dne 8113
intro 8114
intro 8115
gen 8116
gen 8117
mp 6366 1567 8118
mp 7359 8119 1567
intro 8120
mp 7362 7571 8121
intro 8122
mp 7365 7528 8123
intro 8124
mp 7526 7527 8125
intro 8126
intro 8127
mp 7388 1567 1567
intro 8129
intro 8130
mp 7390 1567 8131
intro 8132
dne 8133
mp 7388 8128 8134
intro 8135
mp 7359 1567 1567
intro 8137
intro 8138
mp 7390 1567 8139
intro 8140
dne 8141
mp 7359 8136 8142
intro 8143
mp 7391 8144 1567
mp 7492 1567 8145
intro 8146
gen 8147
mp 7393 1567 8148
intro 8149
dne 8150
mp 7462 1567 8151
intro 8152
gen 8153
mp 7396 7435 8154
intro 8155
dne 8156
intro 8157
mp 756 1567 1567
intro 8159
intro 8160
mp 855 1567 8161
intro 8162
dne 8163
mp 756 8158 8164
intro 8165
mp 853 1567 1567
intro 8167
intro 8168
mp 855 1567 8169
intro 8170
dne 8171
mp 853 8166 8172
intro 8173
mp 856 1567 1567
intro 8175
intro 8176
mp 858 1567 8177
intro 8178
dne 8179
mp 856 8174 8180
intro 8181
mp 858 1567 7021
intro 8183
dne 8184
mp 252 8182 8185
intro 8186
mp 859 8187 1567
mp 7371 1567 8188
intro 8189
gen 8190
mp 861 1567 8191
intro 8192
dne 8193
mp 7344 1567 8194
intro 8195
gen 8196
mp 864 1567 8197
intro 8198
dne 8199
intro 8200
gen 8201
gen 8202
gen 8203
mp 908 7317 8204
intro 8205
* 376 596
s 8207
= 7 8208
imp 8209 89
all 8210
imp 8211 89
* 1 8208
+ 8213 5
= 767 8214
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
imp 8212 8219
imp 8220 89
imp 8221 89
all 8222
imp 809 89
all 8224
imp 8225 89
= 1239 264
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
imp 262 8231
imp 8232 89
imp 8233 89
all 8234
imp 8235 89
all 8236
spec 413 589 1567
spec 8237 272 8238
spec 8226 5 8239
= 174 8208
imp 8241 89
all 8242
imp 8243 89
+ 8213 17
= 767 8245
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
imp 8244 8250
imp 8251 89
* 638 767
s 8253
= 7 8254
imp 8255 89
all 8256
imp 8257 89
* 1 8254
+ 8259 5
= 800 8260
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
imp 8258 8265
imp 8266 89
* 638 589
s 8268
= 174 8269
imp 8270 89
all 8271
imp 8272 89
* 1 8269
+ 8274 17
= 596 8275
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 8273 8280
imp 8281 89
= 7 8269
imp 8283 89
all 8284
imp 8285 89
+ 8274 5
= 596 8287
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
imp 8286 8292
imp 8293 89
imp 8294 109
imp 8282 8295
* 640 596
s 8297
= 174 8298
imp 8299 89
all 8300
imp 8301 89
* 1 8298
+ 8303 17
= 767 8304
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 8302 8309
imp 8310 89
= 7 8298
imp 8312 89
all 8313
imp 8314 89
+ 8303 5
= 767 8316
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
imp 8315 8321
imp 8322 89
imp 8323 109
imp 8311 8324
all 8325
* 376 767
s 8327
= 174 8328
imp 8329 89
all 8330
imp 8331 89
* 1 8328
+ 8333 17
= 800 8334
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
imp 8332 8339
imp 8340 89
= 7 8328
imp 8342 89
all 8343
imp 8344 89
+ 8333 5
= 800 8346
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
imp 8345 8351
imp 8352 89
imp 8353 109
imp 8341 8354
all 8355
all 8356
= 1239 539
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
imp 537 8362
imp 8363 89
= 1239 694
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
imp 693 8369
imp 8370 89
imp 8371 109
imp 8364 8372
all 8373
all 8374
all 8375
spec 707 272 1567
spec 8376 132 8377
spec 8357 17 8378
spec 8326 1 8379
spec 8296 5 8380
= 742 132
imp 8382 89
all 8383
imp 8384 89
= 639 272
imp 8386 89
all 8387
imp 8388 89
imp 8267 8294
imp 8389 8390
imp 760 7731
all 8392
spec 8393 17 1567
spec 8391 1 8394
mp 8385 8395 1567
mp 8221 8396 1567
mp 6726 8381 8397
mp 6909 8398 1567
subst 8267 1 5 8399 1567
mp 8252 1567 8400
intro 8401
gen 8402
mp 8223 8240 8403
intro 8404
dne 8405
intro 8406
intro 8407
intro 8408
gen 8409
gen 8410
gen 8411
gen 8412
gen 8413
gen 8414
gen 8415
mp 834 8206 8416
intro 8417
imp 441 361
imp 322 8419
all 8420
+ 272 17
+ 8422 1
= 8423 5
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
imp 8421 8428
imp 8429 89
imp 8430 89
imp 322 8431
imp 8432 89
imp 8433 89
all 8434
+ 589 117
+ 8436 1
= 8437 5
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
imp 364 8442
imp 8443 89
imp 8444 89
imp 322 8445
imp 8446 89
imp 8447 89
all 8448
imp 8449 89
spec 374 118 1567
spec 8450 5 8451
imp 809 271
imp 1001 8453
all 8454
all 8455
imp 8456 89
imp 1071 8457
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
imp 776 727
imp 760 8466
all 8467
all 8468
imp 8469 89
all 8470
= 8 272
imp 8472 89
all 8473
imp 8474 89
imp 8475 361
imp 322 8476
all 8477
= 1583 5
imp 8479 89
all 8480
imp 8481 89
imp 809 727
imp 1001 8483
all 8484
all 8485
imp 8486 89
all 8487
imp 8488 89
imp 8482 8489
imp 8478 8490
imp 322 8491
imp 7730 727
imp 588 8493
all 8494
all 8495
imp 8496 89
all 8497
imp 8498 89
imp 4770 8499
imp 364 8500
imp 322 8501
all 8502
= 1589 598
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
imp 595 8508
imp 8509 89
imp 8510 727
imp 588 8511
all 8512
all 8513
imp 8514 89
all 8515
imp 8516 89
imp 6776 8517
imp 364 8518
imp 322 8519
all 8520
all 8521
spec 740 132 1567
spec 8522 117 8523
spec 8503 17 8524
spec 8492 1 8525
mp 322 8526 1567
mp 8421 8527 1567
= 1334 8422
imp 8529 89
all 8530
imp 8531 89
= 1583 8436
imp 8533 89
all 8534
imp 8535 89
imp 8441 8482
imp 8536 8537
imp 113 4770
imp 2579 8539
all 8540
spec 130 132 1567
spec 8541 6033 8542
spec 8538 1 8543
= 6033 6033
spec 8530 5 1567
refl 6033
law 8547
mp 8545 8546 8548
intro 8549
mp 8532 8544 8550
mp 8427 8551 1567
mp 2007 8528 8552
= 4003 1175
imp 8554 89
all 8555
imp 8556 89
+ 1180 272
= 17 8558
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
imp 8557 8563
imp 8564 89
imp 7730 271
imp 1170 8566
all 8567
all 8568
imp 8569 89
imp 8565 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
s 3710
= 639 8579
imp 8580 89
all 8581
imp 8582 89
* 1 8579
+ 8584 132
= 5 8585
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
imp 8583 8590
imp 8591 89
= 132 7377
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
imp 7375 8597
imp 8598 89
= 117 7377
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
imp 7375 8604
imp 8605 89
imp 8599 8606
imp 1001 8607
all 8608
all 8609
imp 8610 89
imp 8592 8611
imp 8612 89
imp 8613 89
all 8614
imp 8475 493
imp 322 8616
all 8617
= 8 589
imp 8619 89
all 8620
imp 8621 89
imp 8622 574
imp 322 8623
all 8624
* 866 132
s 8626
= 174 8627
imp 8628 89
all 8629
imp 8630 89
* 1 8627
+ 8632 17
= 5 8633
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
imp 8631 8638
imp 8639 89
= 272 598
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
imp 595 8645
imp 8646 89
imp 8647 612
imp 1170 8648
all 8649
all 8650
imp 8651 89
imp 8640 8652
imp 8653 89
imp 8654 89
all 8655
imp 8656 89
imp 357 8657
imp 8625 8658
imp 570 8659
imp 357 445
imp 322 8661
all 8662
= 5 6902
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
imp 6901 8668
imp 8669 89
= 589 769
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
imp 766 8675
imp 8676 89
= 117 769
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
imp 766 8682
imp 8683 89
imp 8677 8684
imp 588 8685
all 8686
all 8687
imp 8688 89
imp 8670 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 441 8694
imp 8663 8695
imp 437 8696
all 8697
spec 628 1 1567
spec 627 5 8699
spec 8698 117 8700
spec 8660 17 8701
mp 318 8702 1567
mp 8618 8703 1567
= 8437 17
imp 8705 89
all 8706
imp 8707 89
= 118 8436
imp 8709 89
all 8710
imp 8711 89
+ 596 132
= 133 8713
imp 8714 89
all 8715
imp 8716 89
+ 8713 1
= 8718 5
imp 8719 89
all 8720
imp 8721 89
imp 8722 712
imp 8717 8723
= 1334 17
imp 8725 89
all 8726
imp 8727 89
imp 113 2007
imp 8728 8729
all 8730
spec 130 17 1567
spec 8731 8422 8732
spec 8724 5 8733
+ 17 272
= 8735 8422
spec 8710 272 1567
spec 5985 272 5986
mp 8736 8737 8738
intro 8739
mp 8712 8734 8740
mp 8708 8741 1567
mp 122 8704 8742
= 4014 1288
imp 8744 89
all 8745
imp 8746 89
+ 1293 589
= 17 8748
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
imp 8747 8753
imp 8754 89
imp 7753 271
imp 1282 8756
all 8757
all 8758
imp 8759 89
imp 8755 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
spec 8766 1 1567
imp 809 8606
imp 1001 8770
all 8771
all 8772
imp 8773 89
imp 8592 8774
imp 8775 89
spec 8573 17 1567
mp 8592 1567 1567
= 272 7657
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
imp 7655 8783
imp 8784 89
= 132 7657
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
imp 7655 8790
imp 8791 89
imp 8785 8792
imp 6772 8793
= 272 769
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
imp 766 8799
imp 8800 89
imp 8677 8801
imp 1282 8802
all 8803
spec 8804 5 1567
spec 8794 1 8805
mp 1001 8806 1567
* 376 800
s 8808
= 7 8809
imp 8810 89
all 8811
imp 8812 89
* 1 8809
+ 8814 5
= 1239 8815
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
imp 8813 8820
imp 8821 89
imp 8822 8785
imp 6772 8823
imp 7753 8677
imp 1282 8825
all 8826
spec 8827 5 1567
spec 8824 1 8828
mp 1001 8829 1567
mp 809 8830 1567
mp 8599 8807 8831
intro 8832
intro 8833
gen 8834
gen 8835
mp 8773 8778 8836
intro 8837
mp 8776 8777 8838
intro 8839
mp 8575 8769 8840
intro 8841
intro 8842
mp 8610 1567 1567
intro 8844
intro 8845
mp 8612 1567 8846
intro 8847
dne 8848
mp 8610 8843 8849
intro 8850
intro 8778
intro 8852
mp 8612 1567 8853
intro 8854
dne 8855
mp 8592 8851 8856
intro 8857
mp 8613 8858 1567
mp 8768 1567 8859
intro 8860
gen 8861
mp 8615 8743 8862
intro 8863
dne 8864
mp 8578 1567 8865
intro 8866
gen 8867
mp 8471 8553 8868
intro 8869
dne 8870
intro 8871
mp 8427 1567 1567
intro 8873
intro 8874
mp 8429 1567 8875
intro 8876
dne 8877
mp 8427 8872 8878
intro 8879
mp 8421 1567 1567
intro 8881
intro 8882
mp 8429 1567 8883
intro 8884
dne 8885
mp 8421 8880 8886
intro 8887
mp 8430 1567 1567
intro 8889
intro 8890
mp 8432 1567 8891
intro 8892
dne 8893
mp 8430 8888 8894
intro 8895
mp 322 1567 1567
intro 8897
intro 8898
mp 8432 1567 8899
intro 8900
dne 8901
mp 322 8896 8902
intro 8903
mp 8433 8904 1567
mp 8465 1567 8905
intro 8906
gen 8907
mp 8435 8452 8908
intro 8909
dne 8910
gen 8911
gen 8912
gen 8913
gen 8914
mp 793 8418 8915
intro 8916
= 174 132
imp 8918 89
all 8919
imp 8920 89
imp 776 8606
imp 8921 8922
all 8923
all 8924
imp 8925 89
all 8926
imp 8927 89
imp 357 8928
all 8929
= 25 17
imp 8931 89
all 8932
imp 8933 89
spec 8929 5 1567
spec 97 5 1567
mp 8934 8935 8936
intro 8937
= 174 638
imp 8939 89
all 8940
imp 8941 89
imp 8942 8922
all 8943
all 8944
imp 8945 89
all 8946
imp 8947 89
imp 500 8948
imp 8929 8949
all 8950
= 2 17
imp 8952 89
all 8953
imp 8954 89
imp 256 728
all 8956
all 8957
imp 8958 89
all 8959
imp 8960 89
imp 8955 8961
ind 8929
= 0 264
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
imp 262 8968
imp 8969 89
imp 7384 8970
imp 256 8971
all 8972
all 8973
spec 8959 0 1567
= 174 17
imp 8976 89
all 8977
imp 8978 89
spec 186 5 1567
= 742 0
imp 8981 89
all 8982
imp 8983 89
imp 102 2784
imp 8984 8985
spec 6789 0 6790
spec 8986 5 8987
mp 256 8988 1567
spec 102 5 1567
mp 8955 8989 8990
mp 8979 8980 8991
intro 8992
dne 8993
intro 8994
intro 8995
gen 8996
gen 8997
mp 8974 8975 8998
intro 8999
intro 9000
mp 8962 8963 9001
mp 357 1567 1567
= 174 640
imp 9004 89
all 9005
imp 9006 89
imp 809 612
imp 9007 9008
all 9009
all 9010
imp 9011 89
all 9012
imp 9013 89
imp 7664 89
all 9015
imp 776 89
all 9017
imp 9018 89
= 800 264
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
imp 262 9024
imp 9025 89
imp 9026 89
all 9027
imp 9028 89
all 9029
spec 413 272 1567
spec 9030 132 9031
spec 9019 5 9032
imp 7730 8684
imp 870 9034
all 9035
all 9036
imp 9037 89
all 9038
imp 9039 89
* 638 272
s 9041
= 174 9042
imp 9043 89
all 9044
imp 9045 89
* 1 9042
+ 9047 17
= 5 9048
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
imp 9046 9053
imp 9054 89
imp 8801 8684
imp 760 9056
all 9057
all 9058
imp 9059 89
imp 9055 9060
imp 9061 89
imp 9062 89
all 9063
= 309 272
imp 9065 89
all 9066
imp 9067 89
imp 8475 2520
imp 322 9069
all 9070
* 640 589
s 9072
= 174 9073
imp 9074 89
all 9075
imp 9076 89
* 1 9073
+ 9078 17
= 5 9079
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
imp 9077 9084
imp 9085 89
= 589 802
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
imp 799 9091
imp 9092 89
= 117 802
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
imp 799 9098
imp 9099 89
imp 9093 9100
imp 1001 9101
all 9102
all 9103
imp 9104 89
imp 9086 9105
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
imp 8475 9110
imp 9071 9111
imp 9068 9112
= 309 589
imp 9114 89
all 9115
imp 9116 89
= 59 596
imp 9118 89
all 9119
imp 9120 89
imp 357 9121
imp 322 9122
all 9123
= 5 8245
imp 9125 89
all 9126
imp 9127 89
imp 9128 89
imp 8244 9129
imp 9130 89
= 596 7723
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
imp 7721 9136
imp 9137 89
= 117 7723
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
imp 7721 9143
imp 9144 89
imp 9138 9145
imp 588 9146
all 9147
all 9148
imp 9149 89
imp 9131 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
imp 8622 9155
imp 9124 9156
imp 9117 9157
all 9158
= 767 598
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
imp 595 9164
imp 9165 89
imp 9166 612
imp 588 9167
all 9168
all 9169
imp 9170 89
imp 584 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 357 9176
imp 577 9177
imp 570 9178
all 9179
all 9180
spec 628 5 1567
spec 9181 117 9182
spec 9159 17 9183
spec 9113 1 9184
mp 437 9185 1567
= 8 596
imp 9187 89
all 9188
imp 9189 89
imp 9190 2520
imp 322 9191
spec 9192 1 1567
mp 322 9193 1567
= 133 589
imp 9195 89
all 9196
imp 9197 89
= 25 272
imp 9199 89
all 9200
imp 9201 89
imp 2007 113
imp 9202 9203
spec 130 1 1567
spec 129 117 9205
spec 9204 272 9206
mp 441 9207 1567
mp 9198 9208 1567
mp 8622 9194 9209
intro 9210
intro 9211
gen 9212
mp 448 9186 9213
= 1662 132
imp 9215 89
all 9216
imp 9217 89
imp 6776 113
imp 7870 9219
spec 129 589 9205
spec 9220 117 9221
* 638 596
s 9223
= 7 9224
imp 9225 89
all 9226
imp 9227 89
* 1 9224
+ 9229 5
= 767 9230
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
imp 9228 9235
imp 9236 89
= 8 767
imp 9238 89
all 9239
imp 9240 89
imp 9237 9241
= 8 800
imp 9243 89
all 9244
imp 9245 89
imp 809 9246
all 9247
= 8 1239
imp 9249 89
all 9250
imp 9251 89
imp 8233 9252
all 9253
all 9254
spec 633 589 1567
spec 9255 272 9256
spec 9248 17 9257
spec 9242 1 9258
mp 7664 9259 1567
mp 9190 9222 9260
mp 9218 9261 1567
mp 441 9214 9262
imp 7753 9100
imp 1876 9264
all 9265
all 9266
imp 9267 89
all 9268
imp 9269 89
spec 9268 1 1567
= 5 272
imp 9272 89
= 742 596
imp 9274 89
all 9275
imp 9276 89
= 589 8346
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
imp 8345 9282
imp 9283 89
= 132 8346
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
imp 8345 9289
imp 9290 89
imp 9284 9291
imp 9277 9292
= 272 7723
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
imp 7721 9298
imp 9299 89
imp 9138 9300
imp 1170 9301
all 9302
spec 9303 5 1567
spec 9293 1 9304
mp 760 9305 1567
* 376 1239
s 9307
= 7 9308
imp 9309 89
all 9310
imp 9311 89
* 1 9308
+ 9313 5
= 1589 9314
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
imp 9312 9319
imp 9320 89
imp 9321 9284
imp 9277 9322
imp 7777 9138
imp 1170 9324
all 9325
spec 9326 5 1567
spec 9323 1 9327
mp 760 9328 1567
mp 7730 9329 1567
mp 8801 9306 9330
intro 9331
= 25 589
imp 9333 89
all 9334
imp 9335 89
spec 7873 272 7874
spec 3682 272 3683
mp 870 9338 1567
mp 9336 9337 9339
mp 9273 9340 1567
mp 760 9332 9341
mp 8684 1567 9342
intro 9343
* 6 767
s 9345
= 174 9346
imp 9347 89
all 9348
imp 9349 89
* 1 9346
+ 9351 17
= 132 9352
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
imp 9350 9357
imp 9358 89
subst 1763 5 272 1567 1765
* 866 800
s 9361
= 7 9362
imp 9363 89
all 9364
imp 9365 89
* 1 9362
+ 9367 5
= 1239 9368
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
imp 9366 9373
imp 9374 89
* 1286 767
s 9376
= 7 9377
imp 9378 89
all 9379
imp 9380 89
* 1 9377
+ 9382 5
= 132 9383
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
imp 9381 9388
imp 9389 89
= 639 9362
imp 9391 89
all 9392
imp 9393 89
+ 9367 132
= 1239 9395
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
imp 9394 9400
imp 9401 89
* 1286 1239
s 9403
= 4003 9404
imp 9405 89
all 9406
imp 9407 89
* 1 9404
+ 9409 272
= 1589 9410
imp 9411 89
all 9412
imp 9413 89
imp 9414 89
imp 9408 9415
imp 9416 89
= 7 9404
imp 9418 89
all 9419
imp 9420 89
+ 9409 5
= 1589 9422
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
imp 9421 9427
imp 9428 89
imp 9429 6463
imp 9417 9430
* 2437 1589
s 9432
= 174 9433
imp 9434 89
all 9435
imp 9436 89
* 1 9433
+ 9438 17
= 1668 9439
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
imp 9437 9444
imp 9445 89
= 7 9433
imp 9447 89
all 9448
imp 9449 89
+ 9438 5
= 1668 9451
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
imp 9450 9456
imp 9457 89
imp 9458 109
imp 9446 9459
all 9460
* 376 1668
s 9462
= 174 9463
imp 9464 89
all 9465
imp 9466 89
* 1 9463
+ 9468 17
= 2071 9469
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
imp 9467 9474
imp 9475 89
= 7 9463
imp 9477 89
all 9478
imp 9479 89
+ 9468 5
= 2071 9481
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
imp 9480 9486
imp 9487 89
imp 9488 109
imp 9476 9489
all 9490
all 9491
= 2595 539
imp 9493 89
all 9494
imp 9495 89
imp 9496 89
imp 537 9497
imp 9498 89
= 2595 694
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
imp 693 9504
imp 9505 89
imp 9506 109
imp 9499 9507
all 9508
all 9509
all 9510
spec 707 800 1567
spec 9511 767 9512
spec 9492 272 9513
spec 9461 117 9514
spec 9431 1 9515
mp 9402 9516 1567
mp 9375 9517 1567
subst 9390 117 1 9518 1567
intro 9519
* 6 1239
s 9521
= 174 9522
imp 9523 89
all 9524
imp 9525 89
* 1 9522
+ 9527 17
= 1589 9528
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
imp 9526 9533
imp 9534 89
= 1 589
refl 272
law 9537
subst 9536 272 5 9360 9538
subst 9535 5 272 9539 1567
mp 9375 9520 9540
subst 9359 272 5 9360 9541
mp 8684 1567 9542
intro 9543
mp 9273 9344 9544
intro 9545
dne 9546
intro 9547
intro 9548
gen 9549
gen 9550
mp 9037 9271 9551
intro 9552
intro 9553
mp 9059 1567 1567
intro 9555
intro 9556
mp 9061 1567 9557
intro 9558
dne 9559
mp 9059 9554 9560
intro 9561
mp 9055 1567 1567
intro 9563
intro 9564
mp 9061 1567 9565
intro 9566
dne 9567
mp 9055 9562 9568
intro 9569
mp 9062 9570 1567
mp 9270 1567 9571
intro 9572
gen 9573
mp 9064 9263 9574
intro 9575
dne 9576
mp 9040 1567 9577
intro 9578
gen 9579
mp 9016 9033 9580
intro 9581
dne 9582
mp 9014 1567 9583
intro 9584
gen 9585
mp 8927 9003 9586
intro 9587
dne 9588
intro 9589
= 25 173
imp 9591 89
all 9592
imp 9593 89
imp 191 113
imp 9594 9595
spec 129 198 9205
spec 9596 17 9597
spec 107 1 1567
mp 107 9598 9599
mp 500 9600 1567
mp 357 9590 9601
intro 9602
intro 9603
gen 9604
mp 8951 9002 9605
mp 8930 8938 9606
intro 9607
intro 9608
intro 9609
gen 9610
gen 9611
gen 9612
gen 9613
mp 741 8917 9614
intro 9615
+ 547 5
= 9617 272
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
imp 693 9622
imp 9623 89
+ 547 17
= 9625 272
imp 9626 89
all 9627
imp 9628 89
imp 9629 89
imp 537 9630
imp 9631 89
= 742 9042
imp 9633 89
all 9634
imp 9635 89
* 9042 1
+ 9637 117
= 9638 589
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
imp 9636 9643
imp 9644 89
= 7 9042
imp 9646 89
all 9647
imp 9648 89
+ 9637 5
= 9650 589
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 9649 9655
imp 9656 89
imp 9657 2380
imp 9645 9658
* 9073 1
+ 9660 17
= 9661 596
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
imp 9077 9666
imp 9667 89
= 7 9073
imp 9669 89
all 9670
imp 9671 89
+ 9660 5
= 9673 596
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
imp 9672 9678
imp 9679 89
imp 9680 109
imp 9668 9681
all 9682
= 664 767
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
imp 663 9688
imp 9689 89
= 382 767
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
imp 380 9695
imp 9696 89
imp 9697 109
imp 9690 9698
all 9699
all 9700
spec 683 132 1567
spec 9701 257 9702
spec 9683 5 9703
spec 9659 1 9704
+ 9047 5
= 589 9706
imp 9707 89
all 9708
imp 9709 89
imp 9710 89
imp 9649 9711
imp 9712 89
imp 9713 9657
* 591 1
+ 9715 5
= 9716 596
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
imp 595 9721
imp 9722 89
imp 605 9723
all 9724
= 767 264
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
imp 262 9730
imp 9731 89
= 396 767
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
imp 262 9737
imp 9738 89
imp 9732 9739
all 9740
all 9741
spec 688 132 1567
spec 9742 117 9743
spec 9725 17 9744
spec 9714 5 9745
mp 546 9746 1567
mp 9632 9705 9747
spec 9714 1 9745
mp 701 9749 1567
mp 9624 9748 9750
intro 9751
intro 9752
gen 9753
gen 9754
gen 9755
gen 9756
gen 9757
mp 708 9616 9758
intro 9759
mp 262 1567 1567
intro 9761
intro 9762
mp 270 1567 9763
intro 9764
dne 9765
mp 262 1567 9766
mp 268 1567 1567
intro 9768
intro 9769
mp 270 1567 9770
intro 9771
dne 9772
spec 9627 1 1567
* 505 5
+ 9775 17
= 9776 1
subst 2140 132 264 1567 2142
= 9776 42
= 547 538
spec 66 258 1567
spec 9780 1 9781
refl 396
law 9783
subst 9779 395 263 9782 9784
subst 9777 264 132 9778 9785
mp 397 9774 9786
intro 9787
mp 9629 1567 9788
intro 9789
gen 9790
mp 267 9773 9791
intro 9792
dne 9793
mp 400 9767 9794
intro 9795
intro 9796
gen 9797
gen 9798
gen 9799
gen 9800
mp 689 9760 9801
intro 9802
imp 650 89
all 9804
+ 645 17
= 646 9806
= 3962 5984
= 132 117
imp 9808 9809
= 5963 13
= 272 5
imp 9811 9812
all 9813
spec 46 117 1567
spec 9814 17 9815
spec 9810 645 9816
+ 6585 132
= 9818 1
= 589 1
* 640 1
+ 9821 117
+ 6585 117
= 9822 9823
imp 357 2380
imp 126 9825
spec 219 5 1567
spec 9826 1 9827
= 742 640
imp 9829 89
all 9830
imp 9831 89
= 639 866
imp 9833 89
all 9834
imp 9835 89
+ 1021 117
= 9837 589
+ 9821 132
= 9839 589
imp 9840 209
imp 9838 9841
imp 9836 9842
= 4003 1286
imp 9844 89
all 9845
imp 9846 89
+ 1174 132
= 9848 596
* 866 1
+ 9850 272
= 9851 596
imp 9852 209
imp 9849 9853
imp 9847 9854
all 9855
= 4014 2437
imp 9857 89
all 9858
imp 9859 89
+ 1287 272
= 9861 767
* 1286 1
+ 9863 17
= 9864 767
imp 9865 209
imp 9862 9866
imp 9860 9867
all 9868
all 9869
= 639 2489
imp 9871 89
all 9872
imp 9873 89
+ 2438 117
= 9875 800
* 2437 1
+ 9877 17
= 9878 800
imp 9879 209
imp 9876 9880
imp 9874 9881
all 9882
all 9883
all 9884
= 646 1239
= 649 1239
imp 9887 209
imp 9886 9888
imp 644 9889
all 9890
all 9891
all 9892
all 9893
spec 658 272 1567
spec 9894 132 9895
spec 9885 17 9896
spec 9870 117 9897
spec 9856 1 9898
spec 9843 5 9899
mp 9832 9900 1567
mp 650 9901 1567
mp 647 9902 1567
mp 113 9828 9903
= 4003 866
imp 9905 89
all 9906
imp 9907 89
= 9818 589
= 9822 589
imp 9910 357
imp 9909 9911
imp 9908 9912
= 4014 1286
imp 9914 89
all 9915
imp 9916 89
+ 1174 272
= 9918 596
+ 9850 132
= 9920 596
imp 9921 209
imp 9919 9922
imp 9917 9923
all 9924
= 4028 2437
imp 9926 89
all 9927
imp 9928 89
+ 1287 589
= 9930 767
imp 9931 9866
imp 9929 9932
all 9933
all 9934
spec 9885 117 9896
spec 9935 17 9936
spec 9925 5 9937
spec 9913 1 9938
mp 644 9939 1567
mp 647 9940 1567
mp 650 9941 1567
mp 209 9904 9942
subst 1763 5 1 9943 1765
subst 2191 1 5 9944 2240
refl 9806
law 9946
subst 9824 5 1 9945 9947
= 1 9837
refl 649
law 9950
subst 9949 649 272 1567 9951
subst 9820 649 9806 9948 9952
subst 9819 272 9806 9953 1567
mp 9807 9817 9954
mp 6462 1567 9955
intro 9956
gen 9957
mp 9805 1567 9958
intro 9959
dne 9960
mp 37 1567 9961
intro 9962
gen 9963
mp 667 1567 9964
intro 9965
dne 9966
intro 9967
mp 675 1567 1567
intro 9969
intro 9970
mp 677 1567 9971
intro 9972
dne 9973
mp 675 9968 9974
intro 9975
mp 380 1567 1567
intro 9977
intro 9978
mp 677 1567 9979
intro 9980
dne 9981
mp 380 9976 9982
intro 9983
mp 678 9984 1567
intro 9985
mp 668 1567 1567
intro 9987
intro 9988
mp 670 1567 9989
intro 9990
dne 9991
mp 668 9986 9992
intro 9993
mp 663 1567 1567
intro 9995
intro 9996
mp 670 1567 9997
intro 9998
dne 9999
mp 663 9994 10000
intro 10001
mp 671 10002 1567
intro 10003
intro 10004
gen 10005
gen 10006
gen 10007
gen 10008
mp 684 9803 10009
intro 10010
s 9818
+ 10012 1
= 10013 9818
imp 10014 89
all 10015
imp 10016 89
spec 186 646 1567
+ 9837 1
= 10019 9818
imp 10020 89
all 10021
imp 10022 89
= 10013 9837
imp 10024 89
all 10025
imp 10026 89
+ 6947 272
s 10028
+ 10029 1
+ 4019 132
= 10030 10031
imp 10032 89
all 10033
imp 10034 89
+ 10031 1
= 10036 5
imp 10037 89
all 10038
imp 10039 89
= 10030 5
imp 10041 89
all 10042
imp 10043 89
imp 10040 10044
imp 10035 10045
* 1286 132
+ 10047 589
s 10048
+ 10049 1
= 10050 17
imp 10051 89
all 10052
imp 10053 89
= 10050 5
imp 10055 89
all 10056
imp 10057 89
imp 113 10058
imp 10054 10059
all 10060
s 646
spec 130 10062 1567
spec 10061 649 10063
spec 10046 646 10064
+ 6585 640
+ 10066 1
= 10067 9837
imp 10068 89
all 10069
imp 10070 89
= 10013 10066
imp 10072 89
all 10073
imp 10074 89
+ 6947 866
= 10030 10076
imp 10077 89
all 10078
imp 10079 89
+ 10076 1
= 10081 5
imp 10082 89
all 10083
imp 10084 89
imp 10085 10044
imp 10080 10086
+ 645 638
spec 10061 10088 10063
spec 10087 649 10089
+ 6585 638
+ 10091 1
= 10092 10066
imp 10093 89
all 10094
imp 10095 89
= 10013 10091
imp 10097 89
all 10098
imp 10099 89
+ 6947 640
= 10030 10101
imp 10102 89
all 10103
imp 10104 89
+ 10101 1
= 10106 5
imp 10107 89
all 10108
imp 10109 89
imp 10110 10044
imp 10105 10111
+ 645 376
spec 10061 10113 10063
spec 10112 10088 10114
= 10062 10113
= 10012 1
imp 10117 10044
spec 115 10062 1567
spec 10118 10113 10119
= 1 10091
addS 645 117
law 10122
refl 10113
law 10124
subst 10121 10113 10062 10123 10125
mp 10116 10120 10126
mp 10100 10115 10127
+ 6585 1
= 10129 6585
imp 10130 89
all 10131
imp 10132 89
+ 6947 1
= 10134 6947
imp 10135 89
all 10136
imp 10137 89
= 4003 5
imp 10139 89
all 10140
imp 10141 89
+ 6947 5
= 10106 10143
imp 10144 89
all 10145
imp 10146 89
imp 10142 10147
imp 10138 10148
+ 10047 1
= 10150 10047
imp 10151 89
all 10152
imp 10153 89
+ 10047 17
+ 10155 1
+ 10047 5
= 10156 10157
imp 10158 89
all 10159
imp 10160 89
imp 113 10161
imp 10154 10162
all 10163
+ 8046 1
= 10165 117
imp 10166 89
all 10167
imp 10168 89
+ 8046 17
+ 10170 1
= 10171 140
imp 10172 89
all 10173
imp 10174 89
imp 113 10175
imp 10169 10176
all 10177
all 10178
spec 149 645 1567
spec 10179 645 10180
spec 10164 376 10181
spec 10149 638 10182
spec 97 645 1567
mp 10133 10183 10184
mp 644 10185 1567
mp 10096 10128 10186
mp 10075 10090 10187
+ 1021 1
= 10189 9837
imp 10190 89
all 10191
imp 10192 89
= 10067 1021
imp 10194 89
all 10195
imp 10196 89
= 10081 4019
imp 10198 89
all 10199
imp 10200 89
= 4020 5
imp 10202 89
all 10203
imp 10204 89
imp 10205 10085
imp 10201 10206
+ 10047 1286
+ 10208 1
= 10209 17
imp 10210 89
all 10211
imp 10212 89
= 10209 5
imp 10214 89
all 10215
imp 10216 89
imp 113 10217
imp 10213 10218
all 10219
spec 130 10088 1567
spec 10220 648 10221
spec 10207 649 10222
* 640 173
+ 10224 1
= 10225 1021
imp 10226 89
all 10227
imp 10228 89
= 10067 10224
imp 10230 89
all 10231
imp 10232 89
* 866 376
= 10081 10234
imp 10235 89
all 10236
imp 10237 89
+ 10234 1
= 10239 5
imp 10240 89
all 10241
imp 10242 89
imp 10243 10085
imp 10238 10244
* 638 6
spec 10220 10246 10221
spec 10245 648 10247
= 10088 10246
= 10066 1
imp 10250 10085
spec 115 10088 1567
spec 10251 10246 10252
= 1 10224
mulS 638 5
law 10255
refl 10246
law 10257
subst 10254 10246 10088 10256 10258
mp 10249 10253 10259
mp 10233 10248 10260
= 10239 1174
imp 10262 89
all 10263
imp 10264 89
imp 2784 10265
imp 6946 10266
= 4028 1286
imp 10268 89
all 10269
imp 10270 89
= 4034 1287
imp 10272 89
all 10273
imp 10274 89
imp 113 10275
imp 10271 10276
all 10277
= 7945 117
imp 10279 89
all 10280
imp 10281 89
* 2437 17
+ 10283 1
= 10284 153
imp 10285 89
all 10286
imp 10287 89
imp 113 10288
imp 10282 10289
all 10290
all 10291
spec 162 638 1567
spec 10292 638 10293
spec 10278 6 10294
spec 10267 1 10295
mp 6942 10296 6980
mp 191 10297 1567
mp 10229 10261 10298
mp 10197 10223 10299
= 649 649
spec 10191 17 1567
mp 10301 10302 9951
intro 10303
mp 10193 10300 10304
mp 10071 10188 10305
mp 10027 10065 10306
= 649 646
= 9837 1
imp 10309 10040
spec 115 649 1567
spec 10310 646 10311
= 1 9818
refl 646
law 10314
subst 10313 646 272 1567 10315
subst 10309 272 646 10316 1567
mp 10308 10312 10317
mp 10023 10307 10318
mp 10017 10018 10319
intro 10320
imp 209 89
spec 636 1 1567
spec 635 5 10323
mp 10322 10324 1567
mp 191 10321 10325
intro 10326
dne 10327
intro 10328
intro 10329
intro 10330
gen 10331
gen 10332
gen 10333
gen 10334
gen 10335
gen 10336
mp 659 10011 10337
intro 10338
imp 2191 89
spec 215 1 1567
spec 214 5 10341
imp 365 357
spec 211 5 1567
spec 10343 1 10344
mp 205 10345 1567
mp 209 10342 10346
imp 2380 126
spec 115 5 1567
spec 10348 1 10349
subst 2191 1 5 1567 2240
mp 109 10350 10351
mp 113 1567 10352
intro 10353
mp 10340 10347 10354
intro 10355
gen 10356
gen 10357
mp 637 10339 10358
intro 10359
+ 5 263
= 10361 132
spec 9200 263 1567
* 5 505
+ 17 10364
= 10365 1
= 25 42
spec 15 5 1567
spec 10367 263 10368
subst 10366 264 132 9778 10369
mp 10362 10363 10370
intro 10371
mp 9202 1567 10372
intro 10373
gen 10374
mp 267 9773 10375
intro 10376
dne 10377
intro 10378
gen 10379
gen 10380
gen 10381
gen 10382
mp 634 10360 10383
intro 10384
* 6 272
s 10386
* 10387 1
* 9042 17
s 10389
= 10388 10390
imp 10391 89
all 10392
imp 10393 89
imp 3670 10394
all 10395
imp 10396 89
all 10397
imp 209 445
imp 322 10399
all 10400
* 6 589
s 10402
* 10403 1
* 7651 17
s 10405
= 10404 10406
imp 10407 89
all 10408
imp 10409 89
imp 500 10410
all 10411
imp 10412 89
all 10413
imp 10414 89
imp 10401 10415
imp 437 10416
spec 519 17 1567
spec 10417 5 10418
mp 570 10419 1567
mp 577 10420 1567
+ 9047 117
= 5 10422
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
imp 9636 10427
imp 10428 89
imp 776 8684
imp 760 10430
all 10431
all 10432
imp 10433 89
imp 10429 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
s 9775
* 504 272
+ 10441 17
* 10440 10442
+ 272 10443
= 10444 539
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
imp 537 10449
imp 10450 89
* 9073 117
s 10452
* 9072 596
+ 10454 132
* 10453 10455
+ 596 10456
= 10457 598
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
imp 595 10462
imp 10463 89
imp 605 10464
imp 588 10465
all 10466
all 10467
imp 10468 89
imp 10451 10469
imp 10470 89
s 395
* 257 132
+ 10473 5
* 10472 10474
+ 132 10475
spec 10437 10476 1567
= 25 504
imp 10478 89
all 10479
imp 10480 89
imp 126 3681
spec 180 5 1567
spec 10482 257 10483
= 133 504
imp 10485 89
all 10486
imp 10487 89
= 25 132
imp 10489 89
all 10490
imp 10491 89
= 118 272
imp 10493 89
all 10494
imp 10495 89
imp 2007 126
imp 10496 10497
imp 113 712
imp 1319 10499
all 10500
spec 130 5 1567
spec 10501 117 10502
spec 10498 257 10503
mp 10492 10504 1567
+ 7549 1
= 10506 504
imp 10507 89
all 10508
imp 10509 89
= 133 7549
imp 10511 89
all 10512
imp 10513 89
* 51 272
= 1334 10515
imp 10516 89
all 10517
imp 10518 89
+ 10515 1
= 10520 5
imp 10521 89
all 10522
imp 10523 89
imp 10524 2007
imp 10519 10525
imp 113 8482
imp 2526 10527
all 10528
spec 130 117 1567
spec 10529 3006 10530
spec 10526 257 10531
= 117 3006
imp 6463 2007
spec 115 117 1567
spec 10534 3006 10535
= 1 7549
spec 56 117 1567
refl 3006
law 10539
subst 10537 3006 117 10538 10540
mp 10533 10536 10541
mp 10514 10532 10542
= 133 132
imp 10544 89
all 10545
imp 10546 89
= 309 376
imp 10548 89
all 10549
imp 10550 89
= 309 638
imp 10552 89
all 10553
imp 10554 89
= 10520 645
imp 10556 89
all 10557
imp 10558 89
imp 2007 10559
imp 10555 10560
= 309 640
imp 10562 89
all 10563
imp 10564 89
+ 2928 1
= 10566 1021
imp 10567 89
all 10568
imp 10569 89
imp 113 10570
imp 10565 10571
all 10572
= 10566 153
imp 10574 89
all 10575
imp 10576 89
imp 113 10577
imp 570 10578
all 10579
all 10580
spec 162 51 1567
spec 10581 173 10582
spec 10573 117 10583
spec 10561 117 10584
spec 313 17 1567
mp 10551 10585 10586
spec 97 117 1567
mp 10547 10587 10588
mp 10510 10543 10589
mp 10488 10505 10590
mp 10481 10484 10591
mp 537 1567 10592
* 1 10474
+ 10594 132
* 10595 258
+ 10596 5
= 10476 10597
spec 10446 10595 1567
s 547
* 10600 10442
+ 272 10601
* 1 10442
+ 10603 272
* 10604 505
+ 10605 17
= 10602 10606
s 9637
* 9041 589
+ 10609 5
* 10608 10610
+ 589 10611
* 1 10610
+ 10613 589
* 10614 9042
+ 10615 5
= 10612 10616
all 10617
s 9660
* 9072 17
+ 10620 5
* 10619 10621
+ 17 10622
* 1 10621
+ 10624 17
* 10625 9073
+ 10626 5
= 10623 10627
all 10628
all 10629
spec 532 257 1567
spec 10630 132 10631
spec 10618 5 10632
spec 10607 1 10633
mp 10598 10599 10634
intro 10635
mp 10448 10593 10636
intro 10637
mp 10451 1567 10638
= 9715 10456
imp 10640 89
all 10641
imp 10642 89
* 8208 1
= 10644 5
imp 10645 89
all 10646
imp 10647 89
+ 767 5
= 10649 8245
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
imp 8244 10654
imp 10655 89
imp 10648 10656
imp 8252 10657
+ 10609 117
* 10390 10659
= 174 8254
imp 10661 89
all 10662
imp 10663 89
+ 8259 17
= 800 10665
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
imp 10664 10670
imp 10671 89
* 8254 1
= 10673 5
imp 10674 89
all 10675
imp 10676 89
+ 800 5
= 10678 10665
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
imp 10664 10683
imp 10684 89
imp 10677 10685
imp 10672 10686
all 10687
= 174 8809
imp 10689 89
all 10690
imp 10691 89
+ 8814 17
= 1239 10693
imp 10694 89
all 10695
imp 10696 89
imp 10697 89
imp 10692 10698
imp 10699 89
* 8809 1
= 10701 5
imp 10702 89
all 10703
imp 10704 89
+ 1239 5
= 10706 10693
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
imp 10692 10711
imp 10712 89
imp 10705 10713
imp 10700 10714
all 10715
all 10716
= 1589 539
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
imp 537 10722
imp 10723 89
+ 1589 5
= 10725 539
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
imp 537 10730
imp 10731 89
imp 551 10732
imp 10724 10733
all 10734
all 10735
all 10736
spec 565 589 1567
spec 10737 272 10738
spec 10717 5 10739
spec 10688 1 10740
spec 10658 10660 10741
mp 605 10742 1567
= 9715 10453
imp 10744 89
all 10745
imp 10746 89
* 866 596
s 10748
* 10749 132
s 10750
= 10644 10751
imp 10752 89
all 10753
imp 10754 89
* 10751 5
= 10644 10756
imp 10757 89
all 10758
imp 10759 89
imp 10755 10760
= 10673 17
imp 10762 89
all 10763
imp 10764 89
= 10673 69
imp 10766 89
all 10767
imp 10768 89
imp 10765 10769
all 10770
spec 342 10387 1567
spec 10771 10390 10772
spec 10761 10659 10773
= 7 589
imp 10775 89
all 10776
imp 10777 89
* 6 596
s 10779
* 10780 1
= 10781 10751
imp 10782 89
all 10783
imp 10784 89
imp 10778 10785
spec 10786 5 1567
mp 588 10787 1567
mp 10747 10774 10788
mp 10643 10743 10789
intro 10790
intro 10791
gen 10792
gen 10793
mp 10468 10639 10794
intro 10795
mp 10471 10477 10796
intro 10797
mp 10439 1567 10798
intro 10799
gen 10800
mp 10398 10421 10801
intro 10802
dne 10803
intro 10804
intro 10805
intro 10806
gen 10807
gen 10808
gen 10809
gen 10810
mp 629 10385 10811
intro 10812
mp 537 1567 1567
intro 10814
intro 10815
mp 545 1567 10816
intro 10817
dne 10818
mp 537 1567 10819
mp 543 1567 1567
intro 10821
intro 10822
mp 545 1567 10823
intro 10824
dne 10825
+ 589 17
= 10827 10422
imp 10828 89
all 10829
imp 10830 89
= 9637 17
imp 10832 89
all 10833
+ 596 117
+ 9078 132
= 10835 10836
imp 10837 89
all 10838
imp 10839 89
* 8 9042
+ 10841 117
= 10827 10842
spec 10838 8 1567
* 18 9073
+ 10845 132
= 5984 10846
* 5 9042
+ 10848 117
= 1 596
refl 589
law 10851
subst 10850 589 10849 1567 10852
* 17 9073
+ 10854 132
+ 10855 1
= 10856 10846
* 9073 5
= 1 10858
refl 9637
law 10860
subst 10859 9637 17 1567 10861
subst 2181 17 9637 10862 2183
+ 10855 10858
= 10864 1
* 1 5084
* 5 5084
+ 273 117
+ 10867 10868
+ 5 10869
+ 5075 10870
+ 10866 10871
+ 1 10872
= 1 10846
= 10846 1
+ 10867 273
+ 5 10876
+ 5075 10877
+ 10866 10878
+ 1 10879
+ 10880 117
* 272 589
* 5 10882
* 17 10882
+ 10884 6464
+ 17 10885
+ 927 10886
+ 10883 10887
+ 5 10888
+ 10889 132
= 10890 1
+ 10879 117
+ 1 10892
+ 10888 132
+ 5 10894
= 10895 8
= 10894 1
+ 10878 117
+ 10866 10898
+ 10887 132
+ 10883 10900
+ 10883 1
= 10901 10902
= 10900 1
+ 10877 117
+ 5075 10905
+ 10886 132
+ 927 10907
+ 927 1
= 10908 10909
= 10907 1
+ 10876 117
+ 5 10912
+ 10885 132
+ 17 10914
= 10915 25
+ 10885 1
+ 6464 1
+ 10884 10918
= 10917 10919
* 589 596
* 117 10921
+ 10922 5
+ 10923 1
+ 10922 8
= 10924 10925
all 10926
spec 23 10867 1567
spec 10927 273 10928
spec 10920 117 10929
refl 10913
law 10931
subst 10916 10912 10869 10930 10932
+ 10886 1
+ 17 10917
= 10934 10935
+ 117 8
= 164 10937
all 10938
spec 23 5 1567
spec 10939 10876 10940
spec 10936 117 10941
subst 10911 10913 10870 10933 10942
refl 10906
law 10944
subst 10910 10905 10870 10943 10945
+ 10887 1
+ 927 10934
= 10947 10948
+ 4473 5
+ 10950 1
+ 4473 8
= 10951 10952
all 10953
spec 23 5075 1567
spec 10954 10877 10955
spec 10949 117 10956
subst 10904 10906 10871 10946 10957
refl 10899
law 10959
subst 10903 10898 10871 10958 10960
+ 10888 1
+ 10883 10947
= 10962 10963
* 17 10921
+ 10965 5
+ 10966 1
+ 10965 8
= 10967 10968
all 10969
spec 23 10866 1567
spec 10970 10878 10971
spec 10964 117 10972
subst 10897 10899 10872 10961 10973
refl 10893
law 10975
subst 10896 10892 10872 10974 10976
+ 10889 1
+ 5 10962
= 10978 10979
spec 23 1 1567
spec 22 10879 10981
spec 10980 117 10982
subst 10891 10893 10873 10977 10983
= 10846 3962
= 10845 1
+ 5084 272
+ 51 10987
* 13 10988
+ 5 17
+ 10882 589
+ 51 10991
* 10990 10992
= 10993 1
+ 10866 5075
+ 1 10995
+ 10996 10877
+ 10883 927
+ 5 10998
+ 10999 10886
= 11000 1
+ 10995 10877
+ 1 11002
+ 10998 10886
+ 5 11004
= 11005 8
+ 10998 1
+ 10883 10909
= 11007 11008
spec 10970 5075 10971
spec 11009 10877 11010
refl 11003
law 11012
subst 11006 11002 10879 11011 11013
+ 10999 1
+ 5 11007
= 11015 11016
spec 22 10995 10981
spec 11017 10877 11018
subst 11001 11003 10880 11014 11019
* 1 10988
* 5 10988
+ 11021 11022
* 5 10992
* 17 10992
+ 11024 11025
= 11026 1
+ 10996 11022
+ 10999 11025
= 11029 11015
= 11025 1
* 5 51
* 5 10987
+ 11032 11033
* 17 51
* 17 10991
+ 11035 11036
= 11037 1
+ 5 11033
+ 17 11036
= 11040 25
+ 10882 1
* 17 11042
+ 10884 70
= 11043 11044
* 117 8
+ 153 331
= 11046 11047
all 11048
spec 74 5 1567
spec 11049 5084 11050
spec 11045 272 11051
refl 11039
law 11053
subst 11041 11033 10876 11052 11054
+ 1 11036
= 11037 11056
refl 11034
law 11058
subst 11057 11032 5 5710 11059
subst 11038 11039 10877 11055 11060
* 17 309
+ 11035 70
= 11062 11063
spec 11049 51 11050
spec 11064 10987 11065
subst 11031 11034 10877 11061 11066
refl 11028
law 11068
subst 11030 11022 10877 11067 11069
+ 1 11025
= 11026 11071
= 11024 1
* 1 10987
+ 52 11074
* 5 10991
+ 11032 11076
= 11077 1
+ 1 11074
+ 5 11076
= 11080 8
* 5 11042
+ 10883 59
= 11082 11083
spec 74 1 1567
spec 73 5084 11085
spec 11084 272 11086
refl 11079
law 11088
subst 11081 11074 10995 11087 11089
+ 1 11076
= 11077 11091
spec 53 1 1567
refl 11075
law 11094
subst 11092 52 1 11093 11095
subst 11078 11079 10996 11090 11096
* 5 309
+ 11032 59
= 11098 11099
spec 73 51 11085
spec 11100 10987 11101
subst 11073 11075 10996 11097 11102
refl 11023
law 11104
subst 11072 11021 10996 11103 11105
subst 11027 11028 10997 11070 11106
* 10990 1
+ 59 70
= 11108 11109
spec 80 1 1567
spec 79 5 11111
spec 11110 10988 11112
subst 10994 11023 10997 11107 11113
subst 10994 10997 10880 11020 11114
* 13 9042
* 10990 9073
= 11117 11108
= 9073 1
+ 10987 51
+ 10991 51
= 11121 1
+ 51 272
+ 5084 11123
+ 10882 309
+ 51 11042
= 11125 11126
+ 10921 8
+ 10921 1
+ 5 11129
= 11128 11130
all 11131
spec 34 5084 1567
spec 11132 51 11133
spec 11127 272 11134
+ 5084 6023
+ 589 51
+ 10882 11137
= 11138 11042
+ 1 589
= 1583 11140
spec 15 272 1567
spec 11141 51 11142
refl 11136
law 11144
subst 11139 6023 11123 11143 11145
+ 10991 1
+ 10882 1583
= 11147 11148
+ 10921 5
+ 11150 1
= 11151 11128
all 11152
spec 23 5084 1567
spec 11153 272 11154
spec 11149 51 11155
subst 11122 11136 11124 11146 11156
subst 11122 11124 10988 11135 11157
s 10987
= 1 11121
+ 10987 0
s 11161
+ 10991 0
s 11163
= 11164 198
add0 10987
law 11166
refl 11162
law 11168
subst 11165 11161 10987 11167 11169
addS 10987 0
law 11171
subst 11122 11162 11159 11170 11172
refl 11120
law 11174
subst 11160 11120 11159 11173 11175
= 9073 198
= 9072 1
* 3928 272
* 11123 589
= 11180 1
+ 272 5084
spec 11141 5084 11142
+ 10515 5084
* 51 589
+ 11185 10882
+ 1 10882
= 11186 11187
spec 56 272 1567
refl 11184
law 11190
subst 11188 10515 272 11189 11191
* 11123 1
+ 55 1273
= 11193 11194
spec 3954 132 3955
spec 11195 272 11196
subst 11181 11184 11182 11192 11197
subst 11181 11182 10987 11183 11198
= 9072 3314
= 640 1
= 1 6023
= 6023 1
= 5638 198
add0 132
law 11205
refl 3972
law 11207
subst 11204 3971 132 11206 11208
addS 132 0
law 11210
subst 11203 3972 638 11209 11211
refl 3966
law 11213
subst 11202 3966 638 11212 11214
subst 11201 3966 3928 6026 11215
refl 9041
law 11217
subst 11200 638 3928 11216 11218
subst 11178 11179 10987 11199 11219
refl 9042
law 11221
subst 11177 9041 10987 11220 11222
subst 11119 11159 11120 11176 11223
subst 11119 11120 10988 11158 11224
refl 11116
law 11226
subst 11118 9042 10988 11225 11227
= 10845 9078
spec 10367 1 10368
refl 10841
law 11231
subst 11229 8 13 11230 11232
subst 10986 11116 10989 11228 11233
subst 10986 10989 10880 11115 11234
refl 10842
law 11236
subst 10985 10841 10880 11235 11237
subst 10875 10881 10873 10984 11238
subst 10874 10842 10873 11239 11237
+ 10870 10996
+ 6464 132
+ 10884 11242
+ 17 11243
+ 11244 10999
= 11245 1
+ 5075 10869
+ 10866 11247
+ 1 11248
+ 5 11249
+ 927 11243
+ 10883 11251
+ 5 11252
+ 17 11253
= 11254 1
+ 5 11248
+ 1 11256
+ 17 11252
+ 5 11258
= 11259 8
= 11258 1
+ 5 11247
+ 10866 11262
+ 17 11251
+ 10883 11264
= 11265 10902
+ 17 10909
+ 927 25
= 11267 11268
+ 5 118
= 10937 11270
all 11271
spec 34 5 1567
spec 11272 5075 11273
spec 11269 10869 11274
refl 11263
law 11276
subst 11266 11262 10871 11275 11277
+ 17 10902
+ 10883 25
= 11279 11280
spec 11272 10866 11273
spec 11281 11247 11282
subst 11261 11263 10872 11278 11283
refl 11257
law 11285
subst 11260 11256 10872 11284 11286
spec 11272 1 11273
spec 32 11248 11288
subst 11255 11257 10873 11287 11289
+ 10869 10996
+ 5 11291
+ 11243 10999
+ 17 11293
= 11294 25
= 11293 1
+ 5075 10868
+ 10866 11297
+ 1 11298
+ 10867 11299
+ 927 11242
+ 10883 11301
+ 5 11302
+ 10884 11303
= 11304 1
+ 10867 11298
+ 1 11306
+ 10884 11302
+ 5 11308
= 11309 8
= 11308 1
+ 10867 11297
+ 10866 11312
+ 10884 11301
+ 10883 11314
= 11315 10902
+ 10884 10909
+ 10884 1
+ 927 11318
= 11317 11319
+ 10922 1
+ 5 11321
= 10925 11322
all 11323
spec 34 10867 1567
spec 11324 5075 11325
spec 11320 10868 11326
refl 11313
law 11328
subst 11316 11312 11247 11327 11329
+ 10884 10902
+ 10883 11318
= 11331 11332
spec 11324 10866 11325
spec 11333 11297 11334
subst 11311 11313 11248 11330 11335
refl 11307
law 11337
subst 11310 11306 11248 11336 11338
+ 10884 8
+ 5 11318
= 11340 11341
spec 11324 1 11325
spec 11342 11298 11343
subst 11305 11307 11249 11339 11344
+ 10868 10996
+ 10867 11346
+ 11242 10999
+ 10884 11348
= 11349 11318
= 11348 1
+ 5075 117
+ 10866 11352
+ 1 11353
+ 273 11354
+ 927 132
+ 10883 11356
+ 5 11357
+ 6464 11358
= 11359 1
+ 273 11353
+ 1 11361
+ 6464 11357
+ 5 11363
= 11364 8
= 11363 1
+ 273 11352
+ 10866 11367
+ 6464 11356
+ 10883 11369
= 11370 10902
+ 6464 10909
+ 927 10918
= 11372 11373
+ 7271 8
+ 7271 1
+ 5 11376
= 11375 11377
all 11378
spec 34 273 1567
spec 11379 5075 11380
spec 11374 117 11381
refl 11368
law 11383
subst 11371 11367 11297 11382 11384
+ 6464 10902
+ 10883 10918
= 11386 11387
spec 11379 10866 11380
spec 11388 11352 11389
subst 11366 11368 11298 11385 11390
refl 11362
law 11392
subst 11365 11361 11298 11391 11393
+ 6464 8
+ 5 10918
= 11395 11396
spec 11379 1 11380
spec 11397 11353 11398
subst 11360 11362 11299 11394 11399
+ 117 10996
+ 273 11401
+ 132 10999
+ 6464 11403
= 11404 10918
= 11403 1
+ 117 10995
+ 1 11407
+ 132 10998
+ 5 11409
= 11410 8
= 11409 1
+ 117 5075
+ 10866 11413
+ 132 927
+ 10883 11415
= 11416 10902
spec 3963 5075 3964
refl 11414
law 11419
subst 11417 11413 11352 11418 11420
+ 132 10902
+ 10883 133
= 11422 11423
+ 272 8
+ 5 1334
= 11425 11426
all 11427
spec 34 117 1567
spec 11428 10866 11429
spec 11424 5075 11430
subst 11412 11414 11353 11421 11431
refl 11408
law 11433
subst 11411 11407 11353 11432 11434
spec 11428 1 11429
spec 6017 10995 11436
subst 11406 11408 11354 11435 11437
refl 11402
law 11439
subst 11405 11401 11354 11438 11440
+ 11242 1
+ 6464 133
= 11442 11443
+ 7271 5
+ 11445 1
= 11446 11375
all 11447
spec 23 273 1567
spec 11448 117 11449
spec 11444 10996 11450
subst 11351 11402 11355 11441 11451
subst 11351 11355 11299 11400 11452
refl 11347
law 11454
subst 11350 11346 11299 11453 11455
+ 11243 1
+ 10884 11442
= 11457 11458
spec 10927 10868 10928
spec 11459 10996 11460
subst 11296 11347 11300 11456 11461
subst 11296 11300 11249 11345 11462
refl 11292
law 11464
subst 11295 11291 11249 11463 11465
+ 11244 1
+ 17 11457
= 11467 11468
spec 10939 10869 10940
spec 11469 10996 11470
subst 11246 11292 11250 11466 11471
subst 11246 11250 10873 11290 11472
+ 10870 9637
+ 11244 10858
= 11475 11467
= 10858 1
* 10988 1
* 10992 5
= 11479 1
* 10987 1
+ 55 11481
* 10991 5
+ 238 11483
= 11484 1
+ 1 11481
+ 5 11483
= 11487 8
= 11483 1
+ 5128 1273
* 10882 5
+ 11491 3031
= 11492 1
+ 10866 1273
+ 10883 3031
= 11495 10902
= 1629 3314
spec 66 272 1567
spec 11497 1 11498
refl 11494
law 11500
subst 11496 1273 5075 11499 11501
+ 1 3031
= 11492 11503
= 11491 1
* 132 5075
* 272 927
= 11507 1
* 3786 272
* 273 1
* 5 1273
= 11510 11511
spec 85 132 3442
spec 11512 272 11513
* 1418 272
* 3023 589
= 11516 3314
spec 5076 1 5077
refl 11515
law 11519
subst 11517 1418 3786 11518 11520
= 1 11516
spec 7198 1 7199
spec 5113 272 11523
subst 11522 11515 11506 11524 11520
subst 11508 11515 11509 11521 11525
subst 11508 11509 10866 11514 11526
* 272 3031
= 11528 1273
refl 5129
law 11530
subst 11529 1273 5075 11499 11531
* 10882 1
* 272 1629
= 11533 11534
spec 7198 272 7199
spec 11535 1 11536
subst 11505 5129 11506 11532 11537
subst 11505 11506 10866 11527 11538
refl 11490
law 11540
subst 11504 5128 10866 11539 11541
subst 11493 11494 10995 11502 11542
* 10991 1
+ 11533 1629
= 11544 11545
* 11150 1
* 10921 1
+ 11548 59
= 11547 11549
all 11550
spec 80 5084 1567
spec 11551 272 11552
spec 11546 1 11553
subst 11489 11490 10995 11543 11554
refl 11486
law 11556
subst 11488 11481 10995 11555 11557
+ 1 11483
= 11484 11559
refl 11482
law 11561
subst 11560 55 1 2874 11562
subst 11485 11486 10996 11558 11563
* 10992 1
+ 55 11544
= 11565 11566
spec 3954 10987 3955
spec 11567 1 11568
subst 11480 11482 10996 11564 11569
= 10858 64
subst 11571 9042 10988 11225 10861
subst 11477 11478 10996 11570 11572
refl 11474
law 11574
subst 11476 9637 10996 11573 11575
+ 1 10858
= 10864 11577
= 10855 1
= 10855 3962
= 10854 1
= 10854 70
refl 10848
law 11583
subst 11582 9042 10988 11225 11584
subst 11581 11022 10877 11067 11585
refl 10849
law 11587
subst 11580 10848 10877 11586 11588
subst 11579 10905 10870 10943 11589
+ 10849 9637
refl 11591
law 11592
subst 11578 10849 10870 11590 11593
subst 10865 11474 11241 11576 11594
subst 10865 11241 10873 11473 11595
subst 10865 10873 10842 11240 11596
subst 10857 9637 17 10863 11597
subst 10847 10849 589 10853 11598
mp 10843 10844 11599
intro 11600
mp 10840 1567 11601
intro 11602
gen 11603
mp 10834 1567 11604
intro 11605
dne 11606
mp 10831 1567 11607
intro 11608
gen 11609
mp 542 10826 11610
intro 11611
dne 11612
mp 556 10820 11613
intro 11614
intro 11615
intro 11616
gen 11617
gen 11618
gen 11619
gen 11620
gen 11621
mp 566 10813 11622
intro 11623
+ 5070 17
* 743 11625
+ 117 11626
= 11627 1
* 1 3774
* 1 4483
* 117 117
* 17 11631
* 1 11632
+ 17 4483
+ 5 11634
+ 11633 11635
+ 11630 11636
+ 11629 11637
+ 64 11638
* 5 11625
+ 11640 117
* 11641 638
+ 11642 17
= 1 11643
= 11643 1
+ 11633 11634
+ 11630 11646
+ 11629 11647
+ 64 11648
+ 11649 5
* 5 3779
* 132 132
* 117 11652
* 5 11653
+ 117 5080
+ 11654 11655
+ 5081 11656
+ 11651 11657
+ 3417 11658
+ 11659 17
= 11660 1
+ 11648 5
+ 64 11662
+ 11658 17
+ 3417 11664
+ 3417 1
= 11665 11666
= 11664 1
+ 11647 5
+ 11629 11669
+ 11657 17
+ 11651 11671
+ 11651 1
= 11672 11673
= 11671 1
+ 11646 5
+ 11630 11676
+ 11656 17
+ 5081 11678
+ 5081 1
= 11679 11680
= 11678 1
+ 11634 5
+ 11633 11683
+ 11655 17
+ 11654 11685
+ 11654 1
= 11686 11687
= 11685 1
+ 5 4483
+ 17 11690
+ 117 25
+ 17 118
= 11692 11693
spec 6018 5 6019
spec 11694 4483 11695
+ 4483 5
+ 17 11697
+ 5080 17
+ 117 11699
= 11700 118
+ 5080 1
+ 1 5080
= 11702 11703
spec 15 4483 1567
spec 11704 5 11705
refl 11698
law 11707
subst 11701 11697 11690 11706 11708
+ 11655 1
+ 117 11702
= 11710 11711
spec 6036 4483 6037
spec 11712 5 11713
subst 11689 11698 11691 11709 11714
subst 11689 11691 11635 11696 11715
refl 11684
law 11717
subst 11688 11683 11635 11716 11718
+ 11656 1
+ 11654 11710
= 11720 11721
* 272 272
* 132 11723
* 17 11724
+ 11725 5
+ 11726 1
+ 11725 8
= 11727 11728
all 11729
spec 23 11633 1567
spec 11730 11634 11731
spec 11722 5 11732
subst 11682 11684 11636 11719 11733
refl 11677
law 11735
subst 11681 11676 11636 11734 11736
+ 11657 1
+ 5081 11720
= 11738 11739
* 17 5084
+ 11741 5
+ 11742 1
+ 11741 8
= 11743 11744
all 11745
spec 23 11630 1567
spec 11746 11646 11747
spec 11740 5 11748
subst 11675 11677 11637 11737 11749
refl 11670
law 11751
subst 11674 11669 11637 11750 11752
+ 11658 1
+ 11651 11738
= 11754 11755
* 17 874
+ 11757 5
+ 11758 1
+ 11757 8
= 11759 11760
all 11761
spec 23 11629 1567
spec 11762 11647 11763
spec 11756 5 11764
subst 11668 11670 11638 11753 11765
refl 11663
law 11767
subst 11667 11662 11638 11766 11768
+ 11659 1
+ 3417 11754
= 11770 11771
+ 11697 1
+ 4483 8
= 11773 11774
all 11775
spec 23 64 1567
spec 11776 11648 11777
spec 11772 5 11778
subst 11661 11663 11639 11769 11779
= 11643 42
= 11642 1
+ 11630 17
+ 64 11783
* 11784 3926
+ 5081 117
+ 3417 11786
* 11787 3928
= 11788 1
+ 64 11629
+ 11790 11647
+ 3417 11651
+ 11792 1
+ 3417 11673
= 11793 11794
spec 11776 11629 11777
spec 11795 11647 11796
* 64 3926
* 11783 3926
+ 11798 11799
* 3417 3928
* 11786 3928
+ 11801 11802
= 11803 1
+ 11790 11799
+ 11792 11802
= 11806 11793
= 11802 1
+ 11630 11633
+ 11809 11634
+ 5081 11654
+ 11811 1
+ 5081 11687
= 11812 11813
spec 11746 11633 11747
spec 11814 11634 11815
* 11630 3926
* 17 3926
+ 11817 11818
* 5081 3928
* 117 3928
+ 11820 11821
= 11822 1
+ 11809 11818
+ 11811 11821
= 11825 11812
= 11821 1
+ 11035 4483
* 117 51
+ 11829 5080
= 11830 11703
spec 53 17 1567
refl 11828
law 11833
subst 11831 11035 17 11832 11834
* 117 309
+ 11829 331
= 11836 11837
* 132 8
+ 2984 1418
= 11839 11840
all 11841
spec 74 17 1567
spec 11842 51 11843
spec 11838 117 11844
subst 11827 11828 11634 11835 11845
refl 11824
law 11847
subst 11826 11818 11634 11846 11848
+ 1 11821
= 11822 11850
= 11820 1
* 11630 51
* 11630 117
+ 11853 11854
* 5081 51
* 5081 132
+ 11856 11857
= 11858 1
+ 11630 11854
+ 5081 11857
= 11861 11680
= 11857 1
* 4483 117
* 1 11864
* 5080 132
* 5 11866
= 11867 59
* 5080 1
* 117 1418
= 11869 11870
all 5906
spec 86 17 1567
spec 11872 117 11873
spec 11871 117 11874
refl 11865
law 11876
subst 11868 11864 11632 11875 11877
* 5081 1
* 5 11869
= 11879 11880
spec 85 4483 3442
spec 11881 117 11882
subst 11863 11865 11633 11878 11883
refl 11860
law 11885
subst 11862 11854 11633 11884 11886
+ 1 11857
= 11858 11888
spec 53 11630 1567
refl 11855
law 11891
subst 11889 11853 11630 11890 11892
subst 11859 11860 11809 11887 11893
* 5081 309
+ 11856 11879
= 11895 11896
* 11741 8
* 11741 5
* 11741 1
+ 11899 11900
= 11898 11901
all 11902
spec 74 11630 1567
spec 11903 51 11904
spec 11897 117 11905
subst 11852 11855 11809 11894 11906
refl 11819
law 11908
subst 11851 11817 11809 11907 11909
subst 11823 11824 11810 11849 11910
* 11786 1
+ 11879 331
= 11912 11913
* 11742 1
+ 11900 59
= 11915 11916
all 11917
spec 80 11630 1567
spec 11918 17 11919
spec 11914 3926 11920
subst 11808 11819 11810 11911 11921
subst 11808 11810 11647 11816 11922
refl 11805
law 11924
subst 11807 11799 11647 11923 11925
+ 1 11802
= 11803 11927
= 11801 1
* 64 51
* 64 117
+ 11930 11931
* 3417 51
* 3417 132
+ 11933 11934
= 11935 1
+ 64 11931
+ 3417 11934
= 11938 11666
* 3417 1
* 5 70
= 11940 11941
spec 85 5 3442
spec 11942 117 11943
refl 11937
law 11945
subst 11939 11931 11629 11944 11946
+ 1 11934
= 11935 11948
spec 53 64 1567
refl 11932
law 11951
subst 11949 11930 64 11950 11952
subst 11936 11937 11790 11947 11953
* 3417 309
+ 11933 11940
= 11955 11956
* 4483 8
* 4483 5
* 4483 1
+ 11959 11960
= 11958 11961
all 11962
spec 74 64 1567
spec 11963 51 11964
spec 11957 117 11965
subst 11929 11932 11790 11954 11966
refl 11800
law 11968
subst 11928 11798 11790 11967 11969
subst 11804 11805 11791 11926 11970
* 11787 1
+ 11940 11912
= 11972 11973
* 11697 1
+ 11960 59
= 11975 11976
all 11977
spec 80 64 1567
spec 11978 11783 11979
spec 11974 3926 11980
subst 11789 11800 11791 11971 11981
subst 11789 11791 11649 11797 11982
* 11784 376
* 11787 638
= 11985 11972
refl 11984
law 11987
subst 11986 376 3926 3985 11988
* 1 638
= 11642 11990
= 11641 1
+ 64 11630
+ 11993 17
+ 3417 5081
+ 11995 1
+ 3417 11680
= 11996 11997
spec 11776 11630 11777
spec 11998 17 11999
= 11641 5984
= 11640 1
* 1 11690
* 5 25
+ 3417 59
= 12004 12005
spec 73 5 11085
spec 12006 4483 12007
= 11640 59
= 11625 1
= 11625 42
spec 3787 17 3788
refl 522
law 12013
subst 12011 426 4483 12012 12014
subst 12010 11697 11690 11706 12015
refl 525
law 12017
subst 12009 522 11690 12016 12018
subst 12002 12003 11993 12008 12019
refl 526
law 12021
subst 12001 525 11993 12020 12022
subst 11992 11994 11784 12000 12023
refl 527
law 12025
subst 11991 526 11784 12024 12026
subst 11782 11984 11785 11989 12027
subst 11782 11785 11649 11983 12028
refl 528
law 12030
subst 11781 527 11649 12029 12031
subst 11645 11650 11639 11780 12032
subst 11644 528 11639 12033 12031
+ 11633 11690
+ 11630 12035
+ 11629 12036
+ 64 12037
+ 17 12038
+ 17 5080
+ 11654 12040
+ 5081 12041
+ 11651 12042
+ 3417 12043
+ 117 12044
= 12045 1
+ 17 12037
+ 64 12047
+ 117 12043
+ 3417 12049
= 12050 11666
= 12049 1
+ 17 12036
+ 11629 12053
+ 117 12042
+ 11651 12055
= 12056 11673
= 12055 1
+ 17 12035
+ 11630 12059
+ 117 12041
+ 5081 12061
= 12062 11680
= 12061 1
+ 11633 11691
+ 117 12040
+ 11654 12066
= 12067 11687
refl 12065
law 12069
subst 12068 11691 11635 11696 12070
+ 117 11687
+ 11654 118
= 12072 12073
spec 6018 11633 6019
spec 12074 11690 12075
subst 12064 12065 11636 12071 12076
refl 12060
law 12078
subst 12063 12059 11636 12077 12079
+ 117 11680
+ 5081 118
= 12081 12082
spec 6018 11630 6019
spec 12083 12035 12084
subst 12058 12060 11637 12080 12085
refl 12054
law 12087
subst 12057 12053 11637 12086 12088
+ 117 11673
+ 11651 118
= 12090 12091
spec 6018 11629 6019
spec 12092 12036 12093
subst 12052 12054 11638 12089 12094
refl 12048
law 12096
subst 12051 12047 11638 12095 12097
+ 117 11666
+ 3417 118
= 12099 12100
spec 6018 64 6019
spec 12101 12037 12102
subst 12046 12048 11639 12098 12103
= 11627 118
= 11626 1
+ 1 1048
+ 51 12107
* 12108 11690
+ 5 5087
+ 51 12110
* 12111 12040
= 12112 1
+ 11629 11809
+ 64 12114
+ 11690 12115
+ 11651 11811
+ 3417 12117
+ 12040 12118
= 12119 1
+ 11633 4483
+ 11630 12121
+ 11629 12122
+ 64 12123
+ 5 12124
+ 11654 5080
+ 5081 12126
+ 11651 12127
+ 3417 12128
+ 17 12129
= 12130 1
+ 5 12123
+ 64 12132
+ 17 12128
+ 3417 12134
= 12135 11666
= 12134 1
+ 5 12122
+ 11629 12138
+ 17 12127
+ 11651 12140
= 12141 11673
= 12140 1
+ 5 12121
+ 11630 12144
+ 17 12126
+ 5081 12146
= 12147 11680
+ 17 11687
+ 11654 25
= 12149 12150
spec 11272 11633 11273
spec 12151 4483 12152
refl 12145
law 12154
subst 12148 12144 12035 12153 12155
+ 17 11680
+ 5081 25
= 12157 12158
spec 11272 11630 11273
spec 12159 12121 12160
subst 12143 12145 12036 12156 12161
refl 12139
law 12163
subst 12142 12138 12036 12162 12164
+ 17 11673
+ 11651 25
= 12166 12167
spec 11272 11629 11273
spec 12168 12122 12169
subst 12137 12139 12037 12165 12170
refl 12133
law 12172
subst 12136 12132 12037 12171 12173
+ 17 11666
+ 3417 25
= 12175 12176
spec 11272 64 11273
spec 12177 12123 12178
subst 12131 12133 12038 12174 12179
+ 4483 12115
+ 5 12181
+ 5080 12118
+ 17 12183
= 12184 25
= 12183 1
+ 4483 12114
+ 64 12187
+ 5080 12117
+ 3417 12189
= 12190 11666
= 12189 1
+ 4483 11809
+ 11629 12193
+ 5080 11811
+ 11651 12195
= 12196 11673
= 12195 1
+ 4483 11633
+ 11630 12199
+ 5080 11654
+ 5081 12201
= 12202 11680
spec 11704 11633 11705
refl 12200
law 12205
subst 12203 12199 12121 12204 12206
+ 5080 11680
+ 5081 11702
= 12208 12209
+ 5084 8
+ 5084 1
+ 5 12212
= 12211 12213
all 12214
spec 34 4483 1567
spec 12215 11630 12216
spec 12210 11633 12217
subst 12198 12200 12122 12207 12218
refl 12194
law 12220
subst 12197 12193 12122 12219 12221
+ 5080 11673
+ 11651 11702
= 12223 12224
spec 12215 11629 12216
spec 12225 11809 12226
subst 12192 12194 12123 12222 12227
refl 12188
law 12229
subst 12191 12187 12123 12228 12230
+ 5080 11666
+ 3417 11702
= 12232 12233
spec 12215 64 12216
spec 12234 12114 12235
subst 12186 12188 12124 12231 12236
refl 12182
law 12238
subst 12185 12181 12124 12237 12239
+ 12040 1
+ 17 11702
= 12241 12242
spec 10939 4483 10940
spec 12243 12115 12244
subst 12120 12182 12125 12240 12245
subst 12120 12125 12038 12180 12246
* 51 11690
* 12107 11690
+ 12248 12249
* 51 12040
* 12110 12040
+ 12251 12252
= 12253 1
+ 11690 12249
+ 12040 12252
= 12256 12241
= 12252 1
+ 11629 11633
+ 11993 12259
+ 11651 11654
+ 11995 12261
= 12262 1
+ 11630 12259
+ 64 12264
+ 5081 12261
+ 3417 12266
= 12267 11666
+ 5081 11673
+ 11651 11680
= 12269 12270
+ 11741 1
+ 5 12272
= 11744 12273
all 12274
spec 34 11630 1567
spec 12275 11629 12276
spec 12271 11633 12277
refl 12265
law 12279
subst 12268 12264 12114 12278 12280
spec 11998 12259 11999
subst 12263 12265 12115 12281 12282
* 1048 11690
+ 12003 12284
* 5 12040
* 5087 12040
+ 12286 12287
= 12288 1
+ 11993 12284
+ 11995 12287
= 12291 11996
= 12287 1
* 1048 5
* 1048 4483
+ 12294 12295
* 5087 17
* 5087 5080
+ 12297 12298
= 12299 1
+ 11629 12295
+ 11651 12298
= 12302 11673
= 12298 1
* 117 4483
* 1 12305
* 132 5080
* 5 12307
= 12308 59
= 12307 1
* 426 117
* 5070 132
= 12312 3786
refl 12311
law 12314
subst 12313 426 4483 12012 12315
= 1 12312
* 5070 1
* 132 331
= 12318 12319
spec 5114 17 5115
spec 12320 117 12321
subst 12317 12311 12305 12322 12315
subst 12310 12311 11864 12316 12323
subst 12310 11864 11632 11875 12324
refl 12306
law 12326
subst 12309 12305 11632 12325 12327
spec 5895 4483 5896
subst 12304 12306 11633 12328 12329
refl 12301
law 12331
subst 12303 12295 11633 12330 12332
+ 1 12298
= 12299 12334
= 12297 1
* 1 153
* 5 151
= 12338 59
refl 12337
law 12340
subst 12339 153 3774 3789 12341
spec 5895 5 5896
subst 12336 12337 11629 12342 12343
refl 12296
law 12345
subst 12335 12294 11629 12344 12346
subst 12300 12301 12259 12333 12347
* 5087 25
+ 12297 5893
= 12349 12350
* 5089 8
* 5089 5
* 5089 1
+ 12353 12354
= 12352 12355
all 12356
spec 74 1048 1567
spec 12357 5 12358
spec 12351 4483 12359
subst 12293 12296 12259 12348 12360
refl 12290
law 12362
subst 12292 12284 12259 12361 12363
+ 1 12287
= 12288 12365
refl 12285
law 12367
subst 12366 12003 11993 12008 12368
subst 12289 12290 12260 12364 12369
* 12110 1
+ 59 5893
= 12371 12372
spec 79 1048 11111
spec 12373 11690 12374
subst 12258 12285 12260 12370 12375
subst 12258 12260 12115 12283 12376
refl 12255
law 12378
subst 12257 12249 12115 12377 12379
+ 1 12252
= 12253 12381
= 12251 1
* 51 4483
+ 238 12384
* 51 5080
+ 2928 12386
= 12387 1
+ 5 12384
+ 17 12386
= 12390 25
spec 56 4483 1567
refl 12389
law 12393
subst 12391 12384 4483 12392 12394
+ 1 12386
= 12387 12396
refl 12385
law 12398
subst 12397 238 5 3942 12399
subst 12388 12389 11690 12395 12400
* 51 25
+ 2928 55
= 12402 12403
* 51 8
+ 238 55
= 12405 12406
all 12407
spec 74 51 1567
spec 12408 5 12409
spec 12404 4483 12410
subst 12383 12385 11690 12401 12411
refl 12250
law 12413
subst 12382 12248 11690 12412 12414
subst 12254 12255 12116 12380 12415
* 12111 1
+ 55 12371
= 12417 12418
spec 3954 12107 3955
spec 12419 11690 12420
subst 12113 12250 12116 12416 12421
subst 12113 12116 12038 12247 12422
* 12108 522
* 12111 11625
= 12425 12417
refl 12424
law 12427
subst 12426 522 11690 12016 12428
* 1 11625
= 11626 12430
= 743 1
+ 12107 51
+ 12110 51
= 12434 1
+ 51 1048
+ 1 12436
+ 5 309
+ 51 8
= 12438 12439
spec 34 1 1567
spec 33 51 12441
spec 12440 1048 12442
+ 1048 51
+ 1 12444
+ 5087 51
+ 5 12446
= 12447 8
+ 5087 1
+ 1 5087
= 12449 12450
spec 15 1048 1567
spec 12451 51 12452
refl 12445
law 12454
subst 12448 12444 12436 12453 12455
+ 12110 1
+ 5 12449
= 12457 12458
spec 22 1048 10981
spec 12459 51 12460
subst 12435 12445 12437 12456 12461
subst 12435 12437 12108 12443 12462
s 12107
= 1 12434
+ 12107 0
s 12466
+ 12110 0
s 12468
= 12469 198
add0 12107
law 12471
refl 12467
law 12473
subst 12470 12466 12107 12472 12474
addS 12107 0
law 12476
subst 12435 12467 12464 12475 12477
refl 12433
law 12479
subst 12465 12433 12464 12478 12480
= 743 198
= 645 1
* 3926 1
* 3928 5
= 12485 1
+ 55 331
+ 238 2984
= 12488 1
+ 1 331
+ 5 2984
= 12491 8
refl 12490
law 12493
subst 12492 331 1048 5899 12494
+ 1 2984
= 12488 12496
refl 12487
law 12498
subst 12497 55 1 2874 12499
subst 12489 12490 12107 12495 12500
spec 3949 1 3956
subst 12486 12487 12107 12501 12502
= 645 64
refl 381
law 12505
subst 12504 376 3926 3985 12506
subst 12483 12484 12107 12503 12507
refl 521
law 12509
subst 12482 381 12107 12508 12510
subst 12432 12464 12433 12481 12511
subst 12432 12433 12108 12463 12512
refl 523
law 12514
subst 12431 521 12108 12513 12515
subst 12106 12424 12109 12429 12516
subst 12106 12109 12038 12423 12517
refl 524
law 12519
subst 12105 523 12038 12518 12520
subst 11628 12039 11639 12104 12521
subst 11628 11639 528 12034 12522
gen 12523
gen 12524
gen 12525
gen 12526
mp 533 11624 12527
intro 12528
imp 500 10394
all 12530
imp 12531 89
all 12532
imp 12533 89
imp 209 12534
all 12535
spec 12535 1 1567
mp 97 12537 3083
intro 12538
imp 380 10394
all 12540
imp 12541 89
all 12542
imp 12543 89
imp 456 12544
imp 12535 12545
all 12546
imp 2770 511
all 12548
imp 12549 89
all 12550
imp 12551 89
imp 102 12552
ind 12535
* 6 117
s 12555
* 12556 1
* 258 0
s 12558
= 12557 12559
imp 12560 89
all 12561
imp 12562 89
imp 2770 12563
all 12564
spec 12550 0 1567
mp 12565 12566 2797
intro 12567
intro 12568
mp 12553 12554 12569
spec 9596 5 9597
mp 107 12571 9599
mp 456 12572 1567
mp 209 1567 12573
= 7 638
imp 12575 89
all 12576
imp 12577 89
* 9073 17
s 12579
= 10404 12580
imp 12581 89
all 12582
imp 12583 89
imp 12578 12584
all 12585
imp 12586 89
all 12587
imp 12588 89
* 461 5
= 12590 10608
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
all 12595
= 118 117
imp 12597 89
all 12598
imp 12599 89
* 591 5
= 12601 10619
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
all 12606
imp 12607 89
imp 3670 12608
imp 10547 12609
imp 9071 12610
imp 9068 12611
imp 8622 9121
imp 322 12613
all 12614
* 762 5
s 10644
= 12616 12617
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
all 12622
imp 12623 89
imp 456 12624
imp 9202 12625
imp 12615 12626
imp 9117 12627
all 12628
= 309 596
imp 12630 89
all 12631
imp 12632 89
= 59 767
imp 12634 89
all 12635
imp 12636 89
imp 441 12637
imp 322 12638
all 12639
* 795 5
* 8328 1
s 12642
= 12641 12643
imp 12644 89
all 12645
imp 12646 89
imp 12647 89
all 12648
imp 12649 89
imp 456 12650
imp 452 12651
imp 12640 12652
imp 12633 12653
all 12654
all 12655
spec 477 117 1567
spec 12656 17 12657
spec 12629 17 12658
spec 12612 5 12659
mp 437 12660 1567
mp 448 12661 1567
spec 97 17 1567
mp 12600 12662 12663
mp 817 12664 1567
= 7 640
imp 12666 89
all 12667
imp 12668 89
* 10749 17
s 12670
= 10781 12671
imp 12672 89
all 12673
imp 12674 89
imp 12669 12675
all 12676
imp 12677 89
all 12678
imp 12679 89
= 7 866
imp 12681 89
all 12682
imp 12683 89
* 9346 1
* 9377 17
s 12686
= 12685 12687
imp 12688 89
all 12689
imp 12690 89
imp 12684 12691
all 12692
imp 12693 89
all 12694
imp 12695 89
* 132 12671
+ 12697 17
* 10749 12698
s 12699
= 10781 12700
imp 12701 89
all 12702
imp 12703 89
imp 12669 12704
all 12705
* 17 10608
+ 12707 1
spec 12694 12708 1567
* 795 1
= 12710 5
imp 12711 89
all 12712
imp 12713 89
s 10858
* 10453 12715
* 117 12715
+ 12717 5
* 9073 12718
s 12719
= 1 12700
* 10749 1
s 12722
* 132 12723
+ 12724 1
* 10749 12725
s 12726
* 10751 12723
= 12727 12728
* 9377 1
s 12730
* 5 12731
+ 12732 1
* 9377 12733
s 12734
* 9377 5
s 12736
* 12737 12731
= 12735 12738
all 12739
spec 488 9073 1567
spec 12740 117 12741
spec 12729 5 12742
refl 12720
law 12744
subst 12721 12720 12716 12743 12745
imp 3481 89
* 10751 12671
= 10781 12748
imp 12749 89
all 12750
imp 12751 89
* 9377 272
s 12753
= 12710 12754
imp 12755 89
all 12756
imp 12757 89
* 12754 5
= 12710 12759
imp 12760 89
all 12761
imp 12762 89
imp 12758 12763
= 10701 17
imp 12765 89
all 12766
imp 12767 89
= 10701 69
imp 12769 89
all 12770
imp 12771 89
imp 12768 12772
all 12773
* 198 589
s 12775
spec 342 12776 1567
spec 12774 10453 12777
spec 12764 12715 12778
= 12685 12754
imp 12780 89
all 12781
imp 12782 89
imp 10778 12783
spec 12784 1 1567
spec 214 132 10341
spec 345 1 1567
spec 344 132 12787
mp 12669 12788 1567
mp 8475 12786 12789
mp 12747 12790 1567
mp 3058 12785 12791
mp 10785 12779 12792
mp 12752 1567 12793
intro 12794
* 9377 117
s 12796
* 12754 12797
= 12685 12798
imp 12799 89
all 12800
imp 12801 89
subst 2191 1 132 1567 2240
* 866 767
s 12804
* 12805 1
= 12806 5
imp 12807 89
all 12808
imp 12809 89
* 12715 10453
= 1 12748
* 10751 1
* 1 10751
= 12813 12814
spec 66 10453 1567
spec 12815 12715 12816
refl 12716
law 12818
subst 12812 12716 12811 12817 12819
* 8298 1
= 12821 12671
imp 12822 89
all 12823
imp 12824 89
= 12806 12797
imp 12826 89
all 12827
imp 12828 89
* 12797 5
= 12806 12830
imp 12831 89
all 12832
imp 12833 89
imp 12829 12834
* 1286 800
s 12836
* 12837 1
= 12838 17
imp 12839 89
all 12840
imp 12841 89
= 12838 69
imp 12843 89
all 12844
imp 12845 89
imp 12842 12846
all 12847
spec 342 8269 1567
spec 12848 12715 12849
spec 12835 10453 12850
* 8269 17
= 12852 12715
spec 12823 17 1567
mp 12853 12854 1567
intro 12855
mp 12825 12851 12856
subst 12810 12811 12716 12820 12857
subst 12802 132 1 12803 12858
mp 12752 1567 12859
intro 12860
mp 12747 12795 12861
intro 12862
dne 12863
subst 12714 12716 12720 12746 12864
intro 12865
gen 12866
mp 12706 12709 12867
intro 12868
mp 12696 1567 12869
intro 12870
gen 12871
mp 12593 1567 12872
intro 12873
dne 12874
mp 12680 1567 12875
intro 12876
gen 12877
mp 12596 12665 12878
intro 12879
dne 12880
mp 12589 1567 12881
intro 12882
gen 12883
mp 12533 12574 12884
intro 12885
dne 12886
intro 12887
intro 12888
gen 12889
mp 12547 12570 12890
mp 12536 12539 12891
intro 12892
intro 12893
gen 12894
gen 12895
mp 520 12529 12896
intro 12897
* 17 3740
+ 12899 5
* 117 12900
s 12901
= 12902 1
* 17 17
* 5 12904
* 1 12905
+ 1369 3417
+ 12906 12907
+ 51 12908
s 426
* 12910 3740
= 1 12911
= 12911 1
+ 51 3417
+ 51 1369
* 12914 12915
+ 51 4483
* 12917 3775
= 12918 1
+ 12906 3417
+ 12915 12920
* 5 11632
+ 12922 4483
+ 3775 12923
= 12924 1
+ 1369 12920
+ 51 12926
+ 3774 12923
+ 51 12928
= 12929 309
+ 12922 1
+ 3774 12931
+ 3774 1
+ 12922 12933
= 12932 12934
+ 3779 8
+ 5 3780
= 12936 12937
all 12938
spec 34 1369 1567
spec 12939 12906 12940
spec 12935 3417 12941
refl 12927
law 12943
subst 12930 12926 12908 12942 12944
+ 3775 1
+ 51 12933
= 12946 12947
+ 3950 1
= 12949 12439
all 12950
spec 23 51 1567
spec 12951 1369 12952
spec 12948 12920 12953
subst 12925 12927 12909 12945 12954
* 51 12915
* 3417 12915
+ 12956 12957
* 51 3775
* 4483 3775
+ 12959 12960
= 12961 1
+ 12915 12957
+ 3775 12960
= 12964 12946
= 12960 1
+ 3417 12906
+ 4483 1
+ 1 4483
= 12968 12969
spec 15 3417 1567
spec 12970 12906 12971
* 3417 1369
+ 11933 12973
* 4483 51
* 4483 3774
+ 12975 12976
= 12977 1
+ 3417 12973
+ 4483 12976
= 12980 12968
= 12976 1
* 1 12904
* 5 12983
* 5 11631
* 17 12985
= 12986 1
* 64 12904
spec 11942 12904 11943
* 59 12904
* 69 11631
* 1 11631
= 12991 12992
= 70 1369
spec 66 5 1567
spec 12994 1 12995
refl 12990
law 12997
subst 12993 59 64 12996 12998
= 1 12991
spec 5099 1 5100
spec 84 12904 13001
subst 13000 12990 12984 13002 12998
subst 12987 12990 12988 12999 13003
subst 12987 12988 12906 12989 13004
* 17 1369
* 5 13006
* 117 3774
* 17 13008
= 13009 70
= 13008 1
* 1369 17
* 3774 1
* 5 331
= 13013 13014
spec 85 17 3442
spec 13015 17 13016
* 70 17
* 153 117
= 13019 1048
= 331 1048
spec 66 17 1567
spec 13021 1 13022
refl 13018
law 13024
subst 13020 70 1369 13023 13025
= 1 13019
spec 11872 1 11873
spec 5098 17 13028
subst 13027 13018 13006 13029 13025
subst 13011 13018 13012 13026 13030
subst 13011 13012 12983 13017 13031
refl 13007
law 13033
subst 13010 13006 12983 13032 13034
* 17 331
= 11960 13036
spec 5099 17 5100
spec 13037 1369 13038
subst 12982 13007 12984 13035 13039
subst 12982 12984 12906 13005 13040
refl 12979
law 13042
subst 12981 12973 12906 13041 13043
+ 1 12976
= 12977 13045
spec 53 3417 1567
refl 12974
law 13048
subst 13046 11933 3417 13047 13049
subst 12978 12979 12967 13044 13050
* 4483 309
+ 12975 11960
= 13052 13053
* 5080 8
+ 5083 11869
= 13055 13056
all 13057
spec 74 3417 1567
spec 13058 51 13059
spec 13054 1369 13060
subst 12966 12974 12967 13051 13061
subst 12966 12967 12920 12972 13062
refl 12963
law 13064
subst 12965 12957 12920 13063 13065
+ 1 12960
= 12961 13067
= 12959 1
* 51 51
* 51 1369
+ 13070 13071
* 51 3774
+ 13070 13073
= 13074 1
+ 51 13071
+ 51 13073
= 13077 309
spec 56 1369 1567
refl 13076
law 13080
subst 13078 13071 1369 13079 13081
+ 1 13073
= 13074 13083
spec 56 51 1567
refl 13072
law 13086
subst 13084 13070 51 13085 13087
subst 13075 13076 12915 13082 13088
* 51 309
+ 13070 55
= 13090 13091
spec 12408 51 12409
spec 13092 1369 13093
subst 13069 13072 12915 13089 13094
refl 12958
law 13096
subst 13068 12956 12915 13095 13097
subst 12962 12963 12921 13066 13098
* 12917 1
+ 55 11960
= 13100 13101
spec 3954 3417 3955
spec 13102 12915 13103
subst 12919 12958 12921 13099 13104
subst 12919 12921 12909 12955 13105
* 12914 479
* 12917 3740
= 13108 13100
= 3740 1
+ 1369 51
+ 1 3774
= 12933 13112
spec 15 1369 1567
spec 13113 51 13114
s 1369
= 1 3778
= 3778 1
+ 1369 0
s 13119
= 3800 198
add0 1369
law 13122
refl 13120
law 13124
subst 13121 13119 1369 13123 13125
addS 1369 0
law 13127
subst 13118 13120 13116 13126 13128
refl 13111
law 13130
subst 13117 13111 13116 13129 13131
= 3740 198
refl 479
law 13134
subst 13133 70 1369 13023 13135
subst 13110 13116 13111 13132 13136
subst 13110 13111 12915 13115 13137
refl 13107
law 13139
subst 13109 479 12915 13138 13140
* 1 3740
= 12911 13142
= 12910 1
+ 3417 51
spec 12970 51 12971
s 3417
+ 4483 51
= 1 13148
= 13148 1
+ 3417 0
s 13151
+ 4483 0
s 13153
= 13154 198
add0 3417
law 13156
refl 13152
law 13158
subst 13155 13151 3417 13157 13159
addS 3417 0
law 13161
subst 13150 13152 13147 13160 13162
refl 13145
law 13164
subst 13149 13145 13147 13163 13165
= 12910 198
spec 13021 5 13022
refl 484
law 13169
subst 13167 69 3417 13168 13170
subst 13144 13147 13145 13166 13171
subst 13144 13145 12914 13146 13172
refl 485
law 13174
subst 13143 484 12914 13173 13175
subst 12913 13107 12916 13141 13176
subst 12913 12916 12909 13106 13177
subst 12912 485 12909 13178 13175
+ 12908 51
+ 3774 4483
+ 12922 13181
+ 13182 51
= 13183 1
+ 51 12907
+ 12906 13185
+ 12922 309
+ 51 12931
= 13187 13188
* 17 11653
+ 13190 8
+ 13190 1
+ 5 13192
= 13191 13193
all 13194
spec 34 12906 1567
spec 13195 51 13196
spec 13189 12907 13197
+ 12907 51
+ 12906 13199
+ 13181 51
+ 12922 13201
= 13202 12931
= 13201 1
+ 1369 12914
+ 3774 309
= 13206 12947
spec 12939 51 12940
spec 13207 3417 13208
+ 1369 13145
+ 3774 13148
= 13211 12933
refl 13210
law 13213
subst 13212 13145 12914 13146 13214
+ 13181 1
+ 3774 12968
= 13216 13217
+ 3779 5
+ 13219 1
= 13220 12936
all 13221
spec 23 1369 1567
spec 13222 3417 13223
spec 13218 51 13224
subst 13204 13210 13205 13215 13225
subst 13204 13205 13185 13209 13226
refl 13200
law 13228
subst 13203 13199 13185 13227 13229
+ 13182 1
+ 12922 13216
= 13231 13232
+ 13190 5
+ 13234 1
= 13235 13191
all 13236
spec 23 12906 1567
spec 13237 12907 13238
spec 13233 51 13239
subst 13184 13200 13186 13230 13240
subst 13184 13186 12909 13198 13241
s 12908
= 1 13183
+ 12908 0
s 13245
+ 13182 0
s 13247
= 13248 198
add0 12908
law 13250
refl 13246
law 13252
subst 13249 13245 12908 13251 13253
addS 12908 0
law 13255
subst 13184 13246 13243 13254 13256
refl 13180
law 13258
subst 13244 13180 13243 13257 13259
= 12902 198
= 12901 1
* 1 3417
+ 13263 5
+ 1 13264
* 17 13265
* 5 4483
+ 13267 17
+ 5 13268
* 117 13269
= 13270 1
* 17 13264
+ 70 13272
* 117 13268
+ 153 13274
= 13275 1
+ 1369 13272
+ 3774 13274
= 13278 12933
= 13274 1
* 17 13263
+ 13281 69
* 117 13267
+ 13283 426
= 13284 1
+ 12906 69
+ 12922 426
= 13287 12931
refl 13286
law 13289
subst 13288 69 3417 13168 13290
+ 1 426
= 13284 13292
= 13283 1
* 17 3417
* 1 13295
* 5 12305
= 13297 59
= 12305 1
* 3417 17
spec 13037 17 13038
* 69 17
= 12311 1048
refl 13302
law 13304
subst 13303 69 3417 13168 13305
= 1 12311
* 117 70
= 1225 13308
spec 11872 5 11873
spec 13309 17 13310
subst 13307 13302 13295 13311 13305
subst 13299 13302 13300 13306 13312
subst 13299 13300 12905 13301 13313
refl 13296
law 13315
subst 13298 13295 12905 13314 13316
* 1369 3417
spec 13015 3417 13016
* 70 3417
* 153 4483
= 13321 11630
refl 13320
law 13323
subst 13322 70 1369 13023 13324
= 1 13321
spec 5098 3417 13028
subst 13326 13320 13281 13327 13324
subst 13294 13320 13318 13325 13328
subst 13294 13318 13296 13319 13329
subst 13294 13296 12906 13317 13330
refl 13282
law 13332
subst 13293 13281 12906 13331 13333
subst 13285 13286 12920 13291 13334
+ 13267 1
* 117 13336
+ 13283 331
= 13337 13338
spec 11842 13263 11843
spec 13339 5 13340
subst 13280 13282 12920 13335 13341
refl 13277
law 13343
subst 13279 13272 12920 13342 13344
+ 1 13274
= 13275 13346
refl 13273
law 13348
subst 13347 70 1369 13023 13349
subst 13276 13277 12926 13345 13350
spec 11842 1 11843
spec 11048 13264 13352
subst 13271 13273 12926 13351 13353
subst 13271 12926 12908 12942 13354
= 12901 331
= 12900 1
+ 13264 1
+ 13268 5
= 13359 1
+ 13263 13
+ 13267 8
+ 5 13336
= 13362 13363
* 17 5080
+ 13365 8
+ 13365 1
+ 5 13367
= 13366 13368
all 13369
spec 34 13263 1567
spec 13370 1 13371
spec 13364 5 13372
+ 13263 8
+ 13267 18
= 13375 13336
refl 13374
law 13377
subst 13376 8 13 11230 13378
+ 13268 1
+ 13267 25
= 13380 13381
+ 13365 5
+ 13383 1
= 13384 13366
all 13385
spec 23 13263 1567
spec 13386 5 13387
spec 13382 1 13388
subst 13360 13374 13361 13379 13389
subst 13360 13361 13265 13373 13390
= 12900 13
= 12899 1
* 5 12915
* 17 3775
= 13395 1
+ 5 13263
spec 10367 13263 10368
* 5 1369
+ 11032 13399
* 17 3774
+ 11035 13401
= 13402 1
+ 5 13399
+ 17 13401
= 13405 25
= 13401 1
* 64 17
spec 11942 17 11943
* 59 17
* 69 117
= 13411 1048
refl 13410
law 13413
subst 13412 59 64 12996 13414
= 1 13411
spec 84 17 13001
subst 13416 13410 13399 13417 13414
subst 13407 13410 13408 13415 13418
subst 13407 13408 13263 13409 13419
refl 13404
law 13421
subst 13406 13399 13263 13420 13422
+ 1 13401
= 13402 13424
refl 13400
law 13426
subst 13425 11032 5 5710 13427
subst 13403 13404 13397 13423 13428
spec 11064 1369 11065
subst 13396 13400 13397 13429 13430
subst 13396 13397 13264 13398 13431
= 12899 70
refl 480
law 13434
subst 13433 479 12915 13138 13435
subst 13393 13394 13264 13432 13436
refl 481
law 13438
subst 13392 480 13264 13437 13439
subst 13357 13358 13265 13391 13440
refl 482
law 13442
subst 13356 481 13265 13441 13443
subst 13262 13266 12908 13355 13444
refl 483
law 13446
subst 13261 482 12908 13445 13447
subst 12903 13243 13180 13260 13448
subst 12903 13180 12909 13242 13449
subst 12903 12909 485 13179 13450
gen 13451
gen 13452
gen 13453
mp 489 12898 13454
intro 13455
* 7651 5
* 8269 1
s 13458
= 13457 13459
imp 13460 89
all 13461
imp 13462 89
imp 13463 89
all 13464
imp 13465 89
= 58 272
imp 13467 89
all 13468
spec 9070 198 1567
spec 313 1 1567
mp 313 13470 13471
= 118 132
imp 13473 89
all 13474
imp 13475 89
imp 712 191
imp 8921 13477
spec 2787 17 2788
spec 13478 117 13479
+ 198 5
= 13481 17
spec 498 5 1567
+ 6 17
= 13484 1
+ 51 13
+ 173 5
= 1 13487
= 13487 1
+ 5956 5
= 13490 1
+ 51 18
= 13492 309
refl 12439
law 13494
subst 13493 8 13 11230 13495
+ 5956 1
+ 51 25
= 13497 13498
spec 12951 5 12952
spec 13499 1 13500
subst 13491 12439 13486 13496 13501
= 13487 13
= 173 1
spec 10367 51 10368
= 1 5983
= 5983 1
= 5990 198
add0 5
law 13509
refl 2960
law 13511
subst 13508 2959 5 13510 13512
addS 5 0
law 13514
subst 13507 2960 6 13513 13515
refl 2954
law 13517
subst 13506 2954 6 13516 13518
subst 13504 2954 3950 13505 13519
refl 7
law 13521
subst 13503 6 3950 13520 13522
subst 13489 12949 13486 13502 13523
subst 13488 7 13486 13524 13522
+ 309 5
spec 12951 1 12952
spec 12950 5 13527
= 13484 42
refl 13481
law 13530
subst 13529 198 309 2980 13531
subst 13485 13526 13486 13528 13532
subst 13485 13486 7 13525 13533
subst 13485 7 17 1567 13534
mp 13482 13483 13535
intro 13536
mp 500 13480 13537
mp 13476 13538 1567
mp 3670 13472 13539
* 9224 5
s 12821
= 13541 13542
imp 13543 89
all 13544
imp 13545 89
imp 13546 89
all 13547
imp 13548 89
* 7651 1
* 7650 7650
* 7650 13551
s 13552
= 13550 13553
imp 13554 89
all 13555
= 309 7650
imp 13557 89
all 13558
imp 13559 89
spec 424 457 1567
= 309 645
imp 13562 89
all 13563
imp 13564 89
imp 322 13565
imp 10555 13566
spec 329 173 1567
spec 13567 272 13568
mp 10551 13569 10586
mp 9117 13570 1567
mp 13560 13561 13571
* 640 767
s 13573
* 13574 5
s 12806
= 13575 13576
imp 13577 89
all 13578
imp 13579 89
imp 13580 89
all 13581
imp 13582 89
* 638 9223
* 3700 13584
+ 13585 5
* 9224 13586
= 13587 13542
imp 13588 89
all 13589
imp 13590 89
* 376 7650
* 1941 13592
+ 13593 1
spec 13581 13594 1567
* 7651 13594
* 8269 13593
s 13597
= 13596 13598
spec 13589 13593 1567
= 13587 1
* 7651 13593
+ 13602 13550
* 9224 13585
+ 13604 13541
= 13605 1
+ 13602 13553
* 9223 9223
* 9223 13608
s 13609
+ 13604 13610
= 13611 1
* 590 13593
s 13613
+ 13602 13614
* 8207 13585
s 13616
+ 13604 13617
= 13618 1
+ 7651 590
* 13620 13593
s 13621
+ 9224 8207
* 13623 13585
s 13624
* 1 13585
s 13626
= 13625 13627
= 1 8298
= 8298 1
+ 376 173
* 13631 589
s 13632
+ 638 376
* 13634 596
s 13635
= 13636 1
+ 7650 590
s 13638
= 1 13623
+ 9224 1
+ 9223 1
s 13642
= 13641 13643
spec 11 7650 1567
spec 13644 590 13645
refl 13620
law 13647
subst 13640 13620 13639 13646 13648
= 13636 198
* 13634 1
+ 648 381
= 13651 13652
+ 640 5
* 13654 1
+ 9821 59
= 13655 13656
all 13657
spec 80 376 1567
spec 13658 173 13659
spec 13653 589 13660
refl 13633
law 13662
subst 13650 13632 13638 13661 13663
subst 13637 13639 13620 13649 13664
s 3432
= 8298 13666
+ 376 17
s 13668
= 1 13634
addS 376 17
law 13671
refl 13631
law 13673
subst 13670 13631 13669 13672 13674
= 640 198
+ 638 117
= 1 13677
refl 13668
law 13679
subst 13678 13668 132 1567 13680
refl 638
law 13682
subst 13676 132 13668 13681 13683
subst 11201 13669 13631 13675 13684
refl 8269
law 13686
subst 13667 638 13631 13685 13687
subst 13630 13633 13620 13665 13688
subst 13629 8269 13620 13689 13687
refl 13622
law 13691
subst 13628 13620 8269 13690 13692
+ 13602 13613
s 13694
+ 13604 13616
s 13696
= 13697 198
= 1 13624
* 13623 1
* 9224 1
* 8207 1
+ 13701 13702
= 13700 13703
+ 13574 5
* 13705 1
* 13574 1
+ 13707 59
= 13706 13708
all 13709
spec 80 7651 1567
spec 13710 590 13711
spec 13704 13593 13712
refl 13621
law 13714
subst 13699 13621 13694 13713 13715
refl 13695
law 13717
subst 13698 13694 13621 13716 13718
addS 13602 13613
law 13720
subst 13619 13695 13622 13719 13721
subst 13619 13622 13598 13693 13722
+ 13604 198
= 13611 13724
= 1 13616
= 13616 1
* 173 1941
* 589 13592
* 13728 13729
* 596 13584
* 1 13731
= 13732 13609
* 376 3700
= 1 13734
= 13734 1
* 173 5
* 376 13737
* 376 17
* 638 13739
= 13740 648
refl 13738
law 13742
subst 13741 13737 589 1567 13743
+ 13267 3774
+ 3417 13745
+ 5 13746
= 1 13740
= 13740 1
+ 5 3417
* 3926 13750
* 3928 11634
= 13752 1
+ 13750 13745
+ 11634 1
+ 17 12968
= 13755 13756
spec 10939 3417 10940
spec 13757 13745 13758
* 51 13750
* 117 13750
+ 13760 13761
* 51 11634
* 132 11634
+ 13763 13764
= 13765 1
+ 13750 13761
+ 11634 13764
= 13768 13755
= 13764 1
+ 3774 13267
spec 3782 13267 3783
* 117 3417
+ 153 13773
* 132 4483
+ 151 13775
= 13776 1
+ 3774 13773
+ 3779 13775
= 13779 3780
= 13775 1
* 5 426
* 17 5070
= 13783 70
refl 13782
law 13785
subst 13784 426 4483 12012 13786
* 3774 17
spec 5095 17 5101
* 153 17
* 151 117
= 13791 1048
refl 13790
law 13793
subst 13792 153 3774 3789 13794
= 1 13791
spec 5110 17 5116
subst 13796 13790 13773 13797 13794
subst 13781 13790 13788 13795 13798
subst 13781 13788 13782 13789 13799
subst 13781 13782 13267 13787 13800
refl 13778
law 13802
subst 13780 13773 13267 13801 13803
+ 1 13775
= 13776 13805
refl 13774
law 13807
subst 13806 153 3774 3789 13808
subst 13777 13778 13771 13804 13809
* 132 25
+ 151 1418
= 13811 13812
* 272 8
+ 3023 1273
= 13814 13815
all 13816
spec 74 117 1567
spec 13817 5 13818
spec 13813 3417 13819
subst 13770 13774 13771 13810 13820
subst 13770 13771 13745 13772 13821
refl 13767
law 13823
subst 13769 13761 13745 13822 13824
+ 1 13764
= 13765 13826
= 13763 1
* 51 3417
+ 238 13829
+ 2928 12384
= 13831 1
+ 5 13829
+ 17 12384
= 13834 25
spec 56 3417 1567
refl 13833
law 13837
subst 13835 13829 3417 13836 13838
+ 1 12384
= 13831 13840
refl 13830
law 13842
subst 13841 238 5 3942 13843
subst 13832 13833 13750 13839 13844
spec 12404 3417 12410
subst 13828 13830 13750 13845 13846
refl 13762
law 13848
subst 13827 13760 13750 13847 13849
subst 13766 13767 13754 13825 13850
spec 3949 13750 3956
subst 13753 13762 13754 13851 13852
subst 13753 13754 13747 13759 13853
* 3926 13737
* 3928 13739
= 13856 3947
= 13739 1
* 5956 5
* 3926 17
= 13860 1
+ 238 69
+ 2928 426
= 13863 1
+ 5 69
+ 17 426
= 13866 25
refl 13865
law 13868
subst 13867 69 3417 13168 13869
= 13863 13292
refl 13862
law 13872
subst 13871 238 5 3942 13873
subst 13864 13865 13750 13870 13874
= 12484 12487
spec 3954 17 3955
spec 13876 5 13877
subst 13861 13862 13750 13875 13878
= 13739 1369
refl 13737
law 13881
subst 13880 173 5956 6001 13882
subst 13858 13859 13750 13879 13883
refl 13855
law 13885
subst 13857 13737 13750 13884 13886
* 1 13739
= 13740 13888
subst 13889 376 3926 3985 13743
subst 13749 13855 13751 13887 13890
subst 13749 13751 13747 13854 13891
subst 13748 13738 13747 13892 13743
* 5956 3923
+ 17 3779
* 3926 13895
= 13896 1
+ 3417 13267
+ 3923 13898
+ 4483 13365
+ 13895 13900
= 13901 1
+ 3774 13898
+ 5 13903
+ 3779 13900
+ 17 13905
= 13906 25
= 13905 1
+ 3417 13771
+ 3779 13365
+ 4483 13910
= 13911 12968
refl 13909
law 13913
subst 13912 13771 13745 13772 13914
+ 3779 12968
+ 4483 3780
= 13916 13917
+ 874 8
+ 874 1
+ 5 13920
= 13919 13921
all 13922
spec 34 3774 1567
spec 13923 3417 13924
spec 13918 13267 13925
subst 13908 13909 13746 13915 13926
refl 13904
law 13928
subst 13907 13903 13746 13927 13929
+ 13895 1
+ 17 3780
= 13931 13932
spec 10939 3774 10940
spec 13933 13898 13934
subst 13902 13904 13747 13930 13935
* 51 3923
* 17 3923
+ 13937 13938
* 51 13895
* 117 13895
+ 13940 13941
= 13942 1
+ 3923 13938
+ 13895 13941
= 13945 13931
= 13941 1
+ 69 13401
* 117 3779
+ 426 13949
= 13950 1
+ 3417 13401
+ 4483 13949
= 13953 12968
= 13949 1
* 3417 117
spec 13037 117 13038
* 426 132
= 13958 3786
refl 13411
law 13960
subst 13959 69 3417 13168 13961
= 1 13958
spec 13309 117 13310
subst 13963 13411 13401 13964 13961
subst 13955 13411 13956 13962 13965
subst 13955 13956 13267 13957 13966
refl 13952
law 13968
subst 13954 13401 13267 13967 13969
+ 1 13949
= 13950 13971
refl 13948
law 13973
subst 13972 69 3417 13168 13974
subst 13951 13952 13898 13970 13975
* 117 25
+ 426 331
= 13977 13978
spec 11842 5 11843
spec 13979 3774 13980
subst 13947 13948 13898 13976 13981
refl 13944
law 13983
subst 13946 13938 13898 13982 13984
+ 1 13941
= 13942 13986
= 13940 1
+ 238 13073
* 51 3779
+ 2928 13990
= 13991 1
+ 5 13073
+ 17 13990
= 13994 25
spec 56 3774 1567
refl 13993
law 13997
subst 13995 13073 3774 13996 13998
+ 1 13990
= 13991 14000
refl 13989
law 14002
subst 14001 238 5 3942 14003
subst 13992 13993 3923 13999 14004
spec 12404 3774 12410
subst 13988 13989 3923 14005 14006
refl 13939
law 14008
subst 13987 13937 3923 14007 14009
subst 13943 13944 13899 13985 14010
spec 13876 3923 13877
subst 13897 13939 13899 14011 14012
subst 13897 13899 13747 13936 14013
* 5956 1941
* 3926 3700
= 14016 12484
refl 14015
law 14018
subst 14017 1941 3923 3989 14019
* 1 3700
= 13734 14021
refl 13728
law 14023
subst 14022 173 5956 6001 14024
subst 13736 14015 13894 14020 14025
subst 13736 13894 13747 14014 14026
subst 13736 13747 13738 13893 14027
subst 13736 13738 7650 13744 14028
subst 13735 13728 7650 14029 14024
* 9223 1
= 14031 13609
= 1 13731
= 13731 1
* 589 376
* 14035 7650
* 596 638
* 14037 9223
* 1 9223
= 14038 14039
spec 3433 376 3434
refl 14036
law 14042
subst 14040 14035 7650 14041 14043
= 1 14038
* 14037 1
* 596 648
= 14046 14047
spec 3461 376 3462
spec 14048 7650 14049
subst 14045 14036 13729 14050 14043
subst 14034 14036 13551 14044 14051
refl 13729
law 14053
subst 14033 13729 13551 14052 14054
refl 13552
law 14056
subst 14032 13551 13729 14055 14057
subst 13733 7650 13728 14030 14058
* 3700 1
* 8207 14060
* 13734 1708
= 14061 14062
* 8253 59
* 645 2111
= 14064 14065
all 14066
* 6585 59
* 1021 70
= 14068 14069
all 14070
all 14071
spec 432 173 1567
spec 14072 589 14073
spec 14067 1941 14074
spec 14063 13592 14075
subst 13727 13730 13552 14059 14076
refl 13613
law 14078
subst 13726 13613 13552 14077 14079
refl 13607
law 14081
subst 13725 13552 13613 14080 14082
subst 13612 13615 13598 13723 14083
+ 13604 1
= 13605 14085
refl 13603
law 14087
subst 14086 13550 13553 1567 14088
subst 13606 13607 13598 14084 14089
+ 13585 1
* 9224 14091
+ 13604 13701
= 14092 14093
* 13574 8
+ 13575 13707
= 14095 14096
all 14097
spec 74 7651 1567
spec 14098 13593 14099
spec 14094 1 14100
subst 13601 13603 13598 14090 14101
mp 13599 13600 14102
intro 14103
mp 13591 13595 14104
intro 14105
mp 13583 1567 14106
intro 14107
gen 14108
mp 13556 13572 14109
intro 14110
dne 14111
mp 13549 1567 14112
intro 14113
gen 14114
mp 13469 13540 14115
intro 14116
dne 14117
mp 13466 1567 14118
intro 14119
gen 14120
mp 455 1567 14121
intro 14122
dne 14123
intro 14124
intro 14125
intro 14126
intro 14127
gen 14128
gen 14129
gen 14130
gen 14131
mp 478 13456 14132
intro 14133
* 5070 69
= 14135 1
* 117 83
* 117 69
* 132 14138
= 14139 1
* 117 11941
* 151 153
= 1 14142
spec 5110 70 5116
refl 428
law 14145
subst 14143 428 14141 14144 14146
= 14139 1418
= 14138 1
* 17 153
= 1 14150
= 14150 1
= 14150 70
refl 11941
law 14154
subst 14153 70 1369 13023 14155
subst 14152 13399 13263 13420 14156
subst 14151 11941 13263 14157 14155
* 17 64
= 13773 1
* 1 69
= 13782 59
refl 14161
law 14163
subst 14162 69 3417 13168 14164
* 1369 5
spec 13015 5 13016
* 70 5
= 13790 1369
refl 14168
law 14170
subst 14169 70 1369 13023 14171
= 1 13790
spec 5098 5 13028
subst 14173 14168 14159 14174 14171
subst 14160 14168 14166 14172 14175
subst 14160 14166 14161 14167 14176
subst 14160 14161 13263 14165 14177
= 14138 331
refl 83
law 14180
subst 14179 59 64 12996 14181
subst 14149 14159 13263 14178 14182
subst 14149 13263 11941 14158 14183
refl 14137
law 14185
subst 14148 83 11941 14184 14186
subst 14140 14141 428 14147 14187
spec 12320 59 12321
subst 14136 14137 428 14188 14189
gen 14190
gen 14191
gen 14192
gen 14193
mp 433 14134 14194
intro 14195
spec 415 1 1567
mp 322 14197 1567
* 173 1
* 17 12904
s 14200
= 14199 14201
imp 14202 89
all 14203
imp 14204 89
s 59
* 6 14206
= 14207 419
spec 14203 14206 1567
s 64
* 198 14210
* 1 1
* 1 14212
s 14213
= 14211 14214
subst 1763 5 198 1567 1765
* 6 5
s 14217
* 7886 14218
= 14219 1
+ 14212 14213
+ 14212 14221
+ 14212 14222
+ 1 14223
+ 1 14224
+ 1 14225
+ 51 14226
+ 51 14227
* 198 198
* 198 14229
s 14230
* 6 6
* 6 14232
s 14233
= 1 14234
= 14234 1
+ 14227 51
+ 417 418
+ 417 14238
+ 417 14239
+ 5 14240
+ 5 14241
+ 5 14242
+ 51 14243
+ 14244 51
= 14245 1
+ 14226 51
+ 51 14247
+ 14243 51
+ 51 14249
= 14250 309
= 14249 1
+ 51 14225
+ 1 14253
spec 12440 14225 12442
+ 14225 51
+ 1 14256
+ 14242 51
+ 5 14258
= 14259 8
= 14258 1
+ 51 14224
+ 1 14262
spec 12440 14224 12442
+ 14224 51
+ 1 14265
+ 14241 51
+ 5 14267
= 14268 8
= 14267 1
+ 51 14223
+ 1 14271
spec 12440 14223 12442
+ 14223 51
+ 1 14274
+ 14240 51
+ 5 14276
= 14277 8
= 14276 1
+ 51 14222
+ 14212 14280
+ 417 309
+ 417 1
+ 51 14283
= 14282 14284
+ 12904 8
+ 12904 1
+ 5 14287
= 14286 14288
all 14289
spec 34 14212 1567
spec 14290 51 14291
spec 14285 14222 14292
+ 14222 51
+ 14212 14294
+ 14239 51
+ 417 14296
= 14297 14283
= 14296 1
+ 51 14221
+ 14212 14300
spec 14285 14221 14292
+ 14221 51
+ 14212 14303
+ 14238 51
+ 417 14305
= 14306 14283
= 14305 1
+ 51 14213
+ 14212 14309
spec 14285 14213 14292
+ 14213 51
+ 14212 14312
+ 418 51
+ 417 14314
= 14315 14283
+ 418 1
+ 1 418
= 14317 14318
spec 15 14213 1567
spec 14319 51 14320
refl 14313
law 14322
subst 14316 14312 14309 14321 14323
+ 14238 1
+ 417 14317
= 14325 14326
+ 12904 5
+ 14328 1
= 14329 14286
all 14330
spec 23 14212 1567
spec 14331 14213 14332
spec 14327 51 14333
subst 14308 14313 14310 14324 14334
subst 14308 14310 14300 14311 14335
refl 14304
law 14337
subst 14307 14303 14300 14336 14338
+ 14239 1
+ 417 14325
= 14340 14341
spec 14331 14221 14332
spec 14342 51 14343
subst 14299 14304 14301 14339 14344
subst 14299 14301 14280 14302 14345
refl 14295
law 14347
subst 14298 14294 14280 14346 14348
+ 14240 1
+ 417 14340
= 14350 14351
spec 14331 14222 14332
spec 14352 51 14353
subst 14279 14295 14281 14349 14354
subst 14279 14281 14271 14293 14355
refl 14275
law 14357
subst 14278 14274 14271 14356 14358
+ 14241 1
+ 5 14350
= 14360 14361
spec 22 14223 10981
spec 14362 51 14363
subst 14270 14275 14272 14359 14364
subst 14270 14272 14262 14273 14365
refl 14266
law 14367
subst 14269 14265 14262 14366 14368
+ 14242 1
+ 5 14360
= 14370 14371
spec 22 14224 10981
spec 14372 51 14373
subst 14261 14266 14263 14369 14374
subst 14261 14263 14253 14264 14375
refl 14257
law 14377
subst 14260 14256 14253 14376 14378
+ 14243 1
+ 5 14370
= 14380 14381
spec 22 14225 10981
spec 14382 51 14383
subst 14252 14257 14254 14379 14384
subst 14252 14254 14227 14255 14385
refl 14248
law 14387
subst 14251 14247 14227 14386 14388
+ 14244 1
+ 51 14380
= 14390 14391
spec 12951 14226 12952
spec 14392 51 14393
subst 14246 14248 14228 14389 14394
s 14227
= 1 14245
+ 14227 0
s 14398
+ 14244 0
s 14400
= 14401 198
add0 14227
law 14403
refl 14399
law 14405
subst 14402 14398 14227 14404 14406
addS 14227 0
law 14408
subst 14246 14399 14396 14407 14409
refl 14237
law 14411
subst 14397 14237 14396 14410 14412
= 14234 198
= 14233 1
+ 1 14212
+ 1 14416
+ 51 14417
* 309 14418
+ 5 417
+ 5 14420
+ 51 14421
* 3950 14422
= 14423 1
+ 1 14222
+ 14418 14425
+ 5 14239
+ 14422 14427
= 14428 1
+ 14417 14425
+ 51 14430
+ 14421 14427
+ 51 14432
= 14433 309
= 14432 1
+ 14416 14425
+ 1 14436
+ 14420 14427
+ 5 14438
= 14439 8
= 14438 1
+ 14212 14425
+ 1 14442
+ 417 14427
+ 5 14444
= 14445 8
+ 417 8
+ 5 14283
= 14447 14448
spec 14290 1 14291
spec 14449 14222 14450
refl 14443
law 14452
subst 14446 14442 14224 14451 14453
+ 14420 1
= 14455 14448
spec 22 14212 10981
spec 14456 14425 14457
subst 14441 14443 14225 14454 14458
refl 14437
law 14460
subst 14440 14436 14225 14459 14461
+ 14421 1
+ 5 14455
= 14463 14464
spec 22 14416 10981
spec 14465 14425 14466
subst 14435 14437 14226 14462 14467
refl 14431
law 14469
subst 14434 14430 14226 14468 14470
+ 14422 1
+ 51 14463
= 14472 14473
spec 12951 14417 12952
spec 14474 14425 14475
subst 14429 14431 14227 14471 14476
* 51 14418
* 1 14418
+ 14478 14479
* 51 14422
* 5 14422
+ 14481 14482
= 14483 1
+ 14418 14479
+ 14422 14482
= 14486 14472
= 14482 1
* 1 14417
+ 52 14489
* 5 14421
+ 11032 14491
= 14492 1
+ 1 14489
+ 5 14491
= 14495 8
= 14491 1
* 1 14416
+ 14212 14498
* 5 14420
+ 417 14500
= 14501 14283
* 5 8
+ 417 59
= 14503 14504
spec 73 1 11085
spec 14505 14212 14506
refl 14499
law 14508
subst 14502 14498 14221 14507 14509
spec 14505 14416 14506
subst 14497 14499 14222 14510 14511
refl 14494
law 14513
subst 14496 14489 14222 14512 14514
+ 1 14491
= 14492 14516
refl 14490
law 14518
subst 14517 52 1 11093 14519
subst 14493 14494 14425 14515 14520
spec 11100 14417 11101
subst 14488 14490 14425 14521 14522
refl 14485
law 14524
subst 14487 14479 14425 14523 14525
+ 1 14482
= 14483 14527
= 14481 1
* 51 14417
+ 13070 14530
* 51 14421
+ 13070 14532
= 14533 1
+ 51 14530
+ 51 14532
= 14536 309
= 14532 1
* 51 14416
+ 55 14539
* 51 14420
+ 238 14541
= 14542 1
+ 1 14539
+ 5 14541
= 14545 8
= 14541 1
* 51 14212
+ 55 14548
* 51 417
+ 238 14550
= 14551 1
+ 1 14548
+ 5 14550
= 14554 8
spec 56 14212 1567
refl 14553
law 14557
subst 14555 14548 14212 14556 14558
+ 1 14550
= 14551 14560
refl 14549
law 14562
subst 14561 55 1 2874 14563
subst 14552 14553 14416 14559 14564
spec 12408 1 12409
spec 12407 14212 14566
subst 14547 14549 14416 14565 14567
refl 14544
law 14569
subst 14546 14539 14416 14568 14570
+ 1 14541
= 14542 14572
refl 14540
law 14574
subst 14573 55 1 2874 14575
subst 14543 14544 14417 14571 14576
spec 12407 14416 14566
subst 14538 14540 14417 14577 14578
refl 14535
law 14580
subst 14537 14530 14417 14579 14581
+ 1 14532
= 14533 14583
refl 14531
law 14585
subst 14584 13070 51 13085 14586
subst 14534 14535 14418 14582 14587
spec 13092 14417 13093
subst 14529 14531 14418 14588 14589
refl 14480
law 14591
subst 14528 14478 14418 14590 14592
subst 14484 14485 14426 14526 14593
spec 3954 1 3955
spec 3953 14418 14595
subst 14424 14480 14426 14594 14596
subst 14424 14426 14227 14477 14597
* 309 14229
* 3950 14232
= 14600 3951
= 14232 1
* 309 309
* 3950 3950
= 14604 1
+ 309 14416
spec 12950 14416 13527
* 1 309
+ 13090 14608
* 51 3950
* 5 3950
+ 14610 14611
= 14612 1
+ 309 14608
+ 3950 14611
= 14615 12949
= 14611 1
+ 52 14212
+ 11032 417
+ 1 417
= 14619 14620
refl 14618
law 14622
subst 14621 52 1 11093 14623
spec 11100 1 11101
subst 14617 14618 14416 14624 14625
refl 14614
law 14627
subst 14616 14608 14416 14626 14628
+ 1 14611
= 14612 14630
= 14610 1
+ 13070 238
= 14633 1
+ 51 55
+ 51 238
= 14636 309
refl 14635
law 14638
subst 14637 55 1 2874 14639
+ 1 238
= 14633 14641
refl 13091
law 14643
subst 14642 13070 51 13085 14644
subst 14634 14635 309 14640 14645
spec 13092 1 13093
subst 14632 13091 309 14646 14647
refl 14609
law 14649
subst 14631 13090 309 14648 14650
subst 14613 14614 14606 14629 14651
spec 3953 309 14595
subst 14605 14609 14606 14652 14653
subst 14605 14606 14418 14607 14654
* 309 198
* 3950 6
= 14657 3951
refl 14656
law 14659
subst 14658 198 309 2980 14660
* 1 6
= 14232 14662
refl 14229
law 14664
subst 14663 198 309 2980 14665
subst 14602 14656 14603 14661 14666
subst 14602 14603 14418 14655 14667
refl 14599
law 14669
subst 14601 14229 14418 14668 14670
* 1 14232
= 14233 14672
refl 14230
law 14674
subst 14673 198 309 2980 14675
subst 14415 14599 14419 14671 14676
subst 14415 14419 14227 14598 14677
refl 14231
law 14679
subst 14414 14230 14227 14678 14680
subst 14236 14396 14237 14413 14681
subst 14236 14237 14228 14395 14682
subst 14235 14231 14228 14683 14680
+ 51 309
+ 51 14416
* 14685 14686
+ 51 3950
+ 51 14420
* 14688 14689
= 14690 1
+ 1 14425
+ 51 14692
+ 14686 14693
+ 5 14427
+ 51 14695
+ 14689 14696
= 14697 1
+ 14416 14693
+ 51 14699
+ 14420 14696
+ 51 14701
= 14702 309
= 14701 1
+ 14212 14693
+ 1 14705
+ 417 14696
+ 5 14707
= 14708 8
= 14707 1
+ 14212 14692
+ 51 14711
+ 417 14695
+ 51 14713
= 14714 309
= 14713 1
spec 14449 14425 14450
subst 14716 14443 14225 14454 14717
refl 14712
law 14719
subst 14715 14711 14225 14718 14720
spec 14285 14692 14292
subst 14710 14712 14253 14721 14722
refl 14706
law 14724
subst 14709 14705 14253 14723 14725
spec 14456 14693 14457
subst 14704 14706 14254 14726 14727
subst 14704 14254 14227 14255 14728
refl 14700
law 14730
subst 14703 14699 14227 14729 14731
+ 14689 1
+ 51 14455
= 14733 14734
spec 12951 14416 12952
spec 14735 14693 14736
subst 14698 14700 14228 14732 14737
* 51 14686
* 309 14686
+ 14739 14740
* 51 14689
* 3950 14689
+ 14742 14743
= 14744 1
+ 14686 14740
+ 14689 14743
= 14747 14733
= 14743 1
+ 1 14221
+ 14686 14750
+ 5 14238
+ 14689 14752
= 14753 1
+ 14416 14750
+ 51 14755
+ 14420 14752
+ 51 14757
= 14758 309
= 14757 1
+ 14212 14750
+ 1 14761
+ 417 14752
+ 5 14763
= 14764 8
spec 14449 14221 14450
refl 14762
law 14767
subst 14765 14761 14425 14766 14768
spec 14456 14750 14457
subst 14760 14762 14692 14769 14770
refl 14756
law 14772
subst 14759 14755 14692 14771 14773
spec 14735 14750 14736
subst 14754 14756 14693 14774 14775
* 1 14686
+ 14739 14777
* 5 14689
+ 14742 14779
= 14780 1
+ 14686 14777
+ 14689 14779
= 14783 14733
= 14779 1
+ 52 14498
+ 11032 14500
= 14787 1
+ 1 14498
+ 5 14500
= 14790 8
refl 14789
law 14792
subst 14791 14498 14221 14507 14793
+ 1 14500
= 14787 14795
refl 14786
law 14797
subst 14796 52 1 11093 14798
subst 14788 14789 14750 14794 14799
spec 11100 14416 11101
subst 14785 14786 14750 14800 14801
refl 14782
law 14803
subst 14784 14777 14750 14802 14804
+ 1 14779
= 14780 14806
= 14742 1
+ 13070 14539
+ 13070 14541
= 14810 1
+ 51 14539
+ 51 14541
= 14813 309
refl 14812
law 14815
subst 14814 14539 14416 14568 14816
= 14810 14572
refl 14809
law 14819
subst 14818 13070 51 13085 14820
subst 14811 14812 14686 14817 14821
spec 13092 14416 13093
subst 14808 14809 14686 14822 14823
refl 14778
law 14825
subst 14807 14739 14686 14824 14826
subst 14781 14782 14751 14805 14827
spec 3953 14686 14595
subst 14749 14778 14751 14828 14829
subst 14749 14751 14693 14776 14830
refl 14746
law 14832
subst 14748 14740 14693 14831 14833
+ 1 14743
= 14744 14835
refl 14741
law 14837
subst 14836 14739 14686 14824 14838
subst 14745 14746 14694 14834 14839
* 14688 1
+ 55 3951
= 14841 14842
spec 3954 309 3955
spec 14843 14686 14844
subst 14691 14741 14694 14840 14845
subst 14691 14694 14228 14738 14846
* 198 1
s 14848
* 14685 14849
* 14688 14218
= 14851 14841
= 14218 1
+ 14416 51
+ 14420 51
= 14855 1
+ 51 14212
+ 1 14857
spec 12440 14212 12442
+ 14212 51
+ 1 14860
+ 417 51
+ 5 14862
= 14863 8
= 14283 14620
spec 15 14212 1567
spec 14865 51 14866
refl 14861
law 14868
subst 14864 14860 14857 14867 14869
spec 14456 51 14457
subst 14856 14861 14858 14870 14871
subst 14856 14858 14686 14859 14872
s 14416
= 1 14855
+ 14416 0
s 14876
+ 14420 0
s 14878
= 14879 198
add0 14416
law 14881
refl 14877
law 14883
subst 14880 14876 14416 14882 14884
addS 14416 0
law 14886
subst 14856 14877 14874 14885 14887
refl 14854
law 14889
subst 14875 14854 14874 14888 14890
= 14218 198
= 14217 1
* 309 1
* 3950 5
= 14895 1
+ 55 14212
+ 238 417
= 14898 14620
refl 14897
law 14900
subst 14899 55 1 2874 14901
spec 3953 1 14595
subst 14896 14897 14416 14902 14903
= 14217 64
refl 14848
law 14906
subst 14905 198 309 2980 14907
subst 14893 14894 14416 14904 14908
refl 14849
law 14910
subst 14892 14848 14416 14909 14911
subst 14853 14874 14854 14891 14912
subst 14853 14854 14686 14873 14913
refl 14850
law 14915
subst 14852 14849 14686 14914 14916
* 1 14218
= 14219 14918
s 198
= 7886 1
+ 309 51
+ 3950 51
= 14923 1
+ 51 2951
+ 51 2954
= 14926 309
refl 14925
law 14928
subst 14927 2951 309 2953 14929
spec 12950 51 13527
subst 14924 14925 14685 14930 14931
s 309
= 1 14923
+ 309 0
s 14935
+ 3950 0
s 14937
= 14938 198
add0 309
law 14940
refl 14936
law 14942
subst 14939 14935 309 14941 14943
addS 309 0
law 14945
subst 14924 14936 14933 14944 14946
refl 14922
law 14948
subst 14934 14922 14933 14947 14949
= 7886 198
refl 14920
law 14952
subst 14951 198 309 2980 14953
subst 14921 14933 14922 14950 14954
subst 14921 14922 14685 14932 14955
* 14920 14849
refl 14957
law 14958
subst 14919 14920 14685 14956 14959
subst 14220 14850 14687 14917 14960
subst 14220 14687 14228 14847 14961
subst 14220 14228 14231 14684 14962
subst 14215 198 5 14216 14963
mp 14208 14209 14964
intro 14965
mp 14205 1567 14966
intro 14967
gen 14968
mp 201 14198 14969
intro 14970
dne 14971
intro 14972
gen 14973
mp 425 14196 14974
intro 14975
spec 203 1 1567
imp 322 1817
spec 194 0 1567
spec 14978 1 14979
mp 322 14980 1567
mp 1816 14981 3067
intro 14982
mp 197 14977 14983
intro 14984
gen 14985
mp 416 14976 14986
intro 14987
imp 403 89
all 14989
= 9617 17
imp 14991 89
all 14992
imp 14993 89
imp 14994 89
imp 693 14995
imp 14996 89
imp 14997 89
all 14998
imp 14999 89
* 198 5
spec 393 15001 1567
spec 15000 17 15002
imp 701 89
all 15004
imp 15005 89
spec 15004 1 1567
imp 9624 701
* 458 1
+ 15009 5
= 15010 589
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 7375 15015
imp 15016 89
imp 15017 7384
all 15018
= 396 596
imp 15020 89
all 15021
imp 15022 89
imp 15023 89
imp 262 15024
imp 15025 89
= 596 264
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
imp 262 15031
imp 15032 89
imp 15026 15033
all 15034
all 15035
spec 407 117 1567
spec 15036 17 15037
spec 15019 5 15038
spec 15008 1 15039
mp 403 15040 1567
mp 271 15007 15041
intro 15042
mp 15006 1567 15043
intro 15044
gen 15045
mp 14990 15003 15046
intro 15047
dne 15048
gen 15049
gen 15050
gen 15051
mp 414 14988 15052
intro 15053
mp 402 1567 9763
intro 15055
dne 15056
mp 262 1567 15057
mp 400 1567 1567
intro 15059
intro 15060
mp 402 1567 15061
intro 15062
dne 15063
spec 541 1 1567
= 1 9776
subst 15066 396 132 1567 9784
subst 3479 396 264 9785 15067
mp 265 15065 15068
intro 15069
mp 543 1567 15070
intro 15071
gen 15072
mp 399 15064 15073
intro 15074
dne 15075
mp 268 15058 15076
intro 15077
intro 15078
gen 15079
gen 15080
gen 15081
gen 15082
mp 408 15054 15083
intro 15084
= 382 173
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
imp 380 15090
imp 15091 89
imp 15092 89
all 15093
imp 15094 89
imp 392 15095
all 15096
+ 14199 5
= 15098 0
imp 15099 89
all 15100
imp 15101 89
imp 15102 89
imp 2754 15103
imp 15104 89
imp 15105 89
all 15106
imp 15107 89
ind 392
+ 58 0
= 15110 0
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
imp 313 15115
imp 15116 89
spec 15106 0 1567
mp 313 1567 13471
* 198 0
+ 15120 0
= 15121 0
spec 15112 0 1567
* 6 0
+ 15124 0
= 15125 1
mul0 198
law 15127
add0 15120
law 15129
subst 15126 15120 0 15128 15130
mp 15122 15123 15131
intro 15132
mp 15114 15119 15133
intro 15134
mp 15117 15118 15135
intro 15136
mp 15108 15109 15137
+ 648 5
= 15139 376
imp 15140 89
all 15141
imp 15142 89
imp 15143 89
imp 12578 15144
imp 15145 89
imp 15146 89
all 15147
imp 15148 89
mp 386 1567 1567
intro 15150
intro 15151
mp 388 1567 15152
intro 15153
dne 15154
+ 9821 5
= 15156 638
imp 15157 89
all 15158
imp 15159 89
imp 15160 89
imp 12669 15161
imp 15162 89
imp 15163 89
all 15164
imp 15165 89
= 6 376
imp 15167 89
= 7589 638
imp 15169 89
all 15170
imp 15171 89
+ 648 173
= 15173 376
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
imp 15172 15178
imp 15179 89
spec 15164 6 1567
imp 13504 89
= 7594 5
imp 15183 89
all 15184
imp 15185 89
imp 15182 15186
imp 2784 15187
spec 215 6 1567
spec 15188 376 15189
mp 8942 15190 1567
mp 15168 15191 1567
mp 15172 1567 15192
+ 381 6
= 15194 173
spec 15175 1 1567
+ 645 173
= 15197 1
s 382
s 9806
= 15200 198
refl 15199
law 15202
subst 15201 382 17 1567 15203
addS 381 5
law 15205
subst 15198 15199 173 15204 15206
mp 15195 15196 15207
intro 15208
mp 15177 15193 15209
intro 15210
mp 15180 15181 15211
intro 15212
mp 15166 1567 15213
intro 15214
+ 648 0
= 15216 376
imp 15217 89
all 15218
imp 15219 89
imp 15220 89
imp 10555 15221
imp 15222 89
spec 15164 0 1567
spec 313 117 1567
mp 10555 1567 15225
* 376 198
+ 15227 0
= 15228 173
spec 15218 198 1567
+ 10246 0
= 15231 1
+ 381 376
= 10088 1
+ 64 1
+ 64 173
= 15235 15236
= 1 638
= 1 173
refl 6
law 15240
subst 15239 6 376 1567 15241
refl 376
law 15243
subst 15238 376 6 15242 15244
+ 58 6
refl 15246
law 15247
subst 15237 6 376 15245 15248
subst 15234 15194 173 15207 15249
mulS 376 1
law 15251
add0 15227
law 15253
subst 15232 15227 15233 15252 15254
subst 15232 15233 173 15250 15255
mp 15229 15230 15256
intro 15257
mp 15220 15226 15258
intro 15259
mp 15223 15224 15260
intro 15261
mp 15166 1567 15262
intro 15263
mp 15168 15215 15264
intro 15265
dne 15266
mp 15166 1567 15267
intro 15268
gen 15269
mp 385 15155 15270
intro 15271
dne 15272
intro 15273
mp 388 1567 9979
intro 15275
dne 15276
mp 380 15274 15277
mp 15149 1567 15278
intro 15279
gen 15280
mp 391 1567 15281
intro 15282
dne 15283
intro 15284
gen 15285
mp 15097 15138 15286
gen 15287
mp 394 15085 15288
intro 15289
= 8 376
imp 15291 89
all 15292
imp 15293 89
imp 15294 361
imp 322 15295
all 15296
imp 15297 365
imp 15298 89
imp 15299 89
imp 322 15300
imp 15301 89
imp 15302 89
all 15303
imp 15304 89
imp 373 15305
all 15306
imp 1550 361
imp 322 15308
all 15309
imp 15310 205
imp 15311 89
imp 15312 89
imp 322 15313
imp 15314 89
imp 15315 89
all 15316
imp 15317 89
ind 373
= 59 173
imp 15320 89
all 15321
imp 15322 89
imp 1550 15323
imp 322 15324
all 15325
imp 107 89
imp 15326 15327
imp 15328 89
imp 15329 89
imp 313 15330
imp 15331 89
spec 15316 198 1567
= 309 0
imp 15334 89
all 15335
imp 15336 89
spec 186 0 1567
imp 113 322
imp 318 15339
all 15340
spec 130 51 1567
spec 15341 1 15342
spec 15340 0 15343
mp 322 15344 1567
mp 1550 15345 1567
mp 15337 15338 15346
intro 15347
dne 15348
intro 15349
intro 15350
gen 15351
mp 15326 1567 15352
mp 107 15353 9599
intro 15354
mp 15329 15119 15355
intro 15356
mp 15332 15333 15357
intro 15358
mp 15318 15319 15359
= 8 638
imp 15361 89
all 15362
imp 15363 89
imp 15364 361
imp 322 15365
all 15366
imp 712 89
imp 15367 15368
imp 15369 89
imp 15370 89
imp 322 15371
imp 15372 89
imp 15373 89
all 15374
imp 15375 89
* 5 173
= 309 15377
imp 15378 89
all 15379
imp 15380 89
* 17 376
= 59 15382
imp 15383 89
all 15384
imp 15385 89
imp 15294 15386
imp 322 15387
all 15388
= 118 15377
imp 15390 89
all 15391
imp 15392 89
imp 15393 89
imp 15389 15394
imp 15395 89
imp 15396 89
imp 15381 15397
imp 15398 89
spec 15374 14662 1567
= 309 173
imp 15401 89
all 15402
imp 15403 89
spec 329 1 1567
spec 328 6 15405
mp 322 15406 1567
spec 313 5 1567
mp 15404 15407 15408
mp 15381 1567 15409
imp 15239 89
= 70 117
imp 15412 89
all 15413
imp 15414 89
= 70 153
imp 15416 89
all 15417
imp 15418 89
imp 15415 15419
spec 342 1 1567
spec 341 5 15421
spec 15420 173 15422
imp 441 493
imp 322 15424
spec 15425 1 1567
mp 322 15426 1567
spec 344 17 12787
spec 214 173 10341
mp 15294 15429 1567
mp 15411 15430 1567
mp 380 15428 15431
mp 357 15427 15432
mp 361 15423 15433
mp 15386 1567 15434
intro 15435
= 64 15377
spec 15384 5 1567
= 1369 15382
subst 2191 1 173 1567 2240
* 1 376
= 381 15441
spec 66 173 1567
spec 15442 5 15443
subst 15439 173 1 15440 15444
mp 15437 15438 15445
intro 15446
mp 15386 1567 15447
intro 15448
mp 15411 15436 15449
intro 15450
dne 15451
intro 15452
intro 15453
gen 15454
mp 15389 1567 15455
= 8 15377
imp 15457 89
all 15458
imp 15459 89
spec 8731 1 8732
spec 10500 14662 15461
mp 126 15462 1567
spec 352 1 1567
spec 351 6 15464
mp 15404 15465 15408
mp 15460 15463 15466
mp 15393 15456 15467
intro 15468
mp 15396 15410 15469
intro 15470
mp 15399 15400 15471
intro 15472
intro 15473
mp 126 1567 1567
intro 15475
intro 15476
mp 366 1567 15477
intro 15478
dne 15479
mp 126 15474 15480
intro 15481
mp 364 1567 1567
intro 15483
intro 15484
mp 366 1567 15485
intro 15486
dne 15487
mp 364 15482 15488
intro 15489
mp 367 1567 1567
intro 15491
intro 15492
mp 369 1567 15493
intro 15494
dne 15495
mp 367 15490 15496
intro 15497
mp 369 1567 8899
intro 15499
dne 15500
mp 322 15498 15501
intro 15502
mp 370 15503 1567
mp 15376 1567 15504
intro 15505
gen 15506
mp 372 1567 15507
intro 15508
dne 15509
intro 15510
gen 15511
mp 15307 15360 15512
gen 15513
mp 375 15290 15514
intro 15515
+ 11035 1
= 15517 69
imp 15518 89
all 15519
imp 15520 89
= 25 11035
imp 15522 89
all 15523
imp 15524 89
= 118 11829
imp 15526 89
all 15527
imp 15528 89
+ 11829 1
= 15530 5
imp 15531 89
all 15532
imp 15533 89
imp 15534 126
imp 15529 15535
spec 10501 11032 10502
spec 15536 59 15537
= 5 11032
spec 10348 11032 10349
= 1 11035
refl 11032
law 15542
subst 15541 11032 5 5710 15543
mp 15539 15540 15544
mp 15525 15538 15545
= 15530 153
imp 15547 89
all 15548
imp 15549 89
imp 322 15550
imp 12600 15551
= 152 2984
imp 15553 89
all 15554
imp 15555 89
imp 113 15556
imp 10547 15557
all 15558
= 2999 153
imp 15560 89
all 15561
imp 15562 89
imp 113 15563
imp 2470 15564
all 15565
all 15566
spec 162 5 1567
spec 15567 5 15568
spec 15559 51 15569
spec 15552 1 15570
mp 8934 15571 8936
mp 322 15572 1567
mp 15521 15546 15573
intro 15574
gen 15575
gen 15576
mp 353 15516 15577
intro 15578
+ 5983 1
= 15580 2954
imp 15581 89
all 15582
imp 15583 89
= 6034 18
imp 15585 89
all 15586
imp 15587 89
imp 15588 1319
all 15589
spec 171 5 1567
spec 15590 1 15591
spec 169 51 15592
= 174 2954
imp 15594 89
all 15595
imp 15596 89
= 15580 173
imp 15598 89
all 15599
imp 15600 89
+ 3961 1
= 15602 376
imp 15603 89
all 15604
imp 15605 89
= 15602 5
imp 15607 89
all 15608
imp 15609 89
imp 2784 15610
imp 15606 15611
+ 3966 1
= 15613 17
imp 15614 89
all 15615
imp 15616 89
= 15613 5
imp 15618 89
all 15619
imp 15620 89
imp 113 15621
imp 15617 15622
all 15623
spec 130 2954 1567
spec 15624 6 15625
spec 15612 2951 15626
= 2954 6
imp 13507 15610
spec 115 2954 1567
spec 15629 6 15630
subst 15239 6 3950 13520 15241
subst 13507 3950 6 15632 13505
mp 15628 15631 15633
mp 15601 15627 15634
= 7 2954
imp 15636 89
all 15637
imp 15638 89
= 742 173
imp 15640 89
all 15641
imp 15642 89
imp 191 2784
imp 15643 15644
spec 6789 198 6790
spec 15645 2951 15646
mp 178 15647 1567
= 198 2951
spec 2946 2951 2947
subst 2955 2951 309 2953 2971
subst 2945 309 2951 15651 2980
mp 15649 15650 15652
mp 15639 15648 15653
mp 15597 15635 15654
mp 15584 15593 15655
intro 15656
gen 15657
gen 15658
mp 346 15579 15659
intro 15660
= 1418 426
imp 15662 89
all 15663
imp 15664 89
* 117 64
= 15666 69
spec 15663 64 1567
* 132 3417
= 15669 1
* 331 5
* 2984 17
= 15672 1369
refl 15671
law 15674
subst 15673 331 17 1567 15675
= 1 15672
spec 5906 5 5907
subst 15677 15671 15666 15678 15675
subst 15670 15671 69 15676 15679
mp 15667 15668 15680
intro 15681
mp 15665 1567 15682
intro 15683
gen 15684
mp 334 1567 15685
intro 15686
dne 15687
intro 15688
gen 15689
gen 15690
gen 15691
mp 343 15661 15692
intro 15693
+ 13070 1
= 15695 69
imp 15696 89
all 15697
imp 15698 89
= 309 13070
imp 15700 89
all 15701
imp 15702 89
= 15695 5
imp 15704 89
all 15705
imp 15706 89
imp 15707 322
imp 15703 15708
spec 15341 13070 15342
spec 15709 59 15710
= 51 13070
imp 1800 322
spec 115 51 1567
spec 15713 13070 15714
= 1 13070
refl 13070
law 15717
subst 15716 13070 51 13085 15718
mp 15712 15715 15719
mp 15703 15711 15720
= 15695 153
imp 15722 89
all 15723
imp 15724 89
imp 322 15725
imp 570 15726
= 10566 2984
imp 15728 89
all 15729
imp 15730 89
imp 113 15731
imp 437 15732
all 15733
spec 10581 5 10582
spec 15734 51 15735
spec 15727 1 15736
mp 318 15737 1567
mp 322 15738 1567
mp 15699 15721 15739
intro 15740
intro 15741
gen 15742
gen 15743
mp 330 15694 15744
intro 15745
imp 102 313
spec 180 0 1567
spec 15747 1 15748
mp 102 15749 2185
gen 15750
mp 314 15746 15751
intro 15752
= 51 245
imp 15754 89
all 15755
imp 15756 89
imp 15757 89
imp 243 15758
imp 15759 89
= 51 264
imp 15761 89
all 15762
imp 15763 89
imp 15764 89
imp 262 15765
imp 15766 89
s 5087
+ 15768 1
= 15769 278
imp 15770 89
all 15771
imp 15772 89
+ 283 5087
= 51 15774
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
imp 15773 15779
imp 15780 89
imp 15767 15781
imp 256 15782
all 15783
all 15784
imp 15760 89
imp 15785 15786
imp 15787 89
imp 15788 89
imp 15760 15789
imp 15790 89
imp 15791 89
all 15792
imp 15793 89
spec 305 51 1567
s 13070
= 237 15796
imp 15797 89
all 15798
imp 15799 89
* 1 15796
+ 15801 51
= 51 15802
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
imp 15800 15807
imp 15808 89
* 173 51
s 15810
= 7 15811
imp 15812 89
all 15813
imp 15814 89
* 1 15811
+ 15816 5
= 51 15817
imp 15818 89
all 15819
imp 15820 89
imp 15821 89
imp 15815 15822
imp 15823 89
+ 3795 1
* 276 51
s 15826
= 15825 15827
imp 15828 89
all 15829
imp 15830 89
* 1 15827
+ 15832 3774
= 51 15833
imp 15834 89
all 15835
imp 15836 89
imp 15837 89
imp 15831 15838
imp 15839 89
imp 15824 15840
imp 256 15841
all 15842
all 15843
imp 15809 89
imp 15844 15845
imp 15846 89
imp 15847 89
imp 15809 15848
imp 15849 89
spec 15792 51 1567
+ 236 0
= 15852 15796
spec 15798 0 1567
= 15852 1
+ 51 51
= 1 15796
= 15796 1
= 1 15856
= 15856 1
+ 51 0
s 15861
= 15862 198
add0 51
law 15864
refl 15862
law 15866
subst 15863 15861 51 15865 15867
addS 51 0
law 15869
subst 15860 15862 236 15868 15870
refl 15856
law 15872
subst 15859 15856 236 15871 15873
= 15796 198
refl 15796
law 15876
subst 15875 13070 51 13085 15877
subst 15858 236 15856 15874 15878
subst 15857 15796 15856 15879 15877
+ 15856 0
add0 15856
law 15882
= 15852 2957
refl 15852
law 15885
subst 15884 236 15856 15874 15886
subst 15855 15881 15856 15883 15887
subst 15855 15856 15796 15880 15888
mp 15853 15854 15889
intro 15890
mp 15800 1567 15891
* 0 15796
+ 15893 51
= 51 15894
spec 15804 0 1567
= 1 15894
= 15894 1
+ 0 51
spec 3 51 1567
= 15894 2951
= 15893 1
* 0 15856
spec 49 15856 1567
= 15893 48
refl 15893
law 15906
subst 15905 15796 15856 15879 15907
subst 15902 15903 0 15904 15908
refl 15894
law 15910
subst 15901 15893 0 15909 15911
subst 15898 15899 51 15900 15912
subst 15897 15894 51 15913 15911
mp 15895 15896 15914
intro 15915
mp 15806 15892 15916
intro 15917
mp 15809 1567 15918
mp 15844 1567 8998
mp 15809 15920 15918
intro 15921
mp 15847 15919 15922
intro 15923
mp 15850 15851 15924
intro 15925
mp 15794 15795 15926
intro 15927
gen 15928
mp 308 15753 15929
intro 15930
imp 122 89
= 226 225
= 225 5055
= 17 117
imp 15934 15935
imp 13476 15936
= 5055 226
= 117 5
imp 15938 15939
imp 1319 15940
all 15941
spec 231 5 1567
spec 15942 17 15943
spec 15937 1 15944
imp 15368 441
spec 211 17 1567
spec 15946 5 15947
mp 15932 15948 1567
mp 452 15945 15949
* 117 6
= 1 15951
refl 225
law 15953
subst 15952 225 226 1567 15954
mp 15933 15950 15955
subst 1763 5 17 15956 1765
mp 37 1567 15957
intro 15958
= 5055 225
imp 15960 6462
imp 137 15961
* 132 198
= 15963 226
= 132 5
imp 15964 15965
imp 8728 15966
all 15967
spec 231 17 1567
spec 15968 5 15969
spec 15962 1 15970
mp 122 15971 1567
mp 227 15972 1567
mp 37 1567 15973
intro 15974
mp 15932 15959 15975
intro 15976
dne 15977
intro 15978
gen 15979
gen 15980
gen 15981
mp 235 15931 15982
intro 15983
= 14662 0
= 132 133
= 1 3971
refl 3969
law 15988
subst 15987 3969 117 3975 15989
subst 15986 0 1 3067 15990
subst 6463 118 17 1567 15991
intro 15992
= 15235 0
= 11666 0
imp 15995 196
spec 223 64 1567
spec 15996 1 15997
+ 3417 5
= 15999 1
= 1 15377
mulS 1 5
law 16002
refl 14662
law 16004
subst 16001 14662 15235 16003 16005
subst 16000 14662 0 1567 16006
mp 15994 15998 16007
mp 196 15993 16008
intro 16009
+ 15951 14662
+ 15951 0
= 16011 16012
+ 1 15377
= 16014 2957
= 15377 0
imp 16015 16016
+ 1 15382
= 16018 13
= 15382 5
imp 16019 16020
all 16021
spec 46 14662 1567
spec 16022 0 16023
spec 16017 15951 16024
* 132 173
+ 16026 15377
= 16027 1
* 118 6
* 6033 173
= 16030 1
* 17 6
* 117 173
= 16033 1
+ 16026 0
= 1 16035
add0 15951
law 16037
refl 16012
law 16039
subst 16036 16012 15951 16038 16040
= 1 16026
refl 15951
law 16043
subst 16042 15951 16032 1567 16044
subst 16034 15951 16012 16041 16045
* 1 173
= 16030 16047
refl 16029
law 16049
subst 16048 118 17 1567 16050
subst 16031 16032 16012 16046 16051
+ 3774 117
+ 64 16053
+ 1 16054
= 1 16030
* 5984 3950
+ 5 132
* 16058 5956
= 16059 1
+ 1 64
+ 16061 16053
+ 13750 1
+ 5 11666
= 16063 16064
spec 22 64 10981
spec 16065 16053 16066
* 1 3950
* 117 3950
+ 16068 16069
* 5 5956
* 132 5956
+ 16071 16072
= 16073 1
+ 16061 16069
+ 13750 16072
= 16076 16063
= 16072 1
+ 117 3774
spec 3963 3774 3964
+ 11829 153
* 132 51
+ 16082 151
= 16083 1
+ 117 153
+ 132 151
= 16086 133
refl 16085
law 16088
subst 16087 153 3774 3789 16089
= 16083 3940
spec 53 117 1567
refl 16081
law 16093
subst 16091 11829 117 16092 16094
subst 16084 16085 16079 16090 16095
* 132 309
+ 16082 1418
= 16097 16098
spec 13817 51 13818
spec 16099 5 16100
subst 16078 16081 16079 16096 16101
subst 16078 16079 16053 16080 16102
refl 16075
law 16104
subst 16077 16069 16053 16103 16105
+ 1 16072
= 16073 16107
= 16071 1
+ 52 64
+ 11032 3417
+ 1 3417
= 16111 16112
refl 16110
law 16114
subst 16113 52 1 11093 16115
spec 11100 5 11101
subst 16109 16110 16061 16116 16117
refl 16070
law 16119
subst 16108 16068 16061 16118 16120
subst 16074 16075 16062 16106 16121
* 16058 1
+ 59 1418
= 16123 16124
spec 79 117 11111
spec 16125 3950 16126
subst 16060 16070 16062 16122 16127
subst 16060 16062 16055 16067 16128
* 5984 6
* 16058 173
= 16131 16123
refl 16130
law 16133
subst 16132 6 3950 13520 16134
spec 3963 1 3964
subst 16048 118 5984 16136 16050
subst 16031 16130 16057 16135 16137
subst 16031 16057 16055 16129 16138
subst 16056 16029 16055 16139 16050
+ 16053 16061
+ 3779 132
+ 16142 13750
= 16143 1
+ 64 117
+ 1 16145
+ 3774 16146
+ 3417 132
+ 5 16148
+ 3779 16149
= 16150 1
+ 3774 16145
+ 1 16152
+ 3779 16148
+ 5 16154
= 16155 8
+ 3779 11666
+ 3417 3780
= 16157 16158
spec 13923 64 13924
spec 16159 117 16160
refl 16153
law 16162
subst 16156 16152 16054 16161 16163
spec 13923 1 13924
spec 12938 16145 16165
subst 16151 16153 16055 16164 16166
+ 117 16061
+ 3774 16168
+ 132 13750
+ 3779 16170
= 16171 3780
= 16170 1
+ 117 64
+ 1 16174
+ 132 3417
+ 5 16176
= 16177 8
spec 3963 64 3964
refl 16175
law 16180
subst 16178 16174 16145 16179 16181
spec 6017 64 11436
subst 16173 16175 16146 16182 16183
refl 16169
law 16185
subst 16172 16168 16146 16184 16186
+ 16142 1
+ 3779 133
= 16188 16189
+ 874 5
+ 16191 1
= 16192 13919
all 16193
spec 23 3774 1567
spec 16194 117 16195
spec 16190 16061 16196
subst 16144 16169 16147 16187 16197
subst 16144 16147 16055 16167 16198
+ 16053 14662
+ 16142 15377
= 16201 16188
= 15377 1
= 15377 59
subst 16204 6 3950 13520 16005
subst 16203 16068 16061 16118 16205
refl 16200
law 16207
subst 16202 14662 16061 16206 16208
= 16027 16014
= 16026 1
= 16026 1418
subst 16212 6 3950 13520 16044
subst 16211 16069 16053 16103 16213
refl 16011
law 16215
subst 16210 15951 16053 16214 16216
subst 16028 16200 16141 16209 16217
subst 16028 16141 16055 16199 16218
subst 16028 16055 16029 16140 16219
subst 16028 16029 16012 16052 16220
mp 16013 16025 16221
mp 15985 16010 16222
mp 6462 1567 16223
intro 16224
gen 16225
mp 121 1567 16226
intro 16227
dne 16228
intro 16229
intro 16230
gen 16231
gen 16232
gen 16233
mp 232 15984 16234
intro 16235
+ 5 198
= 16237 0
= 198 0
imp 16238 16239
imp 222 16240
all 16241
= 2957 0
imp 16243 2805
ind 222
mp 16244 16245 2851
= 9 0
nz 8
law 16248
s 18
= 16250 1
+ 17 6
= 1 16252
addS 5 1
law 16254
refl 16237
law 16256
subst 16253 16237 9 16255 16257
subst 16251 16237 0 1567 16258
mp 16247 16249 16259
intro 16260
dne 16261
intro 16262
intro 16263
gen 16264
mp 16242 16246 16265
gen 16266
mp 224 16236 16267
intro 16268
spec 6789 1 6790
spec 2786 5 16270
spec 7873 1 7874
mp 113 16272 1567
mp 192 16273 1567
mp 191 16271 16274
mp 209 16275 1567
mp 8979 8980 16276
intro 16277
dne 16278
intro 16279
intro 16280
gen 16281
gen 16282
mp 220 16269 16283
intro 16284
mp 197 14977 1567
spec 1447 1 1567
+ 638 5
= 16288 1
= 1 138
refl 140
law 16291
subst 16290 140 17 1567 16292
subst 2181 17 140 16293 2183
= 16288 133
+ 51 5984
+ 117 198
+ 132 6
= 1 16298
= 16298 1
+ 132 3950
= 16301 1
+ 51 6033
= 16303 309
refl 6013
law 16305
subst 16304 118 5984 16136 16306
+ 132 309
+ 51 133
= 16308 16309
spec 11428 51 11429
spec 16310 1 16311
subst 16302 6013 16296 16307 16312
= 16298 133
refl 16297
law 16315
subst 16314 198 309 2980 16316
subst 16300 6012 16296 16313 16317
subst 16299 16297 16296 16318 16316
+ 3926 1
+ 3928 5
= 16321 1
+ 3928 1
= 16323 16309
spec 12951 117 12952
spec 16324 1 16325
subst 16322 6013 16296 16307 16326
= 16288 13
refl 742
law 16329
subst 16328 376 3926 3985 16330
subst 16289 16320 16296 16327 16331
subst 16289 16296 16297 16319 16332
subst 16295 198 5 14216 16333
subst 16289 140 17 16294 16334
mp 2777 16287 16335
intro 16336
mp 1449 1567 16337
intro 16338
gen 16339
mp 201 16286 16340
intro 16341
dne 16342
mp 2780 1567 16343
intro 16344
= 117 118
subst 16346 0 1 3067 5745
subst 7071 25 5 1567 16347
mp 37 1567 16348
intro 16349
dne 16350
mp 2780 1567 16351
intro 16352
mp 197 16345 16353
intro 16354
dne 16355
mp 2780 1567 16356
intro 16357
gen 16358
mp 112 1567 16359
intro 16360
dne 16361
intro 16362
intro 16363
gen 16364
gen 16365
mp 216 16285 16366
intro 16367
imp 191 89
= 8 173
imp 16370 89
all 16371
imp 16372 89
imp 16369 16373
all 16374
imp 211 16375
all 16376
imp 102 89
imp 16378 1550
all 16379
ind 211
mp 102 1567 2185
intro 16382
dne 16383
intro 16384
gen 16385
mp 16380 16381 16386
= 25 376
imp 16388 89
all 16389
imp 16390 89
spec 180 1 1567
spec 179 17 16392
spec 15946 1 1567
= 639 6
imp 16395 89
all 16396
imp 16397 89
imp 712 16398
spec 180 17 1567
spec 16399 1 16400
mp 126 16401 1567
subst 6786 198 5 14216 16402
mp 2780 1567 16403
intro 16404
mp 365 16394 16405
mp 357 16393 16406
subst 15364 198 5 14216 16407
mp 16391 1567 16408
intro 16409
gen 16410
mp 201 16286 16411
intro 16412
dne 16413
mp 16373 1567 16414
intro 16415
spec 102 6 1567
subst 15294 0 1 3067 16417
mp 16373 1567 16418
intro 16419
mp 197 16416 16420
intro 16421
dne 16422
intro 16423
gen 16424
intro 16425
gen 16426
mp 16377 16387 16427
mp 212 16368 16428
intro 16429
imp 16239 89
= 6 198
imp 16432 89
all 16433
imp 16434 89
imp 16431 16435
imp 203 16436
all 16437
imp 2805 89
= 0 198
imp 16440 89
all 16441
imp 16442 89
imp 16439 16443
ind 203
mp 2805 1567 1825
intro 16446
dne 16447
intro 16448
mp 16444 16445 16449
= 198 198
spec 16433 1 1567
refl 198
law 16453
mp 16451 16452 16454
intro 16455
intro 16456
intro 16457
gen 16458
mp 16438 16450 16459
mp 204 16430 16460
intro 16461
mp 191 16271 1567
spec 115 1 1567
spec 114 5 16464
subst 1763 5 1 1567 1765
mp 2191 16465 16466
mp 209 16463 16467
mp 8979 8980 16468
intro 16469
intro 16470
gen 16471
gen 16472
mp 195 16462 16473
intro 16474
nz 1
law 16476
= 16237 2959
+ 1 6
= 16479 2957
= 6 0
imp 16480 16481
+ 1 173
= 16483 13
= 173 5
imp 16484 16485
all 16486
spec 46 198 1567
spec 16487 0 16488
spec 16482 5 16489
= 16252 1
= 1 5739
refl 2959
law 16493
subst 16492 2959 5 13510 16494
subst 13489 5 2959 16495 1567
+ 17 3950
= 16497 1
+ 17 309
= 16499 13498
spec 11272 51 11273
spec 16500 1 16501
subst 16498 12439 13486 13496 16502
= 16252 25
subst 16504 198 309 2980 16257
subst 16491 12438 13486 16503 16505
subst 16491 13486 7 13525 16506
subst 16491 7 2959 16496 16507
mp 16478 16490 16508
mp 16239 16477 16509
mp 89 1567 16510
intro 16511
gen 16512
mp 184 1567 16513
intro 16514
dne 16515
intro 16516
gen 16517
mp 187 16475 16518
intro 16519
spec 15641 1 1567
+ 376 5
= 16522 198
= 1 140
refl 25
law 16525
subst 16524 25 5 1567 16526
subst 1763 5 25 16527 1765
= 16522 1
+ 51 42
s 25
s 140
= 1 16532
= 16532 1
+ 42 51
+ 5 117
+ 16536 51
= 16537 1
+ 1 5956
spec 12440 17 12442
+ 1 5983
+ 5 3961
= 16542 8
refl 16541
law 16544
subst 16543 5983 5956 5987 16545
+ 16536 1
= 16547 11270
spec 22 17 10981
spec 16548 51 16549
subst 16538 16541 16539 16546 16550
subst 16538 16539 16530 16540 16551
s 42
= 1 16537
+ 42 0
s 16555
+ 16536 0
s 16557
= 16558 198
add0 42
law 16560
refl 16556
law 16562
subst 16559 16555 42 16561 16563
addS 42 0
law 16565
subst 16538 16556 16553 16564 16566
refl 16535
law 16568
subst 16554 16535 16553 16567 16569
= 16532 198
spec 5985 1 5986
refl 16531
law 16573
subst 16571 25 42 16572 16574
subst 16534 16553 16535 16570 16575
subst 16534 16535 16530 16552 16576
subst 16533 16531 16530 16577 16574
+ 3926 5
= 16579 1
+ 51 140
= 16581 309
refl 13498
law 16583
subst 16582 25 42 16572 16584
= 16320 6013
spec 12951 17 12952
spec 16586 1 16587
subst 16580 13498 16530 16585 16588
= 16522 13
refl 174
law 16591
subst 16590 173 5956 6001 16592
subst 16529 13497 16530 16589 16593
subst 16529 16530 16531 16578 16594
subst 16523 25 5 16528 16595
mp 175 16521 16596
intro 16597
mp 15643 1567 16598
intro 16599
gen 16600
mp 112 1567 16601
intro 16602
dne 16603
intro 16604
gen 16605
gen 16606
mp 181 16520 16607
intro 16608
spec 135 1 1567
+ 118 5
= 16611 18
= 6034 118
= 6033 117
imp 16613 16614
= 8423 8
= 8422 5
imp 16616 16617
all 16618
spec 40 118 1567
spec 16619 17 16620
spec 16615 5 16621
+ 6033 17
= 16623 1
+ 1 16536
+ 138 5
= 1 16626
= 16626 1
+ 5951 5
= 16629 1
+ 5 5984
spec 32 117 11288
+ 17 6033
= 16633 25
refl 11270
law 16635
subst 16634 118 5984 16136 16636
+ 5951 1
+ 17 133
= 16638 16639
spec 10939 117 10940
spec 16640 1 16641
subst 16630 11270 16631 16637 16642
subst 16630 16631 16625 16632 16643
= 16626 13
spec 3963 5 3964
refl 164
law 16647
subst 16645 140 16536 16646 16648
subst 16628 16547 16625 16644 16649
subst 16627 164 16625 16650 16648
+ 5984 5
+ 16058 17
= 16653 1
+ 1 140
+ 5 138
= 16656 8
refl 16655
law 16658
subst 16657 140 16536 16646 16659
+ 16058 1
= 16661 6016
spec 22 117 10981
spec 16662 5 16663
subst 16654 16655 16625 16660 16664
= 16623 42
refl 16611
law 16667
subst 16666 118 5984 16136 16668
subst 16624 16652 16625 16665 16669
subst 16624 16625 164 16651 16670
subst 16624 164 18 1567 16671
mp 16612 16622 16672
mp 119 16610 16673
intro 16674
mp 137 1567 16675
intro 16676
gen 16677
mp 167 1567 16678
intro 16679
dne 16680
intro 16681
gen 16682
gen 16683
gen 16684
mp 172 16609 16685
intro 16686
= 3867 151
imp 16688 89
all 16689
imp 16690 89
= 3879 1128
imp 16692 89
all 16693
imp 16694 89
+ 3774 1418
+ 1128 16696
= 16697 151
spec 16693 16696 1567
+ 3779 64
+ 3726 16700
= 16701 1048
= 1 10827
refl 552
law 16704
subst 16703 552 132 1567 16705
subst 2140 132 552 16706 2142
* 10827 5
+ 3779 16708
+ 3726 16709
* 10827 1
= 16710 16711
= 1 6033
refl 118
law 16714
subst 16713 118 17 1567 16715
subst 2181 17 118 16716 2183
= 16710 1
+ 3774 874
+ 5075 16719
+ 64 16720
* 552 118
* 10827 6033
= 1 16723
= 16723 1
+ 5 272
* 16726 5984
+ 17 589
* 16728 16058
= 16729 1
+ 64 3774
+ 5075 874
+ 16731 16732
+ 3417 3779
+ 927 7318
+ 16734 16735
= 16736 1
+ 3774 16732
+ 64 16738
+ 3779 16735
+ 3417 16740
= 16741 11666
+ 3779 10909
+ 927 3780
= 16743 16744
spec 13923 5075 13924
spec 16745 874 16746
refl 16739
law 16748
subst 16742 16738 16720 16747 16749
+ 16734 1
= 16751 16158
spec 11776 3774 11777
spec 16752 16732 16753
subst 16737 16739 16721 16750 16754
* 5 5984
* 272 5984
+ 16756 16757
* 17 16058
* 589 16058
+ 16759 16760
= 16761 1
+ 16731 16757
+ 16734 16760
= 16764 16751
= 16760 1
+ 1273 1128
+ 3031 3726
= 16768 1
+ 5075 1128
+ 927 3726
= 16771 10909
spec 11497 117 11498
refl 16770
law 16774
subst 16772 1128 874 16773 16775
+ 1 3726
= 16768 16777
refl 16767
law 16779
subst 16778 1273 5075 11499 16780
subst 16769 16770 16732 16776 16781
* 589 8
+ 3031 1629
= 16783 16784
* 596 8
+ 3446 1708
= 16786 16787
all 16788
spec 74 272 1567
spec 16789 1 16790
spec 16785 117 16791
subst 16766 16767 16732 16782 16792
refl 16763
law 16794
subst 16765 16757 16732 16793 16795
+ 1 16760
= 16761 16797
= 16759 1
+ 59 3774
+ 69 3779
= 16801 3781
refl 16800
law 16803
subst 16802 59 64 12996 16804
spec 11049 1 11050
spec 72 117 16806
subst 16799 16800 16731 16805 16807
refl 16758
law 16809
subst 16798 16756 16731 16808 16810
subst 16762 16763 16733 16796 16811
* 16728 1
+ 70 1629
= 16813 16814
* 140 1
+ 331 59
= 16816 16817
all 16818
spec 80 5 1567
spec 16819 272 16820
spec 16815 5984 16821
subst 16730 16758 16733 16812 16822
subst 16730 16733 16721 16755 16823
* 16726 118
* 16728 6033
= 16826 16813
refl 16825
law 16828
subst 16827 118 5984 16136 16829
* 1 6033
= 16723 16831
spec 11141 5 11142
refl 16722
law 16834
subst 16832 552 16726 16833 16835
subst 16725 16825 16727 16830 16836
subst 16725 16727 16721 16824 16837
subst 16724 16722 16721 16838 16835
+ 5075 3774
+ 64 16840
+ 874 16841
+ 927 3779
+ 3417 16843
+ 7318 16844
= 16845 1
+ 874 16840
+ 64 16847
+ 7318 16843
+ 3417 16849
= 16850 11666
= 16849 1
+ 874 3774
+ 5075 16853
+ 7318 3779
+ 927 16855
= 16856 10909
+ 7318 1
+ 1 7318
= 16858 16859
spec 15 874 1567
spec 16860 3774 16861
refl 16854
law 16863
subst 16857 16853 16719 16862 16864
+ 7318 10909
+ 927 16858
= 16866 16867
+ 7345 8
+ 7345 1
+ 5 16870
= 16869 16871
all 16872
spec 34 874 1567
spec 16873 5075 16874
spec 16868 3774 16875
subst 16852 16854 16720 16865 16876
refl 16848
law 16878
subst 16851 16847 16720 16877 16879
+ 7318 11666
+ 3417 16858
= 16881 16882
spec 16873 64 16874
spec 16883 16840 16884
subst 16846 16848 16721 16880 16885
* 552 1
+ 3774 16887
+ 874 16888
+ 7318 16709
= 16890 16858
= 16709 1
+ 64 5075
+ 3774 16893
+ 3417 927
+ 3779 16895
= 16896 1
+ 3774 5075
+ 64 16898
+ 3779 927
+ 3417 16900
= 16901 11666
spec 3782 5075 3783
refl 16899
law 16904
subst 16902 16898 16840 16903 16905
spec 16159 5075 16160
subst 16897 16899 16841 16906 16907
= 16709 3780
= 16708 1
* 16726 1
* 16728 5
= 16912 1
+ 59 1273
+ 69 3031
= 16915 1
+ 64 1273
+ 3417 3031
= 16918 11666
refl 16917
law 16920
subst 16919 1273 5075 11499 16921
= 16915 11503
refl 16914
law 16924
subst 16923 59 64 12996 16925
subst 16916 16917 16893 16922 16926
spec 16815 1 16821
subst 16913 16914 16893 16927 16928
= 16708 64
refl 16887
law 16931
subst 16930 552 16726 16833 16932
subst 16910 16911 16893 16929 16933
refl 16888
law 16935
subst 16909 16887 16893 16934 16936
subst 16892 16894 16841 16908 16937
refl 16889
law 16939
subst 16891 16888 16841 16938 16940
+ 1 16709
= 16710 16942
+ 1128 16888
refl 16944
law 16945
subst 16943 1128 874 16773 16946
subst 16718 16889 16842 16941 16947
subst 16718 16842 16721 16886 16948
subst 16718 16721 16722 16839 16949
subst 16712 118 17 16717 16950
subst 16702 552 132 16707 16951
mp 16698 16699 16952
intro 16953
mp 16695 1567 16954
intro 16955
gen 16956
mp 121 1567 16957
intro 16958
dne 16959
mp 16691 1567 16960
intro 16961
gen 16962
mp 136 1567 16963
intro 16964
dne 16965
intro 16966
intro 16967
gen 16968
gen 16969
gen 16970
gen 16971
mp 163 16687 16972
intro 16973
+ 5948 1
= 16975 138
imp 16976 89
all 16977
imp 16978 89
+ 1131 1
= 16980 5948
imp 16981 89
all 16982
imp 16983 89
+ 5948 8
= 16985 138
spec 16982 8 1567
+ 1131 18
= 16988 5984
+ 10827 1
= 16988 16990
= 16988 1
+ 5 6008
+ 1 16993
+ 552 118
+ 10827 6033
= 1 16996
= 16996 1
+ 16726 5984
+ 16728 16058
= 17000 1
+ 1 6008
+ 5 17002
spec 32 6008 11288
+ 272 5984
+ 5 17005
+ 589 16058
+ 17 17007
= 17008 25
= 17007 1
+ 1 5948
+ 5 1131
= 17012 8
spec 11141 117 11142
refl 17011
law 17015
subst 17013 5948 6008 17014 17016
+ 596 8
+ 5 1662
= 17018 17019
all 17020
spec 34 272 1567
spec 17021 1 17022
spec 5975 117 17023
subst 17010 17011 17002 17017 17024
refl 17006
law 17026
subst 17009 17005 17002 17025 17027
+ 16728 1
+ 17 1583
= 17029 17030
spec 10939 272 10940
spec 17031 5984 17032
subst 17001 17006 17003 17028 17033
subst 17001 17003 16994 17004 17034
+ 16726 118
+ 16728 6033
= 17037 17029
refl 17036
law 17039
subst 17038 118 5984 16136 17040
+ 1 6033
= 16996 17042
refl 16995
law 17044
subst 17043 552 16726 16833 17045
subst 16998 17036 16999 17041 17046
subst 16998 16999 16994 17035 17047
subst 16997 16995 16994 17048 17045
+ 6008 13
+ 132 589
+ 17051 10990
= 17052 1
+ 1 16726
+ 117 17054
+ 5 16728
+ 132 17056
= 17057 1
+ 117 16726
+ 1 17059
+ 132 16728
+ 5 17061
= 17062 8
+ 132 25
= 17064 16639
spec 11428 5 11429
spec 17065 272 17066
refl 17060
law 17068
subst 17063 17059 16993 17067 17069
spec 6017 16726 11436
subst 17058 17060 16994 17070 17071
+ 272 13
+ 117 17073
+ 589 10990
+ 132 17075
= 17076 133
= 17075 1
+ 1 552
+ 5 10827
= 17080 8
refl 17079
law 17082
subst 17081 552 16726 16833 17083
spec 5975 5 17023
subst 17078 17079 17054 17084 17085
refl 17074
law 17087
subst 17077 17073 17054 17086 17088
+ 17051 1
+ 132 1583
= 17090 17091
+ 552 1
= 17093 11425
all 17094
spec 23 117 1567
spec 17095 272 17096
spec 17092 13 17097
subst 17053 17074 17055 17089 17098
subst 17053 17055 16994 17072 17099
+ 6008 8
+ 17051 18
= 17102 17090
refl 17101
law 17104
subst 17103 8 13 11230 17105
+ 1 18
= 16988 17107
refl 16985
law 17109
subst 17108 5948 6008 17014 17110
subst 16992 17101 17050 17106 17111
subst 16992 17050 16994 17100 17112
subst 16992 16994 16995 17049 17113
subst 16991 118 17 16717 17114
subst 16989 552 132 16707 17115
mp 16986 16987 17116
intro 17117
mp 16984 1567 17118
intro 17119
gen 17120
mp 121 1567 17121
intro 17122
dne 17123
mp 16979 1567 17124
intro 17125
gen 17126
mp 136 1567 17127
intro 17128
dne 17129
intro 17130
intro 17131
gen 17132
gen 17133
gen 17134
gen 17135
mp 150 16974 17136
intro 17137
= 6015 17
spec 2468 8 1567
+ 272 18
= 17141 1
= 17141 13
= 1 8422
subst 17144 6033 117 1567 8548
subst 3481 117 6033 17145 3483
+ 1 16058
+ 8422 5
= 1 17148
= 17148 1
+ 8735 5
= 17151 1
+ 5 3962
spec 32 132 11288
+ 17 552
= 17155 25
spec 5964 1 5965
refl 6016
law 17158
subst 17156 133 3962 17157 17159
+ 8735 1
+ 17 1334
= 17161 17162
spec 10939 132 10940
spec 17163 1 17164
subst 17152 6016 17153 17160 17165
subst 17152 17153 17147 17154 17166
= 17148 13
spec 5964 5 5965
refl 6034
law 17170
subst 17168 6033 16058 17169 17171
subst 17150 16661 17147 17167 17172
subst 17149 6034 17147 17173 17171
+ 132 13
+ 272 10990
= 17176 1
+ 5 8422
= 17178 8
refl 17042
law 17180
subst 17179 6033 16058 17169 17181
spec 5976 1 5977
spec 11427 5 17183
subst 17177 17042 17147 17182 17184
= 17141 1334
refl 6015
law 17187
subst 17186 8 13 11230 17188
subst 17142 17175 17147 17185 17189
subst 17142 17147 6034 17174 17190
subst 17143 6033 117 17146 17191
subst 17142 118 17 16717 17192
mp 17139 17140 17193
intro 17194
mp 2470 1567 17195
intro 17196
gen 17197
mp 121 1567 17198
intro 17199
dne 17200
mp 1319 1567 17201
intro 17202
gen 17203
mp 121 1567 17204
intro 17205
dne 17206
intro 17207
intro 17208
gen 17209
gen 17210
gen 17211
mp 131 17138 17212
intro 17213
= 2959 1
spec 111 0 1567
= 5739 1
subst 17217 5 1 1567 13510
mp 17215 17216 17218
intro 17219
intro 17220
gen 17221
gen 17222
mp 116 17214 17223
intro 17224
= 2951 198
spec 105 51 1567
= 1 6
subst 17228 198 309 2980 16454
subst 2956 309 198 17229 2953
mp 17226 17227 17230
intro 17231
gen 17232
mp 108 17225 17233
intro 17234
spec 100 1 1567
spec 3 1 1567
mp 3 17236 17237
intro 17238
gen 17239
mp 103 17235 17240
intro 17241
= 2957 1
spec 95 0 1567
mp 17243 17244 2963
intro 17245
gen 17246
mp 98 17242 17247
intro 17248
spec 90 1 1567
mp 56 17250 2874
intro 17251
gen 17252
mp 93 17249 17253
intro 17254
* 69 198
* 17 226
= 17256 17257
imp 84 17258
all 17259
* 59 0
* 5 1767
= 17261 17262
ind 84
* 69 0
= 17265 1
* 17 0
= 17267 70
= 1 1515
refl 1767
law 17270
subst 17269 1767 0 1773 17271
refl 1515
law 17273
subst 17268 0 1767 17272 17274
= 1 17267
mul0 5
law 17277
subst 17276 1515 0 17278 17274
subst 1816 1515 17262 17275 17279
mul0 59
law 17281
subst 17266 0 17262 17280 17282
mp 17263 17264 17283
* 426 6
= 17285 1
+ 82 69
* 426 5
+ 17288 426
= 17289 1
+ 83 69
+ 14138 426
= 17292 1
+ 59 5
* 17 17294
+ 69 17
* 117 17296
= 17297 331
= 1 16032
mulS 5 1
law 17300
refl 226
law 17302
subst 17299 226 17294 17301 17303
refl 17295
law 17305
subst 17298 17294 226 17304 17306
= 1 17297
+ 69 1
* 117 17309
+ 14138 331
= 17310 17311
spec 11842 59 11843
spec 17312 5 17313
subst 17308 17295 17291 17314 17306
subst 17293 17295 17257 17307 17315
= 17289 13292
refl 17287
law 17318
subst 17317 82 83 1567 17319
subst 17290 17291 17257 17316 17320
mulS 69 1
law 17322
subst 17286 17287 17257 17321 17323
intro 17324
gen 17325
mp 17260 17284 17326
gen 17327
gen 17328
mp 87 17255 17329
intro 17330
+ 117 17
* 17332 5
= 17333 1
* 1 18
* 5 17332
= 17336 1
+ 1369 64
+ 3774 3417
= 17339 1
+ 70 64
+ 153 3417
+ 153 1
= 17342 17343
spec 66 1 1567
spec 65 5 17345
refl 17341
law 17347
subst 17344 64 59 17346 17348
= 17339 16112
spec 65 17 17345
refl 17338
law 17352
subst 17350 1369 70 17351 17353
subst 17340 17341 77 17349 17354
* 5 118
+ 3774 59
= 17356 17357
spec 73 17 11085
spec 17358 5 17359
subst 17337 17338 77 17355 17360
* 17332 1
* 1 17332
= 17362 17363
spec 66 18 1567
spec 17364 1 17365
subst 17334 17335 77 17361 17366
gen 17367
gen 17368
gen 17369
mp 81 17331 17370
intro 17371
* 17 16237
+ 69 225
= 17373 17374
imp 72 17375
all 17376
* 5 2957
+ 59 1515
= 17378 17379
ind 72
* 17 2959
= 17382 1
= 69 1
+ 59 0
+ 69 0
= 17386 17309
refl 17385
law 17388
subst 17387 0 1515 17279 17389
= 1 17386
add0 59
law 17392
subst 17391 17385 59 17393 17389
subst 17384 17385 17379 17390 17394
= 17382 70
refl 17378
law 17397
subst 17396 2957 1 2963 17398
subst 17383 59 17379 17395 17399
mp 17380 17381 17400
* 117 16252
= 17402 1
* 17 9
* 117 16250
= 17405 1
+ 68 17
* 117 18
+ 17408 117
= 17409 1
+ 71 17
+ 426 153
+ 17412 117
= 17413 1
+ 70 17
+ 69 17415
+ 153 117
+ 426 17417
+ 426 1
= 17418 17419
mulS 17 1
law 17421
subst 15952 225 17415 17422 15954
refl 17416
law 17424
subst 17420 17415 225 17423 17425
+ 17412 1
+ 426 17343
= 17427 17428
+ 5070 5
+ 17430 1
+ 5070 8
= 17431 17432
all 17433
spec 23 69 1567
spec 17434 70 17435
spec 17429 17 17436
subst 17414 17416 17374 17426 17437
= 17409 5984
refl 17407
law 17440
subst 17439 68 71 1567 17441
subst 17410 17411 17374 17438 17442
mulS 17 8
law 17444
subst 17406 17407 17374 17443 17445
= 17402 331
refl 17373
law 17448
subst 17447 16237 9 16255 17449
subst 17403 17404 17374 17446 17450
intro 17451
gen 17452
mp 17377 17401 17453
gen 17454
gen 17455
mp 75 17372 17456
intro 17457
= 226 15001
imp 65 17459
all 17460
= 1767 48
ind 65
= 1515 1
subst 2413 48 0 2411 2415
subst 17464 0 48 17465 1773
mp 17462 17463 17466
= 16032 1
= 17296 1
+ 64 5
* 6 17
= 1 17471
spec 62 1 1567
spec 61 5 17473
refl 15001
law 17475
subst 17472 15001 17470 17474 17476
= 17296 42
refl 17294
law 17479
subst 17478 59 64 1567 17480
subst 17469 17470 15001 17477 17481
subst 17468 17294 15001 17482 17301
intro 17483
gen 17484
mp 17461 17467 17485
gen 17486
mp 67 17458 17487
intro 17488
* 6 198
+ 226 198
= 17490 17491
imp 61 17492
all 17493
+ 1767 0
= 15120 17495
ind 61
= 15124 1
+ 1515 0
= 1 17499
add0 1767
law 17501
refl 17495
law 17503
subst 17500 17495 1767 17502 17504
subst 1816 1767 17495 17505 17272
subst 17498 0 17495 17506 15128
mp 17496 17497 17507
* 173 6
= 17509 1
+ 13737 173
= 17511 1
+ 60 6
+ 69 5
+ 17514 173
= 17515 1
+ 60 5
s 17517
+ 17514 17
s 17519
= 17520 1
+ 17294 1
s 17522
+ 17296 5
s 17524
= 17525 1
+ 17294 198
+ 17296 6
= 17528 16479
refl 17527
law 17530
subst 17529 17294 226 17304 17531
= 1 17528
addS 17294 1
law 17534
subst 17533 17527 17523 17535 17531
subst 17526 17527 17491 17532 17536
= 17520 198
+ 17514 1
+ 17309 5
= 17539 17540
+ 522 1
+ 17419 5
= 17542 17543
all 17544
spec 29 59 1567
spec 17545 1 17546
spec 17541 5 17547
refl 17518
law 17549
subst 17538 17517 17522 17548 17550
subst 17521 17523 17491 17537 17551
addS 60 5
law 17553
subst 17516 17518 17491 17552 17554
= 17511 16483
subst 17556 58 60 1567 15248
subst 17512 17513 17491 17555 17557
mulS 6 1
law 17559
subst 17510 15246 17491 17558 17560
intro 17561
gen 17562
mp 17494 17508 17563
gen 17564
mp 63 17489 17565
intro 17566
* 51 198
= 17568 198
imp 56 17569
all 17570
* 51 0
= 17572 0
ind 56
mul0 51
law 17575
mp 17573 17574 17576
* 51 6
= 17578 1
+ 55 51
+ 238 51
= 17581 1
+ 55 0
s 17583
+ 238 0
s 17585
= 17586 1
subst 2973 55 1 1567 2975
= 17586 198
add0 55
law 17590
refl 17584
law 17592
subst 17589 17583 55 17591 17593
subst 17587 2941 198 17588 17594
addS 55 0
law 17596
subst 17582 17584 198 17595 17597
mulS 51 1
law 17599
subst 17579 17580 198 17598 17600
intro 17601
gen 17602
mp 17571 17577 17603
mp 57 17567 17604
intro 17605
= 11032 1
+ 1767 1
+ 1515 5
= 17609 1
= 17609 13
refl 17608
law 17612
subst 17611 1767 0 1773 17613
subst 17610 2 1 17237 17614
mulS 1 0
law 17616
subst 17607 17608 1 17615 17617
gen 17618
mp 54 17606 17619
intro 17620
* 0 198
= 17622 0
imp 49 17623
all 17624
* 0 0
= 17626 0
ind 49
mul0 0
law 17629
mp 17627 17628 17630
* 0 6
= 17632 1
+ 48 0
+ 2412 0
= 17635 1
add0 48
law 17637
subst 17636 48 0 1567 17638
mulS 0 1
law 17640
subst 17633 17634 0 17639 17641
intro 17642
gen 17643
mp 17625 17631 17644
mp 50 17621 17645
intro 17646
= 118 25
imp 17648 6462
= 133 8
imp 17650 15965
all 17651
spec 40 17 1567
spec 17652 5 17653
spec 17649 1 17654
= 140 1
= 16536 1
spec 14 5 2952
subst 17657 13 8 17658 1567
subst 17656 42 8 17659 16572
mp 36 17655 17660
intro 17661
gen 17662
gen 17663
gen 17664
mp 47 17647 17665
intro 17666
+ 17 198
= 17668 16237
imp 17669 37
imp 38 17670
all 17671
= 2959 2957
imp 17673 109
ind 38
subst 17217 2957 1 2963 1567
subst 2380 2959 1 17676 16495
intro 17677
mp 17674 17675 17678
= 16531 9
inj 25 8
law 17681
+ 117 6
= 17683 1
subst 17684 16237 9 16255 1567
= 1 17683
addS 17 1
law 17687
refl 17668
law 17689
subst 17686 17668 16531 17688 17690
subst 16534 17668 9 17685 17691
mp 17680 17682 17692
mp 36 1567 17693
intro 17694
intro 17695
gen 17696
mp 17672 17679 17697
gen 17698
gen 17699
mp 41 17667 17700
intro 17701
+ 117 18
= 17703 1
+ 17332 5
= 17705 1
+ 10990 1
+ 17 117
+ 17708 1
= 17709 11693
spec 10939 17 10940
spec 17710 1 17711
= 17705 13
spec 5985 5 5986
refl 19
law 17715
subst 17713 18 10990 17714 17716
subst 17706 17707 31 17712 17717
= 1 17705
+ 17332 1
= 17720 11692
spec 6036 5 6037
spec 17721 1 17722
subst 17719 19 20 17723 17716
subst 17704 19 31 17718 17724
gen 17725
gen 17726
gen 17727
mp 35 17702 17728
intro 17729
+ 17 13
+ 140 17
= 1 17732
spec 6036 1 6037
spec 10938 5 17734
refl 26
law 17736
subst 17733 26 17731 17735 17737
= 17703 118
refl 20
law 17740
subst 17739 8 13 11230 17741
subst 17704 17731 26 17738 17742
subst 17706 20 26 17743 17723
gen 17744
gen 17745
gen 17746
mp 30 17730 17747
intro 17748
+ 18 198
+ 17 16237
= 17750 17751
imp 21 17752
all 17753
+ 8 0
+ 5 2957
= 17755 17756
ind 21
+ 18 0
= 17759 1
= 18 25
= 1 2959
refl 2957
law 17763
subst 17762 2957 1 2963 17764
refl 8
law 17766
subst 17761 1 2957 17765 17767
add0 8
law 17769
subst 17760 8 17756 17768 17770
mp 17757 17758 17771
+ 17332 6
= 17773 1
s 19
s 17705
= 17776 1
s 20
s 17703
= 17779 1
+ 17 9
+ 117 16250
= 17782 118
refl 17781
law 17784
subst 17783 9 16237 16258 17785
= 1 17782
addS 17 8
law 17788
subst 17787 17781 17778 17789 17785
subst 17780 17781 17751 17786 17790
= 17776 198
refl 17775
law 17793
subst 17792 19 20 1567 17794
subst 17777 17778 17751 17791 17795
addS 18 1
law 17797
subst 17774 17775 17751 17796 17798
intro 17799
gen 17800
mp 17754 17772 17801
gen 17802
gen 17803
mp 24 17749 17804
intro 17805
= 16237 13481
imp 14 17807
all 17808
= 2957 2
ind 14
+ 0 5
= 1 17812
refl 2
law 17814
subst 17813 2 1 17237 17815
subst 17215 1 2 17816 2963
mp 17810 17811 17817
s 13
= 1 13484
spec 11 1 1567
spec 10 5 17821
subst 17820 13481 17819 17822 13531
= 16250 198
refl 9
law 17825
subst 17824 8 13 1567 17826
subst 16251 17819 13481 17823 17827
subst 16491 9 13481 17828 16255
intro 17829
gen 17830
mp 17809 17818 17831
gen 17832
mp 16 17806 17833
intro 17834
+ 6 198
s 16237
= 17836 17837
imp 10 17838
all 17839
+ 198 0
= 17841 2958
ind 10
+ 6 0
= 17844 1
subst 16432 1 2957 17765 16454
add0 198
law 17847
subst 17845 198 2958 17846 17848
mp 17842 17843 17849
+ 173 6
= 17851 1
s 7
s 13487
= 17854 1
s 9
s 16250
= 17857 198
refl 17856
law 17859
subst 17858 9 16237 16258 17860
= 17854 198
refl 17853
law 17863
subst 17862 7 9 1567 17864
subst 17855 17856 17837 17861 17865
addS 6 1
law 17867
subst 17852 17853 17837 17866 17868
intro 17869
gen 17870
mp 17840 17850 17871
gen 17872
mp 12 17835 17873
intro 17874
+ 0 198
= 17876 198
imp 3 17877
all 17878
+ 0 0
= 17880 0
ind 3
add0 0
law 17883
mp 17881 17882 17884
+ 0 6
= 17886 1
s 2
s 17812
= 17889 198
refl 17888
law 17891
subst 17890 2 1 1567 17892
addS 0 1
law 17894
subst 17887 17888 198 17893 17895
intro 17896
gen 17897
mp 17879 17885 17898
mp 4 17875 17899"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 2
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
    (link Peanis.Theory.pa target part10.rest 2 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False))) → (((n2 = 0) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n2) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False))))) → (((((n2 = 0) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n2) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False)))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n2)))) → (((n2 = 0) → False) → (∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n2 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (∃ n4 : Nat, ((n1 + n4) = n3)))))) ∧ ((((n2 = 0) → False) → (∀ n3 : Nat, ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n2 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (∃ n4 : Nat, ((n1 + n4) = n3))))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n2)))))))))) :=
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
