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
+ 13 3
= 27 1
imp 28 7
all 29
imp 30 7
= 11 0
imp 31 32
= 13 0
imp 34 32
* 1 11
s 36
= 4 37
imp 38 7
all 39
imp 40 7
* 3 37
+ 42 1
= 5 43
imp 44 7
all 45
imp 46 7
imp 47 7
imp 41 48
imp 49 7
s 5
+ 51 3
v n7
= 52 53
imp 54 7
all 55
imp 56 7
s 11
+ 58 3
* 51 13
s 60
= 59 61
imp 62 7
all 63
imp 64 7
v n4
* 3 61
+ 67 11
= 66 68
imp 69 7
all 70
imp 71 7
imp 72 7
imp 65 73
imp 74 7
v n8
* 11 76
s 77
+ 78 3
s 51
* 80 13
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
s 13
+ 100 3
v n5
s 102
* 103 11
s 104
= 101 105
imp 106 7
all 107
imp 108 7
* 3 105
+ 110 13
= 5 111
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
* 3 11
= 131 66
imp 132 7
imp 130 133
imp 134 7
imp 135 7
all 136
imp 137 7
= 4 13
imp 139 7
all 140
imp 141 7
imp 34 7
* 13 3
= 144 11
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
imp 26 163
imp 26 7
= 3 0
imp 165 166
imp 167 7
imp 164 168
imp 169 7
imp 170 166
all 171
= 4 11
imp 173 7
all 174
imp 175 7
= 12 5
imp 177 7
all 178
imp 179 7
= 3 11
imp 19 181
imp 180 182
all 183
imp 184 7
imp 176 185
imp 186 7
imp 187 7
imp 188 7
imp 180 7
imp 190 7
imp 191 32
imp 189 192
imp 172 193
imp 193 172
imp 195 7
imp 194 196
imp 197 7
all 198
all 199"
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
imp 173 108
all 231
all 232
s 51
+ 234 1
* 51 5
s 236
= 235 237
imp 238 89
all 239
imp 240 89
* 1 237
+ 242 51
= 17 243
imp 244 89
all 245
imp 246 89
imp 247 89
imp 241 248
imp 249 89
= 169 0
imp 251 89
all 252
imp 253 89
* 168 112
s 255
= 7 256
imp 257 89
all 258
imp 259 89
* 1 256
+ 261 5
= 127 262
imp 263 89
all 264
imp 265 89
imp 266 89
imp 260 267
imp 268 89
v n5
* 5 270
s 271
+ 272 1
s 168
* 274 112
s 275
= 273 276
imp 277 89
all 278
imp 279 89
* 1 276
+ 281 271
= 127 282
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
imp 269 289
imp 254 290
all 291
all 292
imp 250 89
imp 293 294
imp 295 89
imp 296 89
imp 250 297
imp 298 89
imp 299 89
all 300
imp 301 89
imp 302 89
all 303
imp 304 89
all 305
s 127
+ 307 1
= 308 112
imp 309 89
all 310
imp 311 89
+ 51 1
= 313 17
imp 314 89
all 315
imp 316 89
s 146
+ 318 1
= 319 148
imp 320 89
all 321
imp 322 89
imp 108 323
imp 317 324
imp 312 325
all 326
all 327
all 328
all 329
= 7 17
imp 331 89
all 332
imp 333 89
imp 200 334
all 335
all 336
= 313 6
imp 338 89
all 339
imp 340 89
all 341
= 313 5
imp 343 89
all 344
imp 345 89
= 313 69
imp 347 89
all 348
imp 349 89
imp 346 350
imp 317 351
all 352
all 353
* 112 1
= 355 17
imp 356 89
all 357
imp 358 89
= 355 69
imp 360 89
all 361
imp 362 89
imp 359 363
all 364
all 365
all 366
= 25 69
imp 368 89
all 369
imp 370 89
imp 346 371
all 372
all 373
= 8 112
imp 375 89
all 376
imp 377 89
= 59 17
imp 379 89
all 380
imp 381 89
imp 378 382
imp 346 383
all 384
imp 121 89
imp 385 386
imp 387 89
imp 388 89
imp 346 389
imp 390 89
imp 391 89
all 392
imp 393 89
all 394
all 395
s 112
= 7 397
imp 398 89
all 399
imp 400 89
* 397 1
+ 402 5
= 403 17
imp 404 89
all 405
imp 406 89
imp 407 89
imp 401 408
imp 409 89
imp 410 89
all 411
imp 412 89
all 413
all 414
* 256 1
+ 416 5
= 417 127
imp 418 89
all 419
imp 420 89
imp 421 89
imp 260 422
imp 423 89
imp 424 269
all 425
all 426
all 427
all 428
imp 269 89
all 430
imp 431 89
all 432
all 433
all 434
imp 346 197
all 436
* 5 5
* 5 438
s 439
= 58 440
imp 441 89
all 442
imp 443 89
imp 346 444
all 445
* 112 17
* 447 59
* 148 70
= 448 449
all 450
all 451
all 452
all 453
= 313 127
imp 455 89
all 456
imp 457 89
= 8 127
imp 459 89
all 460
imp 461 89
= 59 270
imp 463 89
all 464
imp 465 89
imp 462 466
imp 346 467
all 468
= 25 112
imp 470 89
all 471
imp 472 89
* 168 270
s 474
* 475 5
* 397 270
s 477
* 478 1
s 479
= 476 480
imp 481 89
all 482
imp 483 89
imp 484 89
all 485
imp 486 89
imp 334 487
imp 473 488
imp 469 489
imp 458 490
all 491
all 492
all 493
all 494
s 70
* 5 496
+ 497 1
* 17 498
s 499
s 69
* 501 496
= 500 502
all 503
all 504
all 505
= 59 112
imp 507 89
all 508
imp 509 89
imp 204 510
imp 346 511
all 512
= 7 112
imp 514 89
all 515
imp 516 89
* 6 127
s 518
* 519 1
* 397 127
s 521
* 522 17
s 523
= 520 524
imp 525 89
all 526
imp 527 89
imp 517 528
all 529
imp 530 89
all 531
imp 532 89
imp 513 533
imp 317 534
all 535
all 536
s 402
+ 447 5
* 538 539
+ 17 540
* 1 539
+ 542 17
* 543 397
+ 544 5
= 541 545
all 546
all 547
all 548
all 549
= 169 522
imp 551 89
all 552
imp 553 89
* 1 522
+ 555 17
= 270 556
imp 557 89
all 558
imp 559 89
imp 560 89
imp 554 561
imp 562 89
* 522 1
= 564 5
imp 565 89
all 566
imp 567 89
+ 270 5
= 569 556
imp 570 89
all 571
imp 572 89
imp 573 89
imp 554 574
imp 575 89
imp 568 576
imp 563 577
all 578
all 579
all 580
all 581
all 582
= 313 112
imp 584 89
all 585
imp 586 89
= 59 127
imp 588 89
all 589
imp 590 89
imp 378 591
imp 346 592
all 593
= 5 556
imp 595 89
all 596
imp 597 89
imp 598 89
imp 554 599
imp 600 89
= 169 270
imp 602 89
all 603
imp 604 89
v n6
* 168 606
s 607
= 7 608
imp 609 89
all 610
imp 611 89
v n7
* 1 608
+ 614 5
= 613 615
imp 616 89
all 617
imp 618 89
imp 619 89
imp 612 620
imp 621 89
= 112 615
imp 623 89
all 624
imp 625 89
imp 626 89
imp 612 627
imp 628 89
imp 622 629
imp 605 630
all 631
all 632
imp 633 89
imp 601 634
imp 635 89
imp 636 89
all 637
imp 638 89
imp 378 639
imp 594 640
imp 587 641
all 642
all 643
all 644
all 645
imp 269 462
all 647
all 648
all 649
all 650
s 270
= 308 652
imp 653 89
all 654
imp 655 89
* 307 5
+ 657 112
= 658 270
* 307 1
+ 660 17
= 661 270
imp 662 204
imp 659 663
imp 656 664
all 665
all 666
all 667
all 668
all 669
all 670
= 169 397
imp 672 89
all 673
imp 674 89
+ 402 17
= 676 127
imp 677 89
all 678
imp 679 89
imp 680 89
imp 675 681
imp 682 89
= 403 127
imp 684 89
all 685
imp 686 89
imp 687 89
imp 401 688
imp 689 89
imp 690 104
imp 683 691
all 692
all 693
all 694
all 695
imp 269 424
all 697
all 698
all 699
all 700
= 7 522
imp 702 89
all 703
imp 704 89
+ 555 5
= 270 706
imp 707 89
all 708
imp 709 89
imp 710 89
imp 705 711
imp 712 89
imp 713 104
imp 563 714
all 715
all 716
all 717
all 718
all 719
= 128 5
imp 721 89
all 722
imp 723 89
* 168 127
s 725
= 7 726
imp 727 89
all 728
imp 729 89
* 1 726
+ 731 5
= 112 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 730 737
imp 738 89
imp 622 739
imp 605 740
all 741
all 742
imp 743 89
all 744
imp 745 89
imp 724 746
imp 385 747
imp 346 748
all 749
all 750
all 751
all 752
+ 397 1
s 657
= 754 755
imp 756 89
all 757
imp 758 89
* 1 755
+ 760 112
= 17 761
imp 762 89
all 763
imp 764 89
imp 765 89
imp 759 766
imp 767 89
= 169 606
imp 769 89
all 770
imp 771 89
* 168 613
s 773
= 7 774
imp 775 89
all 776
imp 777 89
v n8
* 1 774
+ 780 5
= 779 781
imp 782 89
all 783
imp 784 89
imp 785 89
imp 778 786
imp 787 89
imp 788 269
imp 772 789
all 790
all 791
imp 792 89
imp 768 793
imp 794 89
imp 795 89
all 796
imp 797 89
imp 798 89
all 799
imp 800 89
all 801
all 802
all 803
all 804
* 168 779
s 806
= 7 807
imp 808 89
all 809
imp 810 89
v n9
* 1 807
+ 813 5
= 812 814
imp 815 89
all 816
imp 817 89
imp 818 89
imp 811 819
imp 820 89
imp 821 622
imp 605 822
all 823
all 824
= 169 112
imp 826 89
all 827
imp 828 89
= 270 732
imp 830 89
all 831
imp 832 89
imp 833 89
imp 730 834
imp 835 89
imp 836 622
imp 829 837
imp 825 838
all 839
all 840
all 841
all 842
all 843
all 844
all 845
* 5 613
s 847
+ 848 1
= 849 276
imp 850 89
all 851
imp 852 89
+ 281 847
= 127 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 853 859
imp 860 89
imp 269 861
imp 772 862
all 863
all 864
imp 768 89
imp 865 866
imp 867 89
imp 868 89
imp 250 869
imp 870 89
imp 871 89
all 872
imp 873 89
imp 874 89
all 875
imp 876 89
s 606
= 169 878
imp 879 89
all 880
imp 881 89
imp 882 862
all 883
all 884
* 112 270
s 886
+ 887 1
s 307
* 889 5
s 890
= 888 891
imp 892 89
all 893
imp 894 89
* 1 891
+ 896 886
= 17 897
imp 898 89
all 899
imp 900 89
imp 901 89
imp 895 902
imp 903 89
imp 904 89
imp 885 905
imp 906 89
imp 907 89
imp 250 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 877 916
all 917
all 918
all 919
= 128 51
imp 921 89
all 922
imp 923 89
= 5 0
imp 924 925
= 17 0
imp 927 925
= 169 613
imp 929 89
all 930
imp 931 89
* 5 812
s 933
+ 934 1
= 935 276
imp 936 89
all 937
imp 938 89
+ 281 933
= 127 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 939 945
imp 946 89
imp 269 947
imp 932 948
all 949
all 950
* 652 5
s 952
= 754 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 112
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 951 967
imp 968 89
imp 969 89
imp 250 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
= 64 112
imp 979 89
imp 978 980
imp 981 89
imp 982 89
all 983
imp 984 89
= 235 127
imp 986 89
all 987
imp 988 89
imp 927 89
* 127 1
= 991 5
imp 992 89
all 993
imp 994 89
imp 995 89
imp 990 996
imp 989 997
imp 998 89
imp 985 999
imp 1000 89
imp 1001 89
imp 928 1002
imp 1003 89
imp 1004 89
imp 926 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
all 1013
all 1014
= 235 17
imp 1016 89
all 1017
imp 1018 89
= 1 51
imp 1020 89
= 1 17
imp 1021 1022
imp 510 1023
all 1024
imp 1025 89
imp 1019 1026
imp 1027 89
= 113 51
imp 1029 89
all 1030
imp 1031 89
imp 1032 925
= 112 0
imp 1034 925
* 5 779
s 1036
+ 1037 1
= 1038 276
imp 1039 89
all 1040
imp 1041 89
+ 281 1036
= 127 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1042 1048
imp 1049 89
imp 269 1050
imp 932 1051
all 1052
all 1053
imp 1054 967
imp 1055 89
imp 1056 89
imp 250 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
= 64 127
imp 1066 89
imp 1065 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
= 235 112
imp 1073 89
all 1074
imp 1075 89
imp 1034 89
= 355 5
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1077 1082
imp 1076 1083
imp 1084 89
imp 1072 1085
imp 1086 89
imp 1087 89
imp 1035 1088
imp 1089 89
imp 1090 89
imp 1033 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1028 1096
imp 1028 89
imp 1098 191
imp 1099 89
imp 1097 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
all 1105
all 1106
imp 877 89
all 1108
imp 1109 89
all 1110
all 1111
= 70 5
imp 1113 89
all 1114
imp 1115 89
imp 1116 1081
imp 359 1117
all 1118
all 1119
all 1120
* 5 606
s 1122
+ 1123 1
= 1124 276
imp 1125 89
all 1126
imp 1127 89
+ 281 1122
= 127 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1128 1134
imp 1135 89
imp 269 1136
imp 254 1137
all 1138
all 1139
= 754 237
imp 1141 89
all 1142
imp 1143 89
+ 242 112
= 17 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
imp 1144 1150
imp 1151 89
imp 1152 89
imp 1140 1153
imp 1154 89
imp 1155 89
imp 250 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1164 1020
all 1165
all 1166
= 754 891
imp 1168 89
all 1169
imp 1170 89
+ 896 112
= 17 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1171 1177
imp 1178 89
imp 1179 89
imp 885 1180
imp 1181 89
imp 1182 89
imp 250 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
* 1 112
= 5 1192
imp 1193 89
imp 1065 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 1191 1199
all 1200
all 1201
all 1202
= 308 953
imp 1204 89
all 1205
imp 1206 89
+ 958 127
= 17 1208
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
imp 1207 1213
imp 1214 89
imp 1215 89
imp 1054 1216
imp 1217 89
imp 1218 89
imp 250 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1065 104
imp 1227 1228
all 1229
all 1230
all 1231
all 1232
imp 772 948
all 1234
all 1235
imp 1236 866
imp 1237 89
imp 1238 89
imp 250 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
+ 779 606
= 169 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 948
all 1253
all 1254
* 270 112
s 1256
+ 1257 1
+ 606 127
s 1259
* 1260 5
s 1261
= 1258 1262
imp 1263 89
all 1264
imp 1265 89
* 1 1262
+ 1267 1256
= 17 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1266 1273
imp 1274 89
imp 1275 89
imp 1255 1276
imp 1277 89
imp 1278 89
imp 250 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1247 1287
all 1288
all 1289
imp 877 1290
all 1291
all 1292
all 1293
= 169 779
imp 1295 89
all 1296
imp 1297 89
imp 1298 948
all 1299
all 1300
* 878 5
s 1302
= 308 1303
imp 1304 89
all 1305
imp 1306 89
* 1 1303
+ 1308 127
= 17 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 1307 1314
imp 1315 89
imp 1316 89
imp 1301 1317
imp 1318 89
imp 1319 89
imp 250 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 978 1116
imp 1328 1329
imp 132 1330
all 1331
all 1332
all 1333
all 1334
all 1335
* 447 1
= 1337 148
imp 1338 89
all 1339
imp 1340 89
imp 1341 1116
imp 990 1342
all 1343
all 1344
all 1345
= 235 270
imp 1347 89
all 1348
imp 1349 89
v n10
* 5 1351
s 1352
+ 1353 1
= 1354 276
imp 1355 89
all 1356
imp 1357 89
+ 281 1352
= 127 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 269 1366
imp 932 1367
all 1368
all 1369
imp 1370 967
imp 1371 89
imp 1372 89
imp 250 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 979
all 1382
* 270 1
= 1384 5
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
= 169 812
imp 1390 89
all 1391
imp 1392 89
imp 1393 1367
all 1394
all 1395
s 613
* 1397 5
s 1398
= 754 1399
imp 1400 89
all 1401
imp 1402 89
* 1 1399
+ 1404 112
= 17 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
imp 1403 1410
imp 1411 89
imp 1412 89
imp 1396 1413
imp 1414 89
imp 1415 89
imp 250 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1424 591
all 1425
= 128 17
imp 1427 89
all 1428
imp 1429 89
imp 1426 1430
imp 1430 1426
imp 1432 89
imp 1431 1433
imp 1434 89
imp 1389 1435
imp 1383 1436
imp 990 1437
imp 1350 1438
all 1439
all 1440
all 1441
all 1442
all 1443
+ 270 1
= 1445 51
imp 1446 89
all 1447
imp 1448 89
imp 1449 927
imp 1034 927
imp 1298 1367
all 1452
all 1453
= 754 1303
imp 1455 89
all 1456
imp 1457 89
+ 1308 112
= 17 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1458 1464
imp 1465 89
imp 1466 89
imp 1454 1467
imp 1468 89
imp 1469 89
imp 250 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
* 1 17
= 1479 127
imp 1480 89
imp 1478 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
= 1384 17
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
imp 1077 1491
imp 1350 1492
imp 1493 89
imp 1486 1494
imp 1495 89
imp 1496 89
imp 1451 1497
imp 1498 89
imp 1499 89
imp 1450 1500
imp 1501 89
imp 978 979
imp 1502 1503
all 1504
all 1505
all 1506
all 1507
all 1508
all 1503
imp 1007 1510
all 1511
all 1512
all 1513
all 1514
imp 1007 998
all 1516
all 1517
all 1518
all 1519
imp 1065 382
all 1521
imp 1449 925
imp 1381 980
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 990 1389
imp 1350 1529
imp 1530 89
imp 1528 1531
imp 1532 89
imp 1533 89
imp 928 1534
imp 1535 89
imp 1536 89
imp 1523 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 121
all 1543
imp 1522 1544
imp 1544 1522
imp 1546 89
imp 1545 1547
imp 1548 89
imp 192 1549
imp 1076 1550
all 1551
all 1552
all 1553
imp 978 591
all 1555
imp 1007 1556
all 1557
all 1558
all 1559
all 1560
= 0 0
imp 1562 925
= 64 0
imp 1564 89
imp 1065 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1562 89
imp 1571 1082
imp 1076 1572
imp 1573 89
imp 1570 1574
imp 1575 89
imp 1576 89
imp 1563 1577
imp 1578 89
imp 1579 89
imp 1033 1580
imp 1581 89
imp 1582 925
all 1583
all 1584
all 1585
imp 1007 926
all 1587
all 1588
all 1589
all 1590
+ 606 1
= 1592 51
imp 1593 89
all 1594
imp 1595 89
imp 1596 1034
= 127 0
imp 1598 1034
v n11
* 5 1600
s 1601
+ 1602 1
= 1603 276
imp 1604 89
all 1605
imp 1606 89
+ 281 1601
= 127 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1607 1613
imp 1614 89
imp 269 1615
imp 1393 1616
all 1617
all 1618
imp 1619 1413
imp 1620 89
imp 1621 89
imp 250 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
= 1192 270
imp 1631 89
imp 1630 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
= 235 606
imp 1638 89
all 1639
imp 1640 89
imp 1598 89
* 606 1
= 1643 112
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
imp 1642 1648
imp 1641 1649
imp 1650 89
imp 1637 1651
imp 1652 89
imp 1653 89
imp 1599 1654
imp 1655 89
imp 1656 89
imp 1597 1657
imp 1658 89
imp 1596 925
imp 1598 925
imp 932 1616
all 1662
all 1663
imp 1664 967
imp 1665 89
imp 1666 89
imp 250 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
= 64 270
imp 1676 89
imp 1675 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
= 1643 5
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
imp 1642 1687
imp 1641 1688
imp 1689 89
imp 1682 1690
imp 1691 89
imp 1692 89
imp 1661 1693
imp 1694 89
imp 1695 89
imp 1660 1696
imp 1697 89
= 112 5
imp 1698 1699
imp 1659 1700
all 1701
all 1702
all 1703
all 1704
all 1705
all 1706
imp 1478 1067
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1077 1389
imp 1350 1713
imp 1714 89
imp 1712 1715
imp 1716 89
imp 1717 89
imp 1451 1718
imp 1719 89
imp 1720 89
imp 1450 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1381 1067
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 1715
imp 1732 89
imp 1733 89
imp 1035 1734
imp 1735 89
imp 1736 89
imp 1523 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 104
imp 1726 1743
all 1744
all 1745
all 1746
all 1747
= 1 112
imp 1021 1749
imp 591 1750
all 1751
imp 1752 89
imp 1076 1753
imp 1754 89
= 1 127
imp 1021 1756
imp 466 1757
all 1758
imp 1759 89
imp 989 1760
imp 1761 89
imp 1762 1542
imp 1762 89
imp 1764 191
imp 1765 89
imp 1763 1766
imp 1767 89
imp 1768 121
all 1769
imp 1522 1770
imp 1770 1522
imp 1772 89
imp 1771 1773
imp 1774 89
imp 192 1775
imp 1755 1776
all 1777
all 1778
all 1779
= 169 51
imp 1781 89
all 1782
imp 1783 89
imp 1784 290
all 1785
all 1786
* 234 5
s 1788
= 754 1789
imp 1790 89
all 1791
imp 1792 89
* 1 1789
+ 1794 112
= 17 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1793 1800
imp 1801 89
imp 1802 89
imp 1787 1803
imp 1804 89
imp 1805 89
imp 250 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
all 1814
imp 1755 1010
imp 1755 89
imp 1817 191
imp 1818 89
imp 1816 1819
imp 1820 89
imp 1821 346
all 1822
imp 1116 1823
imp 1823 1116
imp 1825 89
imp 1824 1826
imp 1827 89
imp 192 1828
imp 1028 1829
all 1830
all 1831
= 235 5
imp 1833 89
all 1834
imp 1835 89
= 1 5
imp 1021 1837
imp 382 1838
all 1839
imp 1840 89
imp 1836 1841
imp 1842 89
imp 925 89
imp 1102 346
all 1845
imp 382 1846
imp 1844 1847
imp 1843 1848
all 1849
all 1850
imp 1843 89
imp 1102 191
all 1853
imp 1852 1854
all 1855
all 1856
imp 1116 89
imp 1010 191
all 1859
imp 1858 1860
all 1861
all 1862
imp 382 89
imp 1864 1854
all 1865
all 1866
imp 1582 89
all 1868
imp 1869 89
imp 1870 191
all 1871
all 1872
imp 1028 1870
imp 1874 1100
imp 1875 89
imp 1876 191
all 1877
all 1878
imp 1852 89
imp 1864 89
imp 1881 925
imp 1880 1882
imp 1883 1854
imp 1854 1883
hyp
imp 1065 1677
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1642 1082
imp 1076 1892
imp 1893 89
imp 1891 1894
imp 1895 89
imp 1896 89
imp 1661 1897
imp 1898 89
imp 1899 89
imp 1033 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1028 1905
imp 1906 1100
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
spec 1106 5 1886
spec 1911 1 1912
= 313 0
imp 1914 89
all 1915
imp 1916 89
spec 181 0 1886
imp 978 1677
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1642 996
imp 989 1924
imp 1925 89
imp 1923 1926
imp 1927 89
imp 1928 89
imp 1661 1929
imp 1930 89
imp 1931 89
imp 926 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1755 1937
imp 1938 1819
imp 1939 89
imp 1940 191
spec 1941 1 1886
mp 1102 1942 1886
imp 1940 346
= 70 112
imp 1945 89
all 1946
imp 1947 89
= 270 0
imp 1949 925
= 64 606
imp 1951 89
imp 1065 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1949 89
imp 1958 1082
imp 1076 1959
imp 1960 89
imp 1957 1961
imp 1962 89
imp 1963 89
imp 1950 1964
imp 1965 89
imp 1966 89
imp 1033 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1028 1972
imp 1973 1100
imp 1974 89
imp 1975 346
all 1976
imp 591 1977
imp 1077 1978
imp 1843 1979
spec 1850 17 1886
spec 1980 5 1981
dne 1886
mp 1028 1982 1983
mp 990 1984 1886
mp 1948 1985 1983
spec 1944 1 1986
mp 1102 1987 1886
subst 346 1 0 1943 1988
mp 1917 1918 1989
mp 89 1886 1990
intro 1991
gen 1992
mp 1104 1913 1993
intro 1994
dne 1995
intro 1996
dne 1997
intro 1998
intro 1999
intro 2000
mp 1885 1886 2001
imp 1908 191
all 2003
imp 1852 2004
spec 1856 5 1886
spec 2005 1 2006
mp 1852 2007 1886
mp 1854 1886 2008
intro 2009
imp 510 89
imp 2011 2004
spec 1866 5 1886
spec 2012 1 2013
mp 1864 2014 1886
mp 1854 1886 2015
intro 2016
imp 978 1565
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 1571 996
imp 989 2023
imp 2024 89
imp 2022 2025
imp 2026 89
imp 2027 89
imp 1563 2028
imp 2029 89
imp 2030 89
imp 926 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 1755 2036
imp 2037 1819
imp 2038 89
imp 2039 191
spec 1878 5 1886
spec 2040 1 2041
imp 924 927
imp 925 927
imp 1301 1467
imp 2045 89
imp 2046 89
imp 250 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
= 64 17
imp 2056 89
imp 2055 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 1844 996
imp 989 2063
imp 2064 89
imp 2062 2065
imp 2066 89
imp 2067 89
imp 2044 2068
imp 2069 89
imp 2070 89
imp 2043 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 1755 2076
imp 1817 925
imp 2078 89
imp 2077 2079
imp 2080 89
imp 1948 89
imp 2082 89
imp 1098 89
mp 1028 1886 1886
intro 2085
mp 2084 1886 2086
mp 1948 1886 1886
intro 2088
mp 2083 2087 2089
subst 2081 17 0 2090 1886
mp 1876 2042 2091
intro 2092
gen 2093
mp 1854 1886 2094
intro 2095
mp 1864 2017 2096
intro 2097
dne 2098
mp 1854 1886 2099
intro 2100
mp 1852 2010 2101
intro 2102
dne 2103
intro 2104
mp 1884 2002 2105
intro 2106
gen 2107
gen 2108
intro 2109
mp 1099 1886 1886
intro 2111
intro 2112
mp 1875 1886 2113
intro 2114
dne 2115
mp 1098 2116 1886
mp 191 1886 2117
intro 2118
imp 2036 191
spec 1872 5 1886
spec 2120 1 2121
mp 1874 1886 1886
intro 2123
intro 2124
mp 1875 1886 2125
intro 2126
dne 2127
mp 1028 2128 1886
mp 1870 2122 2129
mp 191 1886 2130
intro 2131
mp 1098 2119 2132
intro 2133
dne 2134
intro 2135
gen 2136
gen 2137
mp 1879 2110 2138
intro 2139
imp 1562 927
imp 2055 1565
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 2025
imp 2147 89
imp 2148 89
imp 2141 2149
imp 2150 89
imp 2151 89
imp 2043 2152
imp 2153 89
imp 2154 927
imp 1381 1565
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 1571 1389
imp 1350 2161
imp 2162 89
imp 2160 2163
imp 2164 89
imp 2165 89
imp 1563 2166
imp 2167 89
imp 2168 89
imp 1523 2169
imp 2170 89
imp 2171 925
all 2172
spec 1585 17 1886
spec 2173 5 2174
spec 2155 1 2175
mp 1582 2176 1886
mp 925 1886 2177
intro 2178
gen 2179
mp 1869 1886 2180
intro 2181
dne 2182
intro 2183
gen 2184
gen 2185
mp 1873 2140 2186
intro 2187
mp 1101 1886 2113
intro 2189
dne 2190
mp 1098 2191 1886
mp 191 1886 2192
intro 2193
imp 1937 191
imp 1542 191
all 2196
imp 1082 2197
spec 1862 5 1886
spec 2198 17 2199
mp 2082 2200 1886
spec 2195 1 2201
mp 1097 1886 1886
intro 2203
intro 2204
mp 1101 1886 2205
intro 2206
dne 2207
mp 1028 2208 1886
mp 1096 2202 2209
mp 191 1886 2210
intro 2211
mp 1098 2194 2212
intro 2213
dne 2214
intro 2215
gen 2216
intro 2217
gen 2218
gen 2219
mp 1867 2188 2220
intro 2221
imp 924 1562
imp 927 1562
imp 254 948
all 2225
all 2226
imp 2227 1153
imp 2228 89
imp 2229 89
imp 250 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
= 1192 112
imp 2239 89
imp 2238 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
= 991 112
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
imp 990 2250
imp 989 2251
imp 2252 89
imp 2245 2253
imp 2254 89
imp 2255 89
imp 2224 2256
imp 2257 89
imp 2258 89
imp 2223 2259
imp 2260 89
imp 1449 1562
imp 1034 1562
imp 254 1367
all 2264
all 2265
imp 2266 1153
imp 2267 89
imp 2268 89
imp 250 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 1067
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 1715
imp 2283 89
imp 2284 89
imp 2263 2285
imp 2286 89
imp 2287 89
imp 2262 2288
imp 2289 89
imp 2290 927
imp 1502 2291
+ 613 1
= 2293 51
imp 2294 89
all 2295
imp 2296 89
imp 2297 1598
imp 1949 1598
= 169 1351
imp 2300 89
all 2301
imp 2302 89
v n12
* 5 2304
s 2305
+ 2306 1
= 2307 276
imp 2308 89
all 2309
imp 2310 89
+ 281 2305
= 127 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2311 2317
imp 2318 89
imp 269 2319
imp 2303 2320
all 2321
all 2322
s 779
* 2324 5
s 2325
= 754 2326
imp 2327 89
all 2328
imp 2329 89
* 1 2326
+ 2331 112
= 17 2332
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2330 2337
imp 2338 89
imp 2339 89
imp 2323 2340
imp 2341 89
imp 2342 89
imp 250 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
= 1192 606
imp 2352 89
imp 2351 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
= 235 613
imp 2359 89
all 2360
imp 2361 89
* 613 1
= 2363 112
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
imp 1958 2368
imp 2362 2369
imp 2370 89
imp 2358 2371
imp 2372 89
imp 2373 89
imp 2299 2374
imp 2375 89
imp 2376 89
imp 2298 2377
imp 2378 89
imp 2297 925
imp 932 2320
all 2381
all 2382
imp 2383 967
imp 2384 89
imp 2385 89
imp 250 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 1952
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
= 2363 5
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 1958 2404
imp 2362 2405
imp 2406 89
imp 2399 2407
imp 2408 89
imp 2409 89
imp 1950 2410
imp 2411 89
imp 2412 89
imp 2380 2413
imp 2414 89
= 127 5
imp 2415 2416
imp 2379 2417
all 2418
all 2419
+ 779 1
= 2421 51
imp 2422 89
all 2423
imp 2424 89
imp 2425 1034
= 606 0
imp 2427 1034
v n13
* 5 2429
s 2430
+ 2431 1
= 2432 276
imp 2433 89
all 2434
imp 2435 89
+ 281 2430
= 127 2437
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 2436 2442
imp 2443 89
imp 269 2444
imp 1393 2445
all 2446
all 2447
imp 2448 1413
imp 2449 89
imp 2450 89
imp 250 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
= 1192 613
imp 2460 89
imp 2459 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
= 235 779
imp 2467 89
all 2468
imp 2469 89
imp 2427 89
* 779 1
= 2472 112
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
imp 2471 2477
imp 2470 2478
imp 2479 89
imp 2466 2480
imp 2481 89
imp 2482 89
imp 2428 2483
imp 2484 89
imp 2485 89
imp 2426 2486
imp 2487 89
imp 2425 925
imp 2427 925
imp 932 2445
all 2491
all 2492
imp 2493 967
imp 2494 89
imp 2495 89
imp 250 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
= 64 613
imp 2505 89
imp 2504 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
= 2472 5
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
imp 2471 2516
imp 2470 2517
imp 2518 89
imp 2511 2519
imp 2520 89
imp 2521 89
imp 2490 2522
imp 2523 89
imp 2524 89
imp 2489 2525
imp 2526 89
imp 2527 1699
imp 2488 2528
all 2529
all 2530
all 2531
+ 812 1
= 2533 51
imp 2534 89
all 2535
imp 2536 89
imp 2537 1034
v n14
* 5 2539
s 2540
+ 2541 1
= 2542 276
imp 2543 89
all 2544
imp 2545 89
+ 281 2540
= 127 2547
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
imp 2546 2552
imp 2553 89
imp 269 2554
imp 1393 2555
all 2556
all 2557
imp 2558 1413
imp 2559 89
imp 2560 89
imp 250 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 1632
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
= 235 812
imp 2575 89
all 2576
imp 2577 89
* 812 1
= 2579 112
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 1642 2584
imp 2578 2585
imp 2586 89
imp 2574 2587
imp 2588 89
imp 2589 89
imp 1599 2590
imp 2591 89
imp 2592 89
imp 2538 2593
imp 2594 89
imp 2537 925
imp 932 2555
all 2597
all 2598
imp 2599 967
imp 2600 89
imp 2601 89
imp 250 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 1677
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
= 2579 5
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 1642 2620
imp 2578 2621
imp 2622 89
imp 2615 2623
imp 2624 89
imp 2625 89
imp 1661 2626
imp 2627 89
imp 2628 89
imp 2596 2629
imp 2630 89
imp 2631 1699
imp 2595 2632
all 2633
all 2634
all 2635
all 2636
spec 1706 112 1886
spec 2637 17 2638
spec 2532 5 2639
spec 2420 1 2640
spec 1702 0 2641
spec 2292 17 2642
mp 1007 2643 1886
refl 0
law 2645
intro 2646
mp 2223 1886 2647
mp 2224 1886 2647
imp 254 1051
all 2650
all 2651
imp 2652 294
imp 2653 89
imp 2654 89
imp 250 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
* 51 17
= 2664 17
imp 2665 89
imp 2663 2666
imp 2667 89
spec 2243 51 1886
spec 305 112 1886
mp 2663 1886 2670
spec 56 17 1886
mp 2665 2671 2672
intro 2673
mp 2668 2669 2674
intro 2675
mp 2245 1886 2676
intro 1886
intro 2678
mp 2252 2677 2679
intro 2680
mp 2255 2649 2681
intro 2682
mp 2258 2648 2683
intro 2684
mp 2261 2644 2685
mp 925 1886 2686
intro 2687
gen 2688
mp 1009 1886 2689
intro 2690
dne 2691
intro 2692
gen 2693
intro 2694
gen 2695
gen 2696
mp 1863 2222 2697
intro 2698
intro 2192
gen 2700
intro 2701
gen 2702
gen 2703
mp 1857 2699 2704
intro 2705
imp 1846 382
imp 2707 89
imp 1847 2708
spec 1831 1 1886
spec 1830 5 2710
mp 1843 2711 1886
mp 1844 2712 1886
mp 1847 1886 1886
intro 2714
intro 2715
mp 2709 2713 2716
intro 2717
dne 2718
mp 382 2719 1886
intro 2720
intro 2721
intro 2722
gen 2723
gen 2724
mp 1851 2706 2725
intro 2726
imp 1784 862
all 2728
all 2729
imp 2730 1803
imp 2731 89
imp 2732 89
imp 250 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 382
all 2742
imp 2743 1823
imp 1823 2743
imp 2745 89
imp 2744 2746
imp 1784 1051
all 2748
all 2749
imp 2750 1803
imp 2751 89
imp 2752 89
imp 250 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 382
all 2762
imp 1768 346
all 2764
imp 2763 2765
imp 2765 2763
imp 2767 89
imp 2766 2768
imp 2769 89
imp 192 2770
imp 1755 2771
imp 978 382
all 2773
= 59 606
imp 2775 89
all 2776
imp 2777 89
= 1 270
imp 1021 2779
imp 2778 2780
all 2781
imp 2782 89
imp 1350 2783
imp 2784 89
imp 1675 980
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 990 1687
imp 1641 2791
imp 2792 89
imp 2790 2793
imp 2794 89
imp 2795 89
imp 928 2796
imp 2797 89
imp 2798 89
imp 1660 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2785 2804
imp 2785 89
imp 2806 191
imp 2807 89
imp 2805 2808
imp 2809 89
imp 2810 121
all 2811
imp 2774 2812
imp 2812 2774
imp 2814 89
imp 2813 2815
imp 2816 89
imp 192 2817
imp 1762 2818
all 2819
spec 1779 5 1886
spec 2820 51 2821
spec 2772 1 2822
mp 1028 2823 1886
mp 192 2824 1886
mp 2744 1886 1886
intro 2826
intro 2827
mp 2747 2825 2828
intro 2829
dne 2830
+ 652 1
= 2832 1789
imp 2833 89
all 2834
imp 2835 89
+ 1794 270
= 17 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 2836 2842
imp 2843 89
imp 2844 89
imp 2730 2845
imp 2846 89
imp 2847 89
imp 250 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
= 308 1789
imp 2857 89
all 2858
imp 2859 89
+ 1794 127
= 17 2861
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
imp 2860 2866
imp 2867 89
imp 2868 89
imp 2750 2869
imp 2870 89
imp 2871 89
imp 250 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2761 104
imp 2880 2881
imp 1784 948
all 2883
all 2884
imp 2885 2869
imp 2886 89
imp 2887 89
imp 250 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2885 1803
imp 2897 89
imp 2898 89
imp 250 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 104
imp 2896 2908
all 2909
imp 1370 1216
imp 2911 89
imp 2912 89
imp 250 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 1381 104
imp 2921 2922
all 2923
all 2924
spec 1232 17 1886
spec 2925 51 2926
spec 2910 1 2927
spec 2882 17 2928
mp 2741 2929 1886
spec 1814 17 1886
mp 2856 2930 2931
refl 1
law 2933
subst 1837 1 17 2932 2934
subst 510 17 1 2935 1886
intro 2936
gen 2937
mp 2743 2831 2938
intro 2939
mp 1824 1886 2940
imp 1784 1137
all 2942
all 2943
imp 2944 2869
imp 2945 89
imp 2946 89
imp 250 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
mp 2745 1886 1886
intro 2956
intro 2957
mp 2747 2825 2958
intro 2959
dne 2960
mp 1823 2961 1886
spec 2742 5 2962
spec 1814 5 1886
mp 2955 2963 2964
intro 2965
mp 1825 2941 2966
intro 2967
intro 2968
intro 2969
gen 2970
gen 2971
mp 1832 2727 2972
intro 2973
imp 2944 1803
imp 2975 89
imp 2976 89
imp 250 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
spec 56 1 1886
* 112 127
s 2987
+ 2988 1
= 2989 1789
imp 2990 89
all 2991
imp 2992 89
+ 1794 2987
= 17 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2993 2999
imp 3000 89
imp 3001 89
imp 2944 3002
imp 3003 89
imp 3004 89
imp 250 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 1164 3013
spec 919 1 1886
spec 918 0 3015
spec 3014 51 3016
spec 305 1 1886
mp 305 3017 3018
subst 2985 55 1 2986 3019
gen 3020
mp 1815 2974 3021
intro 3022
imp 1675 1067
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 1077 1687
imp 1641 3029
imp 3030 89
imp 3028 3031
imp 3032 89
imp 3033 89
imp 1035 3034
imp 3035 89
imp 3036 89
imp 1660 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 724
spec 3043 1 1886
mp 1763 1886 1886
intro 3045
intro 3046
mp 1767 1886 3047
intro 3048
dne 3049
mp 1762 3050 1886
mp 1542 3044 3051
intro 3052
gen 3053
intro 3054
imp 2055 382
all 3056
imp 2804 724
all 3058
imp 3057 3059
imp 3059 3057
imp 3061 89
imp 3060 3062
imp 3063 89
imp 192 3064
imp 989 3065
imp 1381 382
all 3067
imp 2394 980
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 990 2404
imp 2362 3074
imp 3075 89
imp 3073 3076
imp 3077 89
imp 3078 89
imp 928 3079
imp 3080 89
imp 3081 89
imp 2380 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3087 121
all 3088
imp 3068 3089
imp 3089 3068
imp 3091 89
imp 3090 3092
imp 3093 89
imp 192 3094
imp 1350 3095
all 3096
spec 1553 17 1886
spec 3097 5 3098
spec 3066 1 3099
mp 1076 1886 1886
intro 3101
intro 3102
mp 1754 1886 3103
intro 3104
dne 3105
mp 1076 3100 3106
mp 192 3107 1886
mp 1545 1886 1886
intro 3109
intro 3110
mp 1548 3108 3111
intro 3112
dne 3113
mp 1522 3114 1886
mp 1544 3055 3115
intro 3116
mp 1771 1886 3117
mp 1546 1886 1886
intro 3119
intro 3120
mp 1548 3108 3121
intro 3122
dne 3123
imp 2785 3042
imp 3125 2808
imp 3126 89
imp 3127 89
all 3128
spec 1911 112 1912
= 1445 5
imp 3131 89
all 3132
imp 3133 89
imp 1596 927
imp 1298 1616
all 3136
all 3137
imp 3138 1467
imp 3139 89
imp 3140 89
imp 250 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 1067
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 3031
imp 3155 89
imp 3156 89
imp 1451 3157
imp 3158 89
imp 3159 89
imp 3135 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 2297 927
imp 1598 927
imp 1298 2320
all 3168
all 3169
imp 3170 1467
imp 3171 89
imp 3172 89
imp 250 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 1677
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 1642 2404
imp 2362 3187
imp 3188 89
imp 3186 3189
imp 3190 89
imp 3191 89
imp 3167 3192
imp 3193 89
imp 3194 89
imp 3166 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 2394 1677
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 3189
imp 3206 89
imp 3207 89
imp 1661 3208
imp 3209 89
imp 3210 89
imp 2380 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 104
imp 3200 3217
imp 2425 927
imp 1949 927
imp 1298 2445
all 3221
all 3222
imp 3223 1467
imp 3224 89
imp 3225 89
imp 250 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3234 1952
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 1958 2516
imp 2470 3240
imp 3241 89
imp 3239 3242
imp 3243 89
imp 3244 89
imp 3220 3245
imp 3246 89
imp 3247 89
imp 3219 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 2504 1952
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 3242
imp 3259 89
imp 3260 89
imp 1950 3261
imp 3262 89
imp 3263 89
imp 2489 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 104
imp 3253 3270
all 3271
imp 2537 927
imp 1298 2555
all 3274
all 3275
imp 3276 1467
imp 3277 89
imp 3278 89
imp 250 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 1067
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 1077 2620
imp 2578 3293
imp 3294 89
imp 3292 3295
imp 3296 89
imp 3297 89
imp 1451 3298
imp 3299 89
imp 3300 89
imp 3273 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 2610 1067
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 3295
imp 3312 89
imp 3313 89
imp 1035 3314
imp 3315 89
imp 3316 89
imp 2596 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 104
imp 3306 3323
all 3324
all 3325
spec 1747 127 1886
spec 3326 17 3327
spec 3272 1 3328
spec 3218 5 3329
mp 3125 1886 1886
intro 3331
intro 3332
mp 3126 1886 3333
intro 3334
dne 3335
mp 2785 3336 1886
mp 3042 3330 3337
mp 3165 3338 1886
= 59 613
imp 3340 89
all 3341
imp 3342 89
= 1 606
imp 1021 3344
imp 3343 3345
all 3346
imp 3347 89
imp 1641 3348
imp 3349 89
imp 3350 3216
imp 3350 89
imp 3352 191
imp 3353 89
imp 3351 3354
imp 3355 89
imp 3356 3134
spec 3357 1 1886
mp 3127 3358 1886
subst 3134 1 5 3339 3359
mp 1430 1886 3360
intro 3361
gen 3362
mp 3129 3130 3363
intro 3364
dne 3365
intro 3366
gen 3367
mp 1544 3124 3368
intro 3369
mp 1772 3118 3370
intro 3371
intro 3372
intro 3373
gen 3374
gen 3375
gen 3376
mp 1780 3023 3377
intro 3378
imp 3149 1677
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 1690
imp 3385 89
imp 3386 89
imp 3167 3387
imp 3388 89
imp 3389 89
imp 3135 3390
imp 3391 89
imp 3392 89
all 3393
= 112 17
= 1479 270
imp 3396 89
imp 1630 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
= 1643 17
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
imp 1642 3407
imp 1641 3408
imp 3409 89
imp 3402 3410
imp 3411 89
imp 3412 89
imp 1599 3413
imp 3414 89
imp 3415 89
imp 1597 3416
imp 3417 89
imp 2297 1034
imp 1949 1034
imp 1393 2320
all 3421
all 3422
imp 3423 1413
imp 3424 89
imp 3425 89
imp 250 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 1952
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 2407
imp 3440 89
imp 3441 89
imp 3420 3442
imp 3443 89
imp 3444 89
imp 3419 3445
imp 3446 89
= 127 112
imp 3447 3448
imp 2379 3449
imp 2425 1949
imp 2427 1949
= 169 1600
imp 3453 89
all 3454
imp 3455 89
imp 3456 2445
all 3457
all 3458
s 812
* 3460 5
s 3461
= 754 3462
imp 3463 89
all 3464
imp 3465 89
* 1 3462
+ 3467 112
= 17 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 3466 3473
imp 3474 89
imp 3475 89
imp 3459 3476
imp 3477 89
imp 3478 89
imp 250 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
* 1 127
= 3488 613
imp 3489 89
imp 3487 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
= 2472 127
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
imp 2471 3500
imp 2470 3501
imp 3502 89
imp 3495 3503
imp 3504 89
imp 3505 89
imp 3452 3506
imp 3507 89
imp 3508 89
imp 3451 3509
imp 3510 89
= 270 5
imp 2527 3512
imp 3511 3513
all 3514
imp 2537 2427
= 613 0
imp 3517 2427
= 169 2304
imp 3519 89
all 3520
imp 3521 89
imp 3522 2555
all 3523
all 3524
s 1351
* 3526 5
s 3527
= 754 3528
imp 3529 89
all 3530
imp 3531 89
* 1 3528
+ 3533 112
= 17 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 3532 3539
imp 3540 89
imp 3541 89
imp 3525 3542
imp 3543 89
imp 3544 89
imp 250 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
= 1192 779
imp 3554 89
imp 3553 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3517 89
imp 3561 2584
imp 2578 3562
imp 3563 89
imp 3560 3564
imp 3565 89
imp 3566 89
imp 3518 3567
imp 3568 89
imp 3569 89
imp 3516 3570
imp 3571 89
imp 3517 925
= 64 779
imp 3574 89
imp 2610 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3561 2620
imp 2578 3581
imp 3582 89
imp 3580 3583
imp 3584 89
imp 3585 89
imp 3573 3586
imp 3587 89
imp 3588 89
imp 2596 3589
imp 3590 89
= 606 5
imp 3591 3592
imp 3572 3593
all 3594
all 3595
+ 1351 1
= 3597 51
imp 3598 89
all 3599
imp 3600 89
imp 3601 1034
= 779 0
imp 3603 1034
v n15
* 5 3605
s 3606
+ 3607 1
= 3608 276
imp 3609 89
all 3610
imp 3611 89
+ 281 3606
= 127 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 3612 3618
imp 3619 89
imp 269 3620
imp 1393 3621
all 3622
all 3623
imp 3624 1413
imp 3625 89
imp 3626 89
imp 250 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
= 1192 812
imp 3636 89
imp 3635 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
= 235 1351
imp 3643 89
all 3644
imp 3645 89
imp 3603 89
* 1351 1
= 3648 112
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
imp 3647 3653
imp 3646 3654
imp 3655 89
imp 3642 3656
imp 3657 89
imp 3658 89
imp 3604 3659
imp 3660 89
imp 3661 89
imp 3602 3662
imp 3663 89
imp 3601 925
imp 3603 925
imp 932 3621
all 3667
all 3668
imp 3669 967
imp 3670 89
imp 3671 89
imp 250 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
= 64 812
imp 3681 89
imp 3680 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
= 3648 5
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
imp 3647 3692
imp 3646 3693
imp 3694 89
imp 3687 3695
imp 3696 89
imp 3697 89
imp 3666 3698
imp 3699 89
imp 3700 89
imp 3665 3701
imp 3702 89
imp 3703 1699
imp 3664 3704
all 3705
all 3706
all 3707
+ 1600 1
= 3709 51
imp 3710 89
all 3711
imp 3712 89
imp 3713 1034
v n16
* 5 3715
s 3716
+ 3717 1
= 3718 276
imp 3719 89
all 3720
imp 3721 89
+ 281 3716
= 127 3723
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
imp 3722 3728
imp 3729 89
imp 269 3730
imp 1393 3731
all 3732
all 3733
imp 3734 1413
imp 3735 89
imp 3736 89
imp 250 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 1632
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
= 235 1600
imp 3751 89
all 3752
imp 3753 89
* 1600 1
= 3755 112
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 1642 3760
imp 3754 3761
imp 3762 89
imp 3750 3763
imp 3764 89
imp 3765 89
imp 1599 3766
imp 3767 89
imp 3768 89
imp 3714 3769
imp 3770 89
imp 3713 925
imp 932 3731
all 3773
all 3774
imp 3775 967
imp 3776 89
imp 3777 89
imp 250 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 1677
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
= 3755 5
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
imp 1642 3796
imp 3754 3797
imp 3798 89
imp 3791 3799
imp 3800 89
imp 3801 89
imp 1661 3802
imp 3803 89
imp 3804 89
imp 3772 3805
imp 3806 89
imp 3807 1699
imp 3771 3808
all 3809
all 3810
all 3811
all 3812
spec 1706 270 1886
spec 3813 127 3814
spec 3708 112 3815
spec 3596 5 3816
spec 3515 17 3817
spec 3450 1 3818
mp 3418 3819 1886
mp 3392 3820 1886
mp 3395 1886 3821
intro 3822
gen 3823
mp 3394 1886 3824
intro 3825
dne 3826
mp 37 1886 3827
intro 3828
gen 3829
mp 1725 1886 3830
intro 3831
dne 3832
intro 3833
intro 3834
gen 3835
gen 3836
gen 3837
gen 3838
mp 1748 3379 3839
intro 3840
imp 1596 89
= 25 127
imp 3843 89
all 3844
imp 3845 89
= 8 270
imp 3847 89
all 3848
imp 3849 89
= 127 1
imp 3850 3851
imp 3134 3852
spec 214 112 1886
spec 3853 5 3854
imp 1630 2778
all 3856
imp 3857 1430
imp 1430 3857
imp 3859 89
imp 3858 3860
imp 1675 1676
all 3862
imp 3181 1951
all 3864
imp 2351 3343
all 3866
= 1445 112
imp 3868 89
all 3869
imp 3870 89
imp 3867 3871
imp 3871 3867
imp 3873 89
imp 3872 3874
imp 3875 89
imp 2404 3876
imp 3865 3877
imp 1958 3878
imp 2362 3879
imp 2504 2505
all 3881
= 59 779
imp 3883 89
all 3884
imp 3885 89
imp 3487 3886
all 3887
= 1592 17
imp 3889 89
all 3890
imp 3891 89
imp 3888 3892
imp 3892 3888
imp 3894 89
imp 3893 3895
imp 3896 89
imp 2516 3897
imp 3882 3898
imp 2471 3899
imp 2470 3900
all 3901
imp 2610 979
all 3903
imp 3553 591
all 3905
= 2293 17
imp 3907 89
all 3908
imp 3909 89
imp 3906 3910
imp 3910 3906
imp 3912 89
imp 3911 3913
imp 3914 89
imp 2620 3915
imp 3904 3916
imp 990 3917
imp 2578 3918
all 3919
all 3920
imp 3680 979
all 3922
imp 3635 591
all 3924
imp 3925 1430
imp 1430 3925
imp 3927 89
imp 3926 3928
imp 3929 89
imp 3692 3930
imp 3923 3931
imp 990 3932
imp 3646 3933
all 3934
all 3935
all 3936
spec 1443 270 1886
spec 3937 112 3938
spec 3921 127 3939
spec 3902 5 3940
spec 3880 1 3941
= 2293 5
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
= 7 613
imp 3948 89
all 3949
imp 3950 89
imp 3947 3951
spec 336 270 1886
spec 3952 51 3953
mp 3842 3954 1886
mp 1641 3942 3955
mp 1642 3956 1886
imp 3181 1952
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 2407
imp 3963 89
imp 3964 89
imp 3220 3965
imp 3966 89
imp 3967 89
imp 3166 3968
imp 3969 89
imp 3970 3865
imp 2527 3882
all 3972
imp 2610 980
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 990 2620
imp 2578 3979
imp 3980 89
imp 3978 3981
imp 3982 89
imp 3983 89
imp 928 3984
imp 3985 89
imp 3986 89
imp 2596 3987
imp 3988 89
imp 3989 3904
all 3990
all 3991
spec 1514 270 1886
spec 3992 127 3993
spec 3973 5 3994
spec 3971 1 3995
mp 1698 3996 1886
mp 3863 3957 3997
imp 3970 2406
imp 2527 2518
all 4000
imp 3989 3980
all 4002
all 4003
spec 1519 270 1886
spec 4004 127 4005
spec 4001 5 4006
spec 3999 1 4007
mp 1698 4008 1886
mp 1641 4009 3955
mp 1642 4010 1886
mp 1687 3998 4011
mp 3858 1886 1886
intro 4013
intro 4014
mp 3861 4012 4015
intro 4016
dne 4017
imp 2351 1952
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 4023 2407
imp 4024 89
imp 4025 89
imp 2299 4026
imp 4027 89
imp 4028 89
imp 2298 4029
imp 4030 89
imp 4031 3867
imp 2504 3886
all 4033
imp 2527 4034
all 4035
imp 2610 591
all 4037
imp 3989 4038
all 4039
all 4040
spec 1560 270 1886
spec 4041 127 4042
spec 4036 112 4043
spec 4032 17 4044
mp 1659 4045 1886
mp 3857 4018 4046
mp 1430 3855 4047
imp 1675 2778
all 4049
imp 4050 3846
imp 3846 4050
imp 4052 89
imp 4051 4053
imp 1630 1631
all 4055
imp 2351 1951
all 4057
imp 3181 3343
all 4059
= 113 270
imp 4061 89
all 4062
imp 4063 89
imp 4060 4064
imp 4064 4060
imp 4066 89
imp 4065 4067
imp 4068 89
imp 2404 4069
imp 4058 4070
imp 1958 4071
imp 2362 4072
imp 2459 3886
all 4074
imp 4075 1430
imp 1430 4075
imp 4077 89
imp 4076 4078
imp 4079 89
imp 2516 4080
imp 3882 4081
imp 2471 4082
imp 2470 4083
all 4084
imp 2303 2555
all 4086
all 4087
imp 4088 2340
imp 4089 89
imp 4090 89
imp 250 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 591
all 4100
= 1445 17
imp 4102 89
all 4103
imp 4104 89
imp 4101 4105
imp 4105 4101
imp 4107 89
imp 4106 4108
imp 4109 89
imp 2620 4110
imp 3904 4111
imp 990 4112
imp 2578 4113
all 4114
all 4115
spec 3937 5 3938
spec 4116 127 4117
spec 4085 112 4118
spec 4073 17 4119
mp 1641 4120 3955
mp 1642 4121 1886
imp 4031 4058
spec 3973 112 3994
spec 4123 17 4124
mp 1659 4125 1886
mp 4056 4122 4126
imp 4031 2406
spec 4001 112 4006
spec 4128 17 4129
mp 1659 4130 1886
mp 1641 4131 3955
mp 1642 4132 1886
mp 1648 4127 4133
mp 4051 1886 1886
intro 4135
intro 4136
mp 4054 4134 4137
intro 4138
dne 4139
imp 3970 4060
spec 4036 5 4043
spec 4141 1 4142
mp 1698 4143 1886
mp 4050 4140 4144
mp 3846 4048 4145
mp 1699 1886 4146
intro 4147
imp 1675 1565
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 1571 1687
imp 1641 4154
imp 4155 89
imp 4153 4156
imp 4157 89
imp 4158 89
imp 1563 4159
imp 4160 89
imp 4161 89
imp 1660 4162
imp 4163 89
imp 3181 1565
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 1571 2404
imp 2362 4170
imp 4171 89
imp 4169 4172
imp 4173 89
imp 4174 89
imp 2141 4175
imp 4176 89
imp 4177 89
imp 3166 4178
imp 4179 89
imp 4180 927
imp 2504 1565
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 1571 2516
imp 2470 4187
imp 4188 89
imp 4186 4189
imp 4190 89
imp 4191 89
imp 1563 4192
imp 4193 89
imp 4194 89
imp 2489 4195
imp 4196 89
imp 4197 925
all 4198
spec 1585 270 1886
spec 4199 5 4200
spec 4181 1 4201
imp 191 927
= 1479 5
imp 4204 89
imp 3181 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
= 2363 17
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
imp 192 4215
imp 2362 4216
imp 4217 89
imp 4210 4218
imp 4219 89
imp 4220 89
imp 4203 4221
imp 4222 89
imp 4223 89
imp 3166 4224
imp 4225 89
subst 4226 127 0 1886 1886
mp 4164 4202 4227
refl 5
law 4229
subst 1022 5 0 4228 4230
imp 1562 1034
= 1192 0
imp 4233 89
imp 1630 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 1571 1648
imp 1641 4240
imp 4241 89
imp 4239 4242
imp 4243 89
imp 4244 89
imp 4232 4245
imp 4246 89
imp 4247 89
imp 1597 4248
imp 4249 89
imp 1562 1598
imp 2351 1565
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 4172
imp 4257 89
imp 4258 89
imp 4251 4259
imp 4260 89
imp 4261 89
imp 2298 4262
imp 4263 89
imp 4264 1598
spec 4199 112 4200
spec 4265 17 4266
imp 191 1598
= 3488 5
imp 4269 89
imp 2351 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
= 2363 127
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
imp 192 4280
imp 2362 4281
imp 4282 89
imp 4275 4283
imp 4284 89
imp 4285 89
imp 4268 4286
imp 4287 89
imp 4288 89
imp 2298 4289
imp 4290 89
subst 4291 127 0 1886 1886
mp 4250 4267 4292
subst 3851 0 5 4231 4293
mp 1699 1886 4294
intro 4295
mp 1642 4148 4296
intro 4297
dne 4298
mp 1699 1886 4299
intro 4300
imp 3970 3166
imp 2527 2489
all 4303
imp 3989 2596
all 4305
all 4306
spec 1590 270 1886
spec 4307 127 4308
spec 4304 5 4309
spec 4302 1 4310
mp 1698 4311 1886
mp 1596 4312 1886
subst 1022 5 0 4313 4230
imp 4031 2298
spec 4304 112 4309
spec 4315 17 4316
mp 1659 4317 1886
mp 1596 4318 1886
subst 3851 0 5 4314 4319
mp 1699 1886 4320
intro 4321
mp 3842 4301 4322
intro 4323
dne 4324
intro 4325
intro 4326
gen 4327
gen 4328
gen 4329
gen 4330
gen 4331
gen 4332
mp 1707 3841 4333
intro 4334
mp 924 1886 1886
intro 4336
mp 998 1886 1886
intro 4338
intro 4339
mp 1000 1886 4340
intro 4341
dne 4342
mp 998 4337 4343
intro 4344
mp 985 1886 1886
intro 4346
intro 4347
mp 1000 1886 4348
intro 4349
dne 4350
mp 985 4345 4351
intro 4352
mp 1001 1886 1886
intro 4354
intro 4355
mp 1003 1886 4356
intro 4357
dne 4358
mp 1001 4353 4359
intro 4360
mp 928 1886 1886
intro 4362
intro 4363
mp 1003 1886 4364
intro 4365
dne 4366
mp 928 4361 4367
intro 4368
mp 1004 1886 1886
intro 4370
intro 4371
mp 1006 1886 4372
intro 4373
dne 4374
mp 1004 4369 4375
intro 4376
mp 926 1886 1886
intro 4378
intro 4379
mp 1006 1886 4380
intro 4381
dne 4382
mp 926 4377 4383
intro 4384
mp 1007 4385 1886
intro 4386
intro 4387
gen 4388
gen 4389
gen 4390
gen 4391
mp 1591 4335 4392
intro 4393
mp 1562 1886 2646
intro 4395
mp 1573 1886 1886
intro 4397
intro 4398
mp 1575 1886 4399
intro 4400
dne 4401
mp 1573 4396 4402
intro 4403
mp 1570 1886 1886
intro 4405
intro 4406
mp 1575 1886 4407
intro 4408
dne 4409
mp 1570 4404 4410
intro 4411
mp 1576 1886 1886
intro 4413
intro 4414
mp 1578 1886 4415
intro 4416
dne 4417
mp 1576 4412 4418
intro 4419
mp 1563 1886 1886
intro 4421
intro 4422
mp 1578 1886 4423
intro 4424
dne 4425
mp 1563 4420 4426
intro 4427
mp 1579 1886 1886
intro 4429
intro 4430
mp 1581 1886 4431
intro 4432
dne 4433
mp 1579 4428 4434
intro 4435
mp 1033 1886 1886
intro 4437
intro 4438
mp 1581 1886 4439
intro 4440
dne 4441
mp 1033 4436 4442
intro 4443
mp 1582 4444 1886
intro 4445
gen 4446
gen 4447
gen 4448
mp 1586 4394 4449
intro 4450
spec 589 5 1886
imp 1478 1480
imp 1659 4453
= 1479 606
imp 4455 89
imp 2351 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 1958 4215
imp 2362 4462
imp 4463 89
imp 4461 4464
imp 4465 89
imp 4466 89
imp 2299 4467
imp 4468 89
imp 4469 89
imp 2298 4470
imp 4471 89
imp 1630 1676
imp 4472 4473
all 4474
imp 2427 927
= 1479 613
imp 4477 89
imp 3234 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
= 2472 17
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 2471 4488
imp 2470 4489
imp 4490 89
imp 4483 4491
imp 4492 89
imp 4493 89
imp 4476 4494
imp 4495 89
imp 4496 89
imp 3219 4497
imp 4498 89
imp 2394 1951
imp 4499 4500
all 4501
all 4502
imp 3287 1481
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
= 2579 17
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 1077 4513
imp 2578 4514
imp 4515 89
imp 4508 4516
imp 4517 89
imp 4518 89
imp 1451 4519
imp 4520 89
imp 4521 89
imp 3273 4522
imp 4523 89
imp 2504 979
imp 4524 4525
all 4526
all 4527
all 4528
spec 1508 127 1886
spec 4529 112 4530
spec 4503 17 4531
spec 4475 5 4532
spec 4454 1 4533
mp 1502 4534 1886
mp 978 4535 1886
mp 979 4452 4536
intro 4537
intro 4538
gen 4539
intro 4540
gen 4541
gen 4542
gen 4543
gen 4544
mp 1561 4451 4545
intro 4546
imp 3149 1066
all 4548
imp 2303 1616
all 4550
all 4551
imp 4552 2340
imp 4553 89
imp 4554 89
imp 250 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 466
all 4564
imp 4565 3871
imp 3871 4565
imp 4567 89
imp 4566 4568
imp 4569 89
imp 1687 4570
imp 4549 4571
imp 1077 4572
imp 1641 4573
imp 2394 1676
all 4575
imp 3456 2320
all 4577
all 4578
imp 4579 3476
imp 4580 89
imp 4581 89
imp 250 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 2778
all 4591
imp 4592 3892
imp 3892 4592
imp 4594 89
imp 4593 4595
imp 4596 89
imp 2404 4597
imp 4576 4598
imp 1642 4599
imp 2362 4600
all 4601
all 4525
imp 3522 2445
all 4604
all 4605
imp 4606 3542
imp 4607 89
imp 4608 89
imp 250 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 591
all 4618
imp 4619 3910
imp 3910 4619
imp 4621 89
imp 4620 4622
imp 4623 89
imp 2516 4624
imp 4603 4625
imp 990 4626
imp 2470 4627
all 4628
all 4629
imp 2569 591
all 4631
imp 4632 1430
imp 1430 4632
imp 4634 89
imp 4633 4635
imp 4636 89
imp 2620 4637
imp 3904 4638
imp 990 4639
imp 2578 4640
all 4641
all 4642
all 4643
spec 1443 127 1886
spec 4644 112 4645
spec 4630 17 4646
spec 4602 5 4647
spec 4574 1 4648
mp 1350 4649 1886
mp 990 4650 1886
imp 3162 4549
imp 3213 4576
all 4653
imp 2504 980
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 990 2516
imp 2470 4660
imp 4661 89
imp 4659 4662
imp 4663 89
imp 4664 89
imp 928 4665
imp 4666 89
imp 4667 89
imp 2489 4668
imp 4669 89
imp 4670 4603
all 4671
all 4672
spec 1514 127 1886
spec 4673 17 4674
spec 4654 5 4675
spec 4652 1 4676
mp 1539 4677 1886
mp 1383 4651 4678
imp 3162 3030
imp 3213 3188
all 4681
imp 4670 4661
all 4683
all 4684
spec 1519 127 1886
spec 4685 17 4686
spec 4682 5 4687
spec 4680 1 4688
mp 1539 4689 1886
mp 1350 4690 1886
mp 990 4691 1886
mp 1389 4679 4692
mp 1431 1886 1886
intro 4694
intro 4695
mp 1434 4693 4696
intro 4697
dne 4698
mp 1426 4699 1886
mp 1430 1886 4700
intro 4701
gen 4702
mp 1541 1886 4703
intro 4704
dne 4705
intro 4706
gen 4707
intro 4708
mp 1545 1886 4709
imp 1542 89
all 4711
imp 2804 89
all 4713
imp 4714 89
spec 1014 17 1886
spec 4715 1 4716
imp 2055 510
all 4718
mp 1432 1886 1886
intro 4720
intro 4721
mp 1434 4693 4722
intro 4723
dne 4724
imp 3216 3134
spec 4726 5 1886
spec 3163 1 1886
mp 1539 4728 1886
intro 4729
mp 3165 4727 4730
mp 1430 4725 4731
mp 1426 1886 4732
intro 4733
gen 4734
mp 1541 1886 4735
intro 4736
dne 4737
mp 4719 1886 4738
intro 4739
gen 4740
mp 4712 4717 4741
intro 4742
dne 4743
intro 4744
mp 1546 4710 4745
intro 4746
intro 4747
intro 4748
gen 4749
gen 4750
gen 4751
mp 1554 4547 4752
intro 4753
mp 989 1886 1886
mp 990 4755 1886
intro 4756
mp 998 4757 4343
intro 4758
mp 985 4759 4351
intro 4760
mp 1001 4761 4359
intro 4762
mp 928 4763 4367
intro 4764
mp 1004 4765 4375
intro 4766
mp 926 4767 4383
intro 4768
mp 1007 4769 1886
intro 4770
intro 4771
intro 4772
gen 4773
gen 4774
gen 4775
gen 4776
mp 1520 4754 4777
intro 4778
intro 4536
gen 4780
intro 4781
gen 4782
gen 4783
gen 4784
gen 4785
mp 1515 4779 4786
intro 4787
* 5 17
= 4789 127
imp 1454 1317
imp 4791 89
imp 4792 89
imp 250 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
= 308 1399
imp 4802 89
all 4803
imp 4804 89
+ 1404 127
= 17 4806
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
imp 4805 4811
imp 4812 89
imp 4813 89
imp 1619 4814
imp 4815 89
imp 4816 89
imp 250 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 1630 104
imp 4825 4826
= 308 2326
imp 4828 89
all 4829
imp 4830 89
+ 2331 127
= 17 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4831 4837
imp 4838 89
imp 4839 89
imp 2323 4840
imp 4841 89
imp 4842 89
imp 250 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 2351 104
imp 4851 4852
all 4853
imp 2493 1216
imp 4855 89
imp 4856 89
imp 250 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 2504 104
imp 4865 4866
all 4867
all 4868
spec 1232 270 1886
spec 4869 112 4870
spec 4854 1 4871
spec 4827 5 4872
mp 1478 4873 1886
mp 4801 4874 1886
subst 1631 1 5 4875 1886
intro 4876
mp 1480 1886 1886
intro 4878
intro 4879
mp 1482 1886 4880
intro 4881
dne 4882
mp 1480 4877 4883
intro 4884
mp 1478 1886 1886
intro 4886
intro 4887
mp 1482 1886 4888
intro 4889
dne 4890
mp 1478 4885 4891
intro 4892
mp 1483 4893 1886
mp 4790 1886 4894
intro 4895
gen 4896
mp 1485 1886 4897
intro 4898
dne 4899
intro 4900
mp 1493 1886 1886
intro 4902
intro 4903
mp 1495 1886 4904
intro 4905
dne 4906
mp 1493 4901 4907
intro 4908
mp 1486 1886 1886
intro 4910
intro 4911
mp 1495 1886 4912
intro 4913
dne 4914
mp 1486 4909 4915
intro 4916
mp 1496 1886 1886
intro 4918
intro 4919
mp 1498 1886 4920
intro 4921
dne 4922
mp 1496 4917 4923
intro 4924
mp 1451 1886 1886
intro 4926
intro 4927
mp 1498 1886 4928
intro 4929
dne 4930
mp 1451 4925 4931
intro 4932
mp 1499 1886 1886
intro 4934
intro 4935
mp 1501 1886 4936
intro 4937
dne 4938
mp 1499 4933 4939
intro 4940
mp 1450 1886 1886
intro 4942
intro 4943
mp 1501 1886 4944
intro 4945
dne 4946
mp 1450 4941 4947
intro 4948
mp 1502 4949 1886
intro 4950
intro 4951
gen 4952
gen 4953
gen 4954
gen 4955
gen 4956
mp 1509 4788 4957
intro 4958
imp 1381 89
all 4960
imp 772 1616
all 4962
all 4963
imp 4964 866
imp 4965 89
imp 4966 89
imp 250 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
spec 1111 127 1886
spec 4978 5 4979
imp 4563 89
all 4981
imp 772 2320
all 4983
all 4984
imp 4985 866
imp 4986 89
imp 4987 89
imp 250 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
spec 1111 270 1886
spec 4999 127 5000
* 17 613
* 5002 1
= 5003 270
imp 5004 89
all 5005
imp 5006 89
* 17 112
= 5003 5008
imp 5009 89
all 5010
imp 5011 89
* 112 779
* 5013 1
= 5014 148
imp 5015 89
all 5016
imp 5017 89
imp 5018 2515
imp 990 5019
* 146 1
* 127 5
= 5021 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 1116
imp 1077 5027
all 5028
spec 1345 5 1886
spec 5029 606 5030
spec 5020 17 5031
= 270 1
subst 1022 5 0 1886 4230
spec 49 17 1886
subst 4233 0 5 5034 5035
= 1 5008
refl 4789
law 5038
subst 5037 4789 127 1886 5039
subst 5033 4789 0 5036 5040
mp 1598 1886 5041
intro 5042
mp 1844 5032 5043
= 5014 5
imp 5045 89
all 5046
imp 5047 89
subst 5048 127 4789 5040 1886
mp 5012 5044 5049
mp 2367 1886 5050
intro 5051
= 5003 5
imp 5053 89
all 5054
imp 5055 89
= 5014 17
imp 5057 89
all 5058
imp 5059 89
imp 1116 5048
imp 5060 5061
* 127 812
* 5063 1
= 5064 17
imp 5065 89
all 5066
imp 5067 89
= 5064 5
imp 5069 89
all 5070
imp 5071 89
imp 1116 5072
imp 5068 5073
all 5074
spec 1120 1122 1886
spec 5075 1 5076
spec 5062 127 5077
= 169 2324
imp 5079 89
all 5080
imp 5081 89
imp 5082 1616
all 5083
all 5084
s 5063
+ 5086 1
s 878
* 5088 5
s 5089
= 5087 5090
imp 5091 89
all 5092
imp 5093 89
* 1 5090
+ 5095 5063
= 17 5096
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
imp 5094 5101
imp 5102 89
imp 5103 89
imp 5085 5104
imp 5105 89
imp 5106 89
imp 250 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
= 308 606
imp 5116 89
all 5117
imp 5118 89
= 2832 613
imp 5120 89
all 5121
imp 5122 89
= 169 3460
imp 5124 89
all 5125
imp 5126 89
imp 5127 2320
all 5128
all 5129
* 270 1351
s 5131
+ 5132 1
s 1397
* 5134 5
s 5135
= 5133 5136
imp 5137 89
all 5138
imp 5139 89
* 1 5136
+ 5141 5131
= 17 5142
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
imp 5140 5147
imp 5148 89
imp 5149 89
imp 5130 5150
imp 5151 89
imp 5152 89
imp 250 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 4590 5048
imp 5161 5162
imp 5123 5163
+ 878 1
= 5165 779
imp 5166 89
all 5167
imp 5168 89
= 169 3526
imp 5170 89
all 5171
imp 5172 89
imp 5173 2445
all 5174
all 5175
s 2324
* 5177 5
s 5178
= 308 5179
imp 5180 89
all 5181
imp 5182 89
* 1 5179
+ 5184 127
= 17 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
imp 5183 5190
imp 5191 89
imp 5192 89
imp 5176 5193
imp 5194 89
imp 5195 89
imp 250 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 4617 1116
imp 5204 5205
imp 5169 5206
all 5207
+ 1397 1
= 5209 112
imp 5210 89
all 5211
imp 5212 89
s 1600
= 169 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 2555
all 5219
all 5220
s 3460
* 5222 5
s 5223
= 308 5224
imp 5225 89
all 5226
imp 5227 89
* 1 5224
+ 5229 127
= 17 5230
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 5228 5235
imp 5236 89
imp 5237 89
imp 5221 5238
imp 5239 89
imp 5240 89
imp 250 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 2610 1116
imp 5249 5250
imp 5213 5251
all 5252
all 5253
imp 1298 3621
all 5255
all 5256
imp 5257 1317
imp 5258 89
imp 5259 89
imp 250 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 3680 1116
imp 5268 5269
imp 132 5270
all 5271
all 5272
all 5273
spec 1335 606 1886
spec 5274 397 5275
spec 5254 270 5276
spec 5208 1122 5277
spec 5164 1 5278
= 1592 127
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
spec 3952 112 3953
mp 5284 5285 1886
mp 5119 5279 5286
imp 3138 1317
imp 5288 89
imp 5289 89
imp 250 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
* 112 1351
s 5299
+ 5300 1
= 5301 5136
imp 5302 89
all 5303
imp 5304 89
+ 5141 5299
= 17 5306
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 5305 5311
imp 5312 89
imp 5313 89
imp 5130 5314
imp 5315 89
imp 5316 89
imp 250 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 3434 5325
imp 772 2445
all 5327
all 5328
imp 5329 866
imp 5330 89
imp 5331 89
imp 250 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 882 2445
all 5341
all 5342
* 112 1600
s 5344
+ 5345 1
= 5346 891
imp 5347 89
all 5348
imp 5349 89
+ 896 5344
= 17 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 5350 5356
imp 5357 89
imp 5358 89
imp 5343 5359
imp 5360 89
imp 5361 89
imp 250 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5340 5370
all 5371
spec 919 606 1886
spec 5372 112 5373
spec 5326 5 5374
mp 5298 5375 1886
mp 5115 5287 5376
mp 4563 5377 1886
mp 5056 5078 5378
spec 4591 1 1886
mp 4563 5380 1886
mp 466 5379 5381
mp 5007 5052 5382
intro 5383
imp 3434 1631
spec 5385 5 1886
mp 5298 5386 1886
mp 4790 5384 5387
mp 89 1886 5388
intro 5389
gen 5390
mp 4982 5001 5391
intro 5392
dne 5393
mp 89 1886 5394
intro 5395
gen 5396
mp 4961 4980 5397
intro 5398
dne 5399
intro 5400
dne 5401
intro 5402
mp 1431 1886 5403
imp 3149 89
all 5405
spec 4999 17 5000
= 70 270
imp 5408 89
all 5409
imp 5410 89
= 991 17
imp 5412 89
all 5413
imp 5414 89
imp 1116 995
imp 5415 5416
all 5417
spec 1120 5 1886
spec 5418 1 5419
spec 1118 127 5420
imp 4552 4840
imp 5422 89
imp 5423 89
imp 250 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
= 2293 270
imp 5433 89
all 5434
imp 5435 89
= 2832 3462
imp 5437 89
all 5438
imp 5439 89
+ 3467 270
= 17 5441
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
imp 5440 5446
imp 5447 89
imp 5448 89
imp 4579 5449
imp 5450 89
imp 5451 89
imp 250 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 3434 1081
imp 5460 5461
imp 5436 5462
= 2421 606
imp 5464 89
all 5465
imp 5466 89
= 308 3528
imp 5468 89
all 5469
imp 5470 89
+ 3533 127
= 17 5472
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
imp 5471 5477
imp 5478 89
imp 5479 89
imp 4606 5480
imp 5481 89
imp 5482 89
imp 250 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 2303 2445
all 5492
all 5493
imp 5494 2340
imp 5495 89
imp 5496 89
imp 250 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 1116
imp 5491 5506
imp 5467 5507
all 5508
= 2533 112
imp 5510 89
all 5511
imp 5512 89
= 169 2429
imp 5514 89
all 5515
imp 5516 89
imp 5517 2555
all 5518
all 5519
* 5214 5
s 5521
= 308 5522
imp 5523 89
all 5524
imp 5525 89
* 1 5522
+ 5527 127
= 17 5528
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
imp 5526 5533
imp 5534 89
imp 5535 89
imp 5520 5536
imp 5537 89
imp 5538 89
imp 250 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 5250
imp 5513 5548
all 5549
all 5550
spec 5274 270 5275
spec 5551 112 5552
spec 5509 5 5553
spec 5463 1 5554
mp 5283 5555 1886
mp 5432 5556 1886
mp 3149 5557 1886
mp 1116 5421 5558
spec 464 17 1886
spec 5385 1 1886
mp 3149 5561 1886
mp 1480 5560 5562
intro 5563
mp 466 5559 5564
mp 5411 1886 5565
intro 5566
gen 5567
mp 5406 5407 5568
intro 5569
dne 5570
intro 5571
gen 5572
intro 5573
mp 1432 5404 5574
intro 5575
intro 5576
intro 5577
intro 5578
intro 5579
gen 5580
gen 5581
gen 5582
gen 5583
gen 5584
mp 1444 4959 5585
intro 5586
spec 357 1 1886
= 127 193
imp 5589 89
all 5590
spec 198 112 1886
mp 1077 5592 1886
= 148 17
* 148 193
= 5595 220
* 146 193
* 112 193
= 5597 5598
= 146 112
imp 5599 5600
* 1256 193
= 5602 221
= 1256 5
imp 5603 5604
all 5605
spec 229 148 1886
spec 5606 17 5607
spec 5601 1 5608
= 5021 355
* 146 270
= 5611 1
* 127 112
* 5613 5
* 17 127
* 270 127
* 5616 17
= 5617 1
* 1 270
= 1384 5619
spec 66 127 1886
spec 5620 17 5621
subst 5618 146 5615 5622 1886
* 5 2987
= 1 5617
* 2987 5
* 127 270
* 5627 17
= 5628 1
* 5 127
* 112 5630
* 17 270
* 127 5632
= 5633 1
* 5 112
* 5635 127
* 5615 1
* 17 991
= 5637 5638
* 148 1
* 112 59
= 5640 5641
all 5642
spec 86 5 1886
spec 5643 112 5644
spec 5639 127 5645
* 148 127
= 5611 5619
= 991 3488
spec 66 112 1886
spec 5649 5 5650
refl 5647
law 5652
subst 5648 148 5635 5651 5653
= 1 5611
* 127 70
= 5021 5656
* 270 5
* 5658 1
* 270 59
= 5659 5660
all 5661
spec 86 112 1886
spec 5662 5 5663
spec 5657 127 5664
subst 5655 5647 5631 5665 5653
subst 5634 5647 5636 5654 5666
subst 5634 5636 5624 5646 5667
* 112 5022
* 270 17
* 127 5670
= 5671 991
spec 5620 5 5621
refl 5669
law 5674
subst 5672 5022 5630 5673 5675
* 5627 1
* 127 1384
= 5677 5678
spec 5662 127 5663
spec 5679 5 5680
subst 5629 5669 5631 5676 5681
subst 5629 5631 5624 5668 5682
= 5617 1479
spec 5620 112 5621
refl 5614
law 5686
subst 5684 5613 2987 5685 5687
subst 5618 5626 5624 5683 5688
subst 5625 5614 5624 5689 5687
subst 5612 5636 5624 5646 5654
subst 5612 5624 5614 5690 5691
subst 5612 5614 5615 5623 5692
subst 5610 127 193 1886 5693
mp 5596 5609 5694
mp 5594 1886 5695
intro 5696
gen 5697
mp 5591 5593 5698
intro 5699
dne 5700
mp 1113 5588 5701
intro 5702
mp 359 1886 5703
intro 5704
gen 5705
mp 1340 1886 5706
intro 5707
dne 5708
intro 5709
intro 5710
gen 5711
gen 5712
gen 5713
mp 1346 5587 5714
intro 5715
spec 4999 1 5000
= 2832 1399
imp 5718 89
all 5719
imp 5720 89
+ 1404 270
= 17 5722
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 5721 5727
imp 5728 89
imp 5729 89
imp 1619 5730
imp 5731 89
imp 5732 89
imp 250 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
* 606 112
s 5742
+ 5743 1
= 5744 1399
imp 5745 89
all 5746
imp 5747 89
+ 1404 5742
= 17 5749
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
imp 5748 5754
imp 5755 89
imp 5756 89
imp 1619 5757
imp 5758 89
imp 5759 89
imp 250 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
* 613 127
s 5769
+ 5770 1
= 5771 2326
imp 5772 89
all 5773
imp 5774 89
+ 2331 5769
= 17 5776
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
imp 5775 5781
imp 5782 89
imp 5783 89
imp 2323 5784
imp 5785 89
imp 5786 89
imp 250 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
= 5022 1
imp 2351 5796
imp 5795 5797
= 308 3462
imp 5799 89
all 5800
imp 5801 89
+ 3467 127
= 17 5803
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
imp 5802 5808
imp 5809 89
imp 5810 89
imp 3459 5811
imp 5812 89
imp 5813 89
imp 250 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 3487 104
imp 5822 5823
all 5824
imp 2599 1216
imp 5826 89
imp 5827 89
imp 250 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 2610 104
imp 5836 5837
all 5838
all 5839
spec 1232 606 1886
spec 5840 127 5841
spec 5825 355 5842
spec 5798 17 5843
imp 605 2320
all 5845
all 5846
* 397 5
s 5848
= 5771 5849
imp 5850 89
all 5851
imp 5852 89
* 1 5849
+ 5854 5769
= 17 5855
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 5853 5860
imp 5861 89
imp 5862 89
imp 5847 5863
imp 5864 89
imp 5865 89
imp 250 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
+ 1600 613
= 169 5875
imp 5876 89
all 5877
imp 5878 89
imp 5879 2320
all 5880
all 5881
* 613 112
s 5883
+ 5884 1
+ 812 270
s 5886
* 5887 5
s 5888
= 5885 5889
imp 5890 89
all 5891
imp 5892 89
* 1 5889
+ 5894 5883
= 17 5895
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 5893 5900
imp 5901 89
imp 5902 89
imp 5882 5903
imp 5904 89
imp 5905 89
imp 250 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 2394 5914
+ 2304 606
= 169 5916
imp 5917 89
all 5918
imp 5919 89
imp 5920 2445
all 5921
all 5922
* 779 112
s 5924
+ 5925 1
+ 1351 127
s 5927
* 5928 5
s 5929
= 5926 5930
imp 5931 89
all 5932
imp 5933 89
* 1 5930
+ 5935 5924
= 17 5936
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 5934 5941
imp 5942 89
imp 5943 89
imp 5923 5944
imp 5945 89
imp 5946 89
imp 250 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5340 5955
all 5956
= 5165 2326
imp 5958 89
all 5959
imp 5960 89
+ 2331 606
= 17 5962
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 5961 5967
imp 5968 89
imp 5969 89
imp 4552 5970
imp 5971 89
imp 5972 89
imp 250 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 772 2555
all 5982
all 5983
imp 5984 866
imp 5985 89
imp 5986 89
imp 250 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
+ 2429 606
= 169 5996
imp 5997 89
all 5998
imp 5999 89
imp 6000 2555
all 6001
all 6002
+ 1600 127
s 6004
* 6005 5
s 6006
= 1258 6007
imp 6008 89
all 6009
imp 6010 89
* 1 6007
+ 6012 1256
= 17 6013
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
imp 6011 6018
imp 6019 89
imp 6020 89
imp 6003 6021
imp 6022 89
imp 6023 89
imp 250 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 5995 6032
all 6033
all 6034
imp 4590 6035
imp 772 3621
all 6037
all 6038
imp 6039 866
imp 6040 89
imp 6041 89
imp 250 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 1252 3621
all 6051
all 6052
imp 6053 1276
imp 6054 89
imp 6055 89
imp 250 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6050 6064
all 6065
all 6066
imp 5340 6067
all 6068
spec 1293 606 1886
spec 6069 270 6070
spec 6036 112 6071
mp 5981 6072 1886
spec 5957 5 6073
spec 5915 1 6074
mp 4975 6075 1886
subst 5874 569 127 1886 6076
mp 5768 5844 6077
mp 5741 6078 1886
= 355 355
= 991 5022
imp 6081 89
spec 6082 1 1886
refl 355
law 6084
mp 6080 6083 6085
intro 6086
subst 1388 355 17 6079 6087
mp 2249 1886 6088
intro 6089
gen 6090
mp 4977 5717 6091
intro 6092
dne 6093
mp 359 1886 6094
intro 6095
gen 6096
mp 131 1886 6097
intro 6098
dne 6099
intro 6100
intro 6101
intro 6102
gen 6103
gen 6104
gen 6105
gen 6106
gen 6107
mp 1336 5716 6108
intro 6109
imp 882 948
all 6111
all 6112
imp 6113 1180
imp 6114 89
imp 6115 89
imp 250 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
+ 779 878
= 169 6125
imp 6126 89
all 6127
imp 6128 89
imp 6129 948
all 6130
all 6131
+ 606 307
s 6133
* 6134 5
s 6135
= 1258 6136
imp 6137 89
all 6138
imp 6139 89
* 1 6136
+ 6141 1256
= 17 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 6140 6147
imp 6148 89
imp 6149 89
imp 6132 6150
imp 6151 89
imp 6152 89
imp 250 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6124 6161
all 6162
imp 1289 6163
all 6164
imp 2652 1153
imp 6166 89
imp 6167 89
imp 250 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
+ 613 0
= 169 6177
imp 6178 89
all 6179
imp 6180 89
imp 6181 1051
all 6182
all 6183
s 5613
+ 6185 1
+ 270 0
s 6187
* 6188 5
s 6189
= 6186 6190
imp 6191 89
all 6192
imp 6193 89
* 1 6190
+ 6195 5613
= 17 6196
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
imp 6194 6201
imp 6202 89
imp 6203 89
imp 6184 6204
imp 6205 89
imp 6206 89
imp 250 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6176 6215
all 6216
ind 1289
+ 779 0
= 169 6219
imp 6220 89
all 6221
imp 6222 89
imp 6223 948
all 6224
all 6225
+ 606 0
s 6227
* 6228 5
s 6229
= 754 6230
imp 6231 89
all 6232
imp 6233 89
* 1 6230
+ 6235 112
= 17 6236
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
imp 6234 6241
imp 6242 89
imp 6243 89
imp 6226 6244
imp 6245 89
imp 6246 89
imp 250 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
= 1 69
= 70 17
imp 2238 1020
spec 1166 112 1886
spec 6258 1 6259
mp 6176 6260 1886
subst 1837 1 51 6261 2934
spec 53 5 1886
subst 6257 51 1 6262 6263
refl 59
law 6265
subst 6256 59 5 6264 6266
imp 605 948
all 6268
all 6269
= 2832 5849
imp 6271 89
all 6272
imp 6273 89
+ 5854 270
= 17 6275
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
imp 6274 6280
imp 6281 89
imp 6282 89
imp 6270 6283
imp 6284 89
imp 6285 89
imp 250 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
+ 17 0
+ 112 0
= 1 6296
add0 17
law 6298
refl 6295
law 6300
subst 6297 6295 17 6299 6301
subst 6294 17 6295 6302 1886
subst 6255 5 59 6267 6303
intro 6304
gen 6305
mp 6217 6218 6306
= 5 5619
imp 6308 89
imp 1381 6309
imp 6310 89
imp 6311 89
all 6312
= 169 1397
imp 6314 89
all 6315
imp 6316 89
imp 6317 1367
all 6318
all 6319
s 652
* 6321 5
s 6322
= 754 6323
imp 6324 89
all 6325
imp 6326 89
* 1 6323
+ 6328 112
= 17 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 6327 6334
imp 6335 89
imp 6336 89
imp 6320 6337
imp 6338 89
imp 6339 89
imp 250 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
* 1 606
= 5 6349
imp 6350 89
imp 3149 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 6348 6356
imp 882 1616
all 6358
all 6359
imp 6360 1180
imp 6361 89
imp 6362 89
imp 250 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
* 1 613
= 5 6372
imp 6373 89
imp 2394 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
imp 6371 6379
all 6380
spec 1202 127 1886
spec 6381 5 6382
spec 6357 1 6383
mp 6124 6384 1886
+ 812 1397
= 169 6386
imp 6387 89
all 6388
imp 6389 89
imp 6390 1367
all 6391
all 6392
* 606 127
s 6394
+ 6395 1
+ 613 652
s 6397
* 6398 5
s 6399
= 6396 6400
imp 6401 89
all 6402
imp 6403 89
* 1 6400
+ 6405 6394
= 17 6406
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
imp 6404 6411
imp 6412 89
imp 6413 89
imp 6393 6414
imp 6415 89
imp 6416 89
imp 250 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
+ 1351 2324
= 169 6426
imp 6427 89
all 6428
imp 6429 89
imp 6430 1616
all 6431
all 6432
s 6125
* 6434 5
s 6435
= 754 6436
imp 6437 89
all 6438
imp 6439 89
* 1 6436
+ 6441 112
= 17 6442
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
imp 6440 6447
imp 6448 89
imp 6449 89
imp 6433 6450
imp 6451 89
imp 6452 89
imp 250 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
* 355 270
* 5022 606
= 6463 1
* 112 5619
* 127 1122
= 6466 991
subst 1022 5 5619 1886 4230
refl 6465
law 6469
subst 6467 5619 5 6468 6470
* 1 886
= 1 6466
= 6466 1
* 1192 270
* 5630 1
* 5 991
= 6476 6477
spec 86 1 1886
spec 85 112 6479
spec 6478 270 6480
= 6463 6349
spec 5649 1 5650
refl 6462
law 6484
subst 6482 355 1192 6483 6485
= 1 6463
* 5022 1
* 127 59
= 6488 6489
spec 5662 1 5663
spec 6490 270 6491
subst 6487 6462 6465 6492 6485
subst 6474 6462 6475 6486 6493
subst 6474 6475 6472 6481 6494
subst 6473 6465 6472 6495 6470
subst 6464 6475 6472 6481 6486
subst 6464 6472 6465 6496 6497
subst 6464 6465 148 6471 6498
imp 605 1616
all 6500
all 6501
* 5769 812
s 6503
+ 6504 1
= 6505 5849
imp 6506 89
all 6507
imp 6508 89
+ 5854 6503
= 17 6510
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
imp 6509 6515
imp 6516 89
imp 6517 89
imp 6502 6518
imp 6519 89
imp 6520 89
imp 250 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
s 133
+ 127 168
+ 270 112
s 6532
= 6533 1
+ 17 127
+ 51 6535
+ 270 397
= 1 6537
= 6537 1
+ 51 17
+ 127 6540
+ 51 112
+ 270 6542
= 6543 1
+ 51 133
+ 51 6532
= 6546 313
+ 1 270
= 1445 6548
spec 15 127 1886
spec 6549 17 6550
refl 6545
law 6552
subst 6547 133 6535 6551 6553
+ 270 313
+ 51 1445
= 6555 6556
+ 606 8
+ 5 1592
= 6558 6559
all 6560
spec 34 127 1886
spec 6561 51 6562
spec 6557 17 6563
subst 6544 6545 6536 6554 6564
= 6537 1445
= 397 1
+ 17 51
+ 1 112
= 113 6569
spec 15 17 1886
spec 6570 51 6571
+ 112 51
= 1 6573
= 6573 1
s 6295
s 6296
= 6577 193
refl 6576
law 6579
subst 6578 6295 17 6299 6580
addS 17 0
law 6582
subst 6575 6576 168 6581 6583
refl 6568
law 6585
subst 6574 6568 168 6584 6586
subst 6567 6568 6540 6572 6587
refl 6531
law 6589
subst 6566 168 6540 6588 6590
subst 6539 6541 6536 6565 6591
subst 6538 6531 6536 6592 6590
+ 6535 51
+ 112 270
+ 6595 51
= 6596 1
+ 51 127
+ 17 6598
+ 112 313
+ 51 113
= 6600 6601
+ 127 8
+ 5 128
= 6603 6604
all 6605
spec 34 17 1886
spec 6606 51 6607
spec 6602 127 6608
+ 127 51
+ 17 6610
+ 270 51
+ 112 6612
= 6613 113
spec 6549 51 6550
refl 6611
law 6616
subst 6614 6610 6598 6615 6617
+ 6595 1
+ 112 1445
= 6619 6620
+ 127 5
+ 6622 1
= 6623 6603
all 6624
spec 23 17 1886
spec 6625 127 6626
spec 6621 51 6627
subst 6597 6611 6599 6618 6628
subst 6597 6599 6536 6609 6629
s 6535
= 1 6596
+ 6535 0
s 6633
+ 6595 0
s 6635
= 6636 193
add0 6535
law 6638
refl 6634
law 6640
subst 6637 6633 6535 6639 6641
addS 6535 0
law 6643
subst 6597 6634 6631 6642 6644
refl 6594
law 6646
subst 6632 6594 6631 6645 6647
= 6533 193
refl 6530
law 6650
subst 6649 133 6535 6551 6651
subst 6534 6631 6594 6648 6652
subst 6534 6594 6536 6630 6653
subst 6534 6536 6531 6593 6654
+ 812 613
= 169 6656
imp 6657 89
all 6658
imp 6659 89
imp 6660 1367
all 6661
all 6662
+ 613 270
s 6664
* 6665 5
s 6666
= 5744 6667
imp 6668 89
all 6669
imp 6670 89
* 1 6667
+ 6672 5742
= 17 6673
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
imp 6671 6678
imp 6679 89
imp 6680 89
imp 6663 6681
imp 6682 89
imp 6683 89
imp 250 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
+ 1351 779
= 169 6693
imp 6694 89
all 6695
imp 6696 89
imp 6697 1616
all 6698
all 6699
s 1248
* 6701 5
s 6702
= 754 6703
imp 6704 89
all 6705
imp 6706 89
* 1 6703
+ 6708 112
= 17 6709
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 6707 6714
imp 6715 89
imp 6716 89
imp 6700 6717
imp 6718 89
imp 6719 89
imp 250 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
s 6693
= 169 6729
imp 6730 89
all 6731
imp 6732 89
imp 6733 1616
all 6734
all 6735
* 112 812
s 6737
+ 6738 1
s 6701
* 6740 5
s 6741
= 6739 6742
imp 6743 89
all 6744
imp 6745 89
* 1 6742
+ 6747 6737
= 17 6748
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 6746 6753
imp 6754 89
imp 6755 89
imp 6736 6756
imp 6757 89
imp 6758 89
imp 250 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6728 6767
imp 882 2320
all 6769
all 6770
= 5301 891
imp 6772 89
all 6773
imp 6774 89
+ 896 5299
= 17 6776
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
imp 6775 6781
imp 6782 89
imp 6783 89
imp 6771 6784
imp 6785 89
imp 6786 89
imp 250 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 4996 6795
all 6796
spec 919 270 1886
spec 6797 133 6798
spec 6768 355 6799
= 5885 6703
imp 6801 89
all 6802
imp 6803 89
+ 6708 5883
= 17 6805
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
imp 6804 6810
imp 6811 89
imp 6812 89
imp 6700 6813
imp 6814 89
imp 6815 89
imp 250 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 3149 6824
spec 6825 1 1886
mp 1381 6826 1886
mp 6692 6800 6827
subst 6529 6530 6531 6655 6828
subst 6461 6462 148 6499 6829
intro 6830
mp 6308 1886 1886
intro 6832
intro 6833
mp 6310 1886 6834
intro 6835
dne 6836
mp 6308 6831 6837
intro 6838
mp 1381 1886 1886
intro 6840
intro 6841
mp 6310 1886 6842
intro 6843
dne 6844
mp 1381 6839 6845
intro 6846
mp 6311 6847 1886
mp 6425 1886 6848
intro 6849
gen 6850
mp 6313 6385 6851
intro 6852
dne 6853
intro 6854
gen 6855
intro 6856
gen 6857
mp 6165 6307 6858
intro 6859
gen 6860
gen 6861
gen 6862
mp 1294 6110 6863
intro 6864
imp 6317 1051
all 6866
all 6867
= 308 6323
imp 6869 89
all 6870
imp 6871 89
+ 6328 127
= 17 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6872 6878
imp 6879 89
imp 6880 89
imp 6868 6881
imp 6882 89
imp 6883 89
imp 250 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 6868 6337
imp 6893 89
imp 6894 89
imp 250 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 6903 104
imp 6892 6904
all 6905
all 6906
imp 1231 6907
all 6908
imp 254 862
all 6910
all 6911
= 308 237
imp 6913 89
all 6914
imp 6915 89
+ 242 127
= 17 6917
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 6916 6922
imp 6923 89
imp 6924 89
imp 6912 6925
imp 6926 89
imp 6927 89
imp 250 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6912 1153
imp 6937 89
imp 6938 89
imp 250 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6947 104
imp 6936 6948
all 6949
all 6950
ind 1231
= 17 1
imp 6176 1020
spec 1166 17 1886
spec 6954 1 6955
mp 6947 6956 1886
subst 1837 1 51 6957 2934
spec 6954 5 6955
mp 6936 6959 1886
subst 6953 51 1 6958 6960
intro 6961
intro 6962
gen 6963
gen 6964
mp 6951 6952 6965
= 17 3488
imp 6967 89
imp 2055 6968
imp 6969 89
imp 6970 89
all 6971
imp 5082 948
all 6973
all 6974
= 754 5090
imp 6976 89
all 6977
imp 6978 89
+ 5095 112
= 17 6980
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
imp 6979 6985
imp 6986 89
imp 6987 89
imp 6975 6988
imp 6989 89
imp 6990 89
imp 250 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
imp 1424 6309
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 6999 7004
imp 882 1367
all 7006
all 7007
imp 7008 1180
imp 7009 89
imp 7010 89
imp 250 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 1675 6351
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7019 7024
all 7025
spec 1202 112 1886
spec 7026 17 7027
spec 7005 5 7028
mp 6892 7029 1886
= 17 5619
imp 7031 89
imp 1424 7032
imp 7033 89
imp 7034 89
all 7035
= 308 5090
imp 7037 89
all 7038
imp 7039 89
+ 5095 127
= 17 7041
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
imp 7040 7046
imp 7047 89
imp 7048 89
imp 6975 7049
imp 7050 89
imp 7051 89
imp 250 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 5127 1367
all 7061
all 7062
= 754 5136
imp 7064 89
all 7065
imp 7066 89
+ 5141 112
= 17 7068
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 7067 7073
imp 7074 89
imp 7075 89
imp 7063 7076
imp 7077 89
imp 7078 89
imp 250 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 4563 6351
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7087 7092
spec 6381 112 6382
spec 7093 5 7094
mp 7060 7095 1886
* 17 606
= 7097 1
mp 7031 1886 1886
intro 7099
intro 7100
mp 7033 1886 7101
intro 7102
dne 7103
refl 17
law 7105
subst 1749 17 5619 7104 7106
= 7097 6349
imp 1396 4814
imp 7109 89
imp 7110 89
imp 250 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
= 2832 2326
imp 7120 89
all 7121
imp 7122 89
+ 2331 270
= 17 7124
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
imp 7123 7129
imp 7130 89
imp 7131 89
imp 4552 7132
imp 7133 89
imp 7134 89
imp 250 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
imp 4563 6953
imp 7143 7144
imp 4579 5811
imp 7146 89
imp 7147 89
imp 250 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 4590 104
imp 7156 7157
all 7158
spec 7159 5 1886
spec 7145 1 7160
= 112 271
imp 7162 89
imp 7119 7163
mp 7119 1886 1886
intro 7165
intro 7166
mp 7164 1886 7167
intro 7168
dne 7169
mp 7119 7161 7170
mp 1424 1886 1886
intro 7172
intro 7173
mp 7033 1886 7174
intro 7175
dne 7176
mp 1424 7171 7177
refl 271
law 7179
subst 7108 5 1 7178 7180
subst 7098 5619 17 7107 7181
mp 7162 1886 1886
intro 7183
intro 7184
mp 7164 1886 7185
intro 7186
dne 7187
subst 3851 271 17 7182 7188
mp 3395 1886 7189
intro 7190
gen 7191
mp 7036 7096 7192
intro 7193
dne 7194
mp 37 1886 7195
intro 7196
gen 7197
mp 6972 7030 7198
intro 7199
dne 7200
intro 7201
intro 7202
gen 7203
gen 7204
intro 7205
gen 7206
mp 6909 6966 7207
gen 7208
mp 1233 6865 7209
intro 7210
imp 6972 89
= 112 5619
imp 7213 89
imp 1424 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
* 652 17
s 7220
= 7 7221
imp 7222 89
all 7223
imp 7224 89
* 1 7221
+ 7226 5
= 112 7227
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
imp 7225 7232
imp 7233 89
imp 7234 89
all 7235
= 270 262
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 260 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
all 7246
spec 434 5 1886
spec 7247 1 7248
spec 432 112 7249
= 127 6349
imp 7251 89
imp 4563 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
spec 7255 1 1886
= 127 243
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
imp 241 7263
imp 7264 89
= 606 262
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
imp 260 7270
imp 7271 89
= 606 940
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
imp 939 7277
imp 7278 89
imp 7272 7279
imp 1298 7280
all 7281
all 7282
= 169 1303
imp 7284 89
all 7285
imp 7286 89
+ 1308 17
= 127 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 7287 7293
imp 7294 89
imp 7295 89
imp 7283 7296
imp 7297 89
imp 7298 89
imp 7265 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
spec 1422 17 1886
s 2664
= 235 7306
imp 7307 89
all 7308
imp 7309 89
* 1 7306
+ 7311 51
= 112 7312
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 7310 7317
imp 7318 89
* 274 127
s 7320
= 1038 7321
imp 7322 89
all 7323
imp 7324 89
* 1 7321
+ 7326 1036
= 270 7327
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 7325 7332
imp 7333 89
imp 836 7334
imp 932 7335
all 7336
all 7337
imp 7338 7235
imp 7339 89
imp 7340 89
imp 7319 7341
imp 7342 89
spec 7302 5 1886
mp 7319 1886 1886
= 754 2324
imp 7346 89
all 7347
imp 7348 89
= 7 478
imp 7350 89
all 7351
imp 7352 89
* 1 478
+ 7354 5
= 606 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7353 7360
imp 7361 89
s 397
* 7363 270
s 7364
= 935 7365
imp 7366 89
all 7367
imp 7368 89
* 1 7365
+ 7370 933
= 606 7371
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
imp 7369 7376
imp 7377 89
imp 7362 7378
imp 7349 7379
* 274 606
s 7381
= 1354 7382
imp 7383 89
all 7384
imp 7385 89
* 1 7382
+ 7387 1352
= 613 7388
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
imp 7386 7393
imp 7394 89
imp 622 7395
imp 5127 7396
all 7397
spec 7398 5 1886
spec 7380 1 7399
= 2293 1397
imp 7401 89
all 7402
imp 7403 89
= 754 779
imp 7405 89
all 7406
imp 7407 89
= 2421 5
imp 7409 89
all 7410
imp 7411 89
= 754 5
imp 7413 89
all 7414
imp 7415 89
imp 7412 7416
imp 7408 7417
= 308 17
imp 7419 89
all 7420
imp 7421 89
= 308 5
imp 7423 89
all 7424
imp 7425 89
imp 108 7426
imp 7422 7427
all 7428
spec 125 6 1886
spec 7429 606 7430
spec 7418 878 7431
mp 932 7432 1886
spec 102 606 1886
mp 7404 7433 7434
mp 6317 7400 7435
mp 836 7436 1886
intro 7437
intro 7438
gen 7439
gen 7440
mp 7338 1886 7441
mp 7234 7442 1886
intro 7443
mp 7340 7345 7444
intro 7445
mp 7343 7344 7446
intro 7447
mp 7304 7305 7448
intro 7449
mp 1424 1886 7450
* 6321 17
s 7452
= 1124 7453
imp 7454 89
all 7455
imp 7456 89
* 1 7453
+ 7458 1122
= 112 7459
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 7457 7464
imp 7465 89
= 308 7453
imp 7467 89
all 7468
imp 7469 89
+ 7458 127
= 112 7471
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7470 7476
imp 7477 89
* 5088 112
s 7479
= 2832 7480
imp 7481 89
all 7482
imp 7483 89
* 1 7480
+ 7485 270
= 127 7486
imp 7487 89
all 7488
imp 7489 89
imp 7490 89
imp 7484 7491
imp 7492 89
= 7 7480
imp 7494 89
all 7495
imp 7496 89
+ 7485 5
= 127 7498
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
imp 7497 7503
imp 7504 89
imp 7505 3851
imp 7493 7506
* 5134 127
s 7508
= 169 7509
imp 7510 89
all 7511
imp 7512 89
* 1 7509
+ 7514 17
= 270 7515
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 7513 7520
imp 7521 89
= 7 7509
imp 7523 89
all 7524
imp 7525 89
+ 7514 5
= 270 7527
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
imp 7526 7532
imp 7533 89
imp 7534 104
imp 7522 7535
all 7536
= 169 478
imp 7538 89
all 7539
imp 7540 89
+ 7354 17
= 606 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7541 7547
imp 7548 89
imp 7362 104
imp 7549 7550
all 7551
all 7552
= 613 556
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
imp 554 7558
imp 7559 89
= 613 706
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 705 7565
imp 7566 89
imp 7567 104
imp 7560 7568
all 7569
all 7570
all 7571
spec 719 17 1886
spec 7572 5 7573
spec 7553 307 7574
spec 7537 112 7575
spec 7507 5619 7576
mp 7478 7577 1886
= 2832 652
imp 7579 89
all 7580
imp 7581 89
= 5165 878
imp 7583 89
all 7584
imp 7585 89
* 878 112
s 7587
= 7 7588
imp 7589 89
all 7590
imp 7591 89
* 1 7588
+ 7593 5
= 127 7594
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 7592 7599
imp 7600 89
= 849 7480
imp 7602 89
all 7603
imp 7604 89
+ 7485 847
= 127 7606
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 7605 7611
imp 7612 89
imp 7601 7613
imp 7586 7614
imp 6317 7335
all 7616
spec 7617 127 1886
spec 7615 1 7618
spec 92 307 1886
mp 7582 7619 7620
mp 7234 7621 1886
mp 7466 7578 7622
mp 7213 7451 7623
intro 7624
mp 7216 7258 7625
intro 7626
mp 7257 1886 7627
intro 7628
gen 7629
mp 7236 7250 7630
intro 7631
dne 7632
intro 7633
mp 1179 1886 1886
intro 7635
intro 7636
mp 1181 1886 7637
intro 7638
dne 7639
mp 1179 7634 7640
intro 7641
mp 885 1886 1886
intro 7643
intro 7644
mp 1181 1886 7645
intro 7646
dne 7647
mp 885 7642 7648
intro 7649
mp 1182 1886 1886
intro 7651
intro 7652
mp 1184 1886 7653
intro 7654
dne 7655
mp 1182 7650 7656
intro 7657
mp 250 1886 1886
intro 7659
intro 7660
mp 1184 1886 7661
intro 7662
dne 7663
mp 250 7658 7664
intro 7665
mp 1185 7666 1886
mp 7219 1886 7667
intro 7668
gen 7669
mp 1187 1886 7670
intro 7671
dne 7672
mp 7212 1886 7673
intro 7674
gen 7675
mp 1190 1886 7676
intro 7677
dne 7678
intro 7679
gen 7680
gen 7681
gen 7682
mp 1203 7211 7683
intro 7684
= 5 51
= 17 51
= 308 7306
imp 7688 89
all 7689
imp 7690 89
+ 7311 127
= 112 7692
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
imp 7691 7697
imp 7698 89
= 7 7306
imp 7700 89
all 7701
imp 7702 89
+ 7311 5
= 112 7704
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
imp 7703 7709
imp 7710 89
= 112 1
imp 7711 7712
imp 7699 7713
* 51 112
s 7715
= 169 7716
imp 7717 89
all 7718
imp 7719 89
* 1 7716
+ 7721 17
= 127 7722
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
imp 7720 7727
imp 7728 89
= 7 7716
imp 7730 89
all 7731
imp 7732 89
+ 7721 5
= 127 7734
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
imp 7733 7739
imp 7740 89
imp 7741 104
imp 7729 7742
all 7743
= 606 556
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
imp 554 7749
imp 7750 89
= 606 706
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
imp 705 7756
imp 7757 89
imp 7758 104
imp 7751 7759
all 7760
all 7761
all 7762
spec 719 5 1886
spec 7763 1 7764
spec 717 0 7765
spec 7744 17 7766
spec 7714 51 7767
mp 1152 7768 1886
mp 250 7769 1886
intro 7770
mp 1152 1886 1886
intro 7772
intro 7773
mp 1154 1886 7774
intro 7775
dne 7776
mp 1152 7771 7777
intro 7778
mp 1140 1886 1886
intro 7780
intro 7781
mp 1154 1886 7782
intro 7783
dne 7784
mp 1140 7779 7785
intro 7786
mp 1155 1886 1886
intro 7788
intro 7789
mp 1157 1886 7790
intro 7791
dne 7792
mp 1155 7787 7793
intro 7794
mp 1157 1886 7661
intro 7796
dne 7797
mp 250 7795 7798
intro 7799
mp 1158 7800 1886
mp 7687 1886 7801
intro 7802
gen 7803
mp 1160 1886 7804
intro 7805
dne 7806
mp 7686 1886 7807
intro 7808
gen 7809
mp 1163 1886 7810
intro 7811
dne 7812
intro 7813
gen 7814
gen 7815
mp 1167 7685 7816
intro 7817
= 1384 112
imp 7819 89
all 7820
imp 7821 89
= 6489 17
spec 7820 59 1886
* 270 69
= 7825 1
* 5670 5
= 7827 1
= 7827 64
refl 6488
law 7830
subst 7829 5022 112 1886 7831
subst 7828 355 17 1886 7832
= 1 7827
* 5670 1
* 270 70
= 7835 7836
* 606 5
* 7838 1
* 606 59
= 7839 7840
all 7841
spec 86 127 1886
spec 7842 5 7843
spec 7837 1 7844
subst 7834 6488 6489 7845 7831
subst 7826 6488 17 7833 7846
mp 7823 7824 7847
intro 7848
mp 7822 1886 7849
intro 7850
gen 7851
mp 358 1886 7852
intro 7853
dne 7854
mp 5415 1886 7855
intro 7856
gen 7857
mp 358 1886 7858
intro 7859
dne 7860
intro 7861
intro 7862
gen 7863
gen 7864
gen 7865
mp 1121 7818 7866
intro 7867
imp 1191 89
all 7869
imp 7870 89
imp 1110 7871
all 7872
imp 1164 89
all 7874
imp 7875 89
ind 1110
spec 7874 51 1886
mp 305 7878 3018
intro 7879
mp 7876 7877 7880
imp 6903 89
all 7882
imp 7883 89
spec 7882 1479 1886
* 112 606
s 7886
+ 7887 1
= 7888 6323
imp 7889 89
all 7890
imp 7891 89
+ 6328 7886
= 17 7893
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
imp 7892 7898
imp 7899 89
imp 7900 89
imp 6868 7901
imp 7902 89
imp 7903 89
imp 250 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
imp 1065 7912
* 112 613
s 7914
+ 7915 1
= 7916 891
imp 7917 89
all 7918
imp 7919 89
+ 896 7914
= 17 7921
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
imp 7920 7926
imp 7927 89
imp 7928 89
imp 6113 7929
imp 7930 89
imp 7931 89
imp 250 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
imp 1247 7940
all 7941
spec 919 17 1886
spec 7942 5 7943
spec 7913 1 7944
mp 877 7945 1886
mp 916 7885 7946
intro 7947
mp 7884 1886 7948
intro 7949
gen 7950
mp 1109 1886 7951
intro 7952
dne 7953
intro 7954
gen 7955
mp 7873 7881 7956
gen 7957
mp 1112 7868 7958
intro 7959
= 25 51
imp 7961 89
all 7962
imp 7963 89
imp 7964 1562
imp 6947 980
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 990 1858
imp 1019 7971
imp 7972 89
imp 7970 7973
imp 7974 89
imp 7975 89
imp 2224 7976
imp 7977 89
imp 7978 89
imp 7965 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
imp 1843 7984
imp 1852 1562
imp 7986 89
imp 7985 7987
imp 7988 89
spec 1103 0 1886
mp 1843 1886 1886
intro 7991
dne 7992
intro 7993
mp 7985 1886 7994
mp 7986 7995 2647
intro 7996
mp 7989 7990 7997
intro 7998
mp 1105 1886 7999
intro 8000
imp 1096 89
all 8002
spec 1014 1 1886
spec 1013 5 8004
imp 1940 89
all 8006
imp 8007 89
spec 8006 1 1886
mp 1097 1886 2678
dne 2086
intro 8011
mp 1099 8010 8012
intro 8013
mp 1102 8009 8014
intro 8015
mp 8008 1886 8016
intro 8017
gen 8018
mp 8003 8005 8019
intro 8020
dne 8021
mp 1105 1886 8022
intro 8023
mp 1852 8001 8024
intro 8025
dne 8026
gen 8027
gen 8028
mp 1107 7960 8029
intro 8030
imp 4712 89
spec 1014 5 1886
spec 8032 1 8033
imp 1742 89
all 8035
imp 8036 89
imp 1698 89
all 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
spec 8041 5 1886
spec 1724 1 1886
mp 1007 8045 1886
intro 8046
mp 1726 8044 8047
intro 8048
mp 8043 1886 8049
intro 8050
gen 8051
mp 1009 1886 8052
intro 8053
dne 8054
mp 8037 1886 8055
intro 8056
gen 8057
mp 1012 8034 8058
intro 8059
dne 8060
gen 8061
gen 8062
mp 1015 8031 8063
intro 8064
imp 334 8032
all 8066
all 8067
= 7 6
imp 8069 89
all 8070
imp 8071 89
= 7 168
imp 8073 89
all 8074
imp 8075 89
imp 8076 8032
imp 334 4715
all 8078
spec 8079 193 1886
spec 8077 1 8080
spec 92 193 1886
mp 8072 8081 8082
gen 8083
intro 8084
all 8077
imp 8067 8086
all 8087
= 7 0
imp 8089 89
all 8090
imp 8091 89
imp 8092 1013
all 8093
ind 8067
spec 181 1 1886
imp 97 186
imp 254 8097
= 754 17
imp 8099 89
all 8100
imp 8101 89
imp 108 7416
imp 8102 8103
all 8104
spec 125 193 1886
spec 8105 0 8106
spec 8098 1 8107
mp 8092 8108 1886
spec 97 1 1886
mp 97 8109 8110
mp 180 8096 8111
intro 8112
dne 8113
intro 8114
gen 8115
mp 8094 8095 8116
imp 1032 89
imp 925 1562
imp 2238 2057
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
imp 8124 2065
imp 8125 89
imp 8126 89
imp 8119 8127
imp 8128 89
imp 8129 89
imp 2223 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
spec 4711 0 1886
imp 1032 1562
imp 191 1562
= 64 5
imp 8139 89
imp 6176 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 192 1082
imp 1076 8146
imp 8147 89
imp 8145 8148
imp 8149 89
imp 8150 89
imp 8138 8151
imp 8152 89
imp 8153 89
imp 8137 8154
imp 8155 89
spec 8133 1 1886
mp 8137 1886 2647
mp 8138 1886 2647
imp 6912 294
imp 8160 89
imp 8161 89
imp 250 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 56 89
imp 8170 8171
imp 8172 89
spec 8143 51 1886
spec 305 17 1886
mp 8170 1886 8175
mp 56 8176 2986
intro 8177
mp 8173 8174 8178
intro 8179
mp 8145 1886 8180
mp 8147 8181 2679
intro 8182
mp 8150 8159 8183
intro 8184
mp 8153 8158 8185
intro 8186
mp 8156 8157 8187
intro 8188
mp 8135 8136 8189
intro 8190
mp 8032 1886 8191
intro 8192
imp 3042 89
all 8194
imp 8195 89
imp 3087 89
all 8197
imp 8198 89
imp 517 8199
spec 8200 1 1886
+ 237 1
= 8202 17
imp 8203 89
all 8204
imp 8205 89
= 7 237
imp 8207 89
all 8208
imp 8209 89
= 169 7306
imp 8211 89
all 8212
imp 8213 89
+ 7306 1
= 8215 5
imp 8216 89
all 8217
imp 8218 89
imp 8219 186
imp 8214 8220
s 55
spec 8105 8222 8106
spec 8221 5 8223
= 193 8222
= 6 1
imp 8226 186
spec 110 193 1886
spec 8227 8222 8228
= 1 237
= 237 1
+ 1 51
spec 15 1 1886
spec 14 51 8233
+ 5 51
= 1 8235
= 8235 1
+ 1 0
s 8238
+ 5 0
s 8240
= 8241 193
add0 1
law 8243
refl 8239
law 8245
subst 8242 8238 1 8244 8246
addS 1 0
law 8248
subst 8237 8239 193 8247 8249
refl 8232
law 8251
subst 8236 8232 193 8250 8252
= 237 193
refl 8222
law 8255
subst 8254 55 1 2986 8256
subst 8231 193 8232 8253 8257
subst 8231 8232 313 8234 8258
subst 8230 8222 313 8259 8256
subst 8226 8232 313 8234 8253
subst 8226 313 8222 8260 8261
mp 8225 8229 8262
mp 8210 8224 8263
+ 5022 1
= 8265 17
imp 8266 89
all 8267
imp 8268 89
= 8202 5022
imp 8270 89
all 8271
imp 8272 89
= 8215 5670
imp 8274 89
all 8275
imp 8276 89
+ 5670 1
= 8278 5
imp 8279 89
all 8280
imp 8281 89
imp 8282 8219
imp 8277 8283
+ 7716 1
= 8285 17
imp 8286 89
all 8287
imp 8288 89
= 8285 5
imp 8290 89
all 8291
imp 8292 89
imp 108 8293
imp 8289 8294
all 8295
spec 125 8222 1886
spec 8296 355 8297
spec 8284 5 8298
= 8215 5658
imp 8300 89
all 8301
imp 8302 89
imp 108 8303
imp 317 8304
imp 1350 8305
= 8215 7838
imp 8307 89
all 8308
imp 8309 89
imp 108 8310
imp 317 8311
imp 1641 8312
all 8313
= 8215 148
imp 8315 89
all 8316
imp 8317 89
imp 108 8318
imp 317 8319
imp 1076 8320
all 8321
all 8322
spec 329 51 1886
spec 8323 112 8324
spec 8314 1 8325
spec 8306 1 8326
imp 924 89
imp 3134 89
= 7 270
imp 8330 89
all 8331
imp 8332 89
imp 8329 8333
spec 336 112 1886
spec 8334 51 8335
mp 8328 8336 1886
mp 989 8327 8337
= 0 1
imp 8339 89
imp 8340 346
imp 97 8341
spec 210 0 1886
spec 8342 1 8343
mp 97 8344 8110
= 991 0
subst 1837 1 0 1886 2934
mul0 112
law 8348
subst 8346 0 1 8347 8349
= 1 5022
subst 8351 355 5 1886 6085
subst 6953 355 0 8350 8352
mp 925 1886 8353
intro 8354
subst 191 0 1 1886 2646
mp 191 8355 8356
intro 8357
mp 8340 8345 8358
mp 346 8338 8359
spec 92 1 1886
mp 92 8360 8361
mp 8273 8299 8362
imp 5796 8282
spec 110 355 1886
spec 8364 5 8365
mp 1078 8366 1886
mp 8269 8363 8367
mp 8206 8264 8368
mp 334 8201 8369
imp 3216 89
all 8371
imp 8372 89
imp 3269 89
all 8374
imp 8375 89
imp 2610 2506
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
imp 2471 2620
imp 2578 8382
imp 8383 89
imp 8381 8384
imp 8385 89
imp 8386 89
imp 2490 8387
imp 8388 89
imp 8389 89
imp 2596 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
= 397 0
imp 2425 8399
imp 1949 8399
imp 5127 2445
all 8402
all 8403
imp 8404 7076
imp 8405 89
imp 8406 89
imp 250 8407
imp 8408 89
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8415 1952
imp 8416 89
imp 8417 89
all 8418
imp 8419 89
imp 8420 3242
imp 8421 89
imp 8422 89
imp 8401 8423
imp 8424 89
imp 8425 89
imp 8400 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
spec 8396 168 1886
= 168 0
imp 2297 8433
imp 1598 8433
imp 5082 2320
all 8436
all 8437
imp 8438 6988
imp 8439 89
imp 8440 89
imp 250 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
imp 8449 3397
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 1642 4215
imp 2362 8455
imp 8456 89
imp 8454 8457
imp 8458 89
imp 8459 89
imp 8435 8460
imp 8461 89
imp 8462 89
imp 8434 8463
imp 8464 89
spec 8429 5 1886
mp 2297 1886 1886
intro 8467
dne 8468
intro 8469
mp 8434 1886 8470
mp 1598 1886 1886
intro 8472
dne 8473
intro 8474
mp 8435 1886 8475
imp 6317 1616
all 8477
all 8478
= 6739 6323
imp 8480 89
all 8481
imp 8482 89
+ 6328 6737
= 17 8484
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
imp 8483 8489
imp 8490 89
imp 8491 89
imp 8479 8492
imp 8493 89
imp 8494 89
imp 250 8495
imp 8496 89
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
* 6349 5
= 8504 127
imp 8505 89
imp 8503 8506
imp 8507 89
spec 8452 6349 1886
= 5301 5090
imp 8510 89
all 8511
imp 8512 89
+ 5095 5299
= 17 8514
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
imp 8513 8519
imp 8520 89
imp 8521 89
imp 8438 8522
imp 8523 89
imp 8524 89
imp 250 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
imp 3181 8533
spec 5372 17 5373
spec 8534 1 8535
mp 1675 8536 1886
mp 8503 1886 8537
* 847 17
= 8539 1
* 606 64
* 613 4789
= 8542 1
= 8542 2363
refl 8541
law 8545
subst 8544 64 112 1886 8546
subst 8543 5742 127 1886 8547
* 1 1122
= 1 8542
* 1 7838
* 613 17
* 5 8552
= 8553 59
= 2363 6372
spec 66 606 1886
spec 8555 5 8556
refl 8551
law 8558
subst 8554 7838 1122 8557 8559
* 847 1
* 5 2363
= 8561 8562
spec 85 606 6479
spec 8563 5 8564
* 1643 5
* 613 5
* 8567 17
= 8568 1479
spec 8555 1 8556
refl 8566
law 8571
subst 8569 1643 6349 8570 8572
= 1 8568
* 8567 1
* 613 59
= 8575 8576
* 779 5
* 8578 1
* 779 59
= 8579 8580
all 8581
spec 86 606 1886
spec 8582 1 8583
spec 8577 5 8584
subst 8574 8566 8541 8585 8572
subst 8543 8566 8504 8573 8586
subst 8543 8504 8551 8565 8587
subst 8543 8551 8549 8560 8588
subst 8550 8541 8549 8589 8546
subst 8540 8551 8549 8560 8565
subst 8540 8549 8541 8590 8591
subst 8540 8541 127 8548 8592
mp 8505 8538 8593
intro 8594
mp 8508 8509 8595
intro 8596
mp 8454 1886 8597
mp 2362 1886 1886
= 2363 0
refl 112
law 8601
subst 1756 112 0 1886 8602
mul0 606
law 8604
subst 8600 0 112 8603 8605
= 1 5769
refl 5742
law 8608
subst 8607 5742 127 1886 8609
subst 5033 5742 0 8606 8610
mp 1598 1886 8611
intro 8612
mp 1077 8599 8613
intro 8614
intro 8615
mp 8456 8598 8616
intro 8617
mp 8459 8476 8618
intro 8619
mp 8462 8471 8620
intro 8621
mp 8465 8466 8622
intro 8623
mp 8431 8432 8624
intro 8625
intro 8626
mp 979 1886 1886
intro 8628
intro 8629
mp 2786 1886 8630
intro 8631
dne 8632
mp 979 8627 8633
intro 8634
mp 1675 1886 1886
intro 8636
intro 8637
mp 2786 1886 8638
intro 8639
dne 8640
mp 1675 8635 8641
intro 8642
mp 2787 8643 1886
mp 8398 1886 8644
intro 8645
gen 8646
mp 2789 1886 8647
intro 8648
dne 8649
intro 8650
mp 2792 1886 1886
intro 8652
intro 8653
mp 2794 1886 8654
intro 8655
dne 8656
mp 2792 8651 8657
intro 8658
mp 2790 1886 1886
intro 8660
intro 8661
mp 2794 1886 8662
intro 8663
dne 8664
mp 2790 8659 8665
intro 8666
mp 2795 1886 1886
intro 8668
intro 8669
mp 2797 1886 8670
intro 8671
dne 8672
mp 2795 8667 8673
intro 8674
mp 2797 1886 4364
intro 8676
dne 8677
mp 928 8675 8678
intro 8679
mp 2798 1886 1886
intro 8681
intro 8682
mp 2800 1886 8683
intro 8684
dne 8685
mp 2798 8680 8686
intro 8687
mp 1660 1886 1886
intro 8689
intro 8690
mp 2800 1886 8691
intro 8692
dne 8693
mp 1660 8688 8694
intro 8695
mp 2801 8696 1886
mp 8376 1886 8697
intro 8698
gen 8699
mp 2803 1886 8700
intro 8701
dne 8702
mp 8373 1886 8703
intro 8704
gen 8705
mp 4714 8370 8706
intro 8707
dne 8708
mp 8196 1886 8709
intro 8710
gen 8711
mp 1080 1886 8712
intro 8713
dne 8714
mp 8032 1886 8715
intro 8716
mp 1082 8193 8717
intro 8718
dne 8719
mp 8032 1886 8720
intro 8721
mp 191 1886 1886
intro 8723
dne 8724
intro 8725
intro 8726
mp 8147 8181 8727
intro 8728
mp 8150 8159 8729
intro 8730
mp 8153 8158 8731
intro 8732
mp 8156 8157 8733
intro 8734
mp 8135 8136 8735
intro 8736
mp 8032 1886 8737
intro 8738
mp 192 8722 8739
intro 8740
dne 8741
mp 8032 1886 8742
intro 8743
= 235 51
imp 8745 89
all 8746
imp 8747 89
spec 181 51 1886
imp 724 1836
imp 989 8750
imp 108 1836
imp 1019 8752
all 8753
spec 125 234 1886
spec 8754 17 8755
spec 8751 51 8756
mp 1076 8757 1886
mp 1032 8758 1886
mp 8748 8749 8759
intro 8760
dne 8761
intro 8762
intro 8763
mp 8147 8181 8764
intro 8765
mp 8150 8159 8766
intro 8767
mp 8153 8158 8768
intro 8769
mp 8156 8157 8770
intro 8771
mp 8135 8136 8772
intro 8773
mp 8032 1886 8774
intro 8775
mp 8118 8744 8776
intro 8777
dne 8778
intro 8779
= 7 127
imp 8781 89
all 8782
imp 8783 89
imp 8784 8199
spec 8785 1 1886
imp 121 186
imp 829 8787
spec 8105 5 8106
spec 8788 17 8789
mp 334 8790 1886
= 754 6
imp 8792 89
all 8793
imp 8794 89
imp 8795 121
spec 232 5 1886
spec 8796 17 8797
mp 675 8798 1886
mp 473 8791 8799
mp 517 8786 8800
intro 8801
gen 8802
mp 8079 8780 8803
intro 8804
gen 8805
intro 8806
gen 8807
mp 8088 8117 8808
mp 8068 8085 8809
gen 8810
mp 1015 8065 8811
intro 8812
* 127 606
s 8814
+ 8815 1
= 8816 6323
imp 8817 89
all 8818
imp 8819 89
+ 6328 8814
= 17 8821
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
imp 8820 8826
imp 8827 89
imp 8828 89
imp 6868 8829
imp 8830 89
imp 8831 89
imp 250 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
* 270 613
s 8841
+ 8842 1
= 8843 5090
imp 8844 89
all 8845
imp 8846 89
+ 5095 8841
= 17 8848
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
imp 8847 8853
imp 8854 89
imp 8855 89
imp 6975 8856
imp 8857 89
imp 8858 89
imp 250 8859
imp 8860 89
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
= 7 475
imp 8868 89
all 8869
imp 8870 89
* 1 475
+ 8872 5
= 606 8873
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
imp 8871 8878
imp 8879 89
imp 8880 269
imp 5082 8881
all 8882
all 8883
imp 8884 89
imp 8855 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
all 8891
imp 622 269
imp 5127 8893
all 8894
all 8895
imp 8896 89
imp 7075 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
imp 8902 89
all 8903
imp 8904 89
= 812 781
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
imp 778 8910
imp 8911 89
imp 8912 269
imp 772 8913
all 8914
all 8915
imp 8916 89
imp 768 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
all 8925
all 8926
spec 804 5 1886
spec 8927 1 8928
spec 802 397 8929
spec 8905 5615 8930
* 606 779
s 8932
+ 8933 1
= 8934 5136
imp 8935 89
all 8936
imp 8937 89
+ 5141 8932
= 17 8939
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
imp 8938 8944
imp 8945 89
imp 8946 89
imp 7063 8947
imp 8948 89
imp 8949 89
imp 250 8950
imp 8951 89
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
all 8956
imp 8957 89
imp 5173 1616
all 8959
all 8960
* 613 812
s 8962
+ 8963 1
= 8964 5179
imp 8965 89
all 8966
imp 8967 89
+ 5184 8962
= 17 8969
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
imp 8968 8974
imp 8975 89
imp 8976 89
imp 8961 8977
imp 8978 89
imp 8979 89
imp 250 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
= 112 243
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
imp 241 8993
imp 8994 89
= 270 1359
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
imp 1358 9000
imp 9001 89
imp 7243 9002
imp 5127 9003
all 9004
all 9005
= 112 8939
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
imp 8938 9011
imp 9012 89
imp 9013 89
imp 9006 9014
imp 9015 89
imp 9016 89
imp 8995 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
spec 8986 5 1886
spec 9020 1 1886
= 235 7716
imp 9025 89
all 9026
imp 9027 89
+ 7721 51
= 127 9029
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
imp 9028 9034
imp 9035 89
= 313 878
imp 9037 89
all 9038
imp 9039 89
= 313 1397
imp 9041 89
all 9042
imp 9043 89
* 51 127
s 9045
= 7 9046
imp 9047 89
all 9048
imp 9049 89
* 1 9046
+ 9051 5
= 270 9052
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
imp 9050 9057
imp 9058 89
imp 9059 7711
imp 9044 9060
spec 8883 0 1886
spec 9061 51 9062
spec 341 270 1886
mp 9040 9063 9064
mp 9036 9065 1886
mp 250 1886 9066
= 5 613
imp 9068 89
* 274 270
s 9070
= 935 9071
imp 9072 89
all 9073
imp 9074 89
* 1 9071
+ 9076 933
= 606 9077
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
imp 9075 9082
imp 9083 89
+ 274 1
= 9085 2324
imp 9086 89
all 9087
imp 9088 89
+ 7363 1
= 9090 3460
imp 9091 89
all 9092
imp 9093 89
* 7363 606
s 9095
= 7 9096
imp 9097 89
all 9098
imp 9099 89
* 1 9096
+ 9101 5
= 613 9102
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
imp 9100 9107
imp 9108 89
* 7363 127
s 9110
= 7 9111
imp 9112 89
all 9113
imp 9114 89
* 1 9111
+ 9116 5
= 270 9117
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
imp 9115 9122
imp 9123 89
imp 9109 9124
imp 9094 9125
* 1 779
imp 788 8880
imp 5173 9128
all 9129
spec 9130 6 1886
spec 9126 9127 9131
= 9090 6
imp 9133 89
all 9134
imp 9135 89
imp 7416 9136
spec 175 6 1886
spec 9137 613 9138
mp 1298 9139 1886
mp 9089 9132 9140
= 754 812
imp 9142 89
all 9143
imp 9144 89
* 397 606
s 9146
= 7 9147
imp 9148 89
all 9149
imp 9150 89
* 1 9147
+ 9152 5
= 613 9153
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
imp 9151 9158
imp 9159 89
= 1354 9096
imp 9161 89
all 9162
imp 9163 89
+ 9101 1352
= 613 9165
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
imp 9164 9170
imp 9171 89
imp 9160 9172
imp 9145 9173
* 274 613
s 9175
= 1603 9176
imp 9177 89
all 9178
imp 9179 89
* 1 9176
+ 9181 1601
= 779 9182
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
imp 9180 9187
imp 9188 89
imp 788 9189
imp 2303 9190
all 9191
spec 9192 5 1886
spec 9174 1 9193
mp 1298 9194 1886
all 9130
imp 5218 822
all 9197
all 9198
= 754 3460
imp 9200 89
all 9201
imp 9202 89
imp 713 9160
imp 9203 9204
imp 9199 9205
s 2304
= 169 9207
imp 9208 89
all 9209
imp 9210 89
* 168 812
s 9212
= 7 9213
imp 9214 89
all 9215
imp 9216 89
* 1 9213
+ 9218 5
= 1351 9219
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
imp 9217 9224
imp 9225 89
imp 9226 788
imp 9211 9227
all 9228
all 9229
imp 8880 788
imp 5173 9231
imp 9230 9232
all 9233
* 168 1351
s 9235
= 7 9236
imp 9237 89
all 9238
imp 9239 89
* 1 9236
+ 9241 5
= 1600 9242
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
imp 9240 9247
imp 9248 89
imp 9249 821
imp 605 9250
all 9251
all 9252
imp 622 821
imp 829 9254
imp 9253 9255
all 9256
all 9257
* 168 1600
s 9259
= 7 9260
imp 9261 89
all 9262
imp 9263 89
* 1 9260
+ 9265 5
= 2304 9266
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
imp 9264 9271
imp 9272 89
= 1351 615
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
imp 612 9278
imp 9279 89
imp 9273 9280
imp 605 9281
all 9282
all 9283
= 779 732
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
imp 730 9289
imp 9290 89
imp 9291 9226
imp 829 9292
imp 9284 9293
all 9294
all 9295
all 9296
* 168 2304
s 9298
= 7 9299
imp 9300 89
all 9301
imp 9302 89
* 1 9299
+ 9304 5
= 2429 9305
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
imp 9303 9310
imp 9311 89
imp 9312 622
imp 605 9313
all 9314
all 9315
imp 836 9249
imp 829 9317
imp 9316 9318
all 9319
all 9320
all 9321
all 9322
= 2539 814
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
imp 811 9328
imp 9329 89
imp 9330 622
imp 605 9331
all 9332
all 9333
= 2304 615
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
imp 612 9339
imp 9340 89
imp 836 9341
imp 829 9342
imp 9334 9343
all 9344
all 9345
all 9346
all 9347
all 9348
spec 845 270 1886
spec 9349 127 9350
spec 9323 112 9351
spec 9297 17 9352
spec 9258 1397 9353
spec 9234 5 9354
spec 9206 1 9355
mp 9196 9356 1886
mp 5082 9357 1886
mp 269 9358 1886
mp 8880 9195 9359
mp 9084 9141 9360
intro 9361
= 25 779
imp 9363 89
all 9364
imp 9365 89
imp 6953 89
imp 9367 7416
imp 121 9368
spec 210 5 1886
spec 9369 613 9370
spec 8796 613 8797
mp 5082 9372 1886
mp 9366 9371 9373
mp 9069 9374 1886
mp 1298 9362 9375
mp 947 1886 9376
intro 9377
* 17 1351
s 9379
+ 9380 1
s 6
* 9382 127
s 9383
= 9381 9384
imp 9385 89
all 9386
imp 9387 89
* 1 9384
+ 9389 9379
= 270 9390
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
imp 9388 9395
imp 9396 89
subst 1022 5 613 1886 4230
* 5222 127
s 9399
= 1354 9400
imp 9401 89
all 9402
imp 9403 89
* 1 9400
+ 9405 1352
= 270 9406
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
imp 9404 9411
imp 9412 89
* 2324 112
s 9414
= 7 9415
imp 9416 89
all 9417
imp 9418 89
* 1 9415
+ 9420 5
= 127 9421
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
imp 9419 9426
imp 9427 89
= 5209 9415
imp 9429 89
all 9430
imp 9431 89
+ 9420 613
= 127 9433
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
imp 9432 9438
imp 9439 89
+ 2324 1
* 3460 127
s 9442
= 9441 9443
imp 9444 89
all 9445
imp 9446 89
* 1 9443
+ 9448 779
= 270 9449
imp 9450 89
all 9451
imp 9452 89
imp 9453 89
imp 9447 9454
imp 9455 89
= 7 9443
imp 9457 89
all 9458
imp 9459 89
+ 9448 5
= 270 9461
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
imp 9460 9466
imp 9467 89
= 613 1
imp 9468 9469
imp 9456 9470
* 3526 270
s 9472
= 169 9473
imp 9474 89
all 9475
imp 9476 89
* 1 9473
+ 9478 17
= 606 9479
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
imp 9477 9484
imp 9485 89
= 7 9473
imp 9487 89
all 9488
imp 9489 89
+ 9478 5
= 606 9491
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
imp 9490 9496
imp 9497 89
imp 9498 104
imp 9486 9499
all 9500
= 169 9147
imp 9502 89
all 9503
imp 9504 89
+ 9152 17
= 613 9506
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
imp 9505 9511
imp 9512 89
imp 9160 104
imp 9513 9514
all 9515
all 9516
= 779 556
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
imp 554 9522
imp 9523 89
= 779 706
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
imp 705 9529
imp 9530 89
imp 9531 104
imp 9524 9532
all 9533
all 9534
all 9535
spec 719 112 1886
spec 9536 17 9537
spec 9517 613 9538
spec 9501 606 9539
spec 9471 1 9540
* 2324 270
s 9542
= 5209 9543
imp 9544 89
all 9545
imp 9546 89
* 1 9543
+ 9548 613
= 606 9549
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
imp 9547 9554
imp 9555 89
= 9441 2324
imp 9557 89
all 9558
imp 9559 89
+ 3460 1
= 9561 3460
imp 9562 89
all 9563
imp 9564 89
* 3460 606
s 9566
= 7 9567
imp 9568 89
all 9569
imp 9570 89
* 1 9567
+ 9572 5
= 613 9573
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
imp 9571 9578
imp 9579 89
imp 9580 9468
imp 9565 9581
spec 9130 613 1886
spec 9582 606 9583
spec 92 1397 1886
mp 9560 9584 9585
mp 9556 9586 1886
mp 9440 9541 9587
= 169 519
imp 9589 89
all 9590
imp 9591 89
* 1 519
+ 9593 17
= 270 9594
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
imp 9592 9599
imp 9600 89
subst 9601 5 613 1886 1886
mp 9428 9588 9602
subst 9413 606 1 9603 1886
subst 9397 613 5 9398 9604
mp 947 1886 9605
intro 9606
mp 9069 9378 9607
intro 9608
dne 9609
intro 9610
intro 9611
gen 9612
gen 9613
mp 6975 1886 9614
mp 8855 9615 1886
intro 9616
mp 8858 9067 9617
intro 9618
mp 8861 9024 9619
intro 9620
mp 9022 9023 9621
intro 9622
intro 9623
mp 8884 1886 1886
intro 9625
intro 9626
mp 8886 1886 9627
intro 9628
dne 9629
mp 8884 9624 9630
intro 9631
mp 8855 1886 1886
intro 9633
intro 9634
mp 8886 1886 9635
intro 9636
dne 9637
mp 8855 9632 9638
intro 9639
mp 8887 9640 1886
mp 8988 1886 9641
intro 9642
gen 9643
mp 8889 1886 9644
intro 9645
dne 9646
mp 8958 1886 9647
intro 9648
gen 9649
mp 8892 8931 9650
intro 9651
dne 9652
intro 9653
mp 768 1886 1886
intro 9655
intro 9656
mp 867 1886 9657
intro 9658
dne 9659
mp 768 9654 9660
intro 9661
mp 865 1886 1886
intro 9663
intro 9664
mp 867 1886 9665
intro 9666
dne 9667
mp 865 9662 9668
intro 9669
mp 868 1886 1886
intro 9671
intro 9672
mp 870 1886 9673
intro 9674
dne 9675
mp 868 9670 9676
intro 9677
mp 870 1886 7661
intro 9679
dne 9680
mp 250 9678 9681
intro 9682
mp 871 9683 1886
mp 8867 1886 9684
intro 9685
gen 9686
mp 873 1886 9687
intro 9688
dne 9689
mp 8840 1886 9690
intro 9691
gen 9692
mp 876 1886 9693
intro 9694
dne 9695
intro 9696
gen 9697
gen 9698
gen 9699
mp 920 8813 9700
intro 9701
* 397 613
s 9703
= 7 9704
imp 9705 89
all 9706
imp 9707 89
* 1 9704
+ 9709 5
= 779 9710
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
imp 9708 9715
imp 9716 89
imp 9717 89
all 9718
imp 821 89
all 9720
imp 9721 89
= 1351 262
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
imp 260 9727
imp 9728 89
imp 9729 89
all 9730
imp 9731 89
all 9732
spec 434 606 1886
spec 9733 270 9734
spec 9722 5 9735
= 169 9704
imp 9737 89
all 9738
imp 9739 89
+ 9709 17
= 779 9741
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
imp 9740 9746
imp 9747 89
* 307 779
s 9749
= 7 9750
imp 9751 89
all 9752
imp 9753 89
* 1 9750
+ 9755 5
= 812 9756
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
imp 9754 9761
imp 9762 89
* 307 606
s 9764
= 169 9765
imp 9766 89
all 9767
imp 9768 89
* 1 9765
+ 9770 17
= 613 9771
imp 9772 89
all 9773
imp 9774 89
imp 9775 89
imp 9769 9776
imp 9777 89
= 7 9765
imp 9779 89
all 9780
imp 9781 89
+ 9770 5
= 613 9783
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
imp 9782 9788
imp 9789 89
imp 9790 104
imp 9778 9791
* 652 613
s 9793
= 169 9794
imp 9795 89
all 9796
imp 9797 89
* 1 9794
+ 9799 17
= 779 9800
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
imp 9798 9805
imp 9806 89
= 7 9794
imp 9808 89
all 9809
imp 9810 89
+ 9799 5
= 779 9812
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
imp 9811 9817
imp 9818 89
imp 9819 104
imp 9807 9820
all 9821
* 397 779
s 9823
= 169 9824
imp 9825 89
all 9826
imp 9827 89
* 1 9824
+ 9829 17
= 812 9830
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
imp 9828 9835
imp 9836 89
= 7 9824
imp 9838 89
all 9839
imp 9840 89
+ 9829 5
= 812 9842
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
imp 9841 9847
imp 9848 89
imp 9849 104
imp 9837 9850
all 9851
all 9852
= 1351 556
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
imp 554 9858
imp 9859 89
= 1351 706
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
imp 705 9865
imp 9866 89
imp 9867 104
imp 9860 9868
all 9869
all 9870
all 9871
spec 719 270 1886
spec 9872 127 9873
spec 9853 17 9874
spec 9822 1 9875
spec 9792 5 9876
= 754 127
imp 9878 89
all 9879
imp 9880 89
= 308 270
imp 9882 89
all 9883
imp 9884 89
imp 9763 9790
imp 9885 9886
imp 772 9227
all 9888
spec 9889 17 1886
spec 9887 1 9890
mp 9881 9891 1886
mp 9717 9892 1886
mp 7362 9877 9893
mp 7549 9894 1886
subst 9763 1 5 9895 1886
mp 9748 1886 9896
intro 9897
gen 9898
mp 9719 9736 9899
intro 9900
dne 9901
intro 9902
intro 9903
intro 9904
gen 9905
gen 9906
gen 9907
gen 9908
gen 9909
gen 9910
gen 9911
mp 846 9702 9912
intro 9913
imp 462 382
imp 346 9915
all 9916
+ 270 17
+ 9918 1
= 9919 5
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
imp 9917 9924
imp 9925 89
imp 9926 89
imp 346 9927
imp 9928 89
imp 9929 89
all 9930
+ 606 112
+ 9932 1
= 9933 5
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
imp 385 9938
imp 9939 89
imp 9940 89
imp 346 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
spec 395 113 1886
spec 9946 5 9947
imp 821 269
imp 932 9949
all 9950
all 9951
imp 9952 89
imp 1215 9953
imp 9954 89
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
imp 788 739
imp 772 9962
all 9963
all 9964
imp 9965 89
all 9966
imp 3850 382
imp 346 9968
all 9969
= 1592 5
imp 9971 89
all 9972
imp 9973 89
imp 821 739
imp 932 9975
all 9976
all 9977
imp 9978 89
all 9979
imp 9980 89
imp 9974 9981
imp 9970 9982
imp 346 9983
imp 9226 739
imp 605 9985
all 9986
all 9987
imp 9988 89
all 9989
imp 9990 89
imp 3946 9991
imp 385 9992
imp 346 9993
all 9994
= 1600 615
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
imp 612 10000
imp 10001 89
imp 10002 739
imp 605 10003
all 10004
all 10005
imp 10006 89
all 10007
imp 10008 89
imp 7412 10009
imp 385 10010
imp 346 10011
all 10012
all 10013
spec 752 127 1886
spec 10014 112 10015
spec 9995 17 10016
spec 9984 1 10017
mp 346 10018 1886
mp 9917 10019 1886
= 1445 9918
imp 10021 89
all 10022
imp 10023 89
= 1592 9932
imp 10025 89
all 10026
imp 10027 89
imp 9937 9974
imp 10028 10029
imp 108 3946
imp 3910 10031
all 10032
spec 125 127 1886
spec 10033 6622 10034
spec 10030 1 10035
= 6622 6622
spec 10022 5 1886
refl 6622
law 10039
mp 10037 10038 10040
intro 10041
mp 10024 10036 10042
mp 9923 10043 1886
mp 3134 10020 10044
= 2832 1303
imp 10046 89
all 10047
imp 10048 89
+ 1308 270
= 17 10050
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
imp 10049 10055
imp 10056 89
imp 9226 269
imp 1298 10058
all 10059
all 10060
imp 10061 89
imp 10057 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
* 652 112
s 10071
= 308 10072
imp 10073 89
all 10074
imp 10075 89
* 1 10072
+ 10077 127
= 5 10078
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
imp 10076 10083
imp 10084 89
= 127 8873
imp 10086 89
all 10087
imp 10088 89
imp 10089 89
imp 8871 10090
imp 10091 89
= 112 8873
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
imp 8871 10097
imp 10098 89
imp 10092 10099
imp 932 10100
all 10101
all 10102
imp 10103 89
imp 10085 10104
imp 10105 89
imp 10106 89
all 10107
imp 3850 510
imp 346 10109
all 10110
= 8 606
imp 10112 89
all 10113
imp 10114 89
imp 10115 591
imp 346 10116
all 10117
* 878 127
s 10119
= 169 10120
imp 10121 89
all 10122
imp 10123 89
* 1 10120
+ 10125 17
= 5 10126
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
imp 10124 10131
imp 10132 89
= 270 615
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
imp 612 10138
imp 10139 89
imp 10140 629
imp 1298 10141
all 10142
all 10143
imp 10144 89
imp 10133 10145
imp 10146 89
imp 10147 89
all 10148
imp 10149 89
imp 378 10150
imp 10118 10151
imp 587 10152
imp 378 466
imp 346 10154
all 10155
= 5 7542
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
imp 7541 10161
imp 10162 89
= 606 781
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
imp 778 10168
imp 10169 89
= 112 781
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
imp 778 10175
imp 10176 89
imp 10170 10177
imp 605 10178
all 10179
all 10180
imp 10181 89
imp 10163 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 462 10187
imp 10156 10188
imp 458 10189
all 10190
spec 645 1 1886
spec 644 5 10192
spec 10191 112 10193
spec 10153 17 10194
mp 317 10195 1886
mp 10111 10196 1886
= 9933 17
imp 10198 89
all 10199
imp 10200 89
= 113 9932
imp 10202 89
all 10203
imp 10204 89
+ 613 127
= 128 10206
imp 10207 89
all 10208
imp 10209 89
+ 10206 1
= 10211 5
imp 10212 89
all 10213
imp 10214 89
imp 10215 724
imp 10210 10216
imp 108 3134
imp 4105 10218
all 10219
spec 125 17 1886
spec 10220 9918 10221
spec 10217 5 10222
+ 17 270
= 10224 9918
spec 10203 270 1886
spec 6570 270 6571
mp 10225 10226 10227
intro 10228
mp 10205 10223 10229
mp 10201 10230 1886
mp 117 10197 10231
= 5165 1399
imp 10233 89
all 10234
imp 10235 89
+ 1404 606
= 17 10237
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
imp 10236 10242
imp 10243 89
imp 9249 269
imp 1393 10245
all 10246
all 10247
imp 10248 89
imp 10244 10249
imp 10250 89
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
spec 10255 1 1886
imp 821 10099
imp 932 10259
all 10260
all 10261
imp 10262 89
imp 10085 10263
imp 10264 89
spec 10065 17 1886
mp 10085 1886 1886
= 270 9153
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
imp 9151 10272
imp 10273 89
= 127 9153
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
imp 9151 10279
imp 10280 89
imp 10274 10281
imp 7408 10282
= 270 781
imp 10284 89
all 10285
imp 10286 89
imp 10287 89
imp 778 10288
imp 10289 89
imp 10170 10290
imp 1393 10291
all 10292
spec 10293 5 1886
spec 10283 1 10294
mp 932 10295 1886
* 397 812
s 10297
= 7 10298
imp 10299 89
all 10300
imp 10301 89
* 1 10298
+ 10303 5
= 1351 10304
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
imp 10302 10309
imp 10310 89
imp 10311 10274
imp 7408 10312
imp 9249 10170
imp 1393 10314
all 10315
spec 10316 5 1886
spec 10313 1 10317
mp 932 10318 1886
mp 821 10319 1886
mp 10092 10296 10320
intro 10321
intro 10322
gen 10323
gen 10324
mp 10262 10267 10325
intro 10326
mp 10265 10266 10327
intro 10328
mp 10067 10258 10329
intro 10330
intro 10331
mp 10103 1886 1886
intro 10333
intro 10334
mp 10105 1886 10335
intro 10336
dne 10337
mp 10103 10332 10338
intro 10339
intro 10267
intro 10341
mp 10105 1886 10342
intro 10343
dne 10344
mp 10085 10340 10345
intro 10346
mp 10106 10347 1886
mp 10257 1886 10348
intro 10349
gen 10350
mp 10108 10232 10351
intro 10352
dne 10353
mp 10070 1886 10354
intro 10355
gen 10356
mp 9967 10045 10357
intro 10358
dne 10359
intro 10360
mp 9923 1886 1886
intro 10362
intro 10363
mp 9925 1886 10364
intro 10365
dne 10366
mp 9923 10361 10367
intro 10368
mp 9917 1886 1886
intro 10370
intro 10371
mp 9925 1886 10372
intro 10373
dne 10374
mp 9917 10369 10375
intro 10376
mp 9926 1886 1886
intro 10378
intro 10379
mp 9928 1886 10380
intro 10381
dne 10382
mp 9926 10377 10383
intro 10384
mp 346 1886 1886
intro 10386
intro 10387
mp 9928 1886 10388
intro 10389
dne 10390
mp 346 10385 10391
intro 10392
mp 9929 10393 1886
mp 9961 1886 10394
intro 10395
gen 10396
mp 9931 9948 10397
intro 10398
dne 10399
gen 10400
gen 10401
gen 10402
gen 10403
mp 805 9914 10404
intro 10405
= 169 127
imp 10407 89
all 10408
imp 10409 89
imp 788 10099
imp 10410 10411
all 10412
all 10413
imp 10414 89
all 10415
imp 10416 89
imp 378 10417
all 10418
= 25 17
imp 10420 89
all 10421
imp 10422 89
spec 10418 5 1886
spec 92 5 1886
mp 10423 10424 10425
intro 10426
= 169 307
imp 10428 89
all 10429
imp 10430 89
imp 10431 10411
all 10432
all 10433
imp 10434 89
all 10435
imp 10436 89
imp 517 10437
imp 10418 10438
all 10439
= 2 17
imp 10441 89
all 10442
imp 10443 89
imp 254 740
all 10445
all 10446
imp 10447 89
all 10448
imp 10449 89
imp 10444 10450
ind 10418
= 0 262
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
imp 260 10457
imp 10458 89
imp 8880 10459
imp 254 10460
all 10461
all 10462
spec 10448 0 1886
= 169 17
imp 10465 89
all 10466
imp 10467 89
spec 181 5 1886
= 754 0
imp 10470 89
all 10471
imp 10472 89
imp 97 7416
imp 10473 10474
spec 7429 0 7430
spec 10475 5 10476
mp 254 10477 1886
spec 97 5 1886
mp 10444 10478 10479
mp 10468 10469 10480
intro 10481
dne 10482
intro 10483
intro 10484
gen 10485
gen 10486
mp 10463 10464 10487
intro 10488
intro 10489
mp 10451 10452 10490
mp 378 1886 1886
= 169 652
imp 10493 89
all 10494
imp 10495 89
imp 821 629
imp 10496 10497
all 10498
all 10499
imp 10500 89
all 10501
imp 10502 89
imp 9160 89
all 10504
imp 788 89
all 10506
imp 10507 89
= 812 262
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
imp 260 10513
imp 10514 89
imp 10515 89
all 10516
imp 10517 89
all 10518
spec 434 270 1886
spec 10519 127 10520
spec 10508 5 10521
imp 9226 10177
imp 882 10523
all 10524
all 10525
imp 10526 89
all 10527
imp 10528 89
* 307 270
s 10530
= 169 10531
imp 10532 89
all 10533
imp 10534 89
* 1 10531
+ 10536 17
= 5 10537
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
imp 10535 10542
imp 10543 89
imp 10290 10177
imp 772 10545
all 10546
all 10547
imp 10548 89
imp 10544 10549
imp 10550 89
imp 10551 89
all 10552
= 313 270
imp 10554 89
all 10555
imp 10556 89
imp 3850 2778
imp 346 10558
all 10559
* 652 606
s 10561
= 169 10562
imp 10563 89
all 10564
imp 10565 89
* 1 10562
+ 10567 17
= 5 10568
imp 10569 89
all 10570
imp 10571 89
imp 10572 89
imp 10566 10573
imp 10574 89
= 606 814
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
imp 811 10580
imp 10581 89
= 112 814
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
imp 811 10587
imp 10588 89
imp 10582 10589
imp 932 10590
all 10591
all 10592
imp 10593 89
imp 10575 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
imp 3850 10599
imp 10560 10600
imp 10557 10601
= 313 606
imp 10603 89
all 10604
imp 10605 89
imp 378 3343
imp 346 10607
all 10608
= 5 9741
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
imp 9740 10614
imp 10615 89
= 613 9219
imp 10617 89
all 10618
imp 10619 89
imp 10620 89
imp 9217 10621
imp 10622 89
= 112 9219
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
imp 9217 10628
imp 10629 89
imp 10623 10630
imp 605 10631
all 10632
all 10633
imp 10634 89
imp 10616 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
imp 10115 10640
imp 10609 10641
imp 10606 10642
all 10643
= 779 615
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
imp 612 10649
imp 10650 89
imp 10651 629
imp 605 10652
all 10653
all 10654
imp 10655 89
imp 601 10656
imp 10657 89
imp 10658 89
all 10659
imp 10660 89
imp 378 10661
imp 594 10662
imp 587 10663
all 10664
all 10665
spec 645 5 1886
spec 10666 112 10667
spec 10644 17 10668
spec 10602 1 10669
mp 458 10670 1886
= 8 613
imp 10672 89
all 10673
imp 10674 89
imp 10675 2778
imp 346 10676
spec 10677 1 1886
mp 346 10678 1886
= 128 606
imp 10680 89
all 10681
imp 10682 89
= 25 270
imp 10684 89
all 10685
imp 10686 89
imp 3134 108
imp 10687 10688
spec 125 1 1886
spec 124 112 10690
spec 10689 270 10691
mp 462 10692 1886
mp 10683 10693 1886
mp 10115 10679 10694
intro 10695
intro 10696
gen 10697
mp 469 10671 10698
= 2293 127
imp 10700 89
all 10701
imp 10702 89
imp 7412 108
imp 9366 10704
spec 124 606 10690
spec 10705 112 10706
* 307 613
s 10708
= 7 10709
imp 10710 89
all 10711
imp 10712 89
* 1 10709
+ 10714 5
= 779 10715
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
imp 10713 10720
imp 10721 89
= 8 779
imp 10723 89
all 10724
imp 10725 89
imp 10722 10726
= 8 812
imp 10728 89
all 10729
imp 10730 89
imp 821 10731
all 10732
= 8 1351
imp 10734 89
all 10735
imp 10736 89
imp 9729 10737
all 10738
all 10739
spec 650 606 1886
spec 10740 270 10741
spec 10733 17 10742
spec 10727 1 10743
mp 9160 10744 1886
mp 10675 10707 10745
mp 10703 10746 1886
mp 462 10699 10747
imp 9249 10589
imp 6317 10749
all 10750
all 10751
imp 10752 89
all 10753
imp 10754 89
spec 10753 1 1886
= 5 270
imp 10757 89
= 754 613
imp 10759 89
all 10760
imp 10761 89
= 606 9842
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
imp 9841 10767
imp 10768 89
= 127 9842
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
imp 9841 10774
imp 10775 89
imp 10769 10776
imp 10762 10777
= 270 9219
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
imp 9217 10783
imp 10784 89
imp 10623 10785
imp 1298 10786
all 10787
spec 10788 5 1886
spec 10778 1 10789
mp 772 10790 1886
* 397 1351
s 10792
= 7 10793
imp 10794 89
all 10795
imp 10796 89
* 1 10793
+ 10798 5
= 1600 10799
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
imp 10797 10804
imp 10805 89
imp 10806 10769
imp 10762 10807
imp 9273 10623
imp 1298 10809
all 10810
spec 10811 5 1886
spec 10808 1 10812
mp 772 10813 1886
mp 9226 10814 1886
mp 10290 10791 10815
intro 10816
= 25 606
imp 10818 89
all 10819
imp 10820 89
spec 9369 270 9370
spec 8796 270 8797
mp 882 10823 1886
mp 10821 10822 10824
mp 10758 10825 1886
mp 772 10817 10826
mp 10177 1886 10827
intro 10828
* 6 779
s 10830
= 169 10831
imp 10832 89
all 10833
imp 10834 89
* 1 10831
+ 10836 17
= 127 10837
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
imp 10835 10842
imp 10843 89
subst 1022 5 270 1886 4230
* 878 812
s 10846
= 7 10847
imp 10848 89
all 10849
imp 10850 89
* 1 10847
+ 10852 5
= 1351 10853
imp 10854 89
all 10855
imp 10856 89
imp 10857 89
imp 10851 10858
imp 10859 89
* 1397 779
s 10861
= 7 10862
imp 10863 89
all 10864
imp 10865 89
* 1 10862
+ 10867 5
= 127 10868
imp 10869 89
all 10870
imp 10871 89
imp 10872 89
imp 10866 10873
imp 10874 89
= 308 10847
imp 10876 89
all 10877
imp 10878 89
+ 10852 127
= 1351 10880
imp 10881 89
all 10882
imp 10883 89
imp 10884 89
imp 10879 10885
imp 10886 89
* 1397 1351
s 10888
= 2832 10889
imp 10890 89
all 10891
imp 10892 89
* 1 10889
+ 10894 270
= 1600 10895
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
imp 10893 10900
imp 10901 89
= 7 10889
imp 10903 89
all 10904
imp 10905 89
+ 10894 5
= 1600 10907
imp 10908 89
all 10909
imp 10910 89
imp 10911 89
imp 10906 10912
imp 10913 89
imp 10914 3851
imp 10902 10915
* 2324 1600
s 10917
= 169 10918
imp 10919 89
all 10920
imp 10921 89
* 1 10918
+ 10923 17
= 2304 10924
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
imp 10922 10929
imp 10930 89
= 7 10918
imp 10932 89
all 10933
imp 10934 89
+ 10923 5
= 2304 10936
imp 10937 89
all 10938
imp 10939 89
imp 10940 89
imp 10935 10941
imp 10942 89
imp 10943 104
imp 10931 10944
all 10945
* 397 2304
s 10947
= 169 10948
imp 10949 89
all 10950
imp 10951 89
* 1 10948
+ 10953 17
= 2429 10954
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
imp 10952 10959
imp 10960 89
= 7 10948
imp 10962 89
all 10963
imp 10964 89
+ 10953 5
= 2429 10966
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
imp 10965 10971
imp 10972 89
imp 10973 104
imp 10961 10974
all 10975
all 10976
= 2539 556
imp 10978 89
all 10979
imp 10980 89
imp 10981 89
imp 554 10982
imp 10983 89
= 2539 706
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
imp 705 10989
imp 10990 89
imp 10991 104
imp 10984 10992
all 10993
all 10994
all 10995
spec 719 812 1886
spec 10996 779 10997
spec 10977 270 10998
spec 10946 112 10999
spec 10916 1 11000
mp 10887 11001 1886
mp 10860 11002 1886
subst 10875 112 1 11003 1886
intro 11004
* 6 1351
s 11006
= 169 11007
imp 11008 89
all 11009
imp 11010 89
* 1 11007
+ 11012 17
= 1600 11013
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
imp 11011 11018
imp 11019 89
refl 270
law 11021
subst 3344 270 5 10845 11022
subst 11020 5 270 11023 1886
mp 10860 11005 11024
subst 10844 270 5 10845 11025
mp 10177 1886 11026
intro 11027
mp 10758 10829 11028
intro 11029
dne 11030
intro 11031
intro 11032
gen 11033
gen 11034
mp 10526 10756 11035
intro 11036
intro 11037
mp 10548 1886 1886
intro 11039
intro 11040
mp 10550 1886 11041
intro 11042
dne 11043
mp 10548 11038 11044
intro 11045
mp 10544 1886 1886
intro 11047
intro 11048
mp 10550 1886 11049
intro 11050
dne 11051
mp 10544 11046 11052
intro 11053
mp 10551 11054 1886
mp 10755 1886 11055
intro 11056
gen 11057
mp 10553 10748 11058
intro 11059
dne 11060
mp 10529 1886 11061
intro 11062
gen 11063
mp 10505 10522 11064
intro 11065
dne 11066
mp 10503 1886 11067
intro 11068
gen 11069
mp 10416 10492 11070
intro 11071
dne 11072
intro 11073
= 25 168
imp 11075 89
all 11076
imp 11077 89
imp 186 108
imp 11078 11079
spec 124 193 10690
spec 11080 17 11081
spec 102 1 1886
mp 102 11082 11083
mp 517 11084 1886
mp 378 11074 11085
intro 11086
intro 11087
gen 11088
mp 10440 10491 11089
mp 10419 10427 11090
intro 11091
intro 11092
intro 11093
gen 11094
gen 11095
gen 11096
gen 11097
mp 753 10406 11098
intro 11099
+ 564 5
= 11101 270
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
imp 705 11106
imp 11107 89
+ 564 17
= 11109 270
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
imp 554 11114
imp 11115 89
= 754 10531
imp 11117 89
all 11118
imp 11119 89
* 10531 1
+ 11121 112
= 11122 606
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
imp 11120 11127
imp 11128 89
= 7 10531
imp 11130 89
all 11131
imp 11132 89
+ 11121 5
= 11134 606
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
imp 11133 11139
imp 11140 89
imp 11141 6953
imp 11129 11142
* 10562 1
+ 11144 17
= 11145 613
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
imp 10566 11150
imp 11151 89
= 7 10562
imp 11153 89
all 11154
imp 11155 89
+ 11144 5
= 11157 613
imp 11158 89
all 11159
imp 11160 89
imp 11161 89
imp 11156 11162
imp 11163 89
imp 11164 104
imp 11152 11165
all 11166
= 676 779
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
imp 675 11172
imp 11173 89
= 403 779
imp 11175 89
all 11176
imp 11177 89
imp 11178 89
imp 401 11179
imp 11180 89
imp 11181 104
imp 11174 11182
all 11183
all 11184
spec 695 127 1886
spec 11185 255 11186
spec 11167 5 11187
spec 11143 1 11188
+ 10536 5
= 606 11190
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
imp 11133 11195
imp 11196 89
imp 11197 11141
* 608 1
+ 11199 5
= 11200 613
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
imp 612 11205
imp 11206 89
imp 622 11207
all 11208
= 779 262
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
imp 260 11214
imp 11215 89
= 417 779
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
imp 260 11221
imp 11222 89
imp 11216 11223
all 11224
all 11225
spec 700 127 1886
spec 11226 112 11227
spec 11209 17 11228
spec 11198 5 11229
mp 563 11230 1886
mp 11116 11189 11231
spec 11198 1 11229
mp 713 11233 1886
mp 11108 11232 11234
intro 11235
intro 11236
gen 11237
gen 11238
gen 11239
gen 11240
gen 11241
mp 720 11100 11242
intro 11243
mp 260 1886 1886
intro 11245
intro 11246
mp 268 1886 11247
intro 11248
dne 11249
mp 260 1886 11250
mp 266 1886 1886
intro 11252
intro 11253
mp 268 1886 11254
intro 11255
dne 11256
spec 11111 1 1886
* 522 5
+ 11259 17
= 11260 1
refl 127
law 11262
subst 2779 127 262 1886 11263
= 11260 42
= 564 555
spec 66 256 1886
spec 11266 1 11267
refl 417
law 11269
subst 11265 416 261 11268 11270
subst 11261 262 127 11264 11271
mp 418 11258 11272
intro 11273
mp 11113 1886 11274
intro 11275
gen 11276
mp 265 11257 11277
intro 11278
dne 11279
mp 421 11251 11280
intro 11281
intro 11282
gen 11283
gen 11284
gen 11285
gen 11286
mp 701 11244 11287
intro 11288
imp 662 89
all 11290
+ 657 17
= 658 11292
+ 1 127
= 11294 6569
imp 11295 3448
= 6548 13
imp 11297 3512
all 11298
spec 46 112 1886
spec 11299 17 11300
spec 11296 657 11301
+ 7220 127
= 11303 1
= 606 1
* 652 1
+ 11306 112
+ 7220 112
= 11307 11308
imp 378 6953
imp 121 11310
spec 214 5 1886
spec 11311 1 11312
= 754 652
imp 11314 89
all 11315
imp 11316 89
= 308 878
imp 11318 89
all 11319
imp 11320 89
+ 952 112
= 11322 606
+ 11306 127
= 11324 606
imp 11325 204
imp 11323 11326
imp 11321 11327
= 2832 1397
imp 11329 89
all 11330
imp 11331 89
+ 1302 127
= 11333 613
* 878 1
+ 11335 270
= 11336 613
imp 11337 204
imp 11334 11338
imp 11332 11339
all 11340
= 5165 2324
imp 11342 89
all 11343
imp 11344 89
+ 1398 270
= 11346 779
* 1397 1
+ 11348 17
= 11349 779
imp 11350 204
imp 11347 11351
imp 11345 11352
all 11353
all 11354
= 308 3460
imp 11356 89
all 11357
imp 11358 89
+ 2325 112
= 11360 812
* 2324 1
+ 11362 17
= 11363 812
imp 11364 204
imp 11361 11365
imp 11359 11366
all 11367
all 11368
all 11369
= 658 1351
= 661 1351
imp 11372 204
imp 11371 11373
imp 656 11374
all 11375
all 11376
all 11377
all 11378
spec 670 270 1886
spec 11379 127 11380
spec 11370 17 11381
spec 11355 112 11382
spec 11341 1 11383
spec 11328 5 11384
mp 11317 11385 1886
mp 662 11386 1886
mp 659 11387 1886
mp 108 11313 11388
= 2832 878
imp 11390 89
all 11391
imp 11392 89
= 11303 606
= 11307 606
imp 11395 378
imp 11394 11396
imp 11393 11397
= 5165 1397
imp 11399 89
all 11400
imp 11401 89
+ 1302 270
= 11403 613
+ 11335 127
= 11405 613
imp 11406 204
imp 11404 11407
imp 11402 11408
all 11409
= 5209 2324
imp 11411 89
all 11412
imp 11413 89
+ 1398 606
= 11415 779
imp 11416 11351
imp 11414 11417
all 11418
all 11419
spec 11370 112 11381
spec 11420 17 11421
spec 11410 5 11422
spec 11398 1 11423
mp 656 11424 1886
mp 659 11425 1886
mp 662 11426 1886
mp 204 11389 11427
subst 1022 5 1 11428 4230
subst 1837 1 5 11429 2934
refl 11292
law 11431
subst 11309 5 1 11430 11432
= 1 11322
refl 661
law 11435
subst 11434 661 270 1886 11436
subst 11305 661 11292 11433 11437
subst 11304 270 11292 11438 1886
mp 11293 11302 11439
mp 3395 1886 11440
intro 11441
gen 11442
mp 11291 1886 11443
intro 11444
dne 11445
mp 37 1886 11446
intro 11447
gen 11448
mp 679 1886 11449
intro 11450
dne 11451
intro 11452
mp 687 1886 1886
intro 11454
intro 11455
mp 689 1886 11456
intro 11457
dne 11458
mp 687 11453 11459
intro 11460
mp 401 1886 1886
intro 11462
intro 11463
mp 689 1886 11464
intro 11465
dne 11466
mp 401 11461 11467
intro 11468
mp 690 11469 1886
intro 11470
mp 680 1886 1886
intro 11472
intro 11473
mp 682 1886 11474
intro 11475
dne 11476
mp 680 11471 11477
intro 11478
mp 675 1886 1886
intro 11480
intro 11481
mp 682 1886 11482
intro 11483
dne 11484
mp 675 11479 11485
intro 11486
mp 683 11487 1886
intro 11488
intro 11489
gen 11490
gen 11491
gen 11492
gen 11493
mp 696 11289 11494
intro 11495
s 11303
+ 11497 1
= 11498 11303
imp 11499 89
all 11500
imp 11501 89
spec 181 658 1886
+ 11322 1
= 11504 11303
imp 11505 89
all 11506
imp 11507 89
= 11498 11322
imp 11509 89
all 11510
imp 11511 89
+ 7587 270
s 11513
+ 11514 1
* 878 17
+ 11516 127
= 11515 11517
imp 11518 89
all 11519
imp 11520 89
+ 11517 1
= 11522 5
imp 11523 89
all 11524
imp 11525 89
= 11515 5
imp 11527 89
all 11528
imp 11529 89
imp 11526 11530
imp 11521 11531
* 1397 127
+ 11533 606
s 11534
+ 11535 1
= 11536 17
imp 11537 89
all 11538
imp 11539 89
= 11536 5
imp 11541 89
all 11542
imp 11543 89
imp 108 11544
imp 11540 11545
all 11546
s 658
spec 125 11548 1886
spec 11547 661 11549
spec 11532 658 11550
+ 7220 652
+ 11552 1
= 11553 11322
imp 11554 89
all 11555
imp 11556 89
= 11498 11552
imp 11558 89
all 11559
imp 11560 89
+ 7587 878
= 11515 11562
imp 11563 89
all 11564
imp 11565 89
+ 11562 1
= 11567 5
imp 11568 89
all 11569
imp 11570 89
imp 11571 11530
imp 11566 11572
+ 657 307
spec 11547 11574 11549
spec 11573 661 11575
+ 7220 307
+ 11577 1
= 11578 11552
imp 11579 89
all 11580
imp 11581 89
= 11498 11577
imp 11583 89
all 11584
imp 11585 89
+ 7587 652
= 11515 11587
imp 11588 89
all 11589
imp 11590 89
+ 11587 1
= 11592 5
imp 11593 89
all 11594
imp 11595 89
imp 11596 11530
imp 11591 11597
+ 657 397
spec 11547 11599 11549
spec 11598 11574 11600
= 11548 11599
= 11497 1
imp 11603 11530
spec 110 11548 1886
spec 11604 11599 11605
= 1 11577
addS 657 112
law 11608
refl 11599
law 11610
subst 11607 11599 11548 11609 11611
mp 11602 11606 11612
mp 11586 11601 11613
+ 7220 1
= 11615 7220
imp 11616 89
all 11617
imp 11618 89
+ 7587 1
= 11620 7587
imp 11621 89
all 11622
imp 11623 89
= 2832 5
imp 11625 89
all 11626
imp 11627 89
+ 7587 5
= 11592 11629
imp 11630 89
all 11631
imp 11632 89
imp 11628 11633
imp 11624 11634
+ 11533 1
= 11636 11533
imp 11637 89
all 11638
imp 11639 89
+ 11533 17
+ 11641 1
+ 11533 5
= 11642 11643
imp 11644 89
all 11645
imp 11646 89
imp 108 11647
imp 11640 11648
all 11649
+ 9542 1
= 11651 112
imp 11652 89
all 11653
imp 11654 89
+ 9542 17
+ 11656 1
= 11657 135
imp 11658 89
all 11659
imp 11660 89
imp 108 11661
imp 11655 11662
all 11663
all 11664
spec 144 657 1886
spec 11665 657 11666
spec 11650 397 11667
spec 11635 307 11668
spec 92 657 1886
mp 11619 11669 11670
mp 656 11671 1886
mp 11582 11614 11672
mp 11561 11576 11673
+ 952 1
= 11675 11322
imp 11676 89
all 11677
imp 11678 89
= 11553 952
imp 11680 89
all 11681
imp 11682 89
= 11567 11516
imp 11684 89
all 11685
imp 11686 89
+ 11516 1
= 11688 5
imp 11689 89
all 11690
imp 11691 89
imp 11692 11571
imp 11687 11693
+ 11533 1397
+ 11695 1
= 11696 17
imp 11697 89
all 11698
imp 11699 89
= 11696 5
imp 11701 89
all 11702
imp 11703 89
imp 108 11704
imp 11700 11705
all 11706
spec 125 11574 1886
spec 11707 660 11708
spec 11694 661 11709
* 652 168
+ 11711 1
= 11712 952
imp 11713 89
all 11714
imp 11715 89
= 11553 11711
imp 11717 89
all 11718
imp 11719 89
* 878 397
= 11567 11721
imp 11722 89
all 11723
imp 11724 89
+ 11721 1
= 11726 5
imp 11727 89
all 11728
imp 11729 89
imp 11730 11571
imp 11725 11731
* 307 6
spec 11707 11733 11708
spec 11732 660 11734
= 11574 11733
= 11552 1
imp 11737 11571
spec 110 11574 1886
spec 11738 11733 11739
= 1 11711
mulS 307 5
law 11742
refl 11733
law 11744
subst 11741 11733 11574 11743 11745
mp 11736 11740 11746
mp 11720 11735 11747
= 11726 1302
imp 11749 89
all 11750
imp 11751 89
imp 7416 11752
imp 7586 11753
= 5209 1397
imp 11755 89
all 11756
imp 11757 89
* 1397 17
+ 11759 1
= 11760 1398
imp 11761 89
all 11762
imp 11763 89
imp 108 11764
imp 11758 11765
all 11766
= 9441 112
imp 11768 89
all 11769
imp 11770 89
* 2324 17
+ 11772 1
= 11773 148
imp 11774 89
all 11775
imp 11776 89
imp 108 11777
imp 11771 11778
all 11779
all 11780
spec 157 307 1886
spec 11781 307 11782
spec 11767 6 11783
spec 11754 1 11784
mp 7582 11785 7620
mp 186 11786 1886
mp 11716 11748 11787
mp 11683 11710 11788
= 661 661
spec 11677 17 1886
mp 11790 11791 11436
intro 11792
mp 11679 11789 11793
mp 11557 11674 11794
mp 11512 11551 11795
= 661 658
= 11322 1
imp 11798 11526
spec 110 661 1886
spec 11799 658 11800
= 1 11303
refl 658
law 11803
subst 11802 658 270 1886 11804
subst 11798 270 658 11805 1886
mp 11797 11801 11806
mp 11508 11796 11807
mp 11502 11503 11808
intro 11809
imp 204 89
spec 336 1 1886
spec 335 5 11812
mp 11811 11813 1886
mp 186 11810 11814
intro 11815
dne 11816
intro 11817
intro 11818
intro 11819
gen 11820
gen 11821
gen 11822
gen 11823
gen 11824
gen 11825
mp 671 11496 11826
intro 11827
+ 5 261
= 11829 127
spec 10685 261 1886
* 5 522
+ 17 11832
= 11833 1
= 25 42
spec 15 5 1886
spec 11835 261 11836
subst 11834 262 127 11264 11837
mp 11830 11831 11838
intro 11839
mp 10687 1886 11840
intro 11841
gen 11842
mp 265 11257 11843
intro 11844
dne 11845
intro 11846
gen 11847
gen 11848
gen 11849
gen 11850
mp 651 11828 11851
intro 11852
* 6 270
s 11854
* 11855 1
* 10531 17
s 11857
= 11856 11858
imp 11859 89
all 11860
imp 11861 89
imp 8784 11862
all 11863
imp 11864 89
all 11865
imp 204 466
imp 346 11867
all 11868
* 6 606
s 11870
* 11871 1
* 9147 17
s 11873
= 11872 11874
imp 11875 89
all 11876
imp 11877 89
imp 517 11878
all 11879
imp 11880 89
all 11881
imp 11882 89
imp 11869 11883
imp 458 11884
spec 536 17 1886
spec 11885 5 11886
mp 587 11887 1886
mp 594 11888 1886
+ 10536 112
= 5 11890
imp 11891 89
all 11892
imp 11893 89
imp 11894 89
imp 11120 11895
imp 11896 89
imp 788 10177
imp 772 11898
all 11899
all 11900
imp 11901 89
imp 11897 11902
imp 11903 89
imp 11904 89
all 11905
imp 11906 89
s 11259
* 521 270
+ 11909 17
* 11908 11910
+ 270 11911
= 11912 556
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
imp 554 11917
imp 11918 89
* 10562 112
s 11920
* 10561 613
+ 11922 127
* 11921 11923
+ 613 11924
= 11925 615
imp 11926 89
all 11927
imp 11928 89
imp 11929 89
imp 612 11930
imp 11931 89
imp 622 11932
imp 605 11933
all 11934
all 11935
imp 11936 89
imp 11919 11937
imp 11938 89
s 416
* 255 127
+ 11941 5
* 11940 11942
+ 127 11943
spec 11905 11944 1886
= 25 521
imp 11946 89
all 11947
imp 11948 89
imp 121 8795
spec 175 5 1886
spec 11950 255 11951
= 128 521
imp 11953 89
all 11954
imp 11955 89
imp 3134 121
imp 4064 11957
imp 108 724
imp 1430 11959
all 11960
spec 125 5 1886
spec 11961 112 11962
spec 11958 255 11963
mp 3846 11964 1886
+ 9045 1
= 11966 521
imp 11967 89
all 11968
imp 11969 89
= 128 9045
imp 11971 89
all 11972
imp 11973 89
* 51 270
= 1445 11975
imp 11976 89
all 11977
imp 11978 89
+ 11975 1
= 11980 5
imp 11981 89
all 11982
imp 11983 89
imp 11984 3134
imp 11979 11985
imp 108 9974
imp 3892 11987
all 11988
spec 125 112 1886
spec 11989 7715 11990
spec 11986 255 11991
= 112 7715
imp 3851 3134
spec 110 112 1886
spec 11994 7715 11995
= 1 9045
spec 56 112 1886
refl 7715
law 11999
subst 11997 7715 112 11998 12000
mp 11993 11996 12001
mp 11974 11992 12002
= 128 127
imp 12004 89
all 12005
imp 12006 89
= 313 397
imp 12008 89
all 12009
imp 12010 89
= 313 307
imp 12012 89
all 12013
imp 12014 89
= 11980 657
imp 12016 89
all 12017
imp 12018 89
imp 3134 12019
imp 12015 12020
= 313 652
imp 12022 89
all 12023
imp 12024 89
+ 2664 1
= 12026 952
imp 12027 89
all 12028
imp 12029 89
imp 108 12030
imp 12025 12031
all 12032
= 12026 148
imp 12034 89
all 12035
imp 12036 89
imp 108 12037
imp 587 12038
all 12039
all 12040
spec 157 51 1886
spec 12041 168 12042
spec 12033 112 12043
spec 12021 112 12044
spec 341 17 1886
mp 12011 12045 12046
spec 92 112 1886
mp 12007 12047 12048
mp 11970 12003 12049
mp 11956 11965 12050
mp 11949 11952 12051
mp 554 1886 12052
* 1 11942
+ 12054 127
* 12055 256
+ 12056 5
= 11944 12057
spec 11914 12055 1886
s 564
* 12060 11910
+ 270 12061
* 1 11910
+ 12063 270
* 12064 522
+ 12065 17
= 12062 12066
s 11121
* 10530 606
+ 12069 5
* 12068 12070
+ 606 12071
* 1 12070
+ 12073 606
* 12074 10531
+ 12075 5
= 12072 12076
all 12077
s 11144
* 10561 17
+ 12080 5
* 12079 12081
+ 17 12082
* 1 12081
+ 12084 17
* 12085 10562
+ 12086 5
= 12083 12087
all 12088
all 12089
spec 549 255 1886
spec 12090 127 12091
spec 12078 5 12092
spec 12067 1 12093
mp 12058 12059 12094
intro 12095
mp 11916 12053 12096
intro 12097
mp 11919 1886 12098
= 11199 11924
imp 12100 89
all 12101
imp 12102 89
* 9704 1
= 12104 5
imp 12105 89
all 12106
imp 12107 89
+ 779 5
= 12109 9741
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
imp 9740 12114
imp 12115 89
imp 12108 12116
imp 9748 12117
+ 12069 112
* 11858 12119
= 169 9750
imp 12121 89
all 12122
imp 12123 89
+ 9755 17
= 812 12125
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
imp 12124 12130
imp 12131 89
* 9750 1
= 12133 5
imp 12134 89
all 12135
imp 12136 89
+ 812 5
= 12138 12125
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
imp 12124 12143
imp 12144 89
imp 12137 12145
imp 12132 12146
all 12147
= 169 10298
imp 12149 89
all 12150
imp 12151 89
+ 10303 17
= 1351 12153
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
imp 12152 12158
imp 12159 89
* 10298 1
= 12161 5
imp 12162 89
all 12163
imp 12164 89
+ 1351 5
= 12166 12153
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
imp 12152 12171
imp 12172 89
imp 12165 12173
imp 12160 12174
all 12175
all 12176
= 1600 556
imp 12178 89
all 12179
imp 12180 89
imp 12181 89
imp 554 12182
imp 12183 89
+ 1600 5
= 12185 556
imp 12186 89
all 12187
imp 12188 89
imp 12189 89
imp 554 12190
imp 12191 89
imp 568 12192
imp 12184 12193
all 12194
all 12195
all 12196
spec 582 606 1886
spec 12197 270 12198
spec 12177 5 12199
spec 12148 1 12200
spec 12118 12120 12201
mp 622 12202 1886
= 11199 11921
imp 12204 89
all 12205
imp 12206 89
* 878 613
s 12208
* 12209 127
s 12210
= 12104 12211
imp 12212 89
all 12213
imp 12214 89
* 12211 5
= 12104 12216
imp 12217 89
all 12218
imp 12219 89
imp 12215 12220
= 12133 17
imp 12222 89
all 12223
imp 12224 89
= 12133 69
imp 12226 89
all 12227
imp 12228 89
imp 12225 12229
all 12230
spec 366 11855 1886
spec 12231 11858 12232
spec 12221 12119 12233
= 7 606
imp 12235 89
all 12236
imp 12237 89
* 6 613
s 12239
* 12240 1
= 12241 12211
imp 12242 89
all 12243
imp 12244 89
imp 12238 12245
spec 12246 5 1886
mp 605 12247 1886
mp 12207 12234 12248
mp 12103 12203 12249
intro 12250
intro 12251
gen 12252
gen 12253
mp 11936 12099 12254
intro 12255
mp 11939 11945 12256
intro 12257
mp 11907 1886 12258
intro 12259
gen 12260
mp 11866 11889 12261
intro 12262
dne 12263
intro 12264
intro 12265
intro 12266
gen 12267
gen 12268
gen 12269
gen 12270
mp 646 11853 12271
intro 12272
mp 554 1886 1886
intro 12274
intro 12275
mp 562 1886 12276
intro 12277
dne 12278
mp 554 1886 12279
mp 560 1886 1886
intro 12281
intro 12282
mp 562 1886 12283
intro 12284
dne 12285
+ 606 17
= 12287 11890
imp 12288 89
all 12289
imp 12290 89
= 11121 17
imp 12292 89
all 12293
+ 613 112
+ 10567 127
= 12295 12296
imp 12297 89
all 12298
imp 12299 89
* 8 10531
+ 12301 112
= 12287 12302
spec 12298 8 1886
* 18 10562
+ 12305 127
= 6569 12306
* 5 10531
+ 12308 112
= 1 613
refl 606
law 12311
subst 12310 606 12309 1886 12312
* 17 10562
+ 12314 127
+ 12315 1
= 12316 12306
* 10562 5
= 1 12318
refl 11121
law 12320
subst 12319 11121 17 1886 12321
subst 1749 17 11121 12322 7106
+ 12315 12318
= 12324 1
* 1 5627
* 5 5627
+ 271 112
+ 12327 12328
+ 5 12329
+ 5619 12330
+ 12326 12331
+ 1 12332
= 1 12306
= 12306 1
+ 12327 271
+ 5 12336
+ 5619 12337
+ 12326 12338
+ 1 12339
+ 12340 112
* 270 606
* 5 12342
* 17 12342
+ 12344 7097
+ 17 12345
+ 1122 12346
+ 12343 12347
+ 5 12348
+ 12349 127
= 12350 1
+ 12339 112
+ 1 12352
+ 12348 127
+ 5 12354
= 12355 8
= 12354 1
+ 12338 112
+ 12326 12358
+ 12347 127
+ 12343 12360
+ 12343 1
= 12361 12362
= 12360 1
+ 12337 112
+ 5619 12365
+ 12346 127
+ 1122 12367
+ 1122 1
= 12368 12369
= 12367 1
+ 12336 112
+ 5 12372
+ 12345 127
+ 17 12374
= 12375 25
+ 12345 1
+ 7097 1
+ 12344 12378
= 12377 12379
* 606 613
* 112 12381
+ 12382 5
+ 12383 1
+ 12382 8
= 12384 12385
all 12386
spec 23 12327 1886
spec 12387 271 12388
spec 12380 112 12389
refl 12373
law 12391
subst 12376 12372 12329 12390 12392
+ 12346 1
+ 17 12377
= 12394 12395
+ 112 8
= 159 12397
all 12398
spec 23 5 1886
spec 12399 12336 12400
spec 12396 112 12401
subst 12371 12373 12330 12393 12402
refl 12366
law 12404
subst 12370 12365 12330 12403 12405
+ 12347 1
+ 1122 12394
= 12407 12408
+ 5002 5
+ 12410 1
+ 5002 8
= 12411 12412
all 12413
spec 23 5619 1886
spec 12414 12337 12415
spec 12409 112 12416
subst 12364 12366 12331 12406 12417
refl 12359
law 12419
subst 12363 12358 12331 12418 12420
+ 12348 1
+ 12343 12407
= 12422 12423
* 17 12381
+ 12425 5
+ 12426 1
+ 12425 8
= 12427 12428
all 12429
spec 23 12326 1886
spec 12430 12338 12431
spec 12424 112 12432
subst 12357 12359 12332 12421 12433
refl 12353
law 12435
subst 12356 12352 12332 12434 12436
+ 12349 1
+ 5 12422
= 12438 12439
spec 23 1 1886
spec 22 12339 12441
spec 12440 112 12442
subst 12351 12353 12333 12437 12443
= 12306 11294
= 12305 1
+ 5627 270
+ 51 12447
* 13 12448
+ 5 17
+ 12342 606
+ 51 12451
* 12450 12452
= 12453 1
+ 12326 5619
+ 1 12455
+ 12456 12337
+ 12343 1122
+ 5 12458
+ 12459 12346
= 12460 1
+ 12455 12337
+ 1 12462
+ 12458 12346
+ 5 12464
= 12465 8
+ 12458 1
+ 12343 12369
= 12467 12468
spec 12430 5619 12431
spec 12469 12337 12470
refl 12463
law 12472
subst 12466 12462 12339 12471 12473
+ 12459 1
+ 5 12467
= 12475 12476
spec 22 12455 12441
spec 12477 12337 12478
subst 12461 12463 12340 12474 12479
* 1 12448
* 5 12448
+ 12481 12482
* 5 12452
* 17 12452
+ 12484 12485
= 12486 1
+ 12456 12482
+ 12459 12485
= 12489 12475
= 12485 1
* 5 51
* 5 12447
+ 12492 12493
* 17 51
* 17 12451
+ 12495 12496
= 12497 1
+ 5 12493
+ 17 12496
= 12500 25
+ 12342 1
* 17 12502
+ 12344 70
= 12503 12504
* 112 8
+ 148 355
= 12506 12507
all 12508
spec 74 5 1886
spec 12509 5627 12510
spec 12505 270 12511
refl 12499
law 12513
subst 12501 12493 12336 12512 12514
+ 1 12496
= 12497 12516
refl 12494
law 12518
subst 12517 12492 5 6263 12519
subst 12498 12499 12337 12515 12520
* 17 313
+ 12495 70
= 12522 12523
spec 12509 51 12510
spec 12524 12447 12525
subst 12491 12494 12337 12521 12526
refl 12488
law 12528
subst 12490 12482 12337 12527 12529
+ 1 12485
= 12486 12531
= 12484 1
* 1 12447
+ 52 12534
* 5 12451
+ 12492 12536
= 12537 1
+ 1 12534
+ 5 12536
= 12540 8
* 5 12502
+ 12343 59
= 12542 12543
spec 74 1 1886
spec 73 5627 12545
spec 12544 270 12546
refl 12539
law 12548
subst 12541 12534 12455 12547 12549
+ 1 12536
= 12537 12551
spec 53 1 1886
refl 12535
law 12554
subst 12552 52 1 12553 12555
subst 12538 12539 12456 12550 12556
* 5 313
+ 12492 59
= 12558 12559
spec 73 51 12545
spec 12560 12447 12561
subst 12533 12535 12456 12557 12562
refl 12483
law 12564
subst 12532 12481 12456 12563 12565
subst 12487 12488 12457 12530 12566
* 12450 1
+ 59 70
= 12568 12569
spec 80 1 1886
spec 79 5 12571
spec 12570 12448 12572
subst 12454 12483 12457 12567 12573
subst 12454 12457 12340 12480 12574
* 13 10531
* 12450 10562
= 12577 12568
= 10562 1
+ 12447 51
+ 12451 51
= 12581 1
+ 51 270
+ 5627 12583
+ 12342 313
+ 51 12502
= 12585 12586
+ 12381 8
+ 12381 1
+ 5 12589
= 12588 12590
all 12591
spec 34 5627 1886
spec 12592 51 12593
spec 12587 270 12594
+ 5627 6612
+ 606 51
+ 12342 12597
= 12598 12502
+ 1 606
= 1592 12600
spec 15 270 1886
spec 12601 51 12602
refl 12596
law 12604
subst 12599 6612 12583 12603 12605
+ 12451 1
+ 12342 1592
= 12607 12608
+ 12381 5
+ 12610 1
= 12611 12588
all 12612
spec 23 5627 1886
spec 12613 270 12614
spec 12609 51 12615
subst 12582 12596 12584 12606 12616
subst 12582 12584 12448 12595 12617
s 12447
= 1 12581
+ 12447 0
s 12621
+ 12451 0
s 12623
= 12624 193
add0 12447
law 12626
refl 12622
law 12628
subst 12625 12621 12447 12627 12629
addS 12447 0
law 12631
subst 12582 12622 12619 12630 12632
refl 12580
law 12634
subst 12620 12580 12619 12633 12635
= 10562 193
= 10561 1
* 6598 270
* 12583 606
= 12640 1
+ 270 5627
spec 12601 5627 12602
+ 11975 5627
* 51 606
+ 12645 12342
+ 1 12342
= 12646 12647
spec 56 270 1886
refl 12644
law 12650
subst 12648 11975 270 12649 12651
* 12583 1
+ 55 1384
= 12653 12654
+ 51 5
* 12656 1
+ 55 59
= 12657 12658
all 12659
spec 80 51 1886
spec 12660 127 12661
spec 12655 270 12662
subst 12641 12644 12642 12652 12663
subst 12641 12642 12447 12643 12664
= 10561 6349
= 652 1
= 1 6612
= 6612 1
+ 127 0
s 12670
= 6188 193
add0 127
law 12673
refl 12671
law 12675
subst 12672 12670 127 12674 12676
addS 127 0
law 12678
subst 12669 12671 307 12677 12679
refl 6610
law 12681
subst 12668 6610 307 12680 12682
subst 12667 6610 6598 6615 12683
refl 10530
law 12685
subst 12666 307 6598 12684 12686
subst 12638 12639 12447 12665 12687
refl 10531
law 12689
subst 12637 10530 12447 12688 12690
subst 12579 12619 12580 12636 12691
subst 12579 12580 12448 12618 12692
refl 12576
law 12694
subst 12578 10531 12448 12693 12695
= 12305 10567
spec 11835 1 11836
refl 12301
law 12699
subst 12697 8 13 12698 12700
subst 12446 12576 12449 12696 12701
subst 12446 12449 12340 12575 12702
refl 12302
law 12704
subst 12445 12301 12340 12703 12705
subst 12335 12341 12333 12444 12706
subst 12334 12302 12333 12707 12705
+ 12330 12456
+ 7097 127
+ 12344 12710
+ 17 12711
+ 12712 12459
= 12713 1
+ 5619 12329
+ 12326 12715
+ 1 12716
+ 5 12717
+ 1122 12711
+ 12343 12719
+ 5 12720
+ 17 12721
= 12722 1
+ 5 12716
+ 1 12724
+ 17 12720
+ 5 12726
= 12727 8
= 12726 1
+ 5 12715
+ 12326 12730
+ 17 12719
+ 12343 12732
= 12733 12362
+ 17 12369
+ 1122 25
= 12735 12736
+ 5 113
= 12397 12738
all 12739
spec 34 5 1886
spec 12740 5619 12741
spec 12737 12329 12742
refl 12731
law 12744
subst 12734 12730 12331 12743 12745
+ 17 12362
+ 12343 25
= 12747 12748
spec 12740 12326 12741
spec 12749 12715 12750
subst 12729 12731 12332 12746 12751
refl 12725
law 12753
subst 12728 12724 12332 12752 12754
spec 12740 1 12741
spec 32 12716 12756
subst 12723 12725 12333 12755 12757
+ 12329 12456
+ 5 12759
+ 12711 12459
+ 17 12761
= 12762 25
= 12761 1
+ 5619 12328
+ 12326 12765
+ 1 12766
+ 12327 12767
+ 1122 12710
+ 12343 12769
+ 5 12770
+ 12344 12771
= 12772 1
+ 12327 12766
+ 1 12774
+ 12344 12770
+ 5 12776
= 12777 8
= 12776 1
+ 12327 12765
+ 12326 12780
+ 12344 12769
+ 12343 12782
= 12783 12362
+ 12344 12369
+ 12344 1
+ 1122 12786
= 12785 12787
+ 12382 1
+ 5 12789
= 12385 12790
all 12791
spec 34 12327 1886
spec 12792 5619 12793
spec 12788 12328 12794
refl 12781
law 12796
subst 12784 12780 12715 12795 12797
+ 12344 12362
+ 12343 12786
= 12799 12800
spec 12792 12326 12793
spec 12801 12765 12802
subst 12779 12781 12716 12798 12803
refl 12775
law 12805
subst 12778 12774 12716 12804 12806
+ 12344 8
+ 5 12786
= 12808 12809
spec 12792 1 12793
spec 12810 12766 12811
subst 12773 12775 12717 12807 12812
+ 12328 12456
+ 12327 12814
+ 12710 12459
+ 12344 12816
= 12817 12786
= 12816 1
+ 5619 112
+ 12326 12820
+ 1 12821
+ 271 12822
+ 1122 127
+ 12343 12824
+ 5 12825
+ 7097 12826
= 12827 1
+ 271 12821
+ 1 12829
+ 7097 12825
+ 5 12831
= 12832 8
= 12831 1
+ 271 12820
+ 12326 12835
+ 7097 12824
+ 12343 12837
= 12838 12362
+ 7097 12369
+ 1122 12378
= 12840 12841
+ 7914 8
+ 7914 1
+ 5 12844
= 12843 12845
all 12846
spec 34 271 1886
spec 12847 5619 12848
spec 12842 112 12849
refl 12836
law 12851
subst 12839 12835 12765 12850 12852
+ 7097 12362
+ 12343 12378
= 12854 12855
spec 12847 12326 12848
spec 12856 12820 12857
subst 12834 12836 12766 12853 12858
refl 12830
law 12860
subst 12833 12829 12766 12859 12861
+ 7097 8
+ 5 12378
= 12863 12864
spec 12847 1 12848
spec 12865 12821 12866
subst 12828 12830 12767 12862 12867
+ 112 12456
+ 271 12869
+ 127 12459
+ 7097 12871
= 12872 12378
= 12871 1
+ 112 12455
+ 1 12875
+ 127 12458
+ 5 12877
= 12878 8
= 12877 1
+ 112 5619
+ 12326 12881
+ 127 1122
+ 12343 12883
= 12884 12362
= 128 11294
spec 15 112 1886
spec 12886 5619 12887
refl 12882
law 12889
subst 12885 12881 12820 12888 12890
+ 127 12362
+ 12343 128
= 12892 12893
+ 270 8
+ 5 1445
= 12895 12896
all 12897
spec 34 112 1886
spec 12898 12326 12899
spec 12894 5619 12900
subst 12880 12882 12821 12891 12901
refl 12876
law 12903
subst 12879 12875 12821 12902 12904
spec 12898 1 12899
spec 6605 12455 12906
subst 12874 12876 12822 12905 12907
refl 12870
law 12909
subst 12873 12869 12822 12908 12910
+ 12710 1
+ 7097 128
= 12912 12913
+ 7914 5
+ 12915 1
= 12916 12843
all 12917
spec 23 271 1886
spec 12918 112 12919
spec 12914 12456 12920
subst 12819 12870 12823 12911 12921
subst 12819 12823 12767 12868 12922
refl 12815
law 12924
subst 12818 12814 12767 12923 12925
+ 12711 1
+ 12344 12912
= 12927 12928
spec 12387 12328 12388
spec 12929 12456 12930
subst 12764 12815 12768 12926 12931
subst 12764 12768 12717 12813 12932
refl 12760
law 12934
subst 12763 12759 12717 12933 12935
+ 12712 1
+ 17 12927
= 12937 12938
spec 12399 12329 12400
spec 12939 12456 12940
subst 12714 12760 12718 12936 12941
subst 12714 12718 12333 12758 12942
+ 12330 11121
+ 12712 12318
= 12945 12937
= 12318 1
* 12448 1
* 12452 5
= 12949 1
* 12447 1
+ 55 12951
* 12451 5
+ 236 12953
= 12954 1
+ 1 12951
+ 5 12953
= 12957 8
= 12953 1
+ 5677 1384
* 12342 5
+ 12961 7838
= 12962 1
+ 12326 1384
+ 12343 7838
= 12965 12362
= 1643 6349
spec 66 270 1886
spec 12967 1 12968
refl 12964
law 12970
subst 12966 1384 5619 12969 12971
+ 1 7838
= 12962 12973
= 12961 1
* 127 5619
* 270 1122
= 12977 1
* 3488 270
* 271 1
* 5 1384
= 12980 12981
spec 85 127 6479
spec 12982 270 12983
* 991 270
* 5658 606
= 12986 6349
spec 5620 1 5621
refl 12985
law 12989
subst 12987 991 3488 12988 12990
= 1 12986
spec 7842 1 7843
spec 5661 270 12993
subst 12992 12985 12976 12994 12990
subst 12978 12985 12979 12991 12995
subst 12978 12979 12326 12984 12996
* 270 7838
= 12998 1384
refl 5678
law 13000
subst 12999 1384 5619 12969 13001
* 12342 1
* 270 1643
= 13003 13004
spec 7842 270 7843
spec 13005 1 13006
subst 12975 5678 12976 13002 13007
subst 12975 12976 12326 12997 13008
refl 12960
law 13010
subst 12974 5677 12326 13009 13011
subst 12963 12964 12455 12972 13012
* 12451 1
+ 13003 1643
= 13014 13015
* 12610 1
* 12381 1
+ 13018 59
= 13017 13019
all 13020
spec 80 5627 1886
spec 13021 270 13022
spec 13016 1 13023
subst 12959 12960 12455 13013 13024
refl 12956
law 13026
subst 12958 12951 12455 13025 13027
+ 1 12953
= 12954 13029
refl 12952
law 13031
subst 13030 55 1 2986 13032
subst 12955 12956 12456 13028 13033
* 12452 1
+ 55 13014
= 13035 13036
spec 12660 12447 12661
spec 13037 1 13038
subst 12950 12952 12456 13034 13039
= 12318 64
subst 13041 10531 12448 12693 12321
subst 12947 12948 12456 13040 13042
refl 12944
law 13044
subst 12946 11121 12456 13043 13045
+ 1 12318
= 12324 13047
= 12315 1
= 12315 11294
= 12314 1
= 12314 70
refl 12308
law 13053
subst 13052 10531 12448 12693 13054
subst 13051 12482 12337 12527 13055
refl 12309
law 13057
subst 13050 12308 12337 13056 13058
subst 13049 12365 12330 12403 13059
+ 12309 11121
refl 13061
law 13062
subst 13048 12309 12330 13060 13063
subst 12325 12944 12709 13046 13064
subst 12325 12709 12333 12943 13065
subst 12325 12333 12302 12708 13066
subst 12317 11121 17 12323 13067
subst 12307 12309 606 12313 13068
mp 12303 12304 13069
intro 13070
mp 12300 1886 13071
intro 13072
gen 13073
mp 12294 1886 13074
intro 13075
dne 13076
mp 12291 1886 13077
intro 13078
gen 13079
mp 559 12286 13080
intro 13081
dne 13082
mp 573 12280 13083
intro 13084
intro 13085
intro 13086
gen 13087
gen 13088
gen 13089
gen 13090
gen 13091
mp 583 12273 13092
intro 13093
+ 5613 17
* 755 13095
+ 112 13096
= 13097 1
* 1 5635
* 1 5008
* 112 112
* 17 13101
* 1 13102
+ 17 5008
+ 5 13104
+ 13103 13105
+ 13100 13106
+ 13099 13107
+ 64 13108
* 5 13095
+ 13110 112
* 13111 307
+ 13112 17
= 1 13113
= 13113 1
+ 13103 13104
+ 13100 13116
+ 13099 13117
+ 64 13118
+ 13119 5
* 5 5615
* 127 127
* 112 13122
* 5 13123
+ 112 2987
+ 13124 13125
+ 5624 13126
+ 13121 13127
+ 4789 13128
+ 13129 17
= 13130 1
+ 13118 5
+ 64 13132
+ 13128 17
+ 4789 13134
+ 4789 1
= 13135 13136
= 13134 1
+ 13117 5
+ 13099 13139
+ 13127 17
+ 13121 13141
+ 13121 1
= 13142 13143
= 13141 1
+ 13116 5
+ 13100 13146
+ 13126 17
+ 5624 13148
+ 5624 1
= 13149 13150
= 13148 1
+ 13104 5
+ 13103 13153
+ 13125 17
+ 13124 13155
+ 13124 1
= 13156 13157
= 13155 1
+ 5 5008
+ 17 13160
+ 112 25
+ 17 113
= 13162 13163
spec 6606 5 6607
spec 13164 5008 13165
+ 5008 5
+ 17 13167
+ 2987 17
+ 112 13169
= 13170 113
+ 2987 1
+ 1 2987
= 13172 13173
spec 15 5008 1886
spec 13174 5 13175
refl 13168
law 13177
subst 13171 13167 13160 13176 13178
+ 13125 1
+ 112 13172
= 13180 13181
spec 6625 5008 6626
spec 13182 5 13183
subst 13159 13168 13161 13179 13184
subst 13159 13161 13105 13166 13185
refl 13154
law 13187
subst 13158 13153 13105 13186 13188
+ 13126 1
+ 13124 13180
= 13190 13191
* 270 270
* 127 13193
* 17 13194
+ 13195 5
+ 13196 1
+ 13195 8
= 13197 13198
all 13199
spec 23 13103 1886
spec 13200 13104 13201
spec 13192 5 13202
subst 13152 13154 13106 13189 13203
refl 13147
law 13205
subst 13151 13146 13106 13204 13206
+ 13127 1
+ 5624 13190
= 13208 13209
* 17 5627
+ 13211 5
+ 13212 1
+ 13211 8
= 13213 13214
all 13215
spec 23 13100 1886
spec 13216 13116 13217
spec 13210 5 13218
subst 13145 13147 13107 13207 13219
refl 13140
law 13221
subst 13144 13139 13107 13220 13222
+ 13128 1
+ 13121 13208
= 13224 13225
* 17 886
+ 13227 5
+ 13228 1
+ 13227 8
= 13229 13230
all 13231
spec 23 13099 1886
spec 13232 13117 13233
spec 13226 5 13234
subst 13138 13140 13108 13223 13235
refl 13133
law 13237
subst 13137 13132 13108 13236 13238
+ 13129 1
+ 4789 13224
= 13240 13241
+ 13167 1
+ 5008 8
= 13243 13244
all 13245
spec 23 64 1886
spec 13246 13118 13247
spec 13242 5 13248
subst 13131 13133 13109 13239 13249
= 13113 42
= 13112 1
+ 13100 17
+ 64 13253
* 13254 6542
+ 5624 112
+ 4789 13256
* 13257 6598
= 13258 1
+ 64 13099
+ 13260 13117
+ 4789 13121
+ 13262 1
+ 4789 13143
= 13263 13264
spec 13246 13099 13247
spec 13265 13117 13266
* 64 6542
* 13253 6542
+ 13268 13269
* 4789 6598
* 13256 6598
+ 13271 13272
= 13273 1
+ 13260 13269
+ 13262 13272
= 13276 13263
= 13272 1
+ 13100 13103
+ 13279 13104
+ 5624 13124
+ 13281 1
+ 5624 13157
= 13282 13283
spec 13216 13103 13217
spec 13284 13104 13285
* 13100 6542
* 17 6542
+ 13287 13288
* 5624 6598
* 112 6598
+ 13290 13291
= 13292 1
+ 13279 13288
+ 13281 13291
= 13295 13282
= 13291 1
+ 12495 5008
* 112 51
+ 13299 2987
= 13300 13173
spec 53 17 1886
refl 13298
law 13303
subst 13301 12495 17 13302 13304
* 112 313
+ 13299 355
= 13306 13307
* 127 8
+ 5022 991
= 13309 13310
all 13311
spec 74 17 1886
spec 13312 51 13313
spec 13308 112 13314
subst 13297 13298 13104 13305 13315
refl 13294
law 13317
subst 13296 13288 13104 13316 13318
+ 1 13291
= 13292 13320
= 13290 1
* 13100 51
* 13100 112
+ 13323 13324
* 5624 51
* 5624 127
+ 13326 13327
= 13328 1
+ 13100 13324
+ 5624 13327
= 13331 13150
= 13327 1
* 5008 112
* 1 13334
* 2987 127
* 5 13336
= 13337 59
* 2987 1
* 112 991
= 13339 13340
all 6490
spec 86 17 1886
spec 13342 112 13343
spec 13341 112 13344
refl 13335
law 13346
subst 13338 13334 13102 13345 13347
* 5624 1
* 5 13339
= 13349 13350
spec 85 5008 6479
spec 13351 112 13352
subst 13333 13335 13103 13348 13353
refl 13330
law 13355
subst 13332 13324 13103 13354 13356
+ 1 13327
= 13328 13358
spec 53 13100 1886
refl 13325
law 13361
subst 13359 13323 13100 13360 13362
subst 13329 13330 13279 13357 13363
* 5624 313
+ 13326 13349
= 13365 13366
* 13211 8
* 13211 5
* 13211 1
+ 13369 13370
= 13368 13371
all 13372
spec 74 13100 1886
spec 13373 51 13374
spec 13367 112 13375
subst 13322 13325 13279 13364 13376
refl 13289
law 13378
subst 13321 13287 13279 13377 13379
subst 13293 13294 13280 13319 13380
* 13256 1
+ 13349 355
= 13382 13383
* 13212 1
+ 13370 59
= 13385 13386
all 13387
spec 80 13100 1886
spec 13388 17 13389
spec 13384 6542 13390
subst 13278 13289 13280 13381 13391
subst 13278 13280 13117 13286 13392
refl 13275
law 13394
subst 13277 13269 13117 13393 13395
+ 1 13272
= 13273 13397
= 13271 1
* 64 51
* 64 112
+ 13400 13401
* 4789 51
* 4789 127
+ 13403 13404
= 13405 1
+ 64 13401
+ 4789 13404
= 13408 13136
* 4789 1
* 5 70
= 13410 13411
spec 85 5 6479
spec 13412 112 13413
refl 13407
law 13415
subst 13409 13401 13099 13414 13416
+ 1 13404
= 13405 13418
spec 53 64 1886
refl 13402
law 13421
subst 13419 13400 64 13420 13422
subst 13406 13407 13260 13417 13423
* 4789 313
+ 13403 13410
= 13425 13426
* 5008 8
* 5008 5
* 5008 1
+ 13429 13430
= 13428 13431
all 13432
spec 74 64 1886
spec 13433 51 13434
spec 13427 112 13435
subst 13399 13402 13260 13424 13436
refl 13270
law 13438
subst 13398 13268 13260 13437 13439
subst 13274 13275 13261 13396 13440
* 13257 1
+ 13410 13382
= 13442 13443
* 13167 1
+ 13430 59
= 13445 13446
all 13447
spec 80 64 1886
spec 13448 13253 13449
spec 13444 6542 13450
subst 13259 13270 13261 13441 13451
subst 13259 13261 13119 13267 13452
* 13254 397
* 13257 307
= 13455 13442
= 307 1
spec 12886 51 12887
= 1 6610
= 6610 1
= 12671 193
add0 112
law 13462
refl 6577
law 13464
subst 13461 6296 112 13463 13465
addS 112 0
law 13467
subst 13460 6577 397 13466 13468
refl 6573
law 13470
subst 13459 6573 397 13469 13471
subst 13457 6573 6542 13458 13472
refl 13454
law 13474
subst 13456 397 6542 13473 13475
* 1 307
= 13112 13477
= 13111 1
+ 64 13100
+ 13480 17
+ 4789 5624
+ 13482 1
+ 4789 13150
= 13483 13484
spec 13246 13100 13247
spec 13485 17 13486
= 13111 6569
= 13110 1
* 1 13160
* 5 25
+ 4789 59
= 13491 13492
spec 73 5 12545
spec 13493 5008 13494
= 13110 59
= 13095 1
= 13095 42
spec 5649 17 5650
refl 539
law 13500
subst 13498 447 5008 13499 13501
subst 13497 13167 13160 13176 13502
refl 542
law 13504
subst 13496 539 13160 13503 13505
subst 13489 13490 13480 13495 13506
refl 543
law 13508
subst 13488 542 13480 13507 13509
subst 13479 13481 13254 13487 13510
refl 544
law 13512
subst 13478 543 13254 13511 13513
subst 13252 13454 13255 13476 13514
subst 13252 13255 13119 13453 13515
refl 545
law 13517
subst 13251 544 13119 13516 13518
subst 13115 13120 13109 13250 13519
subst 13114 545 13109 13520 13518
+ 13103 13160
+ 13100 13522
+ 13099 13523
+ 64 13524
+ 17 13525
+ 17 2987
+ 13124 13527
+ 5624 13528
+ 13121 13529
+ 4789 13530
+ 112 13531
= 13532 1
+ 17 13524
+ 64 13534
+ 112 13530
+ 4789 13536
= 13537 13136
= 13536 1
+ 17 13523
+ 13099 13540
+ 112 13529
+ 13121 13542
= 13543 13143
= 13542 1
+ 17 13522
+ 13100 13546
+ 112 13528
+ 5624 13548
= 13549 13150
= 13548 1
+ 13103 13161
+ 112 13527
+ 13124 13553
= 13554 13157
refl 13552
law 13556
subst 13555 13161 13105 13166 13557
+ 112 13157
+ 13124 113
= 13559 13560
spec 6606 13103 6607
spec 13561 13160 13562
subst 13551 13552 13106 13558 13563
refl 13547
law 13565
subst 13550 13546 13106 13564 13566
+ 112 13150
+ 5624 113
= 13568 13569
spec 6606 13100 6607
spec 13570 13522 13571
subst 13545 13547 13107 13567 13572
refl 13541
law 13574
subst 13544 13540 13107 13573 13575
+ 112 13143
+ 13121 113
= 13577 13578
spec 6606 13099 6607
spec 13579 13523 13580
subst 13539 13541 13108 13576 13581
refl 13535
law 13583
subst 13538 13534 13108 13582 13584
+ 112 13136
+ 4789 113
= 13586 13587
spec 6606 64 6607
spec 13588 13524 13589
subst 13533 13535 13109 13585 13590
= 13097 113
= 13096 1
+ 1 1192
+ 51 13594
* 13595 13160
+ 5 5630
+ 51 13597
* 13598 13527
= 13599 1
+ 13099 13279
+ 64 13601
+ 13160 13602
+ 13121 13281
+ 4789 13604
+ 13527 13605
= 13606 1
+ 13103 5008
+ 13100 13608
+ 13099 13609
+ 64 13610
+ 5 13611
+ 13124 2987
+ 5624 13613
+ 13121 13614
+ 4789 13615
+ 17 13616
= 13617 1
+ 5 13610
+ 64 13619
+ 17 13615
+ 4789 13621
= 13622 13136
= 13621 1
+ 5 13609
+ 13099 13625
+ 17 13614
+ 13121 13627
= 13628 13143
= 13627 1
+ 5 13608
+ 13100 13631
+ 17 13613
+ 5624 13633
= 13634 13150
+ 17 13157
+ 13124 25
= 13636 13637
spec 12740 13103 12741
spec 13638 5008 13639
refl 13632
law 13641
subst 13635 13631 13522 13640 13642
+ 17 13150
+ 5624 25
= 13644 13645
spec 12740 13100 12741
spec 13646 13608 13647
subst 13630 13632 13523 13643 13648
refl 13626
law 13650
subst 13629 13625 13523 13649 13651
+ 17 13143
+ 13121 25
= 13653 13654
spec 12740 13099 12741
spec 13655 13609 13656
subst 13624 13626 13524 13652 13657
refl 13620
law 13659
subst 13623 13619 13524 13658 13660
+ 17 13136
+ 4789 25
= 13662 13663
spec 12740 64 12741
spec 13664 13610 13665
subst 13618 13620 13525 13661 13666
+ 5008 13602
+ 5 13668
+ 2987 13605
+ 17 13670
= 13671 25
= 13670 1
+ 5008 13601
+ 64 13674
+ 2987 13604
+ 4789 13676
= 13677 13136
= 13676 1
+ 5008 13279
+ 13099 13680
+ 2987 13281
+ 13121 13682
= 13683 13143
= 13682 1
+ 5008 13103
+ 13100 13686
+ 2987 13124
+ 5624 13688
= 13689 13150
spec 13174 13103 13175
refl 13687
law 13692
subst 13690 13686 13608 13691 13693
+ 2987 13150
+ 5624 13172
= 13695 13696
+ 5627 8
+ 5627 1
+ 5 13699
= 13698 13700
all 13701
spec 34 5008 1886
spec 13702 13100 13703
spec 13697 13103 13704
subst 13685 13687 13609 13694 13705
refl 13681
law 13707
subst 13684 13680 13609 13706 13708
+ 2987 13143
+ 13121 13172
= 13710 13711
spec 13702 13099 13703
spec 13712 13279 13713
subst 13679 13681 13610 13709 13714
refl 13675
law 13716
subst 13678 13674 13610 13715 13717
+ 2987 13136
+ 4789 13172
= 13719 13720
spec 13702 64 13703
spec 13721 13601 13722
subst 13673 13675 13611 13718 13723
refl 13669
law 13725
subst 13672 13668 13611 13724 13726
+ 13527 1
+ 17 13172
= 13728 13729
spec 12399 5008 12400
spec 13730 13602 13731
subst 13607 13669 13612 13727 13732
subst 13607 13612 13525 13667 13733
* 51 13160
* 13594 13160
+ 13735 13736
* 51 13527
* 13597 13527
+ 13738 13739
= 13740 1
+ 13160 13736
+ 13527 13739
= 13743 13728
= 13739 1
+ 13099 13103
+ 13480 13746
+ 13121 13124
+ 13482 13748
= 13749 1
+ 13100 13746
+ 64 13751
+ 5624 13748
+ 4789 13753
= 13754 13136
+ 5624 13143
+ 13121 13150
= 13756 13757
+ 13211 1
+ 5 13759
= 13214 13760
all 13761
spec 34 13100 1886
spec 13762 13099 13763
spec 13758 13103 13764
refl 13752
law 13766
subst 13755 13751 13601 13765 13767
spec 13485 13746 13486
subst 13750 13752 13602 13768 13769
* 1192 13160
+ 13490 13771
* 5 13527
* 5630 13527
+ 13773 13774
= 13775 1
+ 13480 13771
+ 13482 13774
= 13778 13483
= 13774 1
* 1192 5
* 1192 5008
+ 13781 13782
* 5630 17
* 5630 2987
+ 13784 13785
= 13786 1
+ 13099 13782
+ 13121 13785
= 13789 13143
= 13785 1
* 112 5008
* 1 13792
* 127 2987
* 5 13794
= 13795 59
= 13794 1
* 447 112
* 5613 127
= 13799 3488
refl 13798
law 13801
subst 13800 447 5008 13499 13802
= 1 13799
* 5613 1
* 127 355
= 13805 13806
spec 5662 17 5663
spec 13807 112 13808
subst 13804 13798 13792 13809 13802
subst 13797 13798 13334 13803 13810
subst 13797 13334 13102 13345 13811
refl 13793
law 13813
subst 13796 13792 13102 13812 13814
spec 6478 5008 6480
subst 13791 13793 13103 13815 13816
refl 13788
law 13818
subst 13790 13782 13103 13817 13819
+ 1 13785
= 13786 13821
= 13784 1
* 1 148
* 5 146
= 13825 59
refl 13824
law 13827
subst 13826 148 5635 5651 13828
spec 6478 5 6480
subst 13823 13824 13099 13829 13830
refl 13783
law 13832
subst 13822 13781 13099 13831 13833
subst 13787 13788 13746 13820 13834
* 5630 25
+ 13784 6476
= 13836 13837
* 5632 8
* 5632 5
* 5632 1
+ 13840 13841
= 13839 13842
all 13843
spec 74 1192 1886
spec 13844 5 13845
spec 13838 5008 13846
subst 13780 13783 13746 13835 13847
refl 13777
law 13849
subst 13779 13771 13746 13848 13850
+ 1 13774
= 13775 13852
refl 13772
law 13854
subst 13853 13490 13480 13495 13855
subst 13776 13777 13747 13851 13856
* 13597 1
+ 59 6476
= 13858 13859
spec 79 1192 12571
spec 13860 13160 13861
subst 13745 13772 13747 13857 13862
subst 13745 13747 13602 13770 13863
refl 13742
law 13865
subst 13744 13736 13602 13864 13866
+ 1 13739
= 13740 13868
= 13738 1
* 51 5008
+ 236 13871
* 51 2987
+ 2664 13873
= 13874 1
+ 5 13871
+ 17 13873
= 13877 25
spec 56 5008 1886
refl 13876
law 13880
subst 13878 13871 5008 13879 13881
+ 1 13873
= 13874 13883
spec 56 5 1886
refl 13872
law 13886
subst 13884 236 5 13885 13887
subst 13875 13876 13160 13882 13888
* 51 25
+ 2664 55
= 13890 13891
* 51 8
+ 236 55
= 13893 13894
all 13895
spec 74 51 1886
spec 13896 5 13897
spec 13892 5008 13898
subst 13870 13872 13160 13889 13899
refl 13737
law 13901
subst 13869 13735 13160 13900 13902
subst 13741 13742 13603 13867 13903
* 13598 1
+ 55 13858
= 13905 13906
spec 12660 13594 12661
spec 13907 13160 13908
subst 13600 13737 13603 13904 13909
subst 13600 13603 13525 13734 13910
* 13595 539
* 13598 13095
= 13913 13905
refl 13912
law 13915
subst 13914 539 13160 13503 13916
* 1 13095
= 13096 13918
= 755 1
+ 13594 51
+ 13597 51
= 13922 1
+ 51 1192
+ 1 13924
+ 5 313
+ 51 8
= 13926 13927
spec 34 1 1886
spec 33 51 13929
spec 13928 1192 13930
+ 1192 51
+ 1 13932
+ 5630 51
+ 5 13934
= 13935 8
+ 5630 1
+ 1 5630
= 13937 13938
spec 15 1192 1886
spec 13939 51 13940
refl 13933
law 13942
subst 13936 13932 13924 13941 13943
+ 13597 1
+ 5 13937
= 13945 13946
spec 22 1192 12441
spec 13947 51 13948
subst 13923 13933 13925 13944 13949
subst 13923 13925 13595 13931 13950
s 13594
= 1 13922
+ 13594 0
s 13954
+ 13597 0
s 13956
= 13957 193
add0 13594
law 13959
refl 13955
law 13961
subst 13958 13954 13594 13960 13962
addS 13594 0
law 13964
subst 13923 13955 13952 13963 13965
refl 13921
law 13967
subst 13953 13921 13952 13966 13968
= 755 193
= 657 1
* 6542 1
* 6598 5
= 13973 1
+ 55 355
+ 236 5022
= 13976 1
+ 1 355
+ 5 5022
= 13979 8
refl 13978
law 13981
subst 13980 355 1192 6483 13982
+ 1 5022
= 13976 13984
refl 13975
law 13986
subst 13985 55 1 2986 13987
subst 13977 13978 13594 13983 13988
* 6598 1
+ 55 991
= 13990 13991
spec 12660 112 12661
spec 13992 1 13993
subst 13974 13975 13594 13989 13994
= 657 64
refl 402
law 13997
subst 13996 397 6542 13473 13998
subst 13971 13972 13594 13995 13999
refl 538
law 14001
subst 13970 402 13594 14000 14002
subst 13920 13952 13921 13969 14003
subst 13920 13921 13595 13951 14004
refl 540
law 14006
subst 13919 538 13595 14005 14007
subst 13593 13912 13596 13917 14008
subst 13593 13596 13525 13911 14009
refl 541
law 14011
subst 13592 540 13525 14010 14012
subst 13098 13526 13109 13591 14013
subst 13098 13109 545 13521 14014
gen 14015
gen 14016
gen 14017
gen 14018
mp 550 13094 14019
intro 14020
imp 517 11862
all 14022
imp 14023 89
all 14024
imp 14025 89
imp 204 14026
all 14027
spec 14027 1 1886
mp 92 14029 8361
intro 14030
imp 401 11862
all 14032
imp 14033 89
all 14034
imp 14035 89
imp 334 14036
imp 14027 14037
all 14038
imp 8092 528
all 14040
imp 14041 89
all 14042
imp 14043 89
imp 97 14044
ind 14027
* 6 112
s 14047
* 14048 1
* 256 0
s 14050
= 14049 14051
imp 14052 89
all 14053
imp 14054 89
imp 8092 14055
all 14056
spec 14042 0 1886
mp 14057 14058 8116
intro 14059
intro 14060
mp 14045 14046 14061
spec 11080 5 11081
mp 102 14063 11083
mp 334 14064 1886
mp 204 1886 14065
= 7 307
imp 14067 89
all 14068
imp 14069 89
* 10562 17
s 14071
= 11872 14072
imp 14073 89
all 14074
imp 14075 89
imp 14070 14076
all 14077
imp 14078 89
all 14079
imp 14080 89
* 478 5
= 14082 12068
imp 14083 89
all 14084
imp 14085 89
imp 14086 89
all 14087
= 113 112
imp 14089 89
all 14090
imp 14091 89
* 608 5
= 14093 12079
imp 14094 89
all 14095
imp 14096 89
imp 14097 89
all 14098
imp 14099 89
imp 8784 14100
imp 12007 14101
imp 10560 14102
imp 10557 14103
imp 10115 3343
imp 346 14105
all 14106
* 774 5
s 12104
= 14108 14109
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
all 14114
imp 14115 89
imp 334 14116
imp 10687 14117
imp 14107 14118
imp 10606 14119
all 14120
= 313 613
imp 14122 89
all 14123
imp 14124 89
imp 462 3886
imp 346 14126
all 14127
* 807 5
* 9824 1
s 14130
= 14129 14131
imp 14132 89
all 14133
imp 14134 89
imp 14135 89
all 14136
imp 14137 89
imp 334 14138
imp 473 14139
imp 14128 14140
imp 14125 14141
all 14142
all 14143
spec 494 112 1886
spec 14144 17 14145
spec 14121 17 14146
spec 14104 5 14147
mp 458 14148 1886
mp 469 14149 1886
spec 92 17 1886
mp 14092 14150 14151
mp 829 14152 1886
= 7 652
imp 14154 89
all 14155
imp 14156 89
* 12209 17
s 14158
= 12241 14159
imp 14160 89
all 14161
imp 14162 89
imp 14157 14163
all 14164
imp 14165 89
all 14166
imp 14167 89
= 7 878
imp 14169 89
all 14170
imp 14171 89
* 10831 1
* 10862 17
s 14174
= 14173 14175
imp 14176 89
all 14177
imp 14178 89
imp 14172 14179
all 14180
imp 14181 89
all 14182
imp 14183 89
* 127 14159
+ 14185 17
* 12209 14186
s 14187
= 12241 14188
imp 14189 89
all 14190
imp 14191 89
imp 14157 14192
all 14193
* 17 12068
+ 14195 1
spec 14182 14196 1886
* 807 1
= 14198 5
imp 14199 89
all 14200
imp 14201 89
s 12318
* 11921 14203
* 112 14203
+ 14205 5
* 10562 14206
s 14207
= 1 14188
* 12209 1
s 14210
* 127 14211
+ 14212 1
* 12209 14213
s 14214
* 12211 14211
= 14215 14216
* 10862 1
s 14218
* 5 14219
+ 14220 1
* 10862 14221
s 14222
* 10862 5
s 14224
* 14225 14219
= 14223 14226
all 14227
spec 505 10562 1886
spec 14228 112 14229
spec 14217 5 14230
refl 14208
law 14232
subst 14209 14208 14204 14231 14233
imp 1756 89
* 12211 14159
= 12241 14236
imp 14237 89
all 14238
imp 14239 89
* 10862 270
s 14241
= 14198 14242
imp 14243 89
all 14244
imp 14245 89
* 14242 5
= 14198 14247
imp 14248 89
all 14249
imp 14250 89
imp 14246 14251
= 12161 17
imp 14253 89
all 14254
imp 14255 89
= 12161 69
imp 14257 89
all 14258
imp 14259 89
imp 14256 14260
all 14261
* 193 606
s 14263
spec 366 14264 1886
spec 14262 11921 14265
spec 14252 14203 14266
= 14173 14242
imp 14268 89
all 14269
imp 14270 89
imp 12238 14271
spec 14272 1 1886
spec 210 1 1886
spec 209 127 14274
spec 232 1 1886
spec 231 127 14276
mp 14157 14277 1886
mp 3850 14275 14278
mp 14235 14279 1886
mp 8333 14273 14280
mp 12245 14267 14281
mp 14240 1886 14282
intro 14283
* 10862 112
s 14285
* 14242 14286
= 14173 14287
imp 14288 89
all 14289
imp 14290 89
subst 1837 1 127 1886 2934
* 878 779
s 14293
* 14294 1
= 14295 5
imp 14296 89
all 14297
imp 14298 89
* 14203 11921
= 1 14236
* 12211 1
* 1 12211
= 14302 14303
spec 66 11921 1886
spec 14304 14203 14305
refl 14204
law 14307
subst 14301 14204 14300 14306 14308
* 9794 1
= 14310 14159
imp 14311 89
all 14312
imp 14313 89
= 14295 14286
imp 14315 89
all 14316
imp 14317 89
* 14286 5
= 14295 14319
imp 14320 89
all 14321
imp 14322 89
imp 14318 14323
* 1397 812
s 14325
* 14326 1
= 14327 17
imp 14328 89
all 14329
imp 14330 89
= 14327 69
imp 14332 89
all 14333
imp 14334 89
imp 14331 14335
all 14336
spec 366 9765 1886
spec 14337 14203 14338
spec 14324 11921 14339
* 9765 17
= 14341 14203
spec 14312 17 1886
mp 14342 14343 1886
intro 14344
mp 14314 14340 14345
subst 14299 14300 14204 14309 14346
subst 14291 127 1 14292 14347
mp 14240 1886 14348
intro 14349
mp 14235 14284 14350
intro 14351
dne 14352
subst 14202 14204 14208 14234 14353
intro 14354
gen 14355
mp 14194 14197 14356
intro 14357
mp 14184 1886 14358
intro 14359
gen 14360
mp 14085 1886 14361
intro 14362
dne 14363
mp 14168 1886 14364
intro 14365
gen 14366
mp 14088 14153 14367
intro 14368
dne 14369
mp 14081 1886 14370
intro 14371
gen 14372
mp 14025 14066 14373
intro 14374
dne 14375
intro 14376
intro 14377
gen 14378
mp 14039 14062 14379
mp 14028 14031 14380
intro 14381
intro 14382
gen 14383
gen 14384
mp 537 14021 14385
intro 14386
s 148
* 17 14388
+ 14389 5
* 112 14390
s 14391
= 14392 1
* 17 17
* 5 14394
* 1 14395
+ 1479 4789
+ 14396 14397
+ 51 14398
s 447
* 14400 14388
= 1 14401
= 14401 1
+ 51 4789
+ 51 1479
* 14404 14405
+ 51 5008
+ 51 5635
* 14407 14408
= 14409 1
+ 14396 4789
+ 14405 14411
* 5 13102
+ 14413 5008
+ 14408 14414
= 14415 1
+ 1479 14411
+ 51 14417
+ 5635 14414
+ 51 14419
= 14420 313
+ 14413 1
+ 5635 14422
+ 5635 1
+ 14413 14424
= 14423 14425
+ 5615 8
+ 5615 1
+ 5 14428
= 14427 14429
all 14430
spec 34 1479 1886
spec 14431 14396 14432
spec 14426 4789 14433
refl 14418
law 14435
subst 14421 14417 14398 14434 14436
+ 14408 1
+ 51 14424
= 14438 14439
+ 12656 1
= 14441 13927
all 14442
spec 23 51 1886
spec 14443 1479 14444
spec 14440 14411 14445
subst 14416 14418 14399 14437 14446
* 51 14405
* 4789 14405
+ 14448 14449
* 51 14408
* 5008 14408
+ 14451 14452
= 14453 1
+ 14405 14449
+ 14408 14452
= 14456 14438
= 14452 1
+ 4789 14396
+ 5008 1
+ 1 5008
= 14460 14461
spec 15 4789 1886
spec 14462 14396 14463
* 4789 1479
+ 13403 14465
* 5008 51
* 5008 5635
+ 14467 14468
= 14469 1
+ 4789 14465
+ 5008 14468
= 14472 14460
= 14468 1
* 1 14394
* 5 14475
* 5 13101
* 17 14477
= 14478 1
* 64 14394
spec 13412 14394 13413
* 59 14394
* 69 13101
* 1 13101
= 14483 14484
= 70 1479
spec 66 5 1886
spec 14486 1 14487
refl 14482
law 14489
subst 14485 59 64 14488 14490
= 1 14483
spec 5643 1 5644
spec 84 14394 14493
subst 14492 14482 14476 14494 14490
subst 14479 14482 14480 14491 14495
subst 14479 14480 14396 14481 14496
* 17 1479
* 5 14498
* 112 5635
* 17 14500
= 14501 70
= 14500 1
* 1479 17
* 5635 1
* 5 355
= 14505 14506
spec 85 17 6479
spec 14507 17 14508
* 70 17
* 148 112
= 14511 1192
= 355 1192
spec 66 17 1886
spec 14513 1 14514
refl 14510
law 14516
subst 14512 70 1479 14515 14517
= 1 14511
spec 13342 1 13343
spec 5642 17 14520
subst 14519 14510 14498 14521 14517
subst 14503 14510 14504 14518 14522
subst 14503 14504 14475 14509 14523
refl 14499
law 14525
subst 14502 14498 14475 14524 14526
* 17 355
= 13430 14528
spec 5643 17 5644
spec 14529 1479 14530
subst 14474 14499 14476 14527 14531
subst 14474 14476 14396 14497 14532
refl 14471
law 14534
subst 14473 14465 14396 14533 14535
+ 1 14468
= 14469 14537
spec 53 4789 1886
refl 14466
law 14540
subst 14538 13403 4789 14539 14541
subst 14470 14471 14459 14536 14542
* 5008 313
+ 14467 13430
= 14544 14545
* 2987 8
+ 5626 13339
= 14547 14548
all 14549
spec 74 4789 1886
spec 14550 51 14551
spec 14546 1479 14552
subst 14458 14466 14459 14543 14553
subst 14458 14459 14411 14464 14554
refl 14455
law 14556
subst 14457 14449 14411 14555 14557
+ 1 14452
= 14453 14559
= 14451 1
* 51 51
* 51 1479
+ 14562 14563
* 51 5635
+ 14562 14565
= 14566 1
+ 51 14563
+ 51 14565
= 14569 313
spec 56 1479 1886
refl 14568
law 14572
subst 14570 14563 1479 14571 14573
+ 1 14565
= 14566 14575
spec 56 51 1886
refl 14564
law 14578
subst 14576 14562 51 14577 14579
subst 14567 14568 14405 14574 14580
* 51 313
+ 14562 55
= 14582 14583
spec 13896 51 13897
spec 14584 1479 14585
subst 14561 14564 14405 14581 14586
refl 14450
law 14588
subst 14560 14448 14405 14587 14589
subst 14454 14455 14412 14558 14590
* 14407 1
+ 55 13430
= 14592 14593
spec 12660 4789 12661
spec 14594 14405 14595
subst 14410 14450 14412 14591 14596
subst 14410 14412 14399 14447 14597
* 14404 496
* 14407 14388
= 14600 14592
= 14388 1
+ 1479 51
+ 1 5635
= 14424 14604
spec 15 1479 1886
spec 14605 51 14606
s 1479
+ 5635 51
= 1 14609
= 14609 1
+ 1479 0
s 14612
+ 5635 0
s 14614
= 14615 193
add0 1479
law 14617
refl 14613
law 14619
subst 14616 14612 1479 14618 14620
addS 1479 0
law 14622
subst 14611 14613 14608 14621 14623
refl 14603
law 14625
subst 14610 14603 14608 14624 14626
= 14388 193
refl 496
law 14629
subst 14628 70 1479 14515 14630
subst 14602 14608 14603 14627 14631
subst 14602 14603 14405 14607 14632
refl 14599
law 14634
subst 14601 496 14405 14633 14635
* 1 14388
= 14401 14637
= 14400 1
+ 4789 51
spec 14462 51 14463
s 4789
+ 5008 51
= 1 14643
= 14643 1
+ 4789 0
s 14646
+ 5008 0
s 14648
= 14649 193
add0 4789
law 14651
refl 14647
law 14653
subst 14650 14646 4789 14652 14654
addS 4789 0
law 14656
subst 14645 14647 14642 14655 14657
refl 14640
law 14659
subst 14644 14640 14642 14658 14660
= 14400 193
spec 14513 5 14514
refl 501
law 14664
subst 14662 69 4789 14663 14665
subst 14639 14642 14640 14661 14666
subst 14639 14640 14404 14641 14667
refl 502
law 14669
subst 14638 501 14404 14668 14670
subst 14403 14599 14406 14636 14671
subst 14403 14406 14399 14598 14672
subst 14402 502 14399 14673 14670
+ 14398 51
+ 5635 5008
+ 14413 14676
+ 14677 51
= 14678 1
+ 51 14397
+ 14396 14680
+ 14413 313
+ 51 14422
= 14682 14683
* 17 13123
+ 14685 8
+ 14685 1
+ 5 14687
= 14686 14688
all 14689
spec 34 14396 1886
spec 14690 51 14691
spec 14684 14397 14692
+ 14397 51
+ 14396 14694
+ 14676 51
+ 14413 14696
= 14697 14422
= 14696 1
+ 1479 14404
+ 5635 313
= 14701 14439
spec 14431 51 14432
spec 14702 4789 14703
+ 1479 14640
+ 5635 14643
= 14706 14424
refl 14705
law 14708
subst 14707 14640 14404 14641 14709
+ 14676 1
+ 5635 14460
= 14711 14712
+ 5615 5
+ 14714 1
= 14715 14427
all 14716
spec 23 1479 1886
spec 14717 4789 14718
spec 14713 51 14719
subst 14699 14705 14700 14710 14720
subst 14699 14700 14680 14704 14721
refl 14695
law 14723
subst 14698 14694 14680 14722 14724
+ 14677 1
+ 14413 14711
= 14726 14727
+ 14685 5
+ 14729 1
= 14730 14686
all 14731
spec 23 14396 1886
spec 14732 14397 14733
spec 14728 51 14734
subst 14679 14695 14681 14725 14735
subst 14679 14681 14399 14693 14736
s 14398
= 1 14678
+ 14398 0
s 14740
+ 14677 0
s 14742
= 14743 193
add0 14398
law 14745
refl 14741
law 14747
subst 14744 14740 14398 14746 14748
addS 14398 0
law 14750
subst 14679 14741 14738 14749 14751
refl 14675
law 14753
subst 14739 14675 14738 14752 14754
= 14392 193
= 14391 1
* 1 4789
+ 14758 5
+ 1 14759
* 17 14760
* 5 5008
+ 14762 17
+ 5 14763
* 112 14764
= 14765 1
* 17 14759
+ 70 14767
* 112 14763
+ 148 14769
= 14770 1
+ 1479 14767
+ 5635 14769
= 14773 14424
= 14769 1
* 17 14758
+ 14776 69
* 112 14762
+ 14778 447
= 14779 1
+ 14396 69
+ 14413 447
= 14782 14422
refl 14781
law 14784
subst 14783 69 4789 14663 14785
+ 1 447
= 14779 14787
= 14778 1
* 17 4789
* 1 14790
* 5 13792
= 14792 59
= 13792 1
* 4789 17
spec 14529 17 14530
* 69 17
= 13798 1192
refl 14797
law 14799
subst 14798 69 4789 14663 14800
= 1 13798
* 112 70
= 1337 14803
spec 13342 5 13343
spec 14804 17 14805
subst 14802 14797 14790 14806 14800
subst 14794 14797 14795 14801 14807
subst 14794 14795 14395 14796 14808
refl 14791
law 14810
subst 14793 14790 14395 14809 14811
* 1479 4789
spec 14507 4789 14508
* 70 4789
* 148 5008
= 14816 13100
refl 14815
law 14818
subst 14817 70 1479 14515 14819
= 1 14816
spec 5642 4789 14520
subst 14821 14815 14776 14822 14819
subst 14789 14815 14813 14820 14823
subst 14789 14813 14791 14814 14824
subst 14789 14791 14396 14812 14825
refl 14777
law 14827
subst 14788 14776 14396 14826 14828
subst 14780 14781 14411 14786 14829
+ 14762 1
* 112 14831
+ 14778 355
= 14832 14833
spec 13312 14758 13313
spec 14834 5 14835
subst 14775 14777 14411 14830 14836
refl 14772
law 14838
subst 14774 14767 14411 14837 14839
+ 1 14769
= 14770 14841
refl 14768
law 14843
subst 14842 70 1479 14515 14844
subst 14771 14772 14417 14840 14845
spec 13312 1 13313
spec 12508 14759 14847
subst 14766 14768 14417 14846 14848
subst 14766 14417 14398 14434 14849
= 14391 355
= 14390 1
+ 14759 1
+ 14763 5
= 14854 1
+ 14758 13
+ 14762 8
+ 5 14831
= 14857 14858
* 17 2987
+ 14860 8
+ 14860 1
+ 5 14862
= 14861 14863
all 14864
spec 34 14758 1886
spec 14865 1 14866
spec 14859 5 14867
+ 14758 8
+ 14762 18
= 14870 14831
refl 14869
law 14872
subst 14871 8 13 12698 14873
+ 14763 1
+ 14762 25
= 14875 14876
+ 14860 5
+ 14878 1
= 14879 14861
all 14880
spec 23 14758 1886
spec 14881 5 14882
spec 14877 1 14883
subst 14855 14869 14856 14874 14884
subst 14855 14856 14760 14868 14885
= 14390 13
= 14389 1
* 5 14405
* 17 14408
= 14890 1
+ 5 14758
spec 11835 14758 11836
* 5 1479
+ 12492 14894
* 17 5635
+ 12495 14896
= 14897 1
+ 5 14894
+ 17 14896
= 14900 25
= 14896 1
* 64 17
spec 13412 17 13413
* 59 17
* 69 112
= 14906 1192
refl 14905
law 14908
subst 14907 59 64 14488 14909
= 1 14906
spec 84 17 14493
subst 14911 14905 14894 14912 14909
subst 14902 14905 14903 14910 14913
subst 14902 14903 14758 14904 14914
refl 14899
law 14916
subst 14901 14894 14758 14915 14917
+ 1 14896
= 14897 14919
refl 14895
law 14921
subst 14920 12492 5 6263 14922
subst 14898 14899 14892 14918 14923
spec 12524 1479 12525
subst 14891 14895 14892 14924 14925
subst 14891 14892 14759 14893 14926
= 14389 70
refl 497
law 14929
subst 14928 496 14405 14633 14930
subst 14888 14889 14759 14927 14931
refl 498
law 14933
subst 14887 497 14759 14932 14934
subst 14852 14853 14760 14886 14935
refl 499
law 14937
subst 14851 498 14760 14936 14938
subst 14757 14761 14398 14850 14939
refl 500
law 14941
subst 14756 499 14398 14940 14942
subst 14393 14738 14675 14755 14943
subst 14393 14675 14399 14737 14944
subst 14393 14399 502 14674 14945
gen 14946
gen 14947
gen 14948
mp 506 14387 14949
intro 14950
* 9147 5
* 9765 1
s 14953
= 14952 14954
imp 14955 89
all 14956
imp 14957 89
imp 14958 89
all 14959
imp 14960 89
= 58 270
imp 14962 89
all 14963
spec 10559 193 1886
spec 341 1 1886
mp 341 14965 14966
= 113 127
imp 14968 89
all 14969
imp 14970 89
imp 724 186
imp 10410 14972
spec 8105 17 8106
spec 14973 112 14974
+ 193 5
= 14976 17
spec 515 5 1886
+ 6 17
= 14979 1
+ 51 13
+ 168 5
= 1 14982
= 14982 1
+ 6540 5
= 14985 1
+ 51 18
= 14987 313
refl 13927
law 14989
subst 14988 8 13 12698 14990
+ 6540 1
+ 51 25
= 14992 14993
spec 14443 5 14444
spec 14994 1 14995
subst 14986 13927 14981 14991 14996
= 14982 13
= 168 1
spec 11835 51 11836
= 1 6568
= 6568 1
= 6576 193
add0 5
law 15004
refl 8241
law 15006
subst 15003 8240 5 15005 15007
addS 5 0
law 15009
subst 15002 8241 6 15008 15010
refl 8235
law 15012
subst 15001 8235 6 15011 15013
subst 14999 8235 12656 15000 15014
refl 7
law 15016
subst 14998 6 12656 15015 15017
subst 14984 14441 14981 14997 15018
subst 14983 7 14981 15019 15017
+ 313 5
spec 14443 1 14444
spec 14442 5 15022
= 14979 42
refl 14976
law 15025
subst 15024 193 313 8261 15026
subst 14980 15021 14981 15023 15027
subst 14980 14981 7 15020 15028
subst 14980 7 17 1886 15029
mp 14977 14978 15030
intro 15031
mp 517 14975 15032
mp 14971 15033 1886
mp 8784 14967 15034
* 10709 5
s 14310
= 15036 15037
imp 15038 89
all 15039
imp 15040 89
imp 15041 89
all 15042
imp 15043 89
* 9147 1
* 9146 9146
* 9146 15046
s 15047
= 15045 15048
imp 15049 89
all 15050
= 313 9146
imp 15052 89
all 15053
imp 15054 89
spec 445 474 1886
= 313 657
imp 15057 89
all 15058
imp 15059 89
imp 346 15060
imp 12015 15061
spec 353 168 1886
spec 15062 270 15063
mp 12011 15064 12046
mp 10606 15065 1886
mp 15055 15056 15066
* 652 779
s 15068
* 15069 5
s 14295
= 15070 15071
imp 15072 89
all 15073
imp 15074 89
imp 15075 89
all 15076
imp 15077 89
* 307 17
* 307 10708
* 15079 15080
+ 15081 5
* 10709 15082
= 15083 15037
imp 15084 89
all 15085
imp 15086 89
* 397 9146
* 5848 15088
+ 15089 1
spec 15076 15090 1886
* 9147 15090
* 9765 15089
s 15093
= 15092 15094
spec 15085 15089 1886
= 15083 1
* 9147 15089
+ 15098 15045
* 10709 15081
+ 15100 15036
= 15101 1
+ 15098 15048
* 10708 10708
* 10708 15104
s 15105
+ 15100 15106
= 15107 1
* 607 15089
s 15109
+ 15098 15110
* 9703 15081
s 15112
+ 15100 15113
= 15114 1
+ 9147 607
* 15116 15089
s 15117
+ 10709 9703
* 15119 15081
s 15120
* 1 15081
s 15122
= 15121 15123
= 1 9794
= 9794 1
+ 397 168
* 15127 606
s 15128
+ 307 397
* 15130 613
s 15131
= 15132 1
+ 9146 607
s 15134
= 1 15119
+ 10709 1
+ 10708 1
s 15138
= 15137 15139
spec 11 9146 1886
spec 15140 607 15141
refl 15116
law 15143
subst 15136 15116 15135 15142 15144
= 15132 193
* 15130 1
+ 660 402
= 15147 15148
+ 652 5
* 15150 1
+ 11306 59
= 15151 15152
all 15153
spec 80 397 1886
spec 15154 168 15155
spec 15149 606 15156
refl 15129
law 15158
subst 15146 15128 15134 15157 15159
subst 15133 15135 15116 15145 15160
s 6372
= 9794 15162
+ 397 17
s 15164
= 1 15130
addS 397 17
law 15167
refl 15127
law 15169
subst 15166 15127 15165 15168 15170
= 652 193
+ 307 112
= 1 15173
refl 15164
law 15175
subst 15174 15164 127 1886 15176
refl 307
law 15178
subst 15172 127 15164 15177 15179
subst 12667 15165 15127 15171 15180
refl 9765
law 15182
subst 15163 307 15127 15181 15183
subst 15126 15129 15116 15161 15184
subst 15125 9765 15116 15185 15183
refl 15118
law 15187
subst 15124 15116 9765 15186 15188
+ 15098 15109
s 15190
+ 15100 15112
s 15192
= 15193 193
= 1 15120
* 15119 1
* 10709 1
* 9703 1
+ 15197 15198
= 15196 15199
+ 15069 5
* 15201 1
* 15069 1
+ 15203 59
= 15202 15204
all 15205
spec 80 9147 1886
spec 15206 607 15207
spec 15200 15089 15208
refl 15117
law 15210
subst 15195 15117 15190 15209 15211
refl 15191
law 15213
subst 15194 15190 15117 15212 15214
addS 15098 15109
law 15216
subst 15115 15191 15118 15215 15217
subst 15115 15118 15094 15189 15218
+ 15100 193
= 15107 15220
= 1 15112
= 15112 1
* 168 5848
* 606 15088
* 15224 15225
* 613 15080
* 1 15227
= 15228 15105
* 397 15079
= 1 15230
= 15230 1
* 168 5
* 397 15233
* 397 17
* 307 15235
= 15236 660
refl 15234
law 15238
subst 15237 15233 606 1886 15239
+ 14762 5635
+ 4789 15241
+ 5 15242
= 1 15236
= 15236 1
+ 5 4789
* 6542 15246
* 6598 13104
= 15248 1
+ 15246 15241
+ 13104 1
+ 17 14460
= 15251 15252
spec 12399 4789 12400
spec 15253 15241 15254
* 51 15246
* 112 15246
+ 15256 15257
* 51 13104
* 127 13104
+ 15259 15260
= 15261 1
+ 15246 15257
+ 13104 15260
= 15264 15251
= 15260 1
+ 5635 14762
+ 1 5615
= 14428 15268
spec 15 5635 1886
spec 15269 14762 15270
* 112 4789
+ 148 15272
* 127 5008
+ 146 15274
= 15275 1
+ 5635 15272
+ 5615 15274
= 15278 14428
= 15274 1
* 5 447
* 17 5613
= 15282 70
refl 15281
law 15284
subst 15283 447 5008 13499 15285
* 5635 17
spec 5639 17 5645
* 148 17
* 146 112
= 15290 1192
refl 15289
law 15292
subst 15291 148 5635 5651 15293
= 1 15290
spec 5657 17 5664
subst 15295 15289 15272 15296 15293
subst 15280 15289 15287 15294 15297
subst 15280 15287 15281 15288 15298
subst 15280 15281 14762 15286 15299
refl 15277
law 15301
subst 15279 15272 14762 15300 15302
+ 1 15274
= 15275 15304
refl 15273
law 15306
subst 15305 148 5635 5651 15307
subst 15276 15277 15267 15303 15308
* 127 25
+ 146 991
= 15310 15311
* 270 8
+ 5658 1384
= 15313 15314
all 15315
spec 74 112 1886
spec 15316 5 15317
spec 15312 4789 15318
subst 15266 15273 15267 15309 15319
subst 15266 15267 15241 15271 15320
refl 15263
law 15322
subst 15265 15257 15241 15321 15323
+ 1 15260
= 15261 15325
= 15259 1
* 51 4789
+ 236 15328
+ 2664 13871
= 15330 1
+ 5 15328
+ 17 13871
= 15333 25
spec 56 4789 1886
refl 15332
law 15336
subst 15334 15328 4789 15335 15337
+ 1 13871
= 15330 15339
refl 15329
law 15341
subst 15340 236 5 13885 15342
subst 15331 15332 15246 15338 15343
spec 13892 4789 13898
subst 15327 15329 15246 15344 15345
refl 15258
law 15347
subst 15326 15256 15246 15346 15348
subst 15262 15263 15250 15324 15349
spec 13992 15246 13993
subst 15249 15258 15250 15350 15351
subst 15249 15250 15243 15255 15352
* 6542 15233
* 6598 15235
= 15355 13990
= 15235 1
* 6540 5
* 6542 17
= 15359 1
+ 236 69
+ 2664 447
= 15362 1
+ 5 69
+ 17 447
= 15365 25
refl 15364
law 15367
subst 15366 69 4789 14663 15368
= 15362 14787
refl 15361
law 15371
subst 15370 236 5 13885 15372
subst 15363 15364 15246 15369 15373
= 13972 13975
spec 12660 17 12661
spec 15375 5 15376
subst 15360 15361 15246 15374 15377
= 15235 1479
refl 15233
law 15380
subst 15379 168 6540 6588 15381
subst 15357 15358 15246 15378 15382
refl 15354
law 15384
subst 15356 15233 15246 15383 15385
* 1 15235
= 15236 15387
subst 15388 397 6542 13473 15239
subst 15245 15354 15247 15386 15389
subst 15245 15247 15243 15353 15390
subst 15244 15234 15243 15391 15239
+ 5 5635
* 6540 15393
+ 17 5615
* 6542 15395
= 15396 1
+ 4789 14762
+ 15393 15398
+ 5008 14860
+ 15395 15400
= 15401 1
+ 5635 15398
+ 5 15403
+ 5615 15400
+ 17 15405
= 15406 25
= 15405 1
+ 4789 15267
+ 5615 14860
+ 5008 15410
= 15411 14460
refl 15409
law 15413
subst 15412 15267 15241 15271 15414
+ 5615 14460
+ 5008 14428
= 15416 15417
+ 886 8
+ 886 1
+ 5 15420
= 15419 15421
all 15422
spec 34 5635 1886
spec 15423 4789 15424
spec 15418 14762 15425
subst 15408 15409 15242 15415 15426
refl 15404
law 15428
subst 15407 15403 15242 15427 15429
+ 15395 1
+ 17 14428
= 15431 15432
spec 12399 5635 12400
spec 15433 15398 15434
subst 15402 15404 15243 15430 15435
* 51 15393
* 17 15393
+ 15437 15438
* 51 15395
* 112 15395
+ 15440 15441
= 15442 1
+ 15393 15438
+ 15395 15441
= 15445 15431
= 15441 1
+ 69 14896
* 112 5615
+ 447 15449
= 15450 1
+ 4789 14896
+ 5008 15449
= 15453 14460
= 15449 1
* 4789 112
spec 14529 112 14530
* 447 127
= 15458 3488
refl 14906
law 15460
subst 15459 69 4789 14663 15461
= 1 15458
spec 14804 112 14805
subst 15463 14906 14896 15464 15461
subst 15455 14906 15456 15462 15465
subst 15455 15456 14762 15457 15466
refl 15452
law 15468
subst 15454 14896 14762 15467 15469
+ 1 15449
= 15450 15471
refl 15448
law 15473
subst 15472 69 4789 14663 15474
subst 15451 15452 15398 15470 15475
* 112 25
+ 447 355
= 15477 15478
spec 13312 5 13313
spec 15479 5635 15480
subst 15447 15448 15398 15476 15481
refl 15444
law 15483
subst 15446 15438 15398 15482 15484
+ 1 15441
= 15442 15486
= 15440 1
+ 236 14565
* 51 5615
+ 2664 15490
= 15491 1
+ 5 14565
+ 17 15490
= 15494 25
spec 56 5635 1886
refl 15493
law 15497
subst 15495 14565 5635 15496 15498
+ 1 15490
= 15491 15500
refl 15489
law 15502
subst 15501 236 5 13885 15503
subst 15492 15493 15393 15499 15504
spec 13892 5635 13898
subst 15488 15489 15393 15505 15506
refl 15439
law 15508
subst 15487 15437 15393 15507 15509
subst 15443 15444 15399 15485 15510
spec 15375 15393 15376
subst 15397 15439 15399 15511 15512
subst 15397 15399 15243 15436 15513
* 6540 5848
* 6542 15079
= 15516 13972
= 15079 1
* 6542 5
* 6598 17
= 15520 1
+ 236 148
+ 2664 146
= 15523 1
+ 5 148
+ 17 146
= 15526 25
refl 15525
law 15528
subst 15527 148 5635 5651 15529
+ 1 146
= 15523 15531
refl 15522
law 15533
subst 15532 236 5 13885 15534
subst 15524 15525 15393 15530 15535
spec 13992 5 13993
subst 15521 15522 15393 15536 15537
= 15079 1479
refl 5848
law 15540
subst 15539 397 6542 13473 15541
subst 15518 15519 15393 15538 15542
refl 15515
law 15544
subst 15517 5848 15393 15543 15545
* 1 15079
= 15230 15547
refl 15224
law 15549
subst 15548 168 6540 6588 15550
subst 15232 15515 15394 15546 15551
subst 15232 15394 15243 15514 15552
subst 15232 15243 15234 15392 15553
subst 15232 15234 9146 15240 15554
subst 15231 15224 9146 15555 15550
* 10708 1
= 15557 15105
= 1 15227
= 15227 1
* 606 397
* 15561 9146
* 613 307
* 15563 10708
* 1 10708
= 15564 15565
spec 8555 397 8556
refl 15562
law 15568
subst 15566 15561 9146 15567 15569
= 1 15564
* 15563 1
* 613 660
= 15572 15573
spec 8582 397 8583
spec 15574 9146 15575
subst 15571 15562 15225 15576 15569
subst 15560 15562 15046 15570 15577
refl 15225
law 15579
subst 15559 15225 15046 15578 15580
refl 15047
law 15582
subst 15558 15046 15225 15581 15583
subst 15229 9146 15224 15556 15584
* 15079 1
* 9703 15586
* 15230 2363
= 15587 15588
* 9749 59
* 657 2472
= 15590 15591
all 15592
* 7220 59
* 952 70
= 15594 15595
all 15596
all 15597
spec 453 168 1886
spec 15598 606 15599
spec 15593 5848 15600
spec 15589 15088 15601
subst 15223 15226 15047 15585 15602
refl 15109
law 15604
subst 15222 15109 15047 15603 15605
refl 15103
law 15607
subst 15221 15047 15109 15606 15608
subst 15108 15111 15094 15219 15609
+ 15100 1
= 15101 15611
refl 15099
law 15613
subst 15612 15045 15048 1886 15614
subst 15102 15103 15094 15610 15615
+ 15081 1
* 10709 15617
+ 15100 15197
= 15618 15619
* 15069 8
+ 15070 15203
= 15621 15622
all 15623
spec 74 9147 1886
spec 15624 15089 15625
spec 15620 1 15626
subst 15097 15099 15094 15616 15627
mp 15095 15096 15628
intro 15629
mp 15087 15091 15630
intro 15631
mp 15078 1886 15632
intro 15633
gen 15634
mp 15051 15067 15635
intro 15636
dne 15637
mp 15044 1886 15638
intro 15639
gen 15640
mp 14964 15035 15641
intro 15642
dne 15643
mp 14961 1886 15644
intro 15645
gen 15646
mp 333 1886 15647
intro 15648
dne 15649
intro 15650
intro 15651
intro 15652
intro 15653
gen 15654
gen 15655
gen 15656
gen 15657
mp 495 14951 15658
intro 15659
* 5613 69
= 15661 1
* 112 83
* 112 69
* 127 15664
= 15665 1
* 112 13411
* 146 148
= 1 15668
spec 5657 70 5664
refl 449
law 15671
subst 15669 449 15667 15670 15672
= 15665 991
= 15664 1
* 17 148
= 1 15676
= 15676 1
= 15676 70
refl 13411
law 15680
subst 15679 70 1479 14515 15681
subst 15678 14894 14758 14915 15682
subst 15677 13411 14758 15683 15681
* 17 64
= 15272 1
* 1 69
= 15281 59
refl 15687
law 15689
subst 15688 69 4789 14663 15690
* 1479 5
spec 14507 5 14508
* 70 5
= 15289 1479
refl 15694
law 15696
subst 15695 70 1479 14515 15697
= 1 15289
spec 5642 5 14520
subst 15699 15694 15685 15700 15697
subst 15686 15694 15692 15698 15701
subst 15686 15692 15687 15693 15702
subst 15686 15687 14758 15691 15703
= 15664 355
refl 83
law 15706
subst 15705 59 64 14488 15707
subst 15675 15685 14758 15704 15708
subst 15675 14758 13411 15684 15709
refl 15663
law 15711
subst 15674 83 13411 15710 15712
subst 15666 15667 449 15673 15713
spec 13807 59 13808
subst 15662 15663 449 15714 15715
gen 15716
gen 15717
gen 15718
gen 15719
mp 454 15660 15720
intro 15721
spec 436 1 1886
mp 346 15723 1886
* 168 1
* 17 14394
s 15726
= 15725 15727
imp 15728 89
all 15729
imp 15730 89
s 59
* 6 15732
= 15733 440
spec 15729 15732 1886
s 64
* 193 15736
* 1 1
* 1 15738
s 15739
= 15737 15740
subst 1022 5 193 1886 4230
* 6 5
s 15743
* 9382 15744
= 15745 1
+ 15738 15739
+ 15738 15747
+ 15738 15748
+ 1 15749
+ 1 15750
+ 1 15751
+ 51 15752
+ 51 15753
* 193 193
* 193 15755
s 15756
* 6 6
* 6 15758
s 15759
= 1 15760
= 15760 1
+ 15753 51
+ 438 439
+ 438 15764
+ 438 15765
+ 5 15766
+ 5 15767
+ 5 15768
+ 51 15769
+ 15770 51
= 15771 1
+ 15752 51
+ 51 15773
+ 15769 51
+ 51 15775
= 15776 313
= 15775 1
+ 51 15751
+ 1 15779
spec 13928 15751 13930
+ 15751 51
+ 1 15782
+ 15768 51
+ 5 15784
= 15785 8
= 15784 1
+ 51 15750
+ 1 15788
spec 13928 15750 13930
+ 15750 51
+ 1 15791
+ 15767 51
+ 5 15793
= 15794 8
= 15793 1
+ 51 15749
+ 1 15797
spec 13928 15749 13930
+ 15749 51
+ 1 15800
+ 15766 51
+ 5 15802
= 15803 8
= 15802 1
+ 51 15748
+ 15738 15806
+ 438 313
+ 438 1
+ 51 15809
= 15808 15810
+ 14394 8
+ 14394 1
+ 5 15813
= 15812 15814
all 15815
spec 34 15738 1886
spec 15816 51 15817
spec 15811 15748 15818
+ 15748 51
+ 15738 15820
+ 15765 51
+ 438 15822
= 15823 15809
= 15822 1
+ 51 15747
+ 15738 15826
spec 15811 15747 15818
+ 15747 51
+ 15738 15829
+ 15764 51
+ 438 15831
= 15832 15809
= 15831 1
+ 51 15739
+ 15738 15835
spec 15811 15739 15818
+ 15739 51
+ 15738 15838
+ 439 51
+ 438 15840
= 15841 15809
+ 439 1
+ 1 439
= 15843 15844
spec 15 15739 1886
spec 15845 51 15846
refl 15839
law 15848
subst 15842 15838 15835 15847 15849
+ 15764 1
+ 438 15843
= 15851 15852
+ 14394 5
+ 15854 1
= 15855 15812
all 15856
spec 23 15738 1886
spec 15857 15739 15858
spec 15853 51 15859
subst 15834 15839 15836 15850 15860
subst 15834 15836 15826 15837 15861
refl 15830
law 15863
subst 15833 15829 15826 15862 15864
+ 15765 1
+ 438 15851
= 15866 15867
spec 15857 15747 15858
spec 15868 51 15869
subst 15825 15830 15827 15865 15870
subst 15825 15827 15806 15828 15871
refl 15821
law 15873
subst 15824 15820 15806 15872 15874
+ 15766 1
+ 438 15866
= 15876 15877
spec 15857 15748 15858
spec 15878 51 15879
subst 15805 15821 15807 15875 15880
subst 15805 15807 15797 15819 15881
refl 15801
law 15883
subst 15804 15800 15797 15882 15884
+ 15767 1
+ 5 15876
= 15886 15887
spec 22 15749 12441
spec 15888 51 15889
subst 15796 15801 15798 15885 15890
subst 15796 15798 15788 15799 15891
refl 15792
law 15893
subst 15795 15791 15788 15892 15894
+ 15768 1
+ 5 15886
= 15896 15897
spec 22 15750 12441
spec 15898 51 15899
subst 15787 15792 15789 15895 15900
subst 15787 15789 15779 15790 15901
refl 15783
law 15903
subst 15786 15782 15779 15902 15904
+ 15769 1
+ 5 15896
= 15906 15907
spec 22 15751 12441
spec 15908 51 15909
subst 15778 15783 15780 15905 15910
subst 15778 15780 15753 15781 15911
refl 15774
law 15913
subst 15777 15773 15753 15912 15914
+ 15770 1
+ 51 15906
= 15916 15917
spec 14443 15752 14444
spec 15918 51 15919
subst 15772 15774 15754 15915 15920
s 15753
= 1 15771
+ 15753 0
s 15924
+ 15770 0
s 15926
= 15927 193
add0 15753
law 15929
refl 15925
law 15931
subst 15928 15924 15753 15930 15932
addS 15753 0
law 15934
subst 15772 15925 15922 15933 15935
refl 15763
law 15937
subst 15923 15763 15922 15936 15938
= 15760 193
= 15759 1
+ 1 15738
+ 1 15942
+ 51 15943
* 313 15944
+ 5 438
+ 5 15946
+ 51 15947
* 12656 15948
= 15949 1
+ 1 15748
+ 15944 15951
+ 5 15765
+ 15948 15953
= 15954 1
+ 15943 15951
+ 51 15956
+ 15947 15953
+ 51 15958
= 15959 313
= 15958 1
+ 15942 15951
+ 1 15962
+ 15946 15953
+ 5 15964
= 15965 8
= 15964 1
+ 15738 15951
+ 1 15968
+ 438 15953
+ 5 15970
= 15971 8
+ 438 8
+ 5 15809
= 15973 15974
spec 15816 1 15817
spec 15975 15748 15976
refl 15969
law 15978
subst 15972 15968 15750 15977 15979
+ 15946 1
= 15981 15974
spec 22 15738 12441
spec 15982 15951 15983
subst 15967 15969 15751 15980 15984
refl 15963
law 15986
subst 15966 15962 15751 15985 15987
+ 15947 1
+ 5 15981
= 15989 15990
spec 22 15942 12441
spec 15991 15951 15992
subst 15961 15963 15752 15988 15993
refl 15957
law 15995
subst 15960 15956 15752 15994 15996
+ 15948 1
+ 51 15989
= 15998 15999
spec 14443 15943 14444
spec 16000 15951 16001
subst 15955 15957 15753 15997 16002
* 51 15944
* 1 15944
+ 16004 16005
* 51 15948
* 5 15948
+ 16007 16008
= 16009 1
+ 15944 16005
+ 15948 16008
= 16012 15998
= 16008 1
* 1 15943
+ 52 16015
* 5 15947
+ 12492 16017
= 16018 1
+ 1 16015
+ 5 16017
= 16021 8
= 16017 1
* 1 15942
+ 15738 16024
* 5 15946
+ 438 16026
= 16027 15809
* 5 8
+ 438 59
= 16029 16030
spec 73 1 12545
spec 16031 15738 16032
refl 16025
law 16034
subst 16028 16024 15747 16033 16035
spec 16031 15942 16032
subst 16023 16025 15748 16036 16037
refl 16020
law 16039
subst 16022 16015 15748 16038 16040
+ 1 16017
= 16018 16042
refl 16016
law 16044
subst 16043 52 1 12553 16045
subst 16019 16020 15951 16041 16046
spec 12560 15943 12561
subst 16014 16016 15951 16047 16048
refl 16011
law 16050
subst 16013 16005 15951 16049 16051
+ 1 16008
= 16009 16053
= 16007 1
* 51 15943
+ 14562 16056
* 51 15947
+ 14562 16058
= 16059 1
+ 51 16056
+ 51 16058
= 16062 313
= 16058 1
* 51 15942
+ 55 16065
* 51 15946
+ 236 16067
= 16068 1
+ 1 16065
+ 5 16067
= 16071 8
= 16067 1
* 51 15738
+ 55 16074
* 51 438
+ 236 16076
= 16077 1
+ 1 16074
+ 5 16076
= 16080 8
spec 56 15738 1886
refl 16079
law 16083
subst 16081 16074 15738 16082 16084
+ 1 16076
= 16077 16086
refl 16075
law 16088
subst 16087 55 1 2986 16089
subst 16078 16079 15942 16085 16090
spec 13896 1 13897
spec 13895 15738 16092
subst 16073 16075 15942 16091 16093
refl 16070
law 16095
subst 16072 16065 15942 16094 16096
+ 1 16067
= 16068 16098
refl 16066
law 16100
subst 16099 55 1 2986 16101
subst 16069 16070 15943 16097 16102
spec 13895 15942 16092
subst 16064 16066 15943 16103 16104
refl 16061
law 16106
subst 16063 16056 15943 16105 16107
+ 1 16058
= 16059 16109
refl 16057
law 16111
subst 16110 14562 51 14577 16112
subst 16060 16061 15944 16108 16113
spec 14584 15943 14585
subst 16055 16057 15944 16114 16115
refl 16006
law 16117
subst 16054 16004 15944 16116 16118
subst 16010 16011 15952 16052 16119
spec 12660 1 12661
spec 12659 15944 16121
subst 15950 16006 15952 16120 16122
subst 15950 15952 15753 16003 16123
* 313 15755
* 12656 15758
= 16126 12657
= 15758 1
* 313 313
* 12656 12656
= 16130 1
+ 313 15942
spec 14442 15942 15022
* 1 313
+ 14582 16134
* 51 12656
* 5 12656
+ 16136 16137
= 16138 1
+ 313 16134
+ 12656 16137
= 16141 14441
= 16137 1
+ 52 15738
+ 12492 438
+ 1 438
= 16145 16146
refl 16144
law 16148
subst 16147 52 1 12553 16149
spec 12560 1 12561
subst 16143 16144 15942 16150 16151
refl 16140
law 16153
subst 16142 16134 15942 16152 16154
+ 1 16137
= 16138 16156
= 16136 1
+ 14562 236
= 16159 1
+ 51 55
+ 51 236
= 16162 313
refl 16161
law 16164
subst 16163 55 1 2986 16165
+ 1 236
= 16159 16167
refl 14583
law 16169
subst 16168 14562 51 14577 16170
subst 16160 16161 313 16166 16171
spec 14584 1 14585
subst 16158 14583 313 16172 16173
refl 16135
law 16175
subst 16157 14582 313 16174 16176
subst 16139 16140 16132 16155 16177
spec 12659 313 16121
subst 16131 16135 16132 16178 16179
subst 16131 16132 15944 16133 16180
* 313 193
* 12656 6
= 16183 12657
refl 16182
law 16185
subst 16184 193 313 8261 16186
* 1 6
= 15758 16188
refl 15755
law 16190
subst 16189 193 313 8261 16191
subst 16128 16182 16129 16187 16192
subst 16128 16129 15944 16181 16193
refl 16125
law 16195
subst 16127 15755 15944 16194 16196
* 1 15758
= 15759 16198
refl 15756
law 16200
subst 16199 193 313 8261 16201
subst 15941 16125 15945 16197 16202
subst 15941 15945 15753 16124 16203
refl 15757
law 16205
subst 15940 15756 15753 16204 16206
subst 15762 15922 15763 15939 16207
subst 15762 15763 15754 15921 16208
subst 15761 15757 15754 16209 16206
+ 51 313
+ 51 15942
* 16211 16212
+ 51 12656
+ 51 15946
* 16214 16215
= 16216 1
+ 1 15951
+ 51 16218
+ 16212 16219
+ 5 15953
+ 51 16221
+ 16215 16222
= 16223 1
+ 15942 16219
+ 51 16225
+ 15946 16222
+ 51 16227
= 16228 313
= 16227 1
+ 15738 16219
+ 1 16231
+ 438 16222
+ 5 16233
= 16234 8
= 16233 1
+ 15738 16218
+ 51 16237
+ 438 16221
+ 51 16239
= 16240 313
= 16239 1
spec 15975 15951 15976
subst 16242 15969 15751 15980 16243
refl 16238
law 16245
subst 16241 16237 15751 16244 16246
spec 15811 16218 15818
subst 16236 16238 15779 16247 16248
refl 16232
law 16250
subst 16235 16231 15779 16249 16251
spec 15982 16219 15983
subst 16230 16232 15780 16252 16253
subst 16230 15780 15753 15781 16254
refl 16226
law 16256
subst 16229 16225 15753 16255 16257
+ 16215 1
+ 51 15981
= 16259 16260
spec 14443 15942 14444
spec 16261 16219 16262
subst 16224 16226 15754 16258 16263
* 51 16212
* 313 16212
+ 16265 16266
* 51 16215
* 12656 16215
+ 16268 16269
= 16270 1
+ 16212 16266
+ 16215 16269
= 16273 16259
= 16269 1
+ 1 15747
+ 16212 16276
+ 5 15764
+ 16215 16278
= 16279 1
+ 15942 16276
+ 51 16281
+ 15946 16278
+ 51 16283
= 16284 313
= 16283 1
+ 15738 16276
+ 1 16287
+ 438 16278
+ 5 16289
= 16290 8
spec 15975 15747 15976
refl 16288
law 16293
subst 16291 16287 15951 16292 16294
spec 15982 16276 15983
subst 16286 16288 16218 16295 16296
refl 16282
law 16298
subst 16285 16281 16218 16297 16299
spec 16261 16276 16262
subst 16280 16282 16219 16300 16301
* 1 16212
+ 16265 16303
* 5 16215
+ 16268 16305
= 16306 1
+ 16212 16303
+ 16215 16305
= 16309 16259
= 16305 1
+ 52 16024
+ 12492 16026
= 16313 1
+ 1 16024
+ 5 16026
= 16316 8
refl 16315
law 16318
subst 16317 16024 15747 16033 16319
+ 1 16026
= 16313 16321
refl 16312
law 16323
subst 16322 52 1 12553 16324
subst 16314 16315 16276 16320 16325
spec 12560 15942 12561
subst 16311 16312 16276 16326 16327
refl 16308
law 16329
subst 16310 16303 16276 16328 16330
+ 1 16305
= 16306 16332
= 16268 1
+ 14562 16065
+ 14562 16067
= 16336 1
+ 51 16065
+ 51 16067
= 16339 313
refl 16338
law 16341
subst 16340 16065 15942 16094 16342
= 16336 16098
refl 16335
law 16345
subst 16344 14562 51 14577 16346
subst 16337 16338 16212 16343 16347
spec 14584 15942 14585
subst 16334 16335 16212 16348 16349
refl 16304
law 16351
subst 16333 16265 16212 16350 16352
subst 16307 16308 16277 16331 16353
spec 12659 16212 16121
subst 16275 16304 16277 16354 16355
subst 16275 16277 16219 16302 16356
refl 16272
law 16358
subst 16274 16266 16219 16357 16359
+ 1 16269
= 16270 16361
refl 16267
law 16363
subst 16362 16265 16212 16350 16364
subst 16271 16272 16220 16360 16365
* 16214 1
+ 55 12657
= 16367 16368
spec 12660 313 12661
spec 16369 16212 16370
subst 16217 16267 16220 16366 16371
subst 16217 16220 15754 16264 16372
* 193 1
s 16374
* 16211 16375
* 16214 15744
= 16377 16367
= 15744 1
+ 15942 51
+ 15946 51
= 16381 1
+ 51 15738
+ 1 16383
spec 13928 15738 13930
+ 15738 51
+ 1 16386
+ 438 51
+ 5 16388
= 16389 8
= 15809 16146
spec 15 15738 1886
spec 16391 51 16392
refl 16387
law 16394
subst 16390 16386 16383 16393 16395
spec 15982 51 15983
subst 16382 16387 16384 16396 16397
subst 16382 16384 16212 16385 16398
s 15942
= 1 16381
+ 15942 0
s 16402
+ 15946 0
s 16404
= 16405 193
add0 15942
law 16407
refl 16403
law 16409
subst 16406 16402 15942 16408 16410
addS 15942 0
law 16412
subst 16382 16403 16400 16411 16413
refl 16380
law 16415
subst 16401 16380 16400 16414 16416
= 15744 193
= 15743 1
* 313 1
* 12656 5
= 16421 1
+ 55 15738
+ 236 438
= 16424 16146
refl 16423
law 16426
subst 16425 55 1 2986 16427
spec 12659 1 16121
subst 16422 16423 15942 16428 16429
= 15743 64
refl 16374
law 16432
subst 16431 193 313 8261 16433
subst 16419 16420 15942 16430 16434
refl 16375
law 16436
subst 16418 16374 15942 16435 16437
subst 16379 16400 16380 16417 16438
subst 16379 16380 16212 16399 16439
refl 16376
law 16441
subst 16378 16375 16212 16440 16442
* 1 15744
= 15745 16444
s 193
= 9382 1
+ 313 51
+ 12656 51
= 16449 1
+ 51 8232
+ 51 8235
= 16452 313
refl 16451
law 16454
subst 16453 8232 313 8234 16455
spec 14442 51 15022
subst 16450 16451 16211 16456 16457
s 313
= 1 16449
+ 313 0
s 16461
+ 12656 0
s 16463
= 16464 193
add0 313
law 16466
refl 16462
law 16468
subst 16465 16461 313 16467 16469
addS 313 0
law 16471
subst 16450 16462 16459 16470 16472
refl 16448
law 16474
subst 16460 16448 16459 16473 16475
= 9382 193
refl 16446
law 16478
subst 16477 193 313 8261 16479
subst 16447 16459 16448 16476 16480
subst 16447 16448 16211 16458 16481
* 16446 16375
refl 16483
law 16484
subst 16445 16446 16211 16482 16485
subst 15746 16376 16213 16443 16486
subst 15746 16213 15754 16373 16487
subst 15746 15754 15757 16210 16488
subst 15741 193 5 15742 16489
mp 15734 15735 16490
intro 16491
mp 15731 1886 16492
intro 16493
gen 16494
mp 196 15724 16495
intro 16496
dne 16497
intro 16498
gen 16499
mp 446 15722 16500
intro 16501
spec 198 1 1886
imp 346 8340
spec 189 0 1886
spec 16504 1 16505
mp 346 16506 1886
mp 8339 16507 8347
intro 16508
mp 192 16503 16509
intro 16510
gen 16511
mp 437 16502 16512
intro 16513
imp 424 89
all 16515
= 11101 17
imp 16517 89
all 16518
imp 16519 89
imp 16520 89
imp 705 16521
imp 16522 89
imp 16523 89
all 16524
imp 16525 89
* 193 5
spec 414 16527 1886
spec 16526 17 16528
imp 713 89
all 16530
imp 16531 89
spec 16530 1 1886
imp 11108 713
* 475 1
+ 16535 5
= 16536 606
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
imp 8871 16541
imp 16542 89
imp 16543 8880
all 16544
= 417 613
imp 16546 89
all 16547
imp 16548 89
imp 16549 89
imp 260 16550
imp 16551 89
= 613 262
imp 16553 89
all 16554
imp 16555 89
imp 16556 89
imp 260 16557
imp 16558 89
imp 16552 16559
all 16560
all 16561
spec 428 112 1886
spec 16562 17 16563
spec 16545 5 16564
spec 16534 1 16565
mp 424 16566 1886
mp 269 16533 16567
intro 16568
mp 16532 1886 16569
intro 16570
gen 16571
mp 16516 16529 16572
intro 16573
dne 16574
gen 16575
gen 16576
gen 16577
mp 435 16514 16578
intro 16579
mp 423 1886 11247
intro 16581
dne 16582
mp 260 1886 16583
mp 421 1886 1886
intro 16585
intro 16586
mp 423 1886 16587
intro 16588
dne 16589
spec 558 1 1886
= 1 11260
subst 16592 417 127 1886 11270
subst 5033 417 262 11271 16593
mp 263 16591 16594
intro 16595
mp 560 1886 16596
intro 16597
gen 16598
mp 420 16590 16599
intro 16600
dne 16601
mp 266 16584 16602
intro 16603
intro 16604
gen 16605
gen 16606
gen 16607
gen 16608
mp 429 16580 16609
intro 16610
= 403 168
imp 16612 89
all 16613
imp 16614 89
imp 16615 89
imp 401 16616
imp 16617 89
imp 16618 89
all 16619
imp 16620 89
imp 413 16621
all 16622
+ 15725 5
= 16624 0
imp 16625 89
all 16626
imp 16627 89
imp 16628 89
imp 8076 16629
imp 16630 89
imp 16631 89
all 16632
imp 16633 89
ind 413
+ 58 0
= 16636 0
imp 16637 89
all 16638
imp 16639 89
imp 16640 89
imp 341 16641
imp 16642 89
spec 16632 0 1886
mp 341 1886 14966
* 193 0
+ 16646 0
= 16647 0
spec 16638 0 1886
* 6 0
+ 16650 0
= 16651 1
mul0 193
law 16653
add0 16646
law 16655
subst 16652 16646 0 16654 16656
mp 16648 16649 16657
intro 16658
mp 16640 16645 16659
intro 16660
mp 16643 16644 16661
intro 16662
mp 16634 16635 16663
+ 660 5
= 16665 397
imp 16666 89
all 16667
imp 16668 89
imp 16669 89
imp 14070 16670
imp 16671 89
imp 16672 89
all 16673
imp 16674 89
mp 407 1886 1886
intro 16676
intro 16677
mp 409 1886 16678
intro 16679
dne 16680
+ 11306 5
= 16682 307
imp 16683 89
all 16684
imp 16685 89
imp 16686 89
imp 14157 16687
imp 16688 89
imp 16689 89
all 16690
imp 16691 89
= 6 397
imp 16693 89
= 9085 307
imp 16695 89
all 16696
imp 16697 89
+ 660 168
= 16699 397
imp 16700 89
all 16701
imp 16702 89
imp 16703 89
imp 16698 16704
imp 16705 89
spec 16690 6 1886
imp 14999 89
= 9090 5
imp 16709 89
all 16710
imp 16711 89
imp 16708 16712
imp 7416 16713
spec 210 6 1886
spec 16714 397 16715
mp 10431 16716 1886
mp 16694 16717 1886
mp 16698 1886 16718
+ 402 6
= 16720 168
spec 16701 1 1886
+ 657 168
= 16723 1
s 403
s 11292
= 16726 193
refl 16725
law 16728
subst 16727 403 17 1886 16729
addS 402 5
law 16731
subst 16724 16725 168 16730 16732
mp 16721 16722 16733
intro 16734
mp 16703 16719 16735
intro 16736
mp 16706 16707 16737
intro 16738
mp 16692 1886 16739
intro 16740
+ 660 0
= 16742 397
imp 16743 89
all 16744
imp 16745 89
imp 16746 89
imp 12015 16747
imp 16748 89
spec 16690 0 1886
spec 341 112 1886
mp 12015 1886 16751
* 397 193
+ 16753 0
= 16754 168
spec 16744 193 1886
+ 11733 0
= 16757 1
+ 402 397
= 11574 1
+ 64 1
+ 64 168
= 16761 16762
= 1 307
= 1 168
refl 6
law 16766
subst 16765 6 397 1886 16767
refl 397
law 16769
subst 16764 397 6 16768 16770
+ 58 6
refl 16772
law 16773
subst 16763 6 397 16771 16774
subst 16760 16720 168 16733 16775
mulS 397 1
law 16777
add0 16753
law 16779
subst 16758 16753 16759 16778 16780
subst 16758 16759 168 16776 16781
mp 16755 16756 16782
intro 16783
mp 16746 16752 16784
intro 16785
mp 16749 16750 16786
intro 16787
mp 16692 1886 16788
intro 16789
mp 16694 16741 16790
intro 16791
dne 16792
mp 16692 1886 16793
intro 16794
gen 16795
mp 406 16681 16796
intro 16797
dne 16798
intro 16799
mp 409 1886 11464
intro 16801
dne 16802
mp 401 16800 16803
mp 16675 1886 16804
intro 16805
gen 16806
mp 412 1886 16807
intro 16808
dne 16809
intro 16810
gen 16811
mp 16623 16664 16812
gen 16813
mp 415 16611 16814
intro 16815
= 8 397
imp 16817 89
all 16818
imp 16819 89
imp 16820 382
imp 346 16821
all 16822
imp 16823 386
imp 16824 89
imp 16825 89
imp 346 16826
imp 16827 89
imp 16828 89
all 16829
imp 16830 89
imp 394 16831
all 16832
imp 216 89
all 16834
imp 16835 89
imp 16836 382
imp 346 16837
all 16838
imp 16839 200
imp 16840 89
imp 16841 89
imp 346 16842
imp 16843 89
imp 16844 89
all 16845
imp 16846 89
ind 394
= 59 168
imp 16849 89
all 16850
imp 16851 89
imp 16836 16852
imp 346 16853
all 16854
imp 102 89
imp 16855 16856
imp 16857 89
imp 16858 89
imp 341 16859
imp 16860 89
spec 16845 193 1886
imp 108 346
imp 317 16863
all 16864
spec 125 51 1886
spec 16865 1 16866
spec 16864 0 16867
mp 346 16868 1886
mp 16836 16869 1886
mp 1917 1918 16870
intro 16871
dne 16872
intro 16873
intro 16874
gen 16875
mp 16855 1886 16876
mp 102 16877 11083
intro 16878
mp 16858 16645 16879
intro 16880
mp 16861 16862 16881
intro 16882
mp 16847 16848 16883
= 8 307
imp 16885 89
all 16886
imp 16887 89
imp 16888 382
imp 346 16889
all 16890
imp 724 89
imp 16891 16892
imp 16893 89
imp 16894 89
imp 346 16895
imp 16896 89
imp 16897 89
all 16898
imp 16899 89
* 5 168
= 313 16901
imp 16902 89
all 16903
imp 16904 89
* 17 397
= 59 16906
imp 16907 89
all 16908
imp 16909 89
imp 16820 16910
imp 346 16911
all 16912
= 113 16901
imp 16914 89
all 16915
imp 16916 89
imp 16917 89
imp 16913 16918
imp 16919 89
imp 16920 89
imp 16905 16921
imp 16922 89
spec 16898 16188 1886
= 313 168
imp 16925 89
all 16926
imp 16927 89
spec 353 1 1886
spec 352 6 16929
mp 346 16930 1886
spec 341 5 1886
mp 16928 16931 16932
mp 16905 1886 16933
imp 16765 89
= 70 148
imp 16936 89
all 16937
imp 16938 89
imp 1948 16939
spec 366 1 1886
spec 365 5 16941
spec 16940 168 16942
imp 462 510
imp 346 16944
spec 16945 1 1886
mp 346 16946 1886
spec 231 17 14276
spec 209 168 14274
mp 16820 16949 1886
mp 16935 16950 1886
mp 401 16948 16951
mp 378 16947 16952
mp 382 16943 16953
mp 16910 1886 16954
intro 16955
= 64 16901
spec 16908 5 1886
= 1479 16906
subst 1837 1 168 1886 2934
* 1 397
= 402 16961
spec 66 168 1886
spec 16962 5 16963
subst 16959 168 1 16960 16964
mp 16957 16958 16965
intro 16966
mp 16910 1886 16967
intro 16968
mp 16935 16956 16969
intro 16970
dne 16971
intro 16972
intro 16973
gen 16974
mp 16913 1886 16975
= 8 16901
imp 16977 89
all 16978
imp 16979 89
spec 10220 1 10221
spec 11960 16188 16981
mp 121 16982 1886
spec 373 1 1886
spec 372 6 16984
mp 16928 16985 16932
mp 16980 16983 16986
mp 16917 16976 16987
intro 16988
mp 16920 16934 16989
intro 16990
mp 16923 16924 16991
intro 16992
intro 16993
mp 121 1886 1886
intro 16995
intro 16996
mp 387 1886 16997
intro 16998
dne 16999
mp 121 16994 17000
intro 17001
mp 385 1886 1886
intro 17003
intro 17004
mp 387 1886 17005
intro 17006
dne 17007
mp 385 17002 17008
intro 17009
mp 388 1886 1886
intro 17011
intro 17012
mp 390 1886 17013
intro 17014
dne 17015
mp 388 17010 17016
intro 17017
mp 390 1886 10388
intro 17019
dne 17020
mp 346 17018 17021
intro 17022
mp 391 17023 1886
mp 16900 1886 17024
intro 17025
gen 17026
mp 393 1886 17027
intro 17028
dne 17029
intro 17030
gen 17031
mp 16833 16884 17032
gen 17033
mp 396 16816 17034
intro 17035
+ 12495 1
= 17037 69
imp 17038 89
all 17039
imp 17040 89
= 25 12495
imp 17042 89
all 17043
imp 17044 89
= 113 13299
imp 17046 89
all 17047
imp 17048 89
+ 13299 1
= 17050 5
imp 17051 89
all 17052
imp 17053 89
imp 17054 121
imp 17049 17055
spec 11961 12492 11962
spec 17056 59 17057
= 5 12492
imp 6953 121
spec 110 5 1886
spec 17060 12492 17061
= 1 12495
refl 12492
law 17064
subst 17063 12492 5 6263 17065
mp 17059 17062 17066
mp 17045 17058 17067
= 17050 148
imp 17069 89
all 17070
imp 17071 89
imp 346 17072
imp 14092 17073
= 147 5022
imp 17075 89
all 17076
imp 17077 89
imp 108 17078
imp 12007 17079
all 17080
= 8278 148
imp 17082 89
all 17083
imp 17084 89
imp 108 17085
imp 3871 17086
all 17087
all 17088
spec 157 5 1886
spec 17089 5 17090
spec 17081 51 17091
spec 17074 1 17092
mp 10423 17093 10425
mp 346 17094 1886
mp 17041 17068 17095
intro 17096
gen 17097
gen 17098
mp 374 17036 17099
intro 17100
= 991 447
imp 17102 89
all 17103
imp 17104 89
* 112 64
= 17106 69
spec 17103 64 1886
* 127 4789
= 17109 1
* 355 5
* 5022 17
= 17112 1479
refl 17111
law 17114
subst 17113 355 17 1886 17115
= 1 17112
spec 6490 5 6491
subst 17117 17111 17106 17118 17115
subst 17110 17111 69 17116 17119
mp 17107 17108 17120
intro 17121
mp 17105 1886 17122
intro 17123
gen 17124
mp 358 1886 17125
intro 17126
dne 17127
intro 17128
gen 17129
gen 17130
gen 17131
mp 367 17101 17132
intro 17133
+ 14562 1
= 17135 69
imp 17136 89
all 17137
imp 17138 89
= 313 14562
imp 17140 89
all 17141
imp 17142 89
= 17135 5
imp 17144 89
all 17145
imp 17146 89
imp 17147 346
imp 17143 17148
spec 16865 14562 16866
spec 17149 59 17150
= 51 14562
= 51 1
imp 17153 346
spec 110 51 1886
spec 17154 14562 17155
= 1 14562
refl 14562
law 17158
subst 17157 14562 51 14577 17159
mp 17152 17156 17160
mp 17143 17151 17161
= 17135 148
imp 17163 89
all 17164
imp 17165 89
imp 346 17166
imp 587 17167
= 12026 5022
imp 17169 89
all 17170
imp 17171 89
imp 108 17172
imp 458 17173
all 17174
spec 12041 5 12042
spec 17175 51 17176
spec 17168 1 17177
mp 317 17178 1886
mp 346 17179 1886
mp 17139 17162 17180
intro 17181
intro 17182
gen 17183
gen 17184
mp 354 17134 17185
intro 17186
imp 97 341
spec 175 0 1886
spec 17188 1 17189
mp 97 17190 8110
gen 17191
mp 342 17187 17192
intro 17193
imp 1837 89
spec 209 5 14274
imp 386 378
spec 206 5 1886
spec 17197 1 17198
mp 200 17199 1886
mp 204 17196 17200
spec 17060 1 17061
subst 1837 1 5 1886 2934
mp 104 17202 17203
mp 108 1886 17204
intro 17205
mp 17195 17201 17206
intro 17207
gen 17208
gen 17209
mp 337 17194 17210
intro 17211
+ 15079 1
= 17213 148
imp 17214 89
all 17215
imp 17216 89
= 319 15079
imp 17218 89
all 17219
imp 17220 89
= 1258 10071
imp 17222 89
all 17223
imp 17224 89
+ 10071 1
= 17226 5
imp 17227 89
all 17228
imp 17229 89
= 1258 5
imp 17231 89
all 17232
imp 17233 89
imp 17230 17234
imp 17225 17235
= 6396 17
imp 17237 89
all 17238
imp 17239 89
= 6396 5
imp 17241 89
all 17242
imp 17243 89
imp 108 17244
imp 17240 17245
all 17246
spec 125 14388 1886
spec 17247 5848 17248
spec 17236 70 17249
+ 146 51
+ 17251 1
= 17252 15079
imp 17253 89
all 17254
imp 17255 89
= 319 17251
imp 17257 89
all 17258
imp 17259 89
+ 1256 51
= 1258 17261
imp 17262 89
all 17263
imp 17264 89
+ 17261 1
= 17266 5
imp 17267 89
all 17268
imp 17269 89
imp 17270 17234
imp 17265 17271
+ 148 51
spec 17247 17273 17248
spec 17272 5848 17274
= 14388 17273
= 318 1
imp 17277 17234
spec 110 14388 1886
spec 17278 17273 17279
= 1 17251
= 17251 1
spec 15269 51 15270
= 17251 8232
refl 17273
law 17285
subst 17284 148 5635 5651 17286
subst 17282 14609 14408 17283 17287
subst 17281 17273 14408 17288 17286
s 5635
+ 5615 51
= 1 17291
= 17291 1
+ 5615 0
s 17294
= 17295 193
add0 5635
law 17297
refl 14615
law 17299
subst 17296 14614 5635 17298 17300
addS 5635 0
law 17302
subst 17293 14615 17290 17301 17303
refl 14609
law 17305
subst 17292 14609 17290 17304 17306
= 318 193
refl 14388
law 17309
subst 17308 148 5635 5651 17310
subst 17277 17290 14609 17307 17311
subst 17277 14609 14408 17283 17312
subst 17277 14408 17273 17289 17313
mp 17276 17280 17314
mp 17260 17275 17315
+ 146 17
+ 17317 1
= 17318 15079
imp 17319 89
all 17320
imp 17321 89
= 17252 17317
imp 17323 89
all 17324
imp 17325 89
+ 1256 112
= 17266 17327
imp 17328 89
all 17329
imp 17330 89
+ 17327 1
= 17332 5
imp 17333 89
all 17334
imp 17335 89
imp 17336 17270
imp 17331 17337
+ 6394 51
+ 17339 1
= 17340 17
imp 17341 89
all 17342
imp 17343 89
= 17340 5
imp 17345 89
all 17346
imp 17347 89
imp 108 17348
imp 17344 17349
all 17350
+ 148 5
spec 125 17273 1886
spec 17351 17352 17353
spec 17338 5848 17354
= 147 146
imp 17356 89
all 17357
imp 17358 89
+ 1256 1
= 17360 1256
imp 17361 89
all 17362
imp 17363 89
+ 1256 5
= 17266 17365
imp 17366 89
all 17367
imp 17368 89
imp 346 17369
imp 17364 17370
+ 6394 1
= 17372 6394
imp 17373 89
all 17374
imp 17375 89
+ 6394 17
+ 17377 1
+ 6394 5
= 17378 17379
imp 17380 89
all 17381
imp 17382 89
imp 108 17383
imp 17376 17384
all 17385
* 613 270
+ 17387 1
= 17388 112
imp 17389 89
all 17390
imp 17391 89
+ 17387 17
+ 17393 1
= 17394 135
imp 17395 89
all 17396
imp 17397 89
imp 108 17398
imp 17392 17399
all 17400
all 17401
spec 144 148 1886
spec 17402 148 17403
spec 17386 51 17404
spec 17371 5 17405
spec 92 148 1886
mp 17359 17406 17407
mp 317 17408 1886
mp 17326 17355 17409
= 17352 5848
= 17317 1
imp 17412 17336
spec 110 17352 1886
spec 17413 5848 17414
= 1 15079
subst 17416 5848 15393 15543 15541
+ 5635 5
spec 15269 5 15270
= 17317 42
refl 17352
law 17421
subst 17420 148 5635 5651 17422
subst 17412 17418 15393 17419 17423
subst 17412 15393 5848 17417 17424
mp 17411 17415 17425
mp 17322 17410 17426
mp 17256 17316 17427
mp 17221 17250 17428
= 2832 127
imp 17430 89
all 17431
imp 17432 89
= 17226 5022
imp 17434 89
all 17435
imp 17436 89
imp 121 17437
imp 17433 17438
= 5165 270
imp 17440 89
all 17441
imp 17442 89
= 11688 5658
imp 17444 89
all 17445
imp 17446 89
imp 108 17447
imp 17443 17448
all 17449
= 11760 148
imp 17451 89
all 17452
imp 17453 89
imp 108 17454
imp 5213 17455
all 17456
all 17457
spec 157 397 1886
spec 17458 17 17459
spec 17450 5 17460
spec 17439 1 17461
mp 312 17462 1886
mp 108 17463 1886
mp 17217 17429 17464
intro 17465
intro 17466
intro 17467
gen 17468
gen 17469
gen 17470
gen 17471
mp 330 17212 17472
intro 17473
= 51 243
imp 17475 89
all 17476
imp 17477 89
imp 17478 89
imp 241 17479
imp 17480 89
= 51 262
imp 17482 89
all 17483
imp 17484 89
imp 17485 89
imp 260 17486
imp 17487 89
s 5630
+ 17489 1
= 17490 276
imp 17491 89
all 17492
imp 17493 89
+ 281 5630
= 51 17495
imp 17496 89
all 17497
imp 17498 89
imp 17499 89
imp 17494 17500
imp 17501 89
imp 17488 17502
imp 254 17503
all 17504
all 17505
imp 17481 89
imp 17506 17507
imp 17508 89
imp 17509 89
imp 17481 17510
imp 17511 89
imp 17512 89
all 17513
imp 17514 89
spec 303 51 1886
s 14562
= 235 17517
imp 17518 89
all 17519
imp 17520 89
* 1 17517
+ 17522 51
= 51 17523
imp 17524 89
all 17525
imp 17526 89
imp 17527 89
imp 17521 17528
imp 17529 89
* 168 51
s 17531
= 7 17532
imp 17533 89
all 17534
imp 17535 89
* 1 17532
+ 17537 5
= 51 17538
imp 17539 89
all 17540
imp 17541 89
imp 17542 89
imp 17536 17543
imp 17544 89
+ 17290 1
* 274 51
s 17547
= 17546 17548
imp 17549 89
all 17550
imp 17551 89
* 1 17548
+ 17553 5635
= 51 17554
imp 17555 89
all 17556
imp 17557 89
imp 17558 89
imp 17552 17559
imp 17560 89
imp 17545 17561
imp 254 17562
all 17563
all 17564
imp 17530 89
imp 17565 17566
imp 17567 89
imp 17568 89
imp 17530 17569
imp 17570 89
spec 17513 51 1886
+ 234 0
= 17573 17517
spec 17519 0 1886
= 17573 1
+ 51 51
= 1 17517
= 17517 1
= 1 17577
= 17577 1
+ 51 0
s 17582
= 17583 193
add0 51
law 17585
refl 17583
law 17587
subst 17584 17582 51 17586 17588
addS 51 0
law 17590
subst 17581 17583 234 17589 17591
refl 17577
law 17593
subst 17580 17577 234 17592 17594
= 17517 193
refl 17517
law 17597
subst 17596 14562 51 14577 17598
subst 17579 234 17577 17595 17599
subst 17578 17517 17577 17600 17598
+ 17577 0
add0 17577
law 17603
= 17573 8238
refl 17573
law 17606
subst 17605 234 17577 17595 17607
subst 17576 17602 17577 17604 17608
subst 17576 17577 17517 17601 17609
mp 17574 17575 17610
intro 17611
mp 17521 1886 17612
* 0 17517
+ 17614 51
= 51 17615
spec 17525 0 1886
= 1 17615
= 17615 1
+ 0 51
spec 3 51 1886
= 17615 8232
= 17614 1
* 0 17577
spec 49 17577 1886
= 17614 48
refl 17614
law 17627
subst 17626 17517 17577 17600 17628
subst 17623 17624 0 17625 17629
refl 17615
law 17631
subst 17622 17614 0 17630 17632
subst 17619 17620 51 17621 17633
subst 17618 17615 51 17634 17632
mp 17616 17617 17635
intro 17636
mp 17527 17613 17637
intro 17638
mp 17530 1886 17639
mp 17565 1886 10487
mp 17530 17641 17639
intro 17642
mp 17568 17640 17643
intro 17644
mp 17571 17572 17645
intro 17646
mp 17515 17516 17647
intro 17648
gen 17649
mp 306 17474 17650
intro 17651
+ 6568 1
= 17653 8235
imp 17654 89
all 17655
imp 17656 89
= 6623 18
imp 17658 89
all 17659
imp 17660 89
imp 17661 1430
all 17662
spec 166 5 1886
spec 17663 1 17664
spec 164 51 17665
= 169 8235
imp 17667 89
all 17668
imp 17669 89
= 17653 168
imp 17671 89
all 17672
imp 17673 89
+ 6573 1
= 17675 397
imp 17676 89
all 17677
imp 17678 89
= 17675 5
imp 17680 89
all 17681
imp 17682 89
imp 7416 17683
imp 17679 17684
+ 6610 1
= 17686 17
imp 17687 89
all 17688
imp 17689 89
= 17686 5
imp 17691 89
all 17692
imp 17693 89
imp 108 17694
imp 17690 17695
all 17696
spec 125 8235 1886
spec 17697 6 17698
spec 17685 8232 17699
= 8235 6
imp 15002 17683
spec 110 8235 1886
spec 17702 6 17703
subst 16765 6 12656 15015 16767
subst 15002 12656 6 17705 15000
mp 17701 17704 17706
mp 17674 17700 17707
= 7 8235
imp 17709 89
all 17710
imp 17711 89
= 754 168
imp 17713 89
all 17714
imp 17715 89
imp 186 7416
imp 17716 17717
spec 7429 193 7430
spec 17718 8232 17719
mp 173 17720 1886
= 193 8232
spec 8227 8232 8228
subst 8236 8232 313 8234 8252
subst 8226 313 8232 17724 8261
mp 17722 17723 17725
mp 17712 17721 17726
mp 17670 17708 17727
mp 17657 17666 17728
intro 17729
gen 17730
gen 17731
mp 233 17652 17732
intro 17733
imp 117 89
= 221 220
= 220 5598
= 17 112
imp 17737 17738
imp 14971 17739
= 5598 221
imp 17741 1699
imp 1430 17742
all 17743
spec 226 5 1886
spec 17744 17 17745
spec 17740 1 17746
imp 16892 462
spec 206 17 1886
spec 17748 5 17749
mp 17735 17750 1886
mp 473 17747 17751
* 112 6
= 1 17753
refl 220
law 17755
subst 17754 220 221 1886 17756
mp 17736 17752 17757
subst 1022 5 17 17758 4230
mp 37 1886 17759
intro 17760
= 5598 220
imp 17762 3395
imp 132 17763
* 127 193
= 17765 221
imp 17766 2416
imp 4105 17767
all 17768
spec 226 17 1886
spec 17769 5 17770
spec 17764 1 17771
mp 117 17772 1886
mp 222 17773 1886
mp 37 1886 17774
intro 17775
mp 17735 17761 17776
intro 17777
dne 17778
intro 17779
gen 17780
gen 17781
gen 17782
mp 230 17734 17783
intro 17784
= 16188 0
= 127 128
= 1 12670
refl 6296
law 17789
subst 17788 6296 112 13463 17790
subst 17787 0 1 8347 17791
subst 3851 113 17 1886 17792
intro 17793
= 16761 0
= 13136 0
imp 17796 191
spec 218 64 1886
spec 17797 1 17798
+ 4789 5
= 17800 1
= 1 16901
mulS 1 5
law 17803
refl 16188
law 17805
subst 17802 16188 16761 17804 17806
subst 17801 16188 0 1886 17807
mp 17795 17799 17808
mp 191 17794 17809
intro 17810
+ 17753 16188
+ 17753 0
= 17812 17813
+ 1 16901
= 17815 8238
= 16901 0
imp 17816 17817
+ 1 16906
= 17819 13
= 16906 5
imp 17820 17821
all 17822
spec 46 16188 1886
spec 17823 0 17824
spec 17818 17753 17825
* 127 168
+ 17827 16901
= 17828 1
* 113 6
* 6622 168
= 17831 1
* 17 6
* 112 168
= 17834 1
+ 17827 0
= 1 17836
add0 17753
law 17838
refl 17813
law 17840
subst 17837 17813 17753 17839 17841
= 1 17827
refl 17753
law 17844
subst 17843 17753 17833 1886 17845
subst 17835 17753 17813 17842 17846
* 1 168
= 17831 17848
refl 17830
law 17850
subst 17849 113 17 1886 17851
subst 17832 17833 17813 17847 17852
+ 5635 112
+ 64 17854
+ 1 17855
= 1 17831
* 6569 12656
+ 5 127
* 17859 6540
= 17860 1
+ 1 64
+ 17862 17854
+ 15246 1
+ 5 13136
= 17864 17865
spec 22 64 12441
spec 17866 17854 17867
* 1 12656
* 112 12656
+ 17869 17870
* 5 6540
* 127 6540
+ 17872 17873
= 17874 1
+ 17862 17870
+ 15246 17873
= 17877 17864
= 17873 1
+ 112 5635
spec 12886 5635 12887
+ 13299 148
* 127 51
+ 17883 146
= 17884 1
+ 112 148
+ 127 146
= 17887 128
refl 17886
law 17889
subst 17888 148 5635 5651 17890
= 17884 15531
spec 53 112 1886
refl 17882
law 17894
subst 17892 13299 112 17893 17895
subst 17885 17886 17880 17891 17896
* 127 313
+ 17883 991
= 17898 17899
spec 15316 51 15317
spec 17900 5 17901
subst 17879 17882 17880 17897 17902
subst 17879 17880 17854 17881 17903
refl 17876
law 17905
subst 17878 17870 17854 17904 17906
+ 1 17873
= 17874 17908
= 17872 1
+ 52 64
+ 12492 4789
+ 1 4789
= 17912 17913
refl 17911
law 17915
subst 17914 52 1 12553 17916
spec 12560 5 12561
subst 17910 17911 17862 17917 17918
refl 17871
law 17920
subst 17909 17869 17862 17919 17921
subst 17875 17876 17863 17907 17922
* 17859 1
+ 59 991
= 17924 17925
spec 79 112 12571
spec 17926 12656 17927
subst 17861 17871 17863 17923 17928
subst 17861 17863 17856 17868 17929
* 6569 6
* 17859 168
= 17932 17924
refl 17931
law 17934
subst 17933 6 12656 15015 17935
spec 12886 1 12887
subst 17849 113 6569 17937 17851
subst 17832 17931 17858 17936 17938
subst 17832 17858 17856 17930 17939
subst 17857 17830 17856 17940 17851
+ 17854 17862
+ 5615 127
+ 17943 15246
= 17944 1
+ 64 112
+ 1 17946
+ 5635 17947
+ 4789 127
+ 5 17949
+ 5615 17950
= 17951 1
+ 5635 17946
+ 1 17953
+ 5615 17949
+ 5 17955
= 17956 8
+ 5615 13136
+ 4789 14428
= 17958 17959
spec 15423 64 15424
spec 17960 112 17961
refl 17954
law 17963
subst 17957 17953 17855 17962 17964
spec 15423 1 15424
spec 14430 17946 17966
subst 17952 17954 17856 17965 17967
+ 112 17862
+ 5635 17969
+ 127 15246
+ 5615 17971
= 17972 14428
= 17971 1
+ 112 64
+ 1 17975
+ 127 4789
+ 5 17977
= 17978 8
spec 12886 64 12887
refl 17976
law 17981
subst 17979 17975 17946 17980 17982
spec 6605 64 12906
subst 17974 17976 17947 17983 17984
refl 17970
law 17986
subst 17973 17969 17947 17985 17987
+ 17943 1
+ 5615 128
= 17989 17990
+ 886 5
+ 17992 1
= 17993 15419
all 17994
spec 23 5635 1886
spec 17995 112 17996
spec 17991 17862 17997
subst 17945 17970 17948 17988 17998
subst 17945 17948 17856 17968 17999
+ 17854 16188
+ 17943 16901
= 18002 17989
= 16901 1
= 16901 59
subst 18005 6 12656 15015 17806
subst 18004 17869 17862 17919 18006
refl 18001
law 18008
subst 18003 16188 17862 18007 18009
= 17828 17815
= 17827 1
= 17827 991
subst 18013 6 12656 15015 17845
subst 18012 17870 17854 17904 18014
refl 17812
law 18016
subst 18011 17753 17854 18015 18017
subst 17829 18001 17942 18010 18018
subst 17829 17942 17856 18000 18019
subst 17829 17856 17830 17941 18020
subst 17829 17830 17813 17853 18021
mp 17814 17826 18022
mp 17786 17811 18023
mp 3395 1886 18024
intro 18025
gen 18026
mp 116 1886 18027
intro 18028
dne 18029
intro 18030
intro 18031
gen 18032
gen 18033
gen 18034
mp 227 17785 18035
intro 18036
+ 5 193
= 18038 0
= 193 0
imp 18039 18040
imp 217 18041
all 18042
= 8238 0
imp 18044 1562
ind 217
mp 18045 18046 2647
= 9 0
nz 8
law 18049
s 18
= 18051 1
+ 17 6
= 1 18053
addS 5 1
law 18055
refl 18038
law 18057
subst 18054 18038 9 18056 18058
subst 18052 18038 0 1886 18059
mp 18048 18050 18060
intro 18061
dne 18062
intro 18063
intro 18064
gen 18065
mp 18043 18047 18066
gen 18067
mp 219 18037 18068
intro 18069
spec 7429 1 7430
spec 8104 5 18071
spec 9369 1 9370
mp 108 18073 1886
mp 187 18074 1886
mp 186 18072 18075
mp 204 18076 1886
mp 10468 10469 18077
intro 18078
dne 18079
intro 18080
intro 18081
gen 18082
gen 18083
mp 215 18070 18084
intro 18085
mp 192 16503 1886
spec 310 1 1886
+ 307 5
= 18089 1
= 1 133
refl 135
law 18092
subst 18091 135 17 1886 18093
subst 1749 17 135 18094 7106
= 18089 128
+ 51 6569
+ 112 193
+ 127 6
= 1 18099
= 18099 1
+ 127 12656
= 18102 1
+ 51 6622
= 18104 313
refl 6601
law 18106
subst 18105 113 6569 17937 18107
+ 127 313
+ 51 128
= 18109 18110
spec 12898 51 12899
spec 18111 1 18112
subst 18103 6601 18097 18108 18113
= 18099 128
refl 18098
law 18116
subst 18115 193 313 8261 18117
subst 18101 6600 18097 18114 18118
subst 18100 18098 18097 18119 18117
+ 6542 1
+ 6598 5
= 18122 1
+ 6598 1
= 18124 18110
spec 14443 112 14444
spec 18125 1 18126
subst 18123 6601 18097 18108 18127
= 18089 13
refl 754
law 18130
subst 18129 397 6542 13473 18131
subst 18090 18121 18097 18128 18132
subst 18090 18097 18098 18120 18133
subst 18096 193 5 15742 18134
subst 18090 135 17 18095 18135
mp 8099 18088 18136
intro 18137
mp 312 1886 18138
intro 18139
gen 18140
mp 196 18087 18141
intro 18142
dne 18143
mp 8102 1886 18144
intro 18145
= 112 113
subst 18147 0 1 8347 6302
subst 7712 25 5 1886 18148
mp 37 1886 18149
intro 18150
dne 18151
mp 8102 1886 18152
intro 18153
mp 192 18146 18154
intro 18155
dne 18156
mp 8102 1886 18157
intro 18158
gen 18159
mp 107 1886 18160
intro 18161
dne 18162
intro 18163
intro 18164
gen 18165
gen 18166
mp 211 18086 18167
intro 18168
imp 186 89
= 8 168
imp 18171 89
all 18172
imp 18173 89
imp 18170 18174
all 18175
imp 206 18176
all 18177
imp 97 89
imp 18179 16836
all 18180
ind 206
mp 97 1886 8110
intro 18183
dne 18184
intro 18185
gen 18186
mp 18181 18182 18187
= 25 397
imp 18189 89
all 18190
imp 18191 89
spec 175 1 1886
spec 174 17 18193
spec 17748 1 1886
= 308 6
imp 18196 89
all 18197
imp 18198 89
imp 724 18199
spec 175 17 1886
spec 18200 1 18201
mp 121 18202 1886
subst 7426 193 5 15742 18203
mp 8102 1886 18204
intro 18205
mp 386 18195 18206
mp 378 18194 18207
subst 16888 193 5 15742 18208
mp 18192 1886 18209
intro 18210
gen 18211
mp 196 18087 18212
intro 18213
dne 18214
mp 18174 1886 18215
intro 18216
spec 97 6 1886
subst 16820 0 1 8347 18218
mp 18174 1886 18219
intro 18220
mp 192 18217 18221
intro 18222
dne 18223
intro 18224
gen 18225
intro 18226
gen 18227
mp 18178 18188 18228
mp 207 18169 18229
intro 18230
imp 18040 89
= 6 193
imp 18233 89
all 18234
imp 18235 89
imp 18232 18236
imp 198 18237
all 18238
= 0 193
imp 18240 89
all 18241
imp 18242 89
imp 1571 18243
ind 198
dne 4396
intro 18246
mp 18244 18245 18247
= 193 193
spec 18234 1 1886
refl 193
law 18251
mp 18249 18250 18252
intro 18253
intro 18254
intro 18255
gen 18256
mp 18239 18248 18257
mp 199 18231 18258
intro 18259
mp 186 18072 1886
spec 110 1 1886
spec 109 5 18262
subst 1022 5 1 1886 4230
mp 1837 18263 18264
mp 204 18261 18265
mp 10468 10469 18266
intro 18267
intro 18268
gen 18269
gen 18270
mp 190 18260 18271
intro 18272
nz 1
law 18274
= 18038 8240
+ 1 6
= 18277 8238
= 6 0
imp 18278 18279
+ 1 168
= 18281 13
= 168 5
imp 18282 18283
all 18284
spec 46 193 1886
spec 18285 0 18286
spec 18280 5 18287
= 18053 1
= 1 6295
refl 8240
law 18291
subst 18290 8240 5 15005 18292
subst 14984 5 8240 18293 1886
+ 17 12656
= 18295 1
+ 17 313
= 18297 14993
spec 12740 51 12741
spec 18298 1 18299
subst 18296 13927 14981 14991 18300
= 18053 25
subst 18302 193 313 8261 18058
subst 18289 13926 14981 18301 18303
subst 18289 14981 7 15020 18304
subst 18289 7 8240 18294 18305
mp 18276 18288 18306
mp 18040 18275 18307
mp 89 1886 18308
intro 18309
gen 18310
mp 179 1886 18311
intro 18312
dne 18313
intro 18314
gen 18315
mp 182 18273 18316
intro 18317
spec 17714 1 1886
+ 397 5
= 18320 193
= 1 135
refl 25
law 18323
subst 18322 25 5 1886 18324
subst 1022 5 25 18325 4230
= 18320 1
+ 51 42
s 25
s 135
= 1 18330
= 18330 1
+ 42 51
+ 5 112
+ 18334 51
= 18335 1
+ 1 6540
spec 13928 17 13930
+ 1 6568
+ 5 6573
= 18340 8
refl 18339
law 18342
subst 18341 6568 6540 6572 18343
+ 18334 1
= 18345 12738
spec 22 17 12441
spec 18346 51 18347
subst 18336 18339 18337 18344 18348
subst 18336 18337 18328 18338 18349
s 42
= 1 18335
+ 42 0
s 18353
+ 18334 0
s 18355
= 18356 193
add0 42
law 18358
refl 18354
law 18360
subst 18357 18353 42 18359 18361
addS 42 0
law 18363
subst 18336 18354 18351 18362 18364
refl 18333
law 18366
subst 18352 18333 18351 18365 18367
= 18330 193
spec 6570 1 6571
refl 18329
law 18371
subst 18369 25 42 18370 18372
subst 18332 18351 18333 18368 18373
subst 18332 18333 18328 18350 18374
subst 18331 18329 18328 18375 18372
+ 6542 5
= 18377 1
+ 51 135
= 18379 313
refl 14993
law 18381
subst 18380 25 42 18370 18382
= 18121 6601
spec 14443 17 14444
spec 18384 1 18385
subst 18378 14993 18328 18383 18386
= 18320 13
refl 169
law 18389
subst 18388 168 6540 6588 18390
subst 18327 14992 18328 18387 18391
subst 18327 18328 18329 18376 18392
subst 18321 25 5 18326 18393
mp 170 18319 18394
intro 18395
mp 17716 1886 18396
intro 18397
gen 18398
mp 107 1886 18399
intro 18400
dne 18401
intro 18402
gen 18403
gen 18404
mp 176 18318 18405
intro 18406
spec 130 1 1886
+ 113 5
= 18409 18
= 6623 113
= 6622 112
imp 18411 18412
= 9919 8
= 9918 5
imp 18414 18415
all 18416
spec 40 113 1886
spec 18417 17 18418
spec 18413 5 18419
+ 6622 17
= 18421 1
+ 1 18334
+ 133 5
= 1 18424
= 18424 1
+ 6535 5
= 18427 1
+ 5 6569
spec 32 112 12756
+ 17 6622
= 18431 25
refl 12738
law 18433
subst 18432 113 6569 17937 18434
+ 6535 1
+ 17 128
= 18436 18437
spec 12399 112 12400
spec 18438 1 18439
subst 18428 12738 18429 18435 18440
subst 18428 18429 18423 18430 18441
= 18424 13
spec 12886 5 12887
refl 159
law 18445
subst 18443 135 18334 18444 18446
subst 18426 18345 18423 18442 18447
subst 18425 159 18423 18448 18446
+ 6569 5
+ 17859 17
= 18451 1
+ 1 135
+ 5 133
= 18454 8
refl 18453
law 18456
subst 18455 135 18334 18444 18457
+ 17859 1
= 18459 6604
spec 22 112 12441
spec 18460 5 18461
subst 18452 18453 18423 18458 18462
= 18421 42
refl 18409
law 18465
subst 18464 113 6569 17937 18466
subst 18422 18450 18423 18463 18467
subst 18422 18423 159 18449 18468
subst 18422 159 18 1886 18469
mp 18410 18420 18470
mp 114 18408 18471
intro 18472
mp 132 1886 18473
intro 18474
gen 18475
mp 162 1886 18476
intro 18477
dne 18478
intro 18479
gen 18480
gen 18481
gen 18482
mp 167 18407 18483
intro 18484
= 17360 146
imp 18486 89
all 18487
imp 18488 89
= 17372 1256
imp 18490 89
all 18491
imp 18492 89
+ 5635 991
+ 1256 18494
= 18495 146
spec 18491 18494 1886
+ 5615 64
+ 6394 18498
= 18499 1192
= 1 12287
refl 569
law 18502
subst 18501 569 127 1886 18503
subst 2779 127 569 18504 11263
* 12287 5
+ 5615 18506
+ 6394 18507
* 12287 1
= 18508 18509
= 1 6622
refl 113
law 18512
subst 18511 113 17 1886 18513
subst 1749 17 113 18514 7106
= 18508 1
+ 5635 886
+ 5619 18517
+ 64 18518
* 569 113
* 12287 6622
= 1 18521
= 18521 1
+ 5 270
* 18524 6569
+ 17 606
* 18526 17859
= 18527 1
+ 64 5635
+ 5619 886
+ 18529 18530
+ 4789 5615
+ 1122 8814
+ 18532 18533
= 18534 1
+ 5635 18530
+ 64 18536
+ 5615 18533
+ 4789 18538
= 18539 13136
+ 5615 12369
+ 1122 14428
= 18541 18542
spec 15423 5619 15424
spec 18543 886 18544
refl 18537
law 18546
subst 18540 18536 18518 18545 18547
+ 18532 1
= 18549 17959
spec 13246 5635 13247
spec 18550 18530 18551
subst 18535 18537 18519 18548 18552
* 5 6569
* 270 6569
+ 18554 18555
* 17 17859
* 606 17859
+ 18557 18558
= 18559 1
+ 18529 18555
+ 18532 18558
= 18562 18549
= 18558 1
+ 1384 1256
+ 7838 6394
= 18566 1
+ 5619 1256
+ 1122 6394
= 18569 12369
spec 12967 112 12968
refl 18568
law 18572
subst 18570 1256 886 18571 18573
+ 1 6394
= 18566 18575
refl 18565
law 18577
subst 18576 1384 5619 12969 18578
subst 18567 18568 18530 18574 18579
* 606 8
+ 7838 1643
= 18581 18582
* 613 8
+ 8567 2363
= 18584 18585
all 18586
spec 74 270 1886
spec 18587 1 18588
spec 18583 112 18589
subst 18564 18565 18530 18580 18590
refl 18561
law 18592
subst 18563 18555 18530 18591 18593
+ 1 18558
= 18559 18595
= 18557 1
+ 59 5635
+ 69 5615
= 18599 15268
refl 18598
law 18601
subst 18600 59 64 14488 18602
spec 12509 1 12510
spec 72 112 18604
subst 18597 18598 18529 18603 18605
refl 18556
law 18607
subst 18596 18554 18529 18606 18608
subst 18560 18561 18531 18594 18609
* 18526 1
+ 70 1643
= 18611 18612
* 135 1
+ 355 59
= 18614 18615
all 18616
spec 80 5 1886
spec 18617 270 18618
spec 18613 6569 18619
subst 18528 18556 18531 18610 18620
subst 18528 18531 18519 18553 18621
* 18524 113
* 18526 6622
= 18624 18611
refl 18623
law 18626
subst 18625 113 6569 17937 18627
* 1 6622
= 18521 18629
spec 12601 5 12602
refl 18520
law 18632
subst 18630 569 18524 18631 18633
subst 18523 18623 18525 18628 18634
subst 18523 18525 18519 18622 18635
subst 18522 18520 18519 18636 18633
+ 5619 5635
+ 64 18638
+ 886 18639
+ 1122 5615
+ 4789 18641
+ 8814 18642
= 18643 1
+ 886 18638
+ 64 18645
+ 8814 18641
+ 4789 18647
= 18648 13136
= 18647 1
+ 886 5635
+ 5619 18651
+ 8814 5615
+ 1122 18653
= 18654 12369
+ 8814 1
+ 1 8814
= 18656 18657
spec 15 886 1886
spec 18658 5635 18659
refl 18652
law 18661
subst 18655 18651 18517 18660 18662
+ 8814 12369
+ 1122 18656
= 18664 18665
+ 8841 8
+ 8841 1
+ 5 18668
= 18667 18669
all 18670
spec 34 886 1886
spec 18671 5619 18672
spec 18666 5635 18673
subst 18650 18652 18518 18663 18674
refl 18646
law 18676
subst 18649 18645 18518 18675 18677
+ 8814 13136
+ 4789 18656
= 18679 18680
spec 18671 64 18672
spec 18681 18638 18682
subst 18644 18646 18519 18678 18683
* 569 1
+ 5635 18685
+ 886 18686
+ 8814 18507
= 18688 18656
= 18507 1
+ 64 5619
+ 5635 18691
+ 4789 1122
+ 5615 18693
= 18694 1
+ 5635 5619
+ 64 18696
+ 5615 1122
+ 4789 18698
= 18699 13136
spec 15269 5619 15270
refl 18697
law 18702
subst 18700 18696 18638 18701 18703
spec 17960 5619 17961
subst 18695 18697 18639 18704 18705
= 18507 14428
= 18506 1
* 18524 1
* 18526 5
= 18710 1
+ 59 1384
+ 69 7838
= 18713 1
+ 64 1384
+ 4789 7838
= 18716 13136
refl 18715
law 18718
subst 18717 1384 5619 12969 18719
= 18713 12973
refl 18712
law 18722
subst 18721 59 64 14488 18723
subst 18714 18715 18691 18720 18724
spec 18613 1 18619
subst 18711 18712 18691 18725 18726
= 18506 64
refl 18685
law 18729
subst 18728 569 18524 18631 18730
subst 18708 18709 18691 18727 18731
refl 18686
law 18733
subst 18707 18685 18691 18732 18734
subst 18690 18692 18639 18706 18735
refl 18687
law 18737
subst 18689 18686 18639 18736 18738
+ 1 18507
= 18508 18740
+ 1256 18686
refl 18742
law 18743
subst 18741 1256 886 18571 18744
subst 18516 18687 18640 18739 18745
subst 18516 18640 18519 18684 18746
subst 18516 18519 18520 18637 18747
subst 18510 113 17 18515 18748
subst 18500 569 127 18505 18749
mp 18496 18497 18750
intro 18751
mp 18493 1886 18752
intro 18753
gen 18754
mp 116 1886 18755
intro 18756
dne 18757
mp 18489 1886 18758
intro 18759
gen 18760
mp 131 1886 18761
intro 18762
dne 18763
intro 18764
intro 18765
gen 18766
gen 18767
gen 18768
gen 18769
mp 158 18485 18770
intro 18771
+ 6532 1
= 18773 133
imp 18774 89
all 18775
imp 18776 89
+ 1259 1
= 18778 6532
imp 18779 89
all 18780
imp 18781 89
+ 6532 8
= 18783 133
spec 18780 8 1886
+ 1259 18
= 18786 6569
+ 12287 1
= 18786 18788
= 18786 1
+ 5 6595
+ 1 18791
+ 569 113
+ 12287 6622
= 1 18794
= 18794 1
+ 18524 6569
+ 18526 17859
= 18798 1
+ 1 6595
+ 5 18800
spec 32 6595 12756
+ 270 6569
+ 5 18803
+ 606 17859
+ 17 18805
= 18806 25
= 18805 1
+ 1 6532
+ 5 1259
= 18810 8
spec 12601 112 12602
refl 18809
law 18813
subst 18811 6532 6595 18812 18814
+ 613 8
+ 5 2293
= 18816 18817
all 18818
spec 34 270 1886
spec 18819 1 18820
spec 6560 112 18821
subst 18808 18809 18800 18815 18822
refl 18804
law 18824
subst 18807 18803 18800 18823 18825
+ 18526 1
+ 17 1592
= 18827 18828
spec 12399 270 12400
spec 18829 6569 18830
subst 18799 18804 18801 18826 18831
subst 18799 18801 18792 18802 18832
+ 18524 113
+ 18526 6622
= 18835 18827
refl 18834
law 18837
subst 18836 113 6569 17937 18838
+ 1 6622
= 18794 18840
refl 18793
law 18842
subst 18841 569 18524 18631 18843
subst 18796 18834 18797 18839 18844
subst 18796 18797 18792 18833 18845
subst 18795 18793 18792 18846 18843
+ 6595 13
+ 127 606
+ 18849 12450
= 18850 1
+ 1 18524
+ 112 18852
+ 5 18526
+ 127 18854
= 18855 1
+ 112 18524
+ 1 18857
+ 127 18526
+ 5 18859
= 18860 8
+ 127 25
= 18862 18437
spec 12898 5 12899
spec 18863 270 18864
refl 18858
law 18866
subst 18861 18857 18791 18865 18867
spec 6605 18524 12906
subst 18856 18858 18792 18868 18869
+ 270 13
+ 112 18871
+ 606 12450
+ 127 18873
= 18874 128
= 18873 1
+ 1 569
+ 5 12287
= 18878 8
refl 18877
law 18880
subst 18879 569 18524 18631 18881
spec 6560 5 18821
subst 18876 18877 18852 18882 18883
refl 18872
law 18885
subst 18875 18871 18852 18884 18886
+ 18849 1
+ 127 1592
= 18888 18889
+ 569 1
= 18891 12895
all 18892
spec 23 112 1886
spec 18893 270 18894
spec 18890 13 18895
subst 18851 18872 18853 18887 18896
subst 18851 18853 18792 18870 18897
+ 6595 8
+ 18849 18
= 18900 18888
refl 18899
law 18902
subst 18901 8 13 12698 18903
+ 1 18
= 18786 18905
refl 18783
law 18907
subst 18906 6532 6595 18812 18908
subst 18790 18899 18848 18904 18909
subst 18790 18848 18792 18898 18910
subst 18790 18792 18793 18847 18911
subst 18789 113 17 18515 18912
subst 18787 569 127 18505 18913
mp 18784 18785 18914
intro 18915
mp 18782 1886 18916
intro 18917
gen 18918
mp 116 1886 18919
intro 18920
dne 18921
mp 18777 1886 18922
intro 18923
gen 18924
mp 131 1886 18925
intro 18926
dne 18927
intro 18928
intro 18929
gen 18930
gen 18931
gen 18932
gen 18933
mp 145 18772 18934
intro 18935
= 6603 17
spec 3869 8 1886
+ 270 18
= 18939 1
= 18939 13
= 1 9918
subst 18942 6622 112 1886 10040
subst 1756 112 6622 18943 8602
+ 1 17859
+ 9918 5
= 1 18946
= 18946 1
+ 10224 5
= 18949 1
+ 5 11294
spec 32 127 12756
+ 17 569
= 18953 25
spec 6549 1 6550
refl 6604
law 18956
subst 18954 128 11294 18955 18957
+ 10224 1
+ 17 1445
= 18959 18960
spec 12399 127 12400
spec 18961 1 18962
subst 18950 6604 18951 18958 18963
subst 18950 18951 18945 18952 18964
= 18946 13
spec 6549 5 6550
refl 6623
law 18968
subst 18966 6622 17859 18967 18969
subst 18948 18459 18945 18965 18970
subst 18947 6623 18945 18971 18969
+ 127 13
+ 270 12450
= 18974 1
+ 5 9918
= 18976 8
refl 18840
law 18978
subst 18977 6622 17859 18967 18979
spec 6561 1 6562
spec 12897 5 18981
subst 18975 18840 18945 18980 18982
= 18939 1445
refl 6603
law 18985
subst 18984 8 13 12698 18986
subst 18940 18973 18945 18983 18987
subst 18940 18945 6623 18972 18988
subst 18941 6622 112 18944 18989
subst 18940 113 17 18515 18990
mp 18937 18938 18991
intro 18992
mp 3871 1886 18993
intro 18994
gen 18995
mp 116 1886 18996
intro 18997
dne 18998
mp 1430 1886 18999
intro 19000
gen 19001
mp 116 1886 19002
intro 19003
dne 19004
intro 19005
intro 19006
gen 19007
gen 19008
gen 19009
mp 126 18936 19010
intro 19011
= 8240 1
spec 106 0 1886
= 6295 1
subst 19015 5 1 1886 15005
mp 19013 19014 19016
intro 19017
intro 19018
gen 19019
gen 19020
mp 111 19012 19021
intro 19022
= 8232 193
spec 100 51 1886
= 1 6
subst 19026 193 313 8261 18252
subst 8237 313 193 19027 8234
mp 19024 19025 19028
intro 19029
gen 19030
mp 103 19023 19031
intro 19032
spec 95 1 1886
spec 3 1 1886
mp 3 19034 19035
intro 19036
gen 19037
mp 98 19033 19038
intro 19039
= 8238 1
spec 90 0 1886
mp 19041 19042 8244
intro 19043
gen 19044
mp 93 19040 19045
intro 19046
* 69 193
* 17 221
= 19048 19049
imp 84 19050
all 19051
* 59 0
* 1 0
* 5 19054
= 19053 19055
ind 84
* 69 0
= 19058 1
* 5 0
* 17 0
= 19061 70
= 1 19060
mul0 1
law 19064
refl 19054
law 19066
subst 19063 19054 0 19065 19067
refl 19060
law 19069
subst 19062 0 19054 19068 19070
= 1 19061
mul0 5
law 19073
subst 19072 19060 0 19074 19070
subst 8339 19060 19055 19071 19075
mul0 59
law 19077
subst 19059 0 19055 19076 19078
mp 19056 19057 19079
* 447 6
= 19081 1
+ 82 69
* 447 5
+ 19084 447
= 19085 1
+ 83 69
+ 15664 447
= 19088 1
+ 59 5
* 17 19090
+ 69 17
* 112 19092
= 19093 355
= 1 17833
mulS 5 1
law 19096
refl 221
law 19098
subst 19095 221 19090 19097 19099
refl 19091
law 19101
subst 19094 19090 221 19100 19102
= 1 19093
+ 69 1
* 112 19105
+ 15664 355
= 19106 19107
spec 13312 59 13313
spec 19108 5 19109
subst 19104 19091 19087 19110 19102
subst 19089 19091 19049 19103 19111
= 19085 14787
refl 19083
law 19114
subst 19113 82 83 1886 19115
subst 19086 19087 19049 19112 19116
mulS 69 1
law 19118
subst 19082 19083 19049 19117 19119
intro 19120
gen 19121
mp 19052 19080 19122
gen 19123
gen 19124
mp 87 19047 19125
intro 19126
+ 112 17
* 19128 5
= 19129 1
* 1 18
* 5 19128
= 19132 1
+ 1479 64
+ 5635 4789
= 19135 1
+ 70 64
+ 148 4789
+ 148 1
= 19138 19139
spec 66 1 1886
spec 65 5 19141
refl 19137
law 19143
subst 19140 64 59 19142 19144
= 19135 17913
spec 65 17 19141
refl 19134
law 19148
subst 19146 1479 70 19147 19149
subst 19136 19137 77 19145 19150
* 5 113
+ 5635 59
= 19152 19153
spec 73 17 12545
spec 19154 5 19155
subst 19133 19134 77 19151 19156
* 19128 1
* 1 19128
= 19158 19159
spec 66 18 1886
spec 19160 1 19161
subst 19130 19131 77 19157 19162
gen 19163
gen 19164
gen 19165
mp 81 19127 19166
intro 19167
* 17 18038
+ 69 220
= 19169 19170
imp 72 19171
all 19172
* 5 8238
+ 59 19060
= 19174 19175
ind 72
* 17 8240
= 19178 1
= 69 1
+ 59 0
+ 69 0
= 19182 19105
refl 19181
law 19184
subst 19183 0 19060 19075 19185
= 1 19182
add0 59
law 19188
subst 19187 19181 59 19189 19185
subst 19180 19181 19175 19186 19190
= 19178 70
refl 19174
law 19193
subst 19192 8238 1 8244 19194
subst 19179 59 19175 19191 19195
mp 19176 19177 19196
* 112 18053
= 19198 1
* 17 9
* 112 18051
= 19201 1
+ 68 17
* 112 18
+ 19204 112
= 19205 1
+ 71 17
+ 447 148
+ 19208 112
= 19209 1
+ 70 17
+ 69 19211
+ 148 112
+ 447 19213
+ 447 1
= 19214 19215
mulS 17 1
law 19217
subst 17754 220 19211 19218 17756
refl 19212
law 19220
subst 19216 19211 220 19219 19221
+ 19208 1
+ 447 19139
= 19223 19224
+ 5613 5
+ 19226 1
+ 5613 8
= 19227 19228
all 19229
spec 23 69 1886
spec 19230 70 19231
spec 19225 17 19232
subst 19210 19212 19170 19222 19233
= 19205 6569
refl 19203
law 19236
subst 19235 68 71 1886 19237
subst 19206 19207 19170 19234 19238
mulS 17 8
law 19240
subst 19202 19203 19170 19239 19241
= 19198 355
refl 19169
law 19244
subst 19243 18038 9 18056 19245
subst 19199 19200 19170 19242 19246
intro 19247
gen 19248
mp 19173 19197 19249
gen 19250
gen 19251
mp 75 19168 19252
intro 19253
= 221 16527
imp 65 19255
all 19256
= 19054 48
ind 65
= 19060 1
* 0 5
= 1 19261
spec 49 1 1886
refl 48
law 19264
subst 19262 48 0 19263 19265
subst 19260 0 48 19266 19065
mp 19258 19259 19267
= 17833 1
= 19092 1
+ 64 5
* 6 17
= 1 19272
spec 62 1 1886
spec 61 5 19274
refl 16527
law 19276
subst 19273 16527 19271 19275 19277
= 19092 42
refl 19090
law 19280
subst 19279 59 64 1886 19281
subst 19270 19271 16527 19278 19282
subst 19269 19090 16527 19283 19097
intro 19284
gen 19285
mp 19257 19268 19286
gen 19287
mp 67 19254 19288
intro 19289
* 6 193
+ 221 193
= 19291 19292
imp 61 19293
all 19294
+ 19054 0
= 16646 19296
ind 61
= 16650 1
+ 19060 0
= 1 19300
add0 19054
law 19302
refl 19296
law 19304
subst 19301 19296 19054 19303 19305
subst 8339 19054 19296 19306 19068
subst 19299 0 19296 19307 16654
mp 19297 19298 19308
* 168 6
= 19310 1
+ 15233 168
= 19312 1
+ 60 6
+ 69 5
+ 19315 168
= 19316 1
+ 60 5
s 19318
+ 19315 17
s 19320
= 19321 1
+ 19090 1
s 19323
+ 19092 5
s 19325
= 19326 1
+ 19090 193
+ 19092 6
= 19329 18277
refl 19328
law 19331
subst 19330 19090 221 19100 19332
= 1 19329
addS 19090 1
law 19335
subst 19334 19328 19324 19336 19332
subst 19327 19328 19292 19333 19337
= 19321 193
+ 19315 1
+ 19105 5
= 19340 19341
+ 539 1
+ 19215 5
= 19343 19344
all 19345
spec 29 59 1886
spec 19346 1 19347
spec 19342 5 19348
refl 19319
law 19350
subst 19339 19318 19323 19349 19351
subst 19322 19324 19292 19338 19352
addS 60 5
law 19354
subst 19317 19319 19292 19353 19355
= 19312 18281
subst 19357 58 60 1886 16774
subst 19313 19314 19292 19356 19358
mulS 6 1
law 19360
subst 19311 16772 19292 19359 19361
intro 19362
gen 19363
mp 19295 19309 19364
gen 19365
mp 63 19290 19366
intro 19367
* 51 193
= 19369 193
imp 56 19370
all 19371
* 51 0
= 19373 0
ind 56
mul0 51
law 19376
mp 19374 19375 19377
* 51 6
= 19379 1
+ 55 51
+ 236 51
= 19382 1
+ 55 0
s 19384
+ 236 0
s 19386
= 19387 1
subst 8254 55 1 1886 8256
= 19387 193
add0 55
law 19391
refl 19385
law 19393
subst 19390 19384 55 19392 19394
subst 19388 8222 193 19389 19395
addS 55 0
law 19397
subst 19383 19385 193 19396 19398
mulS 51 1
law 19400
subst 19380 19381 193 19399 19401
intro 19402
gen 19403
mp 19372 19378 19404
mp 57 19368 19405
intro 19406
= 12492 1
+ 19054 1
+ 19060 5
= 19410 1
= 19410 13
refl 19409
law 19413
subst 19412 19054 0 19065 19414
subst 19411 2 1 19035 19415
mulS 1 0
law 19417
subst 19408 19409 1 19416 19418
gen 19419
mp 54 19407 19420
intro 19421
* 0 193
= 19423 0
imp 49 19424
all 19425
* 0 0
= 19427 0
ind 49
mul0 0
law 19430
mp 19428 19429 19431
* 0 6
= 19433 1
+ 48 0
+ 19261 0
= 19436 1
add0 48
law 19438
subst 19437 48 0 1886 19439
mulS 0 1
law 19441
subst 19434 19435 0 19440 19442
intro 19443
gen 19444
mp 19426 19432 19445
mp 50 19422 19446
intro 19447
= 113 25
imp 19449 3395
= 128 8
imp 19451 2416
all 19452
spec 40 17 1886
spec 19453 5 19454
spec 19450 1 19455
= 135 1
= 18334 1
spec 14 5 8233
subst 19458 13 8 19459 1886
subst 19457 42 8 19460 18370
mp 36 19456 19461
intro 19462
gen 19463
gen 19464
gen 19465
mp 47 19448 19466
intro 19467
+ 17 193
= 19469 18038
imp 19470 37
imp 38 19471
all 19472
= 8240 8238
imp 19474 104
ind 38
subst 19015 8238 1 8244 1886
subst 6953 8240 1 19477 18293
intro 19478
mp 19475 19476 19479
= 18329 9
inj 25 8
law 19482
+ 112 6
= 19484 1
subst 19485 18038 9 18056 1886
= 1 19484
addS 17 1
law 19488
refl 19469
law 19490
subst 19487 19469 18329 19489 19491
subst 18332 19469 9 19486 19492
mp 19481 19483 19493
mp 36 1886 19494
intro 19495
intro 19496
gen 19497
mp 19473 19480 19498
gen 19499
gen 19500
mp 41 19468 19501
intro 19502
+ 112 18
= 19504 1
+ 19128 5
= 19506 1
+ 12450 1
+ 17 112
+ 19509 1
= 19510 13163
spec 12399 17 12400
spec 19511 1 19512
= 19506 13
spec 6570 5 6571
refl 19
law 19516
subst 19514 18 12450 19515 19517
subst 19507 19508 31 19513 19518
= 1 19506
+ 19128 1
= 19521 13162
spec 6625 5 6626
spec 19522 1 19523
subst 19520 19 20 19524 19517
subst 19505 19 31 19519 19525
gen 19526
gen 19527
gen 19528
mp 35 19503 19529
intro 19530
+ 17 13
+ 135 17
= 1 19533
spec 6625 1 6626
spec 12398 5 19535
refl 26
law 19537
subst 19534 26 19532 19536 19538
= 19504 113
refl 20
law 19541
subst 19540 8 13 12698 19542
subst 19505 19532 26 19539 19543
subst 19507 20 26 19544 19524
gen 19545
gen 19546
gen 19547
mp 30 19531 19548
intro 19549
+ 18 193
+ 17 18038
= 19551 19552
imp 21 19553
all 19554
+ 8 0
+ 5 8238
= 19556 19557
ind 21
+ 18 0
= 19560 1
= 18 25
= 1 8240
refl 8238
law 19564
subst 19563 8238 1 8244 19565
refl 8
law 19567
subst 19562 1 8238 19566 19568
add0 8
law 19570
subst 19561 8 19557 19569 19571
mp 19558 19559 19572
+ 19128 6
= 19574 1
s 19
s 19506
= 19577 1
s 20
s 19504
= 19580 1
+ 17 9
+ 112 18051
= 19583 113
refl 19582
law 19585
subst 19584 9 18038 18059 19586
= 1 19583
addS 17 8
law 19589
subst 19588 19582 19579 19590 19586
subst 19581 19582 19552 19587 19591
= 19577 193
refl 19576
law 19594
subst 19593 19 20 1886 19595
subst 19578 19579 19552 19592 19596
addS 18 1
law 19598
subst 19575 19576 19552 19597 19599
intro 19600
gen 19601
mp 19555 19573 19602
gen 19603
gen 19604
mp 24 19550 19605
intro 19606
= 18038 14976
imp 14 19608
all 19609
= 8238 2
ind 14
+ 0 5
= 1 19613
refl 2
law 19615
subst 19614 2 1 19035 19616
subst 19013 1 2 19617 8244
mp 19611 19612 19618
s 13
= 1 14979
spec 11 1 1886
spec 10 5 19622
subst 19621 14976 19620 19623 15026
= 18051 193
refl 9
law 19626
subst 19625 8 13 1886 19627
subst 18052 19620 14976 19624 19628
subst 18289 9 14976 19629 18056
intro 19630
gen 19631
mp 19610 19619 19632
gen 19633
mp 16 19607 19634
intro 19635
+ 6 193
s 18038
= 19637 19638
imp 10 19639
all 19640
+ 193 0
= 19642 8239
ind 10
+ 6 0
= 19645 1
subst 18233 1 8238 19566 18252
add0 193
law 19648
subst 19646 193 8239 19647 19649
mp 19643 19644 19650
+ 168 6
= 19652 1
s 7
s 14982
= 19655 1
s 9
s 18051
= 19658 193
refl 19657
law 19660
subst 19659 9 18038 18059 19661
= 19655 193
refl 19654
law 19664
subst 19663 7 9 1886 19665
subst 19656 19657 19638 19662 19666
addS 6 1
law 19668
subst 19653 19654 19638 19667 19669
intro 19670
gen 19671
mp 19641 19651 19672
gen 19673
mp 12 19636 19674
intro 19675
+ 0 193
= 19677 193
imp 3 19678
all 19679
+ 0 0
= 19681 0
ind 3
add0 0
law 19684
mp 19682 19683 19685
+ 0 6
= 19687 1
s 2
s 19613
= 19690 193
refl 19689
law 19692
subst 19691 2 1 1886 19693
addS 0 1
law 19695
subst 19688 19689 193 19694 19696
intro 19697
gen 19698
mp 19680 19686 19699
mp 4 19676 19700"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 11
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 11 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n0) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (n2 = 0))) → (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → False) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False) → False) → (n0 = 0)))) → (((((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → False) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False) → False) → (n0 = 0))) → (∀ n2 : Nat, ((((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 * n3) = n0) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (n2 = 0)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → (∃ n3 : Nat, (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n0))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (((n0 = 0) → False) → ((∃ n4 : Nat, ((n1 * n4) = n3)) → False)))))))) ∧ ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → False) → (n2 = 0))) → (n2 = 0))) → (((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → False) → False) → ((((∃ n2 : Nat, ((n1 * n2) = n0)) → False) → False) → (n0 = 0)))) ∧ ((((((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → False) → False) → ((((∃ n2 : Nat, ((n1 * n2) = n0)) → False) → False) → (n0 = 0))) → (∀ n2 : Nat, (((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → (∃ n3 : Nat, (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((n4 * n3) = n0))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (((n0 = 0) → False) → ((∃ n4 : Nat, ((n1 * n4) = n3)) → False)))))))) ∧ ((((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → False) → (n2 = 0))) → (n2 = 0))))))) :=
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
