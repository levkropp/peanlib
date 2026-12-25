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
  peanis_table% "v n1
z
= 0 1
bot
imp 2 3
s 1
s 5
v n0
+ 6 7
= 8 0
imp 9 3
all 10
imp 11 3
v n4
s 13
+ 14 7
v n3
= 15 16
imp 17 3
all 18
imp 19 3
imp 20 2
+ 16 7
= 22 13
imp 23 3
all 24
imp 25 3
v n6
+ 27 16
v n7
= 28 29
* 5 0
s 31
= 8 32
imp 33 3
all 34
imp 35 3
v n2
* 7 32
+ 38 5
= 37 39
imp 40 3
all 41
imp 42 3
imp 43 3
imp 36 44
imp 45 3
s 37
+ 47 7
v n12
= 48 49
imp 50 3
all 51
imp 52 3
s 0
+ 54 7
* 47 16
s 56
= 55 57
imp 58 3
all 59
imp 60 3
* 7 57
+ 62 0
= 13 63
imp 64 3
all 65
imp 66 3
imp 67 3
imp 61 68
imp 69 3
* 47 0
s 71
+ 72 7
s 47
* 74 16
s 75
= 73 76
imp 77 3
all 78
imp 79 3
* 7 76
+ 81 71
= 13 82
imp 83 3
all 84
imp 85 3
imp 86 3
imp 80 87
imp 88 3
imp 70 89
imp 53 90
all 91
all 92
v n5
s 94
+ 95 7
v n10
s 97
* 98 0
s 99
= 96 100
imp 101 3
all 102
imp 103 3
* 7 100
+ 105 94
= 37 106
imp 107 3
all 108
imp 109 3
imp 110 3
imp 104 111
imp 112 3
imp 113 3
imp 93 114
imp 115 3
imp 116 3
imp 46 117
imp 118 3
imp 119 3
all 120
imp 121 3
imp 122 3
all 123
imp 124 3
v n11
= 48 126
imp 127 3
all 128
imp 129 3
imp 130 90
all 131
all 132
v n9
s 134
* 135 0
s 136
= 15 137
imp 138 3
all 139
imp 140 3
* 7 137
+ 142 13
= 37 143
imp 144 3
all 145
imp 146 3
imp 147 3
imp 141 148
imp 149 3
imp 150 3
imp 133 151
imp 152 3
imp 153 3
imp 46 154
imp 155 3
imp 156 3
all 157
imp 158 3
imp 159 3
all 160
imp 161 3
v n8
= 48 163
imp 164 3
all 165
imp 166 3
imp 167 90
all 168
all 169
s 16
+ 171 7
s 27
* 173 0
s 174
= 172 175
imp 176 3
all 177
imp 178 3
* 7 175
+ 180 16
= 37 181
imp 182 3
all 183
imp 184 3
imp 185 3
imp 179 186
imp 187 3
imp 188 3
imp 170 189
imp 190 3
imp 191 3
imp 46 192
imp 193 3
imp 194 3
all 195
imp 196 3
imp 197 3
all 198
imp 199 3
* 0 7
* 201 94
= 202 37
imp 203 3
imp 200 204
imp 205 3
imp 206 3
imp 162 207
imp 208 3
imp 209 3
imp 125 210
imp 211 3
imp 212 3
imp 30 213
imp 214 3
imp 215 3
all 216
imp 217 3
imp 218 3
all 219
imp 220 3
imp 221 3
all 222
imp 223 3
imp 224 3
all 225
imp 226 3
imp 26 227
imp 228 3
imp 21 229
imp 230 3
= 48 29
imp 232 3
all 233
imp 234 3
* 0 163
s 236
+ 237 7
= 238 76
imp 239 3
all 240
imp 241 3
+ 81 236
= 13 243
imp 244 3
all 245
imp 246 3
imp 247 3
imp 242 248
imp 249 3
imp 70 250
imp 235 251
all 252
all 253
* 95 0
s 255
= 172 256
imp 257 3
all 258
imp 259 3
* 7 256
+ 261 16
= 37 262
imp 263 3
all 264
imp 265 3
imp 266 3
imp 260 267
imp 268 3
imp 269 3
imp 254 270
imp 271 3
imp 272 3
imp 46 273
imp 274 3
imp 275 3
all 276
imp 277 3
imp 278 3
all 279
imp 280 3
= 48 0
imp 282 3
all 283
imp 284 3
imp 281 285
imp 231 286
all 287
all 288
imp 12 289
imp 4 290
all 291
all 292"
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
s 112
+ 231 1
= 232 17
imp 233 89
all 234
imp 235 89
imp 236 191
= 25 112
imp 238 89
all 239
imp 240 89
v n5
+ 242 112
v n6
= 243 244
s 51
+ 246 1
* 51 5
s 248
= 247 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 51
= 17 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
v n11
= 169 263
imp 264 89
all 265
imp 266 89
* 168 112
s 268
= 7 269
imp 270 89
all 271
imp 272 89
* 1 269
+ 274 5
= 127 275
imp 276 89
all 277
imp 278 89
imp 279 89
imp 273 280
imp 281 89
* 168 5
s 283
+ 284 1
s 168
* 286 112
s 287
= 285 288
imp 289 89
all 290
imp 291 89
* 1 288
+ 293 283
= 127 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 282 301
imp 267 302
all 303
all 304
s 242
+ 306 1
v n9
s 308
* 309 5
s 310
= 307 311
imp 312 89
all 313
imp 314 89
* 1 311
+ 316 242
= 17 317
imp 318 89
all 319
imp 320 89
imp 321 89
imp 315 322
imp 323 89
imp 324 89
imp 305 325
imp 326 89
imp 327 89
imp 262 328
imp 329 89
imp 330 89
all 331
imp 332 89
imp 333 89
all 334
imp 335 89
v n10
= 169 337
imp 338 89
all 339
imp 340 89
imp 341 302
all 342
all 343
s 127
+ 345 1
v n8
s 347
* 348 5
s 349
= 346 350
imp 351 89
all 352
imp 353 89
* 1 350
+ 355 127
= 17 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 354 361
imp 362 89
imp 363 89
imp 344 364
imp 365 89
imp 366 89
imp 262 367
imp 368 89
imp 369 89
all 370
imp 371 89
imp 372 89
all 373
imp 374 89
= 169 347
imp 376 89
all 377
imp 378 89
imp 379 302
all 380
all 381
s 244
* 383 5
s 384
= 232 385
imp 386 89
all 387
imp 388 89
* 1 385
+ 390 112
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 389 396
imp 397 89
imp 398 89
imp 382 399
imp 400 89
imp 401 89
imp 262 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
* 59 127
= 411 17
imp 412 89
imp 410 413
imp 414 89
imp 415 89
imp 375 416
imp 417 89
imp 418 89
imp 336 419
imp 420 89
imp 421 89
imp 245 422
imp 423 89
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
imp 430 89
all 431
imp 432 89
imp 433 89
all 434
imp 435 89
imp 241 436
imp 437 89
imp 237 438
imp 439 89
imp 440 191
imp 236 441
all 442
all 443
all 444
= 7 17
imp 446 89
all 447
imp 448 89
imp 200 449
all 450
all 451
= 346 306
imp 453 89
all 454
imp 455 89
* 345 5
+ 457 112
= 458 242
* 345 1
+ 460 17
= 461 242
imp 462 204
imp 459 463
imp 456 464
all 465
all 466
all 467
all 468
all 469
all 470
= 169 231
imp 472 89
all 473
imp 474 89
* 231 1
+ 476 17
= 477 127
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
= 7 231
imp 485 89
all 486
imp 487 89
+ 476 5
= 489 127
imp 490 89
all 491
imp 492 89
imp 493 89
imp 488 494
imp 495 89
imp 496 104
imp 484 497
all 498
all 499
all 500
all 501
* 269 1
+ 503 5
= 504 127
imp 505 89
all 506
imp 507 89
imp 508 89
imp 273 509
imp 510 89
imp 282 511
all 512
all 513
all 514
all 515
* 231 127
s 517
= 169 518
imp 519 89
all 520
imp 521 89
* 1 518
+ 523 17
= 242 524
imp 525 89
all 526
imp 527 89
imp 528 89
imp 522 529
imp 530 89
= 7 518
imp 532 89
all 533
imp 534 89
+ 523 5
= 242 536
imp 537 89
all 538
imp 539 89
imp 540 89
imp 535 541
imp 542 89
imp 543 104
imp 531 544
all 545
all 546
all 547
all 548
all 549
= 169 0
imp 551 89
all 552
imp 553 89
* 5 244
s 555
+ 556 1
= 557 288
imp 558 89
all 559
imp 560 89
+ 293 555
= 127 562
imp 563 89
all 564
imp 565 89
imp 566 89
imp 561 567
imp 568 89
imp 282 569
imp 554 570
all 571
all 572
= 232 249
imp 574 89
all 575
imp 576 89
+ 254 112
= 17 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 577 583
imp 584 89
imp 585 89
imp 573 586
imp 587 89
imp 588 89
imp 262 589
imp 590 89
imp 591 89
all 592
imp 593 89
imp 594 89
all 595
imp 596 89
= 1 51
imp 597 598
all 599
all 600
+ 51 1
= 602 6
imp 603 89
all 604
imp 605 89
all 606
= 489 17
imp 608 89
all 609
imp 610 89
imp 611 89
imp 488 612
imp 613 89
imp 614 89
all 615
imp 616 89
all 617
all 618
imp 511 282
all 620
all 621
all 622
all 623
imp 282 89
all 625
imp 626 89
all 627
all 628
all 629
= 169 383
imp 631 89
all 632
imp 633 89
v n7
* 5 635
s 636
+ 637 1
= 638 288
imp 639 89
all 640
imp 641 89
+ 293 636
= 127 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 642 648
imp 649 89
imp 282 650
imp 634 651
all 652
all 653
s 345
* 655 5
s 656
= 232 657
imp 658 89
all 659
imp 660 89
* 1 657
+ 662 112
= 17 663
imp 664 89
all 665
imp 666 89
imp 667 89
imp 661 668
imp 669 89
imp 670 89
imp 654 671
imp 672 89
imp 673 89
imp 262 674
imp 675 89
imp 676 89
all 677
imp 678 89
imp 679 89
all 680
imp 681 89
= 169 635
imp 683 89
all 684
imp 685 89
* 5 347
s 687
+ 688 1
= 689 288
imp 690 89
all 691
imp 692 89
+ 293 687
= 127 694
imp 695 89
all 696
imp 697 89
imp 698 89
imp 693 699
imp 700 89
imp 282 701
imp 686 702
all 703
all 704
* 306 5
s 706
= 232 707
imp 708 89
all 709
imp 710 89
* 1 707
+ 712 112
= 17 713
imp 714 89
all 715
imp 716 89
imp 717 89
imp 711 718
imp 719 89
imp 720 89
imp 705 721
imp 722 89
imp 723 89
imp 262 724
imp 725 89
imp 726 89
all 727
imp 728 89
imp 729 89
all 730
imp 731 89
* 1 112
= 5 733
imp 734 89
imp 732 735
imp 736 89
imp 737 89
all 738
imp 739 89
imp 682 740
all 741
all 742
all 743
= 602 17
imp 745 89
all 746
imp 747 89
= 602 5
imp 749 89
all 750
imp 751 89
= 602 69
imp 753 89
all 754
imp 755 89
imp 752 756
imp 748 757
all 758
all 759
= 169 244
imp 761 89
all 762
imp 763 89
imp 764 651
all 765
all 766
s 457
= 232 768
imp 769 89
all 770
imp 771 89
* 1 768
+ 773 112
= 17 774
imp 775 89
all 776
imp 777 89
imp 778 89
imp 772 779
imp 780 89
imp 781 89
imp 767 782
imp 783 89
imp 784 89
imp 262 785
imp 786 89
imp 787 89
all 788
imp 789 89
imp 790 89
all 791
imp 792 89
imp 793 752
all 794
all 795
imp 752 796
all 797
imp 554 302
all 799
all 800
imp 262 89
imp 801 802
imp 803 89
imp 804 89
imp 262 805
imp 806 89
imp 807 89
all 808
imp 809 89
imp 810 89
all 811
imp 812 89
* 112 1
= 814 17
imp 815 89
all 816
imp 817 89
= 814 69
imp 819 89
all 820
imp 821 89
imp 818 822
all 823
all 824
all 825
imp 173 108
all 827
all 828
= 25 69
imp 830 89
all 831
imp 832 89
imp 752 833
all 834
all 835
= 8 112
imp 837 89
all 838
imp 839 89
= 59 17
imp 841 89
all 842
imp 843 89
imp 840 844
imp 752 845
all 846
imp 121 89
imp 847 848
imp 849 89
imp 850 89
imp 752 851
imp 852 89
imp 853 89
all 854
imp 855 89
all 856
all 857
imp 752 197
all 859
* 5 5
* 5 861
s 862
= 58 863
imp 864 89
all 865
imp 866 89
imp 752 867
all 868
* 112 17
* 870 59
* 148 70
= 871 872
all 873
all 874
all 875
all 876
= 602 127
imp 878 89
all 879
imp 880 89
= 8 127
imp 882 89
all 883
imp 884 89
= 59 242
imp 886 89
all 887
imp 888 89
imp 885 889
imp 752 890
all 891
* 168 242
s 893
* 894 5
* 231 242
s 896
* 897 1
s 898
= 895 899
imp 900 89
all 901
imp 902 89
imp 903 89
all 904
imp 905 89
imp 449 906
imp 241 907
imp 892 908
imp 881 909
all 910
all 911
all 912
all 913
s 70
* 5 915
+ 916 1
* 17 917
s 918
s 69
* 920 915
= 919 921
all 922
all 923
all 924
= 59 112
imp 926 89
all 927
imp 928 89
imp 204 929
imp 752 930
all 931
= 7 112
imp 933 89
all 934
imp 935 89
* 6 127
s 937
* 938 1
* 518 17
s 940
= 939 941
imp 942 89
all 943
imp 944 89
imp 936 945
all 946
imp 947 89
all 948
imp 949 89
imp 932 950
imp 748 951
all 952
all 953
s 476
+ 870 5
* 955 956
+ 17 957
* 1 956
+ 959 17
* 960 231
+ 961 5
= 958 962
all 963
all 964
all 965
all 966
* 518 1
= 968 5
imp 969 89
all 970
imp 971 89
+ 242 5
= 973 524
imp 974 89
all 975
imp 976 89
imp 977 89
imp 522 978
imp 979 89
imp 972 980
imp 531 981
all 982
all 983
all 984
all 985
all 986
= 602 112
imp 988 89
all 989
imp 990 89
= 59 127
imp 992 89
all 993
imp 994 89
imp 840 995
imp 752 996
all 997
= 5 524
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 522 1003
imp 1004 89
= 169 242
imp 1006 89
all 1007
imp 1008 89
* 168 244
s 1010
= 7 1011
imp 1012 89
all 1013
imp 1014 89
* 1 1011
+ 1016 5
= 635 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1015 1022
imp 1023 89
= 112 1017
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
imp 1015 1029
imp 1030 89
imp 1024 1031
imp 1009 1032
all 1033
all 1034
imp 1035 89
imp 1005 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 840 1041
imp 998 1042
imp 991 1043
all 1044
all 1045
all 1046
all 1047
imp 282 885
all 1049
all 1050
all 1051
all 1052
= 128 5
imp 1054 89
all 1055
imp 1056 89
* 168 127
s 1058
= 7 1059
imp 1060 89
all 1061
imp 1062 89
* 1 1059
+ 1064 5
= 112 1065
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
imp 1063 1070
imp 1071 89
imp 1024 1072
imp 1009 1073
all 1074
all 1075
imp 1076 89
all 1077
imp 1078 89
imp 1057 1079
imp 847 1080
imp 752 1081
all 1082
all 1083
all 1084
all 1085
* 168 635
s 1087
= 7 1088
imp 1089 89
all 1090
imp 1091 89
* 1 1088
+ 1093 5
= 347 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1092 1099
imp 1100 89
imp 1101 282
imp 764 1102
all 1103
all 1104
imp 1105 89
imp 781 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
all 1114
all 1115
all 1116
all 1117
* 168 347
s 1119
= 7 1120
imp 1121 89
all 1122
imp 1123 89
* 1 1120
+ 1125 5
= 308 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
imp 1124 1131
imp 1132 89
imp 1133 1024
imp 1009 1134
all 1135
all 1136
= 169 112
imp 1138 89
all 1139
imp 1140 89
= 242 1065
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
imp 1063 1146
imp 1147 89
imp 1148 1024
imp 1141 1149
imp 1137 1150
all 1151
all 1152
all 1153
all 1154
all 1155
all 1156
all 1157
imp 764 302
all 1159
all 1160
imp 1161 782
imp 1162 89
imp 1163 89
imp 262 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 634 302
all 1173
all 1174
* 345 112
s 1176
+ 1177 1
= 1178 657
imp 1179 89
all 1180
imp 1181 89
+ 662 1176
= 17 1183
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
imp 1182 1188
imp 1189 89
imp 1190 89
imp 1175 1191
imp 1192 89
imp 1193 89
imp 262 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1172 1202
all 1203
all 1204
imp 1172 89
all 1206
imp 1207 89
all 1208
= 0 0
imp 186 1210
+ 127 112
= 1212 242
= 307 350
imp 1214 89
all 1215
imp 1216 89
+ 355 242
= 17 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1217 1223
imp 1224 89
imp 1225 89
imp 344 1226
imp 1227 89
imp 1228 89
imp 262 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
= 169 308
imp 1238 89
all 1239
imp 1240 89
imp 1241 302
all 1242
all 1243
s 635
* 1245 5
s 1246
= 346 1247
imp 1248 89
all 1249
imp 1250 89
* 1 1247
+ 1252 127
= 17 1253
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
imp 1251 1258
imp 1259 89
imp 1260 89
imp 1244 1261
imp 1262 89
imp 1263 89
imp 262 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
* 59 0
= 1273 17
imp 1274 89
imp 410 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 1280 89
imp 1237 1281
imp 1282 89
imp 1283 89
imp 1213 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 204 1298
imp 1299 89
imp 1211 1300
imp 1301 89
imp 186 1302
all 1303
all 1304
+ 1245 1
= 1306 244
imp 1307 89
all 1308
imp 1309 89
= 127 0
imp 1310 1311
+ 244 1
= 1313 635
imp 1314 89
all 1315
imp 1316 89
+ 308 112
= 1318 337
v n15
= 169 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 302
all 1325
all 1326
v n13
s 1328
* 1329 5
s 1330
= 307 1331
imp 1332 89
all 1333
imp 1334 89
* 1 1331
+ 1336 242
= 17 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1335 1342
imp 1343 89
imp 1344 89
imp 1327 1345
imp 1346 89
imp 1347 89
imp 262 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
v n14
= 169 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 302
all 1362
all 1363
v n12
s 1365
* 1366 5
s 1367
= 346 1368
imp 1369 89
all 1370
imp 1371 89
* 1 1368
+ 1373 127
= 17 1374
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
imp 1372 1379
imp 1380 89
imp 1381 89
imp 1364 1382
imp 1383 89
imp 1384 89
imp 262 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
* 59 347
= 1394 17
imp 1395 89
imp 410 1396
imp 1397 89
imp 1398 89
imp 1393 1399
imp 1400 89
imp 1401 89
imp 1356 1402
imp 1403 89
imp 1404 89
imp 1319 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 1317 1419
imp 1420 89
imp 1312 1421
imp 1422 89
imp 412 1423
imp 410 1424
imp 375 1425
imp 336 1426
imp 245 1427
all 1428
all 1429
all 1430
all 1431
all 1432
all 1433
all 1434
= 7 0
imp 1436 89
all 1437
imp 1438 89
= 51 0
imp 1439 1440
+ 0 112
= 1442 127
= 307 1247
imp 1444 89
all 1445
imp 1446 89
+ 1252 242
= 17 1448
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
imp 1447 1453
imp 1454 89
imp 1455 89
imp 1244 1456
imp 1457 89
imp 1458 89
imp 262 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
= 346 249
imp 1468 89
all 1469
imp 1470 89
+ 254 127
= 17 1472
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
imp 1471 1477
imp 1478 89
imp 1479 89
imp 801 1480
imp 1481 89
imp 1482 89
imp 262 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
* 59 51
= 1492 17
imp 1493 89
imp 410 1494
imp 1495 89
imp 1496 89
imp 1491 1497
imp 1498 89
imp 1499 89
imp 1467 1500
imp 1501 89
imp 1502 89
imp 1443 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 97 1517
imp 1518 89
imp 1441 1519
imp 1520 89
all 1521
imp 186 89
imp 1523 204
all 1524
all 1525
imp 801 586
imp 1527 89
imp 1528 89
imp 262 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1537 598
all 1538
imp 1175 671
imp 1540 89
imp 1541 89
imp 262 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 686 302
all 1551
all 1552
imp 1553 721
imp 1554 89
imp 1555 89
imp 262 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
* 168 1
= 5 1565
imp 1566 89
imp 1564 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1550 1572
all 1573
all 1574
= 346 707
imp 1576 89
all 1577
imp 1578 89
+ 712 127
= 17 1580
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
imp 1579 1585
imp 1586 89
imp 1587 89
imp 1553 1588
imp 1589 89
imp 1590 89
imp 262 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1564 104
imp 1599 1600
all 1601
all 1602
all 1603
imp 410 412
imp 375 1605
imp 336 1606
imp 245 1607
imp 1423 1608
all 1609
all 1610
all 1611
all 1612
all 1613
all 1614
all 1615
+ 231 17
= 1617 127
= 307 127
imp 1619 89
all 1620
imp 1621 89
= 5 0
imp 1622 1623
= 128 242
imp 1625 89
all 1626
imp 1627 89
+ 635 112
= 1629 347
= 169 1328
imp 1631 89
all 1632
imp 1633 89
imp 1634 302
all 1635
all 1636
s 263
* 1638 5
s 1639
= 307 1640
imp 1641 89
all 1642
imp 1643 89
* 1 1640
+ 1645 242
= 17 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 1644 1651
imp 1652 89
imp 1653 89
imp 1637 1654
imp 1655 89
imp 1656 89
imp 262 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
= 169 1365
imp 1666 89
all 1667
imp 1668 89
imp 1669 302
all 1670
all 1671
s 337
* 1673 5
s 1674
= 346 1675
imp 1676 89
all 1677
imp 1678 89
* 1 1675
+ 1680 127
= 17 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 1679 1686
imp 1687 89
imp 1688 89
imp 1672 1689
imp 1690 89
imp 1691 89
imp 262 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
* 59 242
= 1701 17
imp 1702 89
imp 410 1703
imp 1704 89
imp 1705 89
imp 1700 1706
imp 1707 89
imp 1708 89
imp 1665 1709
imp 1710 89
imp 1711 89
imp 1630 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1628 1726
imp 1727 89
imp 1624 1728
imp 1729 89
= 307 345
imp 1731 89
all 1732
imp 1733 89
imp 1734 191
= 346 242
imp 1736 89
all 1737
imp 1738 89
+ 1245 112
= 1740 347
= 169 1366
imp 1742 89
all 1743
imp 1744 89
imp 1745 302
all 1746
all 1747
s 1673
* 1749 5
s 1750
= 346 1751
imp 1752 89
all 1753
imp 1754 89
* 1 1751
+ 1756 127
= 17 1757
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
imp 1755 1762
imp 1763 89
imp 1764 89
imp 1748 1765
imp 1766 89
imp 1767 89
imp 262 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 416
imp 1777 89
imp 1778 89
imp 1665 1779
imp 1780 89
imp 1781 89
imp 1741 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1739 1796
imp 1797 89
imp 1735 1798
imp 1799 89
s 306
+ 1801 1
= 1802 345
imp 1803 89
all 1804
imp 1805 89
imp 1806 216
= 1740 348
= 169 1329
imp 1809 89
all 1810
imp 1811 89
imp 1812 302
all 1813
all 1814
s 1638
* 1816 5
s 1817
= 307 1818
imp 1819 89
all 1820
imp 1821 89
* 1 1818
+ 1823 242
= 17 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
imp 1822 1829
imp 1830 89
imp 1831 89
imp 1815 1832
imp 1833 89
imp 1834 89
imp 262 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
+ 242 127
* 59 1844
= 1845 17
imp 1846 89
imp 410 1847
imp 1848 89
imp 1849 89
imp 1776 1850
imp 1851 89
imp 1852 89
imp 1843 1853
imp 1854 89
imp 1855 89
imp 1808 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 456 1870
imp 1871 89
imp 1807 1872
imp 1873 89
imp 1800 1874
imp 1730 1875
imp 1618 1876
all 1877
all 1878
all 1879
all 1880
all 1881
imp 1172 752
all 1883
all 1884
= 346 112
imp 1886 89
all 1887
imp 1888 89
imp 1889 1623
= 113 127
imp 1891 89
all 1892
imp 1893 89
+ 244 112
= 1895 635
= 307 1675
imp 1897 89
all 1898
imp 1899 89
+ 1680 242
= 17 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1900 1906
imp 1907 89
imp 1908 89
imp 1672 1909
imp 1910 89
imp 1911 89
imp 262 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
= 346 311
imp 1921 89
all 1922
imp 1923 89
+ 316 127
= 17 1925
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
imp 1924 1930
imp 1931 89
imp 1932 89
imp 305 1933
imp 1934 89
imp 1935 89
imp 262 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 1706
imp 1945 89
imp 1946 89
imp 1920 1947
imp 1948 89
imp 1949 89
imp 1896 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1894 1964
imp 1965 89
imp 1890 1966
imp 1967 89
imp 1889 191
imp 1944 416
imp 1970 89
imp 1971 89
imp 1920 1972
imp 1973 89
imp 1974 89
imp 1896 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 1894 1989
imp 1990 89
imp 1969 1991
imp 1992 89
imp 1993 104
imp 1968 1994
all 1995
all 1996
all 1997
all 1998
imp 180 1440
= 1212 127
imp 1272 1497
imp 2002 89
imp 2003 89
imp 1467 2004
imp 2005 89
imp 2006 89
imp 2001 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 92 2021
imp 2022 89
imp 2000 2023
imp 2024 89
all 2025
= 346 231
imp 2027 89
all 2028
imp 2029 89
imp 2030 191
= 232 127
imp 2032 89
all 2033
imp 2034 89
+ 383 112
= 2036 635
= 169 1638
imp 2038 89
all 2039
imp 2040 89
imp 2041 302
all 2042
all 2043
s 309
* 2045 5
s 2046
= 346 2047
imp 2048 89
all 2049
imp 2050 89
* 1 2047
+ 2052 127
= 17 2053
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 2051 2058
imp 2059 89
imp 2060 89
imp 2044 2061
imp 2062 89
imp 2063 89
imp 262 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 416
imp 2073 89
imp 2074 89
imp 1920 2075
imp 2076 89
imp 2077 89
imp 2037 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2035 2092
imp 2093 89
imp 2031 2094
imp 2095 89
+ 655 1
= 2097 231
imp 2098 89
all 2099
imp 2100 89
imp 2101 216
= 232 345
imp 2103 89
all 2104
imp 2105 89
= 2036 1245
= 307 1751
imp 2108 89
all 2109
imp 2110 89
+ 1756 242
= 17 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2111 2117
imp 2118 89
imp 2119 89
imp 1748 2120
imp 2121 89
imp 2122 89
imp 262 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2072 1850
imp 2132 89
imp 2133 89
imp 2131 2134
imp 2135 89
imp 2136 89
imp 2107 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2106 2151
imp 2152 89
imp 2102 2153
imp 2154 89
imp 2096 2155
imp 1968 2156
all 2157
all 2158
all 2159
all 2160
imp 440 89
all 2162
imp 2163 89
all 2164
all 2165
= 346 385
imp 2167 89
all 2168
imp 2169 89
+ 390 127
= 17 2171
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
imp 2170 2176
imp 2177 89
imp 2178 89
imp 382 2179
imp 2180 89
imp 2181 89
imp 262 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 1622 191
imp 1700 416
imp 2192 89
imp 2193 89
imp 1665 2194
imp 2195 89
imp 2196 89
imp 1630 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 1628 2211
imp 2212 89
imp 2191 2213
imp 2214 89
= 17 59
imp 2216 89
imp 2215 2217
imp 2218 89
imp 2219 89
imp 2190 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
all 2231
all 2232
s 146
+ 2234 1
= 2235 148
imp 2236 89
all 2237
imp 2238 89
imp 108 2239
imp 748 2240
imp 1889 2241
all 2242
all 2243
all 2244
all 2245
= 70 5
imp 2247 89
all 2248
imp 2249 89
imp 192 108
imp 2250 2251
all 2252
all 2253
imp 1172 2250
imp 748 2255
all 2256
all 2257
imp 1172 108
all 2259
all 2260
imp 440 752
imp 241 2262
all 2263
all 2264
all 2265
imp 1310 191
imp 1393 416
imp 2268 89
imp 2269 89
imp 1356 2270
imp 2271 89
imp 2272 89
imp 1319 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 1317 2287
imp 2288 89
imp 2267 2289
imp 2290 89
= 127 59
imp 2292 89
imp 2291 2293
imp 2294 89
imp 2295 89
imp 375 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2215 2216
imp 2190 2305
imp 2304 2306
all 2307
all 2308
all 2309
all 2310
all 2311
= 247 5
imp 2313 89
all 2314
imp 2315 89
+ 383 1
= 2317 242
imp 2318 89
all 2319
imp 2320 89
imp 2321 191
+ 242 1
= 2323 244
imp 2324 89
all 2325
imp 2326 89
+ 347 112
= 2328 308
= 307 1368
imp 2330 89
all 2331
imp 2332 89
+ 1373 242
= 17 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2333 2339
imp 2340 89
imp 2341 89
imp 1364 2342
imp 2343 89
imp 2344 89
imp 262 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
= 346 1640
imp 2354 89
all 2355
imp 2356 89
+ 1645 127
= 17 2358
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 2357 2363
imp 2364 89
imp 2365 89
imp 1637 2366
imp 2367 89
imp 2368 89
imp 262 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 416
imp 2378 89
imp 2379 89
imp 2353 2380
imp 2381 89
imp 2382 89
imp 2329 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2327 2397
imp 2398 89
imp 2322 2399
imp 2400 89
imp 2401 2217
imp 2402 89
imp 2403 89
imp 1272 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 186
imp 1968 2413
all 2414
all 2415
imp 204 2416
imp 2316 2417
all 2418
all 2419
= 346 0
imp 2421 89
all 2422
imp 2423 89
imp 2424 191
= 2 127
imp 2426 89
all 2427
imp 2428 89
= 1442 635
imp 1491 416
imp 2431 89
imp 2432 89
imp 1920 2433
imp 2434 89
imp 2435 89
imp 2430 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2429 2450
imp 2451 89
imp 2425 2452
imp 2453 89
imp 2454 2217
imp 2455 89
imp 2456 89
imp 1491 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 598
all 2466
all 2467
* 5 242
s 2469
+ 2470 1
= 2471 288
imp 2472 89
all 2473
imp 2474 89
+ 293 2469
= 127 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 2475 2481
imp 2482 89
imp 282 2483
imp 554 2484
all 2485
all 2486
imp 2487 802
imp 2488 89
imp 2489 89
imp 262 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
all 2498
* 112 242
s 2500
+ 2501 1
= 2502 657
imp 2503 89
all 2504
imp 2505 89
+ 662 2500
= 17 2507
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
imp 2506 2512
imp 2513 89
imp 2514 89
imp 654 2515
imp 2516 89
imp 2517 89
imp 262 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 793 2526
all 2527
all 2528
all 2529
imp 793 89
all 2531
imp 2532 89
all 2533
all 2534
imp 241 201
imp 117 191
imp 2537 89
imp 2536 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
all 2543
all 2544
imp 2101 191
imp 2131 2075
imp 2547 89
imp 2548 89
imp 2107 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2106 2563
imp 2564 89
imp 2546 2565
imp 2566 89
* 231 5
* 1 168
= 2568 2569
imp 2567 2570
imp 1968 2571
all 2572
all 2573
all 2574
all 2575
= 17 0
imp 1622 2577
* 59 244
= 2579 17
imp 2580 89
imp 410 2581
imp 2582 89
imp 2583 89
imp 1700 2584
imp 2585 89
imp 2586 89
imp 1665 2587
imp 2588 89
imp 2589 89
imp 1630 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 1628 2604
imp 2605 89
imp 2578 2606
imp 2607 89
imp 1734 1623
imp 1776 1706
imp 2610 89
imp 2611 89
imp 1665 2612
imp 2613 89
imp 2614 89
imp 1741 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 1739 2629
imp 2630 89
imp 2609 2631
imp 2632 89
imp 1628 1891
= 2323 127
imp 2635 89
all 2636
imp 2637 89
imp 2638 191
imp 2639 89
imp 2634 2640
imp 2641 89
* 5 231
= 2643 70
imp 2642 2644
imp 2633 2645
imp 2608 2646
all 2647
all 2648
all 2649
all 2650
all 2651
+ 337 51
= 169 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 302
all 2658
all 2659
+ 347 51
s 2661
* 2662 5
s 2663
= 346 2664
imp 2665 89
all 2666
imp 2667 89
* 1 2664
+ 2669 127
= 17 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2668 2675
imp 2676 89
imp 2677 89
imp 2660 2678
imp 2679 89
imp 2680 89
imp 262 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
+ 244 51
= 1306 2690
imp 2691 89
all 2692
imp 2693 89
imp 2694 191
+ 2690 1
= 2696 635
imp 2697 89
all 2698
imp 2699 89
+ 308 51
+ 2701 112
= 2702 337
+ 1357 51
= 169 2704
imp 2705 89
all 2706
imp 2707 89
imp 2708 302
all 2709
all 2710
+ 1365 51
s 2712
* 2713 5
s 2714
= 346 2715
imp 2716 89
all 2717
imp 2718 89
* 1 2715
+ 2720 127
= 17 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2719 2726
imp 2727 89
imp 2728 89
imp 2711 2729
imp 2730 89
imp 2731 89
imp 262 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2740 416
imp 2741 89
imp 2742 89
imp 1356 2743
imp 2744 89
imp 2745 89
imp 2703 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2700 2760
imp 2761 89
imp 2695 2762
imp 2763 89
imp 2764 2293
imp 2765 89
imp 2766 89
imp 2689 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
= 135 127
imp 1628 2776
imp 2638 1623
imp 2778 89
imp 2777 2779
imp 2780 89
imp 2291 2217
imp 2782 89
imp 2783 89
imp 375 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 2216
imp 2781 2793
imp 2775 2794
all 2795
all 2796
all 2797
all 2798
all 2799
imp 2540 840
all 2801
all 2802
all 2803
imp 705 1588
imp 2805 89
imp 2806 89
imp 262 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 732 104
imp 2815 2816
all 2817
all 2818
all 2819
all 2820
= 169 1245
imp 2822 89
all 2823
imp 2824 89
imp 2825 702
all 2826
all 2827
* 1801 5
s 2829
= 232 2830
imp 2831 89
all 2832
imp 2833 89
* 1 2830
+ 2835 112
= 17 2836
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 2834 2841
imp 2842 89
imp 2843 89
imp 2828 2844
imp 2845 89
imp 2846 89
imp 262 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
* 5 112
= 1 2856
imp 2855 2857
imp 2815 2858
all 2859
all 2860
all 2861
all 2862
= 112 59
imp 2864 89
imp 2401 2865
imp 2866 89
imp 2867 89
imp 1272 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 732 108
imp 2876 2877
all 2878
all 2879
all 2880
all 2881
= 112 0
imp 2883 89
= 247 112
imp 2885 89
all 2886
imp 2887 89
imp 732 186
imp 1968 2889
imp 2888 2890
imp 2884 2891
all 2892
all 2893
all 2894
all 2895
imp 1311 89
= 247 127
imp 2898 89
all 2899
imp 2900 89
* 5 308
s 2902
+ 2903 1
= 2904 288
imp 2905 89
all 2906
imp 2907 89
+ 293 2902
= 127 2909
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 2908 2914
imp 2915 89
imp 282 2916
imp 379 2917
all 2918
all 2919
imp 2920 399
imp 2921 89
imp 2922 89
imp 262 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
= 232 5
imp 2932 89
all 2933
imp 2934 89
imp 2931 2935
imp 2608 2936
imp 2901 2937
imp 2897 2938
= 242 0
imp 2940 89
= 247 242
imp 2942 89
all 2943
imp 2944 89
imp 2321 1623
imp 2377 1706
imp 2947 89
imp 2948 89
imp 2353 2949
imp 2950 89
imp 2951 89
imp 2329 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2327 2966
imp 2967 89
imp 2946 2968
imp 2969 89
* 5 337
s 2971
+ 2972 1
= 2973 288
imp 2974 89
all 2975
imp 2976 89
+ 293 2971
= 127 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2977 2983
imp 2984 89
imp 282 2985
imp 1241 2986
all 2987
all 2988
= 232 1247
imp 2990 89
all 2991
imp 2992 89
+ 1252 112
= 17 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2993 2999
imp 3000 89
imp 3001 89
imp 2989 3002
imp 3003 89
imp 3004 89
imp 262 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 186
imp 2970 3014
imp 2945 3015
imp 2941 3016
all 3017
= 244 0
imp 3019 89
= 1306 112
imp 3021 89
all 3022
imp 3023 89
imp 3024 1623
= 113 635
imp 3026 89
all 3027
imp 3028 89
= 1895 337
imp 1356 1947
imp 3031 89
imp 3032 89
imp 3030 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3029 3047
imp 3048 89
imp 3025 3049
imp 3050 89
* 5 263
s 3052
+ 3053 1
= 3054 288
imp 3055 89
all 3056
imp 3057 89
+ 293 3052
= 127 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 3058 3064
imp 3065 89
imp 282 3066
imp 686 3067
all 3068
all 3069
imp 3070 721
imp 3071 89
imp 3072 89
imp 262 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 186
imp 3051 3082
imp 2888 3083
imp 3020 3084
all 3085
all 3086
hyp
spec 2895 112 3088
spec 3087 17 3089
spec 3018 5 3090
spec 2939 1 3091
mp 2884 3092 3088
mp 2888 3093 3088
mp 1968 3094 3088
mp 732 3095 3088
intro 3096
intro 3097
gen 3098
gen 3099
intro 3100
intro 3101
gen 3102
gen 3103
intro 3104
imp 1894 89
= 1 17
imp 2215 191
imp 1622 3108
= 2317 17
imp 3110 89
all 3111
imp 3112 89
imp 3113 191
= 25 244
imp 3115 89
all 3116
imp 3117 89
= 243 308
imp 2353 419
imp 3120 89
imp 3121 89
imp 3119 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3118 3136
imp 3137 89
imp 3114 3138
imp 3139 89
imp 3140 191
imp 3113 3141
all 3142
spec 444 112 3088
spec 3143 17 3144
spec 3109 5 3145
imp 1057 89
= 7 127
imp 3148 89
all 3149
imp 3150 89
imp 3147 3151
spec 451 17 3088
spec 3152 112 3153
mp 3106 3154 3088
mp 1889 3146 3155
mp 1968 3156 3088
refl 5
law 3158
subst 3107 5 0 3157 3159
imp 2931 752
imp 764 2986
all 3162
all 3163
imp 3164 782
imp 3165 89
imp 3166 89
imp 262 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3175 752
all 3176
spec 797 112 3088
= 0 112
imp 3179 89
= 0 1
imp 3181 89
imp 3182 752
imp 97 3183
spec 210 0 3088
spec 3184 112 3185
spec 97 112 3088
mp 2429 3186 3187
refl 0
law 3189
subst 191 0 112 3088 3190
mp 2883 3088 3191
intro 3192
mp 3180 3188 3193
mp 881 3178 3194
spec 3177 17 3195
spec 3161 1 3196
mp 732 3197 3088
subst 449 0 5 3160 3198
mp 186 3088 3199
intro 3200
imp 2792 89
all 3202
+ 348 1
= 3204 127
imp 3205 89
all 3206
imp 3207 89
imp 3208 191
= 128 347
imp 3210 89
all 3211
imp 3212 89
= 1629 263
v n16
= 169 3215
imp 3216 89
all 3217
imp 3218 89
imp 3219 302
all 3220
all 3221
s 1357
* 3223 5
s 3224
= 307 3225
imp 3226 89
all 3227
imp 3228 89
* 1 3225
+ 3230 242
= 17 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3229 3236
imp 3237 89
imp 3238 89
imp 3222 3239
imp 3240 89
imp 3241 89
imp 262 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 2194
imp 3251 89
imp 3252 89
imp 3214 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3213 3267
imp 3268 89
imp 3209 3269
imp 3270 89
imp 3271 2217
imp 3272 89
imp 3273 89
imp 2190 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
spec 2232 112 3088
spec 3285 17 3286
= 346 17
imp 3288 89
all 3289
imp 3290 89
= 346 5
imp 3292 89
all 3293
imp 3294 89
imp 108 3295
imp 3291 3296
= 307 17
imp 3298 89
all 3299
imp 3300 89
= 307 5
imp 3302 89
all 3303
imp 3304 89
imp 108 3305
imp 3301 3306
all 3307
spec 125 168 3088
spec 3308 1 3309
spec 3297 5 3310
imp 2321 2883
* 59 635
= 3313 17
imp 3314 89
imp 410 3315
imp 3316 89
imp 3317 89
imp 2377 3318
imp 3319 89
imp 3320 89
imp 2353 3321
imp 3322 89
imp 3323 89
imp 2329 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 2327 3338
imp 3339 89
imp 3312 3340
imp 3341 89
= 3204 635
imp 3343 89
all 3344
imp 3345 89
imp 3346 191
+ 635 1
= 3348 347
imp 3349 89
all 3350
imp 3351 89
+ 337 112
= 3353 263
= 346 1331
imp 3355 89
all 3356
imp 3357 89
+ 1336 127
= 17 3359
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
imp 3358 3364
imp 3365 89
imp 3366 89
imp 1327 3367
imp 3368 89
imp 3369 89
imp 262 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 416
imp 3379 89
imp 3380 89
imp 3250 3381
imp 3382 89
imp 3383 89
imp 3354 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3352 3398
imp 3399 89
imp 3347 3400
imp 3401 89
imp 3402 2217
imp 3403 89
imp 3404 89
imp 1944 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3413 3295
imp 3342 3414
imp 1310 1623
imp 1393 1706
imp 3417 89
imp 3418 89
imp 1356 3419
imp 3420 89
imp 3421 89
imp 1319 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 1317 3436
imp 3437 89
imp 3416 3438
imp 3439 89
+ 309 1
= 3441 347
imp 3442 89
all 3443
imp 3444 89
imp 3445 191
+ 347 1
= 3447 308
imp 3448 89
all 3449
imp 3450 89
+ 263 112
= 3452 1365
v n17
= 169 3454
imp 3455 89
all 3456
imp 3457 89
imp 3458 302
all 3459
all 3460
s 1320
* 3462 5
s 3463
= 307 3464
imp 3465 89
all 3466
imp 3467 89
* 1 3464
+ 3469 242
= 17 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 3468 3475
imp 3476 89
imp 3477 89
imp 3461 3478
imp 3479 89
imp 3480 89
imp 262 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
= 346 3225
imp 3490 89
all 3491
imp 3492 89
+ 3230 127
= 17 3494
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 3493 3499
imp 3500 89
imp 3501 89
imp 3222 3502
imp 3503 89
imp 3504 89
imp 262 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 416
imp 3514 89
imp 3515 89
imp 3489 3516
imp 3517 89
imp 3518 89
imp 3453 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3451 3533
imp 3534 89
imp 3446 3535
imp 3536 89
imp 3537 2217
imp 3538 89
imp 3539 89
imp 1700 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 186
imp 3440 3549
all 3550
= 8 244
imp 3552 89
all 3553
imp 3554 89
= 3204 112
imp 3556 89
all 3557
imp 3558 89
imp 3559 1623
= 113 347
imp 3561 89
all 3562
imp 3563 89
= 1895 263
imp 3250 1947
imp 3566 89
imp 3567 89
imp 3565 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3564 3582
imp 3583 89
imp 3560 3584
imp 3585 89
+ 1673 1
= 3587 242
imp 3588 89
all 3589
imp 3590 89
imp 3591 191
= 2323 337
imp 3593 89
all 3594
imp 3595 89
= 2328 1328
v n18
= 169 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 302
all 3603
all 3604
s 3215
* 3606 5
s 3607
= 307 3608
imp 3609 89
all 3610
imp 3611 89
* 1 3608
+ 3613 242
= 17 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
imp 3612 3619
imp 3620 89
imp 3621 89
imp 3605 3622
imp 3623 89
imp 3624 89
imp 262 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 2380
imp 3634 89
imp 3635 89
imp 3597 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3596 3650
imp 3651 89
imp 3592 3652
imp 3653 89
imp 3654 2217
imp 3655 89
imp 3656 89
imp 1272 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 186
imp 3586 3666
all 3667
all 3668
imp 3555 3669
imp 2316 3670
spec 2419 127 3088
spec 3671 112 3672
mp 2901 3673 3088
mp 1628 3674 3088
spec 3551 17 3675
spec 3415 1 3676
mp 2608 3677 3088
mp 2792 3678 3088
mp 2935 3311 3679
imp 2920 2179
imp 3681 89
imp 3682 89
imp 262 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3402 2865
imp 3692 89
imp 3693 89
imp 1944 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3013 108
imp 3702 3703
imp 3537 2865
imp 3705 89
imp 3706 89
imp 1700 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 341 3067
all 3716
all 3717
= 232 350
imp 3719 89
all 3720
imp 3721 89
+ 355 112
= 17 3723
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
imp 3722 3728
imp 3729 89
imp 3730 89
imp 3718 3731
imp 3732 89
imp 3733 89
imp 262 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3742 108
imp 3715 3743
all 3744
imp 3654 2865
imp 3746 89
imp 3747 89
imp 1272 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
* 5 1365
s 3757
+ 3758 1
= 3759 288
imp 3760 89
all 3761
imp 3762 89
+ 293 3757
= 127 3764
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
imp 3763 3769
imp 3770 89
imp 282 3771
imp 686 3772
all 3773
all 3774
imp 3775 721
imp 3776 89
imp 3777 89
imp 262 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 108
imp 3756 3787
all 3788
all 3789
spec 2881 127 3088
spec 3790 112 3791
spec 3745 1 3792
spec 3704 5 3793
mp 2792 3794 3088
mp 3691 3795 3088
mp 204 3680 3796
mp 236 3088 3797
intro 3798
gen 3799
mp 3203 3287 3800
intro 3801
dne 3802
mp 186 3088 3803
intro 3804
mp 3106 3201 3805
intro 3806
dne 3807
intro 3808
intro 3809
intro 3810
intro 3811
gen 3812
gen 3813
gen 3814
gen 3815
mp 2896 3105 3816
intro 3817
= 169 309
imp 3819 89
all 3820
imp 3821 89
imp 3822 302
all 3823
all 3824
s 1245
* 3826 5
s 3827
= 346 3828
imp 3829 89
all 3830
imp 3831 89
* 1 3828
+ 3833 127
= 17 3834
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
imp 3832 3839
imp 3840 89
imp 3841 89
imp 3825 3842
imp 3843 89
imp 3844 89
imp 262 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
= 2317 306
imp 3854 89
all 3855
imp 3856 89
imp 3857 191
= 307 244
imp 3859 89
all 3860
imp 3861 89
+ 348 112
= 3863 308
= 346 1818
imp 3865 89
all 3866
imp 3867 89
+ 1823 127
= 17 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 3868 3874
imp 3875 89
imp 3876 89
imp 1815 3877
imp 3878 89
imp 3879 89
imp 262 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 416
imp 3889 89
imp 3890 89
imp 2353 3891
imp 3892 89
imp 3893 89
imp 3864 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3862 3908
imp 3909 89
imp 3858 3910
imp 3911 89
imp 3912 2865
imp 3913 89
imp 3914 89
imp 3853 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 2855 108
imp 3923 3924
all 3925
all 3926
imp 2880 3927
all 3928
= 307 0
imp 3930 89
all 3931
imp 3932 89
imp 3933 191
= 2 242
imp 3935 89
all 3936
imp 3937 89
= 1442 347
imp 1665 2433
imp 3940 89
imp 3941 89
imp 3939 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3938 3956
imp 3957 89
imp 3934 3958
imp 3959 89
imp 3960 2865
imp 3961 89
imp 3962 89
imp 1491 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 554 651
all 3972
all 3973
imp 3974 586
imp 3975 89
imp 3976 89
imp 262 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 108
imp 3971 3986
all 3987
all 3988
ind 2880
= 17 1
imp 3991 121
spec 110 5 3088
spec 3992 1 3993
= 1 5
imp 554 702
all 3996
all 3997
imp 3998 586
imp 3999 89
imp 4000 89
imp 262 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 4009 598
spec 600 17 3088
spec 4010 1 4011
mp 3985 4012 3088
refl 1
law 4014
subst 3995 1 51 4013 4015
= 2317 0
imp 4017 89
all 4018
imp 4019 89
imp 4020 191
= 2 244
imp 4022 89
all 4023
imp 4024 89
= 1442 308
imp 2353 2433
imp 4027 89
imp 4028 89
imp 4026 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4025 4043
imp 4044 89
imp 4021 4045
imp 4046 89
imp 4047 2217
imp 4048 89
imp 4049 89
imp 1491 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 598
spec 2467 17 3088
spec 4059 5 4060
mp 3971 4061 3088
subst 3991 51 1 4016 4062
mp 104 3994 4063
intro 4064
intro 4065
gen 4066
gen 4067
mp 3989 3990 4068
imp 2931 89
all 4070
imp 3175 89
all 4072
imp 4073 89
spec 2534 112 3088
spec 4074 17 4075
imp 3413 89
all 4077
= 3441 127
imp 4079 89
all 4080
imp 4081 89
imp 4082 191
= 128 308
imp 4084 89
all 4085
imp 4086 89
= 1629 1365
imp 3489 2194
imp 4089 89
imp 4090 89
imp 4088 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4087 4105
imp 4106 89
imp 4083 4107
imp 4108 89
imp 4109 2217
imp 4110 89
imp 4111 89
imp 2190 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
spec 2232 127 3088
spec 4123 112 4124
imp 1317 2324
= 3348 244
imp 4127 89
all 4128
imp 4129 89
imp 4130 191
imp 4131 89
imp 4126 4132
imp 4133 89
imp 4134 89
all 4135
= 25 347
imp 4137 89
all 4138
imp 4139 89
= 8 635
imp 4140 4141
= 3447 17
imp 4143 89
all 4144
imp 4145 89
imp 4146 191
imp 4147 89
imp 4142 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
spec 2544 242 3088
spec 4153 127 4154
* 5 17
+ 4156 1
= 4157 127
imp 4158 89
all 4159
imp 4160 89
= 2323 4156
imp 4162 89
all 4163
imp 4164 89
* 17 112
= 1313 4166
imp 4167 89
all 4168
imp 4169 89
+ 4166 1
= 4171 5
imp 4172 89
all 4173
imp 4174 89
= 1313 5
imp 4176 89
all 4177
imp 4178 89
imp 4175 4179
imp 4170 4180
= 3348 17
imp 4182 89
all 4183
imp 4184 89
= 3348 5
imp 4186 89
all 4187
imp 4188 89
imp 108 4189
imp 4185 4190
all 4191
spec 125 127 3088
spec 4192 64 4193
spec 4181 112 4194
= 127 64
= 242 1
imp 4197 4179
spec 110 127 3088
spec 4198 64 4199
= 169 2712
imp 4201 89
all 4202
imp 4203 89
imp 4204 302
all 4205
all 4206
s 2653
* 4208 5
s 4209
= 346 4210
imp 4211 89
all 4212
imp 4213 89
* 1 4210
+ 4215 127
= 17 4216
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
imp 4214 4221
imp 4222 89
imp 4223 89
imp 4207 4224
imp 4225 89
imp 4226 89
imp 262 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
= 3441 2661
imp 4236 89
all 4237
imp 4238 89
imp 4239 191
+ 2661 1
= 4241 308
imp 4242 89
all 4243
imp 4244 89
+ 263 51
+ 4246 112
= 4247 1365
+ 3215 51
= 169 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 302
all 4254
all 4255
s 2704
* 4257 5
s 4258
= 346 4259
imp 4260 89
all 4261
imp 4262 89
* 1 4259
+ 4264 127
= 17 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 4263 4270
imp 4271 89
imp 4272 89
imp 4256 4273
imp 4274 89
imp 4275 89
imp 262 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 416
imp 4285 89
imp 4286 89
imp 3489 4287
imp 4288 89
imp 4289 89
imp 4248 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4245 4304
imp 4305 89
imp 4240 4306
imp 4307 89
= 244 59
imp 4309 89
imp 4308 4310
imp 4311 89
imp 4312 89
imp 4235 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
+ 1328 51
= 169 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 302
all 4327
all 4328
s 4246
* 4330 5
s 4331
= 346 4332
imp 4333 89
all 4334
imp 4335 89
* 1 4332
+ 4337 127
= 17 4338
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
imp 4336 4343
imp 4344 89
imp 4345 89
imp 4329 4346
imp 4347 89
imp 4348 89
imp 262 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
= 3587 2701
imp 4358 89
all 4359
imp 4360 89
imp 4361 191
+ 2701 1
= 4363 337
imp 4364 89
all 4365
imp 4366 89
+ 2712 112
= 4368 1328
+ 3454 51
= 169 4370
imp 4371 89
all 4372
imp 4373 89
imp 4374 302
all 4375
all 4376
+ 1320 51
s 4378
* 4379 5
s 4380
= 346 4381
imp 4382 89
all 4383
imp 4384 89
* 1 4381
+ 4386 127
= 17 4387
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
imp 4385 4392
imp 4393 89
imp 4394 89
imp 4377 4395
imp 4396 89
imp 4397 89
imp 262 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 416
imp 4407 89
imp 4408 89
imp 3633 4409
imp 4410 89
imp 4411 89
imp 4369 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 4367 4426
imp 4427 89
imp 4362 4428
imp 4429 89
= 635 59
imp 4431 89
imp 4430 4432
imp 4433 89
imp 4434 89
imp 4357 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
+ 244 5
= 4444 635
imp 3352 4445
= 3447 635
imp 4447 89
all 4448
imp 4449 89
imp 4450 1623
imp 4451 89
imp 4446 4452
imp 4453 89
= 3587 308
imp 4455 89
all 4456
imp 4457 89
imp 4458 191
+ 308 1
= 4460 337
imp 4461 89
all 4462
imp 4463 89
+ 1365 112
= 4465 1328
= 346 3464
imp 4467 89
all 4468
imp 4469 89
+ 3469 127
= 17 4471
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 4470 4476
imp 4477 89
imp 4478 89
imp 3461 4479
imp 4480 89
imp 4481 89
imp 262 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 416
imp 4491 89
imp 4492 89
imp 3633 4493
imp 4494 89
imp 4495 89
imp 4466 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4464 4510
imp 4511 89
imp 4459 4512
imp 4513 89
imp 4514 2217
imp 4515 89
imp 4516 89
imp 2377 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
= 242 59
imp 4525 4526
imp 4454 4527
imp 4443 4528
+ 1638 1
= 4530 2653
imp 4531 89
all 4532
imp 4533 89
imp 4534 191
+ 2653 1
= 4536 263
imp 4537 89
all 4538
imp 4539 89
+ 4322 112
= 4541 1357
v n19
= 169 4543
imp 4544 89
all 4545
imp 4546 89
imp 4547 302
all 4548
all 4549
s 3454
* 4551 5
s 4552
= 307 4553
imp 4554 89
all 4555
imp 4556 89
* 1 4553
+ 4558 242
= 17 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 4557 4564
imp 4565 89
imp 4566 89
imp 4550 4567
imp 4568 89
imp 4569 89
imp 262 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
+ 3598 51
= 169 4579
imp 4580 89
all 4581
imp 4582 89
imp 4583 302
all 4584
all 4585
s 4249
* 4587 5
s 4588
= 346 4589
imp 4590 89
all 4591
imp 4592 89
* 1 4589
+ 4594 127
= 17 4595
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
imp 4593 4600
imp 4601 89
imp 4602 89
imp 4586 4603
imp 4604 89
imp 4605 89
imp 262 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 416
imp 4615 89
imp 4616 89
imp 4578 4617
imp 4618 89
imp 4619 89
imp 4542 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4540 4634
imp 4635 89
imp 4535 4636
imp 4637 89
= 347 59
imp 4639 89
imp 4638 4640
imp 4641 89
imp 4642 89
imp 2740 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
+ 635 5
= 4652 347
imp 3451 4653
= 4460 347
imp 4655 89
all 4656
imp 4657 89
imp 4658 1623
imp 4659 89
imp 4654 4660
imp 4661 89
= 4530 337
imp 4663 89
all 4664
imp 4665 89
imp 4666 191
+ 337 1
= 4668 263
imp 4669 89
all 4670
imp 4671 89
+ 1328 112
= 4673 1357
= 346 3608
imp 4675 89
all 4676
imp 4677 89
+ 3613 127
= 17 4679
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
imp 4678 4684
imp 4685 89
imp 4686 89
imp 3605 4687
imp 4688 89
imp 4689 89
imp 262 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 416
imp 4699 89
imp 4700 89
imp 4578 4701
imp 4702 89
imp 4703 89
imp 4674 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4672 4718
imp 4719 89
imp 4667 4720
imp 4721 89
imp 4722 2217
imp 4723 89
imp 4724 89
imp 1393 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4733 4309
imp 4662 4734
imp 4651 4735
all 4736
= 169 4378
imp 4738 89
all 4739
imp 4740 89
imp 4741 302
all 4742
all 4743
s 4322
* 4745 5
s 4746
= 346 4747
imp 4748 89
all 4749
imp 4750 89
* 1 4747
+ 4752 127
= 17 4753
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
imp 4751 4758
imp 4759 89
imp 4760 89
imp 4744 4761
imp 4762 89
imp 4763 89
imp 262 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
+ 1366 1
= 4773 4246
imp 4774 89
all 4775
imp 4776 89
imp 4777 191
+ 4246 1
= 4779 1365
imp 4780 89
all 4781
imp 4782 89
+ 2704 112
= 4784 1320
v n20
= 169 4786
imp 4787 89
all 4788
imp 4789 89
imp 4790 302
all 4791
all 4792
s 3598
* 4794 5
s 4795
= 307 4796
imp 4797 89
all 4798
imp 4799 89
* 1 4796
+ 4801 242
= 17 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
imp 4800 4807
imp 4808 89
imp 4809 89
imp 4793 4810
imp 4811 89
imp 4812 89
imp 262 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
+ 4543 51
= 169 4822
imp 4823 89
all 4824
imp 4825 89
imp 4826 302
all 4827
all 4828
s 4370
* 4830 5
s 4831
= 346 4832
imp 4833 89
all 4834
imp 4835 89
* 1 4832
+ 4837 127
= 17 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4836 4843
imp 4844 89
imp 4845 89
imp 4829 4846
imp 4847 89
imp 4848 89
imp 262 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 416
imp 4858 89
imp 4859 89
imp 4821 4860
imp 4861 89
imp 4862 89
imp 4785 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4783 4877
imp 4878 89
imp 4778 4879
imp 4880 89
imp 4881 2293
imp 4882 89
imp 4883 89
imp 4772 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
+ 347 5
= 4893 308
imp 4464 4894
= 4668 308
imp 4896 89
all 4897
imp 4898 89
imp 4899 1623
imp 4900 89
imp 4895 4901
imp 4902 89
= 4773 263
imp 4904 89
all 4905
imp 4906 89
imp 4907 191
+ 263 1
= 4909 1365
imp 4910 89
all 4911
imp 4912 89
+ 1357 112
= 4914 1320
= 346 4553
imp 4916 89
all 4917
imp 4918 89
+ 4558 127
= 17 4920
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 4919 4925
imp 4926 89
imp 4927 89
imp 4550 4928
imp 4929 89
imp 4930 89
imp 262 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 416
imp 4940 89
imp 4941 89
imp 4821 4942
imp 4943 89
imp 4944 89
imp 4915 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4913 4959
imp 4960 89
imp 4908 4961
imp 4962 89
imp 4963 2217
imp 4964 89
imp 4965 89
imp 3378 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4974 2216
imp 4903 4975
imp 4892 4976
all 4977
all 4978
+ 1329 1
= 4980 2690
imp 4981 89
all 4982
imp 4983 89
imp 4984 191
= 2696 1328
imp 4986 89
all 4987
imp 4988 89
= 2702 3215
v n21
= 169 4991
imp 4992 89
all 4993
imp 4994 89
imp 4995 302
all 4996
all 4997
s 4543
* 4999 5
s 5000
= 307 5001
imp 5002 89
all 5003
imp 5004 89
* 1 5001
+ 5006 242
= 17 5007
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
imp 5005 5012
imp 5013 89
imp 5014 89
imp 4998 5015
imp 5016 89
imp 5017 89
imp 262 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 5026 2743
imp 5027 89
imp 5028 89
imp 4990 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 4989 5043
imp 5044 89
imp 4985 5045
imp 5046 89
imp 5047 2293
imp 5048 89
imp 5049 89
imp 2689 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
= 128 263
imp 5059 89
all 5060
imp 5061 89
= 135 337
imp 5062 5063
= 4909 127
imp 5065 89
all 5066
imp 5067 89
imp 5068 1623
imp 5069 89
imp 5064 5070
imp 5071 89
= 4980 244
imp 5073 89
all 5074
imp 5075 89
imp 5076 191
= 1313 1328
imp 5078 89
all 5079
imp 5080 89
= 1318 3215
imp 5026 2270
imp 5083 89
imp 5084 89
imp 5082 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5081 5099
imp 5100 89
imp 5077 5101
imp 5102 89
imp 5103 2217
imp 5104 89
imp 5105 89
imp 375 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5114 2216
imp 5072 5115
imp 5058 5116
all 5117
all 5118
all 5119
spec 2799 244 3088
spec 5120 242 5121
spec 4979 127 5122
spec 4737 1 5123
spec 4529 5 5124
= 3587 112
imp 5126 89
all 5127
imp 5128 89
imp 5129 191
= 113 337
imp 5131 89
all 5132
imp 5133 89
= 1895 1328
imp 3633 1972
imp 5136 89
imp 5137 89
imp 5135 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5134 5152
imp 5153 89
imp 5130 5154
imp 5155 89
imp 5156 4432
imp 5157 89
imp 5158 89
imp 1599 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
+ 242 51
= 383 1
+ 51 242
= 1 2690
+ 1 244
= 1313 5172
spec 15 242 3088
spec 5173 51 5174
refl 5168
law 5176
subst 5171 5168 5170 5175 5177
= 2690 1
+ 242 0
s 5180
+ 244 0
s 5182
= 5183 193
add0 242
law 5185
refl 5181
law 5187
subst 5184 5180 242 5186 5188
addS 242 0
law 5190
subst 5179 5181 306 5189 5191
subst 5171 5168 306 5192 5177
subst 5169 5168 5170 5175 5193
subst 5169 5170 5168 5178 5194
subst 5167 306 5168 5195 3088
mp 4321 5125 5196
mp 4134 5197 3088
mp 3715 5198 3088
mp 4196 4200 5199
mp 4165 4195 5200
* 635 112
+ 5202 1
= 5203 127
imp 5204 89
all 5205
imp 5206 89
= 4157 5202
imp 5208 89
all 5209
imp 5210 89
* 347 127
= 4171 5212
imp 5213 89
all 5214
imp 5215 89
+ 5212 1
= 5217 5
imp 5218 89
all 5219
imp 5220 89
imp 5221 4175
imp 5216 5222
* 112 127
+ 5224 1
= 5225 17
imp 5226 89
all 5227
imp 5228 89
= 5225 5
imp 5230 89
all 5231
imp 5232 89
imp 108 5233
imp 5229 5234
all 5235
* 244 17
spec 125 64 3088
spec 5236 5237 5238
spec 5223 112 5239
imp 4141 89
all 5241
imp 5242 89
* 347 5
= 4171 5244
imp 5245 89
all 5246
imp 5247 89
imp 121 5248
imp 4140 5249
= 113 308
imp 5251 89
all 5252
imp 5253 89
+ 870 1
* 308 5
= 5255 5256
imp 5257 89
all 5258
imp 5259 89
imp 108 5260
imp 5254 5261
all 5262
spec 157 1 3088
spec 156 244 5264
spec 5263 5 5265
spec 5250 17 5266
imp 3352 1314
imp 4450 191
imp 5269 89
imp 5268 5270
imp 5271 89
= 8 347
imp 5273 89
all 5274
imp 5275 89
imp 5272 5276
= 25 308
imp 5278 89
all 5279
imp 5280 89
imp 5281 5273
= 4460 17
imp 5283 89
all 5284
imp 5285 89
imp 5286 191
imp 5287 89
imp 5282 5288
imp 5289 89
= 8 308
imp 5291 89
all 5292
imp 5293 89
imp 5290 5294
all 5295
spec 2803 244 3088
spec 5296 242 5297
spec 5277 1 5298
mp 4134 5299 3088
mp 5243 5267 5300
imp 3718 1226
imp 5302 89
imp 5303 89
imp 262 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 4514 2293
imp 5313 89
imp 5314 89
imp 2377 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 267 3772
all 5324
all 5325
= 232 311
imp 5327 89
all 5328
imp 5329 89
+ 316 112
= 17 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
imp 5330 5336
imp 5337 89
imp 5338 89
imp 5326 5339
imp 5340 89
imp 5341 89
imp 262 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5350 121
imp 5323 5351
imp 4722 2865
imp 5353 89
imp 5354 89
imp 1393 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
* 5 1328
s 5364
+ 5365 1
= 5366 288
imp 5367 89
all 5368
imp 5369 89
+ 293 5364
= 127 5371
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 5370 5376
imp 5377 89
imp 282 5378
imp 1669 5379
all 5380
all 5381
= 232 1675
imp 5383 89
all 5384
imp 5385 89
+ 1680 112
= 17 5387
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
imp 5386 5392
imp 5393 89
imp 5394 89
imp 5382 5395
imp 5396 89
imp 5397 89
imp 262 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 5406 108
imp 5363 5407
all 5408
spec 5409 5 3088
spec 5352 17 5410
mp 3715 5411 3088
mp 5312 5412 3088
mp 241 5301 5413
mp 5211 5240 5414
= 5237 112
= 5202 1
imp 5417 5221
spec 110 5237 3088
spec 5418 112 5419
= 1 127
= 127 1
* 17 244
= 1 5202
* 635 1
* 1 635
= 5425 5426
spec 66 244 3088
spec 5427 17 5428
refl 5237
law 5430
subst 5424 5237 5423 5429 5431
= 169 1673
imp 5433 89
all 5434
imp 5435 89
imp 5436 3067
all 5437
all 5438
s 348
* 5440 5
s 5441
= 2317 5442
imp 5443 89
all 5444
imp 5445 89
* 1 5442
+ 5447 244
= 17 5448
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 5446 5453
imp 5454 89
imp 5455 89
imp 5439 5456
imp 5457 89
imp 5458 89
imp 262 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
= 2317 311
imp 5468 89
all 5469
imp 5470 89
+ 316 244
= 17 5472
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
imp 5471 5477
imp 5478 89
imp 5479 89
imp 5326 5480
imp 5481 89
imp 5482 89
imp 262 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 2041 3772
all 5492
all 5493
= 232 2047
imp 5495 89
all 5496
imp 5497 89
+ 2052 112
= 17 5499
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
imp 5498 5504
imp 5505 89
imp 5506 89
imp 5494 5507
imp 5508 89
imp 5509 89
imp 262 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
* 112 635
= 1 5519
imp 5518 5520
imp 5491 5521
imp 5382 1689
imp 5523 89
imp 5524 89
imp 262 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 1745 5379
all 5534
all 5535
= 232 1751
imp 5537 89
all 5538
imp 5539 89
+ 1756 112
= 17 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
imp 5540 5546
imp 5547 89
imp 5548 89
imp 5536 5549
imp 5550 89
imp 5551 89
imp 262 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
= 1 687
imp 5560 5561
imp 5533 5562
all 5563
* 5 1357
s 5565
+ 5566 1
= 5567 288
imp 5568 89
all 5569
imp 5570 89
+ 293 5565
= 127 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
imp 5571 5577
imp 5578 89
imp 282 5579
imp 686 5580
all 5581
all 5582
imp 5583 1588
imp 5584 89
imp 5585 89
imp 262 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 2825 5580
all 5595
all 5596
imp 5597 2844
imp 5598 89
imp 5599 89
imp 262 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
= 1 2902
imp 5608 5609
imp 5594 5610
all 5611
all 5612
spec 2862 244 3088
spec 5613 242 5614
spec 5564 17 5615
spec 5522 112 5616
mp 5312 5617 3088
mp 5467 5618 3088
subst 5422 5423 5237 5432 5619
refl 112
law 5621
subst 5421 112 5237 5620 5622
mp 5416 5420 5623
mp 5207 5415 5624
mp 4161 5201 5625
mp 2638 3088 5626
intro 5627
gen 5628
mp 4136 4155 5629
intro 5630
dne 5631
mp 132 3088 5632
intro 5633
gen 5634
mp 4078 4125 5635
intro 5636
dne 5637
mp 117 3088 5638
intro 5639
gen 5640
mp 4071 4076 5641
intro 5642
dne 5643
intro 5644
intro 5645
gen 5646
gen 5647
intro 5648
gen 5649
mp 3929 4069 5650
gen 5651
mp 2882 3818 5652
intro 5653
* 127 244
s 5655
+ 5656 1
= 5657 2830
imp 5658 89
all 5659
imp 5660 89
+ 2835 5655
= 17 5662
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
imp 5661 5667
imp 5668 89
imp 5669 89
imp 2828 5670
imp 5671 89
imp 5672 89
imp 262 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
= 169 348
imp 5682 89
all 5683
imp 5684 89
imp 5685 2917
all 5686
all 5687
s 383
* 5689 5
s 5690
= 346 5691
imp 5692 89
all 5693
imp 5694 89
* 1 5691
+ 5696 127
= 17 5697
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 5695 5702
imp 5703 89
imp 5704 89
imp 5688 5705
imp 5706 89
imp 5707 89
imp 262 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
= 232 5691
imp 5717 89
all 5718
imp 5719 89
+ 5696 112
= 17 5721
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
imp 5720 5726
imp 5727 89
imp 5728 89
imp 5688 5729
imp 5730 89
imp 5731 89
imp 262 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 104
imp 5716 5741
imp 3822 2986
all 5743
all 5744
imp 5745 3842
imp 5746 89
imp 5747 89
imp 262 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
= 232 3828
imp 5757 89
all 5758
imp 5759 89
+ 3833 112
= 17 5761
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 5760 5766
imp 5767 89
imp 5768 89
imp 5745 5769
imp 5770 89
imp 5771 89
imp 262 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 104
imp 5756 5781
all 5782
imp 3070 1588
imp 5784 89
imp 5785 89
imp 262 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 3081 104
imp 5794 5795
all 5796
all 5797
spec 2820 112 3088
spec 5798 168 5799
spec 5783 1 5800
spec 5742 2856 5801
mp 2855 5802 3088
s 5519
+ 5804 1
= 5805 5691
imp 5806 89
all 5807
imp 5808 89
+ 5696 5519
= 17 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 5809 5815
imp 5816 89
imp 5817 89
imp 5688 5818
imp 5819 89
imp 5820 89
imp 262 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 2931 5829
imp 634 2986
all 5831
all 5832
* 112 347
s 5834
+ 5835 1
= 5836 657
imp 5837 89
all 5838
imp 5839 89
+ 662 5834
= 17 5841
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
imp 5840 5846
imp 5847 89
imp 5848 89
imp 5833 5849
imp 5850 89
imp 5851 89
imp 262 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 3175 5860
all 5861
spec 2529 112 3088
spec 5862 17 5863
spec 5830 5 5864
mp 2815 5865 3088
mp 5681 5803 5866
intro 5867
intro 5868
gen 5869
gen 5870
gen 5871
gen 5872
mp 2863 5654 5873
intro 5874
= 346 2830
imp 5876 89
all 5877
imp 5878 89
+ 2835 127
= 17 5880
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 5879 5885
imp 5886 89
imp 5887 89
imp 2828 5888
imp 5889 89
imp 5890 89
imp 262 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 2855 104
imp 5899 5900
all 5901
all 5902
imp 2819 5903
all 5904
imp 3974 1480
imp 5906 89
imp 5907 89
imp 262 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 3985 104
imp 5916 5917
all 5918
all 5919
ind 2819
spec 4010 5 4011
mp 5916 5922 3088
subst 3991 51 1 4016 5923
intro 5924
intro 5925
gen 5926
gen 5927
mp 5920 5921 5928
* 1 127
= 17 5930
imp 5931 89
imp 2931 5932
imp 5933 89
imp 5934 89
all 5935
* 1 242
= 5 5937
imp 5938 89
imp 3013 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5740 5944
imp 5833 671
imp 5946 89
imp 5947 89
imp 262 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
* 1 244
= 5 5957
imp 5958 89
imp 3081 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5956 5964
all 5965
spec 743 112 3088
spec 5966 17 5967
spec 5945 5 5968
mp 5899 5969 3088
= 17 5937
imp 5971 89
imp 3013 5972
imp 5973 89
imp 5974 89
all 5975
imp 3742 5959
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 5780 5981
imp 634 3067
all 5983
all 5984
imp 5985 671
imp 5986 89
imp 5987 89
imp 262 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
= 5 5426
imp 5997 89
imp 3786 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
imp 5996 6003
all 6004
spec 743 127 3088
spec 6005 112 6006
spec 5982 5 6007
mp 5716 6008 3088
= 112 17
= 5423 1
= 1 112
mp 5971 3088 3088
intro 6013
intro 6014
mp 5973 3088 6015
intro 6016
dne 6017
refl 17
law 6019
subst 6012 17 5937 6018 6020
= 5423 5957
imp 2989 1261
imp 6023 89
imp 6024 89
imp 262 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 3742 3991
imp 5312 6034
imp 5326 1933
imp 6036 89
imp 6037 89
imp 262 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
imp 5350 104
imp 6046 6047
all 6048
spec 6049 5 3088
spec 6035 1 6050
= 112 2469
imp 6052 89
imp 6033 6053
mp 6033 3088 3088
intro 6055
intro 6056
mp 6054 3088 6057
intro 6058
dne 6059
mp 6033 6051 6060
mp 3013 3088 3088
intro 6062
intro 6063
mp 5973 3088 6064
intro 6065
dne 6066
mp 3013 6061 6067
refl 2469
law 6069
subst 6022 5 1 6068 6070
subst 6011 5937 17 6021 6071
mp 6052 3088 3088
intro 6073
intro 6074
mp 6054 3088 6075
intro 6076
dne 6077
subst 5422 2469 17 6072 6078
mp 6010 3088 6079
intro 6080
gen 6081
mp 5976 6009 6082
intro 6083
dne 6084
mp 37 3088 6085
intro 6086
gen 6087
mp 5936 5970 6088
intro 6089
dne 6090
intro 6091
intro 6092
gen 6093
gen 6094
intro 6095
gen 6096
mp 5905 5929 6097
gen 6098
mp 2821 5875 6099
intro 6100
imp 117 89
= 13 17
spec 838 5 3088
+ 5 17
= 6105 1
mp 2536 3088 3088
intro 6107
intro 6108
mp 2539 3088 6109
intro 6110
dne 6111
imp 3147 885
spec 206 17 3088
spec 6113 5 6114
mp 6102 6115 3088
mp 241 6112 6116
spec 15 1 3088
spec 14 5 6118
subst 6106 8 17 6117 6119
mp 6103 6104 6120
intro 6121
mp 840 3088 6122
intro 6123
mp 2537 3088 3088
intro 6125
intro 6126
mp 2539 3088 6127
intro 6128
dne 6129
mp 117 6130 3088
subst 3995 1 0 6131 4015
spec 97 17 3088
subst 885 0 1 6132 6133
mp 840 3088 6134
intro 6135
mp 6102 6124 6136
intro 6137
dne 6138
intro 6139
gen 6140
gen 6141
gen 6142
mp 2804 6101 6143
intro 6144
imp 1244 3002
imp 6146 89
imp 6147 89
imp 262 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
all 6157
spec 1208 112 3088
= 112 69
imp 2291 89
all 6161
= 3204 17
imp 6163 89
all 6164
imp 6165 89
imp 6166 191
= 243 263
imp 3250 419
imp 6169 89
imp 6170 89
imp 6168 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 4140 6185
imp 6186 89
imp 6167 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
spec 2165 242 3088
spec 6192 127 6193
= 127 870
+ 635 51
= 3204 6196
imp 6197 89
all 6198
imp 6199 89
imp 6200 191
+ 6196 1
= 6202 347
imp 6203 89
all 6204
imp 6205 89
+ 2653 112
= 6207 263
imp 4772 416
imp 6209 89
imp 6210 89
imp 3250 6211
imp 6212 89
imp 6213 89
imp 6208 6214
imp 6215 89
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6206 6228
imp 6229 89
imp 6201 6230
imp 6231 89
imp 6232 89
all 6233
= 3441 17
imp 6235 89
all 6236
imp 6237 89
imp 6238 191
= 243 1365
imp 3489 419
imp 6241 89
imp 6242 89
imp 6240 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 5281 6257
imp 6258 89
imp 6239 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
spec 2165 244 3088
spec 6264 5168 6265
* 127 112
= 242 6267
= 244 1
* 383 17
* 6270 1
* 1245 112
* 6272 5
= 6273 1
* 1 383
* 17 6275
* 5 1245
* 112 6277
= 6278 1
* 5 127
* 17 6280
* 242 127
= 1 6282
* 242 1
* 17 242
* 112 6285
= 6284 6286
imp 3346 1623
imp 3378 1706
imp 6289 89
imp 6290 89
imp 3250 6291
imp 6292 89
imp 6293 89
imp 3354 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 3352 6308
imp 6309 89
imp 6288 6310
imp 6311 89
imp 4526 89
imp 4514 6313
imp 6314 89
imp 6315 89
imp 2377 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 4722 4310
imp 6325 89
imp 6326 89
imp 1393 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
= 2317 1675
imp 6336 89
all 6337
imp 6338 89
+ 1680 244
= 17 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 6339 6345
imp 6346 89
imp 6347 89
imp 1672 6348
imp 6349 89
imp 6350 89
imp 262 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
= 127 814
imp 3537 6360
imp 6359 6361
imp 6335 6362
imp 4963 4432
imp 6364 89
imp 6365 89
imp 3378 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 4514 4526
imp 2377 6375
imp 6374 6376
all 6377
= 4980 1365
imp 6379 89
all 6380
imp 6381 89
imp 6382 191
+ 1365 1
= 6384 1328
imp 6385 89
all 6386
imp 6387 89
+ 1320 112
= 6389 3215
= 346 4796
imp 6391 89
all 6392
imp 6393 89
+ 4801 127
= 17 6395
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
imp 6394 6400
imp 6401 89
imp 6402 89
imp 4793 6403
imp 6404 89
imp 6405 89
imp 262 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 416
imp 6415 89
imp 6416 89
imp 5026 6417
imp 6418 89
imp 6419 89
imp 6390 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6388 6434
imp 6435 89
imp 6383 6436
imp 6437 89
imp 6438 2293
imp 6439 89
imp 6440 89
imp 3513 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 4722 2216
imp 1393 6450
imp 6449 6451
all 6452
all 6453
+ 3223 1
= 6455 244
imp 6456 89
all 6457
imp 6458 89
imp 6459 191
= 1313 1357
imp 6461 89
all 6462
imp 6463 89
= 1318 3454
v n22
= 169 6466
imp 6467 89
all 6468
imp 6469 89
imp 6470 302
all 6471
all 6472
s 4786
* 6474 5
s 6475
= 307 6476
imp 6477 89
all 6478
imp 6479 89
* 1 6476
+ 6481 242
= 17 6482
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 6480 6487
imp 6488 89
imp 6489 89
imp 6473 6490
imp 6491 89
imp 6492 89
imp 262 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 2270
imp 6502 89
imp 6503 89
imp 6465 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 6464 6518
imp 6519 89
imp 6460 6520
imp 6521 89
imp 6522 2293
imp 6523 89
imp 6524 89
imp 375 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
= 4773 127
imp 6534 89
all 6535
imp 6536 89
imp 6537 191
= 128 1365
imp 6539 89
all 6540
imp 6541 89
= 1629 1320
imp 4821 2194
imp 6544 89
imp 6545 89
imp 6543 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6542 6560
imp 6561 89
imp 6538 6562
imp 6563 89
imp 6564 2216
imp 2190 6565
imp 6533 6566
all 6567
all 6568
all 6569
spec 2311 635 3088
spec 6570 244 6571
spec 6454 112 6572
spec 6378 17 6573
spec 6363 5 6574
mp 6324 6575 3088
mp 336 6576 3088
mp 6312 6577 3088
subst 5421 112 69 6578 5622
* 242 870
= 6580 1
* 17 127
* 5 6582
= 1 6286
= 6286 1
* 4156 127
* 4166 1
* 17 814
= 6587 6588
* 148 1
* 112 59
= 6590 6591
all 6592
spec 86 5 3088
spec 6593 17 6594
spec 6589 127 6595
* 69 127
* 870 242
= 6598 5937
= 814 733
spec 66 17 3088
spec 6600 5 6601
refl 6597
law 6603
subst 6599 69 4156 6602 6604
= 1 6598
* 870 1
* 112 70
= 6607 6608
* 127 5
* 6610 1
* 127 59
= 6611 6612
all 6613
spec 86 17 3088
spec 6614 5 6615
spec 6609 127 6616
subst 6606 6597 6281 6617 6604
subst 6585 6597 6586 6605 6618
subst 6585 6586 6583 6596 6619
refl 6281
law 6621
subst 6584 6281 6583 6620 6622
* 127 4156
* 242 4166
= 6625 1
* 5 146
* 242 112
* 17 6628
= 6629 70
= 6284 5937
spec 66 127 3088
spec 6631 17 6632
refl 6627
law 6634
subst 6630 146 6582 6633 6635
* 6280 17
* 6285 1
* 17 6284
= 6638 6639
spec 6593 127 6594
spec 6640 17 6641
* 6610 17
* 242 17
* 6644 112
= 6645 733
spec 6631 5 6632
refl 6643
law 6648
subst 6646 6610 6280 6647 6649
= 1 6645
* 6644 1
* 242 70
= 6652 6653
* 244 5
* 6655 1
* 244 59
= 6656 6657
all 6658
spec 86 127 3088
spec 6659 5 6660
spec 6654 17 6661
subst 6651 6643 6624 6662 6649
subst 6626 6643 6637 6650 6663
subst 6626 6637 6627 6642 6664
subst 6626 6627 6583 6636 6665
= 6580 6284
* 127 69
refl 6668
law 6669
subst 6667 69 4156 6602 6670
subst 6581 6624 6583 6666 6671
subst 6581 6583 6281 6623 6672
subst 6287 69 112 6579 6673
refl 6267
law 6675
subst 6283 6267 6281 6674 6676
= 6278 814
+ 244 127
= 6679 635
imp 3352 6680
imp 4450 1311
imp 6682 89
imp 6681 6683
imp 6684 89
= 3204 1245
imp 6686 89
all 6687
imp 6688 89
imp 6689 191
= 1306 347
imp 6691 89
all 6692
imp 6693 89
+ 1673 112
= 6695 263
= 169 3462
imp 6697 89
all 6698
imp 6699 89
imp 6700 302
all 6701
all 6702
s 1329
* 6704 5
s 6705
= 346 6706
imp 6707 89
all 6708
imp 6709 89
* 1 6706
+ 6711 127
= 17 6712
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
imp 6710 6717
imp 6718 89
imp 6719 89
imp 6703 6720
imp 6721 89
imp 6722 89
imp 262 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
imp 6731 416
imp 6732 89
imp 6733 89
imp 3250 6734
imp 6735 89
imp 6736 89
imp 6696 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6694 6751
imp 6752 89
imp 6690 6753
imp 6754 89
imp 3445 2577
imp 3513 2584
imp 6757 89
imp 6758 89
imp 3489 6759
imp 6760 89
imp 6761 89
imp 3453 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 3451 6776
imp 6777 89
imp 6756 6778
imp 6779 89
= 3441 348
imp 6781 89
all 6782
imp 6783 89
imp 6784 1623
= 3204 308
imp 6786 89
all 6787
imp 6788 89
+ 1638 112
= 6790 1365
= 169 3606
imp 6792 89
all 6793
imp 6794 89
imp 6795 302
all 6796
all 6797
s 3223
* 6799 5
s 6800
= 346 6801
imp 6802 89
all 6803
imp 6804 89
* 1 6801
+ 6806 127
= 17 6807
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
imp 6805 6812
imp 6813 89
imp 6814 89
imp 6798 6815
imp 6816 89
imp 6817 89
imp 262 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 1706
imp 6827 89
imp 6828 89
imp 3489 6829
imp 6830 89
imp 6831 89
imp 6791 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 6789 6846
imp 6847 89
imp 6785 6848
imp 6849 89
imp 3451 3349
imp 4658 191
imp 6852 89
imp 6851 6853
imp 6854 89
= 6277 70
imp 6855 6856
imp 6850 6857
imp 6780 6858
imp 4458 2883
imp 4490 3318
imp 6861 89
imp 6862 89
imp 3633 6863
imp 6864 89
imp 6865 89
imp 4466 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 4464 6880
imp 6881 89
imp 6860 6882
imp 6883 89
= 3587 309
imp 6885 89
all 6886
imp 6887 89
imp 6888 1623
= 3441 337
imp 6890 89
all 6891
imp 6892 89
+ 1366 112
= 6894 1328
= 169 4551
imp 6896 89
all 6897
imp 6898 89
imp 6899 302
all 6900
all 6901
s 3462
* 6903 5
s 6904
= 346 6905
imp 6906 89
all 6907
imp 6908 89
* 1 6905
+ 6910 127
= 17 6911
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
imp 6909 6916
imp 6917 89
imp 6918 89
imp 6902 6919
imp 6920 89
imp 6921 89
imp 262 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
all 6928
imp 6929 89
imp 6930 1706
imp 6931 89
imp 6932 89
imp 3633 6933
imp 6934 89
imp 6935 89
imp 6895 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
imp 6893 6950
imp 6951 89
imp 6889 6952
imp 6953 89
imp 4464 3448
imp 4899 191
imp 6956 89
imp 6955 6957
imp 6958 89
* 5 348
= 6960 814
imp 6959 6961
imp 6954 6962
imp 6884 6963
all 6964
imp 4666 2577
imp 4698 2584
imp 6967 89
imp 6968 89
imp 4578 6969
imp 6970 89
imp 6971 89
imp 4674 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 4672 6986
imp 6987 89
imp 6966 6988
imp 6989 89
= 4530 1673
imp 6991 89
all 6992
imp 6993 89
imp 6994 1623
= 3587 263
imp 6996 89
all 6997
imp 6998 89
+ 1329 112
= 7000 1357
= 169 4794
imp 7002 89
all 7003
imp 7004 89
imp 7005 302
all 7006
all 7007
s 3606
* 7009 5
s 7010
= 346 7011
imp 7012 89
all 7013
imp 7014 89
* 1 7011
+ 7016 127
= 17 7017
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 7015 7022
imp 7023 89
imp 7024 89
imp 7008 7025
imp 7026 89
imp 7027 89
imp 262 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 7036 1706
imp 7037 89
imp 7038 89
imp 4578 7039
imp 7040 89
imp 7041 89
imp 7001 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 6999 7056
imp 7057 89
imp 6995 7058
imp 7059 89
imp 4672 4461
= 4909 337
imp 7062 89
all 7063
imp 7064 89
imp 7065 191
imp 7066 89
imp 7061 7067
imp 7068 89
* 5 309
= 7070 70
imp 7069 7071
imp 7060 7072
imp 6990 7073
all 7074
all 7075
imp 6537 2577
imp 4821 2587
imp 7078 89
imp 7079 89
imp 6543 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 6542 7094
imp 7095 89
imp 7077 7096
imp 7097 89
= 4773 345
imp 7099 89
all 7100
imp 7101 89
imp 7102 1623
= 346 1365
imp 7104 89
all 7105
imp 7106 89
= 1740 1320
imp 4821 2612
imp 7109 89
imp 7110 89
imp 7108 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 7107 7125
imp 7126 89
imp 7103 7127
imp 7128 89
= 113 263
imp 6542 7130
= 6384 127
imp 7132 89
all 7133
imp 7134 89
imp 7135 191
imp 7136 89
imp 7131 7137
imp 7138 89
imp 7139 2644
imp 7129 7140
imp 7098 7141
all 7142
all 7143
all 7144
spec 2651 635 3088
spec 7145 244 7146
spec 7076 5 7147
spec 6965 1 7148
spec 6859 127 7149
mp 6312 7150 3088
= 3441 5
imp 7152 89
all 7153
imp 7154 89
imp 7155 1623
= 1212 1365
imp 1272 1706
imp 7158 89
imp 7159 89
imp 3489 7160
imp 7161 89
imp 7162 89
imp 7157 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 5294 7177
imp 7178 89
imp 7156 7179
imp 7180 89
= 6196 1
+ 51 244
= 1 1245
= 1245 1
+ 1 635
= 3348 7186
spec 15 244 3088
spec 7187 51 7188
= 1 6196
+ 635 0
s 7191
= 7192 193
add0 244
law 7194
refl 5183
law 7196
subst 7193 5182 244 7195 7197
addS 244 0
law 7199
subst 7182 5183 383 7198 7200
refl 2690
law 7202
subst 7190 2690 383 7201 7203
subst 7185 2690 7183 7189 7204
refl 383
law 7206
subst 7184 383 7183 7205 7207
subst 7182 7183 383 7208 7189
subst 7181 2690 383 7209 3088
mp 6755 7151 7210
mp 6685 7211 3088
refl 6276
law 7213
subst 6678 6275 6280 7212 7214
subst 6279 6281 6267 6677 7215
* 1 17
* 1 5423
+ 7217 7218
= 1 6278
+ 1 5957
* 17 7221
+ 5 636
* 112 7223
= 7224 1
* 17 5957
+ 70 7226
* 112 636
+ 148 7228
= 7229 1
+ 7217 7226
+ 2856 7228
+ 2856 1
= 7232 7233
= 7228 1
* 7217 244
* 2856 1
* 5 814
= 7237 7238
spec 86 1 3088
spec 85 17 7240
spec 7239 244 7241
* 70 244
* 148 635
= 7244 5426
spec 6600 1 6601
refl 7243
law 7247
subst 7245 70 7217 7246 7248
= 1 7244
spec 6614 1 6615
spec 6592 244 7251
subst 7250 7243 7226 7252 7248
subst 7235 7243 7236 7249 7253
subst 7235 7236 7218 7242 7254
refl 7231
law 7256
subst 7234 7226 7218 7255 7257
+ 1 7228
= 7229 7259
refl 7227
law 7261
subst 7260 70 7217 7246 7262
subst 7230 7231 7219 7258 7263
* 112 8
+ 148 814
= 7265 7266
* 127 8
* 127 1
+ 6610 7269
= 7268 7270
all 7271
spec 74 17 3088
spec 7272 1 7273
spec 7267 5957 7274
subst 7225 7227 7219 7264 7275
= 6277 1
* 1 7183
+ 51 635
* 5 7279
= 7280 1
+ 52 5957
* 5 51
+ 7283 636
+ 1 636
= 7284 7285
spec 53 1 3088
refl 7282
law 7288
subst 7286 52 1 7287 7289
* 5 602
+ 7283 59
= 7291 7292
spec 74 1 3088
spec 73 51 7294
spec 7293 244 7295
subst 7281 7282 7221 7290 7296
= 6277 59
refl 6275
law 7299
subst 7298 383 7183 7205 7300
subst 7277 7278 7221 7297 7301
subst 6678 6275 7221 7302 7214
subst 6279 7222 7219 7276 7303
subst 7220 6276 7219 7304 7214
+ 17 5423
* 7306 1
+ 112 5519
* 7308 5
= 7309 1
* 5423 1
+ 70 7311
* 5519 5
+ 148 7313
= 7314 1
+ 7217 7311
+ 2856 7313
= 7317 7233
= 7313 1
* 244 1
* 17 7320
* 635 5
* 112 7322
= 7323 814
spec 5427 1 5428
refl 7321
law 7326
subst 7324 7320 5957 7325 7327
* 5519 1
* 112 5425
= 7329 7330
spec 6614 244 6615
spec 7331 1 7332
subst 7319 7321 7226 7328 7333
subst 7319 7226 7218 7255 7334
refl 7316
law 7336
subst 7318 7311 7218 7335 7337
+ 1 7313
= 7314 7339
refl 7312
law 7341
subst 7340 70 7217 7246 7342
subst 7315 7316 7219 7338 7343
* 7308 1
+ 814 7329
= 7345 7346
+ 127 5
* 7348 1
+ 7269 59
= 7349 7350
all 7351
spec 80 17 3088
spec 7352 5423 7353
spec 7347 1 7354
subst 7310 7312 7219 7344 7355
= 6273 64
= 6272 1
* 7183 17
* 7279 112
= 7360 1
* 51 17
+ 7362 5237
* 51 112
+ 7364 5202
= 7365 1
+ 17 5237
+ 112 5202
= 7368 113
refl 7367
law 7370
subst 7369 5237 5423 5429 7371
+ 1 5202
= 7365 7373
spec 56 17 3088
refl 7363
law 7376
subst 7374 7362 17 7375 7377
subst 7366 7367 7306 7372 7378
* 7279 1
+ 55 5425
= 7380 7381
+ 51 5
* 7383 1
+ 55 59
= 7384 7385
all 7386
spec 80 51 3088
spec 7387 244 7388
spec 7382 17 7389
subst 7361 7363 7306 7379 7390
= 6272 733
refl 6270
law 7393
subst 7392 383 7183 7205 7394
subst 7358 7359 7306 7391 7395
refl 6271
law 7397
subst 7357 6270 7306 7396 7398
subst 6274 7307 7219 7356 7399
subst 6274 7219 6276 7305 7400
subst 6274 6276 6267 7216 7401
= 169 4246
imp 7403 89
all 7404
imp 7405 89
imp 7406 302
all 7407
all 7408
* 309 242
s 7410
+ 7411 1
s 2701
* 7413 5
s 7414
= 7412 7415
imp 7416 89
all 7417
imp 7418 89
* 1 7415
+ 7420 7410
= 17 7421
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
imp 7419 7426
imp 7427 89
imp 7428 89
imp 7409 7429
imp 7430 89
imp 7431 89
imp 262 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
* 1673 244
s 7441
+ 7442 1
= 7443 4210
imp 7444 89
all 7445
imp 7446 89
+ 4215 7441
= 17 7448
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
imp 7447 7453
imp 7454 89
imp 7455 89
imp 4207 7456
imp 7457 89
imp 7458 89
imp 262 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
* 6272 1
= 244 7468
imp 4308 7469
imp 7467 7470
imp 4651 7471
= 308 59
imp 7473 89
imp 4881 7474
imp 7475 89
imp 7476 89
imp 4772 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 7482 89
all 7483
imp 7484 89
imp 4430 4431
imp 4357 7486
imp 7485 7487
all 7488
= 4980 2712
imp 7490 89
all 7491
imp 7492 89
imp 7493 191
+ 2712 1
= 7495 1328
imp 7496 89
all 7497
imp 7498 89
+ 4378 112
= 7500 3215
+ 4786 51
= 169 7502
imp 7503 89
all 7504
imp 7505 89
imp 7506 302
all 7507
all 7508
s 4579
* 7510 5
s 7511
= 346 7512
imp 7513 89
all 7514
imp 7515 89
* 1 7512
+ 7517 127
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
imp 262 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 7537 416
imp 7538 89
imp 7539 89
imp 5026 7540
imp 7541 89
imp 7542 89
imp 7501 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7499 7557
imp 7558 89
imp 7494 7559
imp 7560 89
imp 7561 2293
imp 7562 89
imp 7563 89
imp 4284 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
imp 4638 2216
imp 2740 7573
imp 7572 7574
all 7575
all 7576
spec 6570 2690 6571
spec 7577 242 7578
spec 7489 6270 7579
spec 7472 1 7580
mp 4443 7581 3088
imp 1009 302
all 7583
all 7584
s 2568
= 7443 7586
imp 7587 89
all 7588
imp 7589 89
* 1 7586
+ 7591 7441
= 17 7592
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
imp 7590 7597
imp 7598 89
imp 7599 89
imp 7585 7600
imp 7601 89
imp 7602 89
imp 262 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
subst 7190 2690 7183 7189 7203
subst 7185 7183 2690 7612 7205
imp 1672 5395
imp 7614 89
imp 7615 89
imp 262 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
* 1673 112
s 7625
+ 7626 1
= 7627 1751
imp 7628 89
all 7629
imp 7630 89
+ 1756 7625
= 17 7632
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
imp 7631 7637
imp 7638 89
imp 7639 89
imp 1748 7640
imp 7641 89
imp 7642 89
imp 262 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 7624 7651
spec 1204 244 3088
spec 7652 17 7653
mp 336 7654 3088
subst 7611 383 2690 7613 7655
mp 7440 7582 7656
mp 6232 7657 3088
subst 6269 6271 6267 7402 7658
mp 6268 3088 7659
intro 7660
gen 7661
mp 6234 6266 7662
intro 7663
dne 7664
mp 6195 3088 7665
intro 7666
gen 7667
mp 6162 6194 7668
intro 7669
dne 7670
mp 6160 3088 7671
intro 7672
gen 7673
mp 6158 6159 7674
intro 7675
dne 7676
intro 7677
intro 7678
intro 7679
gen 7680
gen 7681
gen 7682
gen 7683
gen 7684
mp 2800 6145 7685
intro 7686
imp 1622 89
* 17 231
+ 2643 7689
+ 70 7689
= 7690 7691
* 17 345
+ 7693 1
+ 148 1
= 7694 7695
= 7693 148
imp 7696 7697
* 112 306
+ 7699 1
= 7700 8
= 7699 5
imp 7701 7702
all 7703
spec 40 2643 3088
spec 7704 70 7705
spec 7698 7689 7706
* 112 345
+ 7693 7708
= 7709 1
* 18 231
+ 112 17
* 7712 345
= 7713 1
* 345 17
* 193 112
+ 148 7708
= 7716 7717
= 1 242
= 1 7348
mp 2634 3088 3088
intro 7721
intro 7722
mp 2641 3088 7723
intro 7724
dne 7725
= 2317 5
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
imp 7731 3555
spec 1525 127 3088
spec 7732 112 7733
mp 7688 7734 3088
mp 1628 7726 7735
refl 113
law 7737
subst 7720 113 127 7736 7738
refl 127
law 7740
subst 7719 127 113 7739 7741
s 7348
* 7743 112
= 7744 1
+ 17 4166
+ 7217 7746
= 1 7717
= 7717 1
+ 7217 7689
+ 2856 7708
= 7751 7233
= 7708 1
+ 51 112
* 17 7754
+ 51 127
* 112 7756
= 7757 1
* 17 51
+ 7759 4166
* 112 51
+ 7761 5224
+ 1 5224
= 7762 7763
spec 53 17 3088
refl 7760
law 7766
subst 7764 7759 17 7765 7767
* 112 602
+ 7761 814
= 7769 7770
spec 7272 51 7273
spec 7771 112 7772
subst 7758 7760 7746 7768 7773
= 7708 814
= 345 1
+ 112 51
+ 1 127
= 128 7778
spec 15 112 3088
spec 7779 51 7780
+ 127 51
= 1 7782
= 7782 1
+ 112 0
s 7785
+ 127 0
s 7787
= 7788 193
add0 112
law 7790
refl 7786
law 7792
subst 7789 7785 112 7791 7793
addS 112 0
law 7795
subst 7784 7786 231 7794 7796
refl 7777
law 7798
subst 7783 7777 231 7797 7799
subst 7776 7777 7754 7781 7800
refl 7689
law 7802
subst 7775 231 7754 7801 7803
subst 7753 7755 7746 7774 7804
refl 7750
law 7806
subst 7752 7689 7746 7805 7807
+ 1 7708
= 7717 7809
refl 7691
law 7811
subst 7810 70 7217 7246 7812
subst 7749 7750 7747 7808 7813
subst 7748 7691 7747 7814 7812
+ 1 112
+ 51 7816
* 7817 17
+ 5 127
+ 51 7819
* 7820 112
= 7821 1
+ 7217 4166
+ 17 7823
+ 112 7233
+ 2856 113
= 7825 7826
+ 127 8
+ 5 128
= 7828 7829
all 7830
spec 34 17 3088
spec 7831 7217 7832
spec 7827 4166 7833
* 7816 17
+ 7362 7835
* 7819 112
+ 7364 7837
= 7838 1
+ 17 7835
+ 112 7837
= 7841 113
= 7837 1
+ 7217 870
+ 2856 6267
= 7845 7233
= 7269 5930
spec 66 112 3088
spec 7847 17 7848
refl 7844
law 7850
subst 7846 870 4166 7849 7851
* 7819 1
+ 59 7269
= 7853 7854
spec 80 1 3088
spec 79 112 7856
spec 7855 17 7857
subst 7843 7844 7823 7852 7858
refl 7840
law 7860
subst 7842 7835 7823 7859 7861
+ 1 7837
= 7838 7863
refl 7836
law 7865
subst 7864 7362 17 7375 7866
subst 7839 7840 7824 7862 7867
* 7820 1
+ 55 7853
= 7869 7870
spec 7387 7816 7388
spec 7871 17 7872
subst 7822 7836 7824 7868 7873
subst 7822 7824 7747 7834 7874
= 7744 733
s 113
= 7743 1
+ 7816 51
+ 7819 51
= 7880 1
+ 1 7754
+ 5 602
+ 51 8
= 7883 7884
spec 34 1 3088
spec 33 51 7886
spec 7885 112 7887
+ 1 7777
+ 5 7782
= 7890 8
refl 7889
law 7892
subst 7891 7777 7754 7781 7893
+ 7819 1
= 7895 7829
spec 23 1 3088
spec 22 112 7897
spec 7896 51 7898
subst 7881 7889 7882 7894 7899
subst 7881 7882 7817 7888 7900
s 7816
= 1 7880
+ 7816 0
s 7904
+ 7819 0
s 7906
= 7907 193
add0 7816
law 7909
refl 7905
law 7911
subst 7908 7904 7816 7910 7912
addS 7816 0
law 7914
subst 7881 7905 7902 7913 7915
refl 7879
law 7917
subst 7903 7879 7902 7916 7918
= 7743 193
spec 7779 1 7780
refl 7877
law 7922
subst 7920 113 7816 7921 7923
subst 7878 7902 7879 7919 7924
subst 7878 7879 7817 7901 7925
* 7877 17
refl 7927
law 7928
subst 7876 7877 7817 7926 7929
subst 7745 7818 7747 7875 7930
subst 7745 7747 7691 7815 7931
subst 7718 113 127 7742 7932
* 306 112
= 1 7934
= 18 0
imp 1806 7936
+ 244 242
* 59 7938
= 7939 17
imp 7940 89
imp 410 7941
imp 7942 89
imp 7943 89
imp 1776 7944
imp 7945 89
imp 7946 89
imp 1843 7947
imp 7948 89
imp 7949 89
imp 1808 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 456 7964
imp 7965 89
imp 7937 7966
imp 7967 89
+ 5689 1
= 7969 306
imp 7970 89
all 7971
imp 7972 89
imp 7973 191
= 307 383
imp 7975 89
all 7976
imp 7977 89
= 3863 309
= 169 3223
imp 7980 89
all 7981
imp 7982 89
imp 7983 302
all 7984
all 7985
s 1366
* 7987 5
s 7988
= 307 7989
imp 7990 89
all 7991
imp 7992 89
* 1 7989
+ 7994 242
= 17 7995
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
imp 7993 8000
imp 8001 89
imp 8002 89
imp 7986 8003
imp 8004 89
imp 8005 89
imp 262 8006
imp 8007 89
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
imp 8014 3891
imp 8015 89
imp 8016 89
imp 7979 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
imp 7978 8031
imp 8032 89
imp 7974 8033
imp 8034 89
* 1 345
= 7934 8036
imp 8035 8037
imp 3342 8038
+ 3826 1
= 8040 383
imp 8041 89
all 8042
imp 8043 89
imp 8044 191
= 2317 1245
imp 8046 89
all 8047
imp 8048 89
+ 309 112
= 8050 1673
= 307 6706
imp 8052 89
all 8053
imp 8054 89
+ 6711 242
= 17 8056
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
imp 8055 8061
imp 8062 89
imp 8063 89
imp 6703 8064
imp 8065 89
imp 8066 89
imp 262 8067
imp 8068 89
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
= 346 7989
imp 8076 89
all 8077
imp 8078 89
+ 7994 127
= 17 8080
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
imp 8079 8085
imp 8086 89
imp 8087 89
imp 7986 8088
imp 8089 89
imp 8090 89
imp 262 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 8099 416
imp 8100 89
imp 8101 89
imp 8075 8102
imp 8103 89
imp 8104 89
imp 8051 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
imp 8049 8119
imp 8120 89
imp 8045 8121
imp 8122 89
* 1 306
= 384 8124
imp 8123 8125
imp 3440 8126
all 8127
+ 5440 1
= 8129 231
imp 8130 89
all 8131
imp 8132 89
imp 8133 191
= 232 348
imp 8135 89
all 8136
imp 8137 89
= 2036 1638
= 307 6801
imp 8140 89
all 8141
imp 8142 89
+ 6806 242
= 17 8144
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
imp 8143 8149
imp 8150 89
imp 8151 89
imp 6798 8152
imp 8153 89
imp 8154 89
imp 262 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
imp 8163 2075
imp 8164 89
imp 8165 89
imp 8139 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
imp 8138 8180
imp 8181 89
imp 8134 8182
imp 8183 89
= 1246 2569
imp 8184 8185
imp 3586 8186
all 8187
all 8188
spec 2575 127 3088
spec 8189 112 8190
spec 8128 17 8191
spec 8039 18 8192
mp 2608 8193 3088
= 113 0
imp 7973 8195
+ 635 127
* 59 8197
= 8198 17
imp 8199 89
imp 410 8200
imp 8201 89
imp 8202 89
imp 3888 8203
imp 8204 89
imp 8205 89
imp 8014 8206
imp 8207 89
imp 8208 89
imp 7979 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
all 8221
imp 8222 89
imp 7978 8223
imp 8224 89
imp 8196 8225
imp 8226 89
imp 3912 8227
imp 3342 8228
= 1306 383
imp 8230 89
all 8231
imp 8232 89
imp 8233 191
= 2317 635
imp 8235 89
all 8236
imp 8237 89
= 8050 337
imp 1356 8102
imp 8240 89
imp 8241 89
imp 8239 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 8238 8256
imp 8257 89
imp 8234 8258
imp 8259 89
imp 8044 216
imp 8099 1850
imp 8262 89
imp 8263 89
imp 8075 8264
imp 8265 89
imp 8266 89
imp 8051 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
imp 8049 8281
imp 8282 89
imp 8261 8283
imp 8284 89
imp 8260 8285
imp 3440 8286
all 8287
= 3204 231
imp 8289 89
all 8290
imp 8291 89
imp 8292 191
= 232 347
imp 8294 89
all 8295
imp 8296 89
= 2036 263
imp 3250 2075
imp 8299 89
imp 8300 89
imp 8298 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
imp 8297 8315
imp 8316 89
imp 8293 8317
imp 8318 89
imp 8133 216
imp 8163 2134
imp 8321 89
imp 8322 89
imp 8139 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
imp 8138 8337
imp 8338 89
imp 8320 8339
imp 8340 89
imp 8319 8341
imp 3586 8342
all 8343
all 8344
spec 2160 127 3088
spec 8345 112 8346
spec 8288 17 8347
spec 8229 5 8348
mp 2608 8349 3088
mp 2633 8350 3088
mp 7968 8194 8351
refl 7715
law 8353
subst 7935 7715 7711 8352 8354
subst 7714 7715 7691 7933 8355
+ 2856 7746
+ 5 8357
= 1 7713
* 6105 7754
+ 17 112
* 8361 7756
= 8362 1
+ 5 2856
+ 8364 7746
+ 17 6582
+ 8366 1
+ 6582 1
+ 17 8368
= 8367 8369
+ 112 8
= 159 8371
all 8372
spec 23 5 3088
spec 8373 2856 8374
spec 8370 7746 8375
* 5 7754
+ 8377 7755
* 17 7756
+ 8379 7757
= 8380 1
+ 8364 7755
+ 8366 7757
= 8383 8367
refl 8382
law 8385
subst 8384 7755 7746 7774 8386
+ 1 7757
= 8380 8388
= 8379 1
+ 7283 2856
+ 7759 6582
+ 1 6582
= 8392 8393
spec 53 5 3088
refl 8391
law 8396
subst 8394 7283 5 8395 8397
* 17 602
+ 7759 70
= 8399 8400
all 7267
spec 74 5 3088
spec 8402 51 8403
spec 8401 112 8404
subst 8390 8391 8364 8398 8405
refl 8378
law 8407
subst 8389 8377 8364 8406 8408
subst 8381 8382 8365 8387 8409
* 8361 1
+ 70 814
= 8411 8412
* 135 1
+ 814 59
= 8414 8415
all 8416
spec 80 5 3088
spec 8417 17 8418
spec 8413 7754 8419
subst 8363 8378 8365 8410 8420
subst 8363 8365 8358 8376 8421
* 6105 231
* 8361 345
= 8424 8411
refl 8423
law 8426
subst 8425 231 7754 7801 8427
= 7713 8036
= 113 7816
spec 15 17 3088
spec 8430 5 8431
refl 7711
law 8433
subst 8429 18 6105 8432 8434
subst 7714 8423 8360 8428 8435
subst 7714 8360 8358 8422 8436
subst 8359 7711 8358 8437 8434
+ 8364 7689
+ 8366 7708
= 8440 8367
refl 8439
law 8442
subst 8441 7689 7746 7805 8443
= 7709 7809
= 7693 1
= 7693 70
refl 2643
law 8448
subst 8447 231 7754 7801 8449
subst 8446 8377 8364 8406 8450
refl 7690
law 8452
subst 8445 2643 8364 8451 8453
subst 7710 8439 8365 8444 8454
subst 7710 8365 8358 8376 8455
subst 7710 8358 7711 8438 8456
subst 7710 7711 7691 8356 8457
mp 7692 7707 8458
mp 2644 3088 8459
intro 8460
= 7693 64
imp 2401 191
imp 2321 8463
= 1306 17
imp 8465 89
all 8466
imp 8467 89
imp 8468 191
= 25 635
imp 8470 89
all 8471
imp 8472 89
= 243 337
imp 1356 419
imp 8475 89
imp 8476 89
imp 8474 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8473 8491
imp 8492 89
imp 8469 8493
imp 8494 89
imp 8495 191
imp 8468 8496
all 8497
spec 444 127 3088
spec 8498 112 8499
spec 8464 17 8500
mp 1622 8501 3088
mp 2608 8502 3088
subst 6012 17 0 8503 6020
* 0 5
= 8036 8505
imp 3912 191
imp 3857 8507
spec 8498 231 8499
spec 8508 5 8509
= 128 345
imp 8511 89
all 8512
imp 8513 89
= 2323 5
imp 8515 89
all 8516
imp 8517 89
imp 8518 7730
imp 2321 8519
= 1306 5
imp 8521 89
all 8522
imp 8523 89
imp 108 8524
imp 8468 8525
all 8526
spec 125 345 3088
spec 8527 112 8528
spec 8520 231 8529
mp 1622 8530 3088
spec 102 112 3088
mp 8514 8531 8532
mp 1734 8510 8533
mp 2633 8534 3088
subst 3107 5 0 8535 3159
* 0 345
= 8537 1
= 1 8505
spec 49 1 3088
refl 48
law 8541
subst 8539 48 0 8540 8542
* 0 7754
spec 49 7754 3088
= 8537 48
* 0 231
refl 8547
law 8548
subst 8546 231 7754 7801 8549
subst 8538 8544 0 8545 8550
subst 8538 0 48 8543 8551
subst 8506 0 5 8536 8552
subst 8462 0 17 8504 8553
mp 2644 3088 8554
intro 8555
mp 7688 8461 8556
intro 8557
dne 8558
intro 8559
intro 8560
intro 8561
gen 8562
gen 8563
gen 8564
gen 8565
gen 8566
mp 2652 7687 8567
intro 8568
imp 1889 89
imp 3305 89
= 8 242
imp 8572 89
all 8573
imp 8574 89
imp 8571 8575
spec 1525 112 3088
spec 8576 17 8577
mp 8570 8578 3088
= 7715 2643
imp 344 3731
imp 8581 89
imp 8582 89
imp 262 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
spec 1208 127 3088
= 7934 7693
* 383 127
= 8596 7699
imp 410 89
all 8598
spec 1208 17 3088
* 1245 242
* 127 383
= 8601 8602
= 69 193
imp 8604 89
all 8605
= 59 0
imp 8607 89
spec 198 59 3088
= 0 59
imp 752 3182
spec 189 0 3088
spec 8611 59 8612
= 602 148
imp 8614 89
all 8615
imp 8616 89
imp 752 8617
imp 991 8618
spec 759 5 3088
spec 8619 1 8620
imp 7624 752
spec 1884 244 3088
spec 8622 5 8623
mp 1944 8624 3088
mp 748 8621 8625
imp 6156 752
spec 1884 112 3088
spec 8627 1 8628
mp 410 8629 3088
mp 752 8626 8630
mp 756 8613 8631
= 1 69
refl 59
law 8634
subst 8633 59 0 3088 8635
mp 8610 8632 8636
intro 8637
mp 8608 8609 8638
* 348 244
* 242 1245
= 8640 8641
* 8640 193
* 8641 193
= 8643 8644
* 309 635
* 8646 193
* 244 348
* 8648 193
= 8647 8649
= 8646 8648
imp 8650 8651
* 1673 347
* 8653 193
= 8654 221
= 8653 5
imp 8655 8656
all 8657
spec 229 8640 3088
spec 8658 8641 8659
spec 8652 1 8660
* 8646 1
* 8648 1
= 8662 8663
* 8646 870
= 8665 1
* 69 244
* 348 8667
* 8641 69
* 870 635
* 309 8670
= 8671 1
* 348 112
* 309 127
= 8674 1
* 1245 17
* 8676 5
* 8677 242
* 8673 17
* 8679 244
= 8680 1
* 5 6285
* 242 635
* 17 8683
* 5 8684
+ 8682 8685
* 8648 870
= 1 8687
= 8687 1
+ 242 8683
* 8690 4156
* 244 347
+ 244 8692
* 8693 4166
= 8694 1
* 242 4156
* 8683 4156
+ 8696 8697
* 244 4166
* 8692 4166
+ 8699 8700
= 8701 1
+ 8682 8697
* 112 244
* 17 8704
+ 8705 8700
+ 8705 1
= 8706 8707
= 8700 1
* 17 635
* 5 8710
* 242 8711
* 17 5834
* 244 8713
= 8714 1
* 242 8710
* 5 8716
* 244 5834
* 17 8718
= 8719 70
= 8718 1
* 6285 635
* 8704 1
* 112 7320
= 8723 8724
spec 6614 242 6615
spec 8725 635 8726
* 6644 635
* 244 112
* 8729 347
* 1 347
= 8730 8731
= 7320 5957
spec 66 242 3088
spec 8733 17 8734
refl 8728
law 8736
subst 8732 6644 6285 8735 8737
= 1 8730
* 8729 1
* 244 814
= 8740 8741
* 7322 1
* 635 59
= 8743 8744
all 8745
spec 86 242 3088
spec 8746 17 8747
spec 8742 635 8748
subst 8739 8728 8716 8749 8737
subst 8721 8728 8722 8738 8750
subst 8721 8722 8684 8727 8751
refl 8717
law 8753
subst 8720 8716 8684 8752 8754
* 2469 8710
= 7311 7321
spec 6593 242 6594
spec 8757 8710 8758
* 242 5
* 8760 8710
* 5237 5834
* 1 5834
= 8762 8763
spec 8733 5 8734
refl 8761
law 8766
subst 8764 8760 2469 8765 8767
= 1 8762
* 5237 1
* 244 70
= 8770 8771
spec 8746 5 8747
spec 8772 8710 8773
subst 8769 8761 8712 8774 8767
subst 8715 8761 8756 8768 8775
subst 8715 8756 8717 8759 8776
subst 8715 8717 8685 8755 8777
* 635 4156
* 242 8779
* 347 4166
* 244 8781
= 8782 7320
= 8781 1
* 635 17
* 5 8785
* 347 112
* 17 8787
= 8788 70
* 347 1
= 8790 8731
spec 66 635 3088
spec 8791 17 8792
refl 8786
law 8794
subst 8789 8785 8710 8793 8795
* 636 17
* 17 347
* 8798 1
* 17 8790
= 8799 8800
spec 6593 635 6594
spec 8801 17 8802
* 7322 17
* 347 17
* 8805 112
= 8806 733
spec 8791 5 8792
refl 8804
law 8809
subst 8807 7322 636 8808 8810
= 1 8806
* 8805 1
* 347 70
= 8813 8814
* 5256 1
* 308 59
= 8816 8817
all 8818
spec 86 635 3088
spec 8819 5 8820
spec 8815 17 8821
subst 8812 8804 8779 8822 8810
subst 8784 8804 8797 8811 8823
subst 8784 8797 8786 8803 8824
subst 8784 8786 8711 8796 8825
refl 8780
law 8827
subst 8783 8779 8711 8826 8828
* 8692 1
* 244 8790
= 8830 8831
spec 8746 635 8747
spec 8832 4156 8833
subst 8709 8780 8712 8829 8834
subst 8709 8712 8685 8778 8835
refl 8703
law 8837
subst 8708 8697 8685 8836 8838
+ 1 8700
= 8701 8840
= 8699 1
* 5 6644
* 17 8729
= 8844 70
refl 8843
law 8846
subst 8845 6644 6285 8735 8847
* 2469 17
spec 8757 17 8758
* 8760 17
* 5237 112
= 8852 733
refl 8851
law 8854
subst 8853 8760 2469 8765 8855
= 1 8852
spec 8772 17 8773
subst 8857 8851 8696 8858 8855
subst 8842 8851 8849 8856 8859
subst 8842 8849 8843 8850 8860
subst 8842 8843 8682 8848 8861
refl 8698
law 8863
subst 8841 8696 8682 8862 8864
subst 8702 8703 8686 8839 8865
* 8693 1
+ 7320 8830
= 8867 8868
* 4652 1
+ 5425 59
= 8870 8871
all 8872
spec 80 242 3088
spec 8873 8683 8874
spec 8869 4156 8875
subst 8695 8698 8686 8866 8876
* 8690 69
* 8693 870
= 8879 8867
refl 8878
law 8881
subst 8880 69 4156 6602 8882
* 1 870
= 8687 8884
= 8648 1
* 242 7279
+ 51 347
* 244 8888
= 8889 1
* 242 51
+ 8891 8683
* 244 51
+ 8893 8692
+ 1 8692
= 8894 8895
spec 53 242 3088
refl 8892
law 8898
subst 8896 8891 242 8897 8899
* 244 602
+ 8893 7320
= 8901 8902
* 635 8
+ 7322 5425
= 8904 8905
all 8906
spec 74 242 3088
spec 8907 51 8908
spec 8903 635 8909
subst 8890 8892 8690 8900 8910
= 8648 7320
= 348 1
+ 1 347
= 3447 8914
spec 15 635 3088
spec 8915 51 8916
= 1 2661
= 2661 1
+ 347 0
s 8920
= 8921 193
add0 635
law 8923
refl 7192
law 8925
subst 8922 7191 635 8924 8926
addS 635 0
law 8928
subst 8919 7192 1245 8927 8929
refl 6196
law 8931
subst 8918 6196 1245 8930 8932
subst 8913 6196 7279 8917 8933
refl 8641
law 8935
subst 8912 1245 7279 8934 8936
subst 8886 8887 8690 8911 8937
refl 8669
law 8939
subst 8885 8641 8690 8938 8940
subst 8689 8878 8691 8883 8941
subst 8689 8691 8686 8877 8942
subst 8688 8669 8686 8943 8940
+ 4156 8711
* 8945 242
+ 4166 8713
* 8947 244
= 8948 1
* 4156 242
* 8711 242
+ 8950 8951
* 4166 244
* 8713 244
+ 8953 8954
= 8955 1
+ 8682 8951
+ 8705 8954
= 8958 8707
= 8954 1
* 8710 242
* 5 8961
* 5834 244
* 17 8963
= 8964 70
= 8963 1
* 635 242
* 17 8967
* 347 244
* 112 8969
= 8970 814
spec 8791 242 8792
refl 8968
law 8973
subst 8971 8967 8683 8972 8974
* 5834 1
* 112 8790
= 8976 8977
spec 6614 635 6615
spec 8978 242 8979
subst 8966 8968 8684 8975 8980
refl 8962
law 8982
subst 8965 8961 8684 8981 8983
* 8713 1
* 17 8976
= 8985 8986
spec 6593 8710 6594
spec 8987 242 8988
subst 8960 8962 8685 8984 8989
refl 8957
law 8991
subst 8959 8951 8685 8990 8992
+ 1 8954
= 8955 8994
spec 6589 242 6595
refl 8952
law 8997
subst 8995 8950 8682 8996 8998
subst 8956 8957 8686 8993 8999
* 8947 1
+ 6587 8985
= 9001 9002
+ 5224 5
* 9004 1
* 5224 1
+ 9006 59
= 9005 9007
all 9008
spec 80 4156 3088
spec 9009 8711 9010
spec 9003 242 9011
subst 8949 8952 8686 9000 9012
= 8680 5957
= 8679 1
+ 17 8710
* 9016 5
+ 112 5834
* 9018 17
= 9019 1
* 8710 5
+ 69 9021
* 5834 17
+ 870 9023
= 9024 1
+ 4156 9021
+ 4166 9023
= 9027 4171
= 9023 1
* 17 636
* 112 8798
= 9031 1
* 4156 635
spec 6589 635 6595
* 69 635
* 870 347
= 9036 8731
refl 9035
law 9038
subst 9037 69 4156 6602 9039
= 1 9036
spec 6609 635 6616
subst 9041 9035 9030 9042 9039
subst 9032 9035 9033 9040 9043
subst 9032 9033 8711 9034 9044
* 17 7322
* 112 8805
= 9047 814
refl 9046
law 9049
subst 9048 7322 636 8808 9050
spec 8978 5 8979
subst 9029 9046 9030 9051 9052
subst 9029 9030 8711 9045 9053
refl 9026
law 9055
subst 9028 9021 8711 9054 9056
+ 1 9023
= 9024 9058
refl 9022
law 9060
subst 9059 69 4156 6602 9061
subst 9025 9026 8945 9057 9062
* 9018 1
+ 814 8976
= 9064 9065
spec 7352 8710 7353
spec 9066 5 9067
subst 9020 9022 8945 9063 9068
= 8679 7217
= 8673 1
* 7279 17
* 8888 112
= 9073 1
+ 7362 8785
+ 7364 8787
= 9076 1
+ 17 8785
+ 112 8787
= 9079 113
refl 9078
law 9081
subst 9080 8785 8710 8793 9082
+ 1 8787
= 9076 9084
refl 9075
law 9086
subst 9085 7362 17 7375 9087
subst 9077 9078 9016 9083 9088
* 8888 1
+ 55 8790
= 9090 9091
spec 7387 635 7388
spec 9092 17 9093
subst 9074 9075 9016 9089 9094
= 8673 733
refl 8676
law 9097
subst 9096 1245 7279 8934 9098
subst 9071 9072 9016 9095 9099
refl 8677
law 9101
subst 9070 8676 9016 9100 9102
subst 9015 9017 8945 9069 9103
refl 8678
law 9105
subst 9014 8677 8945 9104 9106
subst 8681 8946 8686 9013 9107
subst 8681 8686 8669 8944 9108
= 1 8680
* 1673 242
s 9111
+ 9112 1
= 9113 1751
imp 9114 89
all 9115
imp 9116 89
+ 1756 9111
= 17 9118
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
imp 9117 9123
imp 9124 89
imp 9125 89
imp 1748 9126
imp 9127 89
imp 9128 89
imp 262 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
* 1638 244
s 9138
+ 9139 1
= 9140 1818
imp 9141 89
all 9142
imp 9143 89
+ 1823 9138
= 17 9145
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
imp 9144 9150
imp 9151 89
imp 9152 89
imp 1815 9153
imp 9154 89
imp 9155 89
imp 262 9156
imp 9157 89
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
+ 1245 127
= 9165 348
+ 2045 1
= 9167 348
imp 9168 89
all 9169
imp 9170 89
imp 9171 2940
= 3204 309
imp 9173 89
all 9174
imp 9175 89
= 6790 1366
= 307 6905
imp 9178 89
all 9179
imp 9180 89
+ 6910 242
= 17 9182
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
imp 9181 9187
imp 9188 89
imp 9189 89
imp 6902 9190
imp 9191 89
imp 9192 89
imp 262 9193
imp 9194 89
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
* 59 308
= 9202 17
imp 9203 89
imp 410 9204
imp 9205 89
imp 9206 89
imp 6826 9207
imp 9208 89
imp 9209 89
imp 9201 9210
imp 9211 89
imp 9212 89
imp 9177 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
imp 9176 9227
imp 9228 89
imp 9172 9229
imp 9230 89
+ 1749 1
= 9232 309
imp 9233 89
all 9234
imp 9235 89
imp 9236 3019
= 3441 1673
imp 9238 89
all 9239
imp 9240 89
= 6894 1329
= 307 7011
imp 9243 89
all 9244
imp 9245 89
+ 7016 242
= 17 9247
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
imp 9246 9252
imp 9253 89
imp 9254 89
imp 7008 9255
imp 9256 89
imp 9257 89
imp 262 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
* 59 337
= 9267 17
imp 9268 89
imp 410 9269
imp 9270 89
imp 9271 89
imp 6930 9272
imp 9273 89
imp 9274 89
imp 9266 9275
imp 9276 89
imp 9277 89
imp 9242 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
imp 9241 9292
imp 9293 89
imp 9237 9294
imp 9295 89
+ 348 242
= 9297 309
* 1366 635
s 9299
+ 9300 1
= 9301 7989
imp 9302 89
all 9303
imp 9304 89
+ 7994 9299
= 17 9306
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
imp 9305 9311
imp 9312 89
imp 9313 89
imp 7986 9314
imp 9315 89
imp 9316 89
imp 262 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
* 8673 1
* 9326 244
= 9327 8674
imp 8591 9328
imp 9164 9329
imp 9325 9330
imp 9298 9331
imp 9296 9332
+ 1816 1
= 9334 1673
imp 9335 89
all 9336
imp 9337 89
= 635 0
imp 9338 9339
= 3587 1638
imp 9341 89
all 9342
imp 9343 89
= 7000 3223
= 169 4999
imp 9346 89
all 9347
imp 9348 89
imp 9349 302
all 9350
all 9351
s 4551
* 9353 5
s 9354
= 307 9355
imp 9356 89
all 9357
imp 9358 89
* 1 9355
+ 9360 242
= 17 9361
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
imp 9359 9366
imp 9367 89
imp 9368 89
imp 9352 9369
imp 9370 89
imp 9371 89
imp 262 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
* 59 263
= 9381 17
imp 9382 89
imp 410 9383
imp 9384 89
imp 9385 89
imp 7036 9386
imp 9387 89
imp 9388 89
imp 9380 9389
imp 9390 89
imp 9391 89
imp 9345 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
imp 9403 89
all 9404
imp 9405 89
imp 9344 9406
imp 9407 89
imp 9340 9408
imp 9409 89
+ 309 244
= 9411 1673
* 1329 347
s 9413
+ 9414 1
= 9415 6706
imp 9416 89
all 9417
imp 9418 89
+ 6711 9413
= 17 9420
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
imp 9419 9425
imp 9426 89
imp 9427 89
imp 6703 9428
imp 9429 89
imp 9430 89
imp 262 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 305 5339
imp 9440 89
imp 9441 89
imp 262 9442
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
= 3313 9111
imp 9450 9451
imp 8099 9452
imp 9439 9453
imp 9412 9454
imp 9410 9455
all 9456
+ 7987 1
= 9458 1638
imp 9459 89
all 9460
imp 9461 89
= 347 0
imp 9462 9463
= 4530 1366
imp 9465 89
all 9466
imp 9467 89
+ 3223 112
= 9469 3462
= 169 6474
imp 9471 89
all 9472
imp 9473 89
imp 9474 302
all 9475
all 9476
s 4794
* 9478 5
s 9479
= 307 9480
imp 9481 89
all 9482
imp 9483 89
* 1 9480
+ 9485 242
= 17 9486
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
imp 9484 9491
imp 9492 89
imp 9493 89
imp 9477 9494
imp 9495 89
imp 9496 89
imp 262 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
= 346 9355
imp 9506 89
all 9507
imp 9508 89
+ 9360 127
= 17 9510
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
imp 9509 9515
imp 9516 89
imp 9517 89
imp 9352 9518
imp 9519 89
imp 9520 89
imp 262 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
* 59 1365
= 9530 17
imp 9531 89
imp 410 9532
imp 9533 89
imp 9534 89
imp 9529 9535
imp 9536 89
imp 9537 89
imp 9505 9538
imp 9539 89
imp 9540 89
imp 9470 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9468 9555
imp 9556 89
imp 9464 9557
imp 9558 89
+ 1673 635
= 9560 1638
imp 7624 1395
imp 6731 9562
imp 8163 9563
imp 9561 9564
imp 9559 9565
all 9566
all 9567
+ 6704 1
= 9569 1366
imp 9570 89
all 9571
imp 9572 89
= 308 0
imp 9573 9574
= 4773 1329
imp 9576 89
all 9577
imp 9578 89
+ 3462 112
= 9580 3606
s 4991
= 169 9582
imp 9583 89
all 9584
imp 9585 89
imp 9586 302
all 9587
all 9588
s 4999
* 9590 5
s 9591
= 307 9592
imp 9593 89
all 9594
imp 9595 89
* 1 9592
+ 9597 242
= 17 9598
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
imp 9596 9603
imp 9604 89
imp 9605 89
imp 9589 9606
imp 9607 89
imp 9608 89
imp 262 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
= 346 9480
imp 9618 89
all 9619
imp 9620 89
+ 9485 127
= 17 9622
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
imp 9621 9627
imp 9628 89
imp 9629 89
imp 9477 9630
imp 9631 89
imp 9632 89
imp 262 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
* 59 1328
= 9642 17
imp 9643 89
imp 410 9644
imp 9645 89
imp 9646 89
imp 9641 9647
imp 9648 89
imp 9649 89
imp 9617 9650
imp 9651 89
imp 9652 89
imp 9581 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
imp 9579 9667
imp 9668 89
imp 9575 9669
imp 9670 89
imp 410 9203
imp 6826 9672
imp 9201 9673
imp 9177 9674
imp 9671 9675
all 9676
all 9677
all 9678
+ 6799 1
= 9680 1329
imp 9681 89
all 9682
imp 9683 89
imp 9684 1311
= 4980 3223
imp 9686 89
all 9687
imp 9688 89
+ 3606 112
= 9690 4551
s 6466
= 169 9692
imp 9693 89
all 9694
imp 9695 89
imp 9696 302
all 9697
all 9698
s 6474
* 9700 5
s 9701
= 307 9702
imp 9703 89
all 9704
imp 9705 89
* 1 9702
+ 9707 242
= 17 9708
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
imp 9706 9713
imp 9714 89
imp 9715 89
imp 9699 9716
imp 9717 89
imp 9718 89
imp 262 9719
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
= 346 9592
imp 9728 89
all 9729
imp 9730 89
+ 9597 127
= 17 9732
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
imp 9731 9737
imp 9738 89
imp 9739 89
imp 9589 9740
imp 9741 89
imp 9742 89
imp 262 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
imp 9751 1399
imp 9752 89
imp 9753 89
imp 9727 9754
imp 9755 89
imp 9756 89
imp 9691 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
all 9769
imp 9770 89
imp 9689 9771
imp 9772 89
imp 9685 9773
imp 9774 89
imp 6930 1605
imp 9266 9776
imp 9242 9777
imp 9775 9778
all 9779
all 9780
all 9781
all 9782
+ 6903 1
= 9784 244
imp 9785 89
all 9786
imp 9787 89
imp 9788 1311
= 1313 3462
imp 9790 89
all 9791
imp 9792 89
= 1318 4794
v n23
s 9795
= 169 9796
imp 9797 89
all 9798
imp 9799 89
imp 9800 302
all 9801
all 9802
s 9582
* 9804 5
s 9805
= 307 9806
imp 9807 89
all 9808
imp 9809 89
* 1 9806
+ 9811 242
= 17 9812
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
imp 9810 9817
imp 9818 89
imp 9819 89
imp 9803 9820
imp 9821 89
imp 9822 89
imp 262 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 9831 1402
imp 9832 89
imp 9833 89
imp 9794 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 9793 9848
imp 9849 89
imp 9789 9850
imp 9851 89
= 243 3223
imp 9380 1606
imp 9853 9854
imp 9852 9855
all 9856
all 9857
all 9858
all 9859
all 9860
spec 1615 348 3088
spec 9861 1245 9862
spec 9783 242 9863
spec 9679 127 9864
spec 9568 8673 9865
spec 9457 8676 9866
spec 9333 5 9867
mp 9231 9868 3088
= 9297 1
s 8197
+ 347 242
s 9872
= 9873 193
refl 9871
law 9875
subst 9874 8197 347 3088 9876
+ 127 635
+ 51 9878
= 1 9873
= 9873 1
+ 9878 51
+ 242 347
+ 9883 51
= 9884 1
+ 127 7279
+ 242 602
+ 51 2323
= 9887 9888
+ 244 8
+ 5 1313
= 9890 9891
all 9892
spec 34 127 3088
spec 9893 51 9894
spec 9889 635 9895
+ 127 6196
+ 242 2661
= 9898 2323
refl 9897
law 9900
subst 9899 6196 7279 8917 9901
+ 9883 1
+ 242 3447
= 9903 9904
+ 4444 1
= 9906 9890
all 9907
spec 23 127 3088
spec 9908 635 9909
spec 9905 51 9910
subst 9885 9897 9886 9902 9911
subst 9885 9886 9879 9896 9912
s 9878
= 1 9884
+ 9878 0
s 9916
+ 9883 0
s 9918
= 9919 193
add0 9878
law 9921
refl 9917
law 9923
subst 9920 9916 9878 9922 9924
addS 9878 0
law 9926
subst 9885 9917 9914 9925 9927
refl 9882
law 9929
subst 9915 9882 9914 9928 9930
spec 8915 127 8916
subst 9874 8197 9878 9932 9876
subst 9881 9914 9882 9931 9933
subst 9881 9882 9879 9913 9934
subst 9880 9871 9879 9935 9876
+ 7279 127
+ 8888 242
= 9938 1
+ 51 8197
+ 51 9872
= 9941 602
refl 9940
law 9943
subst 9942 8197 9878 9932 9944
+ 8888 1
+ 51 3447
= 9946 9947
+ 7383 1
= 9949 7884
all 9950
spec 23 51 3088
spec 9951 635 9952
spec 9948 127 9953
subst 9939 9940 9879 9945 9954
+ 1 242
= 9297 9956
refl 9165
law 9958
subst 9957 1245 7279 8934 9959
subst 9870 9937 9879 9955 9960
subst 9870 9879 9871 9936 9961
subst 9870 9871 348 9877 9962
mp 9166 9869 9963
= 2317 1640
imp 9965 89
all 9966
imp 9967 89
+ 1645 244
= 17 9969
imp 9970 89
all 9971
imp 9972 89
imp 9973 89
imp 9968 9974
imp 9975 89
imp 9976 89
imp 1637 9977
imp 9978 89
imp 9979 89
imp 262 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
= 232 1368
imp 9989 89
all 9990
imp 9991 89
+ 1373 112
= 17 9993
imp 9994 89
all 9995
imp 9996 89
imp 9997 89
imp 9992 9998
imp 9999 89
imp 10000 89
imp 1364 10001
imp 10002 89
imp 10003 89
imp 262 10004
imp 10005 89
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
all 10010
imp 10011 89
* 1366 112
s 10013
+ 10014 1
= 10015 7989
imp 10016 89
all 10017
imp 10018 89
+ 7994 10013
= 17 10020
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
imp 10019 10025
imp 10026 89
imp 10027 89
imp 7986 10028
imp 10029 89
imp 10030 89
imp 262 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 10012 10039
spec 1204 347 3088
spec 10040 112 10041
mp 9988 10042 3088
mp 9164 9964 10043
= 232 1640
imp 10045 89
all 10046
imp 10047 89
+ 1645 112
= 17 10049
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
imp 10048 10054
imp 10055 89
imp 10056 89
imp 1637 10057
imp 10058 89
imp 10059 89
imp 262 10060
imp 10061 89
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
* 1638 112
s 10069
+ 10070 1
= 10071 1818
imp 10072 89
all 10073
imp 10074 89
+ 1823 10069
= 17 10076
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
imp 10075 10081
imp 10082 89
imp 10083 89
imp 1815 10084
imp 10085 89
imp 10086 89
imp 262 10087
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 10068 10095
spec 1204 635 3088
spec 10096 17 10097
mp 1920 10098 3088
mp 9137 10044 10099
mp 1272 10100 3088
subst 9110 8678 8673 10101 9106
subst 8675 8678 8669 9109 10102
* 309 1
= 8671 10104
= 8197 347
imp 3445 3019
imp 3513 9272
imp 10108 89
imp 10109 89
imp 3489 10110
imp 10111 89
imp 10112 89
imp 3453 10113
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
imp 10124 89
all 10125
imp 10126 89
imp 3451 10127
imp 10128 89
imp 10107 10129
imp 10130 89
imp 4458 9339
imp 4490 9386
imp 10133 89
imp 10134 89
imp 3633 10135
imp 10136 89
imp 10137 89
imp 4466 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
all 10144
imp 10145 89
imp 10146 89
all 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
imp 4464 10152
imp 10153 89
imp 10132 10154
imp 10155 89
= 9872 308
= 1306 1368
imp 10158 89
all 10159
imp 10160 89
+ 1373 635
= 17 10162
imp 10163 89
all 10164
imp 10165 89
imp 10166 89
imp 10161 10167
imp 10168 89
imp 10169 89
imp 1364 10170
imp 10171 89
imp 10172 89
imp 262 10173
imp 10174 89
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
* 814 635
= 10182 127
imp 8591 10183
imp 9988 10184
imp 10181 10185
imp 10157 10186
imp 10156 10187
imp 4666 9463
imp 4698 9535
imp 10190 89
imp 10191 89
imp 4578 10192
imp 10193 89
imp 10194 89
imp 4674 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
imp 4672 10209
imp 10210 89
imp 10189 10211
imp 10212 89
+ 308 244
= 10214 337
= 3204 1331
imp 10216 89
all 10217
imp 10218 89
+ 1336 347
= 17 10220
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
imp 10219 10225
imp 10226 89
imp 10227 89
imp 1327 10228
imp 10229 89
imp 10230 89
imp 262 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
= 1394 242
imp 9450 10240
imp 1393 10241
imp 10239 10242
imp 10215 10243
imp 10213 10244
all 10245
imp 4907 9574
imp 4939 9647
imp 10248 89
imp 10249 89
imp 4821 10250
imp 10251 89
imp 10252 89
imp 4915 10253
imp 10254 89
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 4913 10267
imp 10268 89
imp 10247 10269
imp 10270 89
+ 337 635
= 10272 263
imp 7624 9203
imp 3378 10274
imp 3250 10275
imp 10273 10276
imp 10271 10277
all 10278
all 10279
= 337 0
imp 6382 10281
* 59 1357
= 10283 17
imp 10284 89
imp 410 10285
imp 10286 89
imp 10287 89
imp 6414 10288
imp 10289 89
imp 10290 89
imp 5026 10291
imp 10292 89
imp 10293 89
imp 6390 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
imp 6388 10308
imp 10309 89
imp 10282 10310
imp 10311 89
imp 410 9268
imp 3513 10313
imp 3489 10314
imp 3453 10315
imp 10312 10316
all 10317
all 10318
all 10319
= 6455 1328
imp 10321 89
all 10322
imp 10323 89
imp 10324 1311
+ 1328 1
= 10326 1357
imp 10327 89
all 10328
imp 10329 89
+ 3215 112
= 10331 3454
= 346 5001
imp 10333 89
all 10334
imp 10335 89
+ 5006 127
= 17 10337
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
imp 10336 10342
imp 10343 89
imp 10344 89
imp 4998 10345
imp 10346 89
imp 10347 89
imp 262 10348
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
all 10354
imp 10355 89
imp 10356 1399
imp 10357 89
imp 10358 89
imp 6501 10359
imp 10360 89
imp 10361 89
imp 10332 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
all 10368
imp 10369 89
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
all 10374
imp 10375 89
imp 10330 10376
imp 10377 89
imp 10325 10378
imp 10379 89
imp 4490 1605
imp 3633 10381
imp 4466 10382
imp 10380 10383
all 10384
all 10385
all 10386
all 10387
+ 3462 1
= 10389 244
imp 10390 89
all 10391
imp 10392 89
imp 10393 1311
= 1313 1320
imp 10395 89
all 10396
imp 10397 89
= 1318 3598
= 169 9795
imp 10400 89
all 10401
imp 10402 89
imp 10403 302
all 10404
all 10405
* 9582 5
s 10407
= 307 10408
imp 10409 89
all 10410
imp 10411 89
* 1 10408
+ 10413 242
= 17 10414
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
imp 10412 10419
imp 10420 89
imp 10421 89
imp 10406 10422
imp 10423 89
imp 10424 89
imp 262 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
imp 10433 1402
imp 10434 89
imp 10435 89
imp 10399 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10398 10450
imp 10451 89
imp 10394 10452
imp 10453 89
= 243 1357
imp 4578 1606
imp 10455 10456
imp 10454 10457
all 10458
all 10459
all 10460
all 10461
all 10462
spec 1615 347 3088
spec 10463 635 10464
spec 10388 244 10465
spec 10320 127 10466
spec 10280 112 10467
spec 10246 17 10468
spec 10188 5 10469
mp 10131 10470 3088
mp 10106 10471 3088
mp 9988 10472 3088
mp 1920 10473 3088
mp 1272 10474 3088
refl 8668
law 10476
subst 10105 8667 112 10475 10477
subst 8672 8673 8669 10103 10478
* 5 5423
* 17 8692
* 5 10481
+ 10480 10482
= 1 8671
* 8888 10480
+ 51 308
* 17 5519
* 10486 10487
= 10488 1
* 51 10480
* 347 10480
+ 10490 10491
* 51 10487
* 308 10487
+ 10493 10494
= 10495 1
+ 10480 10491
+ 10487 10494
+ 10487 1
= 10498 10499
= 10494 1
* 347 5423
* 5 10502
* 308 5519
* 17 10504
= 10505 70
= 10504 1
* 17 8969
* 308 635
* 112 10509
= 10510 814
* 308 1
* 1 308
= 10512 10513
spec 66 347 3088
spec 10514 244 10515
refl 10508
law 10517
subst 10511 8969 8692 10516 10518
* 8798 244
* 112 308
* 10521 1
* 112 10512
= 10522 10523
spec 6614 347 6615
spec 10524 244 10525
* 8805 244
* 308 112
* 10528 635
= 10529 5426
spec 10514 17 10515
refl 10527
law 10532
subst 10530 8805 8798 10531 10533
= 1 10529
* 10528 1
* 308 814
= 10536 10537
* 337 5
* 10539 1
* 337 59
= 10540 10541
all 10542
spec 86 347 3088
spec 10543 17 10544
spec 10538 244 10545
subst 10535 10527 10502 10546 10533
subst 10507 10527 10520 10534 10547
subst 10507 10520 10508 10526 10548
subst 10507 10508 10481 10519 10549
refl 10503
law 10551
subst 10506 10502 10481 10550 10552
* 687 5423
* 17 308
* 10555 1
* 17 10512
= 10556 10557
spec 6593 347 6594
spec 10558 5423 10559
* 5244 5423
* 308 17
* 10562 5519
* 1 5519
= 10563 10564
spec 10514 5 10515
refl 10561
law 10567
subst 10565 5244 687 10566 10568
= 1 10563
* 10562 1
* 308 70
= 10571 10572
spec 10543 5 10544
spec 10573 5423 10574
subst 10570 10561 10491 10575 10568
subst 10501 10561 10554 10569 10576
subst 10501 10554 10503 10560 10577
subst 10501 10503 10482 10553 10578
refl 10497
law 10580
subst 10500 10491 10482 10579 10581
+ 1 10494
= 10495 10583
spec 56 10480 3088
refl 10492
law 10586
subst 10584 10490 10480 10585 10587
subst 10496 10497 10483 10582 10588
* 10486 1
+ 55 10512
= 10590 10591
spec 7387 347 7388
spec 10592 10480 10593
subst 10489 10492 10483 10589 10594
* 8888 8667
* 10486 8670
= 10597 10590
= 8670 1
* 4156 244
spec 6589 244 6595
= 8670 5426
refl 8667
law 10603
subst 10602 69 4156 6602 10604
subst 10599 10600 10480 10601 10605
refl 10596
law 10607
subst 10598 8667 10480 10606 10608
* 1 8670
= 8671 10610
= 309 1
+ 1 308
= 4460 10613
spec 15 347 3088
spec 10614 51 10615
= 1 2701
= 2701 1
+ 308 0
s 10619
= 10620 193
add0 347
law 10622
refl 8921
law 10624
subst 10621 8920 347 10623 10625
addS 347 0
law 10627
subst 10618 8921 348 10626 10628
refl 2661
law 10630
subst 10617 2661 348 10629 10631
subst 10612 2661 8888 10616 10632
subst 10611 348 8888 10633 10477
subst 8672 10596 10485 10609 10634
subst 8672 10485 10483 10595 10635
subst 10484 8668 10483 10636 10477
* 8693 4156
* 635 308
+ 635 10639
* 10640 4166
= 10641 1
* 244 4156
* 8692 4156
+ 10643 10644
* 635 4166
* 10639 4166
+ 10646 10647
= 10648 1
+ 10480 10644
+ 10487 10647
= 10651 10499
= 10647 1
* 5 8798
* 244 10654
* 17 10521
* 635 10656
= 10657 1
* 244 8798
* 5 10659
* 635 10521
* 17 10661
= 10662 70
= 10661 1
* 5423 347
spec 7331 347 7332
* 5237 347
* 5202 308
= 10668 10513
refl 10667
law 10670
subst 10669 5237 5423 5429 10671
= 1 10668
* 5202 1
* 635 814
= 10674 10675
* 5244 1
* 347 59
= 10677 10678
all 10679
spec 86 244 3088
spec 10680 17 10681
spec 10676 347 10682
subst 10673 10667 10659 10683 10671
subst 10664 10667 10665 10672 10684
subst 10664 10665 10481 10666 10685
refl 10660
law 10687
subst 10663 10659 10481 10686 10688
* 555 8798
* 8710 1
* 17 5425
= 10691 10692
spec 6593 244 6594
spec 10693 8798 10694
* 6655 8798
* 8785 10521
* 1 10521
= 10697 10698
spec 5427 5 5428
refl 10696
law 10701
subst 10699 6655 555 10700 10702
= 1 10697
* 8785 1
* 635 70
= 10705 10706
spec 10680 5 10681
spec 10707 8798 10708
subst 10704 10696 10655 10709 10702
subst 10658 10696 10690 10703 10710
subst 10658 10690 10660 10695 10711
subst 10658 10660 10482 10689 10712
* 347 4156
* 244 10714
* 308 4166
* 635 10716
= 10717 5425
= 10716 1
* 5 8805
* 17 10528
= 10721 70
refl 10720
law 10723
subst 10722 8805 8798 10531 10724
* 687 17
spec 10558 17 10559
* 5244 17
* 10562 112
= 10729 733
refl 10728
law 10731
subst 10730 5244 687 10566 10732
= 1 10729
spec 10573 17 10574
subst 10734 10728 10714 10735 10732
subst 10719 10728 10726 10733 10736
subst 10719 10726 10720 10727 10737
subst 10719 10720 10654 10725 10738
refl 10715
law 10740
subst 10718 10714 10654 10739 10741
* 10639 1
* 635 10512
= 10743 10744
spec 10680 347 10681
spec 10745 4156 10746
subst 10653 10715 10655 10742 10747
subst 10653 10655 10482 10713 10748
refl 10650
law 10750
subst 10652 10644 10482 10749 10751
+ 1 10647
= 10648 10753
= 10646 1
* 5 5237
* 17 5202
= 10757 70
refl 10756
law 10759
subst 10758 5237 5423 5429 10760
* 555 17
spec 10693 17 10694
* 6655 17
* 8785 112
= 10765 733
refl 10764
law 10767
subst 10766 6655 555 10700 10768
= 1 10765
spec 10707 17 10708
subst 10770 10764 10643 10771 10768
subst 10755 10764 10762 10769 10772
subst 10755 10762 10756 10763 10773
subst 10755 10756 10480 10761 10774
refl 10645
law 10776
subst 10754 10643 10480 10775 10777
subst 10649 10650 10483 10752 10778
* 10640 1
+ 5425 10743
= 10780 10781
* 4893 1
+ 8790 59
= 10783 10784
all 10785
spec 80 244 3088
spec 10786 8692 10787
spec 10782 4156 10788
subst 10642 10645 10483 10779 10789
* 8693 69
* 10640 870
= 10792 10780
refl 10791
law 10794
subst 10793 69 4156 6602 10795
= 8665 8884
= 8646 1
* 8888 244
* 10486 635
= 10800 1
* 51 244
+ 10802 8969
* 51 635
+ 10804 10509
= 10805 1
+ 244 8969
+ 635 10509
= 10808 3348
refl 10807
law 10810
subst 10809 8969 8692 10516 10811
+ 1 10509
= 10805 10813
spec 56 244 3088
refl 10803
law 10816
subst 10814 10802 244 10815 10817
subst 10806 10807 8693 10812 10818
spec 10592 244 10593
subst 10801 10803 8693 10819 10820
= 8646 5426
refl 8640
law 10823
subst 10822 348 8888 10633 10824
subst 10798 10799 8693 10821 10825
* 8640 69
refl 10827
law 10828
subst 10797 8640 8693 10826 10829
subst 8666 10791 10638 10796 10830
subst 8666 10638 10483 10790 10831
subst 8666 10483 8668 10637 10832
subst 8666 8668 8669 10479 10833
subst 8664 69 193 3088 10834
mp 8645 8661 10835
mp 8642 3088 10836
intro 10837
gen 10838
mp 8606 8639 10839
intro 10840
dne 10841
mp 8603 3088 10842
intro 10843
gen 10844
mp 8599 8600 10845
intro 10846
dne 10847
mp 8597 3088 10848
intro 10849
gen 10850
mp 8593 8594 10851
intro 10852
dne 10853
mp 8595 3088 10854
intro 10855
gen 10856
mp 8593 8594 10857
intro 10858
dne 10859
mp 8580 3088 10860
intro 10861
gen 10862
mp 1893 8579 10863
intro 10864
dne 10865
mp 2570 3088 10866
intro 10867
= 460 2643
mp 1889 3146 3088
mp 1968 10870 3088
subst 3107 5 0 10871 3159
* 345 0
* 1 231
= 10873 10874
imp 1806 191
imp 1843 1779
imp 10877 89
imp 10878 89
imp 1808 10879
imp 10880 89
imp 10881 89
all 10882
imp 10883 89
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
all 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
imp 456 10893
imp 10894 89
imp 10876 10895
imp 10896 89
imp 10897 191
imp 1806 10898
= 7969 17
imp 10900 89
all 10901
imp 10902 89
imp 10903 191
= 25 383
imp 10905 89
all 10906
imp 10907 89
= 243 309
imp 8014 419
imp 10910 89
imp 10911 89
imp 10909 10912
imp 10913 89
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
all 10924
imp 10925 89
imp 10908 10926
imp 10927 89
imp 10904 10928
imp 10929 89
imp 10930 191
imp 10903 10931
all 10932
spec 444 231 3088
spec 10933 168 10934
spec 10899 1 10935
= 1802 6
imp 10937 89
all 10938
imp 10939 89
imp 3305 10940
spec 175 231 3088
spec 10941 17 10942
mp 1889 10943 3088
mp 2101 10936 10944
mp 2567 10945 3088
subst 3995 1 0 10946 4015
= 10873 1
* 0 168
= 1 8547
= 8547 1
+ 51 17
* 0 10952
spec 49 10952 3088
= 8547 48
= 231 1
+ 17 51
spec 8430 51 8431
= 1 7777
= 7777 1
+ 17 0
s 10961
= 7786 193
add0 17
law 10964
refl 10962
law 10966
subst 10963 10961 17 10965 10967
addS 17 0
law 10969
subst 10960 10962 168 10968 10970
refl 10957
law 10972
subst 10959 10957 168 10971 10973
subst 10956 10957 10952 10958 10974
refl 10949
law 10976
subst 10955 168 10952 10975 10977
subst 10951 10953 0 10954 10978
subst 10950 10949 0 10979 10977
* 7754 0
mul0 7754
law 10982
* 1 0
= 10873 10984
* 231 0
refl 10986
law 10987
subst 10985 231 7754 7801 10988
subst 10948 10981 0 10983 10989
subst 10948 0 10949 10980 10990
subst 10875 0 1 10947 10991
subst 10869 0 5 10872 10992
mp 2570 3088 10993
intro 10994
mp 8570 10868 10995
intro 10996
dne 10997
intro 10998
intro 10999
gen 11000
gen 11001
gen 11002
gen 11003
mp 2576 8569 11004
intro 11005
imp 848 840
spec 206 5 3088
spec 11007 1 11008
mp 200 11009 3088
imp 1894 238
imp 132 191
imp 11012 89
imp 11011 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
spec 11016 1 3088
intro 3088
mp 2536 3088 11020
mp 117 3088 3088
intro 11022
dne 11023
intro 11024
mp 2537 11021 11025
intro 11026
mp 2540 11019 11027
intro 11028
mp 11018 3088 11029
intro 11030
gen 11031
mp 203 11010 11032
intro 11033
dne 11034
mp 2543 3088 11035
intro 11036
+ 1 0
= 11038 5
imp 204 11039
imp 108 1210
imp 11041 89
imp 11040 11042
imp 11043 89
spec 2541 0 3088
+ 5 0
= 11046 1
spec 214 1 3088
spec 213 5 11048
mp 204 11049 3088
mp 108 11050 3088
add0 1
law 11052
subst 11047 1 5 11051 11053
intro 11054
mp 11040 3088 11055
intro 3190
mp 11041 11056 11057
intro 11058
mp 11044 11045 11059
intro 11060
mp 2543 3088 11061
intro 11062
mp 200 11037 11063
intro 11064
dne 11065
gen 11066
gen 11067
mp 2545 11006 11068
intro 11069
imp 682 89
all 11071
imp 11072 89
imp 2533 11073
all 11074
imp 597 89
all 11076
imp 11077 89
ind 2533
spec 11076 51 3088
spec 2498 1 3088
mp 2498 11080 11081
intro 11082
mp 11078 11079 11083
imp 2855 89
all 11085
imp 11086 89
spec 11085 7217 3088
s 8704
+ 11089 1
= 11090 2830
imp 11091 89
all 11092
imp 11093 89
+ 2835 8704
= 17 11095
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
imp 11094 11100
imp 11101 89
imp 11102 89
imp 2828 11103
imp 11104 89
imp 11105 89
imp 262 11106
imp 11107 89
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
imp 732 11114
imp 764 2917
all 11116
all 11117
imp 11118 782
imp 11119 89
imp 11120 89
imp 262 11121
imp 11122 89
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
all 11127
imp 11128 89
imp 634 2917
all 11130
all 11131
= 5805 657
imp 11133 89
all 11134
imp 11135 89
+ 662 5519
= 17 11137
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
imp 11136 11142
imp 11143 89
imp 11144 89
imp 11132 11145
imp 11146 89
imp 11147 89
imp 262 11148
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
all 11154
imp 11155 89
imp 11129 11156
all 11157
spec 2529 17 3088
spec 11158 5 11159
spec 11115 1 11160
mp 793 11161 3088
mp 2526 11088 11162
intro 11163
mp 11087 3088 11164
intro 11165
gen 11166
mp 2532 3088 11167
intro 11168
dne 11169
intro 11170
gen 11171
mp 11075 11084 11172
gen 11173
mp 2535 11070 11174
intro 11175
s 8683
+ 11177 1
= 11178 5691
imp 11179 89
all 11180
imp 11181 89
+ 5696 8683
= 17 11183
imp 11184 89
all 11185
imp 11186 89
imp 11187 89
imp 11182 11188
imp 11189 89
imp 11190 89
imp 5688 11191
imp 11192 89
imp 11193 89
imp 262 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
= 7 894
imp 11203 89
all 11204
imp 11205 89
* 1 894
+ 11207 5
= 244 11208
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
imp 11206 11213
imp 11214 89
imp 11215 282
imp 5685 11216
all 11217
all 11218
imp 11219 89
imp 11190 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
all 11226
imp 1024 282
imp 3822 11228
all 11229
all 11230
imp 11231 89
imp 5768 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
= 308 1094
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
imp 1092 11245
imp 11246 89
imp 11247 282
imp 764 11248
all 11249
all 11250
imp 11251 89
imp 781 11252
imp 11253 89
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
all 11258
imp 11259 89
all 11260
all 11261
spec 1117 5 3088
spec 11262 1 11263
spec 1115 231 11264
spec 11240 6582 11265
s 8692
+ 11267 1
= 11268 3828
imp 11269 89
all 11270
imp 11271 89
+ 3833 8692
= 17 11273
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
imp 11272 11278
imp 11279 89
imp 11280 89
imp 5745 11281
imp 11282 89
imp 11283 89
imp 262 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
all 11290
imp 11291 89
s 10639
+ 11293 1
= 11294 5442
imp 11295 89
all 11296
imp 11297 89
+ 5447 10639
= 17 11299
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
imp 11298 11304
imp 11305 89
imp 11306 89
imp 5439 11307
imp 11308 89
imp 11309 89
imp 262 11310
imp 11311 89
imp 11312 89
all 11313
imp 11314 89
imp 11315 89
all 11316
imp 11317 89
= 112 255
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
imp 253 11323
imp 11324 89
= 242 275
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
imp 273 11330
imp 11331 89
= 242 2978
imp 11333 89
all 11334
imp 11335 89
imp 11336 89
imp 2977 11337
imp 11338 89
imp 11332 11339
imp 3822 11340
all 11341
all 11342
= 112 11273
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
imp 11272 11348
imp 11349 89
imp 11350 89
imp 11343 11351
imp 11352 89
imp 11353 89
imp 11325 11354
imp 11355 89
imp 11356 89
all 11357
imp 11358 89
spec 11316 5 3088
spec 11357 1 3088
s 7364
= 247 11362
imp 11363 89
all 11364
imp 11365 89
* 1 11362
+ 11367 51
= 127 11368
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
imp 11366 11373
imp 11374 89
= 602 383
imp 11376 89
all 11377
imp 11378 89
= 602 1245
imp 11380 89
all 11381
imp 11382 89
* 51 127
s 11384
= 7 11385
imp 11386 89
all 11387
imp 11388 89
* 1 11385
+ 11390 5
= 242 11391
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
imp 11389 11396
imp 11397 89
s 7362
= 7 11399
imp 11400 89
all 11401
imp 11402 89
* 1 11399
+ 11404 5
= 112 11405
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
imp 11403 11410
imp 11411 89
imp 11398 11412
imp 11383 11413
spec 11218 0 3088
spec 11414 51 11415
spec 606 242 3088
mp 11379 11416 11417
mp 11375 11418 3088
mp 262 3088 11419
= 5 635
imp 11421 89
* 286 242
s 11423
= 2904 11424
imp 11425 89
all 11426
imp 11427 89
* 1 11424
+ 11429 2902
= 244 11430
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
imp 11428 11435
imp 11436 89
+ 286 1
= 11438 348
imp 11439 89
all 11440
imp 11441 89
s 231
+ 11443 1
= 11444 309
imp 11445 89
all 11446
imp 11447 89
* 11443 244
s 11449
= 7 11450
imp 11451 89
all 11452
imp 11453 89
* 1 11450
+ 11455 5
= 635 11456
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
imp 11454 11461
imp 11462 89
* 11443 127
s 11464
= 7 11465
imp 11466 89
all 11467
imp 11468 89
* 1 11465
+ 11470 5
= 242 11471
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
imp 11469 11476
imp 11477 89
imp 11463 11478
imp 11448 11479
imp 1101 11215
imp 5436 11481
all 11482
spec 11483 6 3088
spec 11480 8731 11484
= 11444 6
imp 11486 89
all 11487
imp 11488 89
imp 2935 11489
spec 175 6 3088
spec 11490 635 11491
mp 379 11492 3088
mp 11442 11485 11493
= 232 308
imp 11495 89
all 11496
imp 11497 89
* 231 244
s 11499
= 7 11500
imp 11501 89
all 11502
imp 11503 89
* 1 11500
+ 11505 5
= 635 11506
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
imp 11504 11511
imp 11512 89
= 2973 11450
imp 11514 89
all 11515
imp 11516 89
+ 11455 2971
= 635 11518
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
imp 11517 11523
imp 11524 89
imp 11513 11525
imp 11498 11526
* 286 635
s 11528
= 3054 11529
imp 11530 89
all 11531
imp 11532 89
* 1 11529
+ 11534 3052
= 347 11535
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
imp 11533 11540
imp 11541 89
imp 1101 11542
imp 341 11543
all 11544
spec 11545 5 3088
spec 11527 1 11546
mp 379 11547 3088
all 11483
imp 2041 1134
all 11550
all 11551
= 232 309
imp 11553 89
all 11554
imp 11555 89
imp 543 11513
imp 11556 11557
imp 11552 11558
* 168 308
s 11560
= 7 11561
imp 11562 89
all 11563
imp 11564 89
* 1 11561
+ 11566 5
= 337 11567
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
imp 11565 11572
imp 11573 89
imp 11574 1101
imp 1745 11575
all 11576
all 11577
imp 11215 1101
imp 5436 11579
imp 11578 11580
all 11581
* 168 337
s 11583
= 7 11584
imp 11585 89
all 11586
imp 11587 89
* 1 11584
+ 11589 5
= 263 11590
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
imp 11588 11595
imp 11596 89
imp 11597 1133
imp 1009 11598
all 11599
all 11600
imp 1024 1133
imp 1141 11602
imp 11601 11603
all 11604
all 11605
* 168 263
s 11607
= 7 11608
imp 11609 89
all 11610
imp 11611 89
* 1 11608
+ 11613 5
= 1365 11614
imp 11615 89
all 11616
imp 11617 89
imp 11618 89
imp 11612 11619
imp 11620 89
= 337 1017
imp 11622 89
all 11623
imp 11624 89
imp 11625 89
imp 1015 11626
imp 11627 89
imp 11621 11628
imp 1009 11629
all 11630
all 11631
= 347 1065
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
imp 1063 11637
imp 11638 89
imp 11639 11574
imp 1141 11640
imp 11632 11641
all 11642
all 11643
all 11644
* 168 1365
s 11646
= 7 11647
imp 11648 89
all 11649
imp 11650 89
* 1 11647
+ 11652 5
= 1328 11653
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
imp 11651 11658
imp 11659 89
imp 11660 1024
imp 1009 11661
all 11662
all 11663
imp 1148 11597
imp 1141 11665
imp 11664 11666
all 11667
all 11668
all 11669
all 11670
= 1357 1126
imp 11672 89
all 11673
imp 11674 89
imp 11675 89
imp 1124 11676
imp 11677 89
imp 11678 1024
imp 1009 11679
all 11680
all 11681
= 1365 1017
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
imp 1015 11687
imp 11688 89
imp 1148 11689
imp 1141 11690
imp 11682 11691
all 11692
all 11693
all 11694
all 11695
all 11696
spec 1157 242 3088
spec 11697 127 11698
spec 11671 112 11699
spec 11645 17 11700
spec 11606 1245 11701
spec 11582 5 11702
spec 11559 1 11703
mp 11549 11704 3088
mp 5685 11705 3088
mp 282 11706 3088
mp 11215 11548 11707
mp 11437 11494 11708
intro 11709
imp 3991 89
imp 11711 2935
imp 121 11712
spec 210 5 3088
spec 11713 635 11714
= 232 6
imp 11716 89
all 11717
imp 11718 89
imp 11719 121
spec 828 5 3088
spec 11720 635 11721
mp 5685 11722 3088
mp 4140 11715 11723
mp 11422 11724 3088
mp 379 11710 11725
mp 2916 3088 11726
intro 11727
* 17 337
s 11729
+ 11730 1
s 6
* 11732 127
s 11733
= 11731 11734
imp 11735 89
all 11736
imp 11737 89
* 1 11734
+ 11739 11729
= 242 11740
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
imp 11738 11745
imp 11746 89
subst 3107 5 635 3088 3159
* 2045 127
s 11749
= 2973 11750
imp 11751 89
all 11752
imp 11753 89
* 1 11750
+ 11755 2971
= 242 11756
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
imp 11754 11761
imp 11762 89
s 8673
= 7 11764
imp 11765 89
all 11766
imp 11767 89
* 1 11764
+ 11769 5
= 127 11770
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
imp 11768 11775
imp 11776 89
= 1306 11764
imp 11778 89
all 11779
imp 11780 89
+ 11769 635
= 127 11782
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
imp 11781 11787
imp 11788 89
s 8674
= 3204 11790
imp 11791 89
all 11792
imp 11793 89
* 1 11790
+ 11795 347
= 242 11796
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
imp 11794 11801
imp 11802 89
= 7 11790
imp 11804 89
all 11805
imp 11806 89
+ 11795 5
= 242 11808
imp 11809 89
all 11810
imp 11811 89
imp 11812 89
imp 11807 11813
imp 11814 89
= 635 1
imp 11815 11816
imp 11803 11817
= 169 9112
imp 11819 89
all 11820
imp 11821 89
* 1 9112
+ 11823 17
= 244 11824
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
imp 11822 11829
imp 11830 89
= 7 9112
imp 11832 89
all 11833
imp 11834 89
+ 11823 5
= 244 11836
imp 11837 89
all 11838
imp 11839 89
imp 11840 89
imp 11835 11841
imp 11842 89
imp 11843 104
imp 11831 11844
all 11845
= 169 11500
imp 11847 89
all 11848
imp 11849 89
+ 11505 17
= 635 11851
imp 11852 89
all 11853
imp 11854 89
imp 11855 89
imp 11850 11856
imp 11857 89
imp 11513 104
imp 11858 11859
all 11860
all 11861
= 347 524
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
imp 522 11867
imp 11868 89
= 347 536
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
imp 535 11874
imp 11875 89
imp 11876 104
imp 11869 11877
all 11878
all 11879
all 11880
spec 549 112 3088
spec 11881 17 11882
spec 11862 635 11883
spec 11846 244 11884
spec 11818 1 11885
* 348 242
s 11887
= 1306 11888
imp 11889 89
all 11890
imp 11891 89
* 1 11888
+ 11893 635
= 244 11894
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
imp 11892 11899
imp 11900 89
= 3204 348
imp 11902 89
all 11903
imp 11904 89
= 3441 309
imp 11906 89
all 11907
imp 11908 89
* 309 244
s 11910
= 7 11911
imp 11912 89
all 11913
imp 11914 89
* 1 11911
+ 11916 5
= 635 11917
imp 11918 89
all 11919
imp 11920 89
imp 11921 89
imp 11915 11922
imp 11923 89
imp 11924 11815
imp 11909 11925
spec 11483 635 3088
spec 11926 244 11927
spec 92 1245 3088
mp 11905 11928 11929
mp 11901 11930 3088
mp 11789 11886 11931
= 169 938
imp 11933 89
all 11934
imp 11935 89
* 1 938
+ 11937 17
= 242 11938
imp 11939 89
all 11940
imp 11941 89
imp 11942 89
imp 11936 11943
imp 11944 89
subst 11945 5 635 3088 3088
mp 11777 11932 11946
subst 11763 244 1 11947 3088
subst 11747 635 5 11748 11948
mp 2916 3088 11949
intro 11950
mp 11422 11728 11951
intro 11952
dne 11953
intro 11954
intro 11955
gen 11956
gen 11957
mp 5688 3088 11958
mp 11190 11959 3088
intro 11960
mp 11193 11420 11961
intro 11962
mp 11196 11361 11963
intro 11964
mp 11359 11360 11965
intro 11966
intro 11967
mp 11219 3088 3088
intro 11969
intro 11970
mp 11221 3088 11971
intro 11972
dne 11973
mp 11219 11968 11974
intro 11975
mp 11190 3088 3088
intro 11977
intro 11978
mp 11221 3088 11979
intro 11980
dne 11981
mp 11190 11976 11982
intro 11983
mp 11222 11984 3088
mp 11318 3088 11985
intro 11986
gen 11987
mp 11224 3088 11988
intro 11989
dne 11990
mp 11292 3088 11991
intro 11992
gen 11993
mp 11227 11266 11994
intro 11995
dne 11996
intro 11997
mp 781 3088 3088
intro 11999
intro 12000
mp 783 3088 12001
intro 12002
dne 12003
mp 781 11998 12004
intro 12005
mp 767 3088 3088
intro 12007
intro 12008
mp 783 3088 12009
intro 12010
dne 12011
mp 767 12006 12012
intro 12013
mp 784 3088 3088
intro 12015
intro 12016
mp 786 3088 12017
intro 12018
dne 12019
mp 784 12014 12020
intro 12021
mp 262 3088 3088
intro 12023
intro 12024
mp 786 3088 12025
intro 12026
dne 12027
mp 262 12022 12028
intro 12029
mp 787 12030 3088
mp 11202 3088 12031
intro 12032
gen 12033
mp 789 3088 12034
intro 12035
dne 12036
mp 5681 3088 12037
intro 12038
gen 12039
mp 792 3088 12040
intro 12041
dne 12042
intro 12043
gen 12044
gen 12045
gen 12046
mp 2530 11176 12047
intro 12048
= 51 255
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
imp 253 12054
imp 12055 89
= 51 275
imp 12057 89
all 12058
imp 12059 89
imp 12060 89
imp 273 12061
imp 12062 89
s 6280
+ 12064 1
= 12065 288
imp 12066 89
all 12067
imp 12068 89
+ 293 6280
= 51 12070
imp 12071 89
all 12072
imp 12073 89
imp 12074 89
imp 12069 12075
imp 12076 89
imp 12063 12077
imp 554 12078
all 12079
all 12080
imp 12056 89
imp 12081 12082
imp 12083 89
imp 12084 89
imp 12056 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
spec 2496 51 3088
* 51 51
s 12092
= 247 12093
imp 12094 89
all 12095
imp 12096 89
* 1 12093
+ 12098 51
= 51 12099
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
imp 12097 12104
imp 12105 89
* 168 51
s 12107
= 7 12108
imp 12109 89
all 12110
imp 12111 89
* 1 12108
+ 12113 5
= 51 12114
imp 12115 89
all 12116
imp 12117 89
imp 12118 89
imp 12112 12119
imp 12120 89
s 2856
+ 12122 1
* 286 51
s 12124
= 12123 12125
imp 12126 89
all 12127
imp 12128 89
* 1 12125
+ 12130 2856
= 51 12131
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
imp 12129 12136
imp 12137 89
imp 12121 12138
imp 554 12139
all 12140
all 12141
imp 12106 89
imp 12142 12143
imp 12144 89
imp 12145 89
imp 12106 12146
imp 12147 89
spec 12088 51 3088
+ 246 0
= 12150 12093
spec 12095 0 3088
= 12150 1
+ 51 51
= 1 12093
= 12093 1
= 1 12154
= 12154 1
+ 51 0
s 12159
= 12160 193
add0 51
law 12162
refl 12160
law 12164
subst 12161 12159 51 12163 12165
addS 51 0
law 12167
subst 12158 12160 246 12166 12168
refl 12154
law 12170
subst 12157 12154 246 12169 12171
= 12093 193
spec 56 51 3088
refl 12093
law 12175
subst 12173 12092 51 12174 12176
subst 12156 246 12154 12172 12177
subst 12155 12093 12154 12178 12176
+ 12154 0
add0 12154
law 12181
= 12150 11038
refl 12150
law 12184
subst 12183 246 12154 12172 12185
subst 12153 12180 12154 12182 12186
subst 12153 12154 12093 12179 12187
mp 12151 12152 12188
intro 12189
mp 12097 3088 12190
* 0 12093
+ 12192 51
= 51 12193
spec 12101 0 3088
= 1 12193
= 12193 1
+ 0 51
spec 3 51 3088
+ 1 51
= 12193 12200
= 12192 1
* 0 12154
spec 49 12154 3088
= 12192 48
refl 12192
law 12206
subst 12205 12093 12154 12178 12207
subst 12202 12203 0 12204 12208
refl 12193
law 12210
subst 12201 12192 0 12209 12211
subst 12197 12198 51 12199 12212
subst 12196 12193 51 12213 12211
mp 12194 12195 12214
intro 12215
mp 12103 12191 12216
intro 12217
mp 12106 3088 12218
= 169 17
imp 12220 89
all 12221
imp 12222 89
spec 181 5 3088
= 2 17
imp 12225 89
all 12226
imp 12227 89
= 232 0
imp 12229 89
all 12230
imp 12231 89
imp 97 2935
imp 12232 12233
all 3297
spec 125 6 3088
spec 12235 0 12236
spec 12234 5 12237
mp 554 12238 3088
spec 97 5 3088
mp 12228 12239 12240
mp 12223 12224 12241
intro 12242
dne 12243
intro 12244
intro 12245
gen 12246
gen 12247
mp 12142 3088 12248
mp 12106 12249 12218
intro 12250
mp 12145 12219 12251
intro 12252
mp 12148 12149 12253
intro 12254
mp 12090 12091 12255
intro 12256
gen 12257
mp 2499 12049 12258
intro 12259
imp 554 1440
= 1442 242
imp 1237 1500
imp 12263 89
imp 12264 89
imp 12262 12265
imp 12266 89
imp 12267 89
all 12268
imp 12269 89
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
imp 12228 12279
imp 12280 89
imp 12261 12281
imp 12282 89
imp 12232 191
= 2 112
imp 12285 89
all 12286
imp 12287 89
= 1442 244
imp 336 2433
imp 12290 89
imp 12291 89
imp 12289 12292
imp 12293 89
imp 12294 89
all 12295
imp 12296 89
imp 12297 89
all 12298
imp 12299 89
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 12288 12306
imp 12307 89
imp 12284 12308
imp 12309 89
= 5 55
imp 12310 12311
imp 813 12312
imp 3971 12313
imp 4047 2293
imp 12315 89
imp 12316 89
imp 1491 12317
imp 12318 89
imp 12319 89
all 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 2454 2216
imp 1491 12326
imp 12325 12327
all 12328
= 1306 0
imp 12330 89
all 12331
imp 12332 89
imp 12333 191
= 2 635
imp 12335 89
all 12336
imp 12337 89
= 1442 337
imp 1356 2433
imp 12340 89
imp 12341 89
imp 12339 12342
imp 12343 89
imp 12344 89
all 12345
imp 12346 89
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
imp 12338 12356
imp 12357 89
imp 12334 12358
imp 12359 89
imp 12360 2293
imp 12361 89
imp 12362 89
imp 1491 12363
imp 12364 89
imp 12365 89
all 12366
imp 12367 89
imp 12368 89
all 12369
imp 12370 89
imp 3960 2216
imp 1491 12372
imp 12371 12373
all 12374
all 12375
= 3204 244
imp 12377 89
all 12378
imp 12379 89
imp 12380 191
= 1313 347
imp 12382 89
all 12383
imp 12384 89
= 1318 263
imp 3250 2270
imp 12387 89
imp 12388 89
imp 12386 12389
imp 12390 89
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
all 12398
imp 12399 89
imp 12400 89
all 12401
imp 12402 89
imp 12385 12403
imp 12404 89
imp 12381 12405
imp 12406 89
imp 12407 2293
imp 12408 89
imp 12409 89
imp 375 12410
imp 12411 89
imp 12412 89
all 12413
imp 12414 89
imp 12415 89
all 12416
imp 12417 89
= 2317 127
imp 12419 89
all 12420
imp 12421 89
imp 12422 191
= 128 244
imp 12424 89
all 12425
imp 12426 89
= 1629 308
imp 2353 2194
imp 12429 89
imp 12430 89
imp 12428 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
imp 12427 12445
imp 12446 89
imp 12423 12447
imp 12448 89
imp 12449 2216
imp 2190 12450
imp 12418 12451
all 12452
all 12453
all 12454
spec 2311 5 3088
spec 12455 0 12456
spec 12376 1 12457
spec 12329 51 12458
spec 12314 51 12459
mp 2465 12460 3088
mp 813 12461 3088
spec 1521 5 3088
mp 12283 12462 12463
subst 104 12092 51 12174 12464
intro 12465
gen 12466
gen 12467
mp 2468 12260 12468
intro 12469
+ 11362 1
= 12471 17
imp 12472 89
all 12473
imp 12474 89
= 232 11362
imp 12476 89
all 12477
imp 12478 89
= 346 11385
imp 12480 89
all 12481
imp 12482 89
+ 11385 1
= 12484 5
imp 12485 89
all 12486
imp 12487 89
imp 12488 3295
imp 12483 12489
spec 3308 11399 3309
spec 12490 5 12491
= 168 11399
imp 10956 3295
spec 110 168 3088
spec 12494 11399 12495
= 1 11362
= 11362 1
= 11362 193
refl 11399
law 12500
subst 12499 7362 17 7375 12501
subst 12498 168 10957 10974 12502
subst 12498 10957 10952 10958 12503
subst 12497 11399 10952 12504 12501
subst 10956 10952 11399 12505 10975
mp 12493 12496 12506
mp 12479 12492 12507
= 7233 17
imp 12509 89
all 12510
imp 12511 89
= 12471 2856
imp 12513 89
all 12514
imp 12515 89
= 12484 6582
imp 12517 89
all 12518
imp 12519 89
= 8368 5
imp 12521 89
all 12522
imp 12523 89
imp 12524 12488
imp 12520 12525
* 51 242
s 12527
+ 12528 1
= 12529 17
imp 12530 89
all 12531
imp 12532 89
= 12529 5
imp 12534 89
all 12535
imp 12536 89
imp 108 12537
imp 12533 12538
all 12539
spec 125 11399 3088
spec 12540 7217 12541
spec 12526 5 12542
= 113 112
imp 12544 89
all 12545
imp 12546 89
= 247 17
imp 12548 89
all 12549
imp 12550 89
= 12484 69
imp 12552 89
all 12553
imp 12554 89
imp 1057 12555
imp 881 12556
imp 12551 12557
+ 11399 1
= 12559 148
imp 12560 89
all 12561
imp 12562 89
imp 108 12563
imp 748 12564
imp 2888 12565
all 12566
all 12567
spec 2245 51 3088
spec 12568 1 12569
spec 12567 17 12570
spec 12558 17 12571
imp 8518 2316
imp 2945 12573
imp 108 2316
imp 12551 12575
all 12576
spec 125 246 3088
spec 12577 112 12578
spec 12574 1 12579
mp 2901 12580 3088
imp 6156 8518
spec 2260 112 3088
spec 12582 1 12583
mp 410 12584 3088
mp 1057 12581 12585
mp 2316 12572 12586
imp 2401 752
imp 2327 12588
imp 8495 752
imp 8473 12590
all 12591
spec 2265 127 3088
spec 12592 112 12593
spec 12589 17 12594
mp 1628 12595 3088
mp 2608 12596 3088
mp 991 12587 12597
spec 92 17 3088
mp 12547 12598 12599
mp 12516 12543 12600
= 7217 5
= 2856 1
imp 12603 12524
spec 110 7217 3088
spec 12604 5 12605
imp 2291 2865
imp 12607 89
imp 12608 89
imp 375 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
all 12615
imp 12616 89
imp 3402 2293
imp 12618 89
imp 12619 89
imp 1944 12620
imp 12621 89
imp 12622 89
all 12623
imp 12624 89
imp 12625 89
all 12626
imp 12627 89
imp 2401 2216
imp 1272 12629
imp 12628 12630
imp 3537 6313
imp 12632 89
imp 12633 89
imp 1700 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 2291 2864
imp 375 12643
imp 12642 12644
all 12645
imp 3402 2216
imp 1944 12647
imp 5323 12648
all 12649
all 12650
= 4530 244
imp 12652 89
all 12653
imp 12654 89
imp 12655 191
= 1313 263
imp 12657 89
all 12658
imp 12659 89
= 1318 1357
imp 4578 2270
imp 12662 89
imp 12663 89
imp 12661 12664
imp 12665 89
imp 12666 89
all 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
all 12676
imp 12677 89
imp 12660 12678
imp 12679 89
imp 12656 12680
imp 12681 89
imp 12682 2293
imp 12683 89
imp 12684 89
imp 375 12685
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
imp 12690 89
all 12691
imp 12692 89
imp 4109 2216
imp 2190 12694
imp 12693 12695
all 12696
all 12697
all 12698
spec 2311 127 3088
spec 12699 112 12700
spec 12651 5 12701
spec 12646 1 12702
spec 12631 17 12703
mp 12617 12704 3088
mp 410 12705 3088
mp 2608 12706 3088
subst 3107 5 7217 12707 3159
mp 12602 12606 12708
mp 12512 12601 12709
mp 12475 12508 12710
mp 236 3088 12711
intro 12712
gen 12713
mp 8599 8600 12714
intro 12715
dne 12716
intro 12717
intro 12718
gen 12719
gen 12720
intro 12721
intro 12722
gen 12723
gen 12724
mp 2420 12470 12725
intro 12726
= 64 6267
= 2317 350
imp 12729 89
all 12730
imp 12731 89
+ 355 244
= 17 12733
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
imp 12732 12738
imp 12739 89
imp 12740 89
imp 344 12741
imp 12742 89
imp 12743 89
imp 262 12744
imp 12745 89
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
all 12750
imp 12751 89
imp 9450 3991
imp 336 12753
imp 7624 104
imp 1700 12755
all 12756
spec 1603 242 3088
spec 12757 5 12758
spec 12754 112 12759
mp 375 12760 3088
mp 12752 12761 3088
subst 3107 5 112 12762 3159
= 7269 6267
imp 1310 2577
imp 1393 2584
imp 12766 89
imp 12767 89
imp 1356 12768
imp 12769 89
imp 12770 89
imp 1319 12771
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 1317 12785
imp 12786 89
imp 12765 12787
imp 12788 89
imp 3402 104
imp 6312 12790
imp 3445 1623
imp 3513 1706
imp 12793 89
imp 12794 89
imp 3489 12795
imp 12796 89
imp 12797 89
imp 3453 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
all 12804
imp 12805 89
imp 12806 89
all 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
imp 3451 12812
imp 12813 89
imp 12792 12814
imp 12815 89
imp 3537 104
imp 12816 12817
all 12818
imp 5129 1623
imp 3633 1947
imp 12821 89
imp 12822 89
imp 5135 12823
imp 12824 89
imp 12825 89
all 12826
imp 12827 89
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
all 12832
imp 12833 89
imp 12834 89
all 12835
imp 12836 89
imp 5134 12837
imp 12838 89
imp 12820 12839
imp 12840 89
imp 5156 104
imp 12841 12842
all 12843
all 12844
spec 1998 244 3088
spec 12845 242 12846
spec 12819 1 12847
spec 12791 17 12848
mp 2291 12849 3088
mp 12789 12850 3088
subst 3995 1 17 12851 4015
refl 870
law 12853
subst 12764 17 1 12852 12854
subst 12728 112 5 12763 12855
subst 4197 59 870 12856 3088
intro 12857
mp 2292 3088 3088
intro 12859
intro 12860
mp 2294 3088 12861
intro 12862
dne 12863
mp 2292 12858 12864
intro 12865
mp 2291 3088 3088
intro 12867
intro 12868
mp 2294 3088 12869
intro 12870
dne 12871
mp 2291 12866 12872
intro 12873
mp 2295 3088 3088
intro 12875
intro 12876
mp 2297 3088 12877
intro 12878
dne 12879
mp 2295 12874 12880
intro 12881
mp 375 3088 3088
intro 12883
intro 12884
mp 2297 3088 12885
intro 12886
dne 12887
mp 375 12882 12888
intro 12889
mp 2298 12890 3088
mp 6195 3088 12891
intro 12892
gen 12893
mp 2300 3088 12894
intro 12895
dne 12896
mp 6160 3088 12897
intro 12898
gen 12899
mp 2303 3088 12900
intro 12901
dne 12902
intro 12903
intro 12904
intro 12905
gen 12906
gen 12907
gen 12908
gen 12909
gen 12910
mp 2312 12727 12911
intro 12912
= 602 242
imp 12914 89
all 12915
imp 12916 89
= 0 127
imp 12918 89
spec 3184 127 3185
spec 97 127 3088
mp 3938 12920 12921
= 0 17
spec 8611 17 8612
spec 8622 17 8623
mp 336 12925 3088
mp 991 12924 12926
subst 6012 17 0 3088 6020
mp 12923 12927 12928
intro 12929
= 112 1
= 82 0
subst 7719 127 0 3088 7741
* 69 0
= 12934 1
* 64 0
mul0 64
law 12937
= 12934 10984
= 70 7217
spec 66 5 3088
spec 12940 1 12941
refl 1273
law 12943
subst 12939 59 64 12942 12944
subst 12935 12936 0 12938 12945
subst 12932 0 127 12933 12946
* 69 242
= 1 12948
imp 3346 2940
imp 3378 9207
imp 12951 89
imp 12952 89
imp 3250 12953
imp 12954 89
imp 12955 89
imp 3354 12956
imp 12957 89
imp 12958 89
all 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
imp 3352 12970
imp 12971 89
imp 12950 12972
imp 12973 89
* 70 242
= 12975 112
imp 6156 12976
imp 336 12977
imp 6359 12978
imp 6680 12979
imp 12974 12980
+ 635 242
= 12982 347
= 1306 1640
imp 12984 89
all 12985
imp 12986 89
+ 1645 635
= 17 12988
imp 12989 89
all 12990
imp 12991 89
imp 12992 89
imp 12987 12993
imp 12994 89
imp 12995 89
imp 1637 12996
imp 12997 89
imp 12998 89
imp 262 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
= 2579 127
imp 8591 13008
imp 1700 13009
imp 13007 13010
imp 12983 13011
imp 10131 13012
all 13013
+ 347 244
= 13015 308
imp 9450 3314
imp 2377 13017
imp 2353 13018
imp 13016 13019
imp 10156 13020
all 13021
all 13022
imp 410 1395
imp 1393 13024
imp 1356 13025
imp 1319 13026
imp 10213 13027
all 13028
all 13029
all 13030
imp 4907 1311
imp 4939 1399
imp 13033 89
imp 13034 89
imp 4821 13035
imp 13036 89
imp 13037 89
imp 4915 13038
imp 13039 89
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
all 13044
imp 13045 89
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
imp 4913 13052
imp 13053 89
imp 13032 13054
imp 13055 89
imp 3378 1605
imp 3250 13057
imp 3354 13058
imp 13056 13059
all 13060
all 13061
all 13062
all 13063
imp 5076 1311
imp 5026 1402
imp 13066 89
imp 13067 89
imp 5082 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
all 13074
imp 13075 89
imp 13076 89
all 13077
imp 13078 89
imp 13079 89
all 13080
imp 13081 89
imp 5081 13082
imp 13083 89
imp 13065 13084
imp 13085 89
imp 3489 1606
imp 6240 13087
imp 13086 13088
all 13089
all 13090
all 13091
all 13092
all 13093
spec 1615 244 3088
spec 13094 242 13095
spec 13064 127 13096
spec 13031 112 13097
spec 13023 17 13098
spec 13014 5 13099
spec 12981 1 13100
mp 1423 13101 3088
mp 245 13102 3088
mp 336 13103 3088
mp 375 13104 3088
mp 410 13105 3088
refl 411
law 13107
subst 12949 411 17 13106 13108
subst 12931 411 0 12947 13109
mp 2577 12930 13110
intro 13111
subst 191 0 127 3088 3190
mp 1311 13112 13113
intro 13114
mp 12919 12922 13115
mp 12917 3088 13116
intro 13117
gen 13118
mp 8599 8600 13119
intro 13120
dne 13121
mp 881 3088 13122
intro 13123
gen 13124
mp 6158 6159 13125
intro 13126
dne 13127
mp 991 3088 13128
intro 13129
gen 13130
mp 6158 6159 13131
intro 13132
dne 13133
mp 748 3088 13134
intro 13135
gen 13136
mp 240 3088 13137
intro 13138
dne 13139
intro 13140
intro 13141
gen 13142
gen 13143
gen 13144
mp 2266 12913 13145
intro 13146
imp 1623 89
= 814 5
imp 13149 89
all 13150
imp 13151 89
imp 192 121
imp 13152 13153
spec 2253 5 3088
spec 13154 1 13155
imp 1564 13152
imp 991 13157
spec 2257 5 3088
spec 13158 1 13159
= 0 5
imp 13161 89
spec 3184 5 3185
mp 12228 13163 12240
subst 191 0 5 3088 3190
mp 1623 3088 13165
intro 13166
mp 13162 13164 13167
mp 748 13160 13168
mp 1172 13169 3088
mp 2250 13156 13170
spec 8611 1 8612
imp 1564 752
spec 1884 5 3088
spec 13173 1 13174
mp 1172 13175 3088
mp 752 13172 13176
subst 3995 1 0 3088 4015
mp 3181 13177 13178
intro 13179
mp 192 13171 13180
mp 108 3088 13181
intro 13182
subst 3107 5 0 3088 3159
spec 97 1 3088
subst 204 0 5 13184 13185
mp 108 3088 13186
intro 13187
mp 13148 13183 13188
intro 13189
dne 13190
intro 13191
gen 13192
gen 13193
mp 2261 13147 13194
intro 13195
= 17 193
imp 13197 89
all 13198
spec 859 5 3088
mp 748 13200 3088
= 17 58
imp 13202 89
imp 1172 13203
imp 13204 89
imp 13205 89
all 13206
= 169 306
imp 13208 89
all 13209
imp 13210 89
imp 13211 302
all 13212
all 13213
* 11443 5
s 13215
= 346 13216
imp 13217 89
all 13218
imp 13219 89
* 1 13216
+ 13221 127
= 17 13222
imp 13223 89
all 13224
imp 13225 89
imp 13226 89
imp 13220 13227
imp 13228 89
imp 13229 89
imp 13214 13230
imp 13231 89
imp 13232 89
imp 262 13233
imp 13234 89
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
all 13239
imp 13240 89
spec 1574 1 3088
spec 1573 5 13242
= 307 7586
imp 13244 89
all 13245
imp 13246 89
+ 7591 242
= 17 13248
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
imp 13247 13253
imp 13254 89
imp 13255 89
imp 7585 13256
imp 13257 89
imp 13258 89
imp 262 13259
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
all 13265
imp 13266 89
subst 13267 17 193 3088 3088
mp 13241 13243 13268
= 7269 112
imp 13270 89
all 13271
imp 13272 89
spec 13271 1 3088
= 6610 1
subst 6012 17 58 3088 6020
= 6610 64
refl 814
law 13278
subst 13277 112 6 3088 13279
subst 13275 58 17 13276 13280
mp 815 13274 13281
intro 13282
intro 13283
mp 13202 3088 3088
intro 13285
intro 13286
mp 13204 3088 13287
intro 13288
dne 13289
mp 13202 13284 13290
intro 13291
mp 1172 3088 3088
intro 13293
intro 13294
mp 13204 3088 13295
intro 13296
dne 13297
mp 1172 13292 13298
intro 13299
mp 13205 13300 3088
mp 13273 3088 13301
intro 13302
gen 13303
mp 13207 13269 13304
intro 13305
dne 13306
mp 818 3088 13307
intro 13308
gen 13309
mp 13199 13201 13310
intro 13311
dne 13312
intro 13313
intro 13314
gen 13315
gen 13316
mp 2258 13196 13317
intro 13318
= 7695 17
imp 13320 89
all 13321
imp 13322 89
= 113 148
imp 13324 89
all 13325
imp 13326 89
= 128 146
imp 13328 89
all 13329
imp 13330 89
= 147 5
imp 13332 89
all 13333
imp 13334 89
imp 13335 1057
imp 13331 13336
= 2323 17
imp 13338 89
all 13339
imp 13340 89
imp 108 8518
imp 13341 13342
all 13343
spec 125 17 3088
spec 13344 70 13345
spec 13337 5 13346
= 128 6610
imp 13348 89
all 13349
imp 13350 89
imp 752 13351
spec 835 17 3088
spec 13352 1 13353
spec 3184 1 3185
mp 97 13355 13185
subst 191 0 1 3088 3190
mp 191 3088 13357
intro 13358
mp 3182 13356 13359
mp 752 13354 13360
mp 13327 13347 13361
= 148 1
imp 13363 13335
spec 110 70 3088
spec 13364 5 13365
mp 2247 13366 3088
mp 13323 13362 13367
intro 13368
* 17 0
mul0 17
law 13371
= 148 814
refl 70
law 13374
subst 13373 1 0 3088 13375
subst 13363 13370 0 13372 13376
= 1 148
subst 13378 70 5 3088 13375
subst 3991 70 0 13377 13379
mp 1623 3088 13380
intro 13381
mp 192 13369 13382
mp 117 3088 13383
intro 13384
gen 13385
mp 2249 3088 13386
intro 13387
dne 13388
intro 13389
intro 13390
gen 13391
gen 13392
mp 2254 13319 13393
intro 13394
+ 7715 1
= 13396 148
imp 13397 89
all 13398
imp 13399 89
= 2235 7715
imp 13401 89
all 13402
imp 13403 89
s 6628
+ 13405 1
= 13406 7934
imp 13407 89
all 13408
imp 13409 89
+ 7934 1
= 13411 5
imp 13412 89
all 13413
imp 13414 89
= 13406 5
imp 13416 89
all 13417
imp 13418 89
imp 13415 13419
imp 13410 13420
* 244 127
s 13422
+ 13423 1
= 13424 17
imp 13425 89
all 13426
imp 13427 89
= 13424 5
imp 13429 89
all 13430
imp 13431 89
imp 108 13432
imp 13428 13433
all 13434
s 148
spec 125 13436 3088
spec 13435 2568 13437
spec 13421 70 13438
+ 146 51
+ 13440 1
= 13441 7715
imp 13442 89
all 13443
imp 13444 89
= 2235 13440
imp 13446 89
all 13447
imp 13448 89
+ 6628 51
= 13406 13450
imp 13451 89
all 13452
imp 13453 89
+ 13450 1
= 13455 5
imp 13456 89
all 13457
imp 13458 89
imp 13459 13419
imp 13454 13460
+ 148 51
spec 13435 13462 13437
spec 13461 2568 13463
= 13436 13462
= 2234 1
imp 13466 13419
spec 110 13436 3088
spec 13467 13462 13468
+ 51 2856
= 1 13440
= 13440 1
+ 2856 51
= 8368 8393
spec 15 2856 3088
spec 13474 51 13475
= 13440 12200
spec 7847 5 7848
refl 13462
law 13479
subst 13477 148 2856 13478 13480
subst 13472 13473 13470 13476 13481
subst 13471 13462 13470 13482 13480
+ 6582 51
= 1 13484
= 13484 1
+ 2856 0
s 13487
+ 6582 0
s 13489
= 13490 193
add0 2856
law 13492
refl 13488
law 13494
subst 13491 13487 2856 13493 13495
addS 2856 0
law 13497
subst 13486 13488 12122 13496 13498
refl 13473
law 13500
subst 13485 13473 12122 13499 13501
= 2234 193
refl 13436
law 13504
subst 13503 148 2856 13478 13505
subst 13466 12122 13473 13502 13506
subst 13466 13473 13470 13476 13507
subst 13466 13470 13462 13483 13508
mp 13465 13469 13509
mp 13449 13464 13510
+ 146 17
+ 13512 1
= 13513 7715
imp 13514 89
all 13515
imp 13516 89
= 13441 13512
imp 13518 89
all 13519
imp 13520 89
+ 6628 112
= 13455 13522
imp 13523 89
all 13524
imp 13525 89
+ 13522 1
= 13527 5
imp 13528 89
all 13529
imp 13530 89
imp 13531 13459
imp 13526 13532
+ 13422 51
+ 13534 1
= 13535 17
imp 13536 89
all 13537
imp 13538 89
= 13535 5
imp 13540 89
all 13541
imp 13542 89
imp 108 13543
imp 13539 13544
all 13545
+ 148 5
spec 125 13462 3088
spec 13546 13547 13548
spec 13533 2568 13549
= 147 146
imp 13551 89
all 13552
imp 13553 89
+ 6628 1
= 13555 6628
imp 13556 89
all 13557
imp 13558 89
+ 6628 5
= 13455 13560
imp 13561 89
all 13562
imp 13563 89
imp 752 13564
imp 13559 13565
+ 13422 1
= 13567 13422
imp 13568 89
all 13569
imp 13570 89
+ 13422 17
+ 13572 1
+ 13422 5
= 13573 13574
imp 13575 89
all 13576
imp 13577 89
imp 108 13578
imp 13571 13579
all 13580
+ 8967 1
= 13582 112
imp 13583 89
all 13584
imp 13585 89
+ 8967 17
+ 13587 1
= 13588 135
imp 13589 89
all 13590
imp 13591 89
imp 108 13592
imp 13586 13593
all 13594
all 13595
spec 144 148 3088
spec 13596 148 13597
spec 13581 51 13598
spec 13566 5 13599
spec 92 148 3088
mp 13554 13600 13601
mp 748 13602 3088
mp 13521 13550 13603
= 13547 2568
= 13512 1
imp 13606 13531
spec 110 13547 3088
spec 13607 2568 13608
= 1 7715
= 7715 1
* 7754 5
* 7756 17
= 13613 1
+ 248 148
+ 7362 146
= 13616 1
+ 5 148
+ 17 146
= 13619 25
refl 13618
law 13621
subst 13620 148 2856 13478 13622
+ 1 146
= 13616 13624
spec 56 5 3088
refl 13615
law 13627
subst 13625 248 5 13626 13628
subst 13617 13618 8364 13623 13629
* 7756 1
+ 55 7269
= 13631 13632
spec 7387 112 7388
spec 13633 5 13634
subst 13614 13615 8364 13630 13635
= 7715 7217
refl 2568
law 13638
subst 13637 231 7754 7801 13639
subst 13611 13612 8364 13636 13640
subst 13610 2568 8364 13641 13639
+ 2856 5
spec 13474 5 13475
= 13512 42
refl 13547
law 13646
subst 13645 148 2856 13478 13647
subst 13606 13643 8364 13644 13648
subst 13606 8364 2568 13642 13649
mp 13605 13609 13650
mp 13517 13604 13651
mp 13445 13511 13652
mp 13404 13439 13653
= 13411 6610
imp 13655 89
all 13656
imp 13657 89
imp 121 13658
imp 1622 13659
+ 6270 1
= 13661 8760
imp 13662 89
all 13663
imp 13664 89
imp 108 13665
imp 2321 13666
all 13667
+ 8676 1
= 13669 148
imp 13670 89
all 13671
imp 13672 89
imp 108 13673
imp 3024 13674
all 13675
all 13676
spec 157 231 3088
spec 13677 17 13678
spec 13668 5 13679
spec 13660 1 13680
mp 1889 13681 3088
mp 108 13682 3088
mp 13400 13654 13683
intro 13684
intro 13685
intro 13686
gen 13687
gen 13688
gen 13689
gen 13690
mp 2246 13395 13691
intro 13692
spec 1208 1 3088
imp 2412 89
all 13695
imp 13696 89
imp 1993 89
all 13698
imp 3301 191
= 25 242
imp 13701 89
all 13702
imp 13703 89
= 243 347
imp 1665 419
imp 13706 89
imp 13707 89
imp 13705 13708
imp 13709 89
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
imp 13704 13722
imp 13723 89
imp 13700 13724
imp 13725 89
imp 13726 89
all 13727
imp 13728 89
spec 2165 17 3088
spec 13729 5 13730
imp 3203 89
= 870 59
imp 13733 89
imp 2401 13734
imp 13735 89
imp 13736 89
imp 1272 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
spec 3202 59 3088
= 307 385
imp 13747 89
all 13748
imp 13749 89
+ 390 242
= 17 13751
imp 13752 89
all 13753
imp 13754 89
imp 13755 89
imp 13750 13756
imp 13757 89
imp 13758 89
imp 382 13759
imp 13760 89
imp 13761 89
imp 262 13762
imp 13763 89
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
all 13768
imp 13769 89
= 69 70
imp 13771 89
imp 2215 13772
imp 13773 89
imp 13774 89
imp 13770 13775
imp 13776 89
imp 13777 89
all 13778
imp 13779 89
spec 13743 5 3088
= 59 59
imp 13782 89
imp 1993 13783
imp 13784 89
imp 13785 89
imp 1599 13786
imp 13787 89
spec 13778 1 3088
mp 1599 3088 3088
mp 1993 3088 3088
mp 13782 13791 8635
intro 13792
mp 13785 13790 13793
intro 13794
mp 13788 13789 13795
intro 13796
mp 13780 13781 13797
intro 13798
mp 13745 13746 13799
intro 13800
mp 13732 3088 13801
intro 13802
gen 13803
mp 13699 13731 13804
intro 13805
dne 13806
mp 13697 3088 13807
intro 13808
gen 13809
mp 1207 13694 13810
intro 13811
dne 13812
gen 13813
gen 13814
mp 2233 13693 13815
intro 13816
= 11444 17
imp 13818 89
all 13819
imp 13820 89
imp 13821 191
= 25 231
imp 13823 89
all 13824
imp 13825 89
= 243 383
= 307 2047
imp 13828 89
all 13829
imp 13830 89
+ 2052 242
= 17 13832
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
imp 13831 13837
imp 13838 89
imp 13839 89
imp 2044 13840
imp 13841 89
imp 13842 89
imp 262 13843
imp 13844 89
imp 13845 89
all 13846
imp 13847 89
imp 13848 89
all 13849
imp 13850 89
imp 13851 419
imp 13852 89
imp 13853 89
imp 13827 13854
imp 13855 89
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
all 13866
imp 13867 89
imp 13826 13868
imp 13869 89
imp 13822 13870
imp 13871 89
imp 13872 89
all 13873
imp 13874 89
all 13875
imp 2165 13876
all 13877
imp 748 191
= 25 0
imp 13880 89
all 13881
imp 13882 89
= 243 0
= 307 249
imp 13885 89
all 13886
imp 13887 89
+ 254 242
= 17 13889
imp 13890 89
all 13891
imp 13892 89
imp 13893 89
imp 13888 13894
imp 13895 89
imp 13896 89
imp 801 13897
imp 13898 89
imp 13899 89
imp 262 13900
imp 13901 89
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
all 13906
imp 13907 89
imp 13908 419
imp 13909 89
imp 13910 89
imp 13884 13911
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
all 13923
imp 13924 89
imp 13883 13925
imp 13926 89
imp 13879 13927
imp 13928 89
imp 13929 89
all 13930
imp 13931 89
all 13932
ind 2165
imp 752 1210
imp 216 89
all 13936
imp 13937 89
= 1212 0
imp 13908 1281
imp 13940 89
imp 13941 89
imp 13939 13942
imp 13943 89
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
all 13951
imp 13952 89
imp 13953 89
all 13954
imp 13955 89
imp 13938 13956
imp 13957 89
imp 13935 13958
imp 13959 89
spec 13930 0 3088
imp 752 13960
spec 1304 0 3088
spec 13962 1 13963
mp 752 13964 13360
mp 13960 13961 13965
intro 13966
mp 13932 3088 13967
intro 13968
imp 752 1440
imp 13908 2004
imp 13971 89
imp 13972 89
imp 13939 13973
imp 13974 89
imp 13975 89
all 13976
imp 13977 89
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
all 13982
imp 13983 89
imp 13984 89
all 13985
imp 13986 89
imp 13938 13987
imp 13988 89
imp 13970 13989
imp 13990 89
spec 13930 51 3088
spec 1521 0 3088
subst 13991 0 1 13178 13993
mp 13991 13992 13994
intro 13995
mp 13932 3088 13996
intro 13997
mp 192 13969 13998
intro 13999
dne 14000
gen 14001
mp 13933 13934 14002
spec 198 1 3088
mp 192 14004 3088
= 2097 112
imp 14006 89
all 14007
imp 14008 89
imp 14009 191
= 113 345
imp 14011 89
all 14012
imp 14013 89
= 1895 1245
imp 2131 1972
imp 14016 89
imp 14017 89
imp 14015 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
all 14024
imp 14025 89
imp 14026 89
all 14027
imp 14028 89
imp 14029 89
all 14030
imp 14031 89
imp 14014 14032
imp 14033 89
imp 14010 14034
imp 14035 89
imp 14036 89
all 14037
imp 14038 89
imp 3291 191
= 25 127
imp 14041 89
all 14042
imp 14043 89
= 243 635
imp 1920 419
imp 14046 89
imp 14047 89
imp 14045 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
all 14060
imp 14061 89
imp 14044 14062
imp 14063 89
imp 14040 14064
imp 14065 89
imp 14066 89
all 14067
spec 13729 1 3088
= 1802 127
imp 14070 89
all 14071
imp 14072 89
imp 14073 191
= 128 306
imp 14075 89
all 14076
imp 14077 89
= 1629 348
imp 1843 2194
imp 14080 89
imp 14081 89
imp 14079 14082
imp 14083 89
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
all 14088
imp 14089 89
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
all 14094
imp 14095 89
imp 14078 14096
imp 14097 89
imp 14074 14098
imp 14099 89
imp 14100 89
all 14101
imp 14102 89
= 307 231
imp 14104 89
all 14105
imp 14106 89
imp 14107 191
= 232 242
imp 14109 89
all 14110
imp 14111 89
= 2036 347
imp 1665 2075
imp 14114 89
imp 14115 89
imp 14113 14116
imp 14117 89
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
all 14125
imp 14126 89
imp 14127 89
all 14128
imp 14129 89
imp 14112 14130
imp 14131 89
imp 14108 14132
imp 14133 89
imp 14134 89
all 14135
imp 3140 89
all 14137
imp 14138 89
spec 14139 6 3088
= 7969 242
imp 14141 89
all 14142
imp 14143 89
imp 14144 191
= 2323 383
imp 14146 89
all 14147
imp 14148 89
= 2328 309
imp 8014 2380
imp 14151 89
imp 14152 89
imp 14150 14153
imp 14154 89
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
all 14159
imp 14160 89
imp 14161 89
all 14162
imp 14163 89
imp 14164 89
all 14165
imp 14166 89
imp 14149 14167
imp 14168 89
imp 14145 14169
imp 14170 89
imp 14171 89
all 14172
imp 14173 89
imp 14073 216
imp 1700 1850
imp 14176 89
imp 14177 89
imp 1843 14178
imp 14179 89
imp 14180 89
imp 14079 14181
imp 14182 89
imp 14183 89
all 14184
imp 14185 89
imp 14186 89
all 14187
imp 14188 89
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
imp 14078 14195
imp 14196 89
imp 14175 14197
imp 14198 89
spec 14172 8 3088
= 7969 5
imp 14201 89
all 14202
imp 14203 89
imp 14204 7936
= 8 383
imp 14206 89
all 14207
imp 14208 89
= 1212 309
imp 1272 7944
imp 14211 89
imp 14212 89
imp 8014 14213
imp 14214 89
imp 14215 89
imp 14210 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
all 14228
imp 14229 89
imp 14209 14230
imp 14231 89
imp 14205 14232
imp 14233 89
subst 5421 112 168 3088 5622
= 307 112
imp 14236 89
all 14237
imp 14238 89
imp 14239 1623
= 113 242
imp 14241 89
all 14242
imp 14243 89
= 1895 347
imp 1665 1947
imp 14246 89
imp 14247 89
imp 14245 14248
imp 14249 89
imp 14250 89
all 14251
imp 14252 89
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
all 14257
imp 14258 89
imp 14259 89
all 14260
imp 14261 89
imp 14244 14262
imp 14263 89
imp 14240 14264
imp 14265 89
imp 12422 2577
imp 2353 2587
imp 14268 89
imp 14269 89
imp 12428 14270
imp 14271 89
imp 14272 89
all 14273
imp 14274 89
imp 14275 89
all 14276
imp 14277 89
imp 14278 89
all 14279
imp 14280 89
imp 14281 89
all 14282
imp 14283 89
imp 12427 14284
imp 14285 89
imp 14267 14286
imp 14287 89
= 2317 345
imp 14289 89
all 14290
imp 14291 89
imp 14292 191
= 346 244
imp 14294 89
all 14295
imp 14296 89
= 1740 308
imp 2353 1779
imp 14299 89
imp 14300 89
imp 14298 14301
imp 14302 89
imp 14303 89
all 14304
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
imp 14312 89
all 14313
imp 14314 89
imp 14297 14315
imp 14316 89
imp 14293 14317
imp 14318 89
= 7969 345
imp 14320 89
all 14321
imp 14322 89
imp 14323 13880
= 346 383
imp 14325 89
all 14326
imp 14327 89
= 1740 309
* 59 6679
= 14330 17
imp 14331 89
imp 410 14332
imp 14333 89
imp 14334 89
imp 1776 14335
imp 14336 89
imp 14337 89
imp 8014 14338
imp 14339 89
imp 14340 89
imp 14329 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
imp 14346 89
all 14347
imp 14348 89
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
all 14353
imp 14354 89
imp 14328 14355
imp 14356 89
imp 14324 14357
imp 14358 89
imp 14319 14359
imp 14288 14360
= 1306 242
imp 14362 89
all 14363
imp 14364 89
imp 14365 1623
= 2323 635
imp 14367 89
all 14368
imp 14369 89
= 2328 337
imp 1356 2949
imp 14372 89
imp 14373 89
imp 14371 14374
imp 14375 89
imp 14376 89
all 14377
imp 14378 89
imp 14379 89
all 14380
imp 14381 89
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
imp 14370 14388
imp 14389 89
imp 14366 14390
imp 14391 89
= 1306 306
imp 14393 89
all 14394
imp 14395 89
imp 14396 191
= 307 635
imp 14398 89
all 14399
imp 14400 89
= 3863 337
imp 1356 3891
imp 14403 89
imp 14404 89
imp 14402 14405
imp 14406 89
imp 14407 89
all 14408
imp 14409 89
imp 14410 89
all 14411
imp 14412 89
imp 14413 89
all 14414
imp 14415 89
imp 14416 89
all 14417
imp 14418 89
imp 14401 14419
imp 14420 89
imp 14397 14421
imp 14422 89
= 8040 306
imp 14424 89
all 14425
imp 14426 89
imp 14427 216
= 307 1245
imp 14429 89
all 14430
imp 14431 89
= 3863 1673
imp 3888 1850
imp 14434 89
imp 14435 89
imp 8075 14436
imp 14437 89
imp 14438 89
imp 14433 14439
imp 14440 89
imp 14441 89
all 14442
imp 14443 89
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
all 14451
imp 14452 89
imp 14432 14453
imp 14454 89
imp 14428 14455
imp 14456 89
imp 14423 14457
imp 14392 14458
all 14459
spec 8345 17 8346
spec 14460 5 14461
spec 14361 1 14462
mp 14266 14463 3088
mp 14134 14464 3088
subst 14234 168 112 14235 14465
mp 14199 14200 14466
intro 14467
mp 14174 3088 14468
intro 14469
gen 14470
mp 14136 14140 14471
intro 14472
dne 14473
mp 14103 3088 14474
intro 14475
gen 14476
mp 14068 14069 14477
intro 14478
dne 14479
mp 14039 3088 14480
intro 14481
gen 14482
mp 196 14005 14483
intro 14484
dne 14485
mp 13875 3088 14486
intro 14487
= 11438 5
imp 14489 89
all 14490
imp 14491 89
imp 14492 1440
= 8 168
imp 14494 89
all 14495
imp 14496 89
= 1212 306
imp 5436 302
all 14499
all 14500
= 307 5442
imp 14502 89
all 14503
imp 14504 89
+ 5447 242
= 17 14506
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
imp 14505 14511
imp 14512 89
imp 14513 89
imp 14501 14514
imp 14515 89
imp 14516 89
imp 262 14517
imp 14518 89
imp 14519 89
all 14520
imp 14521 89
imp 14522 89
all 14523
imp 14524 89
imp 14525 2004
imp 14526 89
imp 14527 89
imp 14498 14528
imp 14529 89
imp 14530 89
all 14531
imp 14532 89
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
imp 14497 14542
imp 14543 89
imp 14493 14544
imp 14545 89
spec 13873 51 3088
= 11444 5
imp 14548 89
all 14549
imp 14550 89
imp 14551 1440
= 8 231
imp 14553 89
all 14554
imp 14555 89
= 1212 383
imp 13851 2004
imp 14558 89
imp 14559 89
imp 14557 14560
imp 14561 89
imp 14562 89
all 14563
imp 14564 89
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
all 14569
imp 14570 89
imp 14571 89
all 14572
imp 14573 89
imp 14556 14574
imp 14575 89
imp 14552 14576
imp 14577 89
spec 1521 6 3088
subst 14578 0 1 13178 14579
mp 14546 14547 14580
intro 14581
mp 13875 3088 14582
intro 14583
mp 192 14488 14584
intro 14585
dne 14586
gen 14587
intro 14588
gen 14589
mp 13878 14003 14590
mp 2166 13817 14591
intro 14592
imp 6010 89
= 17 112
imp 14595 89
imp 12931 89
imp 14597 3295
imp 1057 14598
spec 210 17 3088
spec 14599 112 14600
mp 1894 14601 8579
subst 6012 17 112 3088 6020
mp 6010 3088 14603
intro 14604
mp 14596 14602 14605
+ 345 5
= 14607 242
imp 14608 8229
+ 306 17
= 14610 244
imp 14611 8287
all 14612
+ 383 17
= 14614 635
= 8129 1245
imp 14616 89
all 14617
imp 14618 89
imp 14619 216
= 1306 348
imp 14621 89
all 14622
imp 14623 89
= 6695 1638
imp 6731 1850
imp 14626 89
imp 14627 89
imp 8163 14628
imp 14629 89
imp 14630 89
imp 14625 14631
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
imp 14636 89
all 14637
imp 14638 89
imp 14639 89
all 14640
imp 14641 89
imp 14642 89
all 14643
imp 14644 89
imp 14624 14645
imp 14646 89
imp 14620 14647
imp 14648 89
imp 6755 14649
imp 6312 14650
imp 14615 14651
all 14652
all 14653
= 1617 347
imp 4082 1623
imp 3489 1709
imp 14657 89
imp 14658 89
imp 4088 14659
imp 14660 89
imp 14661 89
all 14662
imp 14663 89
imp 14664 89
all 14665
imp 14666 89
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
imp 4087 14673
imp 14674 89
imp 14656 14675
imp 14676 89
= 3441 345
imp 14678 89
all 14679
imp 14680 89
imp 14681 191
= 346 308
imp 14683 89
all 14684
imp 14685 89
= 1740 1365
imp 3489 1779
imp 14688 89
imp 14689 89
imp 14687 14690
imp 14691 89
imp 14692 89
all 14693
imp 14694 89
imp 14695 89
all 14696
imp 14697 89
imp 14698 89
all 14699
imp 14700 89
imp 14701 89
all 14702
imp 14703 89
imp 14686 14704
imp 14705 89
imp 14682 14706
imp 14707 89
= 9167 345
imp 14709 89
all 14710
imp 14711 89
imp 14712 216
= 346 309
imp 14714 89
all 14715
imp 14716 89
= 1740 1366
imp 9201 1853
imp 14719 89
imp 14720 89
imp 14718 14721
imp 14722 89
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
all 14733
imp 14734 89
imp 14717 14735
imp 14736 89
imp 14713 14737
imp 14738 89
imp 14708 14739
imp 14677 14740
imp 14655 14741
all 14742
all 14743
all 14744
spec 1881 127 3088
spec 14745 112 14746
spec 14654 1 14747
spec 14613 17 14748
spec 14609 5 14749
mp 2032 14750 3088
mp 2608 14751 3088
mp 2633 14752 3088
mp 7968 3088 14753
intro 14754
gen 14755
mp 2034 14606 14756
intro 14757
dne 14758
mp 2155 3088 14759
intro 14760
= 1 18
= 13 51
= 232 112
imp 14764 89
all 14765
imp 14766 89
imp 14767 1440
= 1895 244
imp 1944 1497
imp 14770 89
imp 14771 89
imp 336 14772
imp 14773 89
imp 14774 89
imp 14769 14775
imp 14776 89
imp 14777 89
all 14778
imp 14779 89
imp 14780 89
all 14781
imp 14782 89
imp 14783 89
all 14784
imp 14785 89
imp 14786 89
all 14787
imp 14788 89
imp 12547 14789
imp 14790 89
imp 14768 14791
imp 14792 89
imp 14767 1623
imp 336 1947
imp 14795 89
imp 14796 89
imp 14769 14797
imp 14798 89
imp 14799 89
all 14800
imp 14801 89
imp 14802 89
all 14803
imp 14804 89
imp 14805 89
all 14806
imp 14807 89
imp 14808 89
all 14809
imp 14810 89
imp 12547 14811
imp 14812 89
imp 14794 14813
imp 14814 89
= 346 127
imp 14816 89
all 14817
imp 14818 89
imp 14819 2577
= 128 127
imp 14821 89
all 14822
imp 14823 89
= 1629 635
imp 1920 2587
imp 14826 89
imp 14827 89
imp 14825 14828
imp 14829 89
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
all 14834
imp 14835 89
imp 14836 89
all 14837
imp 14838 89
imp 14839 89
all 14840
imp 14841 89
imp 14824 14842
imp 14843 89
imp 14820 14844
imp 14845 89
imp 14819 191
imp 1920 2194
imp 14848 89
imp 14849 89
imp 14825 14850
imp 14851 89
imp 14852 89
all 14853
imp 14854 89
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
all 14859
imp 14860 89
imp 14861 89
all 14862
imp 14863 89
imp 14824 14864
imp 14865 89
imp 14847 14866
imp 14867 89
imp 14868 3991
imp 14846 14869
= 307 242
imp 14871 89
all 14872
imp 14873 89
imp 14874 1623
= 2323 242
imp 14876 89
all 14877
imp 14878 89
= 2328 347
imp 1665 2949
imp 14881 89
imp 14882 89
imp 14880 14883
imp 14884 89
imp 14885 89
all 14886
imp 14887 89
imp 14888 89
all 14889
imp 14890 89
imp 14891 89
all 14892
imp 14893 89
imp 14894 89
all 14895
imp 14896 89
imp 14879 14897
imp 14898 89
imp 14875 14899
imp 14900 89
imp 14874 191
imp 1665 2380
imp 14903 89
imp 14904 89
imp 14880 14905
imp 14906 89
imp 14907 89
all 14908
imp 14909 89
imp 14910 89
all 14911
imp 14912 89
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
all 14917
imp 14918 89
imp 14879 14919
imp 14920 89
imp 14902 14921
imp 14922 89
imp 14923 104
imp 14901 14924
all 14925
= 2317 112
imp 14927 89
all 14928
imp 14929 89
imp 14930 1623
= 113 244
imp 14932 89
all 14933
imp 14934 89
= 1895 308
imp 2353 1947
imp 14937 89
imp 14938 89
imp 14936 14939
imp 14940 89
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
all 14945
imp 14946 89
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
all 14951
imp 14952 89
imp 14935 14953
imp 14954 89
imp 14931 14955
imp 14956 89
imp 14930 191
imp 2353 1972
imp 14959 89
imp 14960 89
imp 14936 14961
imp 14962 89
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
imp 14969 89
all 14970
imp 14971 89
imp 14972 89
all 14973
imp 14974 89
imp 14935 14975
imp 14976 89
imp 14958 14977
imp 14978 89
imp 14979 104
imp 14957 14980
all 14981
all 14982
spec 1998 17 3088
spec 14983 17 14984
spec 14926 5 14985
spec 14870 51 14986
imp 3151 2577
= 1629 127
imp 1467 2587
imp 14990 89
imp 14991 89
imp 14989 14992
imp 14993 89
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
all 14998
imp 14999 89
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
all 15004
imp 15005 89
imp 1057 15006
imp 15007 89
imp 14988 15008
imp 15009 89
subst 15010 112 17 3088 3088
mp 14815 14987 15011
spec 2025 17 3088
mp 14793 15012 15013
subst 3107 5 51 15014 3159
= 602 51
imp 1800 191
imp 1734 15017
spec 3143 168 3144
spec 15018 1 15019
= 7 345
imp 15021 89
all 15022
imp 15023 89
subst 5421 112 17 3088 5622
spec 92 168 3088
subst 15024 17 112 15025 15026
mp 2030 15020 15027
mp 2096 15028 3088
subst 3995 1 0 15029 4015
subst 15016 0 1 15030 12163
subst 14763 51 5 15015 15031
refl 8
law 15033
subst 14762 8 51 15032 15034
imp 15024 1440
= 1740 127
imp 1776 1497
imp 15038 89
imp 15039 89
imp 1467 15040
imp 15041 89
imp 15042 89
imp 15037 15043
imp 15044 89
imp 15045 89
all 15046
imp 15047 89
imp 15048 89
all 15049
imp 15050 89
imp 15051 89
all 15052
imp 15053 89
imp 15054 89
all 15055
imp 15056 89
imp 3295 15057
imp 15058 89
imp 15036 15059
imp 15060 89
= 231 193
refl 168
law 15063
subst 15062 17 112 15025 15064
spec 2025 168 3088
subst 15061 168 231 15065 15066
subst 10897 51 8 15035 15067
mp 2155 3088 15068
intro 15069
mp 14594 14761 15070
intro 15071
dne 15072
mp 2155 3088 15073
intro 15074
= 13 0
= 2 0
= 113 231
imp 15078 89
all 15079
imp 15080 89
imp 1057 3305
imp 1622 15082
imp 108 7730
imp 3113 15084
all 15085
spec 125 231 3088
spec 15086 17 15087
spec 15083 168 15088
mp 1889 15089 3088
spec 102 17 3088
mp 15081 15090 15091
mp 2030 15020 15092
mp 2096 15093 3088
subst 3995 1 0 15094 4015
add0 0
law 15096
subst 15077 0 1 15095 15097
subst 15076 0 5 10872 15098
subst 14762 8 0 15099 15034
= 1802 5
imp 15101 89
all 15102
imp 15103 89
imp 15104 1210
= 8 306
imp 15106 89
all 15107
imp 15108 89
= 1212 348
imp 1843 1281
imp 15111 89
imp 15112 89
imp 15110 15113
imp 15114 89
imp 15115 89
all 15116
imp 15117 89
imp 15118 89
all 15119
imp 15120 89
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
all 15125
imp 15126 89
imp 15109 15127
imp 15128 89
imp 15105 15129
imp 15130 89
imp 15104 15131
spec 1304 231 3088
spec 15132 168 15133
mp 2101 15134 10944
subst 10897 0 8 15100 15135
mp 2155 3088 15136
intro 15137
mp 8570 15075 15138
intro 15139
dne 15140
intro 15141
intro 15142
gen 15143
gen 15144
gen 15145
gen 15146
mp 2161 14593 15147
intro 15148
imp 12223 1440
= 25 17
imp 15151 89
all 15152
imp 15153 89
= 243 242
imp 375 1497
imp 15156 89
imp 15157 89
imp 1237 15158
imp 15159 89
imp 15160 89
imp 15155 15161
imp 15162 89
imp 15163 89
all 15164
imp 15165 89
imp 15166 89
all 15167
imp 15168 89
imp 15169 89
all 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 15154 15175
imp 15176 89
imp 15150 15177
imp 15178 89
* 52 51
= 15180 1
= 11046 5
= 10961 17
= 1492 5
imp 15184 14793
imp 1537 15185
imp 1599 15186
imp 1599 15187
imp 15183 15188
= 7785 112
imp 14819 1440
imp 1700 1497
imp 15192 89
imp 15193 89
imp 1920 15194
imp 15195 89
imp 15196 89
imp 14825 15197
imp 15198 89
imp 15199 89
all 15200
imp 15201 89
imp 15202 89
all 15203
imp 15204 89
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
all 15209
imp 15210 89
imp 14824 15211
imp 15212 89
imp 15191 15213
imp 15214 89
imp 1493 15215
imp 1537 15216
imp 2190 15217
imp 13770 15218
imp 15190 15219
all 15220
= 7787 127
imp 14874 1440
imp 2377 1497
imp 15224 89
imp 15225 89
imp 1665 15226
imp 15227 89
imp 15228 89
imp 14880 15229
imp 15230 89
imp 15231 89
all 15232
imp 15233 89
imp 15234 89
all 15235
imp 15236 89
imp 15237 89
all 15238
imp 15239 89
imp 15240 89
all 15241
imp 15242 89
imp 14879 15243
imp 15244 89
imp 15223 15245
imp 15246 89
imp 1493 15247
imp 1537 15248
imp 1272 15249
imp 1467 15250
imp 15222 15251
all 15252
all 15253
= 2317 244
imp 15255 89
all 15256
imp 15257 89
imp 15258 1440
= 1313 244
imp 15260 89
all 15261
imp 15262 89
= 1318 308
imp 1393 1497
imp 15265 89
imp 15266 89
imp 2353 15267
imp 15268 89
imp 15269 89
imp 15264 15270
imp 15271 89
imp 15272 89
all 15273
imp 15274 89
imp 15275 89
all 15276
imp 15277 89
imp 15278 89
all 15279
imp 15280 89
imp 15281 89
all 15282
imp 15283 89
imp 15263 15284
imp 15285 89
imp 15259 15286
imp 15287 89
imp 1493 15288
imp 410 15289
imp 375 15290
imp 1237 15291
imp 15155 15292
all 15293
all 15294
all 15295
= 1306 635
imp 15297 89
all 15298
imp 15299 89
imp 15300 1311
= 3348 635
imp 15302 89
all 15303
imp 15304 89
= 3353 337
imp 3378 1399
imp 15307 89
imp 15308 89
imp 1356 15309
imp 15310 89
imp 15311 89
imp 15306 15312
imp 15313 89
imp 15314 89
all 15315
imp 15316 89
imp 15317 89
all 15318
imp 15319 89
imp 15320 89
all 15321
imp 15322 89
imp 15323 89
all 15324
imp 15325 89
imp 15305 15326
imp 15327 89
imp 15301 15328
imp 15329 89
imp 412 15330
imp 410 15331
imp 1944 15332
imp 336 15333
imp 14769 15334
all 15335
all 15336
all 15337
all 15338
imp 12380 1311
imp 3250 1402
imp 15341 89
imp 15342 89
imp 12386 15343
imp 15344 89
imp 15345 89
all 15346
imp 15347 89
imp 15348 89
all 15349
imp 15350 89
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
all 15355
imp 15356 89
imp 12385 15357
imp 15358 89
imp 15340 15359
imp 15360 89
imp 412 15361
imp 410 15362
imp 375 15363
imp 1920 15364
imp 14045 15365
all 15366
all 15367
all 15368
all 15369
all 15370
spec 1434 5 3088
spec 15371 5 15372
spec 15339 51 15373
spec 15296 0 15374
spec 15254 1 15375
spec 15221 1 15376
spec 15189 51 15377
add0 5
law 15379
mp 15182 15378 15380
mp 1172 15381 3088
mp 1172 15382 3088
mp 813 15383 3088
* 7283 51
= 15385 1
= 15385 52
refl 15180
law 15388
subst 15387 52 1 7287 15389
subst 15386 52 1 7287 15390
mp 15181 15384 15391
mp 15179 3088 15392
intro 15393
gen 15394
mp 1207 13694 15395
intro 15396
dne 15397
gen 15398
mp 2026 15149 15399
intro 15400
= 127 112
= 242 127
= 244 242
* 244 193
* 242 193
= 15405 15406
* 635 193
= 15408 15405
= 635 244
imp 15409 15410
* 347 193
= 15412 221
= 347 5
imp 15413 15414
all 15415
spec 229 244 3088
spec 15416 242 15417
spec 15411 1 15418
= 5425 7320
* 635 870
= 15421 1
* 242 69
* 870 244
= 15424 1
* 244 870
= 1 15426
= 15426 1
= 15426 7320
refl 15423
law 15430
subst 15429 69 4156 6602 15431
subst 15428 8696 8682 8862 15432
subst 15427 15423 8682 15433 15431
= 15424 5957
refl 12948
law 15436
subst 15435 69 4156 6602 15437
subst 15425 8950 8682 8996 15438
subst 15425 8682 15423 15434 15439
= 1 15424
imp 3445 2940
imp 3513 9207
imp 15443 89
imp 15444 89
imp 3489 15445
imp 15446 89
imp 15447 89
imp 3453 15448
imp 15449 89
imp 15450 89
all 15451
imp 15452 89
imp 15453 89
all 15454
imp 15455 89
imp 15456 89
all 15457
imp 15458 89
imp 15459 89
all 15460
imp 15461 89
imp 3451 15462
imp 15463 89
imp 15442 15464
imp 15465 89
imp 4458 3019
imp 4490 9272
imp 15468 89
imp 15469 89
imp 3633 15470
imp 15471 89
imp 15472 89
imp 4466 15473
imp 15474 89
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
all 15479
imp 15480 89
imp 15481 89
all 15482
imp 15483 89
imp 15484 89
all 15485
imp 15486 89
imp 4464 15487
imp 15488 89
imp 15467 15489
imp 15490 89
* 814 244
= 15492 127
imp 8591 15493
imp 9988 15494
imp 10181 15495
imp 10157 15496
imp 15491 15497
imp 4666 9339
imp 4698 9386
imp 15500 89
imp 15501 89
imp 4578 15502
imp 15503 89
imp 15504 89
imp 4674 15505
imp 15506 89
imp 15507 89
all 15508
imp 15509 89
imp 15510 89
all 15511
imp 15512 89
imp 15513 89
all 15514
imp 15515 89
imp 15516 89
all 15517
imp 15518 89
imp 4672 15519
imp 15520 89
imp 15499 15521
imp 15522 89
= 3313 242
imp 9450 15524
imp 1393 15525
imp 10239 15526
imp 10215 15527
imp 15523 15528
all 15529
imp 4907 9463
imp 4939 9535
imp 15532 89
imp 15533 89
imp 4821 15534
imp 15535 89
imp 15536 89
imp 4915 15537
imp 15538 89
imp 15539 89
all 15540
imp 15541 89
imp 15542 89
all 15543
imp 15544 89
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
all 15549
imp 15550 89
imp 4913 15551
imp 15552 89
imp 15531 15553
imp 15554 89
imp 3378 9562
imp 3250 15556
imp 10273 15557
imp 15555 15558
all 15559
all 15560
imp 6382 9574
imp 6414 9647
imp 15563 89
imp 15564 89
imp 5026 15565
imp 15566 89
imp 15567 89
imp 6390 15568
imp 15569 89
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
all 15574
imp 15575 89
imp 15576 89
all 15577
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
imp 6388 15582
imp 15583 89
imp 15562 15584
imp 15585 89
imp 3513 9672
imp 3489 15587
imp 3453 15588
imp 15586 15589
all 15590
all 15591
all 15592
spec 10388 242 10465
spec 15593 127 15594
spec 15561 112 15595
spec 15530 17 15596
spec 15498 5 15597
mp 15466 15598 3088
mp 10106 15599 3088
mp 9988 15600 3088
mp 1920 15601 3088
mp 1272 15602 3088
subst 15441 12948 112 15603 15437
subst 5422 12948 15423 15440 15604
subst 10599 112 15423 15605 10475
= 1 8670
subst 15607 8667 10480 10606 10604
= 15421 5425
* 244 69
refl 15610
law 15611
subst 15609 69 4156 6602 15612
subst 15422 10643 10480 10775 15613
subst 15422 10480 8667 15608 15614
subst 15422 8667 15423 15606 15615
subst 15420 69 193 3088 15616
mp 15407 15419 15617
mp 15404 3088 15618
intro 15619
gen 15620
mp 8606 8639 15621
intro 15622
dne 15623
mp 15403 3088 15624
intro 15625
gen 15626
mp 8599 8600 15627
intro 15628
dne 15629
mp 15402 3088 15630
intro 15631
gen 15632
mp 8593 8594 15633
intro 15634
dne 15635
mp 6010 3088 15636
intro 15637
gen 15638
mp 8593 8594 15639
intro 15640
dne 15641
mp 37 3088 15642
intro 15643
gen 15644
mp 1893 8579 15645
intro 15646
dne 15647
mp 104 3088 15648
intro 15649
spec 3109 1 3145
mp 1889 15651 3088
mp 1993 15652 3088
subst 3995 1 0 15653 4015
subst 3991 0 1 15654 10871
mp 104 3088 15655
intro 15656
mp 8570 15650 15657
intro 15658
dne 15659
intro 15660
intro 15661
gen 15662
gen 15663
gen 15664
gen 15665
mp 1999 15401 15666
intro 15667
imp 1550 752
all 15669
imp 1884 15670
all 15671
imp 1537 752
all 15673
ind 1884
spec 1538 1 3088
mp 1537 15676 3088
subst 3995 1 51 15677 4015
spec 606 0 3088
subst 752 51 1 15678 15679
intro 15680
gen 15681
mp 15674 15675 15682
imp 2825 302
all 15684
all 15685
imp 15686 2844
imp 15687 89
imp 15688 89
imp 262 15689
imp 15690 89
imp 15691 89
all 15692
imp 15693 89
imp 15694 89
all 15695
imp 15696 89
= 5 476
imp 15698 89
imp 410 15699
imp 15700 89
imp 15701 89
all 15702
imp 15703 89
imp 15697 15704
spec 1574 5 3088
spec 15705 1 15706
mp 1550 15707 3088
subst 3107 5 1565 3088 3159
= 602 231
imp 15710 89
all 15711
imp 15712 89
= 602 345
imp 15714 89
all 15715
imp 15716 89
= 602 457
imp 15718 89
all 15719
imp 15720 89
imp 752 15721
imp 15717 15722
spec 759 168 3088
spec 15723 1 15724
spec 606 17 3088
mp 15713 15725 15726
imp 410 752
spec 15728 1 3088
mp 1564 15729 3088
mp 752 15727 15730
subst 752 1565 5 15709 15731
intro 15732
mp 1566 3088 3088
intro 15734
intro 15735
mp 1568 3088 15736
intro 15737
dne 15738
mp 1566 15733 15739
intro 15740
mp 1564 3088 3088
intro 15742
intro 15743
mp 1568 3088 15744
intro 15745
dne 15746
mp 1564 15741 15747
intro 15748
mp 1569 15749 3088
mp 748 3088 15750
intro 15751
gen 15752
mp 1571 15708 15753
intro 15754
dne 15755
intro 15756
gen 15757
intro 15758
gen 15759
mp 15672 15683 15760
mp 1885 15668 15761
intro 15762
imp 7973 7936
imp 3888 7944
imp 15765 89
imp 15766 89
imp 8014 15767
imp 15768 89
imp 15769 89
imp 7979 15770
imp 15771 89
imp 15772 89
all 15773
imp 15774 89
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
all 15779
imp 15780 89
imp 15781 89
all 15782
imp 15783 89
imp 7978 15784
imp 15785 89
imp 15764 15786
imp 15787 89
= 7712 0
imp 8044 15789
+ 635 244
* 59 15791
= 15792 17
imp 15793 89
imp 410 15794
imp 15795 89
imp 15796 89
imp 8099 15797
imp 15798 89
imp 15799 89
imp 8075 15800
imp 15801 89
imp 15802 89
imp 8051 15803
imp 15804 89
imp 15805 89
all 15806
imp 15807 89
imp 15808 89
all 15809
imp 15810 89
imp 15811 89
all 15812
imp 15813 89
imp 15814 89
all 15815
imp 15816 89
imp 8049 15817
imp 15818 89
imp 15790 15819
imp 15820 89
imp 14619 13939
+ 347 635
* 59 15823
= 15824 17
imp 15825 89
imp 410 15826
imp 15827 89
imp 15828 89
imp 6731 15829
imp 15830 89
imp 15831 89
imp 8163 15832
imp 15833 89
imp 15834 89
imp 14625 15835
imp 15836 89
imp 15837 89
all 15838
imp 15839 89
imp 15840 89
all 15841
imp 15842 89
imp 15843 89
all 15844
imp 15845 89
imp 15846 89
all 15847
imp 15848 89
imp 14624 15849
imp 15850 89
imp 15822 15851
imp 15852 89
* 306 1
* 384 15854
* 15855 1212
= 15856 8676
+ 11764 1
= 15858 5442
imp 15859 89
all 15860
imp 15861 89
+ 5447 8673
= 17 15863
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
imp 15862 15868
imp 15869 89
imp 15870 89
imp 14501 15871
imp 15872 89
imp 15873 89
imp 262 15874
imp 15875 89
imp 15876 89
all 15877
imp 15878 89
imp 15879 89
all 15880
imp 15881 89
+ 11790 1
= 15883 2047
imp 15884 89
all 15885
imp 15886 89
+ 2052 8674
= 17 15888
imp 15889 89
all 15890
imp 15891 89
imp 15892 89
imp 15887 15893
imp 15894 89
imp 15895 89
imp 2044 15896
imp 15897 89
imp 15898 89
imp 262 15899
imp 15900 89
imp 15901 89
all 15902
imp 15903 89
imp 15904 89
all 15905
imp 15906 89
+ 383 306
= 15908 1245
+ 1245 383
= 15910 348
imp 2044 5507
imp 15912 89
imp 15913 89
imp 262 15914
imp 15915 89
imp 15916 89
all 15917
imp 15918 89
imp 15919 89
all 15920
imp 15921 89
* 8676 1
* 15923 1844
= 15924 8673
= 1844 0
imp 9171 15926
+ 308 347
* 59 15928
= 15929 17
imp 15930 89
imp 410 15931
imp 15932 89
imp 15933 89
imp 6826 15934
imp 15935 89
imp 15936 89
imp 9201 15937
imp 15938 89
imp 15939 89
imp 9177 15940
imp 15941 89
imp 15942 89
all 15943
imp 15944 89
imp 15945 89
all 15946
imp 15947 89
imp 15948 89
all 15949
imp 15950 89
imp 15951 89
all 15952
imp 15953 89
imp 9176 15954
imp 15955 89
imp 15927 15956
imp 15957 89
imp 15925 15958
imp 15922 15959
imp 9137 15960
imp 9164 15961
imp 15911 15962
+ 348 1245
= 15964 309
imp 1748 5549
imp 15966 89
imp 15967 89
imp 262 15968
imp 15969 89
imp 15970 89
all 15971
imp 15972 89
imp 15973 89
all 15974
imp 15975 89
= 7939 8674
= 7938 0
imp 9236 15978
+ 337 308
* 59 15980
= 15981 17
imp 15982 89
imp 410 15983
imp 15984 89
imp 15985 89
imp 6930 15986
imp 15987 89
imp 15988 89
imp 9266 15989
imp 15990 89
imp 15991 89
imp 9242 15992
imp 15993 89
imp 15994 89
all 15995
imp 15996 89
imp 15997 89
all 15998
imp 15999 89
imp 16000 89
all 16001
imp 16002 89
imp 16003 89
all 16004
imp 16005 89
imp 9241 16006
imp 16007 89
imp 15979 16008
imp 16009 89
imp 15977 16010
imp 15976 16011
imp 3888 16012
imp 9325 16013
imp 15965 16014
all 16015
+ 309 348
= 16017 1673
= 232 1818
imp 16019 89
all 16020
imp 16021 89
+ 1823 112
= 17 16023
imp 16024 89
all 16025
imp 16026 89
imp 16027 89
imp 16022 16028
imp 16029 89
imp 16030 89
imp 1815 16031
imp 16032 89
imp 16033 89
imp 262 16034
imp 16035 89
imp 16036 89
all 16037
imp 16038 89
imp 16039 89
all 16040
imp 16041 89
= 15791 0
imp 9338 16043
+ 263 337
* 59 16045
= 16046 17
imp 16047 89
imp 410 16048
imp 16049 89
imp 16050 89
imp 7036 16051
imp 16052 89
imp 16053 89
imp 9380 16054
imp 16055 89
imp 16056 89
imp 9345 16057
imp 16058 89
imp 16059 89
all 16060
imp 16061 89
imp 16062 89
all 16063
imp 16064 89
imp 16065 89
all 16066
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
imp 9344 16071
imp 16072 89
imp 16044 16073
imp 16074 89
imp 15793 16075
imp 16042 16076
imp 8099 16077
imp 8075 16078
imp 16018 16079
all 16080
all 16081
= 15823 0
imp 9462 16083
+ 1365 263
* 59 16085
= 16086 17
imp 16087 89
imp 410 16088
imp 16089 89
imp 16090 89
imp 9529 16091
imp 16092 89
imp 16093 89
imp 9505 16094
imp 16095 89
imp 16096 89
imp 9470 16097
imp 16098 89
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
all 16106
imp 16107 89
imp 16108 89
all 16109
imp 16110 89
imp 9468 16111
imp 16112 89
imp 16084 16113
imp 16114 89
imp 15825 16115
imp 410 16116
imp 6731 16117
imp 8163 16118
imp 14625 16119
all 16120
all 16121
all 16122
imp 9573 1311
imp 9641 1399
imp 16125 89
imp 16126 89
imp 9617 16127
imp 16128 89
imp 16129 89
imp 9581 16130
imp 16131 89
imp 16132 89
all 16133
imp 16134 89
imp 16135 89
all 16136
imp 16137 89
imp 16138 89
all 16139
imp 16140 89
imp 16141 89
all 16142
imp 16143 89
imp 9579 16144
imp 16145 89
imp 16124 16146
imp 16147 89
imp 412 16148
imp 410 16149
imp 6826 16150
imp 9201 16151
imp 9177 16152
all 16153
all 16154
all 16155
all 16156
= 243 1329
= 9680 244
imp 16159 89
all 16160
imp 16161 89
imp 16162 1311
= 1313 3223
imp 16164 89
all 16165
imp 16166 89
= 1318 4551
imp 9727 1402
imp 16169 89
imp 16170 89
imp 16168 16171
imp 16172 89
imp 16173 89
all 16174
imp 16175 89
imp 16176 89
all 16177
imp 16178 89
imp 16179 89
all 16180
imp 16181 89
imp 16182 89
all 16183
imp 16184 89
imp 16167 16185
imp 16186 89
imp 16163 16187
imp 16188 89
imp 412 16189
imp 410 16190
imp 375 16191
imp 9266 16192
imp 16158 16193
all 16194
all 16195
all 16196
all 16197
all 16198
spec 1434 1245 3088
spec 16199 383 16200
spec 16157 1212 16201
spec 16123 306 16202
spec 16082 8676 16203
spec 16016 384 16204
spec 15963 15854 16205
= 15910 1
+ 383 242
s 16208
+ 1245 244
s 16210
= 16211 193
refl 16209
law 16213
subst 16212 16208 635 3088 16214
+ 242 244
+ 51 16216
+ 51 16217
= 1 16211
= 16211 1
+ 16217 51
+ 244 635
+ 51 16222
+ 16223 51
= 16224 1
+ 16216 51
+ 51 16226
+ 16222 51
+ 51 16228
= 16229 602
= 16228 1
+ 242 7183
+ 244 602
+ 51 1313
= 16233 16234
+ 635 8
+ 5 3348
= 16236 16237
all 16238
spec 34 242 3088
spec 16239 51 16240
spec 16235 244 16241
+ 242 2690
+ 244 6196
= 16244 1313
refl 16243
law 16246
subst 16245 2690 7183 7189 16247
+ 16222 1
+ 244 3348
= 16249 16250
+ 4652 1
= 16252 16236
all 16253
spec 23 242 3088
spec 16254 244 16255
spec 16251 51 16256
subst 16231 16243 16232 16248 16257
subst 16231 16232 16217 16242 16258
refl 16227
law 16260
subst 16230 16226 16217 16259 16261
+ 16223 1
+ 51 16249
= 16263 16264
spec 9951 16216 9952
spec 16265 51 16266
subst 16225 16227 16218 16262 16267
s 16217
= 1 16224
+ 16217 0
s 16271
+ 16223 0
s 16273
= 16274 193
add0 16217
law 16276
refl 16272
law 16278
subst 16275 16271 16217 16277 16279
addS 16217 0
law 16281
subst 16225 16272 16269 16280 16282
refl 16221
law 16284
subst 16270 16221 16269 16283 16285
= 16210 1
+ 7183 242
+ 7279 244
= 16289 1
+ 51 7938
+ 51 15791
= 16292 602
spec 7187 242 7188
refl 16291
law 16295
subst 16293 7938 16216 16294 16296
+ 7279 1
+ 51 3348
= 16298 16299
spec 9951 244 9952
spec 16300 242 16301
subst 16290 16291 16217 16297 16302
= 16210 5172
refl 16208
law 16305
subst 16304 383 7183 7205 16306
subst 16287 16288 16217 16303 16307
subst 16212 16208 16217 16308 16214
subst 16220 16269 16221 16286 16309
subst 16220 16221 16218 16268 16310
subst 16219 16209 16218 16311 16214
+ 7183 5170
+ 7279 7183
= 16314 1
+ 244 5170
+ 51 16316
+ 635 7183
+ 51 16318
= 16319 602
= 16318 1
+ 635 602
= 16322 16299
+ 347 8
+ 5 3447
= 16324 16325
all 16326
spec 34 244 3088
spec 16327 51 16328
spec 16323 242 16329
subst 16321 16291 16217 16297 16330
refl 16317
law 16332
subst 16320 16316 16217 16331 16333
spec 16300 5170 16301
subst 16315 16317 16218 16334 16335
+ 7183 306
+ 7279 383
= 16338 16298
refl 16337
law 16340
subst 16339 306 5170 5194 16341
+ 1 383
= 15910 16343
refl 15908
law 16345
subst 16344 383 7183 7205 16346
subst 16207 16337 16313 16342 16347
subst 16207 16313 16218 16336 16348
subst 16207 16218 16209 16312 16349
subst 16207 16209 1245 16215 16350
mp 15909 16206 16351
mp 9137 16352 10099
spec 7652 5 7653
mp 1944 16354 3088
mp 15907 16353 16355
* 309 112
s 16357
+ 16358 1
= 16359 2047
imp 16360 89
all 16361
imp 16362 89
+ 2052 16357
= 17 16364
imp 16365 89
all 16366
imp 16367 89
imp 16368 89
imp 16363 16369
imp 16370 89
imp 16371 89
imp 2044 16372
imp 16373 89
imp 16374 89
imp 262 16375
imp 16376 89
imp 16377 89
all 16378
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
imp 9450 16383
spec 1204 242 3088
spec 16384 1 16385
mp 8591 16386 3088
mp 15882 16356 16387
* 8676 384
* 16389 1844
= 16390 1
* 5 15854
* 16392 127
* 383 16393
* 384 1
* 16395 112
* 306 16396
+ 16394 16397
* 17 384
* 16399 242
* 1245 16400
* 8677 127
* 383 16402
+ 16401 16403
= 16404 1
* 306 17
+ 6270 16406
* 383 112
+ 6272 16408
= 16409 7716
= 1 347
= 1 16210
subst 16412 16208 635 3088 16306
refl 635
law 16414
subst 16411 635 16208 16413 16415
= 16409 1
+ 6285 5423
+ 17 16418
+ 17 16419
* 16209 17
* 16211 112
= 1 16422
= 16422 1
* 16218 17
+ 51 16223
* 16426 112
= 16427 1
* 16217 17
+ 7362 16429
* 16223 112
+ 7364 16431
= 16432 1
+ 17 16429
+ 112 16431
= 16435 113
= 16431 1
* 16216 17
+ 7362 16438
* 16222 112
+ 7364 16440
= 16441 1
+ 17 16438
+ 112 16440
= 16444 113
= 16440 1
+ 6644 5237
+ 8729 5202
= 16448 1
+ 6285 5237
+ 8704 5202
+ 8704 1
= 16451 16452
refl 16450
law 16454
subst 16453 5237 5423 5429 16455
= 16448 7373
refl 16447
law 16458
subst 16457 6644 6285 8735 16459
subst 16449 16450 16418 16456 16460
* 16222 1
+ 7320 5425
= 16462 16463
spec 8873 244 8874
spec 16464 17 16465
subst 16446 16447 16418 16461 16466
refl 16443
law 16468
subst 16445 16438 16418 16467 16469
+ 1 16440
= 16441 16471
refl 16439
law 16473
subst 16472 7362 17 7375 16474
subst 16442 16443 16419 16470 16475
* 16223 1
+ 55 16462
= 16477 16478
spec 7387 16216 7388
spec 16479 17 16480
subst 16437 16439 16419 16476 16481
refl 16434
law 16483
subst 16436 16429 16419 16482 16484
+ 1 16431
= 16432 16486
refl 16430
law 16488
subst 16487 7362 17 7375 16489
subst 16433 16434 16420 16485 16490
* 16426 1
+ 55 16477
= 16492 16493
spec 7387 16217 7388
spec 16494 17 16495
subst 16428 16430 16420 16491 16496
= 16422 733
refl 16421
law 16499
subst 16498 16209 16218 16311 16500
subst 16424 16425 16420 16497 16501
subst 16423 16421 16420 16502 16500
+ 17 6285
+ 7306 16504
+ 112 8704
+ 7308 16506
= 16507 1
+ 5423 16504
+ 17 16509
+ 5519 16506
+ 112 16511
= 16512 113
= 16511 1
+ 5423 6285
+ 17 16515
+ 5519 8704
+ 112 16517
= 16518 113
+ 5519 1
+ 1 5519
= 16520 16521
spec 15 5423 3088
spec 16522 6285 16523
refl 16516
law 16525
subst 16519 16515 16418 16524 16526
+ 5519 113
+ 112 16520
= 16528 16529
* 127 347
+ 16531 8
+ 16531 1
+ 5 16533
= 16532 16534
all 16535
spec 34 5423 3088
spec 16536 17 16537
spec 16530 6285 16538
subst 16514 16516 16419 16527 16539
refl 16510
law 16541
subst 16513 16509 16419 16540 16542
+ 7308 1
= 16544 16529
+ 7348 1
= 16546 7828
all 16547
spec 23 17 3088
spec 16548 5423 16549
spec 16545 16504 16550
subst 16508 16510 16420 16543 16551
+ 7306 16406
+ 7308 16408
= 16554 16544
= 16408 1
* 5170 17
* 7183 112
= 16558 1
+ 7362 6644
+ 7364 8729
= 16561 1
+ 17 6644
+ 112 8729
= 16564 113
refl 16563
law 16566
subst 16565 6644 6285 8735 16567
+ 1 8729
= 16561 16569
refl 16560
law 16571
subst 16570 7362 17 7375 16572
subst 16562 16563 16504 16568 16573
* 7183 1
+ 55 7320
= 16575 16576
spec 7387 242 7388
spec 16577 17 16578
subst 16559 16560 16504 16574 16579
= 16408 733
refl 16406
law 16582
subst 16581 306 5170 5194 16583
subst 16556 16557 16504 16580 16584
refl 16553
law 16586
subst 16555 16406 16504 16585 16587
+ 1 16408
= 16409 16589
refl 16407
law 16591
subst 16590 6270 7306 7396 16592
subst 16417 16553 16505 16588 16593
subst 16417 16505 16420 16552 16594
subst 16417 16420 16421 16503 16595
subst 16410 16208 635 16416 16596
* 1245 1
+ 16598 16403
= 16599 16409
= 1 16400
+ 244 306
= 16602 635
imp 3346 1311
imp 3250 15309
imp 16605 89
imp 16606 89
imp 3354 16607
imp 16608 89
imp 16609 89
all 16610
imp 16611 89
imp 16612 89
all 16613
imp 16614 89
imp 16615 89
all 16616
imp 16617 89
imp 16618 89
all 16619
imp 16620 89
imp 3352 16621
imp 16622 89
imp 16604 16623
imp 16624 89
+ 635 383
= 16626 347
imp 15922 12976
imp 1920 16628
imp 9988 16629
imp 16627 16630
imp 15466 16631
+ 347 1245
= 16633 308
imp 15976 13008
imp 2377 16635
imp 10181 16636
imp 16634 16637
imp 15491 16638
all 16639
+ 308 348
= 16641 337
imp 16042 3314
imp 1393 16643
imp 1356 16644
imp 16642 16645
imp 15523 16646
all 16647
all 16648
imp 3378 13024
imp 3250 16650
imp 3354 16651
imp 15555 16652
all 16653
all 16654
all 16655
imp 6382 1311
imp 6414 1399
imp 16658 89
imp 16659 89
imp 5026 16660
imp 16661 89
imp 16662 89
imp 6390 16663
imp 16664 89
imp 16665 89
all 16666
imp 16667 89
imp 16668 89
all 16669
imp 16670 89
imp 16671 89
all 16672
imp 16673 89
imp 16674 89
all 16675
imp 16676 89
imp 6388 16677
imp 16678 89
imp 16657 16679
imp 16680 89
imp 3513 1605
imp 3489 16682
imp 3453 16683
imp 16681 16684
all 16685
all 16686
all 16687
all 16688
imp 6459 1311
imp 6501 1402
imp 16691 89
imp 16692 89
imp 6465 16693
imp 16694 89
imp 16695 89
all 16696
imp 16697 89
imp 16698 89
all 16699
imp 16700 89
imp 16701 89
all 16702
imp 16703 89
imp 16704 89
all 16705
imp 16706 89
imp 6464 16707
imp 16708 89
imp 16690 16709
imp 16710 89
= 243 1328
imp 3633 1606
imp 16712 16713
imp 16711 16714
all 16715
all 16716
all 16717
all 16718
all 16719
spec 1615 635 3088
spec 16720 244 16721
spec 16689 127 16722
spec 16656 306 16723
spec 16649 17 16724
spec 16640 5 16725
spec 16632 15854 16726
mp 16625 16727 3088
= 16626 1
subst 16412 16208 16217 16308 16306
= 16626 3348
refl 16602
law 16732
subst 16731 306 5170 5194 16733
subst 16729 16316 16217 16331 16734
subst 16729 16217 16208 16730 16735
subst 16729 16208 635 3088 16736
mp 16603 16728 16737
mp 1920 16738 3088
mp 1944 16739 3088
mp 15882 16740 16387
refl 16393
law 16742
subst 16601 16393 17 16741 16743
* 383 1
+ 6272 16745
= 16746 16409
= 1 16402
= 16208 635
imp 6689 2883
imp 6731 3318
imp 16751 89
imp 16752 89
imp 3250 16753
imp 16754 89
imp 16755 89
imp 6696 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
imp 16761 89
all 16762
imp 16763 89
imp 16764 89
all 16765
imp 16766 89
imp 16767 89
all 16768
imp 16769 89
imp 6694 16770
imp 16771 89
imp 16750 16772
imp 16773 89
imp 6784 1311
imp 6826 1399
imp 16776 89
imp 16777 89
imp 3489 16778
imp 16779 89
imp 16780 89
imp 6791 16781
imp 16782 89
imp 16783 89
all 16784
imp 16785 89
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
all 16790
imp 16791 89
imp 16792 89
all 16793
imp 16794 89
imp 6789 16795
imp 16796 89
imp 16775 16797
imp 16798 89
= 16210 347
* 15923 127
= 16801 112
imp 9450 16802
imp 9137 16803
imp 9988 16804
imp 16800 16805
imp 16799 16806
imp 6888 2940
imp 6930 9207
imp 16809 89
imp 16810 89
imp 3633 16811
imp 16812 89
imp 16813 89
imp 6895 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
imp 16819 89
all 16820
imp 16821 89
imp 16822 89
all 16823
imp 16824 89
imp 16825 89
all 16826
imp 16827 89
imp 6893 16828
imp 16829 89
imp 16808 16830
imp 16831 89
+ 348 635
= 16833 308
= 1701 127
imp 7624 16835
imp 3888 16836
imp 10181 16837
imp 16834 16838
imp 16832 16839
all 16840
imp 6994 3019
imp 7036 9272
imp 16843 89
imp 16844 89
imp 4578 16845
imp 16846 89
imp 16847 89
imp 7001 16848
imp 16849 89
imp 16850 89
all 16851
imp 16852 89
imp 16853 89
all 16854
imp 16855 89
imp 16856 89
all 16857
imp 16858 89
imp 16859 89
all 16860
imp 16861 89
imp 6999 16862
imp 16863 89
imp 16842 16864
imp 16865 89
+ 309 347
= 16867 337
imp 10068 2580
imp 8099 16869
imp 1356 16870
imp 16868 16871
imp 16866 16872
all 16873
all 16874
= 4773 1638
imp 16876 89
all 16877
imp 16878 89
imp 16879 9339
= 4530 1365
imp 16881 89
all 16882
imp 16883 89
= 9469 1320
imp 9529 9386
imp 16886 89
imp 16887 89
imp 4821 16888
imp 16889 89
imp 16890 89
imp 16885 16891
imp 16892 89
imp 16893 89
all 16894
imp 16895 89
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
all 16900
imp 16901 89
imp 16902 89
all 16903
imp 16904 89
imp 16884 16905
imp 16906 89
imp 16880 16907
imp 16908 89
imp 410 3314
imp 6731 16910
imp 3250 16911
imp 6696 16912
imp 16909 16913
all 16914
all 16915
all 16916
= 4980 1366
imp 16918 89
all 16919
imp 16920 89
imp 16921 1311
= 4773 1328
imp 16923 89
all 16924
imp 16925 89
= 9580 3215
imp 5026 16127
imp 16928 89
imp 16929 89
imp 16927 16930
imp 16931 89
imp 16932 89
all 16933
imp 16934 89
imp 16935 89
all 16936
imp 16937 89
imp 16938 89
all 16939
imp 16940 89
imp 16941 89
all 16942
imp 16943 89
imp 16926 16944
imp 16945 89
imp 16922 16946
imp 16947 89
imp 6826 1605
imp 3489 16949
imp 6791 16950
imp 16948 16951
all 16952
all 16953
all 16954
all 16955
spec 16720 383 16721
spec 16956 112 16957
spec 16917 242 16958
spec 16875 17 16959
spec 16841 384 16960
spec 16807 1 16961
mp 16774 16962 3088
mp 16749 16963 3088
mp 1920 16964 3088
mp 15907 16965 16355
mp 8591 16966 3088
refl 16396
law 16968
subst 16748 16396 17 16967 16969
subst 16747 17 16396 16970 16592
subst 16600 17 16393 16744 16971
subst 16405 16407 8676 16597 16972
* 1 2856
* 5 2500
* 1 16975
* 242 244
* 112 16977
* 5 16978
* 1 16979
* 5 8704
* 1 16981
* 1 6280
* 127 242
* 5 16984
* 1 16985
* 127 16977
* 5 16987
* 1 16988
* 5 5655
* 1 16990
+ 16989 16991
+ 16986 16992
+ 16983 16993
+ 16982 16994
+ 16980 16995
+ 16976 16996
+ 16974 16997
= 1 16404
+ 16980 16982
+ 16976 17000
+ 16974 17001
+ 16994 17002
* 17 16977
* 5 17004
* 244 635
* 242 17006
* 17 17007
* 5 17008
+ 17009 8685
+ 17005 17010
+ 8682 17011
* 17 5655
* 5 17013
* 127 17006
* 17 17015
* 5 17016
* 127 635
* 17 17018
* 5 17019
+ 17017 17020
+ 17014 17021
+ 6583 17022
+ 17012 17023
= 17024 1
+ 16982 16993
+ 16980 17026
+ 16976 17027
+ 16974 17028
+ 16983 17029
+ 17020 17011
+ 17017 17031
+ 17014 17032
+ 6583 17033
+ 8682 17034
= 17035 1
+ 16983 17028
+ 16974 17037
+ 8682 17033
+ 6583 17039
+ 6583 1
= 17040 17041
= 17039 1
+ 16983 17027
+ 16976 17044
+ 8682 17032
+ 17014 17046
+ 17014 1
= 17047 17048
= 17046 1
+ 16983 17026
+ 16980 17051
+ 8682 17031
+ 17017 17053
+ 17017 1
= 17054 17055
+ 17020 1
+ 8682 17057
+ 8682 1
+ 17020 17059
= 17058 17060
+ 8705 8
+ 5 8707
= 17062 17063
all 17064
spec 34 16983 3088
spec 17065 16982 17066
spec 17061 16993 17067
refl 17052
law 17069
subst 17056 17051 16995 17068 17070
+ 8682 17055
+ 17017 17059
= 17072 17073
spec 17065 16980 17066
spec 17074 17026 17075
subst 17050 17052 16996 17071 17076
refl 17045
law 17078
subst 17049 17044 16996 17077 17079
+ 8682 17048
+ 17014 17059
= 17081 17082
spec 17065 16976 17066
spec 17083 17027 17084
subst 17043 17045 16997 17080 17085
refl 17038
law 17087
subst 17042 17037 16997 17086 17088
+ 8682 17041
+ 6583 17059
= 17090 17091
spec 17065 16974 17066
spec 17092 17028 17093
subst 17036 17038 16998 17089 17094
+ 16993 17002
+ 16983 17096
+ 17011 17023
+ 8682 17098
= 17099 17059
= 17098 1
+ 16982 16992
+ 16980 17102
+ 16976 17103
+ 16974 17104
+ 16986 17105
+ 17020 17010
+ 17017 17107
+ 17014 17108
+ 6583 17109
+ 17005 17110
= 17111 1
+ 16986 17104
+ 16974 17113
+ 17005 17109
+ 6583 17115
= 17116 17041
= 17115 1
+ 16986 17103
+ 16976 17119
+ 17005 17108
+ 17014 17121
= 17122 17048
= 17121 1
+ 16986 17102
+ 16980 17125
+ 17005 17107
+ 17017 17127
= 17128 17055
+ 17005 17057
+ 17005 1
+ 17020 17131
= 17130 17132
* 112 17006
* 17 17134
+ 17135 8
+ 17135 1
+ 5 17137
= 17136 17138
all 17139
spec 34 16986 3088
spec 17140 16982 17141
spec 17133 16992 17142
refl 17126
law 17144
subst 17129 17125 17026 17143 17145
+ 17005 17055
+ 17017 17131
= 17147 17148
spec 17140 16980 17141
spec 17149 17102 17150
subst 17124 17126 17027 17146 17151
refl 17120
law 17153
subst 17123 17119 17027 17152 17154
+ 17005 17048
+ 17014 17131
= 17156 17157
spec 17140 16976 17141
spec 17158 17103 17159
subst 17118 17120 17028 17155 17160
refl 17114
law 17162
subst 17117 17113 17028 17161 17163
+ 17005 17041
+ 6583 17131
= 17165 17166
spec 17140 16974 17141
spec 17167 17104 17168
subst 17112 17114 17029 17164 17169
+ 16992 17002
+ 16986 17171
+ 17010 17023
+ 17005 17173
= 17174 17131
= 17173 1
+ 16982 16991
+ 16980 17177
+ 16976 17178
+ 16974 17179
+ 16989 17180
+ 17020 8685
+ 17017 17182
+ 17014 17183
+ 6583 17184
+ 17009 17185
= 17186 1
+ 16989 17179
+ 16974 17188
+ 17009 17184
+ 6583 17190
= 17191 17041
= 17190 1
+ 16989 17178
+ 16976 17194
+ 17009 17183
+ 17014 17196
= 17197 17048
= 17196 1
+ 16989 17177
+ 16980 17200
+ 17009 17182
+ 17017 17202
= 17203 17055
+ 17009 17057
+ 17009 1
+ 17020 17206
= 17205 17207
* 635 347
* 244 17209
* 112 17210
* 17 17211
+ 17212 8
+ 17212 1
+ 5 17214
= 17213 17215
all 17216
spec 34 16989 3088
spec 17217 16982 17218
spec 17208 16991 17219
refl 17201
law 17221
subst 17204 17200 17102 17220 17222
+ 17009 17055
+ 17017 17206
= 17224 17225
spec 17217 16980 17218
spec 17226 17177 17227
subst 17199 17201 17103 17223 17228
refl 17195
law 17230
subst 17198 17194 17103 17229 17231
+ 17009 17048
+ 17014 17206
= 17233 17234
spec 17217 16976 17218
spec 17235 17178 17236
subst 17193 17195 17104 17232 17237
refl 17189
law 17239
subst 17192 17188 17104 17238 17240
+ 17009 17041
+ 6583 17206
= 17242 17243
spec 17217 16974 17218
spec 17244 17179 17245
subst 17187 17189 17105 17241 17246
+ 16991 17002
+ 16989 17248
+ 8685 17023
+ 17009 17250
= 17251 17206
= 17250 1
+ 16991 17001
+ 16974 17254
+ 8685 17022
+ 6583 17256
= 17257 17041
= 17256 1
+ 16991 17000
+ 16976 17260
+ 8685 17021
+ 17014 17262
= 17263 17048
= 17262 1
+ 16991 16982
+ 16980 17266
+ 8685 17020
+ 17017 17268
= 17269 17055
+ 8685 1
+ 1 8685
= 17271 17272
spec 15 16991 3088
spec 17273 16982 17274
refl 17267
law 17276
subst 17270 17266 17177 17275 17277
+ 8685 17055
+ 17017 17271
= 17279 17280
* 112 8692
* 17 17282
+ 17283 8
+ 17283 1
+ 5 17285
= 17284 17286
all 17287
spec 34 16991 3088
spec 17288 16980 17289
spec 17281 16982 17290
subst 17265 17267 17178 17278 17291
refl 17261
law 17293
subst 17264 17260 17178 17292 17294
+ 8685 17048
+ 17014 17271
= 17296 17297
spec 17288 16976 17289
spec 17298 17000 17299
subst 17259 17261 17179 17295 17300
refl 17255
law 17302
subst 17258 17254 17179 17301 17303
+ 8685 17041
+ 6583 17271
= 17305 17306
spec 17288 16974 17289
spec 17307 17001 17308
subst 17253 17255 17180 17304 17309
refl 17249
law 17311
subst 17252 17248 17180 17310 17312
+ 17010 1
+ 17009 17271
= 17314 17315
+ 17212 5
+ 17317 1
= 17318 17213
all 17319
spec 23 16989 3088
spec 17320 16991 17321
spec 17316 17002 17322
subst 17176 17249 17181 17313 17323
subst 17176 17181 17105 17247 17324
refl 17172
law 17326
subst 17175 17171 17105 17325 17327
+ 17011 1
+ 17005 17314
= 17329 17330
+ 17135 5
+ 17332 1
= 17333 17136
all 17334
spec 23 16986 3088
spec 17335 16992 17336
spec 17331 17002 17337
subst 17101 17172 17106 17328 17338
subst 17101 17106 17029 17170 17339
refl 17097
law 17341
subst 17100 17096 17029 17340 17342
+ 17012 1
+ 8682 17329
= 17344 17345
+ 8705 5
+ 17347 1
= 17348 17062
all 17349
spec 23 16983 3088
spec 17350 16993 17351
spec 17346 17002 17352
subst 17025 17097 17030 17343 17353
subst 17025 17030 16998 17095 17354
+ 16994 16397
+ 17012 16403
= 17357 17344
= 16403 1
+ 16974 16982
* 5170 17360
+ 6583 17020
* 7183 17362
= 17363 1
+ 16976 16980
+ 17360 17365
+ 17014 17017
+ 17362 17367
= 17368 1
+ 16982 17365
+ 16974 17370
+ 17020 17367
+ 6583 17372
= 17373 17041
= 17372 1
+ 16982 16980
+ 16976 17376
+ 17020 17017
+ 17014 17378
= 17379 17048
+ 1 17020
= 17057 17381
spec 15 16982 3088
spec 17382 16980 17383
refl 17377
law 17385
subst 17380 17376 17000 17384 17386
+ 17020 17048
+ 17014 17057
= 17388 17389
* 242 347
* 112 17391
* 17 17392
+ 17393 8
+ 17393 1
+ 5 17395
= 17394 17396
all 17397
spec 34 16982 3088
spec 17398 16976 17399
spec 17390 16980 17400
subst 17375 17377 17001 17387 17401
refl 17371
law 17403
subst 17374 17370 17001 17402 17404
+ 17362 1
+ 6583 17057
= 17406 17407
* 17 2500
+ 17409 5
+ 17410 1
+ 17409 8
= 17411 17412
all 17413
spec 23 16974 3088
spec 17414 16982 17415
spec 17408 17365 17416
subst 17369 17371 17002 17405 17417
* 51 17360
* 242 17360
+ 17419 17420
* 51 17362
* 244 17362
+ 17422 17423
= 17424 1
+ 17360 17420
+ 17362 17423
= 17427 17406
= 17423 1
* 242 16974
* 242 16982
+ 17430 17431
* 244 6583
* 244 17020
+ 17433 17434
= 17435 1
+ 16976 17431
+ 17014 17434
= 17438 17048
= 17434 1
* 242 16981
* 1 17441
* 244 17019
* 5 17443
= 17444 59
= 17443 1
* 242 8704
* 5 17447
* 244 17018
* 17 17449
= 17450 70
= 17449 1
* 2500 244
* 5655 1
* 127 7320
= 17454 17455
* 8760 1
* 242 59
= 17457 17458
all 17459
spec 86 112 3088
spec 17460 242 17461
spec 17456 244 17462
* 6628 244
* 13422 635
= 17465 5426
spec 8733 112 8734
refl 17464
law 17468
subst 17466 6628 2500 17467 17469
= 1 17465
* 13422 1
* 244 7269
= 17472 17473
spec 8746 112 8747
spec 17474 244 17475
subst 17471 17464 17447 17476 17469
subst 17452 17464 17453 17470 17477
subst 17452 17453 16978 17463 17478
refl 17448
law 17480
subst 17451 17447 16978 17479 17481
* 2469 8704
spec 8757 8704 8758
* 8760 8704
* 5237 17018
* 1 17018
= 17486 17487
refl 17485
law 17489
subst 17488 8760 2469 8765 17490
= 1 17486
spec 8772 8704 8773
subst 17492 17485 17441 17493 17490
subst 17446 17485 17483 17491 17494
subst 17446 17483 17448 17484 17495
subst 17446 17448 16979 17482 17496
refl 17442
law 17498
subst 17445 17441 16979 17497 17499
* 5937 16981
* 555 1
* 5 7320
= 17502 17503
spec 85 242 7240
spec 17504 16981 17505
* 6284 16981
* 6655 17019
* 1 17019
= 17508 17509
spec 8733 1 8734
refl 17507
law 17512
subst 17510 6284 5937 17511 17513
= 1 17508
spec 8746 1 8747
spec 6658 16981 17516
subst 17515 17507 17431 17517 17513
subst 17440 17507 17501 17514 17518
subst 17440 17501 17442 17506 17519
subst 17440 17442 16980 17500 17520
refl 17437
law 17522
subst 17439 17431 16980 17521 17523
+ 1 17434
= 17435 17525
= 17433 1
* 242 2856
* 1 17528
* 244 6582
* 5 17530
= 17531 59
= 17530 1
* 5 6628
* 17 13422
= 17535 70
refl 17534
law 17537
subst 17536 6628 2500 17467 17538
* 2469 112
spec 8757 112 8758
* 8760 112
* 5237 127
= 17543 5930
refl 17542
law 17545
subst 17544 8760 2469 8765 17546
= 1 17543
spec 8772 112 8773
subst 17548 17542 17528 17549 17546
subst 17533 17542 17540 17547 17550
subst 17533 17540 17534 17541 17551
subst 17533 17534 16975 17539 17552
refl 17529
law 17554
subst 17532 17528 16975 17553 17555
* 5937 2856
spec 17504 2856 17505
* 6284 2856
* 6655 6582
* 1 6582
= 17560 17561
refl 17559
law 17563
subst 17562 6284 5937 17511 17564
= 1 17560
spec 6658 2856 17516
subst 17566 17559 17430 17567 17564
subst 17527 17559 17557 17565 17568
subst 17527 17557 17529 17558 17569
subst 17527 17529 16976 17556 17570
refl 17432
law 17572
subst 17526 17430 16976 17571 17573
subst 17436 17437 17365 17524 17574
* 244 17041
+ 17433 7320
= 17576 17577
spec 8907 16974 8908
spec 17578 16982 17579
subst 17429 17432 17365 17575 17580
refl 17426
law 17582
subst 17428 17420 17365 17581 17583
+ 1 17423
= 17424 17585
= 17422 1
* 51 16974
* 51 16982
+ 17588 17589
* 51 6583
* 51 17020
+ 17591 17592
= 17593 1
+ 16974 17589
+ 6583 17592
= 17596 17041
spec 56 16982 3088
refl 17595
law 17599
subst 17597 17589 16982 17598 17600
+ 1 17592
= 17593 17602
spec 56 16974 3088
refl 17590
law 17605
subst 17603 17588 16974 17604 17606
subst 17594 17595 17360 17601 17607
* 51 17041
+ 17591 55
= 17609 17610
* 51 8
+ 248 55
= 17612 17613
all 17614
spec 74 51 3088
spec 17615 16974 17616
spec 17611 16982 17617
subst 17587 17590 17360 17608 17618
refl 17421
law 17620
subst 17586 17419 17360 17619 17621
subst 17425 17426 17366 17584 17622
spec 16577 17360 16578
subst 17364 17421 17366 17623 17624
subst 17364 17366 17002 17418 17625
* 5170 16396
* 7183 16402
= 17628 16575
= 16402 1
* 1 555
+ 64 17631
* 17632 112
* 8945 127
= 17634 1
* 64 112
* 17631 112
+ 17636 17637
* 8711 127
+ 6586 17639
= 17640 1
+ 16974 17637
+ 6583 17639
= 17643 17041
= 17639 1
* 555 112
* 1 17646
* 8710 127
* 5 17648
= 17649 59
= 17648 1
* 5 8729
* 635 127
* 17 17653
= 17654 70
spec 5427 112 5428
refl 17652
law 17657
subst 17655 8729 8704 17656 17658
spec 10693 112 10694
subst 17651 17652 16981 17659 17660
refl 17647
law 17662
subst 17650 17646 16981 17661 17663
* 8711 1
* 5 10691
= 17665 17666
spec 85 555 7240
spec 17667 112 17668
subst 17645 17647 16982 17664 17669
refl 17642
law 17671
subst 17644 17637 16982 17670 17672
+ 1 17639
= 17640 17674
* 4156 1
* 5 70
= 17676 17677
spec 85 5 7240
spec 17678 112 17679
refl 17638
law 17681
subst 17675 17636 16974 17680 17682
subst 17641 17642 17360 17673 17683
* 8945 1
+ 17676 17665
= 17685 17686
+ 4166 5
* 17688 1
+ 6587 59
= 17689 17690
all 17691
spec 80 64 3088
spec 17692 17631 17693
spec 17687 112 17694
subst 17635 17638 17360 17684 17695
= 16402 5930
= 8677 1
+ 5 555
* 17699 1
= 9017 1
+ 59 17502
= 9022 1
+ 64 17502
= 9026 4157
= 9021 1
* 5 5957
= 9030 1
* 64 244
spec 17678 244 17679
= 9035 5426
refl 2579
law 17712
subst 17711 59 64 12942 17713
= 1 9035
spec 6593 1 6594
spec 84 244 17716
subst 17715 2579 17707 17717 17713
subst 17708 2579 17709 17714 17718
subst 17708 17709 17631 17710 17719
= 9046 70
refl 17503
law 17722
subst 17721 7320 5957 7325 17723
spec 10693 1 10694
subst 17706 17503 17707 17724 17725
subst 17706 17707 17631 17720 17726
refl 17704
law 17728
subst 17705 17502 17631 17727 17729
+ 1 9021
= 9022 17731
refl 17702
law 17733
subst 17732 59 64 12942 17734
subst 17703 17704 17632 17730 17735
* 9016 1
+ 70 10691
= 17737 17738
spec 8417 555 8418
spec 17739 1 17740
subst 17701 17702 17632 17736 17741
= 8677 64
= 8676 1
* 7183 5
= 9072 1
+ 248 6655
= 9075 1
+ 5 6655
= 9078 25
refl 17749
law 17751
subst 17750 6655 555 10700 17752
+ 1 8785
= 9075 17754
refl 17747
law 17756
subst 17755 248 5 13626 17757
subst 17748 17749 17699 17753 17758
spec 7382 5 7389
subst 17746 17747 17699 17759 17760
= 8676 7217
refl 384
law 17763
subst 17762 383 7183 7205 17764
subst 17744 17745 17699 17761 17765
refl 16395
law 17767
subst 17743 384 17699 17766 17768
subst 17698 17700 17632 17742 17769
subst 17697 16395 17632 17770 16969
subst 17630 17633 17360 17696 17771
refl 17627
law 17773
subst 17629 16396 17360 17772 17774
* 1 16402
= 16403 17776
refl 16397
law 17778
subst 17777 306 5170 5194 17779
subst 17359 17627 17361 17775 17780
subst 17359 17361 17002 17626 17781
refl 17356
law 17783
subst 17358 16397 17002 17782 17784
+ 1 16403
= 16404 17786
= 16401 1
+ 16983 16986
* 7183 17789
+ 8682 17005
* 7279 17791
= 17792 1
+ 17789 16992
+ 17791 1
+ 8682 17131
= 17795 17796
spec 17350 16986 17351
spec 17797 16992 17798
* 51 17789
* 244 17789
+ 17800 17801
* 51 17791
* 635 17791
+ 17803 17804
= 17805 1
+ 17789 17801
+ 17791 17804
= 17808 17795
= 17804 1
+ 16991 16989
spec 17273 16989 17274
* 244 16983
* 244 16986
+ 17813 17814
* 635 8682
* 635 17005
+ 17816 17817
= 17818 1
+ 16991 17814
+ 8685 17817
= 17821 17271
= 17817 1
* 244 16985
* 1 17824
* 635 17004
* 5 17826
= 17827 59
= 17826 1
* 244 16984
* 5 17830
* 635 16977
* 17 17832
= 17833 70
= 17832 1
* 244 242
* 127 17836
* 635 244
* 242 17838
= 17839 6284
spec 5427 242 5428
refl 17837
law 17842
subst 17840 17836 16977 17841 17843
* 5655 242
* 8683 1
* 242 5425
= 17846 17847
spec 6659 244 6660
spec 17848 242 17849
* 13422 242
* 8967 244
= 17852 5957
spec 5427 127 5428
refl 17851
law 17855
subst 17853 13422 5655 17854 17856
= 1 17852
* 8967 1
* 635 6284
= 17859 17860
spec 10680 127 10681
spec 17861 242 17862
subst 17858 17851 17830 17863 17856
subst 17835 17851 17845 17857 17864
subst 17835 17845 17837 17850 17865
subst 17835 17837 16987 17844 17866
refl 17831
law 17868
subst 17834 17830 16987 17867 17869
* 555 16984
spec 10693 16984 10694
* 6655 16984
* 8785 16977
* 1 16977
= 17874 17875
refl 17873
law 17877
subst 17876 6655 555 10700 17878
= 1 17874
spec 10707 16984 10708
subst 17880 17873 17824 17881 17878
subst 17829 17873 17871 17879 17882
subst 17829 17871 17831 17872 17883
subst 17829 17831 16988 17870 17884
refl 17825
law 17886
subst 17828 17824 16988 17885 17887
* 5957 16985
* 636 1
* 5 5425
= 17890 17891
spec 85 244 7240
spec 17892 16985 17893
* 7320 16985
* 7322 17004
* 1 17004
= 17896 17897
refl 17895
law 17899
subst 17898 7320 5957 7325 17900
= 1 17896
spec 10680 1 10681
spec 8745 16985 17903
subst 17902 17895 17814 17904 17900
subst 17823 17895 17889 17901 17905
subst 17823 17889 17825 17894 17906
subst 17823 17825 16989 17888 17907
refl 17820
law 17909
subst 17822 17814 16989 17908 17910
+ 1 17817
= 17818 17912
= 17816 1
* 244 6280
* 1 17915
* 635 6285
* 5 17917
= 17918 59
= 17917 1
* 5 13422
= 8968 70
refl 17921
law 17923
subst 17922 13422 5655 17854 17924
* 555 127
spec 10693 127 10694
* 6655 127
* 8785 242
= 17929 5937
refl 17928
law 17931
subst 17930 6655 555 10700 17932
= 1 17929
spec 10707 127 10708
subst 17934 17928 17915 17935 17932
subst 17920 17928 17926 17933 17936
subst 17920 17926 17921 17927 17937
subst 17920 17921 16990 17925 17938
refl 17916
law 17940
subst 17919 17915 16990 17939 17941
* 5957 6280
spec 17892 6280 17893
* 7320 6280
* 7322 6285
* 1 6285
= 17946 17947
refl 17945
law 17949
subst 17948 7320 5957 7325 17950
= 1 17946
spec 8745 6280 17903
subst 17952 17945 17813 17953 17950
subst 17914 17945 17943 17951 17954
subst 17914 17943 17916 17944 17955
subst 17914 17916 16991 17942 17956
refl 17815
law 17958
subst 17913 17813 16991 17957 17959
subst 17819 17820 17811 17911 17960
* 635 17059
+ 17816 5425
= 17962 17963
* 347 8
+ 5244 8790
= 17965 17966
all 17967
spec 74 244 3088
spec 17968 16983 17969
spec 17964 16986 17970
subst 17810 17815 17811 17961 17971
subst 17810 17811 16992 17812 17972
refl 17807
law 17974
subst 17809 17801 16992 17973 17975
+ 1 17804
= 17805 17977
= 17803 1
* 51 16983
* 51 16986
+ 17980 17981
* 51 8682
* 51 17005
+ 17983 17984
= 17985 1
+ 16983 17981
+ 8682 17984
= 17988 17059
spec 56 16986 3088
refl 17987
law 17991
subst 17989 17981 16986 17990 17992
+ 1 17984
= 17985 17994
spec 56 16983 3088
refl 17982
law 17997
subst 17995 17980 16983 17996 17998
subst 17986 17987 17789 17993 17999
* 51 17059
+ 17983 55
= 18001 18002
spec 17615 16983 17616
spec 18003 16986 18004
subst 17979 17982 17789 18000 18005
refl 17802
law 18007
subst 17978 17800 17789 18006 18008
subst 17806 17807 17794 17976 18009
spec 7382 17789 7389
subst 17793 17802 17794 18010 18011
subst 17793 17794 16994 17799 18012
* 7183 16393
* 7279 16400
= 18015 7380
= 16400 1
* 1 2469
+ 64 18018
* 18019 127
+ 4156 10480
* 18021 242
= 18022 1
* 64 127
* 18018 127
+ 18024 18025
* 10480 242
+ 8950 18027
= 18028 1
+ 16983 18025
+ 8682 18027
= 18031 17059
= 18027 1
* 2469 127
* 1 18034
* 5423 242
* 5 18036
= 18037 59
= 18036 1
* 5 6282
* 17 17836
= 18041 70
spec 8733 127 8734
refl 18040
law 18044
subst 18042 6282 16984 18043 18045
spec 8757 127 8758
subst 18039 18040 16985 18046 18047
refl 18035
law 18049
subst 18038 18034 16985 18048 18050
* 10480 1
* 5 7311
= 18052 18053
spec 85 2469 7240
spec 18054 127 18055
subst 18033 18035 16986 18051 18056
refl 18030
law 18058
subst 18032 18025 16986 18057 18059
+ 1 18027
= 18028 18061
spec 17678 127 17679
refl 18026
law 18064
subst 18062 18024 16983 18063 18065
subst 18029 18030 17789 18060 18066
* 18021 1
+ 17676 18052
= 18068 18069
spec 17692 18018 17693
spec 18070 127 18071
subst 18023 18026 17789 18067 18072
= 16400 5937
= 16399 1
+ 1 5937
* 5 18076
* 17 17699
= 18078 1
* 5 5937
+ 59 18080
* 17 555
+ 69 18082
= 18083 1
+ 64 18080
+ 4156 18082
= 18086 4157
= 18082 1
* 64 242
spec 17678 242 17679
= 8667 5957
refl 1701
law 18092
subst 18091 59 64 12942 18093
= 1 8667
spec 84 242 17716
subst 18095 1701 18080 18096 18093
subst 18088 1701 18089 18094 18097
subst 18088 18089 18018 18090 18098
refl 18085
law 18100
subst 18087 18080 18018 18099 18101
+ 1 18082
= 18083 18103
refl 18081
law 18105
subst 18104 59 64 12942 18106
subst 18084 18085 18019 18102 18107
spec 8402 1 8403
spec 72 5937 18109
subst 18079 18081 18019 18108 18110
= 16399 70
= 384 1
* 5170 1
= 17745 1
+ 55 6284
= 17747 1
+ 1 6284
= 17749 8
refl 18118
law 18120
subst 18119 6284 5937 17511 18121
+ 1 6655
= 17747 18123
spec 56 1 3088
refl 18116
law 18126
subst 18124 55 1 18125 18127
subst 18117 18118 18076 18122 18128
spec 16577 1 16578
subst 18115 18116 18076 18129 18130
= 384 64
refl 15854
law 18133
subst 18132 306 5170 5194 18134
subst 18113 18114 18076 18131 18135
refl 16392
law 18137
subst 18112 15854 18076 18136 18138
subst 18075 18077 18019 18111 18139
subst 18074 16392 18019 18140 16743
subst 18017 18020 17789 18073 18141
refl 18014
law 18143
subst 18016 16393 17789 18142 18144
* 1 16400
= 16401 18146
refl 16394
law 18148
subst 18147 383 7183 7205 18149
subst 17788 18014 17790 18145 18150
subst 17788 17790 16994 18013 18151
refl 16398
law 18153
subst 17787 16394 16994 18152 18154
subst 16405 17356 17003 17785 18155
subst 16405 17003 16998 17355 18156
subst 16999 16398 16998 18157 18154
* 5 16977
* 1 18159
+ 18160 17631
+ 18018 18161
+ 64 18162
+ 112 127
* 18163 18164
* 17 17006
* 5 18166
+ 18167 8711
+ 10480 18168
+ 4156 18169
+ 127 242
* 18170 18171
= 18172 1
+ 16974 16983
+ 18174 17028
+ 6583 8682
+ 18176 17033
= 18177 1
+ 18176 1
= 18179 17091
spec 17414 16983 17415
spec 18180 17028 18181
subst 18178 17038 16998 17089 18182
* 64 18164
* 18162 18164
+ 18184 18185
* 4156 18171
* 18169 18171
+ 18187 18188
= 18189 1
+ 18174 18185
+ 18176 18188
= 18192 18179
= 18188 1
+ 16976 16986
+ 18195 17103
+ 17014 17005
+ 18197 17108
= 18198 1
+ 18197 1
= 18200 17157
* 112 8683
* 17 18202
+ 18203 5
+ 18204 1
+ 18203 8
= 18205 18206
all 18207
spec 23 16976 3088
spec 18208 16986 18209
spec 18201 17103 18210
subst 18199 17120 17028 17155 18211
* 18018 18164
* 18161 18164
+ 18213 18214
* 10480 18171
* 18168 18171
+ 18216 18217
= 18218 1
+ 18195 18214
+ 18197 18217
= 18221 18200
= 18217 1
+ 16980 16989
+ 18224 17177
+ 17017 17009
+ 18226 17182
= 18227 1
+ 18226 1
= 18229 17225
* 242 17209
* 112 18231
* 17 18232
+ 18233 5
+ 18234 1
+ 18233 8
= 18235 18236
all 18237
spec 23 16980 3088
spec 18238 16989 18239
spec 18230 17177 18240
subst 18228 17201 17103 17223 18241
* 18160 18164
* 17631 18164
+ 18243 18244
* 18167 18171
* 8711 18171
+ 18246 18247
= 18248 1
+ 18224 18244
+ 18226 18247
= 18251 18229
= 18247 1
* 17631 127
+ 17637 18254
+ 17639 8951
= 18256 1
+ 16982 18254
+ 17020 8951
= 18259 17057
= 8951 1
* 1 17926
= 8962 59
= 8961 1
subst 18264 17921 16990 17925 17927
refl 18262
law 18266
subst 18263 17926 16990 18265 18267
spec 17667 127 17668
subst 18261 18262 16991 18268 18269
refl 18258
law 18271
subst 18260 18254 16991 18270 18272
+ 1 8951
= 18256 18274
refl 18255
law 18276
subst 18275 17637 16982 17670 18277
subst 18257 18258 17177 18273 18278
* 8711 128
+ 17639 17665
= 18280 18281
* 8713 8
* 8713 5
+ 18284 8985
= 18283 18285
all 18286
spec 74 17631 3088
spec 18287 112 18288
spec 18282 127 18289
subst 18253 18255 17177 18279 18290
refl 18250
law 18292
subst 18252 18244 17177 18291 18293
+ 1 18247
= 18248 18295
= 18246 1
* 18160 112
* 18160 127
+ 18298 18299
* 18167 127
* 18167 242
+ 18301 18302
= 18303 1
+ 16980 18299
+ 17017 18302
= 18306 17055
= 18302 1
* 18159 127
* 1 18309
* 18166 242
* 5 18311
= 18312 59
= 18311 1
* 16977 127
* 5 18315
* 17006 242
* 17 18317
= 18318 70
= 18317 1
* 242 5655
* 244 8683
= 18322 1
* 16984 244
* 16977 1
* 242 7320
= 18325 18326
spec 6659 242 6660
spec 18327 244 18328
* 6282 244
* 17836 635
= 18331 5426
refl 18330
law 18333
subst 18332 6282 16984 18043 18334
= 1 18331
* 17836 1
* 244 6284
= 18337 18338
spec 8746 127 8747
spec 18339 244 18340
subst 18336 18330 18321 18341 18334
subst 18323 18330 18324 18335 18342
subst 18323 18324 16987 18329 18343
* 242 13422
* 244 8967
= 18346 7320
refl 18345
law 18348
subst 18347 13422 5655 17854 18349
* 17006 1
* 244 5425
= 18351 18352
spec 8746 244 8747
spec 18353 127 18354
subst 18320 18345 18321 18350 18355
subst 18320 18321 16987 18344 18356
refl 18316
law 18358
subst 18319 18315 16987 18357 18359
* 18166 1
* 17 18351
= 18361 18362
spec 6593 16977 6594
spec 18363 127 18364
subst 18314 18316 16988 18360 18365
refl 18310
law 18367
subst 18313 18309 16988 18366 18368
* 18167 1
* 5 18361
= 18370 18371
spec 85 18159 7240
spec 18372 127 18373
subst 18308 18310 16989 18369 18374
refl 18305
law 18376
subst 18307 18299 16989 18375 18377
+ 1 18302
= 18303 18379
= 18301 1
* 18159 112
* 1 18382
* 18166 127
* 5 18384
= 18385 59
= 18384 1
* 16977 112
* 5 18388
* 17006 127
* 17 18390
= 18391 70
= 18390 1
* 242 8729
* 244 17653
= 18395 7320
refl 18394
law 18397
subst 18396 8729 8704 17656 18398
spec 18353 112 18354
subst 18393 18394 17447 18399 18400
subst 18393 17447 16978 17479 18401
refl 18389
law 18403
subst 18392 18388 16978 18402 18404
spec 18363 112 18364
subst 18387 18389 16979 18405 18406
refl 18383
law 18408
subst 18386 18382 16979 18407 18409
spec 18372 112 18373
subst 18381 18383 16980 18410 18411
refl 18300
law 18413
subst 18380 18298 16980 18412 18414
subst 18304 18305 18224 18378 18415
* 18167 128
+ 18301 18370
= 18417 18418
* 112 17209
* 17 18420
* 18421 8
* 18421 5
* 18421 1
+ 18423 18424
= 18422 18425
all 18426
spec 74 18160 3088
spec 18427 112 18428
spec 18419 127 18429
subst 18297 18300 18224 18416 18430
refl 18245
law 18432
subst 18296 18243 18224 18431 18433
subst 18249 18250 18225 18294 18434
* 18168 1
+ 18370 17665
= 18436 18437
+ 18421 5
* 18439 1
+ 18424 59
= 18440 18441
all 18442
spec 80 18160 3088
spec 18443 17631 18444
spec 18438 18164 18445
subst 18223 18245 18225 18435 18446
subst 18223 18225 17103 18242 18447
refl 18220
law 18449
subst 18222 18214 17103 18448 18450
+ 1 18217
= 18218 18452
= 18216 1
* 18018 112
+ 18455 18025
* 10480 127
+ 18457 18027
= 18458 1
+ 16976 18025
+ 17014 18027
= 18461 17048
refl 18460
law 18463
subst 18462 18025 16986 18057 18464
= 18458 18061
= 18457 1
* 1 17540
* 5423 127
* 5 18469
= 18470 59
= 18469 1
subst 18472 17534 16975 17539 17541
refl 18468
law 18474
subst 18471 17540 16975 18473 18475
spec 18054 112 18055
subst 18467 18468 16976 18476 18477
refl 18456
law 18479
subst 18466 18455 16976 18478 18480
subst 18459 18460 18195 18465 18481
* 10480 128
+ 18457 18052
= 18483 18484
* 10487 8
* 10487 5
* 10487 1
+ 18487 18488
= 18486 18489
all 18490
spec 74 18018 3088
spec 18491 112 18492
spec 18485 127 18493
subst 18454 18456 18195 18482 18494
refl 18215
law 18496
subst 18453 18213 18195 18495 18497
subst 18219 18220 18196 18451 18498
* 18169 1
+ 18052 18436
= 18500 18501
+ 10487 5
* 18503 1
+ 18488 59
= 18504 18505
all 18506
spec 80 18018 3088
spec 18507 18161 18508
spec 18502 18164 18509
subst 18194 18215 18196 18499 18510
subst 18194 18196 17028 18212 18511
refl 18191
law 18513
subst 18193 18185 17028 18512 18514
+ 1 18188
= 18189 18516
= 18187 1
+ 17636 18024
+ 6586 8950
= 18520 1
+ 16974 18024
+ 6583 8950
= 18523 17041
refl 18522
law 18525
subst 18524 18024 16983 18063 18526
+ 1 8950
= 18520 18528
refl 18519
law 18530
subst 18529 17636 16974 17680 18531
subst 18521 18522 18174 18527 18532
* 4156 128
+ 6586 17676
= 18534 18535
* 4166 8
* 4166 5
+ 18538 6587
= 18537 18539
all 18540
spec 74 64 3088
spec 18541 112 18542
spec 18536 127 18543
subst 18518 18519 18174 18533 18544
refl 18186
law 18546
subst 18517 18184 18174 18545 18547
subst 18190 18191 18175 18515 18548
* 18170 1
+ 17676 18500
= 18550 18551
spec 17692 18162 17693
spec 18552 18164 18553
subst 18173 18186 18175 18549 18554
subst 18173 18175 16998 18183 18555
* 18163 1212
* 18170 1844
= 18558 18550
= 2323 9956
spec 15 127 3088
spec 18560 112 18561
refl 18557
law 18563
subst 18559 1212 18164 18562 18564
* 1 1844
= 16390 18566
= 16389 1
* 17699 18076
* 9016 17699
= 18570 1
+ 18019 18161
+ 18021 1
+ 10480 1
+ 4156 18574
= 18573 18575
+ 17688 1
+ 4166 8
= 18577 18578
all 18579
spec 23 64 3088
spec 18580 18018 18581
spec 18576 18161 18582
* 555 18076
+ 18077 18584
* 8710 17699
+ 18078 18586
= 18587 1
+ 18019 18584
+ 18021 18586
= 18590 18573
= 18586 1
+ 17631 18160
+ 8711 1
+ 1 8711
= 18594 18595
spec 15 17631 3088
spec 18596 18160 18597
* 555 5937
+ 17502 18599
* 8710 555
+ 9021 18601
= 18602 1
+ 17631 18599
+ 8711 18601
= 18605 18594
= 18601 1
* 5 17875
* 5 17006
* 17 18609
= 18610 1
* 64 16977
spec 17678 16977 17679
* 59 16977
* 69 17006
* 1 17006
= 18615 18616
refl 18614
law 18618
subst 18617 59 64 12942 18619
= 1 18615
spec 84 16977 17716
subst 18621 18614 18608 18622 18619
subst 18611 18614 18612 18620 18623
subst 18611 18612 18160 18613 18624
* 244 5937
* 5 18626
* 635 555
* 17 18628
= 18629 70
= 18628 1
* 1 17836
* 5 17838
= 18633 59
refl 18632
law 18635
subst 18634 17836 16977 17841 18636
* 5957 242
spec 17892 242 17893
* 7320 242
* 7322 244
= 18641 5957
refl 18640
law 18643
subst 18642 7320 5957 7325 18644
= 1 18641
spec 8745 242 17903
subst 18646 18640 18626 18647 18644
subst 18631 18640 18638 18645 18648
subst 18631 18638 18632 18639 18649
subst 18631 18632 17875 18637 18650
refl 18627
law 18652
subst 18630 18626 17875 18651 18653
spec 10693 5937 10694
subst 18607 18627 18608 18654 18655
subst 18607 18608 18160 18625 18656
refl 18604
law 18658
subst 18606 18599 18160 18657 18659
+ 1 18601
= 18602 18661
refl 18600
law 18663
subst 18662 17502 17631 17727 18664
subst 18603 18604 18593 18660 18665
* 8710 8
+ 9021 10691
= 18667 18668
* 5834 8
* 5834 5
+ 18671 8976
= 18670 18672
all 18673
spec 74 555 3088
spec 18674 1 18675
spec 18669 5937 18676
subst 18592 18600 18593 18666 18677
subst 18592 18593 18161 18598 18678
refl 18589
law 18680
subst 18591 18584 18161 18679 18681
+ 1 18586
= 18587 18683
refl 18585
law 18685
subst 18684 18077 18019 18111 18686
subst 18588 18589 18572 18682 18687
spec 17739 18076 17740
subst 18571 18585 18572 18688 18689
subst 18571 18572 18163 18583 18690
* 17699 15854
* 9016 384
= 18693 17737
refl 18692
law 18695
subst 18694 15854 18076 18136 18696
* 1 384
= 16389 18698
refl 15855
law 18700
subst 18699 384 17699 17766 18701
subst 18568 18692 18569 18697 18702
subst 18568 18569 18163 18691 18703
refl 15856
law 18705
subst 18567 15855 18163 18704 18706
subst 16391 18557 18165 18565 18707
subst 16391 18165 16998 18556 18708
subst 16391 16998 16398 18158 18709
subst 16391 16398 8676 16973 18710
mp 15857 16388 18711
mp 15853 3088 18712
intro 18713
gen 18714
mp 8593 8594 18715
intro 18716
dne 18717
mp 15821 3088 18718
intro 18719
gen 18720
mp 8593 8594 18721
intro 18722
dne 18723
mp 15788 3088 18724
intro 18725
gen 18726
mp 8593 8594 18727
intro 18728
dne 18729
intro 18730
intro 18731
intro 18732
gen 18733
gen 18734
gen 18735
gen 18736
gen 18737
mp 1882 15763 18738
intro 18739
mp 1420 3088 3088
intro 18741
intro 18742
mp 1422 3088 18743
intro 18744
dne 18745
spec 1315 112 3088
mp 245 18747 3088
intro 18748
mp 1317 18746 18749
= 12948 112
= 15424 127
* 6267 635
= 18753 242
* 6282 347
= 18755 244
* 17836 308
= 18757 1
= 1 635
= 3441 1331
imp 18760 89
all 18761
imp 18762 89
+ 1336 308
= 17 18764
imp 18765 89
all 18766
imp 18767 89
imp 18768 89
imp 18763 18769
imp 18770 89
imp 18771 89
imp 1327 18772
imp 18773 89
imp 18774 89
imp 262 18775
imp 18776 89
imp 18777 89
all 18778
imp 18779 89
imp 18780 89
all 18781
imp 18782 89
= 3587 3225
imp 18784 89
all 18785
imp 18786 89
+ 3230 337
= 17 18788
imp 18789 89
all 18790
imp 18791 89
imp 18792 89
imp 18787 18793
imp 18794 89
imp 18795 89
imp 3222 18796
imp 18797 89
imp 18798 89
imp 262 18799
imp 18800 89
imp 18801 89
all 18802
imp 18803 89
imp 18804 89
all 18805
imp 18806 89
= 232 3225
imp 18808 89
all 18809
imp 18810 89
+ 3230 112
= 17 18812
imp 18813 89
all 18814
imp 18815 89
imp 18816 89
imp 18811 18817
imp 18818 89
imp 18819 89
imp 3222 18820
imp 18821 89
imp 18822 89
imp 262 18823
imp 18824 89
imp 18825 89
all 18826
imp 18827 89
imp 18828 89
all 18829
imp 18830 89
imp 18831 11816
imp 18807 18832
= 232 3464
imp 18834 89
all 18835
imp 18836 89
+ 3469 112
= 17 18838
imp 18839 89
all 18840
imp 18841 89
imp 18842 89
imp 18837 18843
imp 18844 89
imp 18845 89
imp 3461 18846
imp 18847 89
imp 18848 89
imp 262 18849
imp 18850 89
imp 18851 89
all 18852
imp 18853 89
imp 18854 89
all 18855
imp 18856 89
imp 18857 104
imp 4490 18858
all 18859
spec 1603 337 3088
spec 18860 244 18861
spec 18833 17 18862
mp 18783 18863 3088
mp 1356 18864 3088
refl 244
law 18866
subst 18759 244 17 18865 18867
* 5937 308
= 18869 112
= 1 244
= 3204 1368
imp 18872 89
all 18873
imp 18874 89
+ 1373 347
= 17 18876
imp 18877 89
all 18878
imp 18879 89
imp 18880 89
imp 18875 18881
imp 18882 89
imp 18883 89
imp 1364 18884
imp 18885 89
imp 18886 89
imp 262 18887
imp 18888 89
imp 18889 89
all 18890
imp 18891 89
imp 18892 89
all 18893
imp 18894 89
= 232 1331
imp 18896 89
all 18897
imp 18898 89
+ 1336 112
= 17 18900
imp 18901 89
all 18902
imp 18903 89
imp 18904 89
imp 18899 18905
imp 18906 89
imp 18907 89
imp 1327 18908
imp 18909 89
imp 18910 89
imp 262 18911
imp 18912 89
imp 18913 89
all 18914
imp 18915 89
imp 18916 89
all 18917
imp 18918 89
imp 18919 6269
imp 18783 18920
imp 18831 104
imp 3513 18922
all 18923
spec 1603 308 3088
spec 18924 242 18925
spec 18921 5 18926
mp 18895 18927 3088
mp 1393 18928 3088
refl 242
law 18930
subst 18871 242 5 18929 18931
* 70 308
= 18933 112
= 1306 1675
imp 18935 89
all 18936
imp 18937 89
+ 1680 635
= 17 18939
imp 18940 89
all 18941
imp 18942 89
imp 18943 89
imp 18938 18944
imp 18945 89
imp 18946 89
imp 1672 18947
imp 18948 89
imp 18949 89
imp 262 18950
imp 18951 89
imp 18952 89
all 18953
imp 18954 89
imp 18955 89
all 18956
imp 18957 89
= 3204 1640
imp 18959 89
all 18960
imp 18961 89
+ 1645 347
= 17 18963
imp 18964 89
all 18965
imp 18966 89
imp 18967 89
imp 18962 18968
imp 18969 89
imp 18970 89
imp 1637 18971
imp 18972 89
imp 18973 89
imp 262 18974
imp 18975 89
imp 18976 89
all 18977
imp 18978 89
imp 18979 89
all 18980
imp 18981 89
imp 10068 4197
imp 18982 18983
imp 10012 104
imp 1393 18985
all 18986
spec 1603 635 3088
spec 18987 127 18988
spec 18984 1 18989
mp 18958 18990 3088
= 346 7586
imp 18992 89
all 18993
imp 18994 89
+ 7591 127
= 17 18996
imp 18997 89
all 18998
imp 18999 89
imp 19000 89
imp 18995 19001
imp 19002 89
imp 19003 89
imp 7585 19004
imp 19005 89
imp 19006 89
imp 262 19007
imp 19008 89
imp 19009 89
all 19010
imp 19011 89
imp 19012 89
all 19013
imp 19014 89
+ 308 635
= 1318 19016
= 7778 8914
= 127 347
imp 19018 19019
= 9956 13
= 242 5
imp 19021 19022
all 19023
spec 46 112 3088
spec 19024 635 19025
spec 19020 308 19026
+ 337 127
= 19028 1
+ 337 347
= 1 19030
refl 19016
law 19032
subst 19031 19016 337 3088 19033
subst 19029 337 19016 19034 3088
mp 19017 19027 19035
subst 19015 112 635 19036 3088
mp 7624 18991 19037
subst 7719 127 1 19038 7741
subst 18934 1 127 19039 3088
subst 18870 5 242 18932 19040
subst 18758 17 244 18868 19041
intro 19042
mp 1395 3088 3088
intro 19044
intro 19045
mp 1397 3088 19046
intro 19047
dne 19048
mp 1395 19043 19049
intro 19050
mp 410 3088 3088
intro 19052
intro 19053
mp 1397 3088 19054
intro 19055
dne 19056
mp 410 19051 19057
intro 19058
mp 1398 3088 3088
intro 19060
intro 19061
mp 1400 3088 19062
intro 19063
dne 19064
mp 1398 19059 19065
intro 19066
mp 1393 3088 3088
intro 19068
intro 19069
mp 1400 3088 19070
intro 19071
dne 19072
mp 1393 19067 19073
intro 19074
mp 1401 3088 3088
intro 19076
intro 19077
mp 1403 3088 19078
intro 19079
dne 19080
mp 1401 19075 19081
intro 19082
mp 1356 3088 3088
intro 19084
intro 19085
mp 1403 3088 19086
intro 19087
dne 19088
mp 1356 19083 19089
intro 19090
mp 1404 3088 3088
intro 19092
intro 19093
mp 1406 3088 19094
intro 19095
dne 19096
mp 1404 19091 19097
intro 19098
mp 1319 3088 3088
intro 19100
intro 19101
mp 1406 3088 19102
intro 19103
dne 19104
mp 1319 19099 19105
intro 19106
mp 1407 19107 3088
mp 18756 3088 19108
intro 19109
gen 19110
mp 1409 3088 19111
intro 19112
dne 19113
mp 18754 3088 19114
intro 19115
gen 19116
mp 1412 3088 19117
intro 19118
dne 19119
mp 18752 3088 19120
intro 19121
gen 19122
mp 1415 3088 19123
intro 19124
dne 19125
mp 18751 3088 19126
intro 19127
gen 19128
mp 1418 18750 19129
intro 19130
dne 19131
intro 19132
intro 19133
intro 19134
intro 19135
intro 19136
gen 19137
gen 19138
gen 19139
gen 19140
gen 19141
gen 19142
gen 19143
mp 1616 18740 19144
intro 19145
imp 15686 5888
imp 19147 89
imp 19148 89
imp 262 19149
imp 19150 89
imp 19151 89
all 19152
imp 19153 89
imp 19154 89
all 19155
imp 19156 89
imp 15697 104
imp 19157 19158
all 19159
all 19160
imp 1603 19161
all 19162
imp 1537 104
imp 1491 19164
all 19165
all 19166
ind 1603
spec 1538 5 3088
mp 1491 19169 3088
subst 3991 51 1 15678 19170
intro 19171
intro 19172
gen 19173
gen 19174
mp 19167 19168 19175
= 17 476
imp 19177 89
imp 410 19178
imp 19179 89
imp 19180 89
all 19181
imp 5685 302
all 19183
all 19184
imp 19185 5729
imp 19186 89
imp 19187 89
imp 262 19188
imp 19189 89
imp 19190 89
all 19191
imp 19192 89
imp 19193 89
all 19194
imp 19195 89
= 5 460
imp 19197 89
imp 6156 19198
imp 19199 89
imp 19200 89
all 19201
imp 19202 89
imp 19196 19203
spec 1574 17 3088
spec 19204 5 19205
mp 19157 19206 3088
= 17 460
imp 19208 89
imp 6156 19209
imp 19210 89
imp 19211 89
all 19212
imp 19185 5705
imp 19214 89
imp 19215 89
imp 262 19216
imp 19217 89
imp 19218 89
all 19219
imp 19220 89
imp 19221 89
all 19222
imp 19223 89
imp 3825 5769
imp 19225 89
imp 19226 89
imp 262 19227
imp 19228 89
imp 19229 89
all 19230
imp 19231 89
imp 19232 89
all 19233
imp 19234 89
= 5 15854
imp 19236 89
imp 8591 19237
imp 19238 89
imp 19239 89
all 19240
imp 19241 89
imp 19235 19242
spec 1574 112 3088
spec 19243 5 19244
mp 19224 19245 3088
= 16406 1
mp 19208 3088 3088
intro 19248
intro 19249
mp 19210 3088 19250
intro 19251
dne 19252
subst 6012 17 460 19253 6020
= 16406 15854
imp 8591 3991
imp 1237 19256
imp 9450 104
imp 1944 19258
all 19259
spec 19260 5 3088
spec 19257 1 19261
= 112 457
imp 19263 89
imp 1272 19264
mp 1272 3088 3088
intro 19266
intro 19267
mp 19265 3088 19268
intro 19269
dne 19270
mp 1272 19262 19271
mp 6156 3088 3088
intro 19273
intro 19274
mp 19210 3088 19275
intro 19276
dne 19277
mp 6156 19272 19278
refl 457
law 19280
subst 19255 5 1 19279 19281
subst 19247 460 17 19254 19282
mp 19263 3088 3088
intro 19284
intro 19285
mp 19265 3088 19286
intro 19287
dne 19288
subst 5422 457 17 19283 19289
mp 6010 3088 19290
intro 19291
gen 19292
mp 19213 19246 19293
intro 19294
dne 19295
mp 37 3088 19296
intro 19297
gen 19298
mp 19182 19207 19299
intro 19300
dne 19301
intro 19302
intro 19303
gen 19304
gen 19305
intro 19306
gen 19307
mp 19163 19176 19308
mp 1604 19146 19309
intro 19310
imp 19182 89
= 112 460
imp 19313 89
imp 6156 19314
imp 19315 89
imp 19316 89
all 19317
imp 19318 89
s 16406
= 7 19320
imp 19321 89
all 19322
imp 19323 89
* 1 19320
+ 19325 5
= 112 19326
imp 19327 89
all 19328
imp 19329 89
imp 19330 89
imp 19324 19331
imp 19332 89
imp 19333 89
all 19334
imp 11332 89
all 19336
imp 19337 89
all 19338
spec 629 5 3088
spec 19339 1 19340
spec 627 112 19341
= 127 15854
imp 19343 89
imp 8591 19344
imp 19345 89
imp 19346 89
all 19347
imp 19348 89
spec 19347 1 3088
= 127 255
imp 19351 89
all 19352
imp 19353 89
imp 19354 89
imp 253 19355
imp 19356 89
= 244 275
imp 19358 89
all 19359
imp 19360 89
imp 19361 89
imp 273 19362
imp 19363 89
= 244 294
imp 19365 89
all 19366
imp 19367 89
imp 19368 89
imp 292 19369
imp 19370 89
imp 19364 19371
imp 379 19372
all 19373
all 19374
= 169 385
imp 19376 89
all 19377
imp 19378 89
+ 390 17
= 127 19380
imp 19381 89
all 19382
imp 19383 89
imp 19384 89
imp 19379 19385
imp 19386 89
imp 19387 89
imp 19375 19388
imp 19389 89
imp 19390 89
imp 19357 19391
imp 19392 89
imp 19393 89
all 19394
imp 19395 89
spec 6154 17 3088
= 247 11399
imp 19398 89
all 19399
imp 19400 89
+ 11404 51
= 112 19402
imp 19403 89
all 19404
imp 19405 89
imp 19406 89
imp 19401 19407
imp 19408 89
* 286 127
s 19410
= 285 19411
imp 19412 89
all 19413
imp 19414 89
* 1 19411
+ 19416 283
= 242 19417
imp 19418 89
all 19419
imp 19420 89
imp 19421 89
imp 19415 19422
imp 19423 89
imp 1148 19424
imp 686 19425
all 19426
all 19427
imp 19428 19334
imp 19429 89
imp 19430 89
imp 19409 19431
imp 19432 89
spec 19394 5 3088
mp 19409 3088 3088
= 7 897
imp 19436 89
all 19437
imp 19438 89
* 1 897
+ 19440 5
= 244 19441
imp 19442 89
all 19443
imp 19444 89
imp 19445 89
imp 19439 19446
imp 19447 89
+ 7586 1
* 11443 242
s 19450
= 19449 19451
imp 19452 89
all 19453
imp 19454 89
* 1 19451
+ 19456 2568
= 244 19457
imp 19458 89
all 19459
imp 19460 89
imp 19461 89
imp 19455 19462
imp 19463 89
imp 19448 19464
imp 8138 19465
* 286 244
s 19467
= 285 19468
imp 19469 89
all 19470
imp 19471 89
* 1 19468
+ 19473 283
= 635 19474
imp 19475 89
all 19476
imp 19477 89
imp 19478 89
imp 19472 19479
imp 19480 89
imp 1024 19481
imp 3822 19482
all 19483
spec 19484 5 3088
spec 19466 1 19485
= 3348 1245
imp 19487 89
all 19488
imp 19489 89
= 3447 5
imp 19491 89
all 19492
imp 19493 89
imp 19494 2935
imp 8297 19495
spec 12235 244 12236
spec 19496 383 19497
mp 686 19498 3088
spec 102 244 3088
mp 19490 19499 19500
mp 2825 19486 19501
mp 1148 19502 3088
intro 19503
intro 19504
gen 19505
gen 19506
mp 19428 3088 19507
mp 19333 19508 3088
intro 19509
mp 19430 19435 19510
intro 19511
mp 19433 19434 19512
intro 19513
mp 19396 19397 19514
intro 19515
mp 6156 3088 19516
+ 707 1
* 1801 17
s 19519
= 19518 19520
imp 19521 89
all 19522
imp 19523 89
* 1 19520
+ 19525 706
= 112 19526
imp 19527 89
all 19528
imp 19529 89
imp 19530 89
imp 19524 19531
imp 19532 89
= 346 19520
imp 19534 89
all 19535
imp 19536 89
+ 19525 127
= 112 19538
imp 19539 89
all 19540
imp 19541 89
imp 19542 89
imp 19537 19543
imp 19544 89
* 5689 112
s 19546
= 307 19547
imp 19548 89
all 19549
imp 19550 89
* 1 19547
+ 19552 242
= 127 19553
imp 19554 89
all 19555
imp 19556 89
imp 19557 89
imp 19551 19558
imp 19559 89
= 7 19547
imp 19561 89
all 19562
imp 19563 89
+ 19552 5
= 127 19565
imp 19566 89
all 19567
imp 19568 89
imp 19569 89
imp 19564 19570
imp 19571 89
imp 19572 5422
imp 19560 19573
* 3826 127
s 19575
= 169 19576
imp 19577 89
all 19578
imp 19579 89
* 1 19576
+ 19581 17
= 242 19582
imp 19583 89
all 19584
imp 19585 89
imp 19586 89
imp 19580 19587
imp 19588 89
= 7 19576
imp 19590 89
all 19591
imp 19592 89
+ 19581 5
= 242 19594
imp 19595 89
all 19596
imp 19597 89
imp 19598 89
imp 19593 19599
imp 19600 89
imp 19601 104
imp 19589 19602
all 19603
= 169 897
imp 19605 89
all 19606
imp 19607 89
+ 19440 17
= 244 19609
imp 19610 89
all 19611
imp 19612 89
imp 19613 89
imp 19608 19614
imp 19615 89
imp 19448 104
imp 19616 19617
all 19618
all 19619
= 635 524
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
imp 522 19625
imp 19626 89
= 635 536
imp 19628 89
all 19629
imp 19630 89
imp 19631 89
imp 535 19632
imp 19633 89
imp 19634 104
imp 19627 19635
all 19636
all 19637
all 19638
spec 549 17 3088
spec 19639 5 19640
spec 19620 345 19641
spec 19604 112 19642
spec 19574 460 19643
mp 19545 19644 3088
= 307 306
imp 19646 89
all 19647
imp 19648 89
= 2317 383
imp 19650 89
all 19651
imp 19652 89
s 16408
= 7 19654
imp 19655 89
all 19656
imp 19657 89
* 1 19654
+ 19659 5
= 127 19660
imp 19661 89
all 19662
imp 19663 89
imp 19664 89
imp 19658 19665
imp 19666 89
+ 385 1
= 19668 19547
imp 19669 89
all 19670
imp 19671 89
+ 19552 384
= 127 19673
imp 19674 89
all 19675
imp 19676 89
imp 19677 89
imp 19672 19678
imp 19679 89
imp 19667 19680
imp 19653 19681
imp 2825 19425
all 19683
spec 19684 127 3088
spec 19682 1 19685
spec 92 345 3088
mp 19649 19686 19687
mp 19333 19688 3088
mp 19533 19645 19689
mp 19313 19517 19690
intro 19691
mp 19316 19350 19692
intro 19693
mp 19349 3088 19694
intro 19695
gen 19696
mp 19335 19342 19697
intro 19698
dne 19699
intro 19700
mp 670 3088 3088
intro 19702
intro 19703
mp 1540 3088 19704
intro 19705
dne 19706
mp 670 19701 19707
intro 19708
mp 1175 3088 3088
intro 19710
intro 19711
mp 1540 3088 19712
intro 19713
dne 19714
mp 1175 19709 19715
intro 19716
mp 1541 3088 3088
intro 19718
intro 19719
mp 1543 3088 19720
intro 19721
dne 19722
mp 1541 19717 19723
intro 19724
mp 1543 3088 12025
intro 19726
dne 19727
mp 262 19725 19728
intro 19729
mp 1544 19730 3088
mp 19319 3088 19731
intro 19732
gen 19733
mp 1546 3088 19734
intro 19735
dne 19736
mp 19312 3088 19737
intro 19738
gen 19739
mp 1549 3088 19740
intro 19741
dne 19742
intro 19743
gen 19744
gen 19745
mp 1575 19311 19746
intro 19747
= 5 51
= 17 51
= 346 11399
imp 19751 89
all 19752
imp 19753 89
+ 11404 127
= 112 19755
imp 19756 89
all 19757
imp 19758 89
imp 19759 89
imp 19754 19760
imp 19761 89
imp 11412 12931
imp 19762 19763
= 169 11362
imp 19765 89
all 19766
imp 19767 89
+ 11367 17
= 127 19769
imp 19770 89
all 19771
imp 19772 89
imp 19773 89
imp 19768 19774
imp 19775 89
= 7 11362
imp 19777 89
all 19778
imp 19779 89
+ 11367 5
= 127 19781
imp 19782 89
all 19783
imp 19784 89
imp 19785 89
imp 19780 19786
imp 19787 89
imp 19788 104
imp 19776 19789
all 19790
= 244 524
imp 19792 89
all 19793
imp 19794 89
imp 19795 89
imp 522 19796
imp 19797 89
= 244 536
imp 19799 89
all 19800
imp 19801 89
imp 19802 89
imp 535 19803
imp 19804 89
imp 19805 104
imp 19798 19806
all 19807
all 19808
all 19809
spec 549 5 3088
spec 19810 1 19811
spec 547 0 19812
spec 19791 17 19813
spec 19764 51 19814
mp 585 19815 3088
mp 262 19816 3088
intro 19817
mp 585 3088 3088
intro 19819
intro 19820
mp 1527 3088 19821
intro 19822
dne 19823
mp 585 19818 19824
intro 19825
mp 801 3088 3088
intro 19827
intro 19828
mp 1527 3088 19829
intro 19830
dne 19831
mp 801 19826 19832
intro 19833
mp 1528 3088 3088
intro 19835
intro 19836
mp 1530 3088 19837
intro 19838
dne 19839
mp 1528 19834 19840
intro 19841
mp 1530 3088 12025
intro 19843
dne 19844
mp 262 19842 19845
intro 19846
mp 1531 19847 3088
mp 19750 3088 19848
intro 19849
gen 19850
mp 1533 3088 19851
intro 19852
dne 19853
mp 19749 3088 19854
intro 19855
gen 19856
mp 1536 3088 19857
intro 19858
dne 19859
intro 19860
gen 19861
mp 1539 19748 19862
intro 19863
imp 204 89
spec 451 1 3088
spec 450 5 19866
mp 19865 19867 3088
mp 186 3088 19868
intro 19869
dne 19870
intro 19871
gen 19872
gen 19873
mp 1526 19864 19874
intro 19875
* 55 51
= 19877 1
+ 0 5
= 19879 5
+ 0 17
= 19881 17
= 19877 5
imp 12232 1440
imp 336 1500
imp 19885 89
imp 19886 89
imp 12289 19887
imp 19888 89
imp 19889 89
all 19890
imp 19891 89
imp 19892 89
all 19893
imp 19894 89
imp 19895 89
all 19896
imp 19897 89
imp 19898 89
all 19899
imp 19900 89
imp 12288 19901
imp 19902 89
imp 19884 19903
imp 19904 89
imp 19883 19905
imp 1564 19906
imp 813 19907
imp 1599 19908
imp 19882 19909
= 1442 112
imp 2424 1440
imp 1920 1500
imp 19913 89
imp 19914 89
imp 2430 19915
imp 19916 89
imp 19917 89
all 19918
imp 19919 89
imp 19920 89
all 19921
imp 19922 89
imp 19923 89
all 19924
imp 19925 89
imp 19926 89
all 19927
imp 19928 89
imp 2429 19929
imp 19930 89
imp 19912 19931
imp 19932 89
imp 1493 19933
imp 410 19934
imp 1491 19935
imp 13770 19936
imp 19911 19937
all 19938
+ 0 127
= 19940 127
imp 3933 1440
imp 1665 1500
imp 19943 89
imp 19944 89
imp 3939 19945
imp 19946 89
imp 19947 89
all 19948
imp 19949 89
imp 19950 89
all 19951
imp 19952 89
imp 19953 89
all 19954
imp 19955 89
imp 19956 89
all 19957
imp 19958 89
imp 3938 19959
imp 19960 89
imp 19942 19961
imp 19962 89
imp 1493 19963
imp 6156 19964
imp 1491 19965
imp 1467 19966
imp 19941 19967
all 19968
all 19969
imp 4020 1440
imp 2353 1500
imp 19972 89
imp 19973 89
imp 4026 19974
imp 19975 89
imp 19976 89
all 19977
imp 19978 89
imp 19979 89
all 19980
imp 19981 89
imp 19982 89
all 19983
imp 19984 89
imp 19985 89
all 19986
imp 19987 89
imp 4025 19988
imp 19989 89
imp 19971 19990
imp 19991 89
imp 1493 19992
imp 410 19993
imp 1491 19994
imp 1237 19995
imp 12262 19996
all 19997
all 19998
all 19999
imp 12333 1311
imp 1491 1399
imp 20002 89
imp 20003 89
imp 1356 20004
imp 20005 89
imp 20006 89
imp 12339 20007
imp 20008 89
imp 20009 89
all 20010
imp 20011 89
imp 20012 89
all 20013
imp 20014 89
imp 20015 89
all 20016
imp 20017 89
imp 20018 89
all 20019
imp 20020 89
imp 12338 20021
imp 20022 89
imp 20001 20023
imp 20024 89
imp 412 20025
imp 410 20026
imp 1491 20027
imp 336 20028
imp 12289 20029
all 20030
all 20031
all 20032
all 20033
spec 15371 0 15372
spec 20034 51 20035
spec 20000 5 20036
spec 19970 1 20037
spec 19939 51 20038
spec 19910 1 20039
spec 3 5 3088
mp 19880 20040 20041
mp 1172 20042 3088
mp 813 20043 3088
mp 1172 20044 3088
* 248 51
= 20046 1
= 20046 52
refl 19877
law 20049
subst 20048 55 1 18125 20050
subst 20047 52 1 7287 20051
mp 19878 20045 20052
mp 12283 3088 20053
intro 20054
gen 20055
mp 1207 13694 20056
intro 20057
dne 20058
gen 20059
mp 1522 19876 20060
intro 20061
spec 181 244 3088
= 3204 5
imp 20064 89
all 20065
imp 20066 89
imp 4189 20067
imp 3346 20068
imp 108 7155
imp 6238 20070
all 20071
spec 125 383 3088
spec 20072 242 20073
spec 20069 244 20074
mp 1310 20075 3088
mp 1317 20076 18749
mp 15300 20063 20077
intro 20078
dne 20079
intro 20080
mp 1312 3088 20081
imp 9450 3315
imp 20083 89
imp 20084 89
imp 2377 20085
imp 20086 89
imp 20087 89
imp 2353 20088
imp 20089 89
imp 20090 89
imp 13016 20091
imp 20092 89
imp 20093 89
all 20094
imp 20095 89
imp 20096 89
all 20097
imp 20098 89
imp 20099 89
all 20100
imp 20101 89
spec 1417 112 3088
imp 13008 89
imp 8591 20104
imp 20105 89
imp 20106 89
imp 1700 20107
imp 20108 89
imp 20109 89
imp 13007 20110
imp 20111 89
imp 20112 89
imp 12983 20113
imp 20114 89
imp 20115 89
all 20116
imp 20117 89
imp 20118 89
all 20119
imp 20120 89
spec 20100 17 3088
imp 12976 89
imp 6156 20123
imp 20124 89
imp 20125 89
imp 336 20126
imp 20127 89
imp 20128 89
imp 6359 20129
imp 20130 89
imp 20131 89
imp 6680 20132
imp 20133 89
imp 20134 89
all 20135
imp 20136 89
spec 20119 5 3088
spec 20135 1 3088
mp 245 3088 3088
mp 336 3088 3088
mp 412 19052 3088
intro 20142
mp 415 12883 20143
intro 20144
mp 418 20141 20145
intro 20146
mp 421 20140 20147
intro 20148
mp 424 20139 20149
intro 20150
mp 20137 20138 20151
intro 20152
mp 20121 20122 20153
intro 20154
mp 20102 20103 20155
intro 20156
intro 20157
mp 1420 20082 20158
intro 20159
intro 20160
intro 20161
intro 20162
intro 20163
intro 20164
gen 20165
gen 20166
gen 20167
gen 20168
gen 20169
gen 20170
gen 20171
mp 1435 20062 20172
intro 20173
mp 1211 3088 11057
imp 108 2935
imp 236 20176
spec 12235 1 12236
spec 20177 5 20178
mp 186 20179 3088
mp 204 20180 3088
mp 12223 12224 20181
intro 20182
dne 20183
intro 20184
mp 1299 20175 20185
intro 20186
intro 20187
gen 20188
gen 20189
mp 1305 20174 20190
intro 20191
imp 1550 89
all 20193
imp 20194 89
imp 1208 20195
all 20196
imp 1537 89
all 20198
imp 20199 89
ind 1208
spec 20198 51 3088
mp 813 20202 3088
intro 20203
mp 20200 20201 20204
imp 15697 89
all 20206
imp 20207 89
spec 20206 58 3088
s 7934
+ 20210 1
= 20211 2830
imp 20212 89
all 20213
imp 20214 89
+ 2835 7934
= 17 20216
imp 20217 89
all 20218
imp 20219 89
imp 20220 89
imp 20215 20221
imp 20222 89
imp 20223 89
imp 15686 20224
imp 20225 89
imp 20226 89
imp 262 20227
imp 20228 89
imp 20229 89
all 20230
imp 20231 89
imp 20232 89
all 20233
imp 20234 89
imp 1564 20235
spec 1204 5 3088
spec 20236 1 20237
mp 1172 20238 3088
mp 1202 20209 20239
intro 20240
mp 20208 3088 20241
intro 20242
gen 20243
mp 1207 3088 20244
intro 20245
dne 20246
intro 20247
gen 20248
mp 20197 20205 20249
mp 1209 20192 20250
intro 20251
* 306 127
s 20253
+ 20254 1
= 20255 2830
imp 20256 89
all 20257
imp 20258 89
+ 2835 20253
= 17 20260
imp 20261 89
all 20262
imp 20263 89
imp 20264 89
imp 20259 20265
imp 20266 89
imp 20267 89
imp 15686 20268
imp 20269 89
imp 20270 89
imp 262 20271
imp 20272 89
imp 20273 89
all 20274
imp 20275 89
imp 20276 89
all 20277
imp 20278 89
* 383 242
s 20280
+ 20281 1
= 20282 5691
imp 20283 89
all 20284
imp 20285 89
+ 5696 20280
= 17 20287
imp 20288 89
all 20289
imp 20290 89
imp 20291 89
imp 20286 20292
imp 20293 89
imp 20294 89
imp 19185 20295
imp 20296 89
imp 20297 89
imp 262 20298
imp 20299 89
imp 20300 89
all 20301
imp 20302 89
imp 20303 89
all 20304
imp 20305 89
imp 20294 11220
imp 20307 89
imp 20308 89
all 20309
imp 20310 89
imp 20311 89
all 20312
* 231 17
spec 11240 20314 11265
* 1245 244
s 20316
+ 20317 1
= 20318 3828
imp 20319 89
all 20320
imp 20321 89
+ 3833 20316
= 17 20323
imp 20324 89
all 20325
imp 20326 89
imp 20327 89
imp 20322 20328
imp 20329 89
imp 20330 89
imp 3825 20331
imp 20332 89
imp 20333 89
imp 262 20334
imp 20335 89
imp 20336 89
all 20337
imp 20338 89
imp 20339 89
all 20340
imp 20341 89
* 348 635
s 20343
+ 20344 1
= 20345 5442
imp 20346 89
all 20347
imp 20348 89
+ 5447 20343
= 17 20350
imp 20351 89
all 20352
imp 20353 89
imp 20354 89
imp 20349 20355
imp 20356 89
imp 20357 89
imp 14501 20358
imp 20359 89
imp 20360 89
imp 262 20361
imp 20362 89
imp 20363 89
all 20364
imp 20365 89
imp 20366 89
all 20367
imp 20368 89
= 242 294
imp 20370 89
all 20371
imp 20372 89
imp 20373 89
imp 292 20374
imp 20375 89
imp 11332 20376
imp 3822 20377
all 20378
all 20379
= 112 20323
imp 20381 89
all 20382
imp 20383 89
imp 20384 89
imp 20322 20385
imp 20386 89
imp 20387 89
imp 20380 20388
imp 20389 89
imp 20390 89
imp 11325 20391
imp 20392 89
imp 20393 89
all 20394
imp 20395 89
spec 20367 5 3088
spec 20394 1 3088
= 285 11424
imp 20399 89
all 20400
imp 20401 89
+ 11429 283
= 244 20403
imp 20404 89
all 20405
imp 20406 89
imp 20407 89
imp 20402 20408
imp 20409 89
spec 11480 58 11484
mp 11442 20411 11493
= 19449 11450
imp 20413 89
all 20414
imp 20415 89
+ 11455 2568
= 635 20417
imp 20418 89
all 20419
imp 20420 89
imp 20421 89
imp 20416 20422
imp 20423 89
imp 11513 20424
imp 11498 20425
= 285 11529
imp 20427 89
all 20428
imp 20429 89
+ 11534 283
= 347 20431
imp 20432 89
all 20433
imp 20434 89
imp 20435 89
imp 20430 20436
imp 20437 89
imp 1101 20438
imp 341 20439
all 20440
spec 20441 5 3088
spec 20426 1 20442
mp 379 20443 3088
mp 11215 20444 11707
mp 20410 20412 20445
intro 20446
mp 379 20447 11725
mp 301 3088 20448
intro 20449
* 6 17
s 20451
+ 20452 1
= 20453 11734
imp 20454 89
all 20455
imp 20456 89
+ 11739 20451
= 242 20458
imp 20459 89
all 20460
imp 20461 89
imp 20462 89
imp 20457 20463
imp 20464 89
+ 311 1
= 20466 11750
imp 20467 89
all 20468
imp 20469 89
+ 11755 310
= 242 20471
imp 20472 89
all 20473
imp 20474 89
imp 20475 89
imp 20470 20476
imp 20477 89
subst 20478 244 1 11947 3088
subst 20465 635 5 11748 20479
mp 301 3088 20480
intro 20481
mp 11422 20450 20482
intro 20483
dne 20484
intro 20485
intro 20486
gen 20487
gen 20488
mp 19185 3088 20489
mp 20294 20490 3088
intro 20491
mp 20297 11420 20492
intro 20493
mp 20300 20398 20494
intro 20495
mp 20396 20397 20496
intro 20497
intro 20498
mp 20307 3088 11971
intro 20500
dne 20501
mp 11219 20499 20502
intro 20503
mp 20294 3088 3088
intro 20505
intro 20506
mp 20307 3088 20507
intro 20508
dne 20509
mp 20294 20504 20510
intro 20511
mp 20308 20512 3088
mp 20369 3088 20513
intro 20514
gen 20515
mp 20310 3088 20516
intro 20517
dne 20518
mp 20342 3088 20519
intro 20520
gen 20521
mp 20313 20315 20522
intro 20523
dne 20524
intro 20525
mp 1162 3088 12001
intro 20527
dne 20528
mp 781 20526 20529
intro 20530
mp 1161 3088 3088
intro 20532
intro 20533
mp 1162 3088 20534
intro 20535
dne 20536
mp 1161 20531 20537
intro 20538
mp 1163 3088 3088
intro 20540
intro 20541
mp 1165 3088 20542
intro 20543
dne 20544
mp 1163 20539 20545
intro 20546
mp 1165 3088 12025
intro 20548
dne 20549
mp 262 20547 20550
intro 20551
mp 1166 20552 3088
mp 20306 3088 20553
intro 20554
gen 20555
mp 1168 3088 20556
intro 20557
dne 20558
mp 20279 3088 20559
intro 20560
gen 20561
mp 1171 3088 20562
intro 20563
dne 20564
intro 20565
gen 20566
gen 20567
mp 1205 20252 20568
intro 20569
* 231 635
s 20571
= 7 20572
imp 20573 89
all 20574
imp 20575 89
* 1 20572
+ 20577 5
= 347 20578
imp 20579 89
all 20580
imp 20581 89
imp 20582 89
imp 20576 20583
imp 20584 89
imp 20585 89
all 20586
imp 1133 89
all 20588
imp 20589 89
= 337 275
imp 20591 89
all 20592
imp 20593 89
imp 20594 89
imp 273 20595
imp 20596 89
imp 20597 89
all 20598
imp 20599 89
all 20600
spec 629 244 3088
spec 20601 242 20602
spec 20590 5 20603
= 169 20572
imp 20605 89
all 20606
imp 20607 89
+ 20577 17
= 347 20609
imp 20610 89
all 20611
imp 20612 89
imp 20613 89
imp 20608 20614
imp 20615 89
* 345 347
s 20617
= 7 20618
imp 20619 89
all 20620
imp 20621 89
* 1 20618
+ 20623 5
= 308 20624
imp 20625 89
all 20626
imp 20627 89
imp 20628 89
imp 20622 20629
imp 20630 89
* 345 244
s 20632
= 169 20633
imp 20634 89
all 20635
imp 20636 89
* 1 20633
+ 20638 17
= 635 20639
imp 20640 89
all 20641
imp 20642 89
imp 20643 89
imp 20637 20644
imp 20645 89
= 7 20633
imp 20647 89
all 20648
imp 20649 89
+ 20638 5
= 635 20651
imp 20652 89
all 20653
imp 20654 89
imp 20655 89
imp 20650 20656
imp 20657 89
imp 20658 104
imp 20646 20659
* 306 635
s 20661
= 169 20662
imp 20663 89
all 20664
imp 20665 89
* 1 20662
+ 20667 17
= 347 20668
imp 20669 89
all 20670
imp 20671 89
imp 20672 89
imp 20666 20673
imp 20674 89
= 7 20662
imp 20676 89
all 20677
imp 20678 89
+ 20667 5
= 347 20680
imp 20681 89
all 20682
imp 20683 89
imp 20684 89
imp 20679 20685
imp 20686 89
imp 20687 104
imp 20675 20688
all 20689
* 231 347
s 20691
= 169 20692
imp 20693 89
all 20694
imp 20695 89
* 1 20692
+ 20697 17
= 308 20698
imp 20699 89
all 20700
imp 20701 89
imp 20702 89
imp 20696 20703
imp 20704 89
= 7 20692
imp 20706 89
all 20707
imp 20708 89
+ 20697 5
= 308 20710
imp 20711 89
all 20712
imp 20713 89
imp 20714 89
imp 20709 20715
imp 20716 89
imp 20717 104
imp 20705 20718
all 20719
all 20720
= 337 524
imp 20722 89
all 20723
imp 20724 89
imp 20725 89
imp 522 20726
imp 20727 89
= 337 536
imp 20729 89
all 20730
imp 20731 89
imp 20732 89
imp 535 20733
imp 20734 89
imp 20735 104
imp 20728 20736
all 20737
all 20738
all 20739
spec 549 242 3088
spec 20740 127 20741
spec 20721 17 20742
spec 20690 1 20743
spec 20660 5 20744
imp 20631 20658
imp 1739 20746
imp 764 11575
all 20748
spec 20749 17 3088
spec 20747 1 20750
mp 2035 20751 3088
mp 20585 20752 3088
mp 19448 20745 20753
mp 19616 20754 3088
subst 20631 1 5 20755 3088
mp 20616 3088 20756
intro 20757
gen 20758
mp 20587 20604 20759
intro 20760
dne 20761
intro 20762
intro 20763
intro 20764
gen 20765
gen 20766
gen 20767
gen 20768
gen 20769
gen 20770
gen 20771
mp 1158 20570 20772
intro 20773
imp 885 844
imp 752 20775
all 20776
+ 242 17
+ 20778 1
= 20779 5
imp 20780 89
all 20781
imp 20782 89
imp 20783 89
imp 20777 20784
imp 20785 89
imp 20786 89
imp 752 20787
imp 20788 89
imp 20789 89
all 20790
+ 1895 1
= 20792 5
imp 20793 89
all 20794
imp 20795 89
imp 20796 89
imp 847 20797
imp 20798 89
imp 20799 89
imp 752 20800
imp 20801 89
imp 20802 89
all 20803
imp 20804 89
spec 857 113 3088
spec 20805 5 20806
imp 1133 282
imp 686 20808
all 20809
all 20810
imp 20811 89
imp 1587 20812
imp 20813 89
imp 20814 89
all 20815
imp 20816 89
imp 20817 89
all 20818
imp 20819 89
imp 1101 1072
imp 764 20821
all 20822
all 20823
imp 20824 89
all 20825
imp 8575 844
imp 752 20827
all 20828
imp 1133 1072
imp 686 20830
all 20831
all 20832
imp 20833 89
all 20834
imp 20835 89
imp 4179 20836
imp 20829 20837
imp 752 20838
imp 11574 1072
imp 1009 20840
all 20841
all 20842
imp 20843 89
all 20844
imp 20845 89
imp 4189 20846
imp 847 20847
imp 752 20848
all 20849
= 263 1017
imp 20851 89
all 20852
imp 20853 89
imp 20854 89
imp 1015 20855
imp 20856 89
imp 20857 1072
imp 1009 20858
all 20859
all 20860
imp 20861 89
all 20862
imp 20863 89
imp 19494 20864
imp 847 20865
imp 752 20866
all 20867
all 20868
spec 1085 127 3088
spec 20869 112 20870
spec 20850 17 20871
spec 20839 1 20872
mp 752 20873 3088
mp 20777 20874 3088
= 2323 20778
imp 20876 89
all 20877
imp 20878 89
= 1313 1895
imp 20880 89
all 20881
imp 20882 89
imp 20796 4179
imp 20883 20884
spec 4192 7348 4193
spec 20885 1 20886
= 7348 7348
spec 20877 5 3088
refl 7348
law 20890
mp 20888 20889 20891
intro 20892
mp 20879 20887 20893
mp 20783 20894 3088
mp 8518 20875 20895
imp 11574 282
imp 379 20897
all 20898
all 20899
imp 20900 89
imp 13758 20901
imp 20902 89
imp 20903 89
all 20904
imp 20905 89
imp 20906 89
all 20907
imp 20908 89
= 346 20210
imp 20910 89
all 20911
imp 20912 89
* 1 20210
+ 20914 127
= 5 20915
imp 20916 89
all 20917
imp 20918 89
imp 20919 89
imp 20913 20920
imp 20921 89
= 127 11208
imp 20923 89
all 20924
imp 20925 89
imp 20926 89
imp 11206 20927
imp 20928 89
= 112 11208
imp 20930 89
all 20931
imp 20932 89
imp 20933 89
imp 11206 20934
imp 20935 89
imp 20929 20936
imp 686 20937
all 20938
all 20939
imp 20940 89
imp 20922 20941
imp 20942 89
imp 20943 89
all 20944
imp 8575 929
imp 752 20946
all 20947
imp 3555 995
imp 752 20949
all 20950
s 8596
= 169 20952
imp 20953 89
all 20954
imp 20955 89
* 1 20952
+ 20957 17
= 5 20958
imp 20959 89
all 20960
imp 20961 89
imp 20962 89
imp 20956 20963
imp 20964 89
= 242 1017
imp 20966 89
all 20967
imp 20968 89
imp 20969 89
imp 1015 20970
imp 20971 89
imp 20972 1031
imp 379 20973
all 20974
all 20975
imp 20976 89
imp 20965 20977
imp 20978 89
imp 20979 89
all 20980
imp 20981 89
imp 840 20982
imp 20951 20983
imp 991 20984
imp 840 889
imp 752 20986
all 20987
= 5 19609
imp 20989 89
all 20990
imp 20991 89
imp 20992 89
imp 19608 20993
imp 20994 89
= 244 1094
imp 20996 89
all 20997
imp 20998 89
imp 20999 89
imp 1092 21000
imp 21001 89
= 112 1094
imp 21003 89
all 21004
imp 21005 89
imp 21006 89
imp 1092 21007
imp 21008 89
imp 21002 21009
imp 1009 21010
all 21011
all 21012
imp 21013 89
imp 20995 21014
imp 21015 89
imp 21016 89
all 21017
imp 21018 89
imp 885 21019
imp 20988 21020
imp 881 21021
all 21022
spec 1047 1 3088
spec 1046 5 21024
spec 21023 112 21025
spec 20985 17 21026
mp 748 21027 3088
mp 20948 21028 3088
= 20792 17
imp 21030 89
all 21031
imp 21032 89
= 113 1895
imp 21034 89
all 21035
imp 21036 89
= 128 8197
imp 21038 89
all 21039
imp 21040 89
+ 8197 1
= 21042 5
imp 21043 89
all 21044
imp 21045 89
imp 21046 1057
imp 21041 21047
spec 13344 20778 13345
spec 21048 5 21049
+ 17 242
= 21051 20778
spec 21035 242 3088
spec 8430 242 8431
mp 21052 21053 21054
intro 21055
mp 21037 21050 21056
mp 21033 21057 3088
mp 117 21029 21058
= 2317 1247
imp 21060 89
all 21061
imp 21062 89
+ 1252 244
= 17 21064
imp 21065 89
all 21066
imp 21067 89
imp 21068 89
imp 21063 21069
imp 21070 89
imp 11597 282
imp 1241 21072
all 21073
all 21074
imp 21075 89
imp 21071 21076
imp 21077 89
imp 21078 89
all 21079
imp 21080 89
imp 21081 89
all 21082
imp 21083 89
spec 21082 1 3088
imp 1133 20936
imp 686 21086
all 21087
all 21088
imp 21089 89
imp 20922 21090
imp 21091 89
spec 20904 17 3088
mp 20922 3088 3088
= 242 11506
imp 21095 89
all 21096
imp 21097 89
imp 21098 89
imp 11504 21099
imp 21100 89
= 127 11506
imp 21102 89
all 21103
imp 21104 89
imp 21105 89
imp 11504 21106
imp 21107 89
imp 21101 21108
imp 8297 21109
= 242 1094
imp 21111 89
all 21112
imp 21113 89
imp 21114 89
imp 1092 21115
imp 21116 89
imp 21002 21117
imp 1241 21118
all 21119
spec 21120 5 3088
spec 21110 1 21121
mp 686 21122 3088
* 231 308
s 21124
= 7 21125
imp 21126 89
all 21127
imp 21128 89
* 1 21125
+ 21130 5
= 337 21131
imp 21132 89
all 21133
imp 21134 89
imp 21135 89
imp 21129 21136
imp 21137 89
imp 21138 21101
imp 8297 21139
imp 11597 21002
imp 1241 21141
all 21142
spec 21143 5 3088
spec 21140 1 21144
mp 686 21145 3088
mp 1133 21146 3088
mp 20929 21123 21147
intro 21148
intro 21149
gen 21150
gen 21151
mp 21089 21094 21152
intro 21153
mp 21092 21093 21154
intro 21155
mp 20906 21085 21156
intro 21157
intro 21158
mp 20940 3088 3088
intro 21160
intro 21161
mp 20942 3088 21162
intro 21163
dne 21164
mp 20940 21159 21165
intro 21166
intro 21094
intro 21168
mp 20942 3088 21169
intro 21170
dne 21171
mp 20922 21167 21172
intro 21173
mp 20943 21174 3088
mp 21084 3088 21175
intro 21176
gen 21177
mp 20945 21059 21178
intro 21179
dne 21180
mp 20909 3088 21181
intro 21182
gen 21183
mp 20826 20896 21184
intro 21185
dne 21186
intro 21187
mp 20783 3088 3088
intro 21189
intro 21190
mp 20785 3088 21191
intro 21192
dne 21193
mp 20783 21188 21194
intro 21195
mp 20777 3088 3088
intro 21197
intro 21198
mp 20785 3088 21199
intro 21200
dne 21201
mp 20777 21196 21202
intro 21203
mp 20786 3088 3088
intro 21205
intro 21206
mp 20788 3088 21207
intro 21208
dne 21209
mp 20786 21204 21210
intro 21211
mp 752 3088 3088
intro 21213
intro 21214
mp 20788 3088 21215
intro 21216
dne 21217
mp 752 21212 21218
intro 21219
mp 20789 21220 3088
mp 20820 3088 21221
intro 21222
gen 21223
mp 20791 20807 21224
intro 21225
dne 21226
gen 21227
gen 21228
gen 21229
gen 21230
mp 1118 20774 21231
intro 21232
= 169 127
imp 21234 89
all 21235
imp 21236 89
imp 1101 20936
imp 21237 21238
all 21239
all 21240
imp 21241 89
all 21242
imp 21243 89
imp 840 21244
all 21245
spec 21245 5 3088
spec 92 5 3088
mp 15154 21247 21248
intro 21249
= 169 345
imp 21251 89
all 21252
imp 21253 89
imp 21254 21238
all 21255
all 21256
imp 21257 89
all 21258
imp 21259 89
imp 936 21260
imp 21245 21261
all 21262
imp 554 1073
all 21264
all 21265
imp 21266 89
all 21267
imp 21268 89
imp 12228 21269
ind 21245
= 0 275
imp 21272 89
all 21273
imp 21274 89
imp 21275 89
imp 273 21276
imp 21277 89
imp 11215 21278
imp 554 21279
all 21280
all 21281
spec 21267 0 3088
mp 21282 21283 12248
intro 21284
intro 21285
mp 21270 21271 21286
mp 840 3088 3088
imp 1133 1031
imp 13211 21289
all 21290
all 21291
imp 21292 89
all 21293
imp 21294 89
imp 11513 89
all 21296
imp 1101 89
all 21298
imp 21299 89
= 308 275
imp 21301 89
all 21302
imp 21303 89
imp 21304 89
imp 273 21305
imp 21306 89
imp 21307 89
all 21308
imp 21309 89
all 21310
spec 629 242 3088
spec 21311 127 21312
spec 21300 5 21313
imp 11574 21009
imp 634 21315
all 21316
all 21317
imp 21318 89
all 21319
imp 21320 89
* 345 242
s 21322
= 169 21323
imp 21324 89
all 21325
imp 21326 89
* 1 21323
+ 21328 17
= 5 21329
imp 21330 89
all 21331
imp 21332 89
imp 21333 89
imp 21327 21334
imp 21335 89
imp 21117 21009
imp 764 21337
all 21338
all 21339
imp 21340 89
imp 21336 21341
imp 21342 89
imp 21343 89
all 21344
= 59 244
imp 21346 89
all 21347
imp 21348 89
imp 8575 21349
imp 752 21350
all 21351
* 306 244
s 21353
= 169 21354
imp 21355 89
all 21356
imp 21357 89
* 1 21354
+ 21359 17
= 5 21360
imp 21361 89
all 21362
imp 21363 89
imp 21364 89
imp 21358 21365
imp 21366 89
= 244 1126
imp 21368 89
all 21369
imp 21370 89
imp 21371 89
imp 1124 21372
imp 21373 89
= 112 1126
imp 21375 89
all 21376
imp 21377 89
imp 21378 89
imp 1124 21379
imp 21380 89
imp 21374 21381
imp 686 21382
all 21383
all 21384
imp 21385 89
imp 21367 21386
imp 21387 89
imp 21388 89
all 21389
imp 21390 89
imp 8575 21391
imp 21352 21392
imp 12917 21393
= 602 244
imp 21395 89
all 21396
imp 21397 89
= 59 635
imp 21399 89
all 21400
imp 21401 89
imp 840 21402
imp 752 21403
all 21404
= 5 20609
imp 21406 89
all 21407
imp 21408 89
imp 21409 89
imp 20608 21410
imp 21411 89
= 635 11567
imp 21413 89
all 21414
imp 21415 89
imp 21416 89
imp 11565 21417
imp 21418 89
= 112 11567
imp 21420 89
all 21421
imp 21422 89
imp 21423 89
imp 11565 21424
imp 21425 89
imp 21419 21426
imp 1009 21427
all 21428
all 21429
imp 21430 89
imp 21412 21431
imp 21432 89
imp 21433 89
all 21434
imp 21435 89
imp 3555 21436
imp 21405 21437
imp 21398 21438
all 21439
= 347 1017
imp 21441 89
all 21442
imp 21443 89
imp 21444 89
imp 1015 21445
imp 21446 89
imp 21447 1031
imp 1009 21448
all 21449
all 21450
imp 21451 89
imp 1005 21452
imp 21453 89
imp 21454 89
all 21455
imp 21456 89
imp 840 21457
imp 998 21458
imp 991 21459
all 21460
all 21461
spec 1047 5 3088
spec 21462 112 21463
spec 21440 17 21464
spec 21394 1 21465
mp 881 21466 3088
imp 5243 21349
imp 752 21468
spec 21469 1 3088
mp 752 21470 3088
imp 8518 108
imp 13704 21472
spec 125 1 3088
spec 124 112 21474
spec 21473 242 21475
mp 885 21476 3088
mp 12427 21477 3088
mp 3555 21471 21478
intro 21479
intro 21480
gen 21481
mp 892 21467 21482
= 3348 127
imp 21484 89
all 21485
imp 21486 89
imp 19494 108
imp 4140 21488
spec 124 244 21474
spec 21489 112 21490
* 345 635
s 21492
= 7 21493
imp 21494 89
all 21495
imp 21496 89
* 1 21493
+ 21498 5
= 347 21499
imp 21500 89
all 21501
imp 21502 89
imp 21503 89
imp 21497 21504
imp 21505 89
imp 21506 5276
imp 1133 5294
all 21508
= 8 337
imp 21510 89
all 21511
imp 21512 89
imp 20597 21513
all 21514
all 21515
spec 1052 244 3088
spec 21516 242 21517
spec 21509 17 21518
spec 21507 1 21519
mp 11513 21520 3088
mp 5243 21491 21521
mp 21487 21522 3088
mp 885 21483 21523
imp 11597 21381
imp 2825 21525
all 21526
all 21527
imp 21528 89
all 21529
imp 21530 89
spec 21529 1 3088
= 5 242
imp 21533 89
= 232 635
imp 21535 89
all 21536
imp 21537 89
= 244 20710
imp 21539 89
all 21540
imp 21541 89
imp 21542 89
imp 20709 21543
imp 21544 89
= 127 20710
imp 21546 89
all 21547
imp 21548 89
imp 21549 89
imp 20709 21550
imp 21551 89
imp 21545 21552
imp 21538 21553
= 242 11567
imp 21555 89
all 21556
imp 21557 89
imp 21558 89
imp 11565 21559
imp 21560 89
imp 21419 21561
imp 379 21562
all 21563
spec 21564 5 3088
spec 21554 1 21565
mp 764 21566 3088
* 231 337
s 21568
= 7 21569
imp 21570 89
all 21571
imp 21572 89
* 1 21569
+ 21574 5
= 263 21575
imp 21576 89
all 21577
imp 21578 89
imp 21579 89
imp 21573 21580
imp 21581 89
imp 21582 21545
imp 21538 21583
imp 11621 21419
imp 379 21585
all 21586
spec 21587 5 3088
spec 21584 1 21588
mp 764 21589 3088
mp 11574 21590 3088
mp 21117 21567 21591
intro 21592
spec 11713 242 11714
spec 11720 242 11721
mp 634 21595 3088
mp 3118 21594 21596
mp 21534 21597 3088
mp 764 21593 21598
mp 21009 3088 21599
intro 21600
* 6 347
s 21602
= 169 21603
imp 21604 89
all 21605
imp 21606 89
* 1 21603
+ 21608 17
= 127 21609
imp 21610 89
all 21611
imp 21612 89
imp 21613 89
imp 21607 21614
imp 21615 89
subst 3107 5 242 3088 3159
* 383 308
s 21618
= 7 21619
imp 21620 89
all 21621
imp 21622 89
* 1 21619
+ 21624 5
= 337 21625
imp 21626 89
all 21627
imp 21628 89
imp 21629 89
imp 21623 21630
imp 21631 89
* 1245 347
s 21633
= 7 21634
imp 21635 89
all 21636
imp 21637 89
* 1 21634
+ 21639 5
= 127 21640
imp 21641 89
all 21642
imp 21643 89
imp 21644 89
imp 21638 21645
imp 21646 89
= 346 21619
imp 21648 89
all 21649
imp 21650 89
+ 21624 127
= 337 21652
imp 21653 89
all 21654
imp 21655 89
imp 21656 89
imp 21651 21657
imp 21658 89
* 1245 337
s 21660
= 307 21661
imp 21662 89
all 21663
imp 21664 89
* 1 21661
+ 21666 242
= 263 21667
imp 21668 89
all 21669
imp 21670 89
imp 21671 89
imp 21665 21672
imp 21673 89
= 7 21661
imp 21675 89
all 21676
imp 21677 89
+ 21666 5
= 263 21679
imp 21680 89
all 21681
imp 21682 89
imp 21683 89
imp 21678 21684
imp 21685 89
imp 21686 5422
imp 21674 21687
* 348 263
s 21689
= 169 21690
imp 21691 89
all 21692
imp 21693 89
* 1 21690
+ 21695 17
= 1365 21696
imp 21697 89
all 21698
imp 21699 89
imp 21700 89
imp 21694 21701
imp 21702 89
= 7 21690
imp 21704 89
all 21705
imp 21706 89
+ 21695 5
= 1365 21708
imp 21709 89
all 21710
imp 21711 89
imp 21712 89
imp 21707 21713
imp 21714 89
imp 21715 104
imp 21703 21716
all 21717
* 231 1365
s 21719
= 169 21720
imp 21721 89
all 21722
imp 21723 89
* 1 21720
+ 21725 17
= 1328 21726
imp 21727 89
all 21728
imp 21729 89
imp 21730 89
imp 21724 21731
imp 21732 89
= 7 21720
imp 21734 89
all 21735
imp 21736 89
+ 21725 5
= 1328 21738
imp 21739 89
all 21740
imp 21741 89
imp 21742 89
imp 21737 21743
imp 21744 89
imp 21745 104
imp 21733 21746
all 21747
all 21748
= 1357 524
imp 21750 89
all 21751
imp 21752 89
imp 21753 89
imp 522 21754
imp 21755 89
= 1357 536
imp 21757 89
all 21758
imp 21759 89
imp 21760 89
imp 535 21761
imp 21762 89
imp 21763 104
imp 21756 21764
all 21765
all 21766
all 21767
spec 549 308 3088
spec 21768 347 21769
spec 21749 242 21770
spec 21718 112 21771
spec 21688 1 21772
mp 21659 21773 3088
mp 21632 21774 3088
subst 21647 112 1 21775 3088
intro 21776
* 6 337
s 21778
= 169 21779
imp 21780 89
all 21781
imp 21782 89
* 1 21779
+ 21784 17
= 263 21785
imp 21786 89
all 21787
imp 21788 89
imp 21789 89
imp 21783 21790
imp 21791 89
subst 18871 242 5 21617 18931
subst 21792 5 242 21793 3088
mp 21632 21777 21794
subst 21616 242 5 21617 21795
mp 21009 3088 21796
intro 21797
mp 21534 21601 21798
intro 21799
dne 21800
intro 21801
intro 21802
gen 21803
gen 21804
mp 21318 21532 21805
intro 21806
intro 21807
mp 21340 3088 3088
intro 21809
intro 21810
mp 21342 3088 21811
intro 21812
dne 21813
mp 21340 21808 21814
intro 21815
mp 21336 3088 3088
intro 21817
intro 21818
mp 21342 3088 21819
intro 21820
dne 21821
mp 21336 21816 21822
intro 21823
mp 21343 21824 3088
mp 21531 3088 21825
intro 21826
gen 21827
mp 21345 21524 21828
intro 21829
dne 21830
mp 21321 3088 21831
intro 21832
gen 21833
mp 21297 21314 21834
intro 21835
dne 21836
mp 21295 3088 21837
intro 21838
gen 21839
mp 21243 21288 21840
intro 21841
dne 21842
intro 21843
= 25 168
imp 21845 89
all 21846
imp 21847 89
imp 186 108
imp 21848 21849
spec 124 193 21474
spec 21850 17 21851
spec 102 1 3088
mp 102 21852 21853
mp 936 21854 3088
mp 840 21844 21855
intro 21856
intro 21857
gen 21858
mp 21263 21287 21859
mp 21246 21250 21860
intro 21861
intro 21862
intro 21863
gen 21864
gen 21865
gen 21866
gen 21867
mp 1086 21233 21868
intro 21869
mp 279 3088 3088
intro 21871
intro 21872
mp 281 3088 21873
intro 21874
dne 21875
+ 5 274
= 21877 127
spec 13702 274 3088
* 5 518
+ 17 21880
= 21881 1
subst 7719 127 275 3088 7741
= 25 42
spec 15 5 3088
spec 21884 274 21885
subst 21882 275 127 21883 21886
mp 21878 21879 21887
intro 21888
mp 13704 3088 21889
intro 21890
gen 21891
mp 278 21876 21892
intro 21893
dne 21894
intro 21895
gen 21896
gen 21897
gen 21898
gen 21899
mp 1053 21870 21900
intro 21901
* 6 242
s 21903
* 21904 1
* 21323 17
s 21906
= 21905 21907
imp 21908 89
all 21909
imp 21910 89
imp 3151 21911
all 21912
imp 21913 89
all 21914
imp 204 889
imp 752 21916
all 21917
* 6 244
s 21919
* 21920 1
* 11500 17
s 21922
= 21921 21923
imp 21924 89
all 21925
imp 21926 89
imp 936 21927
all 21928
imp 21929 89
all 21930
imp 21931 89
imp 21918 21932
imp 881 21933
spec 953 17 3088
spec 21934 5 21935
mp 991 21936 3088
mp 998 21937 3088
= 232 21323
imp 21939 89
all 21940
imp 21941 89
+ 21328 112
= 5 21943
imp 21944 89
all 21945
imp 21946 89
imp 21947 89
imp 21942 21948
imp 21949 89
imp 1101 21009
imp 764 21951
all 21952
all 21953
imp 21954 89
imp 21950 21955
imp 21956 89
imp 21957 89
all 21958
imp 21959 89
* 518 5
s 21961
* 517 242
+ 21963 17
* 21962 21964
+ 242 21965
= 21966 524
imp 21967 89
all 21968
imp 21969 89
imp 21970 89
imp 522 21971
imp 21972 89
* 21354 112
s 21974
* 21353 635
+ 21976 127
* 21975 21977
+ 635 21978
= 21979 1017
imp 21980 89
all 21981
imp 21982 89
imp 21983 89
imp 1015 21984
imp 21985 89
imp 1024 21986
imp 1009 21987
all 21988
all 21989
imp 21990 89
imp 21973 21991
imp 21992 89
s 503
* 268 127
+ 21995 5
* 21994 21996
+ 127 21997
spec 21958 21998 3088
= 25 517
imp 22000 89
all 22001
imp 22002 89
imp 121 11719
spec 175 5 3088
spec 22004 268 22005
= 128 517
imp 22007 89
all 22008
imp 22009 89
imp 8518 121
imp 14244 22011
= 128 17
imp 22013 89
all 22014
imp 22015 89
imp 108 1057
imp 22016 22017
all 22018
spec 125 5 3088
spec 22019 112 22020
spec 22012 268 22021
mp 14044 22022 3088
+ 11384 1
= 22024 517
imp 22025 89
all 22026
imp 22027 89
= 128 11384
imp 22029 89
all 22030
imp 22031 89
= 2323 12527
imp 22033 89
all 22034
imp 22035 89
+ 12527 1
= 22037 5
imp 22038 89
all 22039
imp 22040 89
imp 22041 8518
imp 22036 22042
= 1313 17
imp 22044 89
all 22045
imp 22046 89
imp 108 4179
imp 22047 22048
all 22049
spec 125 112 3088
spec 22050 7364 22051
spec 22043 268 22052
= 112 7364
imp 5422 8518
spec 110 112 3088
spec 22055 7364 22056
= 1 11384
spec 56 112 3088
refl 7364
law 22060
subst 22058 7364 112 22059 22061
mp 22054 22057 22062
mp 22032 22053 22063
= 22037 457
imp 22065 89
all 22066
imp 22067 89
imp 8518 22068
imp 15717 22069
= 602 306
imp 22071 89
all 22072
imp 22073 89
+ 7362 1
= 22075 706
imp 22076 89
all 22077
imp 22078 89
imp 108 22079
imp 22074 22080
all 22081
= 22075 148
imp 22083 89
all 22084
imp 22085 89
imp 108 22086
imp 991 22087
all 22088
all 22089
spec 157 51 3088
spec 22090 168 22091
spec 22082 112 22092
spec 22070 112 22093
mp 15713 22094 15726
spec 92 112 3088
mp 14824 22095 22096
mp 22028 22064 22097
mp 22010 22023 22098
mp 22003 22006 22099
mp 522 3088 22100
* 1 21996
+ 22102 127
* 22103 269
+ 22104 5
= 21998 22105
spec 21968 22103 3088
s 968
* 22108 21964
+ 242 22109
* 1 21964
+ 22111 242
* 22112 518
+ 22113 17
= 22110 22114
* 21323 1
s 22116
* 21322 244
+ 22118 5
* 22117 22119
+ 244 22120
* 1 22119
+ 22122 244
* 22123 21323
+ 22124 5
= 22121 22125
all 22126
* 21354 1
s 22128
* 21353 17
+ 22130 5
* 22129 22131
+ 17 22132
* 1 22131
+ 22134 17
* 22135 21354
+ 22136 5
= 22133 22137
all 22138
all 22139
spec 966 268 3088
spec 22140 127 22141
spec 22127 5 22142
spec 22115 1 22143
mp 22106 22107 22144
intro 22145
mp 21970 22101 22146
intro 22147
mp 21973 3088 22148
* 1011 1
= 22150 21978
imp 22151 89
all 22152
imp 22153 89
* 20572 1
= 22155 5
imp 22156 89
all 22157
imp 22158 89
= 4893 20609
imp 22160 89
all 22161
imp 22162 89
imp 22163 89
imp 20608 22164
imp 22165 89
imp 22159 22166
imp 20616 22167
+ 22118 112
* 21907 22169
= 169 20618
imp 22171 89
all 22172
imp 22173 89
+ 20623 17
= 308 22175
imp 22176 89
all 22177
imp 22178 89
imp 22179 89
imp 22174 22180
imp 22181 89
* 20618 1
= 22183 5
imp 22184 89
all 22185
imp 22186 89
+ 308 5
= 22188 22175
imp 22189 89
all 22190
imp 22191 89
imp 22192 89
imp 22174 22193
imp 22194 89
imp 22187 22195
imp 22182 22196
all 22197
= 169 21125
imp 22199 89
all 22200
imp 22201 89
+ 21130 17
= 337 22203
imp 22204 89
all 22205
imp 22206 89
imp 22207 89
imp 22202 22208
imp 22209 89
* 21125 1
= 22211 5
imp 22212 89
all 22213
imp 22214 89
+ 337 5
= 22216 22203
imp 22217 89
all 22218
imp 22219 89
imp 22220 89
imp 22202 22221
imp 22222 89
imp 22215 22223
imp 22210 22224
all 22225
all 22226
= 263 524
imp 22228 89
all 22229
imp 22230 89
imp 22231 89
imp 522 22232
imp 22233 89
+ 263 5
= 22235 524
imp 22236 89
all 22237
imp 22238 89
imp 22239 89
imp 522 22240
imp 22241 89
imp 972 22242
imp 22234 22243
all 22244
all 22245
all 22246
spec 986 244 3088
spec 22247 242 22248
spec 22227 5 22249
spec 22198 1 22250
spec 22168 22170 22251
mp 1024 22252 3088
= 22150 21975
imp 22254 89
all 22255
imp 22256 89
* 383 635
s 22258
* 22259 127
s 22260
= 22155 22261
imp 22262 89
all 22263
imp 22264 89
* 22261 5
= 22155 22266
imp 22267 89
all 22268
imp 22269 89
imp 22265 22270
= 22183 17
imp 22272 89
all 22273
imp 22274 89
= 22183 69
imp 22276 89
all 22277
imp 22278 89
imp 22275 22279
all 22280
spec 825 21904 3088
spec 22281 21907 22282
spec 22271 22169 22283
= 7 244
imp 22285 89
all 22286
imp 22287 89
* 6 635
s 22289
* 22290 1
= 22291 22261
imp 22292 89
all 22293
imp 22294 89
imp 22288 22295
spec 22296 5 3088
mp 1009 22297 3088
mp 22257 22284 22298
mp 22154 22253 22299
intro 22300
intro 22301
gen 22302
gen 22303
mp 21990 22149 22304
intro 22305
mp 21993 21999 22306
intro 22307
mp 21960 3088 22308
intro 22309
gen 22310
mp 21915 21938 22311
intro 22312
dne 22313
intro 22314
intro 22315
intro 22316
gen 22317
gen 22318
gen 22319
gen 22320
mp 1048 21902 22321
intro 22322
mp 522 3088 3088
intro 22324
intro 22325
mp 530 3088 22326
intro 22327
dne 22328
mp 522 3088 22329
mp 528 3088 3088
intro 22331
intro 22332
mp 530 3088 22333
intro 22334
dne 22335
+ 244 17
= 22337 21943
imp 22338 89
all 22339
imp 22340 89
= 22116 17
imp 22342 89
all 22343
+ 21359 127
= 1629 22345
imp 22346 89
all 22347
imp 22348 89
* 8 21323
+ 22350 112
= 22337 22351
spec 22347 8 3088
* 18 21354
+ 22354 127
= 7816 22355
* 5 21323
+ 22357 112
subst 18759 244 22358 3088 18867
* 17 21354
+ 22360 127
+ 22361 1
= 22362 22355
* 21354 5
= 1 22364
refl 22116
law 22366
subst 22365 22116 17 3088 22367
subst 6012 17 22116 22368 6020
+ 22361 22364
= 22370 1
* 1 16984
+ 2469 112
+ 16985 22373
+ 5 22374
+ 5937 22375
+ 22372 22376
+ 1 22377
= 1 22355
= 22355 1
+ 16985 2469
+ 5 22381
+ 5937 22382
+ 22372 22383
+ 1 22384
+ 22385 112
+ 17004 5423
+ 17 22387
+ 555 22388
+ 18159 22389
+ 5 22390
+ 22391 127
= 22392 1
+ 22384 112
+ 1 22394
+ 22390 127
+ 5 22396
= 22397 8
= 22396 1
+ 22383 112
+ 22372 22400
+ 22389 127
+ 18159 22402
+ 18159 1
= 22403 22404
= 22402 1
+ 22382 112
+ 5937 22407
+ 22388 127
+ 555 22409
+ 555 1
= 22410 22411
= 22409 1
+ 22381 112
+ 5 22414
+ 22387 127
+ 17 22416
= 22417 25
+ 22387 1
+ 5423 1
+ 17004 22420
= 22419 22421
+ 17134 5
+ 22423 1
+ 17134 8
= 22424 22425
all 22426
spec 23 16985 3088
spec 22427 2469 22428
spec 22422 112 22429
refl 22415
law 22431
subst 22418 22414 22374 22430 22432
+ 22388 1
+ 17 22419
= 22434 22435
spec 8373 22381 8374
spec 22436 112 22437
subst 22413 22415 22375 22433 22438
refl 22408
law 22440
subst 22412 22407 22375 22439 22441
+ 22389 1
+ 555 22434
= 22443 22444
+ 8710 5
+ 22446 1
+ 8710 8
= 22447 22448
all 22449
spec 23 5937 3088
spec 22450 22382 22451
spec 22445 112 22452
subst 22406 22408 22376 22442 22453
refl 22401
law 22455
subst 22405 22400 22376 22454 22456
+ 22390 1
+ 18159 22443
= 22458 22459
+ 18166 5
+ 22461 1
+ 18166 8
= 22462 22463
all 22464
spec 23 22372 3088
spec 22465 22383 22466
spec 22460 112 22467
subst 22399 22401 22377 22457 22468
refl 22395
law 22470
subst 22398 22394 22377 22469 22471
+ 22391 1
+ 5 22458
= 22473 22474
spec 22 22384 7897
spec 22475 112 22476
subst 22393 22395 22378 22472 22477
= 22355 7778
= 22354 1
+ 16984 242
+ 51 22481
* 13 22482
+ 16977 244
+ 51 22484
* 6105 22485
= 22486 1
+ 22372 5937
+ 1 22488
+ 22489 22382
+ 18159 555
+ 5 22491
+ 22492 22388
= 22493 1
+ 22488 22382
+ 1 22495
+ 22491 22388
+ 5 22497
= 22498 8
+ 22491 1
+ 18159 22411
= 22500 22501
spec 22465 5937 22466
spec 22502 22382 22503
refl 22496
law 22505
subst 22499 22495 22384 22504 22506
+ 22492 1
+ 5 22500
= 22508 22509
spec 22 22488 7897
spec 22510 22382 22511
subst 22494 22496 22385 22507 22512
* 1 22482
* 5 22482
+ 22514 22515
* 5 22485
* 17 22485
+ 22517 22518
= 22519 1
+ 22489 22515
+ 22492 22518
= 22522 22508
= 22518 1
* 5 22481
+ 7283 22525
* 17 22484
+ 7759 22527
= 22528 1
+ 5 22525
+ 17 22527
= 22531 25
+ 16977 1
* 17 22533
+ 17004 70
= 22534 22535
spec 8402 16984 8403
spec 22536 242 22537
refl 22530
law 22539
subst 22532 22525 22381 22538 22540
+ 1 22527
= 22528 22542
refl 22526
law 22544
subst 22543 7283 5 8395 22545
subst 22529 22530 22382 22541 22546
spec 8401 22481 8404
subst 22524 22526 22382 22547 22548
refl 22521
law 22550
subst 22523 22515 22382 22549 22551
+ 1 22518
= 22519 22553
= 22517 1
* 1 22481
+ 52 22556
* 5 22484
+ 7283 22558
= 22559 1
+ 1 22556
+ 5 22558
= 22562 8
* 5 22533
+ 18159 59
= 22564 22565
spec 73 16984 7294
spec 22566 242 22567
refl 22561
law 22569
subst 22563 22556 22488 22568 22570
+ 1 22558
= 22559 22572
refl 22557
law 22574
subst 22573 52 1 7287 22575
subst 22560 22561 22489 22571 22576
spec 7293 22481 7295
subst 22555 22557 22489 22577 22578
refl 22516
law 22580
subst 22554 22514 22489 22579 22581
subst 22520 22521 22490 22552 22582
* 6105 1
+ 59 70
= 22584 22585
spec 79 5 7856
spec 22586 22482 22587
subst 22487 22516 22490 22583 22588
subst 22487 22490 22385 22513 22589
* 13 21323
* 6105 21354
= 22592 22584
= 21354 1
+ 22481 51
+ 22484 51
= 22596 1
+ 16984 5170
+ 16977 602
+ 51 22533
= 22599 22600
+ 17006 8
+ 17006 1
+ 5 22603
= 22602 22604
all 22605
spec 34 16984 3088
spec 22606 51 22607
spec 22601 242 22608
+ 16984 5168
+ 16977 2690
= 22611 22533
refl 22610
law 22613
subst 22612 5168 5170 5175 22614
+ 22484 1
+ 16977 1313
= 22616 22617
+ 17006 5
+ 22619 1
= 22620 22602
all 22621
spec 23 16984 3088
spec 22622 242 22623
spec 22618 51 22624
subst 22597 22610 22598 22615 22625
subst 22597 22598 22482 22609 22626
s 22481
= 1 22596
+ 22481 0
s 22630
+ 22484 0
s 22632
= 22633 193
add0 22481
law 22635
refl 22631
law 22637
subst 22634 22630 22481 22636 22638
addS 22481 0
law 22640
subst 22597 22631 22628 22639 22641
refl 22595
law 22643
subst 22629 22595 22628 22642 22644
= 21354 193
= 21353 1
* 7756 242
* 5170 244
= 22649 1
+ 242 16984
spec 5173 16984 5174
+ 12527 16984
+ 10802 16977
+ 1 16977
= 22654 22655
spec 56 242 3088
refl 22653
law 22658
subst 22656 12527 242 22657 22659
= 18114 18116
spec 7387 127 7388
spec 22661 242 22662
subst 22650 22653 22651 22660 22663
subst 22650 22651 22481 22652 22664
= 21353 5957
= 306 1
spec 18560 51 18561
= 1 5168
= 5168 1
= 5181 193
add0 127
law 22672
refl 7788
law 22674
subst 22671 7787 127 22673 22675
addS 127 0
law 22677
subst 22670 7788 345 22676 22678
refl 7782
law 22680
subst 22669 7782 345 22679 22681
subst 22667 7782 7756 22668 22682
refl 21322
law 22684
subst 22666 345 7756 22683 22685
subst 22647 22648 22481 22665 22686
refl 21323
law 22688
subst 22646 21322 22481 22687 22689
subst 22594 22628 22595 22645 22690
subst 22594 22595 22482 22627 22691
refl 22591
law 22693
subst 22593 21323 22482 22692 22694
= 22354 21359
spec 21884 1 21885
refl 22350
law 22698
subst 22696 8 13 22697 22699
subst 22480 22591 22483 22695 22700
subst 22480 22483 22385 22590 22701
refl 22351
law 22703
subst 22479 22350 22385 22702 22704
subst 22380 22386 22378 22478 22705
subst 22379 22351 22378 22706 22704
+ 22375 22489
+ 5423 127
+ 17004 22709
+ 17 22710
+ 22711 22492
= 22712 1
+ 5937 22374
+ 22372 22714
+ 1 22715
+ 5 22716
+ 555 22710
+ 18159 22718
+ 5 22719
+ 17 22720
= 22721 1
+ 5 22715
+ 1 22723
+ 17 22719
+ 5 22725
= 22726 8
= 22725 1
+ 5 22714
+ 22372 22729
+ 17 22718
+ 18159 22731
= 22732 22404
+ 17 22411
+ 555 25
= 22734 22735
+ 5 113
= 8371 22737
all 22738
spec 34 5 3088
spec 22739 5937 22740
spec 22736 22374 22741
refl 22730
law 22743
subst 22733 22729 22376 22742 22744
+ 17 22404
+ 18159 25
= 22746 22747
spec 22739 22372 22740
spec 22748 22714 22749
subst 22728 22730 22377 22745 22750
refl 22724
law 22752
subst 22727 22723 22377 22751 22753
spec 22739 1 22740
spec 32 22715 22755
subst 22722 22724 22378 22754 22756
+ 22374 22489
+ 5 22758
+ 22710 22492
+ 17 22760
= 22761 25
= 22760 1
+ 5937 22373
+ 22372 22764
+ 1 22765
+ 16985 22766
+ 555 22709
+ 18159 22768
+ 5 22769
+ 17004 22770
= 22771 1
+ 16985 22765
+ 1 22773
+ 17004 22769
+ 5 22775
= 22776 8
= 22775 1
+ 16985 22764
+ 22372 22779
+ 17004 22768
+ 18159 22781
= 22782 22404
+ 17004 22411
+ 17004 1
+ 555 22785
= 22784 22786
+ 17134 1
+ 5 22788
= 22425 22789
all 22790
spec 34 16985 3088
spec 22791 5937 22792
spec 22787 22373 22793
refl 22780
law 22795
subst 22783 22779 22714 22794 22796
+ 17004 22404
+ 18159 22785
= 22798 22799
spec 22791 22372 22792
spec 22800 22764 22801
subst 22778 22780 22715 22797 22802
refl 22774
law 22804
subst 22777 22773 22715 22803 22805
+ 17004 8
+ 5 22785
= 22807 22808
spec 22791 1 22792
spec 22809 22765 22810
subst 22772 22774 22716 22806 22811
+ 22373 22489
+ 16985 22813
+ 22709 22492
+ 17004 22815
= 22816 22785
= 22815 1
+ 5937 112
+ 22372 22819
+ 1 22820
+ 2469 22821
+ 555 127
+ 18159 22823
+ 5 22824
+ 5423 22825
= 22826 1
+ 2469 22820
+ 1 22828
+ 5423 22824
+ 5 22830
= 22831 8
= 22830 1
+ 2469 22819
+ 22372 22834
+ 5423 22823
+ 18159 22836
= 22837 22404
+ 5423 22411
+ 555 22420
= 22839 22840
+ 5519 8
+ 5 16520
= 22842 22843
all 22844
spec 34 2469 3088
spec 22845 5937 22846
spec 22841 112 22847
refl 22835
law 22849
subst 22838 22834 22764 22848 22850
+ 5423 22404
+ 18159 22420
= 22852 22853
spec 22845 22372 22846
spec 22854 22819 22855
subst 22833 22835 22765 22851 22856
refl 22829
law 22858
subst 22832 22828 22765 22857 22859
+ 5423 8
+ 5 22420
= 22861 22862
spec 22845 1 22846
spec 22863 22820 22864
subst 22827 22829 22766 22860 22865
+ 112 22489
+ 2469 22867
+ 127 22492
+ 5423 22869
= 22870 22420
= 22869 1
+ 112 22488
+ 1 22873
+ 127 22491
+ 5 22875
= 22876 8
= 22875 1
+ 112 5937
+ 22372 22879
+ 127 555
+ 18159 22881
= 22882 22404
spec 7779 5937 7780
refl 22880
law 22885
subst 22883 22879 22819 22884 22886
+ 127 22404
+ 18159 128
= 22888 22889
+ 242 8
+ 5 2323
= 22891 22892
all 22893
spec 34 112 3088
spec 22894 22372 22895
spec 22890 5937 22896
subst 22878 22880 22820 22887 22897
refl 22874
law 22899
subst 22877 22873 22820 22898 22900
spec 22894 1 22895
spec 7830 22488 22902
subst 22872 22874 22821 22901 22903
refl 22868
law 22905
subst 22871 22867 22821 22904 22906
+ 22709 1
+ 5423 128
= 22908 22909
+ 5519 5
+ 22911 1
= 22912 22842
all 22913
spec 23 2469 3088
spec 22914 112 22915
spec 22910 22489 22916
subst 22818 22868 22822 22907 22917
subst 22818 22822 22766 22866 22918
refl 22814
law 22920
subst 22817 22813 22766 22919 22921
+ 22710 1
+ 17004 22908
= 22923 22924
spec 22427 22373 22428
spec 22925 22489 22926
subst 22763 22814 22767 22922 22927
subst 22763 22767 22716 22812 22928
refl 22759
law 22930
subst 22762 22758 22716 22929 22931
+ 22711 1
+ 17 22923
= 22933 22934
spec 8373 22374 8374
spec 22935 22489 22936
subst 22713 22759 22717 22932 22937
subst 22713 22717 22378 22757 22938
+ 22375 22116
+ 22711 22364
= 22941 22933
= 22364 1
* 22482 1
* 22485 5
= 22945 1
* 22481 1
+ 55 22947
* 22484 5
+ 248 22949
= 22950 1
+ 1 22947
+ 5 22949
= 22953 8
= 22949 1
* 16984 1
+ 22956 6284
* 16977 5
+ 22958 6655
= 22959 1
+ 22372 6284
+ 18159 6655
= 22962 22404
refl 22961
law 22964
subst 22963 6284 5937 17511 22965
= 22959 18123
= 22958 1
* 127 5937
* 242 555
= 22970 1
* 5930 242
* 2469 1
* 5 6284
= 22973 22974
spec 85 127 7240
spec 22975 242 22976
* 7269 242
* 8760 244
= 22979 5957
spec 6631 1 6632
refl 22978
law 22982
subst 22980 7269 5930 22981 22983
= 1 22979
spec 6659 1 6660
spec 17459 242 22986
subst 22985 22978 22969 22987 22983
subst 22971 22978 22972 22984 22988
subst 22971 22972 22372 22977 22989
* 127 6284
* 242 6655
= 22992 6284
refl 22991
law 22994
subst 22993 6284 5937 17511 22995
spec 18327 1 18328
subst 22968 22991 22969 22996 22997
subst 22968 22969 22372 22990 22998
refl 22957
law 23000
subst 22967 22956 22372 22999 23001
subst 22960 22961 22488 22966 23002
* 22484 1
+ 18325 7320
= 23004 23005
* 22619 1
+ 18351 59
= 23007 23008
all 23009
spec 80 16984 3088
spec 23010 242 23011
spec 23006 1 23012
subst 22955 22957 22488 23003 23013
refl 22952
law 23015
subst 22954 22947 22488 23014 23016
+ 1 22949
= 22950 23018
refl 22948
law 23020
subst 23019 55 1 18125 23021
subst 22951 22952 22489 23017 23022
* 22485 1
+ 55 23004
= 23024 23025
spec 7387 22481 7388
spec 23026 1 23027
subst 22946 22948 22489 23023 23028
= 22364 64
subst 23030 21323 22482 22692 22367
subst 22943 22944 22489 23029 23031
refl 22940
law 23033
subst 22942 22116 22489 23032 23034
+ 1 22364
= 22370 23036
= 22361 1
= 22361 7778
= 22360 1
= 22360 70
refl 22357
law 23042
subst 23041 21323 22482 22692 23043
subst 23040 22515 22382 22549 23044
refl 22358
law 23046
subst 23039 22357 22382 23045 23047
subst 23038 22407 22375 22439 23048
+ 22358 22116
refl 23050
law 23051
subst 23037 22358 22375 23049 23052
subst 22371 22940 22708 23035 23053
subst 22371 22708 22378 22939 23054
subst 22371 22378 22351 22707 23055
subst 22363 22116 17 22369 23056
subst 22356 22358 244 22359 23057
mp 22352 22353 23058
intro 23059
mp 22349 3088 23060
intro 23061
gen 23062
mp 22344 3088 23063
intro 23064
dne 23065
mp 22341 3088 23066
intro 23067
gen 23068
mp 527 22336 23069
intro 23070
dne 23071
mp 977 22330 23072
intro 23073
intro 23074
intro 23075
gen 23076
gen 23077
gen 23078
gen 23079
gen 23080
mp 987 22323 23081
intro 23082
+ 6267 17
* 768 23084
+ 112 23085
= 23086 1
* 1 4166
* 112 112
* 17 23089
* 1 23090
+ 5 7746
+ 23091 23092
+ 23088 23093
+ 16974 23094
+ 64 23095
* 5 23084
+ 23097 112
* 23098 345
+ 23099 17
= 1 23100
= 23100 1
+ 23091 7746
+ 23088 23103
+ 16974 23104
+ 64 23105
+ 23106 5
* 5 5224
* 127 127
* 112 23109
* 5 23110
+ 112 5224
+ 23111 23112
+ 23108 23113
+ 6583 23114
+ 4156 23115
+ 23116 17
= 23117 1
+ 23105 5
+ 64 23119
+ 23115 17
+ 4156 23121
= 23122 4157
= 23121 1
+ 23104 5
+ 16974 23125
+ 23114 17
+ 6583 23127
= 23128 17041
= 23127 1
+ 23103 5
+ 23088 23131
+ 23113 17
+ 23108 23133
+ 23108 1
= 23134 23135
= 23133 1
+ 7746 5
+ 23091 23138
+ 23112 17
+ 23111 23140
+ 23111 1
= 23141 23142
= 23140 1
+ 5 4166
+ 17 23145
+ 112 25
+ 17 113
= 23147 23148
spec 7831 5 7832
spec 23149 4166 23150
+ 17 17688
+ 5224 17
+ 112 23153
= 23154 113
= 5225 7763
spec 15 4166 3088
spec 23156 5 23157
refl 23152
law 23159
subst 23155 17688 23145 23158 23160
+ 23112 1
+ 112 5225
= 23162 23163
spec 16548 4166 16549
spec 23164 5 23165
subst 23144 23152 23146 23161 23166
subst 23144 23146 23092 23151 23167
refl 23139
law 23169
subst 23143 23138 23092 23168 23170
+ 23113 1
+ 23111 23162
= 23172 23173
* 242 242
* 127 23175
* 17 23176
+ 23177 5
+ 23178 1
+ 23177 8
= 23179 23180
all 23181
spec 23 23091 3088
spec 23182 7746 23183
spec 23174 5 23184
subst 23137 23139 23093 23171 23185
refl 23132
law 23187
subst 23136 23131 23093 23186 23188
+ 23114 1
+ 23108 23172
= 23190 23191
* 17 16984
+ 23193 5
+ 23194 1
+ 23193 8
= 23195 23196
all 23197
spec 23 23088 3088
spec 23198 23103 23199
spec 23192 5 23200
subst 23130 23132 23094 23189 23201
refl 23126
law 23203
subst 23129 23125 23094 23202 23204
+ 23115 1
+ 6583 23190
= 23206 23207
spec 17414 23104 17415
spec 23208 5 23209
subst 23124 23126 23095 23205 23210
refl 23120
law 23212
subst 23123 23119 23095 23211 23213
+ 23116 1
+ 4156 23206
= 23215 23216
spec 18580 23105 18581
spec 23217 5 23218
subst 23118 23120 23096 23214 23219
= 23100 42
= 23099 1
+ 23088 17
+ 64 23223
* 23224 7754
+ 23108 112
+ 4156 23226
* 23227 7756
= 23228 1
+ 64 16974
+ 23230 23104
+ 4156 6583
+ 23232 1
+ 4156 17041
= 23233 23234
spec 18580 16974 18581
spec 23235 23104 23236
* 64 7754
* 23223 7754
+ 23238 23239
* 4156 7756
* 23226 7756
+ 23241 23242
= 23243 1
+ 23230 23239
+ 23232 23242
= 23246 23233
= 23242 1
+ 23088 23091
+ 23249 7746
+ 23108 23111
+ 23251 1
+ 23108 23142
= 23252 23253
spec 23198 23091 23199
spec 23254 7746 23255
* 23088 7754
+ 23257 7755
* 23108 7756
+ 23259 7757
= 23260 1
+ 23249 7755
+ 23251 7757
= 23263 23252
refl 23262
law 23265
subst 23264 7755 7746 7774 23266
= 23260 8388
= 23259 1
* 23088 51
* 23088 112
+ 23270 23271
* 23108 51
* 23108 127
+ 23273 23274
= 23275 1
+ 23088 23271
+ 23108 23274
= 23278 23135
= 23274 1
* 4166 112
* 1 23281
* 5224 127
* 5 23283
= 23284 59
* 112 7269
= 9006 23286
spec 6614 112 6615
spec 23287 112 23288
refl 23282
law 23290
subst 23285 23281 23090 23289 23291
* 23108 1
* 5 9006
= 23293 23294
spec 85 4166 7240
spec 23295 112 23296
subst 23280 23282 23091 23292 23297
refl 23277
law 23299
subst 23279 23271 23091 23298 23300
+ 1 23274
= 23275 23302
spec 53 23088 3088
refl 23272
law 23305
subst 23303 23270 23088 23304 23306
subst 23276 23277 23249 23301 23307
* 23108 602
+ 23273 23293
= 23309 23310
* 23193 8
* 23193 5
* 23193 1
+ 23313 23314
= 23312 23315
all 23316
spec 74 23088 3088
spec 23317 51 23318
spec 23311 112 23319
subst 23269 23272 23249 23308 23320
refl 23258
law 23322
subst 23268 23257 23249 23321 23323
subst 23261 23262 23250 23267 23324
* 23226 1
+ 23293 814
= 23326 23327
* 23194 1
+ 23314 59
= 23329 23330
all 23331
spec 80 23088 3088
spec 23332 17 23333
spec 23328 7754 23334
subst 23248 23258 23250 23325 23335
subst 23248 23250 23104 23256 23336
refl 23245
law 23338
subst 23247 23239 23104 23337 23339
+ 1 23242
= 23243 23341
= 23241 1
* 64 51
+ 23344 17636
* 4156 51
+ 23346 6586
= 23347 1
+ 64 17636
+ 4156 6586
= 23350 4157
refl 23349
law 23352
subst 23351 17636 16974 17680 23353
+ 1 6586
= 23347 23355
spec 53 64 3088
refl 23345
law 23358
subst 23356 23344 64 23357 23359
subst 23348 23349 23230 23354 23360
* 4156 602
+ 23346 17676
= 23362 23363
spec 18541 51 18542
spec 23364 112 23365
subst 23343 23345 23230 23361 23366
refl 23240
law 23368
subst 23342 23238 23230 23367 23369
subst 23244 23245 23231 23340 23370
* 23227 1
+ 17676 23326
= 23372 23373
spec 17692 23223 17693
spec 23374 7754 23375
subst 23229 23240 23231 23371 23376
subst 23229 23231 23106 23237 23377
* 23224 231
* 23227 345
= 23380 23372
refl 23379
law 23382
subst 23381 231 7754 7801 23383
= 23099 8036
= 23098 1
+ 64 23088
+ 23387 17
+ 4156 23108
+ 23389 1
+ 4156 23135
= 23390 23391
spec 18580 23088 18581
spec 23392 17 23393
= 23098 7816
= 23097 1
* 1 23145
* 5 25
+ 4156 59
= 23398 23399
spec 73 5 7294
spec 23400 4166 23401
= 23097 59
= 23084 1
= 23084 42
refl 956
law 23406
subst 23405 870 4166 7849 23407
subst 23404 17688 23145 23158 23408
refl 959
law 23410
subst 23403 956 23145 23409 23411
subst 23396 23397 23387 23402 23412
refl 960
law 23414
subst 23395 959 23387 23413 23415
subst 23386 23388 23224 23394 23416
refl 961
law 23418
subst 23385 960 23224 23417 23419
subst 23222 23379 23225 23384 23420
subst 23222 23225 23106 23378 23421
refl 962
law 23423
subst 23221 961 23106 23422 23424
subst 23102 23107 23096 23220 23425
subst 23101 962 23096 23426 23424
+ 23091 23145
+ 23088 23428
+ 16974 23429
+ 64 23430
+ 17 23431
+ 17 5224
+ 23111 23433
+ 23108 23434
+ 6583 23435
+ 4156 23436
+ 112 23437
= 23438 1
+ 17 23430
+ 64 23440
+ 112 23436
+ 4156 23442
= 23443 4157
= 23442 1
+ 17 23429
+ 16974 23446
+ 112 23435
+ 6583 23448
= 23449 17041
= 23448 1
+ 17 23428
+ 23088 23452
+ 112 23434
+ 23108 23454
= 23455 23135
= 23454 1
+ 23091 23146
+ 112 23433
+ 23111 23459
= 23460 23142
refl 23458
law 23462
subst 23461 23146 23092 23151 23463
+ 112 23142
+ 23111 113
= 23465 23466
spec 7831 23091 7832
spec 23467 23145 23468
subst 23457 23458 23093 23464 23469
refl 23453
law 23471
subst 23456 23452 23093 23470 23472
+ 112 23135
+ 23108 113
= 23474 23475
spec 7831 23088 7832
spec 23476 23428 23477
subst 23451 23453 23094 23473 23478
refl 23447
law 23480
subst 23450 23446 23094 23479 23481
+ 112 17041
+ 6583 113
= 23483 23484
spec 7831 16974 7832
spec 23485 23429 23486
subst 23445 23447 23095 23482 23487
refl 23441
law 23489
subst 23444 23440 23095 23488 23490
+ 112 4157
+ 4156 113
= 23492 23493
spec 7831 64 7832
spec 23494 23430 23495
subst 23439 23441 23096 23491 23496
= 23086 113
= 23085 1
+ 1 733
+ 51 23500
* 23501 23145
+ 5 6280
+ 51 23503
* 23504 23433
= 23505 1
+ 16974 23249
+ 64 23507
+ 23145 23508
+ 6583 23251
+ 4156 23510
+ 23433 23511
= 23512 1
+ 23091 4166
+ 23088 23514
+ 16974 23515
+ 64 23516
+ 5 23517
+ 23111 5224
+ 23108 23519
+ 6583 23520
+ 4156 23521
+ 17 23522
= 23523 1
+ 5 23516
+ 64 23525
+ 17 23521
+ 4156 23527
= 23528 4157
= 23527 1
+ 5 23515
+ 16974 23531
+ 17 23520
+ 6583 23533
= 23534 17041
= 23533 1
+ 5 23514
+ 23088 23537
+ 17 23519
+ 23108 23539
= 23540 23135
+ 17 23142
+ 23111 25
= 23542 23543
spec 22739 23091 22740
spec 23544 4166 23545
refl 23538
law 23547
subst 23541 23537 23428 23546 23548
+ 17 23135
+ 23108 25
= 23550 23551
spec 22739 23088 22740
spec 23552 23514 23553
subst 23536 23538 23429 23549 23554
refl 23532
law 23556
subst 23535 23531 23429 23555 23557
+ 17 17041
+ 6583 25
= 23559 23560
spec 22739 16974 22740
spec 23561 23515 23562
subst 23530 23532 23430 23558 23563
refl 23526
law 23565
subst 23529 23525 23430 23564 23566
+ 17 4157
+ 4156 25
= 23568 23569
spec 22739 64 22740
spec 23570 23516 23571
subst 23524 23526 23431 23567 23572
+ 4166 23508
+ 5 23574
+ 5224 23511
+ 17 23576
= 23577 25
= 23576 1
+ 4166 23507
+ 64 23580
+ 5224 23510
+ 4156 23582
= 23583 4157
= 23582 1
+ 4166 23249
+ 16974 23586
+ 5224 23251
+ 6583 23588
= 23589 17041
= 23588 1
+ 4166 23091
+ 23088 23592
+ 5224 23111
+ 23108 23594
= 23595 23135
spec 23156 23091 23157
refl 23593
law 23598
subst 23596 23592 23514 23597 23599
+ 5224 23135
+ 23108 5225
= 23601 23602
+ 16984 8
+ 16984 1
+ 5 23605
= 23604 23606
all 23607
spec 34 4166 3088
spec 23608 23088 23609
spec 23603 23091 23610
subst 23591 23593 23515 23600 23611
refl 23587
law 23613
subst 23590 23586 23515 23612 23614
+ 5224 17041
+ 6583 5225
= 23616 23617
spec 23608 16974 23609
spec 23618 23249 23619
subst 23585 23587 23516 23615 23620
refl 23581
law 23622
subst 23584 23580 23516 23621 23623
+ 5224 4157
+ 4156 5225
= 23625 23626
spec 23608 64 23609
spec 23627 23507 23628
subst 23579 23581 23517 23624 23629
refl 23575
law 23631
subst 23578 23574 23517 23630 23632
+ 23433 1
+ 17 5225
= 23634 23635
spec 8373 4166 8374
spec 23636 23508 23637
subst 23513 23575 23518 23633 23638
subst 23513 23518 23431 23573 23639
* 51 23145
* 23500 23145
+ 23641 23642
* 51 23433
* 23503 23433
+ 23644 23645
= 23646 1
+ 23145 23642
+ 23433 23645
= 23649 23634
= 23645 1
+ 16974 23091
+ 23387 23652
+ 6583 23111
+ 23389 23654
= 23655 1
+ 23088 23652
+ 64 23657
+ 23108 23654
+ 4156 23659
= 23660 4157
+ 23108 17041
+ 6583 23135
= 23662 23663
+ 23193 1
+ 5 23665
= 23196 23666
all 23667
spec 34 23088 3088
spec 23668 16974 23669
spec 23664 23091 23670
refl 23658
law 23672
subst 23661 23657 23507 23671 23673
spec 23392 23652 23393
subst 23656 23658 23508 23674 23675
* 733 23145
+ 23397 23677
* 5 23433
* 6280 23433
+ 23679 23680
= 23681 1
+ 23387 23677
+ 23389 23680
= 23684 23390
= 23680 1
* 733 5
* 733 4166
+ 23687 23688
* 6280 5224
+ 6637 23690
= 23691 1
+ 16974 23688
+ 6583 23690
= 23694 17041
= 23690 1
* 112 4166
* 1 23697
* 127 5224
* 5 23699
= 23700 59
= 23699 1
* 870 112
* 6267 127
= 23704 5930
refl 23703
law 23706
subst 23705 870 4166 7849 23707
= 1 23704
* 6267 1
* 127 814
= 23710 23711
spec 17460 17 17461
spec 23712 112 23713
subst 23709 23703 23697 23714 23707
subst 23702 23703 23281 23708 23715
subst 23702 23281 23090 23289 23716
refl 23698
law 23718
subst 23701 23697 23090 23717 23719
* 6280 1
* 5 7269
= 23721 23722
spec 85 112 7240
spec 23723 4166 23724
subst 23696 23698 23091 23720 23725
refl 23693
law 23727
subst 23695 23688 23091 23726 23728
+ 1 23690
= 23691 23730
= 6637 1
* 1 148
= 6627 59
refl 23733
law 23735
subst 23734 148 2856 13478 23736
spec 23723 5 23724
subst 23732 23733 16974 23737 23738
refl 23689
law 23740
subst 23731 23687 16974 23739 23741
subst 23692 23693 23652 23729 23742
* 6280 25
+ 6637 23721
= 23744 23745
* 6285 8
* 6285 5
+ 23748 6638
= 23747 23749
all 23750
spec 74 733 3088
spec 23751 5 23752
spec 23746 4166 23753
subst 23686 23689 23652 23743 23754
refl 23683
law 23756
subst 23685 23677 23652 23755 23757
+ 1 23680
= 23681 23759
refl 23678
law 23761
subst 23760 23397 23387 23402 23762
subst 23682 23683 23653 23758 23763
* 23503 1
+ 59 23721
= 23765 23766
spec 79 733 7856
spec 23767 23145 23768
subst 23651 23678 23653 23764 23769
subst 23651 23653 23508 23676 23770
refl 23648
law 23772
subst 23650 23642 23508 23771 23773
+ 1 23645
= 23646 23775
= 23644 1
* 51 4166
+ 248 23778
* 51 5224
+ 7362 23780
= 23781 1
+ 5 23778
+ 17 23780
= 23784 25
spec 56 4166 3088
refl 23783
law 23787
subst 23785 23778 4166 23786 23788
+ 1 23780
= 23781 23790
refl 23779
law 23792
subst 23791 248 5 13626 23793
subst 23782 23783 23145 23789 23794
* 51 25
+ 7362 55
= 23796 23797
spec 17615 5 17616
spec 23798 4166 23799
subst 23777 23779 23145 23795 23800
refl 23643
law 23802
subst 23776 23641 23145 23801 23803
subst 23647 23648 23509 23774 23804
* 23504 1
+ 55 23765
= 23806 23807
spec 7387 23500 7388
spec 23808 23145 23809
subst 23506 23643 23509 23805 23810
subst 23506 23509 23431 23640 23811
* 23501 956
* 23504 23084
= 23814 23806
refl 23813
law 23816
subst 23815 956 23145 23409 23817
* 1 23084
= 23085 23819
= 768 1
+ 23500 51
+ 23503 51
= 23823 1
+ 51 733
+ 1 23825
spec 7885 733 7887
+ 733 51
+ 1 23828
+ 6280 51
+ 5 23830
= 23831 8
+ 6280 1
+ 1 6280
= 23833 23834
spec 15 733 3088
spec 23835 51 23836
refl 23829
law 23838
subst 23832 23828 23825 23837 23839
+ 23503 1
+ 5 23833
= 23841 23842
spec 22 733 7897
spec 23843 51 23844
subst 23824 23829 23826 23840 23845
subst 23824 23826 23501 23827 23846
s 23500
= 1 23823
+ 23500 0
s 23850
+ 23503 0
s 23852
= 23853 193
add0 23500
law 23855
refl 23851
law 23857
subst 23854 23850 23500 23856 23858
addS 23500 0
law 23860
subst 23824 23851 23848 23859 23861
refl 23822
law 23863
subst 23849 23822 23848 23862 23864
= 768 193
= 457 1
* 7754 1
* 7756 5
= 23869 1
+ 55 814
+ 248 6610
= 23872 1
+ 1 814
+ 5 6610
= 23875 8
spec 7847 1 7848
refl 23874
law 23878
subst 23876 814 733 23877 23879
+ 1 6610
= 23872 23881
refl 23871
law 23883
subst 23882 55 1 18125 23884
subst 23873 23874 23500 23880 23885
spec 13633 1 13634
subst 23870 23871 23500 23886 23887
= 457 64
refl 476
law 23890
subst 23889 231 7754 7801 23891
subst 23867 23868 23500 23888 23892
refl 955
law 23894
subst 23866 476 23500 23893 23895
subst 23821 23848 23822 23865 23896
subst 23821 23822 23501 23847 23897
refl 957
law 23899
subst 23820 955 23501 23898 23900
subst 23499 23813 23502 23818 23901
subst 23499 23502 23431 23812 23902
refl 958
law 23904
subst 23498 957 23431 23903 23905
subst 23087 23432 23096 23497 23906
subst 23087 23096 962 23427 23907
gen 23908
gen 23909
gen 23910
gen 23911
mp 967 23083 23912
intro 23913
imp 936 21911
all 23915
imp 23916 89
all 23917
imp 23918 89
imp 204 23919
all 23920
spec 23920 1 3088
spec 92 1 3088
mp 92 23922 23923
intro 23924
imp 488 21911
all 23926
imp 23927 89
all 23928
imp 23929 89
imp 449 23930
imp 23920 23931
all 23932
imp 1439 945
all 23934
imp 23935 89
all 23936
imp 23937 89
imp 97 23938
ind 23920
* 6 112
s 23941
* 23942 1
* 269 0
s 23944
= 23943 23945
imp 23946 89
all 23947
imp 23948 89
imp 1439 23949
all 23950
spec 23936 0 3088
spec 181 1 3088
imp 97 186
imp 554 23954
all 20177
spec 125 193 3088
spec 23956 0 23957
spec 23955 1 23958
mp 1439 23959 3088
mp 97 23960 13185
mp 180 23953 23961
intro 23962
dne 23963
intro 23964
gen 23965
mp 23951 23952 23966
intro 23967
intro 23968
mp 23939 23940 23969
spec 21850 5 21851
mp 102 23971 21853
mp 449 23972 3088
mp 204 3088 23973
* 21354 17
s 23975
= 21921 23976
imp 23977 89
all 23978
imp 23979 89
imp 15024 23980
all 23981
imp 23982 89
all 23983
imp 23984 89
* 897 5
= 23986 22117
imp 23987 89
all 23988
imp 23989 89
imp 23990 89
all 23991
* 1011 5
= 23993 22129
imp 23994 89
all 23995
imp 23996 89
imp 23997 89
all 23998
imp 23999 89
imp 3151 24000
imp 14824 24001
imp 21352 24002
imp 12917 24003
imp 3555 21402
imp 752 24005
all 24006
* 1088 5
s 22155
= 24008 24009
imp 24010 89
all 24011
imp 24012 89
imp 24013 89
all 24014
imp 24015 89
imp 449 24016
imp 13704 24017
imp 24007 24018
imp 21398 24019
all 24020
= 602 635
imp 24022 89
all 24023
imp 24024 89
= 59 347
imp 24026 89
all 24027
imp 24028 89
imp 885 24029
imp 752 24030
all 24031
* 1120 5
* 20692 1
s 24034
= 24033 24035
imp 24036 89
all 24037
imp 24038 89
imp 24039 89
all 24040
imp 24041 89
imp 449 24042
imp 241 24043
imp 24032 24044
imp 24025 24045
all 24046
all 24047
spec 913 112 3088
spec 24048 17 24049
spec 24021 17 24050
spec 24004 5 24051
mp 881 24052 3088
mp 892 24053 3088
mp 12547 24054 12599
mp 1141 24055 3088
= 7 306
imp 24057 89
all 24058
imp 24059 89
* 22259 17
s 24061
= 22291 24062
imp 24063 89
all 24064
imp 24065 89
imp 24060 24066
all 24067
imp 24068 89
all 24069
imp 24070 89
= 7 383
imp 24072 89
all 24073
imp 24074 89
* 21603 1
* 21634 17
s 24077
= 24076 24078
imp 24079 89
all 24080
imp 24081 89
imp 24075 24082
all 24083
imp 24084 89
all 24085
imp 24086 89
* 127 24062
+ 24088 17
* 22259 24089
s 24090
= 22291 24091
imp 24092 89
all 24093
imp 24094 89
imp 24060 24095
all 24096
* 17 22117
+ 24098 1
spec 24085 24099 3088
* 1120 1
= 24101 5
imp 24102 89
all 24103
imp 24104 89
s 22364
* 21975 24106
* 112 24106
+ 24108 5
* 21354 24109
s 24110
= 1 24091
* 22259 1
s 24113
* 127 24114
+ 24115 1
* 22259 24116
s 24117
* 22261 24114
= 24118 24119
* 21634 1
s 24121
* 5 24122
+ 24123 1
* 21634 24124
s 24125
* 21634 5
s 24127
* 24128 24122
= 24126 24129
all 24130
spec 924 21354 3088
spec 24131 112 24132
spec 24120 5 24133
refl 24111
law 24135
subst 24112 24111 24107 24134 24136
imp 5421 89
* 22261 24062
= 22291 24139
imp 24140 89
all 24141
imp 24142 89
* 21634 242
s 24144
= 24101 24145
imp 24146 89
all 24147
imp 24148 89
* 24145 5
= 24101 24150
imp 24151 89
all 24152
imp 24153 89
imp 24149 24154
= 22211 17
imp 24156 89
all 24157
imp 24158 89
= 22211 69
imp 24160 89
all 24161
imp 24162 89
imp 24159 24163
all 24164
* 193 244
s 24166
spec 825 24167 3088
spec 24165 21975 24168
spec 24155 24106 24169
= 7 242
imp 24171 89
all 24172
imp 24173 89
= 24076 24145
imp 24175 89
all 24176
imp 24177 89
imp 22288 24178
spec 24179 1 3088
spec 210 1 3088
spec 209 127 24181
spec 828 1 3088
spec 827 127 24183
mp 24060 24184 3088
mp 8575 24182 24185
mp 24138 24186 3088
mp 24174 24180 24187
mp 22295 24170 24188
mp 24143 3088 24189
intro 24190
* 21634 112
s 24192
* 24145 24193
= 24076 24194
imp 24195 89
all 24196
imp 24197 89
subst 3995 1 127 3088 4015
* 383 347
s 24200
* 24201 1
= 24202 5
imp 24203 89
all 24204
imp 24205 89
* 24106 21975
= 1 24139
* 22261 1
* 1 22261
= 24209 24210
spec 66 21975 3088
spec 24211 24106 24212
refl 24107
law 24214
subst 24208 24107 24207 24213 24215
* 20662 1
= 24217 24062
imp 24218 89
all 24219
imp 24220 89
= 24202 24193
imp 24222 89
all 24223
imp 24224 89
* 24193 5
= 24202 24226
imp 24227 89
all 24228
imp 24229 89
imp 24225 24230
* 1245 308
s 24232
* 24233 1
= 24234 17
imp 24235 89
all 24236
imp 24237 89
= 24234 69
imp 24239 89
all 24240
imp 24241 89
imp 24238 24242
all 24243
spec 825 20633 3088
spec 24244 24106 24245
spec 24231 21975 24246
* 20633 17
= 24248 24106
spec 24219 17 3088
mp 24249 24250 3088
intro 24251
mp 24221 24247 24252
subst 24206 24207 24107 24216 24253
subst 24198 127 1 24199 24254
mp 24143 3088 24255
intro 24256
mp 24138 24191 24257
intro 24258
dne 24259
subst 24105 24107 24111 24137 24260
intro 24261
gen 24262
mp 24097 24100 24263
intro 24264
mp 24087 3088 24265
intro 24266
gen 24267
mp 23989 3088 24268
intro 24269
dne 24270
mp 24071 3088 24271
intro 24272
gen 24273
mp 23992 24056 24274
intro 24275
dne 24276
mp 23985 3088 24277
intro 24278
gen 24279
mp 23918 23974 24280
intro 24281
dne 24282
intro 24283
intro 24284
gen 24285
mp 23933 23970 24286
mp 23921 23925 24287
intro 24288
intro 24289
gen 24290
gen 24291
mp 954 23914 24292
intro 24293
* 17 13436
+ 24295 5
* 112 24296
s 24297
= 24298 1
* 17 17
* 5 24300
* 1 24301
+ 7217 4156
+ 24302 24303
+ 51 24304
s 870
* 24306 13436
= 1 24307
= 24307 1
+ 51 4156
+ 51 7217
* 24310 24311
+ 51 4166
* 24313 13470
= 24314 1
+ 24302 4156
+ 24311 24316
* 5 23090
+ 24318 4166
+ 13470 24319
= 24320 1
+ 7217 24316
+ 51 24322
+ 2856 24319
+ 51 24324
= 24325 602
+ 24318 1
+ 2856 24327
+ 24318 7233
= 24328 24329
+ 6582 8
+ 5 8368
= 24331 24332
all 24333
spec 34 7217 3088
spec 24334 24302 24335
spec 24330 4156 24336
refl 24323
law 24338
subst 24326 24322 24304 24337 24339
+ 13470 1
+ 51 7233
= 24341 24342
spec 9951 7217 9952
spec 24343 24316 24344
subst 24321 24323 24305 24340 24345
* 51 24311
* 4156 24311
+ 24347 24348
* 51 13470
* 4166 13470
+ 24350 24351
= 24352 1
+ 24311 24348
+ 13470 24351
= 24355 24341
= 24351 1
+ 4156 24302
+ 1 4166
= 4171 24359
spec 15 4156 3088
spec 24360 24302 24361
* 4156 7217
+ 23346 24363
* 4166 51
* 4166 2856
+ 24365 24366
= 24367 1
+ 4156 24363
+ 4166 24366
= 24370 4171
= 24366 1
* 1 24300
* 5 24373
* 5 23089
* 17 24375
= 24376 1
* 64 24300
spec 17678 24300 17679
* 59 24300
* 69 23089
* 1 23089
= 24381 24382
refl 24380
law 24384
subst 24383 59 64 12942 24385
= 1 24381
spec 84 24300 17716
subst 24387 24380 24374 24388 24385
subst 24377 24380 24378 24386 24389
subst 24377 24378 24302 24379 24390
* 17 7217
* 5 24392
* 112 2856
* 17 24394
= 24395 70
= 24394 1
* 7217 17
spec 7239 17 7241
* 70 17
* 148 112
= 24401 733
refl 24400
law 24403
subst 24402 70 7217 7246 24404
= 1 24401
spec 6592 17 7251
subst 24406 24400 24392 24407 24404
subst 24397 24400 24398 24405 24408
subst 24397 24398 24373 24399 24409
refl 24393
law 24411
subst 24396 24392 24373 24410 24412
spec 6589 7217 6595
subst 24372 24393 24374 24413 24414
subst 24372 24374 24302 24391 24415
refl 24369
law 24417
subst 24371 24363 24302 24416 24418
+ 1 24366
= 24367 24420
spec 53 4156 3088
refl 24364
law 24423
subst 24421 23346 4156 24422 24424
subst 24368 24369 24358 24419 24425
* 4166 602
+ 24365 6587
= 24427 24428
* 5224 8
* 5224 5
+ 24431 9006
= 24430 24432
all 24433
spec 74 4156 3088
spec 24434 51 24435
spec 24429 7217 24436
subst 24357 24364 24358 24426 24437
subst 24357 24358 24316 24362 24438
refl 24354
law 24440
subst 24356 24348 24316 24439 24441
+ 1 24351
= 24352 24443
= 24350 1
* 51 7217
+ 12092 24446
* 51 2856
+ 12092 24448
= 24449 1
+ 51 24446
+ 51 24448
= 24452 602
spec 56 7217 3088
refl 24451
law 24455
subst 24453 24446 7217 24454 24456
+ 1 24448
= 24449 24458
refl 24447
law 24460
subst 24459 12092 51 12174 24461
subst 24450 24451 24311 24457 24462
* 51 602
+ 12092 55
= 24464 24465
spec 17615 51 17616
spec 24466 7217 24467
subst 24445 24447 24311 24463 24468
refl 24349
law 24470
subst 24444 24347 24311 24469 24471
subst 24353 24354 24317 24442 24472
* 24313 1
+ 55 6587
= 24474 24475
spec 7387 4156 7388
spec 24476 24311 24477
subst 24315 24349 24317 24473 24478
subst 24315 24317 24305 24346 24479
* 24310 915
* 24313 13436
= 24482 24474
= 13436 1
+ 7217 51
+ 1 2856
= 7233 24486
spec 15 7217 3088
spec 24487 51 24488
s 7217
= 1 13473
= 13473 1
+ 7217 0
s 24493
= 13488 193
add0 7217
law 24496
refl 24494
law 24498
subst 24495 24493 7217 24497 24499
addS 7217 0
law 24501
subst 24492 24494 24490 24500 24502
refl 24485
law 24504
subst 24491 24485 24490 24503 24505
= 13436 193
refl 915
law 24508
subst 24507 70 7217 7246 24509
subst 24484 24490 24485 24506 24510
subst 24484 24485 24311 24489 24511
refl 24481
law 24513
subst 24483 915 24311 24512 24514
* 1 13436
= 24307 24516
= 24306 1
+ 4156 51
spec 24360 51 24361
s 4156
+ 4166 51
= 1 24522
= 24522 1
+ 4156 0
s 24525
+ 4166 0
s 24527
= 24528 193
add0 4156
law 24530
refl 24526
law 24532
subst 24529 24525 4156 24531 24533
addS 4156 0
law 24535
subst 24524 24526 24521 24534 24536
refl 24519
law 24538
subst 24523 24519 24521 24537 24539
= 24306 193
refl 920
law 24542
subst 24541 69 4156 6602 24543
subst 24518 24521 24519 24540 24544
subst 24518 24519 24310 24520 24545
refl 921
law 24547
subst 24517 920 24310 24546 24548
subst 24309 24481 24312 24515 24549
subst 24309 24312 24305 24480 24550
subst 24308 921 24305 24551 24548
+ 24304 51
+ 2856 4166
+ 24318 24554
+ 24555 51
= 24556 1
+ 51 24303
+ 24302 24558
+ 24318 602
+ 51 24327
= 24560 24561
* 17 23110
+ 24563 8
+ 24563 1
+ 5 24565
= 24564 24566
all 24567
spec 34 24302 3088
spec 24568 51 24569
spec 24562 24303 24570
+ 24303 51
+ 24302 24572
+ 24554 51
+ 24318 24574
= 24575 24327
= 24574 1
+ 7217 24310
+ 2856 602
= 24579 24342
spec 24334 51 24335
spec 24580 4156 24581
+ 7217 24519
+ 2856 24522
= 24584 7233
refl 24583
law 24586
subst 24585 24519 24310 24520 24587
+ 24554 1
+ 2856 4171
= 24589 24590
+ 6582 5
+ 24592 1
= 24593 24331
all 24594
spec 23 7217 3088
spec 24595 4156 24596
spec 24591 51 24597
subst 24577 24583 24578 24588 24598
subst 24577 24578 24558 24582 24599
refl 24573
law 24601
subst 24576 24572 24558 24600 24602
+ 24555 1
+ 24318 24589
= 24604 24605
+ 24563 5
+ 24607 1
= 24608 24564
all 24609
spec 23 24302 3088
spec 24610 24303 24611
spec 24606 51 24612
subst 24557 24573 24559 24603 24613
subst 24557 24559 24305 24571 24614
s 24304
= 1 24556
+ 24304 0
s 24618
+ 24555 0
s 24620
= 24621 193
add0 24304
law 24623
refl 24619
law 24625
subst 24622 24618 24304 24624 24626
addS 24304 0
law 24628
subst 24557 24619 24616 24627 24629
refl 24553
law 24631
subst 24617 24553 24616 24630 24632
= 24298 193
= 24297 1
* 1 4156
+ 24636 5
+ 1 24637
* 17 24638
* 5 4166
+ 24640 17
+ 5 24641
* 112 24642
= 24643 1
* 17 24637
+ 70 24645
* 112 24641
+ 148 24647
= 24648 1
+ 7217 24645
+ 2856 24647
= 24651 7233
= 24647 1
* 17 24636
+ 24654 69
* 112 24640
+ 24656 870
= 24657 1
+ 24302 69
+ 24318 870
= 24660 24327
refl 24659
law 24662
subst 24661 69 4156 6602 24663
+ 1 870
= 24657 24665
= 24656 1
* 17 4156
* 1 24668
* 5 23697
= 24670 59
= 23697 1
* 4156 17
spec 6589 17 6595
* 69 17
= 23703 733
refl 24675
law 24677
subst 24676 69 4156 6602 24678
= 1 23703
spec 6609 17 6616
subst 24680 24675 24668 24681 24678
subst 24672 24675 24673 24679 24682
subst 24672 24673 24301 24674 24683
refl 24669
law 24685
subst 24671 24668 24301 24684 24686
* 7217 4156
spec 7239 4156 7241
* 70 4156
* 148 4166
= 24691 23088
refl 24690
law 24693
subst 24692 70 7217 7246 24694
= 1 24691
spec 6592 4156 7251
subst 24696 24690 24654 24697 24694
subst 24667 24690 24688 24695 24698
subst 24667 24688 24669 24689 24699
subst 24667 24669 24302 24687 24700
refl 24655
law 24702
subst 24666 24654 24302 24701 24703
subst 24658 24659 24316 24664 24704
+ 24640 1
* 112 24706
+ 24656 814
= 24707 24708
spec 7272 24636 7273
spec 24709 5 24710
subst 24653 24655 24316 24705 24711
refl 24650
law 24713
subst 24652 24645 24316 24712 24714
+ 1 24647
= 24648 24716
refl 24646
law 24718
subst 24717 70 7217 7246 24719
subst 24649 24650 24322 24715 24720
spec 7267 24637 7274
subst 24644 24646 24322 24721 24722
subst 24644 24322 24304 24337 24723
= 24297 814
= 24296 1
+ 24637 1
+ 24641 5
= 24728 1
+ 24636 13
+ 24640 8
+ 5 24706
= 24731 24732
* 17 5224
+ 24734 8
+ 24734 1
+ 5 24736
= 24735 24737
all 24738
spec 34 24636 3088
spec 24739 1 24740
spec 24733 5 24741
+ 24636 8
+ 24640 18
= 24744 24706
refl 24743
law 24746
subst 24745 8 13 22697 24747
+ 24641 1
+ 24640 25
= 24749 24750
+ 24734 5
+ 24752 1
= 24753 24735
all 24754
spec 23 24636 3088
spec 24755 5 24756
spec 24751 1 24757
subst 24729 24743 24730 24748 24758
subst 24729 24730 24638 24742 24759
= 24296 13
= 24295 1
* 5 24311
* 17 13470
= 24764 1
+ 5 24636
spec 21884 24636 21885
* 5 7217
+ 7283 24768
* 17 2856
+ 7759 24770
= 24771 1
+ 5 24768
+ 17 24770
= 24774 25
= 24770 1
* 64 17
spec 17678 17 17679
* 59 17
* 69 112
= 24780 733
refl 24779
law 24782
subst 24781 59 64 12942 24783
= 1 24780
spec 84 17 17716
subst 24785 24779 24768 24786 24783
subst 24776 24779 24777 24784 24787
subst 24776 24777 24636 24778 24788
refl 24773
law 24790
subst 24775 24768 24636 24789 24791
+ 1 24770
= 24771 24793
refl 24769
law 24795
subst 24794 7283 5 8395 24796
subst 24772 24773 24766 24792 24797
spec 8401 7217 8404
subst 24765 24769 24766 24798 24799
subst 24765 24766 24637 24767 24800
= 24295 70
refl 916
law 24803
subst 24802 915 24311 24512 24804
subst 24762 24763 24637 24801 24805
refl 917
law 24807
subst 24761 916 24637 24806 24808
subst 24726 24727 24638 24760 24809
refl 918
law 24811
subst 24725 917 24638 24810 24812
subst 24635 24639 24304 24724 24813
refl 919
law 24815
subst 24634 918 24304 24814 24816
subst 24299 24616 24553 24633 24817
subst 24299 24553 24305 24615 24818
subst 24299 24305 921 24552 24819
gen 24820
gen 24821
gen 24822
mp 925 24294 24823
intro 24824
* 11500 5
* 20633 1
s 24827
= 24826 24828
imp 24829 89
all 24830
imp 24831 89
imp 24832 89
all 24833
imp 24834 89
= 58 242
imp 24836 89
all 24837
spec 21351 193 3088
spec 606 1 3088
mp 606 24839 24840
imp 1057 186
imp 21237 24842
spec 23956 17 23957
spec 24843 112 24844
+ 193 5
= 24846 17
spec 934 5 3088
+ 6 17
= 24849 1
+ 51 13
+ 168 5
= 1 24852
= 24852 1
+ 10952 5
= 24855 1
+ 51 18
= 24857 602
refl 7884
law 24859
subst 24858 8 13 22697 24860
+ 10952 1
+ 51 25
= 24862 24863
spec 9951 5 9952
spec 24864 1 24865
subst 24856 7884 24851 24861 24866
= 24852 13
= 168 1
+ 5 51
spec 21884 51 21885
= 1 10957
= 10957 1
s 11046
= 10962 193
refl 24874
law 24876
subst 24875 11046 5 15380 24877
addS 5 0
law 24879
subst 24873 24874 6 24878 24880
refl 24870
law 24882
subst 24872 24870 6 24881 24883
subst 24869 24870 7383 24871 24884
refl 7
law 24886
subst 24868 6 7383 24885 24887
subst 24854 9949 24851 24867 24888
subst 24853 7 24851 24889 24887
+ 602 5
spec 9951 1 9952
spec 9950 5 24892
= 24849 42
= 6 1
spec 14 51 6118
= 1 24870
= 24870 1
s 11038
= 24874 193
refl 24899
law 24901
subst 24900 11038 1 11053 24902
addS 1 0
law 24904
subst 24898 24899 193 24903 24905
refl 12200
law 24907
subst 24897 12200 193 24906 24908
subst 24895 12200 602 24896 24909
refl 24846
law 24911
subst 24894 193 602 24910 24912
subst 24850 24891 24851 24893 24913
subst 24850 24851 7 24890 24914
subst 24850 7 17 3088 24915
mp 24847 24848 24916
intro 24917
mp 936 24845 24918
mp 1894 24919 3088
mp 3151 24841 24920
* 21493 5
s 24217
= 24922 24923
imp 24924 89
all 24925
imp 24926 89
imp 24927 89
all 24928
imp 24929 89
* 11500 1
* 11499 11499
* 11499 24932
s 24933
= 24931 24934
imp 24935 89
all 24936
= 602 11499
imp 24938 89
all 24939
imp 24940 89
spec 868 893 3088
spec 15723 242 15724
mp 15713 24943 15726
mp 21398 24944 3088
mp 24941 24942 24945
* 306 347
s 24947
* 24948 5
s 24202
= 24949 24950
imp 24951 89
all 24952
imp 24953 89
imp 24954 89
all 24955
imp 24956 89
* 345 21492
* 7715 24958
+ 24959 5
* 21493 24960
= 24961 24923
imp 24962 89
all 24963
imp 24964 89
* 231 11499
* 2568 24966
+ 24967 1
spec 24955 24968 3088
* 11500 24968
* 20633 24967
s 24971
= 24970 24972
spec 24963 24967 3088
= 24961 1
* 11500 24967
+ 24976 24931
* 21493 24959
+ 24978 24922
= 24979 1
+ 24976 24934
* 21492 21492
* 21492 24982
s 24983
+ 24978 24984
= 24985 1
* 1010 24967
s 24987
+ 24976 24988
* 20571 24959
s 24990
+ 24978 24991
= 24992 1
+ 11500 1010
* 24994 24967
s 24995
+ 21493 20571
* 24997 24959
s 24998
* 1 24959
s 25000
= 24999 25001
= 1 20662
= 20662 1
+ 231 168
* 25005 244
s 25006
+ 345 231
* 25008 635
s 25009
= 25010 1
+ 11499 1010
s 25012
= 1 24997
+ 21493 1
+ 21492 1
s 25016
= 25015 25017
spec 11 11499 3088
spec 25018 1010 25019
refl 24994
law 25021
subst 25014 24994 25013 25020 25022
= 25010 193
* 25008 1
+ 460 476
= 25025 25026
+ 306 5
* 25028 1
+ 15854 59
= 25029 25030
all 25031
spec 80 231 3088
spec 25032 168 25033
spec 25027 244 25034
refl 25007
law 25036
subst 25024 25006 25012 25035 25037
subst 25011 25013 24994 25023 25038
s 5426
= 20662 25040
s 1617
= 1 25008
addS 231 17
law 25044
refl 25005
law 25046
subst 25043 25005 25042 25045 25047
= 306 193
+ 345 112
= 1 25050
refl 1617
law 25052
subst 25051 1617 127 3088 25053
refl 345
law 25055
subst 25049 127 1617 25054 25056
subst 22667 25042 25005 25048 25057
refl 20633
law 25059
subst 25041 345 25005 25058 25060
subst 25004 25007 24994 25039 25061
subst 25003 20633 24994 25062 25060
refl 24996
law 25064
subst 25002 24994 20633 25063 25065
+ 24976 24987
s 25067
+ 24978 24990
s 25069
= 25070 193
= 1 24998
* 24997 1
* 21493 1
* 20571 1
+ 25074 25075
= 25073 25076
+ 24948 5
* 25078 1
* 24948 1
+ 25080 59
= 25079 25081
all 25082
spec 80 11500 3088
spec 25083 1010 25084
spec 25077 24967 25085
refl 24995
law 25087
subst 25072 24995 25067 25086 25088
refl 25068
law 25090
subst 25071 25067 24995 25089 25091
addS 24976 24987
law 25093
subst 24993 25068 24996 25092 25094
subst 24993 24996 24972 25066 25095
+ 24978 193
= 24985 25097
= 1 24990
= 24990 1
* 168 2568
* 244 24966
* 25101 25102
* 635 24958
* 1 25104
= 25105 24983
* 231 7715
= 1 25107
= 25107 1
* 231 283
* 345 20314
= 25111 460
refl 25110
law 25113
subst 25112 283 244 3088 25114
+ 24640 2856
+ 4156 25116
+ 5 25117
= 1 25111
= 25111 1
+ 5 4156
* 7754 25121
* 7756 7746
= 25123 1
+ 25121 25116
+ 7746 1
+ 17 4171
= 25126 25127
spec 8373 4156 8374
spec 25128 25116 25129
* 51 25121
* 112 25121
+ 25131 25132
* 51 7746
* 127 7746
+ 25134 25135
= 25136 1
+ 25121 25132
+ 7746 25135
= 25139 25126
= 25135 1
+ 2856 24640
spec 13474 24640 13475
* 112 4156
+ 148 25144
* 127 4166
+ 146 25146
= 25147 1
+ 2856 25144
+ 6582 25146
= 25150 8368
= 25146 1
* 5 870
* 17 6267
= 25154 70
refl 25153
law 25156
subst 25155 870 4166 7849 25157
* 2856 17
* 6582 1
* 17 7269
= 25160 25161
spec 6593 112 6594
spec 25162 17 25163
* 148 17
* 146 112
= 25166 733
refl 25165
law 25168
subst 25167 148 2856 13478 25169
= 1 25166
* 146 1
* 127 70
= 25172 25173
spec 17460 5 17461
spec 25174 17 25175
subst 25171 25165 25144 25176 25169
subst 25152 25165 25159 25170 25177
subst 25152 25159 25153 25164 25178
subst 25152 25153 24640 25158 25179
refl 25149
law 25181
subst 25151 25144 24640 25180 25182
+ 1 25146
= 25147 25184
refl 25145
law 25186
subst 25185 148 2856 13478 25187
subst 25148 25149 25142 25183 25188
* 127 25
+ 146 7269
= 25190 25191
* 242 8
+ 8760 6284
= 25193 25194
all 25195
spec 74 112 3088
spec 25196 5 25197
spec 25192 4156 25198
subst 25141 25145 25142 25189 25199
subst 25141 25142 25116 25143 25200
refl 25138
law 25202
subst 25140 25132 25116 25201 25203
+ 1 25135
= 25136 25205
= 25134 1
* 51 4156
+ 248 25208
+ 7362 23778
= 25210 1
+ 5 25208
+ 17 23778
= 25213 25
spec 56 4156 3088
refl 25212
law 25216
subst 25214 25208 4156 25215 25217
+ 1 23778
= 25210 25219
refl 25209
law 25221
subst 25220 248 5 13626 25222
subst 25211 25212 25121 25218 25223
spec 23798 4156 23799
subst 25207 25209 25121 25224 25225
refl 25133
law 25227
subst 25206 25131 25121 25226 25228
subst 25137 25138 25125 25204 25229
spec 13633 25121 13634
subst 25124 25133 25125 25230 25231
subst 25124 25125 25118 25130 25232
* 7754 283
* 7756 20314
= 25235 13631
= 20314 1
* 10952 5
* 7754 17
= 25239 1
+ 248 69
+ 7362 870
= 25242 1
+ 5 69
+ 17 870
= 25245 25
refl 25244
law 25247
subst 25246 69 4156 6602 25248
= 25242 24665
refl 25241
law 25251
subst 25250 248 5 13626 25252
subst 25243 25244 25121 25249 25253
= 23868 23871
spec 7387 17 7388
spec 25255 5 25256
subst 25240 25241 25121 25254 25257
= 20314 7217
refl 283
law 25260
subst 25259 168 10952 10975 25261
subst 25237 25238 25121 25258 25262
refl 25234
law 25264
subst 25236 283 25121 25263 25265
* 1 20314
= 25111 25267
subst 25268 231 7754 7801 25114
subst 25120 25234 25122 25266 25269
subst 25120 25122 25118 25233 25270
subst 25119 25110 25118 25271 25114
* 10952 8364
* 7754 8366
= 25274 1
+ 4156 24640
+ 8364 25276
+ 4166 24734
+ 8366 25278
= 25279 1
+ 2856 25276
+ 5 25281
+ 6582 25278
+ 17 25283
= 25284 25
= 25283 1
+ 4156 25142
+ 6582 24734
+ 4166 25288
= 25289 4171
refl 25287
law 25291
subst 25290 25142 25116 25143 25292
+ 6582 4171
+ 4166 8368
= 25294 25295
+ 2500 8
+ 2500 1
+ 5 25298
= 25297 25299
all 25300
spec 34 2856 3088
spec 25301 4156 25302
spec 25296 24640 25303
subst 25286 25287 25117 25293 25304
refl 25282
law 25306
subst 25285 25281 25117 25305 25307
spec 8370 25276 8375
subst 25280 25282 25118 25308 25309
* 51 8364
* 17 8364
+ 25311 25312
* 51 8366
* 112 8366
+ 25314 25315
= 25316 1
+ 8364 25312
+ 8366 25315
= 25319 8367
= 25315 1
+ 69 24770
* 112 6582
+ 870 25323
= 25324 1
+ 4156 24770
+ 4166 25323
= 25327 4171
= 25323 1
* 4156 112
spec 6589 112 6595
* 870 127
= 25332 5930
refl 24780
law 25334
subst 25333 69 4156 6602 25335
= 1 25332
spec 6609 112 6616
subst 25337 24780 24770 25338 25335
subst 25329 24780 25330 25336 25339
subst 25329 25330 24640 25331 25340
refl 25326
law 25342
subst 25328 24770 24640 25341 25343
+ 1 25323
= 25324 25345
refl 25322
law 25347
subst 25346 69 4156 6602 25348
subst 25325 25326 25276 25344 25349
* 112 25
+ 870 814
= 25351 25352
spec 7272 5 7273
spec 25353 2856 25354
subst 25321 25322 25276 25350 25355
refl 25318
law 25357
subst 25320 25312 25276 25356 25358
+ 1 25315
= 25316 25360
= 25314 1
+ 248 24448
* 51 6582
+ 7362 25364
= 25365 1
+ 5 24448
+ 17 25364
= 25368 25
spec 56 2856 3088
refl 25367
law 25371
subst 25369 24448 2856 25370 25372
+ 1 25364
= 25365 25374
refl 25363
law 25376
subst 25375 248 5 13626 25377
subst 25366 25367 8364 25373 25378
spec 23798 2856 23799
subst 25362 25363 8364 25379 25380
refl 25313
law 25382
subst 25361 25311 8364 25381 25383
subst 25317 25318 25277 25359 25384
spec 25255 8364 25256
subst 25275 25313 25277 25385 25386
subst 25275 25277 25118 25310 25387
* 10952 2568
* 7754 7715
= 25390 23868
refl 25389
law 25392
subst 25391 2568 8364 13641 25393
* 1 7715
= 25107 25395
refl 25101
law 25397
subst 25396 168 10952 10975 25398
subst 25109 25389 25273 25394 25399
subst 25109 25273 25118 25388 25400
subst 25109 25118 25110 25272 25401
subst 25109 25110 11499 25115 25402
subst 25108 25101 11499 25403 25398
* 21492 1
= 25405 24983
= 1 25104
= 25104 1
* 244 231
* 25409 11499
* 635 345
* 25411 21492
* 1 21492
= 25412 25413
spec 5427 231 5428
refl 25410
law 25416
subst 25414 25409 11499 25415 25417
= 1 25412
* 25411 1
* 635 460
= 25420 25421
spec 10680 231 10681
spec 25422 11499 25423
subst 25419 25410 25102 25424 25417
subst 25408 25410 24932 25418 25425
refl 25102
law 25427
subst 25407 25102 24932 25426 25428
refl 24933
law 25430
subst 25406 24932 25102 25429 25431
subst 25106 11499 25101 25404 25432
* 7715 1
* 20571 25434
* 25107 5425
= 25435 25436
* 20617 59
* 457 8790
= 25438 25439
all 25440
* 16406 59
* 706 70
= 25442 25443
all 25444
all 25445
spec 876 168 3088
spec 25446 244 25447
spec 25441 2568 25448
spec 25437 24966 25449
subst 25100 25103 24933 25433 25450
refl 24987
law 25452
subst 25099 24987 24933 25451 25453
refl 24981
law 25455
subst 25098 24933 24987 25454 25456
subst 24986 24989 24972 25096 25457
+ 24978 1
= 24979 25459
refl 24977
law 25461
subst 25460 24931 24934 3088 25462
subst 24980 24981 24972 25458 25463
+ 24959 1
* 21493 25465
+ 24978 25074
= 25466 25467
* 24948 8
+ 24949 25080
= 25469 25470
all 25471
spec 74 11500 3088
spec 25472 24967 25473
spec 25468 1 25474
subst 24975 24977 24972 25464 25475
mp 24973 24974 25476
intro 25477
mp 24965 24969 25478
intro 25479
mp 24957 3088 25480
intro 25481
gen 25482
mp 24937 24946 25483
intro 25484
dne 25485
mp 24930 3088 25486
intro 25487
gen 25488
mp 24838 24921 25489
intro 25490
dne 25491
mp 24835 3088 25492
intro 25493
gen 25494
mp 448 3088 25495
intro 25496
dne 25497
intro 25498
intro 25499
intro 25500
intro 25501
gen 25502
gen 25503
gen 25504
gen 25505
mp 914 24825 25506
intro 25507
* 6267 69
= 25509 1
* 112 83
* 112 69
* 127 25512
= 25513 1
* 112 17677
* 146 148
= 1 25516
spec 25174 70 25175
refl 872
law 25519
subst 25517 872 25515 25518 25520
= 25513 7269
= 25512 1
* 17 148
= 1 25524
= 25524 1
= 25524 70
refl 17677
law 25528
subst 25527 70 7217 7246 25529
subst 25526 24768 24636 24789 25530
subst 25525 17677 24636 25531 25529
* 17 64
= 25144 1
* 1 69
= 25153 59
refl 25535
law 25537
subst 25536 69 4156 6602 25538
* 7217 5
spec 7239 5 7241
* 70 5
= 25165 7217
refl 25542
law 25544
subst 25543 70 7217 7246 25545
= 1 25165
spec 6592 5 7251
subst 25547 25542 25533 25548 25545
subst 25534 25542 25540 25546 25549
subst 25534 25540 25535 25541 25550
subst 25534 25535 24636 25539 25551
= 25512 814
refl 83
law 25554
subst 25553 59 64 12942 25555
subst 25523 25533 24636 25552 25556
subst 25523 24636 17677 25532 25557
refl 25511
law 25559
subst 25522 83 17677 25558 25560
subst 25514 25515 872 25521 25561
spec 23712 59 23713
subst 25510 25511 872 25562 25563
gen 25564
gen 25565
gen 25566
gen 25567
mp 877 25508 25568
intro 25569
spec 859 1 3088
mp 752 25571 3088
* 17 24300
s 25573
= 1565 25574
imp 25575 89
all 25576
imp 25577 89
s 59
* 6 25579
= 25580 863
spec 25576 25579 3088
s 64
* 193 25583
* 1 1
* 1 25585
s 25586
= 25584 25587
subst 3107 5 193 3088 3159
* 6 5
s 25590
* 11732 25591
= 25592 1
+ 25585 25586
+ 25585 25594
+ 25585 25595
+ 1 25596
+ 1 25597
+ 1 25598
+ 51 25599
+ 51 25600
* 193 193
* 193 25602
s 25603
* 6 6
* 6 25605
s 25606
= 1 25607
= 25607 1
+ 25600 51
+ 861 862
+ 861 25611
+ 861 25612
+ 5 25613
+ 5 25614
+ 5 25615
+ 51 25616
+ 25617 51
= 25618 1
+ 25599 51
+ 51 25620
+ 25616 51
+ 51 25622
= 25623 602
= 25622 1
+ 51 25598
+ 1 25626
spec 7885 25598 7887
+ 25598 51
+ 1 25629
+ 25615 51
+ 5 25631
= 25632 8
= 25631 1
+ 51 25597
+ 1 25635
spec 7885 25597 7887
+ 25597 51
+ 1 25638
+ 25614 51
+ 5 25640
= 25641 8
= 25640 1
+ 51 25596
+ 1 25644
spec 7885 25596 7887
+ 25596 51
+ 1 25647
+ 25613 51
+ 5 25649
= 25650 8
= 25649 1
+ 51 25595
+ 25585 25653
+ 861 602
+ 861 1
+ 51 25656
= 25655 25657
+ 24300 8
+ 24300 1
+ 5 25660
= 25659 25661
all 25662
spec 34 25585 3088
spec 25663 51 25664
spec 25658 25595 25665
+ 25595 51
+ 25585 25667
+ 25612 51
+ 861 25669
= 25670 25656
= 25669 1
+ 51 25594
+ 25585 25673
spec 25658 25594 25665
+ 25594 51
+ 25585 25676
+ 25611 51
+ 861 25678
= 25679 25656
= 25678 1
+ 51 25586
+ 25585 25682
spec 25658 25586 25665
+ 25586 51
+ 25585 25685
+ 862 51
+ 861 25687
= 25688 25656
+ 862 1
+ 1 862
= 25690 25691
spec 15 25586 3088
spec 25692 51 25693
refl 25686
law 25695
subst 25689 25685 25682 25694 25696
+ 25611 1
+ 861 25690
= 25698 25699
+ 24300 5
+ 25701 1
= 25702 25659
all 25703
spec 23 25585 3088
spec 25704 25586 25705
spec 25700 51 25706
subst 25681 25686 25683 25697 25707
subst 25681 25683 25673 25684 25708
refl 25677
law 25710
subst 25680 25676 25673 25709 25711
+ 25612 1
+ 861 25698
= 25713 25714
spec 25704 25594 25705
spec 25715 51 25716
subst 25672 25677 25674 25712 25717
subst 25672 25674 25653 25675 25718
refl 25668
law 25720
subst 25671 25667 25653 25719 25721
+ 25613 1
+ 861 25713
= 25723 25724
spec 25704 25595 25705
spec 25725 51 25726
subst 25652 25668 25654 25722 25727
subst 25652 25654 25644 25666 25728
refl 25648
law 25730
subst 25651 25647 25644 25729 25731
+ 25614 1
+ 5 25723
= 25733 25734
spec 22 25596 7897
spec 25735 51 25736
subst 25643 25648 25645 25732 25737
subst 25643 25645 25635 25646 25738
refl 25639
law 25740
subst 25642 25638 25635 25739 25741
+ 25615 1
+ 5 25733
= 25743 25744
spec 22 25597 7897
spec 25745 51 25746
subst 25634 25639 25636 25742 25747
subst 25634 25636 25626 25637 25748
refl 25630
law 25750
subst 25633 25629 25626 25749 25751
+ 25616 1
+ 5 25743
= 25753 25754
spec 22 25598 7897
spec 25755 51 25756
subst 25625 25630 25627 25752 25757
subst 25625 25627 25600 25628 25758
refl 25621
law 25760
subst 25624 25620 25600 25759 25761
+ 25617 1
+ 51 25753
= 25763 25764
spec 9951 25599 9952
spec 25765 51 25766
subst 25619 25621 25601 25762 25767
s 25600
= 1 25618
+ 25600 0
s 25771
+ 25617 0
s 25773
= 25774 193
add0 25600
law 25776
refl 25772
law 25778
subst 25775 25771 25600 25777 25779
addS 25600 0
law 25781
subst 25619 25772 25769 25780 25782
refl 25610
law 25784
subst 25770 25610 25769 25783 25785
= 25607 193
= 25606 1
+ 1 25585
+ 1 25789
+ 51 25790
* 602 25791
+ 5 861
+ 5 25793
+ 51 25794
* 7383 25795
= 25796 1
+ 1 25595
+ 25791 25798
+ 5 25612
+ 25795 25800
= 25801 1
+ 25790 25798
+ 51 25803
+ 25794 25800
+ 51 25805
= 25806 602
= 25805 1
+ 25789 25798
+ 1 25809
+ 25793 25800
+ 5 25811
= 25812 8
= 25811 1
+ 25585 25798
+ 1 25815
+ 861 25800
+ 5 25817
= 25818 8
+ 861 8
+ 5 25656
= 25820 25821
spec 25663 1 25664
spec 25822 25595 25823
refl 25816
law 25825
subst 25819 25815 25597 25824 25826
+ 25793 1
= 25828 25821
spec 22 25585 7897
spec 25829 25798 25830
subst 25814 25816 25598 25827 25831
refl 25810
law 25833
subst 25813 25809 25598 25832 25834
+ 25794 1
+ 5 25828
= 25836 25837
spec 22 25789 7897
spec 25838 25798 25839
subst 25808 25810 25599 25835 25840
refl 25804
law 25842
subst 25807 25803 25599 25841 25843
+ 25795 1
+ 51 25836
= 25845 25846
spec 9951 25790 9952
spec 25847 25798 25848
subst 25802 25804 25600 25844 25849
* 51 25791
* 1 25791
+ 25851 25852
* 51 25795
* 5 25795
+ 25854 25855
= 25856 1
+ 25791 25852
+ 25795 25855
= 25859 25845
= 25855 1
* 1 25790
+ 52 25862
* 5 25794
+ 7283 25864
= 25865 1
+ 1 25862
+ 5 25864
= 25868 8
= 25864 1
* 1 25789
+ 25585 25871
* 5 25793
+ 861 25873
= 25874 25656
* 5 8
+ 861 59
= 25876 25877
spec 73 1 7294
spec 25878 25585 25879
refl 25872
law 25881
subst 25875 25871 25594 25880 25882
spec 25878 25789 25879
subst 25870 25872 25595 25883 25884
refl 25867
law 25886
subst 25869 25862 25595 25885 25887
+ 1 25864
= 25865 25889
refl 25863
law 25891
subst 25890 52 1 7287 25892
subst 25866 25867 25798 25888 25893
spec 7293 25790 7295
subst 25861 25863 25798 25894 25895
refl 25858
law 25897
subst 25860 25852 25798 25896 25898
+ 1 25855
= 25856 25900
= 25854 1
* 51 25790
+ 12092 25903
* 51 25794
+ 12092 25905
= 25906 1
+ 51 25903
+ 51 25905
= 25909 602
= 25905 1
* 51 25789
+ 55 25912
* 51 25793
+ 248 25914
= 25915 1
+ 1 25912
+ 5 25914
= 25918 8
= 25914 1
* 51 25585
+ 55 25921
* 51 861
+ 248 25923
= 25924 1
+ 1 25921
+ 5 25923
= 25927 8
spec 56 25585 3088
refl 25926
law 25930
subst 25928 25921 25585 25929 25931
+ 1 25923
= 25924 25933
refl 25922
law 25935
subst 25934 55 1 18125 25936
subst 25925 25926 25789 25932 25937
spec 17615 1 17616
spec 17614 25585 25939
subst 25920 25922 25789 25938 25940
refl 25917
law 25942
subst 25919 25912 25789 25941 25943
+ 1 25914
= 25915 25945
refl 25913
law 25947
subst 25946 55 1 18125 25948
subst 25916 25917 25790 25944 25949
spec 17614 25789 25939
subst 25911 25913 25790 25950 25951
refl 25908
law 25953
subst 25910 25903 25790 25952 25954
+ 1 25905
= 25906 25956
refl 25904
law 25958
subst 25957 12092 51 12174 25959
subst 25907 25908 25791 25955 25960
spec 24466 25790 24467
subst 25902 25904 25791 25961 25962
refl 25853
law 25964
subst 25901 25851 25791 25963 25965
subst 25857 25858 25799 25899 25966
spec 7387 1 7388
spec 7386 25791 25968
subst 25797 25853 25799 25967 25969
subst 25797 25799 25600 25850 25970
* 602 25602
* 7383 25605
= 25973 7384
= 25605 1
* 602 602
* 7383 7383
= 25977 1
+ 602 25789
spec 9950 25789 24892
* 1 602
+ 24464 25981
* 51 7383
* 5 7383
+ 25983 25984
= 25985 1
+ 602 25981
+ 7383 25984
= 25988 9949
= 25984 1
+ 52 25585
+ 7283 861
+ 1 861
= 25992 25993
refl 25991
law 25995
subst 25994 52 1 7287 25996
spec 7293 1 7295
subst 25990 25991 25789 25997 25998
refl 25987
law 26000
subst 25989 25981 25789 25999 26001
+ 1 25984
= 25985 26003
= 25983 1
+ 12092 248
= 26006 1
+ 51 55
+ 51 248
= 26009 602
refl 26008
law 26011
subst 26010 55 1 18125 26012
+ 1 248
= 26006 26014
refl 24465
law 26016
subst 26015 12092 51 12174 26017
subst 26007 26008 602 26013 26018
spec 24466 1 24467
subst 26005 24465 602 26019 26020
refl 25982
law 26022
subst 26004 24464 602 26021 26023
subst 25986 25987 25979 26002 26024
spec 7386 602 25968
subst 25978 25982 25979 26025 26026
subst 25978 25979 25791 25980 26027
* 602 193
* 7383 6
= 26030 7384
refl 26029
law 26032
subst 26031 193 602 24910 26033
* 1 6
= 25605 26035
refl 25602
law 26037
subst 26036 193 602 24910 26038
subst 25975 26029 25976 26034 26039
subst 25975 25976 25791 26028 26040
refl 25972
law 26042
subst 25974 25602 25791 26041 26043
* 1 25605
= 25606 26045
refl 25603
law 26047
subst 26046 193 602 24910 26048
subst 25788 25972 25792 26044 26049
subst 25788 25792 25600 25971 26050
refl 25604
law 26052
subst 25787 25603 25600 26051 26053
subst 25609 25769 25610 25786 26054
subst 25609 25610 25601 25768 26055
subst 25608 25604 25601 26056 26053
+ 51 602
+ 51 25789
* 26058 26059
+ 51 7383
+ 51 25793
* 26061 26062
= 26063 1
+ 1 25798
+ 51 26065
+ 26059 26066
+ 5 25800
+ 51 26068
+ 26062 26069
= 26070 1
+ 25789 26066
+ 51 26072
+ 25793 26069
+ 51 26074
= 26075 602
= 26074 1
+ 25585 26066
+ 1 26078
+ 861 26069
+ 5 26080
= 26081 8
= 26080 1
+ 25585 26065
+ 51 26084
+ 861 26068
+ 51 26086
= 26087 602
= 26086 1
spec 25822 25798 25823
subst 26089 25816 25598 25827 26090
refl 26085
law 26092
subst 26088 26084 25598 26091 26093
spec 25658 26065 25665
subst 26083 26085 25626 26094 26095
refl 26079
law 26097
subst 26082 26078 25626 26096 26098
spec 25829 26066 25830
subst 26077 26079 25627 26099 26100
subst 26077 25627 25600 25628 26101
refl 26073
law 26103
subst 26076 26072 25600 26102 26104
+ 26062 1
+ 51 25828
= 26106 26107
spec 9951 25789 9952
spec 26108 26066 26109
subst 26071 26073 25601 26105 26110
* 51 26059
* 602 26059
+ 26112 26113
* 51 26062
* 7383 26062
+ 26115 26116
= 26117 1
+ 26059 26113
+ 26062 26116
= 26120 26106
= 26116 1
+ 1 25594
+ 26059 26123
+ 5 25611
+ 26062 26125
= 26126 1
+ 25789 26123
+ 51 26128
+ 25793 26125
+ 51 26130
= 26131 602
= 26130 1
+ 25585 26123
+ 1 26134
+ 861 26125
+ 5 26136
= 26137 8
spec 25822 25594 25823
refl 26135
law 26140
subst 26138 26134 25798 26139 26141
spec 25829 26123 25830
subst 26133 26135 26065 26142 26143
refl 26129
law 26145
subst 26132 26128 26065 26144 26146
spec 26108 26123 26109
subst 26127 26129 26066 26147 26148
* 1 26059
+ 26112 26150
* 5 26062
+ 26115 26152
= 26153 1
+ 26059 26150
+ 26062 26152
= 26156 26106
= 26152 1
+ 52 25871
+ 7283 25873
= 26160 1
+ 1 25871
+ 5 25873
= 26163 8
refl 26162
law 26165
subst 26164 25871 25594 25880 26166
+ 1 25873
= 26160 26168
refl 26159
law 26170
subst 26169 52 1 7287 26171
subst 26161 26162 26123 26167 26172
spec 7293 25789 7295
subst 26158 26159 26123 26173 26174
refl 26155
law 26176
subst 26157 26150 26123 26175 26177
+ 1 26152
= 26153 26179
= 26115 1
+ 12092 25912
+ 12092 25914
= 26183 1
+ 51 25912
+ 51 25914
= 26186 602
refl 26185
law 26188
subst 26187 25912 25789 25941 26189
= 26183 25945
refl 26182
law 26192
subst 26191 12092 51 12174 26193
subst 26184 26185 26059 26190 26194
spec 24466 25789 24467
subst 26181 26182 26059 26195 26196
refl 26151
law 26198
subst 26180 26112 26059 26197 26199
subst 26154 26155 26124 26178 26200
spec 7386 26059 25968
subst 26122 26151 26124 26201 26202
subst 26122 26124 26066 26149 26203
refl 26119
law 26205
subst 26121 26113 26066 26204 26206
+ 1 26116
= 26117 26208
refl 26114
law 26210
subst 26209 26112 26059 26197 26211
subst 26118 26119 26067 26207 26212
* 26061 1
+ 55 7384
= 26214 26215
spec 7387 602 7388
spec 26216 26059 26217
subst 26064 26114 26067 26213 26218
subst 26064 26067 25601 26111 26219
* 193 1
s 26221
* 26058 26222
* 26061 25591
= 26224 26214
= 25591 1
+ 25789 51
+ 25793 51
= 26228 1
+ 51 25585
+ 1 26230
spec 7885 25585 7887
+ 25585 51
+ 1 26233
+ 861 51
+ 5 26235
= 26236 8
= 25656 25993
spec 15 25585 3088
spec 26238 51 26239
refl 26234
law 26241
subst 26237 26233 26230 26240 26242
spec 25829 51 25830
subst 26229 26234 26231 26243 26244
subst 26229 26231 26059 26232 26245
s 25789
= 1 26228
+ 25789 0
s 26249
+ 25793 0
s 26251
= 26252 193
add0 25789
law 26254
refl 26250
law 26256
subst 26253 26249 25789 26255 26257
addS 25789 0
law 26259
subst 26229 26250 26247 26258 26260
refl 26227
law 26262
subst 26248 26227 26247 26261 26263
= 25591 193
= 25590 1
* 602 1
* 7383 5
= 26268 1
+ 55 25585
+ 248 861
= 26271 25993
refl 26270
law 26273
subst 26272 55 1 18125 26274
spec 7386 1 25968
subst 26269 26270 25789 26275 26276
= 25590 64
refl 26221
law 26279
subst 26278 193 602 24910 26280
subst 26266 26267 25789 26277 26281
refl 26222
law 26283
subst 26265 26221 25789 26282 26284
subst 26226 26247 26227 26264 26285
subst 26226 26227 26059 26246 26286
refl 26223
law 26288
subst 26225 26222 26059 26287 26289
* 1 25591
= 25592 26291
s 193
= 11732 1
+ 602 51
+ 7383 51
= 26296 1
+ 51 12200
+ 51 24870
= 26299 602
refl 26298
law 26301
subst 26300 12200 602 24896 26302
spec 9950 51 24892
subst 26297 26298 26058 26303 26304
s 602
= 1 26296
+ 602 0
s 26308
+ 7383 0
s 26310
= 26311 193
add0 602
law 26313
refl 26309
law 26315
subst 26312 26308 602 26314 26316
addS 602 0
law 26318
subst 26297 26309 26306 26317 26319
refl 26295
law 26321
subst 26307 26295 26306 26320 26322
= 11732 193
refl 26293
law 26325
subst 26324 193 602 24910 26326
subst 26294 26306 26295 26323 26327
subst 26294 26295 26058 26305 26328
* 26293 26222
refl 26330
law 26331
subst 26292 26293 26058 26329 26332
subst 25593 26223 26060 26290 26333
subst 25593 26060 25601 26220 26334
subst 25593 25601 25604 26057 26335
subst 25588 193 5 25589 26336
mp 25581 25582 26337
intro 26338
mp 25578 3088 26339
intro 26340
gen 26341
mp 196 25572 26342
intro 26343
dne 26344
intro 26345
gen 26346
mp 869 25570 26347
intro 26348
mp 752 13172 3088
mp 3181 26350 13178
intro 26351
mp 192 14004 26352
intro 26353
gen 26354
mp 860 26349 26355
intro 26356
imp 14556 844
imp 752 26358
all 26359
imp 26360 848
imp 26361 89
imp 26362 89
imp 752 26363
imp 26364 89
imp 26365 89
all 26366
imp 26367 89
imp 856 26368
all 26369
imp 13938 844
imp 752 26371
all 26372
imp 26373 200
imp 26374 89
imp 26375 89
imp 752 26376
imp 26377 89
imp 26378 89
all 26379
imp 26380 89
ind 856
= 59 168
imp 26383 89
all 26384
imp 26385 89
imp 13938 26386
imp 752 26387
all 26388
imp 102 89
imp 26389 26390
imp 26391 89
imp 26392 89
imp 606 26393
imp 26394 89
spec 26379 193 3088
mp 606 3088 24840
= 602 0
imp 26398 89
all 26399
imp 26400 89
spec 181 0 3088
imp 108 752
imp 748 26403
all 26404
spec 125 51 3088
spec 26405 1 26406
spec 26404 0 26407
mp 752 26408 3088
mp 13938 26409 3088
mp 26401 26402 26410
intro 26411
dne 26412
intro 26413
intro 26414
gen 26415
mp 26389 3088 26416
mp 102 26417 21853
intro 26418
mp 26392 26397 26419
intro 26420
mp 26395 26396 26421
intro 26422
mp 26381 26382 26423
= 8 345
imp 26425 89
all 26426
imp 26427 89
imp 26428 844
imp 752 26429
all 26430
imp 26431 3147
imp 26432 89
imp 26433 89
imp 752 26434
imp 26435 89
imp 26436 89
all 26437
imp 26438 89
* 5 168
= 602 26440
imp 26441 89
all 26442
imp 26443 89
= 59 7689
imp 26445 89
all 26446
imp 26447 89
imp 14556 26448
imp 752 26449
all 26450
= 113 26440
imp 26452 89
all 26453
imp 26454 89
imp 26455 89
imp 26451 26456
imp 26457 89
imp 26458 89
imp 26444 26459
imp 26460 89
spec 26437 26035 3088
= 602 168
imp 26463 89
all 26464
imp 26465 89
spec 759 1 3088
spec 758 6 26467
mp 752 26468 3088
spec 606 5 3088
mp 26466 26469 26470
mp 26444 3088 26471
= 1 168
imp 26473 89
= 70 112
imp 26475 89
all 26476
imp 26477 89
= 70 148
imp 26479 89
all 26480
imp 26481 89
imp 26478 26482
spec 825 1 3088
spec 824 5 26484
spec 26483 168 26485
imp 885 929
imp 752 26487
spec 26488 1 3088
mp 752 26489 3088
spec 827 17 24183
spec 209 168 24181
mp 14556 26492 3088
mp 26474 26493 3088
mp 488 26491 26494
mp 840 26490 26495
mp 844 26486 26496
mp 26448 3088 26497
intro 26498
= 64 26440
spec 26446 5 3088
= 7217 7689
subst 3995 1 168 3088 4015
= 476 10874
spec 66 168 3088
spec 26504 5 26505
subst 26502 168 1 26503 26506
mp 26500 26501 26507
intro 26508
mp 26448 3088 26509
intro 26510
mp 26474 26499 26511
intro 26512
dne 26513
intro 26514
intro 26515
gen 26516
mp 26451 3088 26517
= 8 26440
imp 26519 89
all 26520
imp 26521 89
spec 13344 1 13345
spec 22018 26035 26523
mp 121 26524 3088
spec 835 1 3088
spec 834 6 26526
mp 26466 26527 26470
mp 26522 26525 26528
mp 26455 26518 26529
intro 26530
mp 26458 26472 26531
intro 26532
mp 26461 26462 26533
intro 26534
intro 26535
mp 121 3088 3088
intro 26537
intro 26538
mp 849 3088 26539
intro 26540
dne 26541
mp 121 26536 26542
intro 26543
mp 847 3088 3088
intro 26545
intro 26546
mp 849 3088 26547
intro 26548
dne 26549
mp 847 26544 26550
intro 26551
mp 850 3088 3088
intro 26553
intro 26554
mp 852 3088 26555
intro 26556
dne 26557
mp 850 26552 26558
intro 26559
mp 852 3088 21215
intro 26561
dne 26562
mp 752 26560 26563
intro 26564
mp 853 26565 3088
mp 26439 3088 26566
intro 26567
gen 26568
mp 855 3088 26569
intro 26570
dne 26571
intro 26572
gen 26573
mp 26370 26424 26574
gen 26575
mp 858 26357 26576
intro 26577
+ 7759 1
= 26579 69
imp 26580 89
all 26581
imp 26582 89
= 25 7759
imp 26584 89
all 26585
imp 26586 89
= 113 7761
imp 26588 89
all 26589
imp 26590 89
+ 7761 1
= 26592 5
imp 26593 89
all 26594
imp 26595 89
imp 26596 121
imp 26591 26597
spec 22019 7283 22020
spec 26598 59 26599
= 5 7283
spec 3992 7283 3993
= 1 7759
refl 7283
law 26604
subst 26603 7283 5 8395 26605
mp 26601 26602 26606
mp 26587 26600 26607
= 26592 148
imp 26609 89
all 26610
imp 26611 89
imp 752 26612
imp 12547 26613
= 147 6610
imp 26615 89
all 26616
imp 26617 89
imp 108 26618
imp 14824 26619
all 26620
= 2323 112
imp 26622 89
all 26623
imp 26624 89
+ 6644 1
= 26626 148
imp 26627 89
all 26628
imp 26629 89
imp 108 26630
imp 26625 26631
all 26632
all 26633
spec 157 5 3088
spec 26634 5 26635
spec 26621 51 26636
spec 26614 1 26637
mp 15154 26638 21248
mp 752 26639 3088
mp 26583 26608 26640
intro 26641
gen 26642
gen 26643
mp 836 26578 26644
intro 26645
+ 10957 1
= 26647 24870
imp 26648 89
all 26649
imp 26650 89
= 16546 18
imp 26652 89
all 26653
imp 26654 89
imp 26655 22016
all 26656
spec 166 5 3088
spec 26657 1 26658
spec 164 51 26659
= 169 24870
imp 26661 89
all 26662
imp 26663 89
= 26647 168
imp 26665 89
all 26666
imp 26667 89
+ 7777 1
= 26669 231
imp 26670 89
all 26671
imp 26672 89
= 26669 5
imp 26674 89
all 26675
imp 26676 89
imp 2935 26677
imp 26673 26678
+ 7782 1
= 26680 17
imp 26681 89
all 26682
imp 26683 89
= 26680 5
imp 26685 89
all 26686
imp 26687 89
imp 108 26688
imp 26684 26689
all 26690
spec 125 24870 3088
spec 26691 6 26692
spec 26679 12200 26693
= 24870 6
imp 24873 26677
spec 110 24870 3088
spec 26696 6 26697
refl 6
law 26699
subst 26473 6 7383 24885 26700
subst 24873 7383 6 26701 24871
mp 26695 26698 26702
mp 26668 26694 26703
= 7 24870
imp 26705 89
all 26706
imp 26707 89
= 232 168
imp 26709 89
all 26710
imp 26711 89
imp 186 2935
imp 26712 26713
spec 12235 193 12236
spec 26714 12200 26715
mp 173 26716 3088
= 193 12200
imp 24895 186
spec 110 193 3088
spec 26719 12200 26720
subst 24897 12200 602 24896 24908
subst 24895 602 12200 26722 24910
mp 26718 26721 26723
mp 26708 26717 26724
mp 26664 26704 26725
mp 26651 26660 26726
intro 26727
gen 26728
gen 26729
mp 829 26646 26730
intro 26731
= 7269 870
imp 26733 89
all 26734
imp 26735 89
* 112 64
= 26737 69
spec 26734 64 3088
= 6624 1
* 814 5
= 6643 7217
refl 26741
law 26743
subst 26742 814 17 3088 26744
= 1 6643
spec 17460 1 17461
spec 6613 5 26747
subst 26746 26741 26737 26748 26744
subst 26740 26741 69 26745 26749
mp 26738 26739 26750
intro 26751
mp 26736 3088 26752
intro 26753
gen 26754
mp 817 3088 26755
intro 26756
dne 26757
intro 26758
gen 26759
gen 26760
gen 26761
mp 826 26732 26762
intro 26763
= 51 294
imp 26765 89
all 26766
imp 26767 89
imp 26768 89
imp 292 26769
imp 26770 89
imp 12063 26771
imp 554 26772
all 26773
all 26774
imp 26775 12082
imp 26776 89
imp 26777 89
imp 12056 26778
imp 26779 89
imp 26780 89
all 26781
imp 26782 89
spec 811 51 3088
= 285 12125
imp 26785 89
all 26786
imp 26787 89
+ 12130 283
= 51 26789
imp 26790 89
all 26791
imp 26792 89
imp 26793 89
imp 26788 26794
imp 26795 89
imp 12121 26796
imp 554 26797
all 26798
all 26799
imp 26800 12143
imp 26801 89
imp 26802 89
imp 12106 26803
imp 26804 89
spec 26781 51 3088
mp 26800 3088 12248
mp 12106 26807 12218
intro 26808
mp 26802 12219 26809
intro 26810
mp 26805 26806 26811
intro 26812
mp 26783 26784 26813
intro 26814
mp 813 26764 26815
intro 26816
imp 682 752
all 26818
imp 795 26819
all 26820
imp 597 752
all 26822
ind 795
imp 3985 598
spec 600 5 3088
spec 26825 1 26826
mp 597 26827 3088
subst 3995 1 51 26828 4015
spec 92 51 3088
subst 752 51 1 26829 26830
intro 26831
gen 26832
mp 26823 26824 26833
= 5 5930
imp 26835 89
imp 2931 26836
imp 26837 89
imp 26838 89
all 26839
imp 26840 89
imp 2855 26841
imp 11132 671
imp 26843 89
imp 26844 89
imp 262 26845
imp 26846 89
imp 26847 89
all 26848
imp 26849 89
imp 26850 89
all 26851
imp 26852 89
imp 686 2986
all 26854
all 26855
imp 26856 721
imp 26857 89
imp 26858 89
imp 262 26859
imp 26860 89
imp 26861 89
all 26862
imp 26863 89
imp 26864 89
all 26865
imp 26866 89
imp 26867 5939
imp 26868 89
imp 26869 89
all 26870
imp 26871 89
imp 26853 26872
all 26873
spec 743 17 3088
spec 26874 5 26875
spec 26842 1 26876
mp 682 26877 3088
mp 734 3088 3088
intro 26879
intro 26880
mp 736 3088 26881
intro 26882
dne 26883
subst 3107 5 733 26884 3159
spec 758 112 26467
spec 3161 1 3088
mp 732 3088 3088
intro 26888
intro 26889
mp 736 3088 26890
intro 26891
dne 26892
mp 732 26887 26893
mp 752 26886 26894
mp 881 26895 3088
subst 752 733 5 26885 26896
mp 748 3088 26897
intro 26898
gen 26899
mp 739 26878 26900
intro 26901
dne 26902
intro 26903
gen 26904
intro 26905
gen 26906
mp 26821 26834 26907
intro 26908
gen 26909
mp 798 26817 26910
intro 26911
+ 12092 1
= 26913 69
imp 26914 89
all 26915
imp 26916 89
= 602 12092
imp 26918 89
all 26919
imp 26920 89
= 26913 5
imp 26922 89
all 26923
imp 26924 89
imp 26925 752
imp 26921 26926
spec 26405 12092 26406
spec 26927 59 26928
= 51 12092
= 51 1
imp 26931 752
spec 110 51 3088
spec 26932 12092 26933
= 1 12092
refl 12092
law 26936
subst 26935 12092 51 12174 26937
mp 26930 26934 26938
mp 26921 26929 26939
= 26913 148
imp 26941 89
all 26942
imp 26943 89
imp 752 26944
imp 991 26945
= 22075 6610
imp 26947 89
all 26948
imp 26949 89
imp 108 26950
imp 881 26951
all 26952
spec 22090 5 22091
spec 26953 51 26954
spec 26946 1 26955
mp 748 26956 3088
mp 752 26957 3088
mp 26917 26940 26958
intro 26959
intro 26960
gen 26961
gen 26962
mp 760 26912 26963
intro 26964
imp 5936 89
= 112 5937
imp 26967 89
imp 3013 26968
imp 26969 89
imp 26970 89
all 26971
imp 26972 89
= 127 5957
imp 26974 89
imp 3742 26975
imp 26976 89
imp 26977 89
all 26978
imp 26979 89
spec 26978 1 3088
= 244 2909
imp 26982 89
all 26983
imp 26984 89
imp 26985 89
imp 2908 26986
imp 26987 89
imp 19364 26988
imp 379 26989
all 26990
all 26991
imp 26992 19388
imp 26993 89
imp 26994 89
imp 19357 26995
imp 26996 89
imp 26997 89
all 26998
imp 26999 89
spec 3011 17 3088
= 689 19411
imp 27002 89
all 27003
imp 27004 89
+ 19416 687
= 242 27006
imp 27007 89
all 27008
imp 27009 89
imp 27010 89
imp 27005 27011
imp 27012 89
imp 1148 27013
imp 686 27014
all 27015
all 27016
imp 27017 19334
imp 27018 89
imp 27019 89
imp 19409 27020
imp 27021 89
spec 26998 5 3088
= 2904 19451
imp 27024 89
all 27025
imp 27026 89
+ 19456 2902
= 244 27028
imp 27029 89
all 27030
imp 27031 89
imp 27032 89
imp 27027 27033
imp 27034 89
imp 19448 27035
imp 8138 27036
= 2973 19468
imp 27038 89
all 27039
imp 27040 89
+ 19473 2971
= 635 27042
imp 27043 89
all 27044
imp 27045 89
imp 27046 89
imp 27041 27047
imp 27048 89
imp 1024 27049
imp 3822 27050
all 27051
spec 27052 5 3088
spec 27037 1 27053
mp 2825 27054 19501
mp 1148 27055 3088
intro 27056
intro 27057
gen 27058
gen 27059
mp 27017 3088 27060
mp 19333 27061 3088
intro 27062
mp 27019 19435 27063
intro 27064
mp 27022 27023 27065
intro 27066
mp 27000 27001 27067
intro 27068
mp 3013 3088 27069
= 557 19520
imp 27071 89
all 27072
imp 27073 89
+ 19525 555
= 112 27075
imp 27076 89
all 27077
imp 27078 89
imp 27079 89
imp 27074 27080
imp 27081 89
spec 19574 5937 19643
mp 19545 27083 3088
= 638 19547
imp 27085 89
all 27086
imp 27087 89
+ 19552 636
= 127 27089
imp 27090 89
all 27091
imp 27092 89
imp 27093 89
imp 27088 27094
imp 27095 89
imp 19667 27096
imp 19653 27097
imp 2825 27014
all 27099
spec 27100 127 3088
spec 27098 1 27101
mp 19649 27102 19687
mp 19333 27103 3088
mp 27082 27084 27104
mp 26967 27070 27105
intro 27106
mp 26970 26981 27107
intro 27108
mp 26980 3088 27109
intro 27110
gen 27111
mp 19335 19342 27112
intro 27113
dne 27114
intro 27115
mp 672 3088 19704
intro 27117
dne 27118
mp 670 27116 27119
intro 27120
mp 654 3088 3088
intro 27122
intro 27123
mp 672 3088 27124
intro 27125
dne 27126
mp 654 27121 27127
intro 27128
mp 673 3088 3088
intro 27130
intro 27131
mp 675 3088 27132
intro 27133
dne 27134
mp 673 27129 27135
intro 27136
mp 675 3088 12025
intro 27138
dne 27139
mp 262 27137 27140
intro 27141
mp 676 27142 3088
mp 26973 3088 27143
intro 27144
gen 27145
mp 678 3088 27146
intro 27147
dne 27148
mp 26966 3088 27149
intro 27150
gen 27151
mp 681 3088 27152
intro 27153
dne 27154
intro 27155
gen 27156
gen 27157
gen 27158
mp 744 26965 27159
intro 27160
imp 511 89
all 27162
+ 968 5
= 27164 17
imp 27165 89
all 27166
imp 27167 89
imp 27168 89
imp 535 27169
imp 27170 89
imp 27171 89
all 27172
imp 27173 89
* 193 5
spec 618 27175 3088
spec 27174 17 27176
imp 543 89
all 27178
imp 27179 89
spec 27178 1 3088
= 27164 242
imp 27182 89
all 27183
imp 27184 89
imp 27185 89
imp 535 27186
imp 27187 89
imp 27188 543
* 894 1
+ 27190 5
= 27191 244
imp 27192 89
all 27193
imp 27194 89
imp 27195 89
imp 11206 27196
imp 27197 89
imp 27198 11215
all 27199
= 504 635
imp 27201 89
all 27202
imp 27203 89
imp 27204 89
imp 273 27205
imp 27206 89
= 635 275
imp 27208 89
all 27209
imp 27210 89
imp 27211 89
imp 273 27212
imp 27213 89
imp 27207 27214
all 27215
all 27216
spec 623 112 3088
spec 27217 17 27218
spec 27200 5 27219
spec 27189 1 27220
mp 511 27221 3088
mp 282 27181 27222
intro 27223
mp 27180 3088 27224
intro 27225
gen 27226
mp 27163 27177 27227
intro 27228
dne 27229
gen 27230
gen 27231
gen 27232
mp 630 27161 27233
intro 27234
mp 273 3088 3088
intro 27236
intro 27237
mp 510 3088 27238
intro 27239
dne 27240
mp 273 3088 27241
mp 508 3088 3088
intro 27243
intro 27244
mp 510 3088 27245
intro 27246
dne 27247
spec 526 1 3088
+ 21961 17
= 27250 42
= 968 523
spec 66 269 3088
spec 27252 1 27253
refl 504
law 27255
subst 27251 503 274 27254 27256
= 1 27250
subst 27258 504 127 3088 27256
subst 4197 504 275 27257 27259
mp 276 27249 27260
intro 27261
mp 528 3088 27262
intro 27263
gen 27264
mp 507 27248 27265
intro 27266
dne 27267
mp 279 27242 27268
intro 27269
intro 27270
gen 27271
gen 27272
gen 27273
gen 27274
mp 624 27235 27275
intro 27276
= 489 168
imp 27278 89
all 27279
imp 27280 89
imp 27281 89
imp 488 27282
imp 27283 89
imp 27284 89
all 27285
imp 27286 89
imp 617 27287
all 27288
= 7 168
imp 27290 89
all 27291
imp 27292 89
+ 1565 5
= 27294 0
imp 27295 89
all 27296
imp 27297 89
imp 27298 89
imp 27293 27299
imp 27300 89
imp 27301 89
all 27302
imp 27303 89
ind 617
+ 58 0
= 27306 0
imp 27307 89
all 27308
imp 27309 89
imp 27310 89
imp 606 27311
imp 27312 89
spec 27302 0 3088
* 193 0
+ 27315 0
= 27316 0
spec 27308 0 3088
* 6 0
+ 27319 0
= 27320 1
mul0 193
law 27322
add0 27315
law 27324
subst 27321 27315 0 27323 27325
mp 27317 27318 27326
intro 27327
mp 27310 26397 27328
intro 27329
mp 27313 27314 27330
intro 27331
mp 27304 27305 27332
+ 460 5
= 27334 231
imp 27335 89
all 27336
imp 27337 89
imp 27338 89
imp 15024 27339
imp 27340 89
imp 27341 89
all 27342
imp 27343 89
mp 611 3088 3088
intro 27345
intro 27346
mp 613 3088 27347
intro 27348
dne 27349
+ 15854 5
= 27351 345
imp 27352 89
all 27353
imp 27354 89
imp 27355 89
imp 24060 27356
imp 27357 89
imp 27358 89
all 27359
imp 27360 89
= 6 231
imp 27362 89
= 11438 345
imp 27364 89
all 27365
imp 27366 89
+ 460 168
= 27368 231
imp 27369 89
all 27370
imp 27371 89
imp 27372 89
imp 27367 27373
imp 27374 89
spec 27359 6 3088
imp 24869 89
imp 27377 14551
imp 2935 27378
spec 210 6 3088
spec 27379 231 27380
mp 21254 27381 3088
mp 27363 27382 3088
mp 27367 3088 27383
+ 476 6
= 27385 168
spec 27370 1 3088
+ 457 168
= 27388 1
s 489
+ 457 17
s 27391
= 27392 193
refl 27390
law 27394
subst 27393 489 17 3088 27395
addS 476 5
law 27397
subst 27389 27390 168 27396 27398
mp 27386 27387 27399
intro 27400
mp 27372 27384 27401
intro 27402
mp 27375 27376 27403
intro 27404
mp 27361 3088 27405
intro 27406
+ 460 0
= 27408 231
imp 27409 89
all 27410
imp 27411 89
imp 27412 89
imp 15717 27413
imp 27414 89
spec 27359 0 3088
spec 606 112 3088
mp 15717 3088 27417
* 231 193
+ 27419 0
= 27420 168
spec 27410 193 3088
* 345 6
+ 27423 0
= 27424 1
+ 476 231
+ 457 345
= 27427 1
+ 64 1
+ 64 168
= 27429 27430
= 1 345
subst 26473 6 231 3088 26700
refl 231
law 27434
subst 27432 231 6 27433 27435
+ 58 6
refl 27437
law 27438
subst 27431 6 231 27436 27439
subst 27428 27385 168 27399 27440
mulS 231 1
law 27442
add0 27419
law 27444
subst 27425 27419 27426 27443 27445
subst 27425 27426 168 27441 27446
mp 27421 27422 27447
intro 27448
mp 27412 27418 27449
intro 27450
mp 27415 27416 27451
intro 27452
mp 27361 3088 27453
intro 27454
mp 27363 27407 27455
intro 27456
dne 27457
mp 27361 3088 27458
intro 27459
gen 27460
mp 610 27350 27461
intro 27462
dne 27463
intro 27464
mp 488 3088 3088
intro 27466
intro 27467
mp 613 3088 27468
intro 27469
dne 27470
mp 488 27465 27471
mp 27344 3088 27472
intro 27473
gen 27474
mp 616 3088 27475
intro 27476
dne 27477
intro 27478
gen 27479
mp 27289 27333 27480
gen 27481
mp 619 27277 27482
intro 27483
imp 97 606
spec 175 0 3088
spec 27485 1 27486
mp 97 27487 13185
gen 27488
mp 607 27484 27489
intro 27490
mp 587 3088 19821
intro 27492
dne 27493
mp 585 19818 27494
intro 27495
mp 573 3088 3088
intro 27497
intro 27498
mp 587 3088 27499
intro 27500
dne 27501
mp 573 27496 27502
intro 27503
mp 588 3088 3088
intro 27505
intro 27506
mp 590 3088 27507
intro 27508
dne 27509
mp 588 27504 27510
intro 27511
mp 590 3088 12025
intro 27513
dne 27514
mp 262 27512 27515
intro 27516
mp 591 27517 3088
mp 19750 3088 27518
intro 27519
gen 27520
mp 593 3088 27521
intro 27522
dne 27523
mp 19749 3088 27524
intro 27525
gen 27526
mp 596 3088 27527
intro 27528
dne 27529
intro 27530
gen 27531
gen 27532
mp 601 27491 27533
intro 27534
+ 968 17
= 27536 242
imp 27537 89
all 27538
imp 27539 89
imp 27540 89
imp 522 27541
imp 27542 89
+ 22116 112
= 27544 244
imp 27545 89
all 27546
imp 27547 89
imp 27548 89
imp 21942 27549
imp 27550 89
= 7 21323
imp 27552 89
all 27553
imp 27554 89
+ 22116 5
= 27556 244
imp 27557 89
all 27558
imp 27559 89
imp 27560 89
imp 27555 27561
imp 27562 89
imp 27563 3991
imp 27551 27564
+ 22128 17
= 27566 635
imp 27567 89
all 27568
imp 27569 89
imp 27570 89
imp 21358 27571
imp 27572 89
= 7 21354
imp 27574 89
all 27575
imp 27576 89
+ 22128 5
= 27578 635
imp 27579 89
all 27580
imp 27581 89
imp 27582 89
imp 27577 27583
imp 27584 89
imp 27585 104
imp 27573 27586
all 27587
= 477 347
imp 27589 89
all 27590
imp 27591 89
imp 27592 89
imp 475 27593
imp 27594 89
= 489 347
imp 27596 89
all 27597
imp 27598 89
imp 27599 89
imp 488 27600
imp 27601 89
imp 27602 104
imp 27595 27603
all 27604
all 27605
spec 501 127 3088
spec 27606 268 27607
spec 27588 5 27608
spec 27565 1 27609
+ 21328 5
= 244 27611
imp 27612 89
all 27613
imp 27614 89
imp 27615 89
imp 27555 27616
imp 27617 89
imp 27618 27563
+ 22150 5
= 27620 635
imp 27621 89
all 27622
imp 27623 89
imp 27624 89
imp 1015 27625
imp 27626 89
imp 1024 27627
all 27628
= 347 275
imp 27630 89
all 27631
imp 27632 89
imp 27633 89
imp 273 27634
imp 27635 89
= 504 347
imp 27637 89
all 27638
imp 27639 89
imp 27640 89
imp 273 27641
imp 27642 89
imp 27636 27643
all 27644
all 27645
spec 515 127 3088
spec 27646 112 27647
spec 27629 17 27648
spec 27619 5 27649
mp 531 27650 3088
mp 27543 27610 27651
spec 27619 1 27649
mp 543 27653 3088
mp 27188 27652 27654
intro 27655
intro 27656
gen 27657
gen 27658
gen 27659
gen 27660
gen 27661
mp 550 27535 27662
intro 27663
mp 281 3088 27238
intro 27665
dne 27666
mp 273 3088 27667
spec 27538 1 3088
= 27250 1
subst 27670 275 127 21883 27257
mp 505 27669 27671
intro 27672
mp 27540 3088 27673
intro 27674
gen 27675
mp 278 21876 27676
intro 27677
dne 27678
mp 508 27668 27679
intro 27680
intro 27681
gen 27682
gen 27683
gen 27684
gen 27685
mp 516 27664 27686
intro 27687
imp 462 89
all 27689
= 458 27391
= 7778 7816
imp 27692 15402
spec 19024 17 19025
spec 27693 457 27694
+ 16406 127
= 27696 1
+ 15854 112
+ 16406 112
= 27698 27699
imp 840 3991
imp 121 27701
spec 214 5 3088
spec 27702 1 27703
= 232 306
imp 27705 89
all 27706
imp 27707 89
+ 706 112
= 27709 244
+ 15854 127
= 27711 244
imp 27712 204
imp 27710 27713
imp 14328 27714
+ 384 127
= 27716 635
+ 16745 242
= 27718 635
imp 27719 204
imp 27717 27720
imp 14432 27721
all 27722
= 2317 348
imp 27724 89
all 27725
imp 27726 89
+ 1246 242
= 27728 347
+ 16598 17
= 27730 347
imp 27731 204
imp 27729 27732
imp 27727 27733
all 27734
all 27735
+ 349 112
= 27737 308
* 348 1
+ 27739 17
= 27740 308
imp 27741 204
imp 27738 27742
imp 14717 27743
all 27744
all 27745
all 27746
= 458 337
= 461 337
imp 27749 204
imp 27748 27750
imp 456 27751
all 27752
all 27753
all 27754
all 27755
spec 470 242 3088
spec 27756 127 27757
spec 27747 17 27758
spec 27736 112 27759
spec 27723 1 27760
spec 27715 5 27761
mp 27708 27762 3088
mp 462 27763 3088
mp 459 27764 3088
mp 108 27704 27765
= 27696 244
= 27698 244
imp 27768 840
imp 27767 27769
imp 7978 27770
+ 384 242
= 27772 635
+ 16745 127
= 27774 635
imp 27775 204
imp 27773 27776
imp 8049 27777
all 27778
+ 1246 244
= 27780 347
imp 27781 27732
imp 14624 27782
all 27783
all 27784
spec 27747 112 27758
spec 27785 17 27786
spec 27779 5 27787
spec 27771 1 27788
mp 456 27789 3088
mp 459 27790 3088
mp 462 27791 3088
mp 204 27766 27792
subst 3107 5 1 27793 3159
subst 3995 1 5 27794 4015
refl 27391
law 27796
subst 27700 5 1 27795 27797
= 1 27709
refl 461
law 27800
subst 27799 461 242 3088 27801
subst 6269 461 27391 27798 27802
subst 27697 242 27391 27803 3088
mp 27691 27695 27804
mp 6010 3088 27805
intro 27806
gen 27807
mp 27690 3088 27808
intro 27809
dne 27810
mp 37 3088 27811
intro 27812
gen 27813
mp 480 3088 27814
intro 27815
dne 27816
intro 27817
mp 493 3088 3088
intro 27819
intro 27820
mp 495 3088 27821
intro 27822
dne 27823
mp 493 27818 27824
intro 27825
mp 495 3088 27468
intro 27827
dne 27828
mp 488 27826 27829
intro 27830
mp 496 27831 3088
intro 27832
mp 481 3088 3088
intro 27834
intro 27835
mp 483 3088 27836
intro 27837
dne 27838
mp 481 27833 27839
intro 27840
mp 475 3088 3088
intro 27842
intro 27843
mp 483 3088 27844
intro 27845
dne 27846
mp 475 27841 27847
intro 27848
mp 484 27849 3088
intro 27850
intro 27851
gen 27852
gen 27853
gen 27854
gen 27855
mp 502 27688 27856
intro 27857
s 27696
+ 27859 1
= 27860 27696
imp 27861 89
all 27862
imp 27863 89
spec 181 458 3088
+ 27709 1
= 27866 27696
imp 27867 89
all 27868
imp 27869 89
= 27860 27709
imp 27871 89
all 27872
imp 27873 89
+ 16408 242
s 27875
+ 27876 1
+ 6270 127
= 27877 27878
imp 27879 89
all 27880
imp 27881 89
+ 27878 1
= 27883 5
imp 27884 89
all 27885
imp 27886 89
= 27877 5
imp 27888 89
all 27889
imp 27890 89
imp 27887 27891
imp 27882 27892
* 1245 127
+ 27894 244
s 27895
+ 27896 1
= 27897 17
imp 27898 89
all 27899
imp 27900 89
= 27897 5
imp 27902 89
all 27903
imp 27904 89
imp 108 27905
imp 27901 27906
all 27907
s 458
spec 125 27909 3088
spec 27908 461 27910
spec 27893 458 27911
+ 16406 306
+ 27913 1
= 27914 27709
imp 27915 89
all 27916
imp 27917 89
= 27860 27913
imp 27919 89
all 27920
imp 27921 89
+ 16408 383
= 27877 27923
imp 27924 89
all 27925
imp 27926 89
+ 27923 1
= 27928 5
imp 27929 89
all 27930
imp 27931 89
imp 27932 27891
imp 27927 27933
spec 27908 27427 27910
spec 27934 461 27935
+ 16406 345
+ 27937 1
= 27938 27913
imp 27939 89
all 27940
imp 27941 89
= 27860 27937
imp 27943 89
all 27944
imp 27945 89
+ 16408 306
= 27877 27947
imp 27948 89
all 27949
imp 27950 89
+ 27947 1
= 27952 5
imp 27953 89
all 27954
imp 27955 89
imp 27956 27891
imp 27951 27957
+ 457 231
spec 27908 27959 27910
spec 27958 27427 27960
= 27909 27959
= 27859 1
imp 27963 27891
spec 110 27909 3088
spec 27964 27959 27965
= 1 27937
addS 457 112
law 27968
refl 27959
law 27970
subst 27967 27959 27909 27969 27971
mp 27962 27966 27972
mp 27946 27961 27973
+ 16406 1
= 27975 16406
imp 27976 89
all 27977
imp 27978 89
+ 16408 1
= 27980 16408
imp 27981 89
all 27982
imp 27983 89
+ 16408 5
= 27952 27985
imp 27986 89
all 27987
imp 27988 89
imp 3305 27989
imp 27984 27990
+ 27894 1
= 27992 27894
imp 27993 89
all 27994
imp 27995 89
+ 27894 17
+ 27997 1
+ 27894 5
= 27998 27999
imp 28000 89
all 28001
imp 28002 89
imp 108 28003
imp 27996 28004
all 28005
+ 11887 1
= 28007 112
imp 28008 89
all 28009
imp 28010 89
+ 11887 17
+ 28012 1
= 28013 135
imp 28014 89
all 28015
imp 28016 89
imp 108 28017
imp 28011 28018
all 28019
all 28020
spec 144 457 3088
spec 28021 457 28022
spec 28006 231 28023
spec 27991 345 28024
spec 92 457 3088
mp 27979 28025 28026
mp 456 28027 3088
mp 27942 27974 28028
mp 27922 27936 28029
+ 706 1
= 28031 27709
imp 28032 89
all 28033
imp 28034 89
= 27914 706
imp 28036 89
all 28037
imp 28038 89
= 27928 6270
imp 28040 89
all 28041
imp 28042 89
= 13661 5
imp 28044 89
all 28045
imp 28046 89
imp 28047 27932
imp 28043 28048
+ 27894 1245
+ 28050 1
= 28051 17
imp 28052 89
all 28053
imp 28054 89
= 28051 5
imp 28056 89
all 28057
imp 28058 89
imp 108 28059
imp 28055 28060
all 28061
spec 125 27427 3088
spec 28062 460 28063
spec 28049 461 28064
* 306 168
+ 28066 1
= 28067 706
imp 28068 89
all 28069
imp 28070 89
= 27914 28066
imp 28072 89
all 28073
imp 28074 89
* 383 231
= 27928 28076
imp 28077 89
all 28078
imp 28079 89
+ 28076 1
= 28081 5
imp 28082 89
all 28083
imp 28084 89
imp 28085 27932
imp 28080 28086
spec 28062 27423 28063
spec 28087 460 28088
= 27427 27423
= 27913 1
imp 28091 27932
spec 110 27427 3088
spec 28092 27423 28093
= 1 28066
mulS 345 5
law 28096
refl 27423
law 28098
subst 28095 27423 27427 28097 28099
mp 28090 28094 28100
mp 28075 28089 28101
= 28081 384
imp 28103 89
all 28104
imp 28105 89
imp 2935 28106
imp 19653 28107
= 1306 1245
imp 28109 89
all 28110
imp 28111 89
= 13669 1246
imp 28113 89
all 28114
imp 28115 89
imp 108 28116
imp 28112 28117
all 28118
* 348 17
+ 28120 1
= 28121 148
imp 28122 89
all 28123
imp 28124 89
imp 108 28125
imp 3559 28126
all 28127
all 28128
spec 157 345 3088
spec 28129 345 28130
spec 28119 6 28131
spec 28108 1 28132
mp 19649 28133 19687
mp 186 28134 3088
mp 28071 28102 28135
mp 28039 28065 28136
= 461 461
spec 28033 17 3088
mp 28138 28139 27801
intro 28140
mp 28035 28137 28141
mp 27918 28030 28142
mp 27874 27912 28143
= 461 458
= 27709 1
imp 28146 27887
spec 110 461 3088
spec 28147 458 28148
= 1 27696
refl 458
law 28151
subst 28150 458 242 3088 28152
subst 28146 242 458 28153 3088
mp 28145 28149 28154
mp 27870 28144 28155
mp 27864 27865 28156
intro 28157
mp 186 28158 19868
intro 28159
dne 28160
intro 28161
intro 28162
intro 28163
gen 28164
gen 28165
gen 28166
gen 28167
gen 28168
gen 28169
mp 471 27858 28170
intro 28171
imp 3995 89
spec 209 5 24181
mp 204 28174 11010
subst 3995 1 5 3088 4015
mp 104 3994 28176
mp 108 3088 28177
intro 28178
mp 28173 28175 28179
intro 28180
gen 28181
gen 28182
mp 452 28172 28183
intro 28184
mp 237 3088 3088
intro 28186
intro 28187
mp 439 3088 28188
intro 28189
dne 28190
mp 236 28191 3088
intro 28192
intro 28193
gen 28194
gen 28195
gen 28196
mp 445 28185 28197
intro 28198
= 221 220
* 112 193
= 220 28201
imp 28202 14595
imp 1894 28203
= 28201 221
= 112 5
imp 28205 28206
imp 22016 28207
all 28208
spec 226 5 3088
spec 28209 17 28210
spec 28204 1 28211
mp 241 28212 6116
* 112 6
= 1 28214
refl 220
law 28216
subst 28215 220 221 3088 28217
mp 28200 28213 28218
subst 3107 5 17 28219 3159
mp 37 3088 28220
intro 28221
= 28201 220
imp 28223 6010
imp 132 28224
* 127 193
= 28226 221
= 127 5
imp 28227 28228
imp 13341 28229
all 28230
spec 226 17 3088
spec 28231 5 28232
spec 28225 1 28233
mp 117 28234 3088
mp 222 28235 3088
mp 37 3088 28236
intro 28237
mp 6102 28222 28238
intro 28239
dne 28240
intro 28241
gen 28242
gen 28243
gen 28244
mp 230 28199 28245
intro 28246
= 26035 0
= 127 128
= 1 7787
refl 7785
law 28251
subst 28250 7785 112 7791 28252
subst 28249 0 1 13178 28253
subst 5422 113 17 3088 28254
intro 28255
= 27429 0
= 4157 0
imp 28258 191
spec 218 64 3088
spec 28259 1 28260
+ 4156 5
= 28262 1
= 1 26440
mulS 1 5
law 28265
refl 26035
law 28267
subst 28264 26035 27429 28266 28268
subst 28263 26035 0 3088 28269
mp 28257 28261 28270
mp 191 28256 28271
intro 28272
+ 28214 26035
+ 28214 0
= 28274 28275
+ 1 26440
= 28277 11038
= 26440 0
imp 28278 28279
+ 1 7689
= 28281 13
= 7689 5
imp 28282 28283
all 28284
spec 46 26035 3088
spec 28285 0 28286
spec 28280 28214 28287
* 127 168
+ 28289 26440
= 28290 1
* 113 6
* 7348 168
= 28293 1
* 17 6
* 112 168
= 28296 1
+ 28289 0
= 1 28298
add0 28214
law 28300
refl 28275
law 28302
subst 28299 28275 28214 28301 28303
= 1 28289
refl 28214
law 28306
subst 28305 28214 28295 3088 28307
subst 28297 28214 28275 28304 28308
= 28293 2569
refl 28292
law 28311
subst 28310 113 17 3088 28312
subst 28294 28295 28275 28309 28313
+ 2856 112
+ 64 28315
+ 1 28316
= 1 28293
* 7816 7383
* 7819 10952
= 28320 1
+ 1 64
+ 28322 28315
+ 25121 1
+ 5 4157
= 28324 28325
spec 22 64 7897
spec 28326 28315 28327
* 1 7383
* 112 7383
+ 28329 28330
* 5 10952
* 127 10952
+ 28332 28333
= 28334 1
+ 28322 28330
+ 25121 28333
= 28337 28324
= 28333 1
+ 112 2856
spec 7779 2856 7780
+ 7761 148
* 127 51
+ 28343 146
= 28344 1
+ 112 148
+ 127 146
= 28347 128
refl 28346
law 28349
subst 28348 148 2856 13478 28350
= 28344 13624
spec 53 112 3088
refl 28342
law 28354
subst 28352 7761 112 28353 28355
subst 28345 28346 28340 28351 28356
* 127 602
+ 28343 7269
= 28358 28359
spec 25196 51 25197
spec 28360 5 28361
subst 28339 28342 28340 28357 28362
subst 28339 28340 28315 28341 28363
refl 28336
law 28365
subst 28338 28330 28315 28364 28366
+ 1 28333
= 28334 28368
= 28332 1
+ 52 64
+ 7283 4156
+ 1 4156
= 28372 28373
refl 28371
law 28375
subst 28374 52 1 7287 28376
spec 7293 5 7295
subst 28370 28371 28322 28377 28378
refl 28331
law 28380
subst 28369 28329 28322 28379 28381
subst 28335 28336 28323 28367 28382
spec 7855 7383 7857
subst 28321 28331 28323 28383 28384
subst 28321 28323 28317 28328 28385
* 7816 6
* 7819 168
= 28388 7853
refl 28387
law 28390
subst 28389 6 7383 24885 28391
subst 28310 113 7816 7921 28312
subst 28294 28387 28319 28392 28393
subst 28294 28319 28317 28386 28394
subst 28318 28292 28317 28395 28312
+ 28315 28322
+ 6582 127
+ 28398 25121
= 28399 1
+ 64 112
+ 1 28401
+ 2856 28402
+ 4156 127
+ 5 28404
+ 6582 28405
= 28406 1
+ 2856 28401
+ 1 28408
+ 6582 28404
+ 5 28410
= 28411 8
+ 6582 4157
+ 4156 8368
= 28413 28414
spec 25301 64 25302
spec 28415 112 28416
refl 28409
law 28418
subst 28412 28408 28316 28417 28419
spec 25301 1 25302
spec 24333 28401 28421
subst 28407 28409 28317 28420 28422
+ 112 28322
+ 2856 28424
+ 127 25121
+ 6582 28426
= 28427 8368
= 28426 1
+ 112 64
+ 1 28430
+ 127 4156
+ 5 28432
= 28433 8
spec 7779 64 7780
refl 28431
law 28436
subst 28434 28430 28401 28435 28437
spec 7830 64 22902
subst 28429 28431 28402 28438 28439
refl 28425
law 28441
subst 28428 28424 28402 28440 28442
+ 28398 1
+ 6582 128
= 28444 28445
+ 2500 5
+ 28447 1
= 28448 25297
all 28449
spec 23 2856 3088
spec 28450 112 28451
spec 28446 28322 28452
subst 28400 28425 28403 28443 28453
subst 28400 28403 28317 28423 28454
+ 28315 26035
+ 28398 26440
= 28457 28444
= 26440 1
= 26440 59
subst 28460 6 7383 24885 28268
subst 28459 28329 28322 28379 28461
refl 28456
law 28463
subst 28458 26035 28322 28462 28464
= 28290 28277
= 28289 1
= 28289 7269
subst 28468 6 7383 24885 28307
subst 28467 28330 28315 28364 28469
refl 28274
law 28471
subst 28466 28214 28315 28470 28472
subst 28291 28456 28397 28465 28473
subst 28291 28397 28317 28455 28474
subst 28291 28317 28292 28396 28475
subst 28291 28292 28275 28314 28476
mp 28276 28288 28477
mp 28248 28273 28478
mp 6010 3088 28479
intro 28480
gen 28481
mp 116 3088 28482
intro 28483
dne 28484
intro 28485
intro 28486
gen 28487
gen 28488
gen 28489
mp 227 28247 28490
intro 28491
+ 5 193
= 28493 0
= 193 0
imp 28494 28495
imp 217 28496
all 28497
= 11038 0
imp 28499 1210
ind 217
mp 28500 28501 11057
= 9 0
nz 8
law 28504
s 18
= 28506 1
+ 17 6
= 1 28508
addS 5 1
law 28510
refl 28493
law 28512
subst 28509 28493 9 28511 28513
subst 28507 28493 0 3088 28514
mp 28503 28505 28515
intro 28516
dne 28517
intro 28518
intro 28519
gen 28520
mp 28498 28502 28521
gen 28522
mp 219 28492 28523
intro 28524
spec 11713 1 11714
mp 108 28526 3088
mp 187 28527 3088
mp 186 20179 28528
mp 204 28529 3088
mp 12223 12224 28530
intro 28531
dne 28532
intro 28533
intro 28534
gen 28535
gen 28536
mp 215 28525 28537
intro 28538
spec 1887 1 3088
= 14607 1
= 1 133
refl 135
law 28543
subst 28542 135 17 3088 28544
subst 6012 17 135 28545 6020
= 14607 128
+ 112 193
+ 127 6
= 1 28549
= 28549 1
+ 112 602
+ 127 7383
= 28553 1
+ 51 113
+ 51 7348
= 28556 602
refl 28555
law 28558
subst 28557 113 7816 7921 28559
+ 127 602
+ 51 128
= 28561 28562
spec 22894 51 22895
spec 28563 1 28564
subst 28554 28555 7817 28560 28565
= 28549 128
refl 28548
law 28568
subst 28567 193 602 24910 28569
subst 28551 28552 7817 28566 28570
subst 28550 28548 7817 28571 28569
+ 7754 1
+ 7756 5
= 28574 1
+ 7756 1
= 28576 28562
spec 9951 112 9952
spec 28577 1 28578
subst 28575 28555 7817 28560 28579
= 14607 13
refl 232
law 28582
subst 28581 231 7754 7801 28583
subst 28541 28573 7817 28580 28584
subst 28541 7817 28548 28572 28585
subst 28547 193 5 25589 28586
subst 28541 135 17 28546 28587
mp 233 28540 28588
intro 28589
mp 1889 3088 28590
intro 28591
gen 28592
mp 196 14005 28593
intro 28594
dne 28595
mp 236 3088 28596
intro 28597
= 112 113
= 1 7785
refl 10961
law 28601
subst 28600 10961 17 10965 28602
subst 28599 0 1 13178 28603
subst 12931 25 5 3088 28604
mp 37 3088 28605
intro 28606
dne 28607
mp 236 3088 28608
intro 28609
mp 192 28598 28610
intro 28611
dne 28612
mp 236 3088 28613
intro 28614
gen 28615
mp 107 3088 28616
intro 28617
dne 28618
intro 28619
intro 28620
gen 28621
gen 28622
mp 211 28539 28623
intro 28624
imp 1523 14497
all 28626
imp 206 28627
all 28628
imp 97 89
imp 28630 13938
all 28631
ind 206
mp 97 3088 13185
intro 28634
dne 28635
intro 28636
gen 28637
mp 28632 28633 28638
spec 175 1 3088
spec 174 17 28640
spec 6113 1 3088
= 346 6
imp 28643 89
all 28644
imp 28645 89
imp 1057 28646
spec 175 17 3088
spec 28647 1 28648
mp 121 28649 3088
subst 3295 193 5 25589 28650
mp 236 3088 28651
intro 28652
mp 848 28642 28653
mp 840 28641 28654
subst 26428 193 5 25589 28655
mp 13826 3088 28656
intro 28657
gen 28658
mp 196 14005 28659
intro 28660
dne 28661
mp 14497 3088 28662
intro 28663
spec 97 6 3088
subst 14556 0 1 13178 28665
mp 14497 3088 28666
intro 28667
mp 192 28664 28668
intro 28669
dne 28670
intro 28671
gen 28672
intro 28673
gen 28674
mp 28629 28639 28675
mp 207 28625 28676
intro 28677
imp 28495 89
= 6 193
imp 28680 89
all 28681
imp 28682 89
imp 28679 28683
imp 198 28684
all 28685
imp 1210 89
= 0 193
imp 28688 89
all 28689
imp 28690 89
imp 28687 28691
ind 198
mp 1210 3088 3190
intro 28694
dne 28695
intro 28696
mp 28692 28693 28697
= 193 193
spec 28681 1 3088
refl 193
law 28701
mp 28699 28700 28702
intro 28703
intro 28704
intro 28705
gen 28706
mp 28686 28698 28707
mp 199 28678 28708
intro 28709
spec 110 1 3088
spec 109 5 28711
subst 3107 5 1 3088 3159
mp 3995 28712 28713
mp 204 20180 28714
mp 12223 12224 28715
intro 28716
intro 28717
gen 28718
gen 28719
mp 190 28710 28720
intro 28721
nz 1
law 28723
= 28493 11046
+ 1 6
= 28726 11038
= 6 0
imp 28727 28728
+ 1 168
= 28730 13
= 168 5
imp 28731 28732
all 28733
spec 46 193 3088
spec 28734 0 28735
spec 28729 5 28736
= 28508 1
= 1 10961
refl 11046
law 28740
subst 28739 11046 5 15380 28741
subst 24854 5 11046 28742 3088
+ 17 7383
= 28744 1
+ 17 602
= 28746 24863
spec 22739 51 22740
spec 28747 1 28748
subst 28745 7884 24851 24861 28749
= 28508 25
subst 28751 193 602 24910 28513
subst 28738 7883 24851 28750 28752
subst 28738 24851 7 24890 28753
subst 28738 7 11046 28743 28754
mp 28725 28737 28755
mp 28495 28724 28756
mp 89 3088 28757
intro 28758
gen 28759
mp 179 3088 28760
intro 28761
dne 28762
intro 28763
gen 28764
mp 182 28722 28765
intro 28766
spec 26710 1 3088
+ 231 5
= 28769 193
= 1 135
refl 25
law 28772
subst 28771 25 5 3088 28773
subst 3107 5 25 28774 3159
= 28769 1
+ 51 42
s 25
s 135
= 1 28779
= 28779 1
+ 42 51
+ 5 112
+ 28783 51
= 28784 1
+ 1 10952
spec 7885 17 7887
+ 1 10957
+ 5 7777
= 28789 8
refl 28788
law 28791
subst 28790 10957 10952 10958 28792
+ 28783 1
= 28794 22737
spec 22 17 7897
spec 28795 51 28796
subst 28785 28788 28786 28793 28797
subst 28785 28786 28777 28787 28798
s 42
= 1 28784
+ 42 0
s 28802
+ 28783 0
s 28804
= 28805 193
add0 42
law 28807
refl 28803
law 28809
subst 28806 28802 42 28808 28810
addS 42 0
law 28812
subst 28785 28803 28800 28811 28813
refl 28782
law 28815
subst 28801 28782 28800 28814 28816
= 28779 193
spec 8430 1 8431
refl 28778
law 28820
subst 28818 25 42 28819 28821
subst 28781 28800 28782 28817 28822
subst 28781 28782 28777 28799 28823
subst 28780 28778 28777 28824 28821
+ 7754 5
= 28826 1
+ 51 135
= 28828 602
refl 24863
law 28830
subst 28829 25 42 28819 28831
= 28573 28555
spec 9951 17 9952
spec 28833 1 28834
subst 28827 24863 28777 28832 28835
= 28769 13
refl 169
law 28838
subst 28837 168 10952 10975 28839
subst 28776 24862 28777 28836 28840
subst 28776 28777 28778 28825 28841
subst 28770 25 5 28775 28842
mp 170 28768 28843
intro 28844
mp 26712 3088 28845
intro 28846
gen 28847
mp 107 3088 28848
intro 28849
dne 28850
intro 28851
gen 28852
gen 28853
mp 176 28767 28854
intro 28855
spec 130 1 3088
+ 113 5
= 28858 18
= 16546 113
= 7348 112
imp 28860 28861
= 20779 8
= 20778 5
imp 28863 28864
all 28865
spec 40 113 3088
spec 28866 17 28867
spec 28862 5 28868
+ 7348 17
= 28870 1
+ 1 28783
+ 133 5
= 1 28873
= 28873 1
+ 17 127
+ 28876 5
= 28877 1
+ 5 7816
spec 32 112 22755
+ 17 7348
= 28881 25
refl 22737
law 28883
subst 28882 113 7816 7921 28884
+ 28876 1
+ 17 128
= 28886 28887
spec 8373 112 8374
spec 28888 1 28889
subst 28878 22737 28879 28885 28890
subst 28878 28879 28872 28880 28891
= 28873 13
spec 7779 5 7780
refl 159
law 28895
subst 28893 135 28783 28894 28896
subst 28875 28794 28872 28892 28897
subst 28874 159 28872 28898 28896
+ 7816 5
+ 7819 17
= 28901 1
+ 1 135
+ 5 133
= 28904 8
refl 28903
law 28906
subst 28905 135 28783 28894 28907
spec 7896 5 7898
subst 28902 28903 28872 28908 28909
= 28870 42
refl 28858
law 28912
subst 28911 113 7816 7921 28913
subst 28871 28900 28872 28910 28914
subst 28871 28872 159 28899 28915
subst 28871 159 18 3088 28916
mp 28859 28869 28917
mp 114 28857 28918
intro 28919
mp 132 3088 28920
intro 28921
gen 28922
mp 162 3088 28923
intro 28924
dne 28925
intro 28926
gen 28927
gen 28928
gen 28929
mp 167 28856 28930
intro 28931
= 13555 146
imp 28933 89
all 28934
imp 28935 89
= 13567 6628
imp 28937 89
all 28938
imp 28939 89
+ 2856 7269
+ 6628 28941
= 28942 146
spec 28938 28941 3088
+ 6582 64
+ 13422 28945
= 28946 733
= 1 22337
refl 973
law 28949
subst 28948 973 127 3088 28950
subst 7719 127 973 28951 7741
* 22337 5
+ 6582 28953
+ 13422 28954
* 22337 1
= 28955 28956
subst 7720 113 17 3088 7738
subst 6012 17 113 28958 6020
= 28955 1
+ 2856 2500
+ 5937 28961
+ 64 28962
* 973 113
* 22337 7348
= 1 28965
= 28965 1
+ 5 242
* 28968 7816
+ 17 244
* 28970 7819
= 28971 1
+ 64 2856
+ 5937 2500
+ 28973 28974
+ 4156 6582
+ 555 5655
+ 28976 28977
= 28978 1
+ 2856 28974
+ 64 28980
+ 6582 28977
+ 4156 28982
= 28983 4157
+ 6582 22411
+ 555 8368
= 28985 28986
spec 25301 5937 25302
spec 28987 2500 28988
refl 28981
law 28990
subst 28984 28980 28962 28989 28991
+ 28976 1
= 28993 28414
spec 18580 2856 18581
spec 28994 28974 28995
subst 28979 28981 28963 28992 28996
* 5 7816
* 242 7816
+ 28998 28999
* 17 7819
* 244 7819
+ 29001 29002
= 29003 1
+ 28973 28999
+ 28976 29002
= 29006 28993
= 29002 1
+ 6284 6628
+ 6655 13422
= 29010 1
+ 5937 6628
+ 555 13422
= 29013 22411
refl 29012
law 29015
subst 29014 6628 2500 17467 29016
+ 1 13422
= 29010 29018
refl 29009
law 29020
subst 29019 6284 5937 17511 29021
subst 29011 29012 28974 29017 29022
* 244 8
+ 6655 7320
= 29024 29025
spec 8907 1 8908
spec 29026 112 29027
subst 29008 29009 28974 29023 29028
refl 29005
law 29030
subst 29007 28999 28974 29029 29031
+ 1 29002
= 29003 29033
= 29001 1
+ 59 2856
+ 69 6582
= 29037 8393
refl 29036
law 29039
subst 29038 59 64 12942 29040
spec 72 112 18109
subst 29035 29036 28973 29041 29042
refl 29000
law 29044
subst 29034 28998 28973 29043 29045
subst 29004 29005 28975 29032 29046
* 28970 1
+ 70 7320
= 29048 29049
spec 8417 242 8418
spec 29050 7816 29051
subst 28972 29000 28975 29047 29052
subst 28972 28975 28963 28997 29053
* 28968 113
* 28970 7348
= 29056 29048
refl 29055
law 29058
subst 29057 113 7816 7921 29059
* 1 7348
= 28965 29061
spec 5173 5 5174
refl 28964
law 29064
subst 29062 973 28968 29063 29065
subst 28967 29055 28969 29060 29066
subst 28967 28969 28963 29054 29067
subst 28966 28964 28963 29068 29065
+ 5937 2856
+ 64 29070
+ 2500 29071
+ 555 6582
+ 4156 29073
+ 5655 29074
= 29075 1
+ 2500 29070
+ 64 29077
+ 5655 29073
+ 4156 29079
= 29080 4157
= 29079 1
+ 2500 2856
+ 5937 29083
+ 5655 6582
+ 555 29085
= 29086 22411
+ 5655 1
+ 1 5655
= 29088 29089
spec 15 2500 3088
spec 29090 2856 29091
refl 29084
law 29093
subst 29087 29083 28961 29092 29094
+ 5655 22411
+ 555 29088
= 29096 29097
+ 8683 8
+ 8683 1
+ 5 29100
= 29099 29101
all 29102
spec 34 2500 3088
spec 29103 5937 29104
spec 29098 2856 29105
subst 29082 29084 28962 29095 29106
refl 29078
law 29108
subst 29081 29077 28962 29107 29109
+ 5655 4157
+ 4156 29088
= 29111 29112
spec 29103 64 29104
spec 29113 29070 29114
subst 29076 29078 28963 29110 29115
* 973 1
+ 2856 29117
+ 2500 29118
+ 5655 28954
= 29120 29088
= 28954 1
+ 64 5937
+ 2856 29123
+ 4156 555
+ 6582 29125
= 29126 1
+ 2856 5937
+ 64 29128
+ 6582 555
+ 4156 29130
= 29131 4157
spec 13474 5937 13475
refl 29129
law 29134
subst 29132 29128 29070 29133 29135
spec 28415 5937 28416
subst 29127 29129 29071 29136 29137
= 28954 8368
= 28953 1
* 28968 1
* 28970 5
= 29142 1
+ 59 6284
+ 69 6655
= 29145 1
+ 64 6284
+ 4156 6655
= 29148 4157
refl 29147
law 29150
subst 29149 6284 5937 17511 29151
= 29145 18123
refl 29144
law 29154
subst 29153 59 64 12942 29155
subst 29146 29147 29123 29152 29156
spec 29050 1 29051
subst 29143 29144 29123 29157 29158
= 28953 64
refl 29117
law 29161
subst 29160 973 28968 29063 29162
subst 29140 29141 29123 29159 29163
refl 29118
law 29165
subst 29139 29117 29123 29164 29166
subst 29122 29124 29071 29138 29167
refl 29119
law 29169
subst 29121 29118 29071 29168 29170
+ 1 28954
= 28955 29172
+ 6628 29118
refl 29174
law 29175
subst 29173 6628 2500 17467 29176
subst 28960 29119 29072 29171 29177
subst 28960 29072 28963 29116 29178
subst 28960 28963 28964 29069 29179
subst 28957 113 17 28959 29180
subst 28947 973 127 28952 29181
mp 28943 28944 29182
intro 29183
mp 28940 3088 29184
intro 29185
gen 29186
mp 116 3088 29187
intro 29188
dne 29189
mp 28936 3088 29190
intro 29191
gen 29192
mp 131 3088 29193
intro 29194
dne 29195
intro 29196
intro 29197
gen 29198
gen 29199
gen 29200
gen 29201
mp 158 28932 29202
intro 29203
+ 243 1
= 29205 133
imp 29206 89
all 29207
imp 29208 89
+ 6679 1
= 29210 243
imp 29211 89
all 29212
imp 29213 89
+ 243 8
= 29215 133
spec 29212 8 3088
+ 6679 18
= 29218 7816
+ 22337 1
= 29218 29220
= 29218 1
+ 112 242
+ 5 29223
+ 1 29224
+ 973 113
+ 22337 7348
= 1 29227
= 29227 1
+ 28968 7816
+ 28970 7819
= 29231 1
+ 1 29223
+ 5 29233
spec 32 29223 22755
+ 242 7816
+ 5 29236
+ 244 7819
+ 17 29238
= 29239 25
= 29238 1
+ 1 243
+ 5 6679
= 29243 8
spec 5173 112 5174
refl 29242
law 29246
subst 29244 243 29223 29245 29247
spec 16239 1 16240
spec 9892 112 29249
subst 29241 29242 29233 29248 29250
refl 29237
law 29252
subst 29240 29236 29233 29251 29253
+ 28970 1
+ 17 1313
= 29255 29256
spec 8373 242 8374
spec 29257 7816 29258
subst 29232 29237 29234 29254 29259
subst 29232 29234 29225 29235 29260
+ 28968 113
+ 28970 7348
= 29263 29255
refl 29262
law 29265
subst 29264 113 7816 7921 29266
+ 1 7348
= 29227 29268
refl 29226
law 29270
subst 29269 973 28968 29063 29271
subst 29229 29262 29230 29267 29272
subst 29229 29230 29225 29261 29273
subst 29228 29226 29225 29274 29271
+ 29223 13
+ 127 244
+ 29277 6105
= 29278 1
+ 1 28968
+ 112 29280
+ 5 28970
+ 127 29282
= 29283 1
+ 112 28968
+ 1 29285
+ 127 28970
+ 5 29287
= 29288 8
+ 127 25
= 29290 28887
spec 22894 5 22895
spec 29291 242 29292
refl 29286
law 29294
subst 29289 29285 29224 29293 29295
spec 7830 28968 22902
subst 29284 29286 29225 29296 29297
+ 242 13
+ 112 29299
+ 244 6105
+ 127 29301
= 29302 128
= 29301 1
+ 1 973
+ 5 22337
= 29306 8
refl 29305
law 29308
subst 29307 973 28968 29063 29309
spec 9892 5 29249
subst 29304 29305 29280 29310 29311
refl 29300
law 29313
subst 29303 29299 29280 29312 29314
+ 29277 1
+ 127 1313
= 29316 29317
+ 973 1
= 29319 22891
all 29320
spec 23 112 3088
spec 29321 242 29322
spec 29318 13 29323
subst 29279 29300 29281 29315 29324
subst 29279 29281 29225 29298 29325
+ 29223 8
+ 29277 18
= 29328 29316
refl 29327
law 29330
subst 29329 8 13 22697 29331
+ 1 18
= 29218 29333
refl 29215
law 29335
subst 29334 243 29223 29245 29336
subst 29222 29327 29276 29332 29337
subst 29222 29276 29225 29326 29338
subst 29222 29225 29226 29275 29339
subst 29221 113 17 28959 29340
subst 29219 973 127 28952 29341
mp 29216 29217 29342
intro 29343
mp 29214 3088 29344
intro 29345
gen 29346
mp 116 3088 29347
intro 29348
dne 29349
mp 29209 3088 29350
intro 29351
gen 29352
mp 131 3088 29353
intro 29354
dne 29355
intro 29356
intro 29357
gen 29358
gen 29359
gen 29360
gen 29361
mp 145 29204 29362
intro 29363
= 7828 17
spec 26623 8 3088
+ 242 18
= 29367 1
= 29367 13
= 1 20778
subst 29370 7348 112 3088 20891
subst 5421 112 7348 29371 5622
+ 1 7819
+ 20778 5
= 1 29374
= 29374 1
+ 21051 5
= 29377 1
+ 5 7778
spec 32 127 22755
+ 17 973
= 29381 25
spec 18560 1 18561
refl 7829
law 29384
subst 29382 128 7778 29383 29385
+ 21051 1
+ 17 2323
= 29387 29388
spec 8373 127 8374
spec 29389 1 29390
subst 29378 7829 29379 29386 29391
subst 29378 29379 29373 29380 29392
= 29374 13
spec 18560 5 18561
refl 16546
law 29396
subst 29394 7348 7819 29395 29397
subst 29376 7895 29373 29393 29398
subst 29375 16546 29373 29399 29397
+ 127 13
+ 242 6105
= 29402 1
+ 5 20778
= 29404 8
refl 29268
law 29406
subst 29405 7348 7819 29395 29407
spec 9893 1 9894
spec 22893 5 29409
subst 29403 29268 29373 29408 29410
= 29367 2323
refl 7828
law 29413
subst 29412 8 13 22697 29414
subst 29368 29401 29373 29411 29415
subst 29368 29373 16546 29400 29416
subst 29369 7348 112 29372 29417
subst 29368 113 17 28959 29418
mp 29365 29366 29419
intro 29420
mp 26625 3088 29421
intro 29422
gen 29423
mp 116 3088 29424
intro 29425
dne 29426
mp 22016 3088 29427
intro 29428
gen 29429
mp 116 3088 29430
intro 29431
dne 29432
intro 29433
intro 29434
gen 29435
gen 29436
gen 29437
mp 126 29364 29438
intro 29439
spec 106 0 3088
= 10961 1
subst 29442 5 1 3088 15380
mp 11047 29441 29443
intro 29444
intro 29445
gen 29446
gen 29447
mp 111 29440 29448
intro 29449
= 12200 193
spec 100 51 3088
= 1 6
subst 29453 193 602 24910 28702
subst 24898 602 193 29454 24896
mp 29451 29452 29455
intro 29456
gen 29457
mp 103 29450 29458
intro 29459
spec 95 1 3088
spec 3 1 3088
mp 3 29461 29462
intro 29463
gen 29464
mp 98 29460 29465
intro 29466
= 11038 1
spec 90 0 3088
mp 29468 29469 11053
intro 29470
gen 29471
mp 93 29467 29472
intro 29473
* 69 193
* 17 221
= 29475 29476
imp 84 29477
all 29478
* 5 10984
= 1273 29480
ind 84
* 5 0
= 13370 70
= 1 29483
mul0 1
law 29486
refl 10984
law 29488
subst 29485 10984 0 29487 29489
refl 29483
law 29491
subst 29484 0 10984 29490 29492
= 1 13370
mul0 5
law 29495
subst 29494 29483 0 29496 29492
subst 3181 29483 29480 29493 29497
mul0 59
law 29499
subst 12935 0 29480 29498 29500
mp 29481 29482 29501
* 870 6
= 29503 1
+ 82 69
* 870 5
+ 29506 870
= 29507 1
+ 83 69
+ 25512 870
= 29510 1
+ 59 5
* 17 29512
+ 69 17
* 112 29514
= 29515 814
= 1 28295
mulS 5 1
law 29518
refl 221
law 29520
subst 29517 221 29512 29519 29521
refl 29513
law 29523
subst 29516 29512 221 29522 29524
= 1 29515
+ 69 1
* 112 29527
+ 25512 814
= 29528 29529
spec 7272 59 7273
spec 29530 5 29531
subst 29526 29513 29509 29532 29524
subst 29511 29513 29476 29525 29533
= 29507 24665
refl 29505
law 29536
subst 29535 82 83 3088 29537
subst 29508 29509 29476 29534 29538
mulS 69 1
law 29540
subst 29504 29505 29476 29539 29541
intro 29542
gen 29543
mp 29479 29502 29544
gen 29545
gen 29546
mp 87 29474 29547
intro 29548
* 7712 5
= 29550 1
* 1 18
* 5 7712
= 29553 1
+ 7217 64
+ 2856 4156
= 29556 1
+ 70 64
+ 148 4156
= 29559 7695
spec 66 1 3088
spec 65 5 29561
refl 29558
law 29563
subst 29560 64 59 29562 29564
= 29556 28373
spec 65 17 29561
refl 29555
law 29568
subst 29566 7217 70 29567 29569
subst 29557 29558 77 29565 29570
* 5 113
+ 2856 59
= 29572 29573
spec 73 17 7294
spec 29574 5 29575
subst 29554 29555 77 29571 29576
* 7712 1
* 1 7712
= 29578 29579
spec 66 18 3088
spec 29580 1 29581
subst 29551 29552 77 29577 29582
gen 29583
gen 29584
gen 29585
mp 81 29549 29586
intro 29587
* 17 28493
+ 69 220
= 29589 29590
imp 72 29591
all 29592
* 5 11038
+ 59 29483
= 29594 29595
ind 72
* 17 11046
= 29598 1
= 69 1
+ 59 0
+ 69 0
= 29602 29527
refl 29601
law 29604
subst 29603 0 29483 29497 29605
= 1 29602
add0 59
law 29608
subst 29607 29601 59 29609 29605
subst 29600 29601 29595 29606 29610
= 29598 70
refl 29594
law 29613
subst 29612 11038 1 11053 29614
subst 29599 59 29595 29611 29615
mp 29596 29597 29616
* 112 28508
= 29618 1
* 17 9
* 112 28506
= 29621 1
+ 68 17
* 112 18
+ 29624 112
= 29625 1
+ 71 17
+ 870 148
+ 29628 112
= 29629 1
+ 70 17
+ 69 29631
+ 148 112
+ 870 29633
= 29634 5255
mulS 17 1
law 29636
subst 28215 220 29631 29637 28217
refl 29632
law 29639
subst 29635 29631 220 29638 29640
+ 29628 1
+ 870 7695
= 29642 29643
+ 6267 5
+ 29645 1
+ 6267 8
= 29646 29647
all 29648
spec 23 69 3088
spec 29649 70 29650
spec 29644 17 29651
subst 29630 29632 29590 29641 29652
= 29625 7816
refl 29623
law 29655
subst 29654 68 71 3088 29656
subst 29626 29627 29590 29653 29657
mulS 17 8
law 29659
subst 29622 29623 29590 29658 29660
= 29618 814
refl 29589
law 29663
subst 29662 28493 9 28511 29664
subst 29619 29620 29590 29661 29665
intro 29666
gen 29667
mp 29593 29617 29668
gen 29669
gen 29670
mp 75 29588 29671
intro 29672
= 221 27175
imp 65 29674
all 29675
= 10984 48
ind 65
= 29483 1
subst 29679 0 48 8543 29487
mp 29677 29678 29680
= 28295 1
= 29514 1
+ 64 5
= 1 20451
spec 62 1 3088
spec 61 5 29686
refl 27175
law 29688
subst 29685 27175 29684 29687 29689
= 29514 42
refl 29512
law 29692
subst 29691 59 64 3088 29693
subst 29683 29684 27175 29690 29694
subst 29682 29512 27175 29695 29519
intro 29696
gen 29697
mp 29676 29681 29698
gen 29699
mp 67 29673 29700
intro 29701
* 6 193
+ 221 193
= 29703 29704
imp 61 29705
all 29706
+ 10984 0
= 27315 29708
ind 61
= 27319 1
+ 29483 0
= 1 29712
add0 10984
law 29714
refl 29708
law 29716
subst 29713 29708 10984 29715 29717
subst 3181 10984 29708 29718 29490
subst 29711 0 29708 29719 27323
mp 29709 29710 29720
* 168 6
= 29722 1
+ 283 168
= 29724 1
+ 60 6
+ 69 5
+ 29727 168
= 29728 1
+ 60 5
s 29730
+ 29727 17
s 29732
= 29733 1
+ 29512 1
s 29735
+ 29514 5
s 29737
= 29738 1
+ 29512 193
+ 29514 6
= 29741 28726
refl 29740
law 29743
subst 29742 29512 221 29522 29744
= 1 29741
addS 29512 1
law 29747
subst 29746 29740 29736 29748 29744
subst 29739 29740 29704 29745 29749
= 29733 193
+ 29727 1
+ 29527 5
= 29752 29753
+ 956 1
+ 5255 5
= 29755 29756
all 29757
spec 29 59 3088
spec 29758 1 29759
spec 29754 5 29760
refl 29731
law 29762
subst 29751 29730 29735 29761 29763
subst 29734 29736 29704 29750 29764
addS 60 5
law 29766
subst 29729 29731 29704 29765 29767
= 29724 28730
subst 29769 58 60 3088 27439
subst 29725 29726 29704 29768 29770
mulS 6 1
law 29772
subst 29723 27437 29704 29771 29773
intro 29774
gen 29775
mp 29707 29721 29776
gen 29777
mp 63 29702 29778
intro 29779
* 51 193
= 29781 193
imp 56 29782
all 29783
* 51 0
= 29785 0
ind 56
mul0 51
law 29788
mp 29786 29787 29789
* 51 6
= 29791 1
+ 55 51
+ 248 51
= 29794 1
+ 55 0
s 29796
+ 248 0
s 29798
= 29799 1
s 55
= 249 193
refl 29801
law 29803
subst 29802 55 1 3088 29804
= 29799 193
add0 55
law 29807
refl 29797
law 29809
subst 29806 29796 55 29808 29810
subst 29800 29801 193 29805 29811
addS 55 0
law 29813
subst 29795 29797 193 29812 29814
mulS 51 1
law 29816
subst 29792 29793 193 29815 29817
intro 29818
gen 29819
mp 29784 29790 29820
mp 57 29780 29821
intro 29822
= 7283 1
+ 10984 1
+ 29483 5
= 29826 1
= 29826 13
refl 29825
law 29829
subst 29828 10984 0 29487 29830
subst 29827 2 1 29462 29831
mulS 1 0
law 29833
subst 29824 29825 1 29832 29834
gen 29835
mp 54 29823 29836
intro 29837
* 0 193
= 29839 0
imp 49 29840
all 29841
* 0 0
= 29843 0
ind 49
mul0 0
law 29846
mp 29844 29845 29847
* 0 6
= 29849 1
+ 48 0
+ 8505 0
= 29852 1
add0 48
law 29854
subst 29853 48 0 3088 29855
mulS 0 1
law 29857
subst 29850 29851 0 29856 29858
intro 29859
gen 29860
mp 29842 29848 29861
mp 50 29838 29862
intro 29863
= 113 25
imp 29865 6010
= 128 8
imp 29867 28228
all 29868
spec 40 17 3088
spec 29869 5 29870
spec 29866 1 29871
= 135 1
= 28783 1
subst 29874 13 8 6119 3088
subst 29873 42 8 29875 28819
mp 36 29872 29876
intro 29877
gen 29878
gen 29879
gen 29880
mp 47 29864 29881
intro 29882
+ 17 193
= 29884 28493
imp 29885 37
imp 38 29886
all 29887
= 11046 11038
imp 29889 104
ind 38
subst 29442 11038 1 11053 3088
subst 3991 11046 1 29892 28742
intro 29893
mp 29890 29891 29894
= 28778 9
inj 25 8
law 29897
+ 112 6
= 29899 1
subst 29900 28493 9 28511 3088
= 1 29899
addS 17 1
law 29903
refl 29884
law 29905
subst 29902 29884 28778 29904 29906
subst 28781 29884 9 29901 29907
mp 29896 29898 29908
mp 36 3088 29909
intro 29910
intro 29911
gen 29912
mp 29888 29895 29913
gen 29914
gen 29915
mp 41 29883 29916
intro 29917
+ 112 18
= 29919 1
+ 7712 5
= 29921 1
+ 6105 1
+ 8361 1
= 29924 23148
spec 8373 17 8374
spec 29925 1 29926
= 29921 13
refl 19
law 29929
subst 29928 18 6105 8432 29930
subst 29922 29923 31 29927 29931
= 1 29921
+ 7712 1
= 29934 23147
spec 16548 5 16549
spec 29935 1 29936
subst 29933 19 20 29937 29930
subst 29920 19 31 29932 29938
gen 29939
gen 29940
gen 29941
mp 35 29918 29942
intro 29943
+ 17 13
+ 135 17
= 1 29946
spec 16548 1 16549
spec 8372 5 29948
refl 26
law 29950
subst 29947 26 29945 29949 29951
= 29919 113
refl 20
law 29954
subst 29953 8 13 22697 29955
subst 29920 29945 26 29952 29956
subst 29922 20 26 29957 29937
gen 29958
gen 29959
gen 29960
mp 30 29944 29961
intro 29962
+ 18 193
+ 17 28493
= 29964 29965
imp 21 29966
all 29967
+ 8 0
+ 5 11038
= 29969 29970
ind 21
+ 18 0
= 29973 1
= 18 25
= 1 11046
refl 11038
law 29977
subst 29976 11038 1 11053 29978
subst 29975 1 11038 29979 15034
add0 8
law 29981
subst 29974 8 29970 29980 29982
mp 29971 29972 29983
+ 7712 6
= 29985 1
s 19
s 29921
= 29988 1
s 20
s 29919
= 29991 1
+ 17 9
+ 112 28506
= 29994 113
refl 29993
law 29996
subst 29995 9 28493 28514 29997
= 1 29994
addS 17 8
law 30000
subst 29999 29993 29990 30001 29997
subst 29992 29993 29965 29998 30002
= 29988 193
refl 29987
law 30005
subst 30004 19 20 3088 30006
subst 29989 29990 29965 30003 30007
addS 18 1
law 30009
subst 29986 29987 29965 30008 30010
intro 30011
gen 30012
mp 29968 29984 30013
gen 30014
gen 30015
mp 24 29963 30016
intro 30017
= 28493 24846
imp 14 30019
all 30020
= 11038 2
ind 14
= 1 19879
refl 2
law 30025
subst 30024 2 1 29462 30026
subst 11047 1 2 30027 11053
mp 30022 30023 30028
s 13
= 1 24849
spec 11 1 3088
spec 10 5 30032
subst 30031 24846 30030 30033 24912
= 28506 193
refl 9
law 30036
subst 30035 8 13 3088 30037
subst 28507 30030 24846 30034 30038
subst 28738 9 24846 30039 28511
intro 30040
gen 30041
mp 30021 30029 30042
gen 30043
mp 16 30018 30044
intro 30045
+ 6 193
s 28493
= 30047 30048
imp 10 30049
all 30050
+ 193 0
= 30052 24899
ind 10
+ 6 0
= 30055 1
subst 28680 1 11038 29979 28702
add0 193
law 30058
subst 30056 193 24899 30057 30059
mp 30053 30054 30060
+ 168 6
= 30062 1
s 7
s 24852
= 30065 1
s 9
s 28506
= 30068 193
refl 30067
law 30070
subst 30069 9 28493 28514 30071
= 30065 193
refl 30064
law 30074
subst 30073 7 9 3088 30075
subst 30066 30067 30048 30072 30076
addS 6 1
law 30078
subst 30063 30064 30048 30077 30079
intro 30080
gen 30081
mp 30051 30061 30082
gen 30083
mp 12 30046 30084
intro 30085
+ 0 193
= 30087 193
imp 3 30088
all 30089
+ 0 0
= 30091 0
ind 3
mp 30092 30093 15097
+ 0 6
= 30095 1
s 2
s 19879
= 30098 193
refl 30097
law 30100
subst 30099 2 1 3088 30101
addS 0 1
law 30103
subst 30096 30097 193 30102 30104
intro 30105
gen 30106
mp 30090 30094 30107
mp 4 30086 30108"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 8
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 5
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 2
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 8 result12
    (link Peanis.Theory.pa target part12.rest 3 result13
    (link Peanis.Theory.pa target part13.rest 1 result14
    (link Peanis.Theory.pa target part14.rest 5 result15
    (link Peanis.Theory.pa target part15.rest 2 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))))))))) :=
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
