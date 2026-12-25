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
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
z
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
v n6
+ 19 4
v n7
= 20 21
s 11
s 23
+ 24 2
* 23 10
s 26
= 25 27
imp 28 6
all 29
imp 30 6
v n2
* 2 27
+ 33 23
= 32 34
imp 35 6
all 36
imp 37 6
imp 38 6
imp 31 39
imp 40 6
s 32
+ 42 2
v n12
= 43 44
imp 45 6
all 46
imp 47 6
s 10
+ 49 2
* 42 4
s 51
= 50 52
imp 53 6
all 54
imp 55 6
* 2 52
+ 57 10
= 0 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 56 63
imp 64 6
* 42 10
s 66
+ 67 2
s 42
* 69 4
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 66
= 0 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 65 84
imp 48 85
all 86
all 87
v n5
s 89
+ 90 2
v n10
s 92
* 93 10
s 94
= 91 95
imp 96 6
all 97
imp 98 6
* 2 95
+ 100 89
= 32 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 99 106
imp 107 6
imp 108 6
imp 88 109
imp 110 6
imp 111 6
imp 41 112
imp 113 6
imp 114 6
all 115
imp 116 6
imp 117 6
all 118
imp 119 6
v n11
= 43 121
imp 122 6
all 123
imp 124 6
imp 125 85
all 126
all 127
v n9
s 129
* 130 10
s 131
= 3 132
imp 133 6
all 134
imp 135 6
* 2 132
+ 137 0
= 32 138
imp 139 6
all 140
imp 141 6
imp 142 6
imp 136 143
imp 144 6
imp 145 6
imp 128 146
imp 147 6
imp 148 6
imp 41 149
imp 150 6
imp 151 6
all 152
imp 153 6
imp 154 6
all 155
imp 156 6
v n8
= 43 158
imp 159 6
all 160
imp 161 6
imp 162 85
all 163
all 164
s 4
+ 166 2
s 19
* 168 10
s 169
= 167 170
imp 171 6
all 172
imp 173 6
* 2 170
+ 175 4
= 32 176
imp 177 6
all 178
imp 179 6
imp 180 6
imp 174 181
imp 182 6
imp 183 6
imp 165 184
imp 185 6
imp 186 6
imp 41 187
imp 188 6
imp 189 6
all 190
imp 191 6
imp 192 6
all 193
imp 194 6
* 10 2
* 196 89
= 197 32
imp 198 6
imp 195 199
imp 200 6
imp 201 6
imp 157 202
imp 203 6
imp 204 6
imp 120 205
imp 206 6
imp 207 6
imp 22 208
imp 209 6
imp 210 6
all 211
imp 212 6
imp 213 6
all 214
imp 215 6
imp 216 6
all 217
imp 218 6
imp 219 6
all 220
imp 221 6
imp 18 222
imp 223 6
imp 13 224
imp 225 6
= 43 21
imp 227 6
all 228
imp 229 6
* 10 158
s 231
+ 232 2
= 233 71
imp 234 6
all 235
imp 236 6
+ 76 231
= 0 238
imp 239 6
all 240
imp 241 6
imp 242 6
imp 237 243
imp 244 6
imp 65 245
imp 230 246
all 247
all 248
* 90 10
s 250
= 167 251
imp 252 6
all 253
imp 254 6
* 2 251
+ 256 4
= 32 257
imp 258 6
all 259
imp 260 6
imp 261 6
imp 255 262
imp 263 6
imp 264 6
imp 249 265
imp 266 6
imp 267 6
imp 41 268
imp 269 6
imp 270 6
all 271
imp 272 6
imp 273 6
all 274
imp 275 6
+ 32 2
= 277 10
imp 278 6
all 279
imp 280 6
imp 276 281
imp 226 282
all 283
all 284
all 285
all 286"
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
* 168 5
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 112 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 173 108
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 112
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 121 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 112
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 127
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 197
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 112 17
* 419 59
* 148 70
= 420 421
all 422
all 423
all 424
all 425
= 302 127
imp 427 89
all 428
imp 429 89
= 8 127
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 112
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 168 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 112
imp 484 89
all 485
imp 486 89
imp 204 487
imp 315 488
all 489
= 7 112
imp 491 89
all 492
imp 493 89
* 6 127
s 495
* 496 1
* 369 127
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 169 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 112
imp 561 89
all 562
imp 563 89
= 59 127
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 169 435
imp 579 89
all 580
imp 581 89
v n6
* 168 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 112 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 200 450
all 629
all 630
s 127
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 540 696
all 697
all 698
all 699
all 700
all 701
= 128 5
imp 703 89
all 704
imp 705 89
* 168 127
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 112 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 112
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 169 583
imp 751 89
all 752
imp 753 89
* 168 590
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 266
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 168 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 599
imp 582 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 286
all 849
all 850
* 632 112
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 247 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
= 0 0
imp 186 890
+ 127 112
= 892 435
v n10
= 169 894
imp 895 89
all 896
imp 897 89
imp 898 286
all 899
all 900
+ 634 1
s 761
* 903 5
s 904
= 902 905
imp 906 89
all 907
imp 908 89
* 1 905
+ 910 435
= 17 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 909 916
imp 917 89
imp 918 89
imp 901 919
imp 920 89
imp 921 89
imp 247 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
= 169 794
imp 931 89
all 932
imp 933 89
imp 934 286
all 935
all 936
s 590
* 938 5
s 939
= 633 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 127
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 937 954
imp 955 89
imp 956 89
imp 247 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
= 169 761
imp 966 89
all 967
imp 968 89
imp 969 286
all 970
all 971
* 844 5
s 973
= 736 974
imp 975 89
all 976
imp 977 89
* 1 974
+ 979 112
= 17 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 978 985
imp 986 89
imp 987 89
imp 972 988
imp 989 89
imp 990 89
imp 247 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
* 59 0
= 1000 17
imp 1001 89
imp 999 1002
imp 1003 89
imp 1004 89
imp 965 1005
imp 1006 89
imp 1007 89
imp 930 1008
imp 1009 89
imp 1010 89
imp 893 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 204 1025
imp 1026 89
imp 891 1027
imp 1028 89
imp 186 1029
all 1030
all 1031
+ 435 112
= 1033 583
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 286
all 1040
all 1041
s 794
* 1043 5
s 1044
= 902 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 435
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1049 1056
imp 1057 89
imp 1058 89
imp 1042 1059
imp 1060 89
imp 1061 89
imp 247 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 633 905
imp 1071 89
all 1072
imp 1073 89
+ 910 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 901 1083
imp 1084 89
imp 1085 89
imp 247 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 938 1
= 1097 583
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 583 1
= 1104 590
imp 1105 89
all 1106
imp 1107 89
+ 794 112
= 1109 894
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 286
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 902 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 435
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
imp 1135 89
imp 1118 1136
imp 1137 89
imp 1138 89
imp 247 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
v n14
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 286
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 633 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 127
= 17 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
imp 1155 1173
imp 1174 89
imp 1175 89
imp 247 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 761
= 1185 17
imp 1186 89
imp 999 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 1192 89
imp 1147 1193
imp 1194 89
imp 1195 89
imp 1110 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1108 1210
imp 1211 89
imp 1103 1212
imp 1213 89
imp 1096 1214
imp 999 1215
imp 1094 1216
imp 1070 1217
imp 1034 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
= 7 0
imp 1227 89
all 1228
imp 1229 89
= 51 0
imp 1230 1231
+ 0 112
= 1233 127
= 902 940
imp 1235 89
all 1236
imp 1237 89
+ 945 435
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 937 1247
imp 1248 89
imp 1249 89
imp 247 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 633 234
imp 1259 89
all 1260
imp 1261 89
+ 239 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 289 1271
imp 1272 89
imp 1273 89
imp 247 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
* 59 51
= 1283 17
imp 1284 89
imp 999 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 1290 89
imp 1258 1291
imp 1292 89
imp 1293 89
imp 1234 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 97 1308
imp 1309 89
imp 1232 1310
imp 1311 89
all 1312
imp 186 89
imp 1314 204
all 1315
all 1316
= 736 234
imp 1318 89
all 1319
imp 1320 89
+ 239 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 289 1330
imp 1331 89
imp 1332 89
imp 247 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
= 1 51
imp 1341 1342
all 1343
= 736 857
imp 1345 89
all 1346
imp 1347 89
+ 862 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 851 1357
imp 1358 89
imp 1359 89
imp 247 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 590
imp 1369 89
all 1370
imp 1371 89
imp 1372 286
all 1373
all 1374
* 634 5
s 1376
= 736 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 112
= 17 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 1390 89
imp 1375 1391
imp 1392 89
imp 1393 89
imp 247 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
* 168 1
= 5 1403
imp 1404 89
imp 1402 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1368 1410
all 1411
all 1412
= 633 1377
imp 1414 89
all 1415
imp 1416 89
+ 1382 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1375 1426
imp 1427 89
imp 1428 89
imp 247 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1402 104
imp 1437 1438
all 1439
all 1440
all 1441
imp 999 1096
imp 1094 1443
imp 1070 1444
imp 1034 1445
imp 1214 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
+ 369 17
= 1455 127
= 902 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 435
imp 1463 89
all 1464
imp 1465 89
+ 590 112
= 1467 761
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 286
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 902 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 435
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 89
imp 1475 1492
imp 1493 89
imp 1494 89
imp 247 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 169 1156
imp 1504 89
all 1505
imp 1506 89
imp 1507 286
all 1508
all 1509
s 894
* 1511 5
s 1512
= 633 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 127
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1510 1527
imp 1528 89
imp 1529 89
imp 247 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 435
= 1539 17
imp 1540 89
imp 999 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1545 89
imp 1546 89
imp 1503 1547
imp 1548 89
imp 1549 89
imp 1468 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1466 1564
imp 1565 89
imp 1462 1566
imp 1567 89
= 902 632
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 633 435
imp 1574 89
all 1575
imp 1576 89
+ 938 112
= 1578 761
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 286
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 633 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 127
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 1602 89
imp 1586 1603
imp 1604 89
imp 1605 89
imp 247 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 999 1615
imp 1616 89
imp 1617 89
imp 1614 1618
imp 1619 89
imp 1620 89
imp 1503 1621
imp 1622 89
imp 1623 89
imp 1579 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1577 1638
imp 1639 89
imp 1573 1640
imp 1641 89
s 634
+ 1643 1
= 1644 632
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 903
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 286
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 902 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 435
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1657 1674
imp 1675 89
imp 1676 89
imp 247 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 435 127
* 59 1686
= 1687 17
imp 1688 89
imp 999 1689
imp 1690 89
imp 1691 89
imp 1614 1692
imp 1693 89
imp 1694 89
imp 1685 1695
imp 1696 89
imp 1697 89
imp 1650 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 638 1712
imp 1713 89
imp 1649 1714
imp 1715 89
imp 1642 1716
imp 1568 1717
imp 1456 1718
all 1719
all 1720
all 1721
all 1722
all 1723
imp 843 315
all 1725
all 1726
= 736 17
imp 1728 89
all 1729
imp 1730 89
imp 1731 191
imp 1094 1618
imp 1733 89
imp 1734 89
imp 1070 1735
imp 1736 89
imp 1737 89
imp 1034 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 446 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 633 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 583 112
= 1771 590
= 902 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 435
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1510 1785
imp 1786 89
imp 1787 89
imp 247 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 633 1045
imp 1797 89
all 1798
imp 1799 89
+ 1050 127
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 1808 89
imp 1042 1809
imp 1810 89
imp 1811 89
imp 247 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 1544
imp 1821 89
imp 1822 89
imp 1796 1823
imp 1824 89
imp 1825 89
imp 1772 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1770 1840
imp 1841 89
imp 1766 1842
imp 1843 89
imp 1765 191
imp 1820 1618
imp 1846 89
imp 1847 89
imp 1796 1848
imp 1849 89
imp 1850 89
imp 1772 1851
imp 1852 89
imp 1853 89
all 1854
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
imp 1770 1865
imp 1866 89
imp 1845 1867
imp 1868 89
imp 1869 104
imp 1844 1870
all 1871
all 1872
all 1873
all 1874
imp 180 1231
= 892 127
imp 965 1288
imp 1878 89
imp 1879 89
imp 1258 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 92 1897
imp 1898 89
imp 1876 1899
imp 1900 89
all 1901
= 633 369
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 736 127
imp 1908 89
all 1909
imp 1910 89
+ 844 112
= 1912 590
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 286
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 633 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 127
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 1920 1937
imp 1938 89
imp 1939 89
imp 247 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1618
imp 1949 89
imp 1950 89
imp 1796 1951
imp 1952 89
imp 1953 89
imp 1913 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1911 1968
imp 1969 89
imp 1907 1970
imp 1971 89
+ 855 1
= 1973 369
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 736 632
imp 1979 89
all 1980
imp 1981 89
= 1912 938
= 902 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 435
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1586 1996
imp 1997 89
imp 1998 89
imp 247 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1948 1692
imp 2008 89
imp 2009 89
imp 2007 2010
imp 2011 89
imp 2012 89
imp 1983 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1982 2027
imp 2028 89
imp 1978 2029
imp 2030 89
imp 1972 2031
imp 1844 2032
all 2033
all 2034
all 2035
all 2036
imp 1756 89
all 2038
imp 2039 89
all 2040
all 2041
= 633 974
imp 2043 89
all 2044
imp 2045 89
+ 979 127
= 17 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2046 2052
imp 2053 89
imp 2054 89
imp 972 2055
imp 2056 89
imp 2057 89
imp 247 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 1460 191
imp 1538 1618
imp 2068 89
imp 2069 89
imp 1503 2070
imp 2071 89
imp 2072 89
imp 1468 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 1466 2087
imp 2088 89
imp 2067 2089
imp 2090 89
= 17 59
imp 2092 89
imp 2091 2093
imp 2094 89
imp 2095 89
imp 2066 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
all 2107
all 2108
imp 1101 191
imp 1184 1618
imp 2111 89
imp 2112 89
imp 1147 2113
imp 2114 89
imp 2115 89
imp 1110 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 1108 2130
imp 2131 89
imp 2110 2132
imp 2133 89
= 127 59
imp 2135 89
imp 2134 2136
imp 2137 89
imp 2138 89
imp 1094 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2091 2092
imp 2066 2148
imp 2147 2149
all 2150
all 2151
all 2152
all 2153
all 2154
+ 844 1
= 2156 435
imp 2157 89
all 2158
imp 2159 89
imp 2160 191
+ 435 1
= 2162 583
imp 2163 89
all 2164
imp 2165 89
+ 761 112
= 2167 794
= 902 1159
imp 2169 89
all 2170
imp 2171 89
+ 1164 435
= 17 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 2172 2178
imp 2179 89
imp 2180 89
imp 1155 2181
imp 2182 89
imp 2183 89
imp 247 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
= 633 1478
imp 2193 89
all 2194
imp 2195 89
+ 1483 127
= 17 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 2196 2202
imp 2203 89
imp 2204 89
imp 1475 2205
imp 2206 89
imp 2207 89
imp 247 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 1618
imp 2217 89
imp 2218 89
imp 2192 2219
imp 2220 89
imp 2221 89
imp 2168 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2166 2236
imp 2237 89
imp 2161 2238
imp 2239 89
imp 2240 2093
imp 2241 89
imp 2242 89
imp 965 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 108
imp 1844 2252
all 2253
all 2254
all 2255
all 2256
= 633 0
imp 2258 89
all 2259
imp 2260 89
imp 2261 191
= 2 127
imp 2263 89
all 2264
imp 2265 89
= 1233 590
imp 1282 1618
imp 2268 89
imp 2269 89
imp 1796 2270
imp 2271 89
imp 2272 89
imp 2267 2273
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
imp 2266 2287
imp 2288 89
imp 2262 2289
imp 2290 89
imp 2291 2093
imp 2292 89
imp 2293 89
imp 1282 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 1342
all 2303
all 2304
* 5 583
s 2306
+ 2307 1
= 2308 272
imp 2309 89
all 2310
imp 2311 89
+ 277 2306
= 127 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2312 2318
imp 2319 89
imp 266 2320
imp 251 2321
all 2322
all 2323
imp 2324 1330
imp 2325 89
imp 2326 89
imp 247 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 1342
all 2336
all 2337
* 5 435
s 2339
+ 2340 1
= 2341 272
imp 2342 89
all 2343
imp 2344 89
+ 277 2339
= 127 2346
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 2345 2351
imp 2352 89
imp 266 2353
imp 251 2354
all 2355
all 2356
imp 2357 290
imp 2358 89
imp 2359 89
imp 247 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
all 2368
* 5 590
s 2370
+ 2371 1
= 2372 272
imp 2373 89
all 2374
imp 2375 89
+ 277 2370
= 127 2377
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 2376 2382
imp 2383 89
imp 266 2384
imp 754 2385
all 2386
all 2387
imp 2388 832
imp 2389 89
imp 2390 89
imp 247 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 848 2385
all 2400
all 2401
* 112 435
s 2403
+ 2404 1
= 2405 857
imp 2406 89
all 2407
imp 2408 89
+ 862 2403
= 17 2410
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 2409 2415
imp 2416 89
imp 2417 89
imp 2402 2418
imp 2419 89
imp 2420 89
imp 247 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2399 2429
all 2430
all 2431
all 2432
imp 2399 89
all 2434
imp 2435 89
all 2436
all 2437
imp 446 201
imp 117 191
imp 2440 89
imp 2439 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
all 2446
all 2447
imp 1977 191
imp 2007 1951
imp 2450 89
imp 2451 89
imp 1983 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 1982 2466
imp 2467 89
imp 2449 2468
imp 2469 89
* 369 5
* 1 168
= 2471 2472
imp 2470 2473
imp 1844 2474
all 2475
all 2476
all 2477
all 2478
= 17 0
imp 1460 2480
* 59 583
= 2482 17
imp 2483 89
imp 999 2484
imp 2485 89
imp 2486 89
imp 1538 2487
imp 2488 89
imp 2489 89
imp 1503 2490
imp 2491 89
imp 2492 89
imp 1468 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 1466 2507
imp 2508 89
imp 2481 2509
imp 2510 89
imp 1572 1461
imp 1614 1544
imp 2513 89
imp 2514 89
imp 1503 2515
imp 2516 89
imp 2517 89
imp 1579 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 1577 2532
imp 2533 89
imp 2512 2534
imp 2535 89
imp 1466 1767
= 2162 127
imp 2538 89
all 2539
imp 2540 89
imp 2541 191
imp 2542 89
imp 2537 2543
imp 2544 89
* 5 369
= 2546 70
imp 2545 2547
imp 2536 2548
imp 2511 2549
all 2550
all 2551
all 2552
all 2553
all 2554
+ 894 51
= 169 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 286
all 2561
all 2562
+ 761 51
s 2564
* 2565 5
s 2566
= 633 2567
imp 2568 89
all 2569
imp 2570 89
* 1 2567
+ 2572 127
= 17 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 2571 2578
imp 2579 89
imp 2580 89
imp 2563 2581
imp 2582 89
imp 2583 89
imp 247 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
+ 583 51
= 1097 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 191
+ 2593 1
= 2599 590
imp 2600 89
all 2601
imp 2602 89
+ 794 51
+ 2604 112
= 2605 894
+ 1148 51
= 169 2607
imp 2608 89
all 2609
imp 2610 89
imp 2611 286
all 2612
all 2613
+ 1156 51
s 2615
* 2616 5
s 2617
= 633 2618
imp 2619 89
all 2620
imp 2621 89
* 1 2618
+ 2623 127
= 17 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
imp 2622 2629
imp 2630 89
imp 2631 89
imp 2614 2632
imp 2633 89
imp 2634 89
imp 247 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 1618
imp 2644 89
imp 2645 89
imp 1147 2646
imp 2647 89
imp 2648 89
imp 2606 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2603 2663
imp 2664 89
imp 2598 2665
imp 2666 89
imp 2667 2136
imp 2668 89
imp 2669 89
imp 2592 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
= 135 127
imp 1466 2679
imp 2541 1461
imp 2681 89
imp 2680 2682
imp 2683 89
imp 2134 2093
imp 2685 89
imp 2686 89
imp 1094 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 2092
imp 2684 2696
imp 2678 2697
all 2698
all 2699
all 2700
all 2701
all 2702
imp 2443 350
all 2704
all 2705
all 2706
imp 2402 1357
imp 2708 89
imp 2709 89
imp 247 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
* 5 761
s 2719
+ 2720 1
= 2721 272
imp 2722 89
all 2723
imp 2724 89
+ 277 2719
= 127 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 2725 2731
imp 2732 89
imp 266 2733
imp 1372 2734
all 2735
all 2736
imp 2737 1391
imp 2738 89
imp 2739 89
imp 247 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
* 1 112
= 5 2749
imp 2750 89
imp 2748 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2718 2756
all 2757
all 2758
all 2759
imp 2737 1426
imp 2761 89
imp 2762 89
imp 247 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2748 104
imp 2771 2772
all 2773
all 2774
all 2775
all 2776
= 169 938
imp 2778 89
all 2779
imp 2780 89
imp 2781 2734
all 2782
all 2783
* 1643 5
s 2785
= 736 2786
imp 2787 89
all 2788
imp 2789 89
* 1 2786
+ 2791 112
= 17 2792
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
imp 2790 2797
imp 2798 89
imp 2799 89
imp 2784 2800
imp 2801 89
imp 2802 89
imp 247 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
* 5 112
= 1 2812
imp 2811 2813
imp 2771 2814
all 2815
all 2816
all 2817
all 2818
= 112 59
imp 2820 89
imp 2240 2821
imp 2822 89
imp 2823 89
imp 965 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2748 108
imp 2832 2833
all 2834
all 2835
all 2836
all 2837
imp 2695 89
all 2839
+ 903 1
= 2841 127
imp 2842 89
all 2843
imp 2844 89
imp 2845 191
= 128 761
imp 2847 89
all 2848
imp 2849 89
= 1467 1035
v n16
= 169 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 286
all 2857
all 2858
s 1148
* 2860 5
s 2861
= 902 2862
imp 2863 89
all 2864
imp 2865 89
* 1 2862
+ 2867 435
= 17 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 2866 2873
imp 2874 89
imp 2875 89
imp 2859 2876
imp 2877 89
imp 2878 89
imp 247 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 2070
imp 2888 89
imp 2889 89
imp 2851 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2850 2904
imp 2905 89
imp 2846 2906
imp 2907 89
imp 2908 2093
imp 2909 89
imp 2910 89
imp 2066 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
hyp
spec 2108 112 2923
spec 2922 17 2924
= 128 17
imp 2926 89
all 2927
imp 2928 89
imp 108 706
imp 2929 2930
= 2162 17
imp 2932 89
all 2933
imp 2934 89
= 2162 5
imp 2936 89
all 2937
imp 2938 89
imp 108 2939
imp 2935 2940
all 2941
spec 125 17 2923
spec 2942 1 2943
spec 2931 5 2944
= 112 0
imp 2160 2946
* 59 590
= 2948 17
imp 2949 89
imp 999 2950
imp 2951 89
imp 2952 89
imp 2216 2953
imp 2954 89
imp 2955 89
imp 2192 2956
imp 2957 89
imp 2958 89
imp 2168 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2166 2973
imp 2974 89
imp 2947 2975
imp 2976 89
= 2841 590
imp 2978 89
all 2979
imp 2980 89
imp 2981 191
+ 590 1
= 2983 761
imp 2984 89
all 2985
imp 2986 89
+ 894 112
= 2988 1035
= 633 1122
imp 2990 89
all 2991
imp 2992 89
+ 1127 127
= 17 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2993 2999
imp 3000 89
imp 3001 89
imp 1118 3002
imp 3003 89
imp 3004 89
imp 247 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 1618
imp 3014 89
imp 3015 89
imp 2887 3016
imp 3017 89
imp 3018 89
imp 2989 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 2987 3033
imp 3034 89
imp 2982 3035
imp 3036 89
imp 3037 2093
imp 3038 89
imp 3039 89
imp 1820 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 706
imp 2977 3049
imp 1101 1461
imp 1184 1544
imp 3052 89
imp 3053 89
imp 1147 3054
imp 3055 89
imp 3056 89
imp 1110 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 1108 3071
imp 3072 89
imp 3051 3073
imp 3074 89
+ 1043 1
= 3076 761
imp 3077 89
all 3078
imp 3079 89
imp 3080 191
+ 761 1
= 3082 794
imp 3083 89
all 3084
imp 3085 89
+ 1035 112
= 3087 1156
v n17
= 169 3089
imp 3090 89
all 3091
imp 3092 89
imp 3093 286
all 3094
all 3095
s 1111
* 3097 5
s 3098
= 902 3099
imp 3100 89
all 3101
imp 3102 89
* 1 3099
+ 3104 435
= 17 3105
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
imp 3103 3110
imp 3111 89
imp 3112 89
imp 3096 3113
imp 3114 89
imp 3115 89
imp 247 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
= 633 2862
imp 3125 89
all 3126
imp 3127 89
+ 2867 127
= 17 3129
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
imp 3128 3134
imp 3135 89
imp 3136 89
imp 2859 3137
imp 3138 89
imp 3139 89
imp 247 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 1618
imp 3149 89
imp 3150 89
imp 3124 3151
imp 3152 89
imp 3153 89
imp 3088 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3086 3168
imp 3169 89
imp 3081 3170
imp 3171 89
imp 3172 2093
imp 3173 89
imp 3174 89
imp 1538 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 108
imp 3075 3184
all 3185
= 2841 112
imp 3187 89
all 3188
imp 3189 89
imp 3190 1461
= 113 761
imp 3192 89
all 3193
imp 3194 89
= 1771 1035
imp 2887 1823
imp 3197 89
imp 3198 89
imp 3196 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3195 3213
imp 3214 89
imp 3191 3215
imp 3216 89
+ 1511 1
= 3218 435
imp 3219 89
all 3220
imp 3221 89
imp 3222 191
= 2162 894
imp 3224 89
all 3225
imp 3226 89
= 2167 1119
v n18
= 169 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 286
all 3234
all 3235
s 2852
* 3237 5
s 3238
= 902 3239
imp 3240 89
all 3241
imp 3242 89
* 1 3239
+ 3244 435
= 17 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3243 3250
imp 3251 89
imp 3252 89
imp 3236 3253
imp 3254 89
imp 3255 89
imp 247 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 2219
imp 3265 89
imp 3266 89
imp 3228 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3227 3281
imp 3282 89
imp 3223 3283
imp 3284 89
imp 3285 2093
imp 3286 89
imp 3287 89
imp 965 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 108
imp 3217 3297
all 3298
all 3299
spec 2256 127 2923
spec 3300 112 3301
spec 3186 17 3302
spec 3050 1 3303
mp 2511 3304 2923
mp 2695 3305 2923
mp 121 2945 3306
* 5 794
s 3308
+ 3309 1
= 3310 272
imp 3311 89
all 3312
imp 3313 89
+ 277 3308
= 127 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 3314 3320
imp 3321 89
imp 266 3322
imp 969 3323
all 3324
all 3325
imp 3326 2055
imp 3327 89
imp 3328 89
imp 247 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3037 2821
imp 3338 89
imp 3339 89
imp 1820 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
* 5 894
s 3349
+ 3350 1
= 3351 272
imp 3352 89
all 3353
imp 3354 89
+ 277 3349
= 127 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3355 3361
imp 3362 89
imp 266 3363
imp 934 3364
all 3365
all 3366
= 736 940
imp 3368 89
all 3369
imp 3370 89
+ 945 112
= 17 3372
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
imp 3371 3377
imp 3378 89
imp 3379 89
imp 3367 3380
imp 3381 89
imp 3382 89
imp 247 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 3391 108
imp 3348 3392
imp 3172 2821
imp 3394 89
imp 3395 89
imp 1538 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
* 5 1035
s 3405
+ 3406 1
= 3407 272
imp 3408 89
all 3409
imp 3410 89
+ 277 3405
= 127 3412
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
imp 3411 3417
imp 3418 89
imp 266 3419
imp 898 3420
all 3421
all 3422
= 736 905
imp 3424 89
all 3425
imp 3426 89
+ 910 112
= 17 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 3427 3433
imp 3434 89
imp 3435 89
imp 3423 3436
imp 3437 89
imp 3438 89
imp 247 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 108
imp 3404 3448
all 3449
imp 3285 2821
imp 3451 89
imp 3452 89
imp 965 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
* 5 1156
s 3462
+ 3463 1
= 3464 272
imp 3465 89
all 3466
imp 3467 89
+ 277 3462
= 127 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
imp 3468 3474
imp 3475 89
imp 266 3476
imp 1372 3477
all 3478
all 3479
imp 3480 1391
imp 3481 89
imp 3482 89
imp 247 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 108
imp 3461 3492
all 3493
all 3494
spec 2837 127 2923
spec 3495 112 3496
spec 3450 1 3497
spec 3393 5 3498
mp 2695 3499 2923
mp 3337 3500 2923
mp 204 3307 3501
mp 117 2923 3502
intro 3503
gen 3504
mp 2840 2925 3505
intro 3506
dne 3507
intro 3508
intro 3509
gen 3510
gen 3511
gen 3512
gen 3513
intro 3514
= 169 1043
imp 3516 89
all 3517
imp 3518 89
imp 3519 286
all 3520
all 3521
s 938
* 3523 5
s 3524
= 633 3525
imp 3526 89
all 3527
imp 3528 89
* 1 3525
+ 3530 127
= 17 3531
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
imp 3529 3536
imp 3537 89
imp 3538 89
imp 3522 3539
imp 3540 89
imp 3541 89
imp 247 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
= 2156 634
imp 3551 89
all 3552
imp 3553 89
imp 3554 191
= 902 583
imp 3556 89
all 3557
imp 3558 89
+ 903 112
= 3560 794
= 633 1660
imp 3562 89
all 3563
imp 3564 89
+ 1665 127
= 17 3566
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
imp 3565 3571
imp 3572 89
imp 3573 89
imp 1657 3574
imp 3575 89
imp 3576 89
imp 247 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 1618
imp 3586 89
imp 3587 89
imp 2192 3588
imp 3589 89
imp 3590 89
imp 3561 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3559 3605
imp 3606 89
imp 3555 3607
imp 3608 89
imp 3609 2821
imp 3610 89
imp 3611 89
imp 3550 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 2811 108
imp 3620 3621
all 3622
all 3623
imp 2836 3624
all 3625
= 902 0
imp 3627 89
all 3628
imp 3629 89
imp 3630 191
= 2 435
imp 3632 89
all 3633
imp 3634 89
= 1233 761
imp 1503 2270
imp 3637 89
imp 3638 89
imp 3636 3639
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
imp 3650 89
all 3651
imp 3652 89
imp 3635 3653
imp 3654 89
imp 3631 3655
imp 3656 89
imp 3657 2821
imp 3658 89
imp 3659 89
imp 1282 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 251 2385
all 3669
all 3670
imp 3671 1330
imp 3672 89
imp 3673 89
imp 247 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 108
imp 3668 3683
all 3684
all 3685
ind 2836
= 17 1
imp 3688 121
spec 110 5 2923
spec 3689 1 3690
= 1 5
imp 251 2734
all 3693
all 3694
imp 3695 1330
imp 3696 89
imp 3697 89
imp 247 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 1342
spec 2337 17 2923
spec 3707 1 3708
mp 3682 3709 2923
refl 1
law 3711
subst 3692 1 51 3710 3712
= 2156 0
imp 3714 89
all 3715
imp 3716 89
imp 3717 191
= 2 583
imp 3719 89
all 3720
imp 3721 89
= 1233 794
imp 2192 2270
imp 3724 89
imp 3725 89
imp 3723 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3722 3740
imp 3741 89
imp 3718 3742
imp 3743 89
imp 3744 2093
imp 3745 89
imp 3746 89
imp 1282 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 1342
spec 2304 17 2923
spec 3756 5 3757
mp 3668 3758 2923
subst 3688 51 1 3713 3759
mp 104 3691 3760
intro 3761
intro 3762
gen 3763
gen 3764
mp 3686 3687 3765
imp 3326 988
imp 3767 89
imp 3768 89
imp 247 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 754 3364
all 3780
all 3781
imp 3782 832
imp 3783 89
imp 3784 89
imp 247 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
spec 2437 112 2923
spec 3796 17 3797
imp 3048 89
all 3799
= 3076 127
imp 3801 89
all 3802
imp 3803 89
imp 3804 191
= 128 794
imp 3806 89
all 3807
imp 3808 89
= 1467 1156
imp 3124 2070
imp 3811 89
imp 3812 89
imp 3810 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3809 3827
imp 3828 89
imp 3805 3829
imp 3830 89
imp 3831 2093
imp 3832 89
imp 3833 89
imp 2066 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
spec 2108 127 2923
spec 3845 112 3846
imp 1108 2163
= 2983 583
imp 3849 89
all 3850
imp 3851 89
imp 3852 191
imp 3853 89
imp 3848 3854
imp 3855 89
imp 3856 89
all 3857
= 25 761
imp 3859 89
all 3860
imp 3861 89
= 8 590
imp 3862 3863
= 3082 17
imp 3865 89
all 3866
imp 3867 89
imp 3868 191
imp 3869 89
imp 3864 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
spec 2447 435 2923
spec 3875 127 3876
* 5 17
+ 3878 1
= 3879 127
imp 3880 89
all 3881
imp 3882 89
= 2162 3878
imp 3884 89
all 3885
imp 3886 89
* 17 112
= 1104 3888
imp 3889 89
all 3890
imp 3891 89
+ 3888 1
= 3893 5
imp 3894 89
all 3895
imp 3896 89
= 1104 5
imp 3898 89
all 3899
imp 3900 89
imp 3897 3901
imp 3892 3902
= 2983 17
imp 3904 89
all 3905
imp 3906 89
= 2983 5
imp 3908 89
all 3909
imp 3910 89
imp 108 3911
imp 3907 3912
all 3913
spec 125 127 2923
spec 3914 64 3915
spec 3903 112 3916
= 127 64
= 435 1
imp 3919 3901
spec 110 127 2923
spec 3920 64 3921
= 169 2615
imp 3923 89
all 3924
imp 3925 89
imp 3926 286
all 3927
all 3928
s 2556
* 3930 5
s 3931
= 633 3932
imp 3933 89
all 3934
imp 3935 89
* 1 3932
+ 3937 127
= 17 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 3936 3943
imp 3944 89
imp 3945 89
imp 3929 3946
imp 3947 89
imp 3948 89
imp 247 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
= 3076 2564
imp 3958 89
all 3959
imp 3960 89
imp 3961 191
+ 2564 1
= 3963 794
imp 3964 89
all 3965
imp 3966 89
+ 1035 51
+ 3968 112
= 3969 1156
+ 2852 51
= 169 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 286
all 3976
all 3977
s 2607
* 3979 5
s 3980
= 633 3981
imp 3982 89
all 3983
imp 3984 89
* 1 3981
+ 3986 127
= 17 3987
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
imp 3985 3992
imp 3993 89
imp 3994 89
imp 3978 3995
imp 3996 89
imp 3997 89
imp 247 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 1618
imp 4007 89
imp 4008 89
imp 3124 4009
imp 4010 89
imp 4011 89
imp 3970 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 3967 4026
imp 4027 89
imp 3962 4028
imp 4029 89
= 583 59
imp 4031 89
imp 4030 4032
imp 4033 89
imp 4034 89
imp 3957 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
+ 1119 51
= 169 4044
imp 4045 89
all 4046
imp 4047 89
imp 4048 286
all 4049
all 4050
s 3968
* 4052 5
s 4053
= 633 4054
imp 4055 89
all 4056
imp 4057 89
* 1 4054
+ 4059 127
= 17 4060
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
imp 4058 4065
imp 4066 89
imp 4067 89
imp 4051 4068
imp 4069 89
imp 4070 89
imp 247 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
= 3218 2604
imp 4080 89
all 4081
imp 4082 89
imp 4083 191
+ 2604 1
= 4085 894
imp 4086 89
all 4087
imp 4088 89
+ 2615 112
= 4090 1119
+ 3089 51
= 169 4092
imp 4093 89
all 4094
imp 4095 89
imp 4096 286
all 4097
all 4098
+ 1111 51
s 4100
* 4101 5
s 4102
= 633 4103
imp 4104 89
all 4105
imp 4106 89
* 1 4103
+ 4108 127
= 17 4109
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
imp 4107 4114
imp 4115 89
imp 4116 89
imp 4099 4117
imp 4118 89
imp 4119 89
imp 247 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 1618
imp 4129 89
imp 4130 89
imp 3264 4131
imp 4132 89
imp 4133 89
imp 4091 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4089 4148
imp 4149 89
imp 4084 4150
imp 4151 89
= 590 59
imp 4153 89
imp 4152 4154
imp 4155 89
imp 4156 89
imp 4079 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
+ 583 5
= 4166 590
imp 2987 4167
= 3082 590
imp 4169 89
all 4170
imp 4171 89
imp 4172 1461
imp 4173 89
imp 4168 4174
imp 4175 89
= 3218 794
imp 4177 89
all 4178
imp 4179 89
imp 4180 191
+ 794 1
= 4182 894
imp 4183 89
all 4184
imp 4185 89
+ 1156 112
= 4187 1119
= 633 3099
imp 4189 89
all 4190
imp 4191 89
+ 3104 127
= 17 4193
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 4192 4198
imp 4199 89
imp 4200 89
imp 3096 4201
imp 4202 89
imp 4203 89
imp 247 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 1618
imp 4213 89
imp 4214 89
imp 3264 4215
imp 4216 89
imp 4217 89
imp 4188 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4186 4232
imp 4233 89
imp 4181 4234
imp 4235 89
imp 4236 2093
imp 4237 89
imp 4238 89
imp 2216 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
= 435 59
imp 4247 4248
imp 4176 4249
imp 4165 4250
+ 1476 1
= 4252 2556
imp 4253 89
all 4254
imp 4255 89
imp 4256 191
+ 2556 1
= 4258 1035
imp 4259 89
all 4260
imp 4261 89
+ 4044 112
= 4263 1148
v n19
= 169 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 286
all 4270
all 4271
s 3089
* 4273 5
s 4274
= 902 4275
imp 4276 89
all 4277
imp 4278 89
* 1 4275
+ 4280 435
= 17 4281
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
imp 4279 4286
imp 4287 89
imp 4288 89
imp 4272 4289
imp 4290 89
imp 4291 89
imp 247 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
+ 3229 51
= 169 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 286
all 4306
all 4307
s 3971
* 4309 5
s 4310
= 633 4311
imp 4312 89
all 4313
imp 4314 89
* 1 4311
+ 4316 127
= 17 4317
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
imp 4315 4322
imp 4323 89
imp 4324 89
imp 4308 4325
imp 4326 89
imp 4327 89
imp 247 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 1618
imp 4337 89
imp 4338 89
imp 4300 4339
imp 4340 89
imp 4341 89
imp 4264 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 4262 4356
imp 4357 89
imp 4257 4358
imp 4359 89
= 761 59
imp 4361 89
imp 4360 4362
imp 4363 89
imp 4364 89
imp 2643 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
+ 590 5
= 4374 761
imp 3086 4375
= 4182 761
imp 4377 89
all 4378
imp 4379 89
imp 4380 1461
imp 4381 89
imp 4376 4382
imp 4383 89
= 4252 894
imp 4385 89
all 4386
imp 4387 89
imp 4388 191
+ 894 1
= 4390 1035
imp 4391 89
all 4392
imp 4393 89
+ 1119 112
= 4395 1148
= 633 3239
imp 4397 89
all 4398
imp 4399 89
+ 3244 127
= 17 4401
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
imp 4400 4406
imp 4407 89
imp 4408 89
imp 3236 4409
imp 4410 89
imp 4411 89
imp 247 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 1618
imp 4421 89
imp 4422 89
imp 4300 4423
imp 4424 89
imp 4425 89
imp 4396 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4394 4440
imp 4441 89
imp 4389 4442
imp 4443 89
imp 4444 2093
imp 4445 89
imp 4446 89
imp 1184 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 4031
imp 4384 4456
imp 4373 4457
all 4458
= 169 4100
imp 4460 89
all 4461
imp 4462 89
imp 4463 286
all 4464
all 4465
s 4044
* 4467 5
s 4468
= 633 4469
imp 4470 89
all 4471
imp 4472 89
* 1 4469
+ 4474 127
= 17 4475
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
imp 4473 4480
imp 4481 89
imp 4482 89
imp 4466 4483
imp 4484 89
imp 4485 89
imp 247 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
+ 1157 1
= 4495 3968
imp 4496 89
all 4497
imp 4498 89
imp 4499 191
+ 3968 1
= 4501 1156
imp 4502 89
all 4503
imp 4504 89
+ 2607 112
= 4506 1111
v n20
= 169 4508
imp 4509 89
all 4510
imp 4511 89
imp 4512 286
all 4513
all 4514
s 3229
* 4516 5
s 4517
= 902 4518
imp 4519 89
all 4520
imp 4521 89
* 1 4518
+ 4523 435
= 17 4524
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
imp 4522 4529
imp 4530 89
imp 4531 89
imp 4515 4532
imp 4533 89
imp 4534 89
imp 247 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
+ 4265 51
= 169 4544
imp 4545 89
all 4546
imp 4547 89
imp 4548 286
all 4549
all 4550
s 4092
* 4552 5
s 4553
= 633 4554
imp 4555 89
all 4556
imp 4557 89
* 1 4554
+ 4559 127
= 17 4560
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
imp 4558 4565
imp 4566 89
imp 4567 89
imp 4551 4568
imp 4569 89
imp 4570 89
imp 247 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 1618
imp 4580 89
imp 4581 89
imp 4543 4582
imp 4583 89
imp 4584 89
imp 4507 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4505 4599
imp 4600 89
imp 4500 4601
imp 4602 89
imp 4603 2136
imp 4604 89
imp 4605 89
imp 4494 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
+ 761 5
= 4615 794
imp 4186 4616
= 4390 794
imp 4618 89
all 4619
imp 4620 89
imp 4621 1461
imp 4622 89
imp 4617 4623
imp 4624 89
= 4495 1035
imp 4626 89
all 4627
imp 4628 89
imp 4629 191
+ 1035 1
= 4631 1156
imp 4632 89
all 4633
imp 4634 89
+ 1148 112
= 4636 1111
= 633 4275
imp 4638 89
all 4639
imp 4640 89
+ 4280 127
= 17 4642
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
imp 4641 4647
imp 4648 89
imp 4649 89
imp 4272 4650
imp 4651 89
imp 4652 89
imp 247 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4661 1618
imp 4662 89
imp 4663 89
imp 4543 4664
imp 4665 89
imp 4666 89
imp 4637 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 4635 4681
imp 4682 89
imp 4630 4683
imp 4684 89
imp 4685 2093
imp 4686 89
imp 4687 89
imp 3013 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 2092
imp 4625 4697
imp 4614 4698
all 4699
all 4700
+ 1120 1
= 4702 2593
imp 4703 89
all 4704
imp 4705 89
imp 4706 191
= 2599 1119
imp 4708 89
all 4709
imp 4710 89
= 2605 2852
v n21
= 169 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 286
all 4718
all 4719
s 4265
* 4721 5
s 4722
= 902 4723
imp 4724 89
all 4725
imp 4726 89
* 1 4723
+ 4728 435
= 17 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 4727 4734
imp 4735 89
imp 4736 89
imp 4720 4737
imp 4738 89
imp 4739 89
imp 247 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 2646
imp 4749 89
imp 4750 89
imp 4712 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4711 4765
imp 4766 89
imp 4707 4767
imp 4768 89
imp 4769 2136
imp 4770 89
imp 4771 89
imp 2592 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
= 128 1035
imp 4781 89
all 4782
imp 4783 89
= 135 894
imp 4784 4785
= 4631 127
imp 4787 89
all 4788
imp 4789 89
imp 4790 1461
imp 4791 89
imp 4786 4792
imp 4793 89
= 4702 583
imp 4795 89
all 4796
imp 4797 89
imp 4798 191
= 1104 1119
imp 4800 89
all 4801
imp 4802 89
= 1109 2852
imp 4748 2113
imp 4805 89
imp 4806 89
imp 4804 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4803 4821
imp 4822 89
imp 4799 4823
imp 4824 89
imp 4825 2093
imp 4826 89
imp 4827 89
imp 1094 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 2092
imp 4794 4837
imp 4780 4838
all 4839
all 4840
all 4841
spec 2702 583 2923
spec 4842 435 4843
spec 4701 127 4844
spec 4459 1 4845
spec 4251 5 4846
= 3218 112
imp 4848 89
all 4849
imp 4850 89
imp 4851 191
= 113 894
imp 4853 89
all 4854
imp 4855 89
= 1771 1119
imp 3264 1848
imp 4858 89
imp 4859 89
imp 4857 4860
imp 4861 89
imp 4862 89
all 4863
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
imp 4856 4874
imp 4875 89
imp 4852 4876
imp 4877 89
imp 4878 4154
imp 4879 89
imp 4880 89
imp 1437 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
+ 435 51
= 844 1
+ 51 435
= 1 2593
+ 1 583
= 1104 4894
spec 15 435 2923
spec 4895 51 4896
refl 4890
law 4898
subst 4893 4890 4892 4897 4899
= 2593 1
+ 435 0
s 4902
+ 583 0
s 4904
= 4905 193
add0 435
law 4907
refl 4903
law 4909
subst 4906 4902 435 4908 4910
addS 435 0
law 4912
subst 4901 4903 634 4911 4913
subst 4893 4890 634 4914 4899
subst 4891 4890 4892 4897 4915
subst 4891 4892 4890 4900 4916
subst 4889 634 4890 4917 2923
mp 4043 4847 4918
mp 3856 4919 2923
mp 3404 4920 2923
mp 3918 3922 4921
mp 3887 3917 4922
* 590 112
+ 4924 1
= 4925 127
imp 4926 89
all 4927
imp 4928 89
= 3879 4924
imp 4930 89
all 4931
imp 4932 89
* 761 127
= 3893 4934
imp 4935 89
all 4936
imp 4937 89
+ 4934 1
= 4939 5
imp 4940 89
all 4941
imp 4942 89
imp 4943 3897
imp 4938 4944
* 112 127
+ 4946 1
= 4947 17
imp 4948 89
all 4949
imp 4950 89
= 4947 5
imp 4952 89
all 4953
imp 4954 89
imp 108 4955
imp 4951 4956
all 4957
* 583 17
spec 125 64 2923
spec 4958 4959 4960
spec 4945 112 4961
imp 3863 89
all 4963
imp 4964 89
* 761 5
= 3893 4966
imp 4967 89
all 4968
imp 4969 89
imp 121 4970
imp 3862 4971
= 113 794
imp 4973 89
all 4974
imp 4975 89
+ 419 1
* 794 5
= 4977 4978
imp 4979 89
all 4980
imp 4981 89
imp 108 4982
imp 4976 4983
all 4984
spec 157 1 2923
spec 156 583 4986
spec 4985 5 4987
spec 4972 17 4988
imp 2987 1105
imp 4172 191
imp 4991 89
imp 4990 4992
imp 4993 89
= 8 761
imp 4995 89
all 4996
imp 4997 89
imp 4994 4998
= 25 794
imp 5000 89
all 5001
imp 5002 89
imp 5003 4995
= 4182 17
imp 5005 89
all 5006
imp 5007 89
imp 5008 191
imp 5009 89
imp 5004 5010
imp 5011 89
= 8 794
imp 5013 89
all 5014
imp 5015 89
imp 5012 5016
all 5017
spec 2706 583 2923
spec 5018 435 5019
spec 4999 1 5020
mp 3856 5021 2923
mp 4965 4989 5022
imp 3423 919
imp 5024 89
imp 5025 89
imp 247 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 4236 2136
imp 5035 89
imp 5036 89
imp 2216 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 1039 3477
all 5046
all 5047
= 736 1045
imp 5049 89
all 5050
imp 5051 89
+ 1050 112
= 17 5053
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
imp 5052 5058
imp 5059 89
imp 5060 89
imp 5048 5061
imp 5062 89
imp 5063 89
imp 247 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 121
imp 5045 5073
imp 4444 2821
imp 5075 89
imp 5076 89
imp 1184 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
* 5 1119
s 5086
+ 5087 1
= 5088 272
imp 5089 89
all 5090
imp 5091 89
+ 277 5086
= 127 5093
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
imp 5092 5098
imp 5099 89
imp 266 5100
imp 1507 5101
all 5102
all 5103
= 736 1513
imp 5105 89
all 5106
imp 5107 89
+ 1518 112
= 17 5109
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
imp 5108 5114
imp 5115 89
imp 5116 89
imp 5104 5117
imp 5118 89
imp 5119 89
imp 247 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 108
imp 5085 5129
all 5130
spec 5131 5 2923
spec 5074 17 5132
mp 3404 5133 2923
mp 5034 5134 2923
mp 446 5023 5135
mp 4933 4962 5136
= 4959 112
= 4924 1
imp 5139 4943
spec 110 4959 2923
spec 5140 112 5141
= 1 127
= 127 1
* 17 583
= 1 4924
* 590 1
* 1 590
= 5147 5148
spec 66 583 2923
spec 5149 17 5150
refl 4959
law 5152
subst 5146 4959 5145 5151 5153
= 169 1511
imp 5155 89
all 5156
imp 5157 89
imp 5158 3420
all 5159
all 5160
s 903
* 5162 5
s 5163
= 2156 5164
imp 5165 89
all 5166
imp 5167 89
* 1 5164
+ 5169 583
= 17 5170
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
imp 5168 5175
imp 5176 89
imp 5177 89
imp 5161 5178
imp 5179 89
imp 5180 89
imp 247 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
= 2156 1045
imp 5190 89
all 5191
imp 5192 89
+ 1050 583
= 17 5194
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
imp 5193 5199
imp 5200 89
imp 5201 89
imp 5048 5202
imp 5203 89
imp 5204 89
imp 247 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 1917 3477
all 5214
all 5215
= 736 1923
imp 5217 89
all 5218
imp 5219 89
+ 1928 112
= 17 5221
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 5220 5226
imp 5227 89
imp 5228 89
imp 5216 5229
imp 5230 89
imp 5231 89
imp 247 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
* 112 590
= 1 5241
imp 5240 5242
imp 5213 5243
imp 5104 1527
imp 5245 89
imp 5246 89
imp 247 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 1583 5101
all 5256
all 5257
= 736 1589
imp 5259 89
all 5260
imp 5261 89
+ 1594 112
= 17 5263
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
imp 5262 5268
imp 5269 89
imp 5270 89
imp 5258 5271
imp 5272 89
imp 5273 89
imp 247 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
= 1 2719
imp 5282 5283
imp 5255 5284
all 5285
* 5 1148
s 5287
+ 5288 1
= 5289 272
imp 5290 89
all 5291
imp 5292 89
+ 277 5287
= 127 5294
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
imp 5293 5299
imp 5300 89
imp 266 5301
imp 1372 5302
all 5303
all 5304
imp 5305 1426
imp 5306 89
imp 5307 89
imp 247 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 2781 5302
all 5317
all 5318
imp 5319 2800
imp 5320 89
imp 5321 89
imp 247 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
= 1 3308
imp 5330 5331
imp 5316 5332
all 5333
all 5334
spec 2818 583 2923
spec 5335 435 5336
spec 5286 17 5337
spec 5244 112 5338
mp 5034 5339 2923
mp 5189 5340 2923
subst 5144 5145 4959 5154 5341
refl 112
law 5343
subst 5143 112 4959 5342 5344
mp 5138 5142 5345
mp 4929 5137 5346
mp 3883 4923 5347
mp 2541 2923 5348
intro 5349
gen 5350
mp 3858 3877 5351
intro 5352
dne 5353
mp 132 2923 5354
intro 5355
gen 5356
mp 3800 3847 5357
intro 5358
dne 5359
mp 117 2923 5360
intro 5361
gen 5362
mp 3779 3798 5363
intro 5364
dne 5365
intro 5366
intro 5367
gen 5368
gen 5369
intro 5370
gen 5371
mp 3626 3766 5372
gen 5373
mp 2838 3515 5374
intro 5375
* 127 583
s 5377
+ 5378 1
= 5379 2786
imp 5380 89
all 5381
imp 5382 89
+ 2791 5377
= 17 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 5383 5389
imp 5390 89
imp 5391 89
imp 2784 5392
imp 5393 89
imp 5394 89
imp 247 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
= 169 903
imp 5404 89
all 5405
imp 5406 89
imp 5407 3323
all 5408
all 5409
s 844
* 5411 5
s 5412
= 633 5413
imp 5414 89
all 5415
imp 5416 89
* 1 5413
+ 5418 127
= 17 5419
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 5417 5424
imp 5425 89
imp 5426 89
imp 5410 5427
imp 5428 89
imp 5429 89
imp 247 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
= 736 5413
imp 5439 89
all 5440
imp 5441 89
+ 5418 112
= 17 5443
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 5442 5448
imp 5449 89
imp 5450 89
imp 5410 5451
imp 5452 89
imp 5453 89
imp 247 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 104
imp 5438 5463
imp 3519 3364
all 5465
all 5466
imp 5467 3539
imp 5468 89
imp 5469 89
imp 247 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
= 736 3525
imp 5479 89
all 5480
imp 5481 89
+ 3530 112
= 17 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5482 5488
imp 5489 89
imp 5490 89
imp 5467 5491
imp 5492 89
imp 5493 89
imp 247 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 104
imp 5478 5503
all 5504
imp 1372 3420
all 5506
all 5507
imp 5508 1426
imp 5509 89
imp 5510 89
imp 247 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5508 1391
imp 5520 89
imp 5521 89
imp 247 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5530 104
imp 5519 5531
all 5532
all 5533
spec 2776 112 2923
spec 5534 168 5535
spec 5505 1 5536
spec 5464 2812 5537
mp 2811 5538 2923
s 5241
+ 5540 1
= 5541 5413
imp 5542 89
all 5543
imp 5544 89
+ 5418 5241
= 17 5546
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
imp 5545 5551
imp 5552 89
imp 5553 89
imp 5410 5554
imp 5555 89
imp 5556 89
imp 247 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 3777 5565
imp 848 3364
all 5567
all 5568
* 112 761
s 5570
+ 5571 1
= 5572 857
imp 5573 89
all 5574
imp 5575 89
+ 862 5570
= 17 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 5576 5582
imp 5583 89
imp 5584 89
imp 5569 5585
imp 5586 89
imp 5587 89
imp 247 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 3793 5596
all 5597
spec 2432 112 2923
spec 5598 17 5599
spec 5566 5 5600
mp 2771 5601 2923
mp 5403 5539 5602
intro 5603
intro 5604
gen 5605
gen 5606
gen 5607
gen 5608
mp 2819 5376 5609
intro 5610
= 633 2786
imp 5612 89
all 5613
imp 5614 89
+ 2791 127
= 17 5616
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 5615 5621
imp 5622 89
imp 5623 89
imp 2784 5624
imp 5625 89
imp 5626 89
imp 247 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 2811 104
imp 5635 5636
all 5637
all 5638
imp 2775 5639
all 5640
imp 3671 1271
imp 5642 89
imp 5643 89
imp 247 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 3682 104
imp 5652 5653
all 5654
all 5655
ind 2775
spec 3707 5 3708
mp 5652 5658 2923
subst 3688 51 1 3713 5659
intro 5660
intro 5661
gen 5662
gen 5663
mp 5656 5657 5664
* 1 127
= 17 5666
imp 5667 89
imp 3777 5668
imp 5669 89
imp 5670 89
all 5671
* 1 435
= 5 5673
imp 5674 89
imp 3391 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5462 5680
imp 5569 1357
imp 5682 89
imp 5683 89
imp 247 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
* 1 583
= 5 5693
imp 5694 89
imp 5530 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5692 5700
all 5701
spec 2759 112 2923
spec 5702 17 5703
spec 5681 5 5704
mp 5635 5705 2923
= 17 5673
imp 5707 89
imp 3391 5708
imp 5709 89
imp 5710 89
all 5711
imp 3447 5695
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5502 5717
imp 848 3420
all 5719
all 5720
imp 5721 1357
imp 5722 89
imp 5723 89
imp 247 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
= 5 5148
imp 5733 89
imp 3491 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5732 5739
all 5740
spec 2759 127 2923
spec 5741 112 5742
spec 5718 5 5743
mp 5438 5744 2923
= 112 17
= 5145 1
= 1 112
mp 5707 2923 2923
intro 5749
intro 5750
mp 5709 2923 5751
intro 5752
dne 5753
refl 17
law 5755
subst 5748 17 5673 5754 5756
= 5145 5693
imp 3367 954
imp 5759 89
imp 5760 89
imp 247 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 3447 3688
imp 5034 5770
imp 5048 1809
imp 5772 89
imp 5773 89
imp 247 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5072 104
imp 5782 5783
all 5784
spec 5785 5 2923
spec 5771 1 5786
= 112 2339
imp 5788 89
imp 5769 5789
mp 5769 2923 2923
intro 5791
intro 5792
mp 5790 2923 5793
intro 5794
dne 5795
mp 5769 5787 5796
mp 3391 2923 2923
intro 5798
intro 5799
mp 5709 2923 5800
intro 5801
dne 5802
mp 3391 5797 5803
refl 2339
law 5805
subst 5758 5 1 5804 5806
subst 5747 5673 17 5757 5807
mp 5788 2923 2923
intro 5809
intro 5810
mp 5790 2923 5811
intro 5812
dne 5813
subst 5144 2339 17 5808 5814
mp 5746 2923 5815
intro 5816
gen 5817
mp 5712 5745 5818
intro 5819
dne 5820
mp 37 2923 5821
intro 5822
gen 5823
mp 5672 5706 5824
intro 5825
dne 5826
intro 5827
intro 5828
gen 5829
gen 5830
intro 5831
gen 5832
mp 5641 5665 5833
gen 5834
mp 2777 5611 5835
intro 5836
imp 5672 89
= 112 5673
imp 5839 89
imp 3391 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
* 634 17
s 5846
= 7 5847
imp 5848 89
all 5849
imp 5850 89
* 1 5847
+ 5852 5
= 112 5853
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
imp 5851 5858
imp 5859 89
imp 5860 89
all 5861
= 435 259
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
imp 257 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
all 5872
spec 406 5 2923
spec 5873 1 5874
spec 404 112 5875
= 127 5693
imp 5877 89
imp 3447 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
spec 5881 1 2923
= 127 240
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
imp 238 5889
imp 5890 89
= 583 259
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
imp 257 5896
imp 5897 89
= 583 3315
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 3314 5903
imp 5904 89
imp 5898 5905
imp 969 5906
all 5907
all 5908
= 169 974
imp 5910 89
all 5911
imp 5912 89
+ 979 17
= 127 5914
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 5913 5919
imp 5920 89
imp 5921 89
imp 5909 5922
imp 5923 89
imp 5924 89
imp 5891 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
spec 3389 17 2923
* 51 17
s 5932
= 232 5933
imp 5934 89
all 5935
imp 5936 89
* 1 5933
+ 5938 51
= 112 5939
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 5937 5944
imp 5945 89
* 270 127
s 5947
= 2721 5948
imp 5949 89
all 5950
imp 5951 89
* 1 5948
+ 5953 2719
= 435 5954
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
imp 5952 5959
imp 5960 89
imp 818 5961
imp 1372 5962
all 5963
all 5964
imp 5965 5861
imp 5966 89
imp 5967 89
imp 5946 5968
imp 5969 89
spec 5928 5 2923
mp 5946 2923 2923
= 736 903
imp 5973 89
all 5974
imp 5975 89
= 7 455
imp 5977 89
all 5978
imp 5979 89
* 1 455
+ 5981 5
= 583 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5980 5987
imp 5988 89
s 369
* 5990 435
s 5991
= 3310 5992
imp 5993 89
all 5994
imp 5995 89
* 1 5992
+ 5997 3308
= 583 5998
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
imp 5996 6003
imp 6004 89
imp 5989 6005
imp 5976 6006
* 270 583
s 6008
= 3351 6009
imp 6010 89
all 6011
imp 6012 89
* 1 6009
+ 6014 3349
= 590 6015
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
imp 6013 6020
imp 6021 89
imp 599 6022
imp 3519 6023
all 6024
spec 6025 5 2923
spec 6007 1 6026
= 2983 938
imp 6028 89
all 6029
imp 6030 89
= 736 761
imp 6032 89
all 6033
imp 6034 89
= 3082 5
imp 6036 89
all 6037
imp 6038 89
= 736 5
imp 6040 89
all 6041
imp 6042 89
imp 6039 6043
imp 6035 6044
= 633 17
imp 6046 89
all 6047
imp 6048 89
= 633 5
imp 6050 89
all 6051
imp 6052 89
imp 108 6053
imp 6049 6054
all 6055
spec 125 6 2923
spec 6056 583 6057
spec 6045 844 6058
mp 1372 6059 2923
spec 102 583 2923
mp 6031 6060 6061
mp 2781 6027 6062
mp 818 6063 2923
intro 6064
intro 6065
gen 6066
gen 6067
mp 5965 2923 6068
mp 5860 6069 2923
intro 6070
mp 5967 5972 6071
intro 6072
mp 5970 5971 6073
intro 6074
mp 5930 5931 6075
intro 6076
mp 3391 2923 6077
* 1643 17
s 6079
= 2308 6080
imp 6081 89
all 6082
imp 6083 89
* 1 6080
+ 6085 2306
= 112 6086
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
imp 6084 6091
imp 6092 89
= 633 6080
imp 6094 89
all 6095
imp 6096 89
+ 6085 127
= 112 6098
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
imp 6097 6103
imp 6104 89
* 5411 112
s 6106
= 902 6107
imp 6108 89
all 6109
imp 6110 89
* 1 6107
+ 6112 435
= 127 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 6111 6118
imp 6119 89
= 7 6107
imp 6121 89
all 6122
imp 6123 89
+ 6112 5
= 127 6125
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
imp 6124 6130
imp 6131 89
imp 6132 5144
imp 6120 6133
* 3523 127
s 6135
= 169 6136
imp 6137 89
all 6138
imp 6139 89
* 1 6136
+ 6141 17
= 435 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 6140 6147
imp 6148 89
= 7 6136
imp 6150 89
all 6151
imp 6152 89
+ 6141 5
= 435 6154
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 6153 6159
imp 6160 89
imp 6161 104
imp 6149 6162
all 6163
= 169 455
imp 6165 89
all 6166
imp 6167 89
+ 5981 17
= 583 6169
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
imp 6168 6174
imp 6175 89
imp 5989 104
imp 6176 6177
all 6178
all 6179
= 590 533
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 531 6185
imp 6186 89
= 590 688
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 687 6192
imp 6193 89
imp 6194 104
imp 6187 6195
all 6196
all 6197
all 6198
spec 701 17 2923
spec 6199 5 6200
spec 6180 632 6201
spec 6164 112 6202
spec 6134 5673 6203
mp 6105 6204 2923
= 902 634
imp 6206 89
all 6207
imp 6208 89
= 2156 844
imp 6210 89
all 6211
imp 6212 89
* 844 112
s 6214
= 7 6215
imp 6216 89
all 6217
imp 6218 89
* 1 6215
+ 6220 5
= 127 6221
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
imp 6219 6226
imp 6227 89
= 2372 6107
imp 6229 89
all 6230
imp 6231 89
+ 6112 2370
= 127 6233
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
imp 6232 6238
imp 6239 89
imp 6228 6240
imp 6213 6241
imp 2781 5962
all 6243
spec 6244 127 2923
spec 6242 1 6245
spec 92 632 2923
mp 6209 6246 6247
mp 5860 6248 2923
mp 6093 6205 6249
mp 5839 6078 6250
intro 6251
mp 5842 5884 6252
intro 6253
mp 5883 2923 6254
intro 6255
gen 6256
mp 5862 5876 6257
intro 6258
dne 6259
intro 6260
mp 1356 2923 2923
intro 6262
intro 6263
mp 2708 2923 6264
intro 6265
dne 6266
mp 1356 6261 6267
intro 6268
mp 2402 2923 2923
intro 6270
intro 6271
mp 2708 2923 6272
intro 6273
dne 6274
mp 2402 6269 6275
intro 6276
mp 2709 2923 2923
intro 6278
intro 6279
mp 2711 2923 6280
intro 6281
dne 6282
mp 2709 6277 6283
intro 6284
mp 247 2923 2923
intro 6286
intro 6287
mp 2711 2923 6288
intro 6289
dne 6290
mp 247 6285 6291
intro 6292
mp 2712 6293 2923
mp 5845 2923 6294
intro 6295
gen 6296
mp 2714 2923 6297
intro 6298
dne 6299
mp 5838 2923 6300
intro 6301
gen 6302
mp 2717 2923 6303
intro 6304
dne 6305
intro 6306
gen 6307
gen 6308
gen 6309
mp 2760 5837 6310
intro 6311
imp 117 89
= 13 17
spec 348 5 2923
+ 5 17
= 6316 1
mp 2439 2923 2923
intro 6318
intro 6319
mp 2442 2923 6320
intro 6321
dne 6322
imp 706 89
imp 6324 434
spec 206 17 2923
spec 6325 5 6326
mp 6313 6327 2923
mp 446 6323 6328
spec 15 1 2923
spec 14 5 6330
subst 6317 8 17 6329 6331
mp 6314 6315 6332
intro 6333
mp 350 2923 6334
intro 6335
mp 2440 2923 2923
intro 6337
intro 6338
mp 2442 2923 6339
intro 6340
dne 6341
mp 117 6342 2923
subst 3692 1 0 6343 3712
spec 97 17 2923
subst 434 0 1 6344 6345
mp 350 2923 6346
intro 6347
mp 6313 6336 6348
intro 6349
dne 6350
intro 6351
gen 6352
gen 6353
gen 6354
mp 2707 6312 6355
intro 6356
imp 937 3380
imp 6358 89
imp 6359 89
imp 247 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
spec 888 112 2923
= 112 69
imp 2134 89
all 6373
= 2841 17
imp 6375 89
all 6376
imp 6377 89
imp 6378 191
= 1033 1035
imp 2887 1735
imp 6381 89
imp 6382 89
imp 6380 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 3862 6397
imp 6398 89
imp 6379 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
spec 2041 435 2923
spec 6404 127 6405
= 127 419
+ 590 51
= 2841 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 191
+ 6408 1
= 6414 761
imp 6415 89
all 6416
imp 6417 89
+ 2556 112
= 6419 1035
imp 4494 1618
imp 6421 89
imp 6422 89
imp 2887 6423
imp 6424 89
imp 6425 89
imp 6420 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6418 6440
imp 6441 89
imp 6413 6442
imp 6443 89
imp 6444 89
all 6445
= 3076 17
imp 6447 89
all 6448
imp 6449 89
imp 6450 191
= 1033 1156
imp 3124 1735
imp 6453 89
imp 6454 89
imp 6452 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 5003 6469
imp 6470 89
imp 6451 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
spec 2041 583 2923
spec 6476 4890 6477
* 127 112
= 435 6479
= 583 1
* 844 17
* 6482 1
* 938 112
* 6484 5
= 6485 1
* 1 844
* 17 6487
* 5 938
* 112 6489
= 6490 1
* 5 127
* 17 6492
* 435 127
= 1 6494
* 435 1
* 17 435
* 112 6497
= 6496 6498
imp 2981 1461
imp 3013 1544
imp 6501 89
imp 6502 89
imp 2887 6503
imp 6504 89
imp 6505 89
imp 2989 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 2987 6520
imp 6521 89
imp 6500 6522
imp 6523 89
imp 4248 89
imp 4236 6525
imp 6526 89
imp 6527 89
imp 2216 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 4444 4032
imp 6537 89
imp 6538 89
imp 1184 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
= 2156 1513
imp 6548 89
all 6549
imp 6550 89
+ 1518 583
= 17 6552
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
imp 6551 6557
imp 6558 89
imp 6559 89
imp 1510 6560
imp 6561 89
imp 6562 89
imp 247 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
= 127 324
imp 3172 6572
imp 6571 6573
imp 6547 6574
imp 4685 4154
imp 6576 89
imp 6577 89
imp 3013 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 4236 4248
imp 2216 6587
imp 6586 6588
all 6589
= 4702 1156
imp 6591 89
all 6592
imp 6593 89
imp 6594 191
+ 1156 1
= 6596 1119
imp 6597 89
all 6598
imp 6599 89
+ 1111 112
= 6601 2852
= 633 4518
imp 6603 89
all 6604
imp 6605 89
+ 4523 127
= 17 6607
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 6606 6612
imp 6613 89
imp 6614 89
imp 4515 6615
imp 6616 89
imp 6617 89
imp 247 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6626 1618
imp 6627 89
imp 6628 89
imp 4748 6629
imp 6630 89
imp 6631 89
imp 6602 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6600 6646
imp 6647 89
imp 6595 6648
imp 6649 89
imp 6650 2136
imp 6651 89
imp 6652 89
imp 3148 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 4444 2092
imp 1184 6662
imp 6661 6663
all 6664
all 6665
+ 2860 1
= 6667 583
imp 6668 89
all 6669
imp 6670 89
imp 6671 191
= 1104 1148
imp 6673 89
all 6674
imp 6675 89
= 1109 3089
v n22
= 169 6678
imp 6679 89
all 6680
imp 6681 89
imp 6682 286
all 6683
all 6684
s 4508
* 6686 5
s 6687
= 902 6688
imp 6689 89
all 6690
imp 6691 89
* 1 6688
+ 6693 435
= 17 6694
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
imp 6692 6699
imp 6700 89
imp 6701 89
imp 6685 6702
imp 6703 89
imp 6704 89
imp 247 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 2113
imp 6714 89
imp 6715 89
imp 6677 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6676 6730
imp 6731 89
imp 6672 6732
imp 6733 89
imp 6734 2136
imp 6735 89
imp 6736 89
imp 1094 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
= 4495 127
imp 6746 89
all 6747
imp 6748 89
imp 6749 191
= 128 1156
imp 6751 89
all 6752
imp 6753 89
= 1467 1111
imp 4543 2070
imp 6756 89
imp 6757 89
imp 6755 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6754 6772
imp 6773 89
imp 6750 6774
imp 6775 89
imp 6776 2092
imp 2066 6777
imp 6745 6778
all 6779
all 6780
all 6781
spec 2154 590 2923
spec 6782 583 6783
spec 6666 112 6784
spec 6590 17 6785
spec 6575 5 6786
mp 6536 6787 2923
mp 1070 6788 2923
mp 6524 6789 2923
subst 5143 112 69 6790 5344
* 435 419
= 6792 1
* 17 127
* 5 6794
= 1 6498
= 6498 1
* 3878 127
* 3888 1
* 17 324
= 6799 6800
* 148 1
* 112 59
= 6802 6803
all 6804
spec 86 5 2923
spec 6805 17 6806
spec 6801 127 6807
* 69 127
* 419 435
= 6810 5673
= 324 2749
spec 66 17 2923
spec 6812 5 6813
refl 6809
law 6815
subst 6811 69 3878 6814 6816
= 1 6810
* 419 1
* 112 70
= 6819 6820
* 127 5
* 6822 1
* 127 59
= 6823 6824
all 6825
spec 86 17 2923
spec 6826 5 6827
spec 6821 127 6828
subst 6818 6809 6493 6829 6816
subst 6797 6809 6798 6817 6830
subst 6797 6798 6795 6808 6831
refl 6493
law 6833
subst 6796 6493 6795 6832 6834
* 127 3878
* 435 3888
= 6837 1
* 5 146
* 435 112
* 17 6840
= 6841 70
= 6496 5673
spec 66 127 2923
spec 6843 17 6844
refl 6839
law 6846
subst 6842 146 6794 6845 6847
* 6492 17
* 6497 1
* 17 6496
= 6850 6851
spec 6805 127 6806
spec 6852 17 6853
* 6822 17
* 435 17
* 6856 112
= 6857 2749
spec 6843 5 6844
refl 6855
law 6860
subst 6858 6822 6492 6859 6861
= 1 6857
* 6856 1
* 435 70
= 6864 6865
* 583 5
* 6867 1
* 583 59
= 6868 6869
all 6870
spec 86 127 2923
spec 6871 5 6872
spec 6866 17 6873
subst 6863 6855 6836 6874 6861
subst 6838 6855 6849 6862 6875
subst 6838 6849 6839 6854 6876
subst 6838 6839 6795 6848 6877
= 6792 6496
* 127 69
refl 6880
law 6881
subst 6879 69 3878 6814 6882
subst 6793 6836 6795 6878 6883
subst 6793 6795 6493 6835 6884
subst 6499 69 112 6791 6885
refl 6479
law 6887
subst 6495 6479 6493 6886 6888
= 6490 324
+ 583 127
= 6891 590
imp 2987 6892
imp 4172 1102
imp 6894 89
imp 6893 6895
imp 6896 89
= 2841 938
imp 6898 89
all 6899
imp 6900 89
imp 6901 191
= 1097 761
imp 6903 89
all 6904
imp 6905 89
+ 1511 112
= 6907 1035
= 169 3097
imp 6909 89
all 6910
imp 6911 89
imp 6912 286
all 6913
all 6914
s 1120
* 6916 5
s 6917
= 633 6918
imp 6919 89
all 6920
imp 6921 89
* 1 6918
+ 6923 127
= 17 6924
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
imp 6922 6929
imp 6930 89
imp 6931 89
imp 6915 6932
imp 6933 89
imp 6934 89
imp 247 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 6943 1618
imp 6944 89
imp 6945 89
imp 2887 6946
imp 6947 89
imp 6948 89
imp 6908 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6906 6963
imp 6964 89
imp 6902 6965
imp 6966 89
imp 3080 2480
imp 3148 2487
imp 6969 89
imp 6970 89
imp 3124 6971
imp 6972 89
imp 6973 89
imp 3088 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 3086 6988
imp 6989 89
imp 6968 6990
imp 6991 89
= 3076 903
imp 6993 89
all 6994
imp 6995 89
imp 6996 1461
= 2841 794
imp 6998 89
all 6999
imp 7000 89
+ 1476 112
= 7002 1156
= 169 3237
imp 7004 89
all 7005
imp 7006 89
imp 7007 286
all 7008
all 7009
s 2860
* 7011 5
s 7012
= 633 7013
imp 7014 89
all 7015
imp 7016 89
* 1 7013
+ 7018 127
= 17 7019
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
imp 7017 7024
imp 7025 89
imp 7026 89
imp 7010 7027
imp 7028 89
imp 7029 89
imp 247 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 1544
imp 7039 89
imp 7040 89
imp 3124 7041
imp 7042 89
imp 7043 89
imp 7003 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 7001 7058
imp 7059 89
imp 6997 7060
imp 7061 89
imp 3086 2984
imp 4380 191
imp 7064 89
imp 7063 7065
imp 7066 89
= 6489 70
imp 7067 7068
imp 7062 7069
imp 6992 7070
imp 4180 2946
imp 4212 2953
imp 7073 89
imp 7074 89
imp 3264 7075
imp 7076 89
imp 7077 89
imp 4188 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 4186 7092
imp 7093 89
imp 7072 7094
imp 7095 89
= 3218 1043
imp 7097 89
all 7098
imp 7099 89
imp 7100 1461
= 3076 894
imp 7102 89
all 7103
imp 7104 89
+ 1157 112
= 7106 1119
= 169 4273
imp 7108 89
all 7109
imp 7110 89
imp 7111 286
all 7112
all 7113
s 3097
* 7115 5
s 7116
= 633 7117
imp 7118 89
all 7119
imp 7120 89
* 1 7117
+ 7122 127
= 17 7123
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
imp 7121 7128
imp 7129 89
imp 7130 89
imp 7114 7131
imp 7132 89
imp 7133 89
imp 247 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
all 7140
imp 7141 89
imp 7142 1544
imp 7143 89
imp 7144 89
imp 3264 7145
imp 7146 89
imp 7147 89
imp 7107 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
imp 7105 7162
imp 7163 89
imp 7101 7164
imp 7165 89
imp 4186 3083
imp 4621 191
imp 7168 89
imp 7167 7169
imp 7170 89
* 5 903
= 7172 324
imp 7171 7173
imp 7166 7174
imp 7096 7175
all 7176
imp 4388 2480
imp 4420 2487
imp 7179 89
imp 7180 89
imp 4300 7181
imp 7182 89
imp 7183 89
imp 4396 7184
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 4394 7198
imp 7199 89
imp 7178 7200
imp 7201 89
= 4252 1511
imp 7203 89
all 7204
imp 7205 89
imp 7206 1461
= 3218 1035
imp 7208 89
all 7209
imp 7210 89
+ 1120 112
= 7212 1148
= 169 4516
imp 7214 89
all 7215
imp 7216 89
imp 7217 286
all 7218
all 7219
s 3237
* 7221 5
s 7222
= 633 7223
imp 7224 89
all 7225
imp 7226 89
* 1 7223
+ 7228 127
= 17 7229
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 7227 7234
imp 7235 89
imp 7236 89
imp 7220 7237
imp 7238 89
imp 7239 89
imp 247 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 7248 1544
imp 7249 89
imp 7250 89
imp 4300 7251
imp 7252 89
imp 7253 89
imp 7213 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
imp 7211 7268
imp 7269 89
imp 7207 7270
imp 7271 89
imp 4394 4183
= 4631 894
imp 7274 89
all 7275
imp 7276 89
imp 7277 191
imp 7278 89
imp 7273 7279
imp 7280 89
* 5 1043
= 7282 70
imp 7281 7283
imp 7272 7284
imp 7202 7285
all 7286
all 7287
imp 6749 2480
imp 4543 2490
imp 7290 89
imp 7291 89
imp 6755 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 6754 7306
imp 7307 89
imp 7289 7308
imp 7309 89
= 4495 632
imp 7311 89
all 7312
imp 7313 89
imp 7314 1461
= 633 1156
imp 7316 89
all 7317
imp 7318 89
= 1578 1111
imp 4543 2515
imp 7321 89
imp 7322 89
imp 7320 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 7319 7337
imp 7338 89
imp 7315 7339
imp 7340 89
= 113 1035
imp 6754 7342
= 6596 127
imp 7344 89
all 7345
imp 7346 89
imp 7347 191
imp 7348 89
imp 7343 7349
imp 7350 89
imp 7351 2547
imp 7341 7352
imp 7310 7353
all 7354
all 7355
all 7356
spec 2554 590 2923
spec 7357 583 7358
spec 7288 5 7359
spec 7177 1 7360
spec 7071 127 7361
mp 6524 7362 2923
= 3076 5
imp 7364 89
all 7365
imp 7366 89
imp 7367 1461
= 892 1156
imp 965 1544
imp 7370 89
imp 7371 89
imp 3124 7372
imp 7373 89
imp 7374 89
imp 7369 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 5016 7389
imp 7390 89
imp 7368 7391
imp 7392 89
= 6408 1
+ 51 583
= 1 938
= 938 1
+ 1 590
= 2983 7398
spec 15 583 2923
spec 7399 51 7400
= 1 6408
+ 590 0
s 7403
= 7404 193
add0 583
law 7406
refl 4905
law 7408
subst 7405 4904 583 7407 7409
addS 583 0
law 7411
subst 7394 4905 844 7410 7412
refl 2593
law 7414
subst 7402 2593 844 7413 7415
subst 7397 2593 7395 7401 7416
refl 844
law 7418
subst 7396 844 7395 7417 7419
subst 7394 7395 844 7420 7401
subst 7393 2593 844 7421 2923
mp 6967 7363 7422
mp 6897 7423 2923
refl 6488
law 7425
subst 6890 6487 6492 7424 7426
subst 6491 6493 6479 6889 7427
* 1 17
* 1 5145
+ 7429 7430
= 1 6490
+ 1 5693
* 17 7433
+ 5 2370
* 112 7435
= 7436 1
* 17 5693
+ 70 7438
* 112 2370
+ 148 7440
= 7441 1
+ 7429 7438
+ 2812 7440
+ 2812 1
= 7444 7445
= 7440 1
* 7429 583
* 2812 1
* 5 324
= 7449 7450
spec 86 1 2923
spec 85 17 7452
spec 7451 583 7453
* 70 583
* 148 590
= 7456 5148
spec 6812 1 6813
refl 7455
law 7459
subst 7457 70 7429 7458 7460
= 1 7456
spec 6826 1 6827
spec 6804 583 7463
subst 7462 7455 7438 7464 7460
subst 7447 7455 7448 7461 7465
subst 7447 7448 7430 7454 7466
refl 7443
law 7468
subst 7446 7438 7430 7467 7469
+ 1 7440
= 7441 7471
refl 7439
law 7473
subst 7472 70 7429 7458 7474
subst 7442 7443 7431 7470 7475
* 112 8
+ 148 324
= 7477 7478
* 127 8
* 127 1
+ 6822 7481
= 7480 7482
all 7483
spec 74 17 2923
spec 7484 1 7485
spec 7479 5693 7486
subst 7437 7439 7431 7476 7487
= 6489 1
* 1 7395
+ 51 590
* 5 7491
= 7492 1
+ 52 5693
* 5 51
+ 7495 2370
+ 1 2370
= 7496 7497
spec 53 1 2923
refl 7494
law 7500
subst 7498 52 1 7499 7501
* 5 302
+ 7495 59
= 7503 7504
spec 74 1 2923
spec 73 51 7506
spec 7505 583 7507
subst 7493 7494 7433 7502 7508
= 6489 59
refl 6487
law 7511
subst 7510 844 7395 7417 7512
subst 7489 7490 7433 7509 7513
subst 6890 6487 7433 7514 7426
subst 6491 7434 7431 7488 7515
subst 7432 6488 7431 7516 7426
+ 17 5145
* 7518 1
+ 112 5241
* 7520 5
= 7521 1
* 5145 1
+ 70 7523
* 5241 5
+ 148 7525
= 7526 1
+ 7429 7523
+ 2812 7525
= 7529 7445
= 7525 1
* 583 1
* 17 7532
* 590 5
* 112 7534
= 7535 324
spec 5149 1 5150
refl 7533
law 7538
subst 7536 7532 5693 7537 7539
* 5241 1
* 112 5147
= 7541 7542
spec 6826 583 6827
spec 7543 1 7544
subst 7531 7533 7438 7540 7545
subst 7531 7438 7430 7467 7546
refl 7528
law 7548
subst 7530 7523 7430 7547 7549
+ 1 7525
= 7526 7551
refl 7524
law 7553
subst 7552 70 7429 7458 7554
subst 7527 7528 7431 7550 7555
* 7520 1
+ 324 7541
= 7557 7558
+ 127 5
* 7560 1
+ 7481 59
= 7561 7562
all 7563
spec 80 17 2923
spec 7564 5145 7565
spec 7559 1 7566
subst 7522 7524 7431 7556 7567
= 6485 64
= 6484 1
* 7395 17
* 7491 112
= 7572 1
+ 5932 4959
* 51 112
+ 7575 4924
= 7576 1
+ 17 4959
+ 112 4924
= 7579 113
refl 7578
law 7581
subst 7580 4959 5145 5151 7582
+ 1 4924
= 7576 7584
spec 56 17 2923
refl 7574
law 7587
subst 7585 5932 17 7586 7588
subst 7577 7578 7518 7583 7589
* 7491 1
+ 55 5147
= 7591 7592
+ 51 5
* 7594 1
+ 55 59
= 7595 7596
all 7597
spec 80 51 2923
spec 7598 583 7599
spec 7593 17 7600
subst 7573 7574 7518 7590 7601
= 6484 2749
refl 6482
law 7604
subst 7603 844 7395 7417 7605
subst 7570 7571 7518 7602 7606
refl 6483
law 7608
subst 7569 6482 7518 7607 7609
subst 6486 7519 7431 7568 7610
subst 6486 7431 6488 7517 7611
subst 6486 6488 6479 7428 7612
= 169 3968
imp 7614 89
all 7615
imp 7616 89
imp 7617 286
all 7618
all 7619
* 1043 435
s 7621
+ 7622 1
s 2604
* 7624 5
s 7625
= 7623 7626
imp 7627 89
all 7628
imp 7629 89
* 1 7626
+ 7631 7621
= 17 7632
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
imp 7630 7637
imp 7638 89
imp 7639 89
imp 7620 7640
imp 7641 89
imp 7642 89
imp 247 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
* 1511 583
s 7652
+ 7653 1
= 7654 3932
imp 7655 89
all 7656
imp 7657 89
+ 3937 7652
= 17 7659
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
imp 7658 7664
imp 7665 89
imp 7666 89
imp 3929 7667
imp 7668 89
imp 7669 89
imp 247 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
* 6484 1
= 583 7679
imp 4030 7680
imp 7678 7681
imp 4373 7682
= 794 59
imp 7684 89
imp 4603 7685
imp 7686 89
imp 7687 89
imp 4494 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 4152 4153
imp 4079 7697
imp 7696 7698
all 7699
= 4702 2615
imp 7701 89
all 7702
imp 7703 89
imp 7704 191
+ 2615 1
= 7706 1119
imp 7707 89
all 7708
imp 7709 89
+ 4100 112
= 7711 2852
+ 4508 51
= 169 7713
imp 7714 89
all 7715
imp 7716 89
imp 7717 286
all 7718
all 7719
s 4301
* 7721 5
s 7722
= 633 7723
imp 7724 89
all 7725
imp 7726 89
* 1 7723
+ 7728 127
= 17 7729
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
imp 7727 7734
imp 7735 89
imp 7736 89
imp 7720 7737
imp 7738 89
imp 7739 89
imp 247 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 1618
imp 7749 89
imp 7750 89
imp 4748 7751
imp 7752 89
imp 7753 89
imp 7712 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
imp 7710 7768
imp 7769 89
imp 7705 7770
imp 7771 89
imp 7772 2136
imp 7773 89
imp 7774 89
imp 4006 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 4360 2092
imp 2643 7784
imp 7783 7785
all 7786
all 7787
spec 6782 2593 6783
spec 7788 435 7789
spec 7700 6482 7790
spec 7683 1 7791
mp 4165 7792 2923
imp 582 286
all 7794
all 7795
s 2471
= 7654 7797
imp 7798 89
all 7799
imp 7800 89
* 1 7797
+ 7802 7652
= 17 7803
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
imp 7801 7808
imp 7809 89
imp 7810 89
imp 7796 7811
imp 7812 89
imp 7813 89
imp 247 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
subst 7402 2593 7395 7401 7415
subst 7397 7395 2593 7823 7417
imp 1510 5117
imp 7825 89
imp 7826 89
imp 247 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
* 1511 112
s 7836
+ 7837 1
= 7838 1589
imp 7839 89
all 7840
imp 7841 89
+ 1594 7836
= 17 7843
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
imp 7842 7848
imp 7849 89
imp 7850 89
imp 1586 7851
imp 7852 89
imp 7853 89
imp 247 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
imp 7835 7862
spec 884 583 2923
spec 7863 17 7864
mp 1070 7865 2923
subst 7822 844 2593 7824 7866
mp 7651 7793 7867
mp 6444 7868 2923
subst 6481 6483 6479 7613 7869
mp 6480 2923 7870
intro 7871
gen 7872
mp 6446 6478 7873
intro 7874
dne 7875
mp 6407 2923 7876
intro 7877
gen 7878
mp 6374 6406 7879
intro 7880
dne 7881
mp 6372 2923 7882
intro 7883
gen 7884
mp 6370 6371 7885
intro 7886
dne 7887
intro 7888
intro 7889
intro 7890
gen 7891
gen 7892
gen 7893
gen 7894
gen 7895
mp 2703 6357 7896
intro 7897
imp 1460 89
* 17 369
+ 2546 7900
+ 70 7900
= 7901 7902
* 17 632
+ 7904 1
+ 148 1
= 7905 7906
= 7904 148
imp 7907 7908
* 112 634
+ 7910 1
= 7911 8
= 7910 5
imp 7912 7913
all 7914
spec 40 2546 2923
spec 7915 70 7916
spec 7909 7900 7917
* 112 632
+ 7904 7919
= 7920 1
* 18 369
+ 112 17
* 7923 632
= 7924 1
* 632 17
* 193 112
+ 148 7919
= 7927 7928
= 1 435
= 1 7560
mp 2537 2923 2923
intro 7932
intro 7933
mp 2544 2923 7934
intro 7935
dne 7936
= 2156 5
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
= 8 583
imp 7943 89
all 7944
imp 7945 89
imp 7942 7946
spec 1316 127 2923
spec 7947 112 7948
mp 7899 7949 2923
mp 1466 7937 7950
refl 113
law 7952
subst 7931 113 127 7951 7953
refl 127
law 7955
subst 7930 127 113 7954 7956
s 7560
* 7958 112
= 7959 1
+ 17 3888
+ 7429 7961
= 1 7928
= 7928 1
+ 7429 7900
+ 2812 7919
= 7966 7445
= 7919 1
+ 51 112
* 17 7969
+ 51 127
* 112 7971
= 7972 1
* 17 51
+ 7974 3888
* 112 51
+ 7976 4946
+ 1 4946
= 7977 7978
spec 53 17 2923
refl 7975
law 7981
subst 7979 7974 17 7980 7982
* 112 302
+ 7976 324
= 7984 7985
spec 7484 51 7485
spec 7986 112 7987
subst 7973 7975 7961 7983 7988
= 7919 324
= 632 1
+ 112 51
+ 1 127
= 128 7993
spec 15 112 2923
spec 7994 51 7995
+ 127 51
= 1 7997
= 7997 1
+ 112 0
s 8000
+ 127 0
s 8002
= 8003 193
add0 112
law 8005
refl 8001
law 8007
subst 8004 8000 112 8006 8008
addS 112 0
law 8010
subst 7999 8001 369 8009 8011
refl 7992
law 8013
subst 7998 7992 369 8012 8014
subst 7991 7992 7969 7996 8015
refl 7900
law 8017
subst 7990 369 7969 8016 8018
subst 7968 7970 7961 7989 8019
refl 7965
law 8021
subst 7967 7900 7961 8020 8022
+ 1 7919
= 7928 8024
refl 7902
law 8026
subst 8025 70 7429 7458 8027
subst 7964 7965 7962 8023 8028
subst 7963 7902 7962 8029 8027
+ 1 112
+ 51 8031
* 8032 17
+ 5 127
+ 51 8034
* 8035 112
= 8036 1
+ 7429 3888
+ 17 8038
+ 112 7445
+ 2812 113
= 8040 8041
+ 127 8
+ 5 128
= 8043 8044
all 8045
spec 34 17 2923
spec 8046 7429 8047
spec 8042 3888 8048
* 8031 17
+ 5932 8050
* 8034 112
+ 7575 8052
= 8053 1
+ 17 8050
+ 112 8052
= 8056 113
= 8052 1
+ 7429 419
+ 2812 6479
= 8060 7445
= 7481 5666
spec 66 112 2923
spec 8062 17 8063
refl 8059
law 8065
subst 8061 419 3888 8064 8066
* 8034 1
+ 59 7481
= 8068 8069
spec 80 1 2923
spec 79 112 8071
spec 8070 17 8072
subst 8058 8059 8038 8067 8073
refl 8055
law 8075
subst 8057 8050 8038 8074 8076
+ 1 8052
= 8053 8078
refl 8051
law 8080
subst 8079 5932 17 7586 8081
subst 8054 8055 8039 8077 8082
* 8035 1
+ 55 8068
= 8084 8085
spec 7598 8031 7599
spec 8086 17 8087
subst 8037 8051 8039 8083 8088
subst 8037 8039 7962 8049 8089
= 7959 2749
s 113
= 7958 1
+ 8031 51
+ 8034 51
= 8095 1
+ 1 7969
+ 5 302
+ 51 8
= 8098 8099
spec 34 1 2923
spec 33 51 8101
spec 8100 112 8102
+ 1 7992
+ 5 7997
= 8105 8
refl 8104
law 8107
subst 8106 7992 7969 7996 8108
+ 8034 1
= 8110 8044
spec 23 1 2923
spec 22 112 8112
spec 8111 51 8113
subst 8096 8104 8097 8109 8114
subst 8096 8097 8032 8103 8115
s 8031
= 1 8095
+ 8031 0
s 8119
+ 8034 0
s 8121
= 8122 193
add0 8031
law 8124
refl 8120
law 8126
subst 8123 8119 8031 8125 8127
addS 8031 0
law 8129
subst 8096 8120 8117 8128 8130
refl 8094
law 8132
subst 8118 8094 8117 8131 8133
= 7958 193
spec 7994 1 7995
refl 8092
law 8137
subst 8135 113 8031 8136 8138
subst 8093 8117 8094 8134 8139
subst 8093 8094 8032 8116 8140
* 8092 17
refl 8142
law 8143
subst 8091 8092 8032 8141 8144
subst 7960 8033 7962 8090 8145
subst 7960 7962 7902 8030 8146
subst 7929 113 127 7957 8147
* 634 112
= 1 8149
= 18 0
imp 1648 8151
+ 583 435
* 59 8153
= 8154 17
imp 8155 89
imp 999 8156
imp 8157 89
imp 8158 89
imp 1614 8159
imp 8160 89
imp 8161 89
imp 1685 8162
imp 8163 89
imp 8164 89
imp 1650 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 638 8179
imp 8180 89
imp 8152 8181
imp 8182 89
+ 5411 1
= 8184 634
imp 8185 89
all 8186
imp 8187 89
imp 8188 191
= 902 844
imp 8190 89
all 8191
imp 8192 89
= 3560 1043
= 169 2860
imp 8195 89
all 8196
imp 8197 89
imp 8198 286
all 8199
all 8200
s 1157
* 8202 5
s 8203
= 902 8204
imp 8205 89
all 8206
imp 8207 89
* 1 8204
+ 8209 435
= 17 8210
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
imp 8208 8215
imp 8216 89
imp 8217 89
imp 8201 8218
imp 8219 89
imp 8220 89
imp 247 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8229 3588
imp 8230 89
imp 8231 89
imp 8194 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
imp 8193 8246
imp 8247 89
imp 8189 8248
imp 8249 89
* 1 632
= 8149 8251
imp 8250 8252
imp 2977 8253
+ 3523 1
= 8255 844
imp 8256 89
all 8257
imp 8258 89
imp 8259 191
= 2156 938
imp 8261 89
all 8262
imp 8263 89
+ 1043 112
= 8265 1511
= 902 6918
imp 8267 89
all 8268
imp 8269 89
+ 6923 435
= 17 8271
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
imp 8270 8276
imp 8277 89
imp 8278 89
imp 6915 8279
imp 8280 89
imp 8281 89
imp 247 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
all 8288
imp 8289 89
= 633 8204
imp 8291 89
all 8292
imp 8293 89
+ 8209 127
= 17 8295
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
imp 8294 8300
imp 8301 89
imp 8302 89
imp 8201 8303
imp 8304 89
imp 8305 89
imp 247 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
all 8312
imp 8313 89
imp 8314 1618
imp 8315 89
imp 8316 89
imp 8290 8317
imp 8318 89
imp 8319 89
imp 8266 8320
imp 8321 89
imp 8322 89
all 8323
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
imp 8264 8334
imp 8335 89
imp 8260 8336
imp 8337 89
* 1 634
= 973 8339
imp 8338 8340
imp 3075 8341
all 8342
+ 5162 1
= 8344 369
imp 8345 89
all 8346
imp 8347 89
imp 8348 191
= 1912 1476
= 902 7013
imp 8351 89
all 8352
imp 8353 89
+ 7018 435
= 17 8355
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
imp 8354 8360
imp 8361 89
imp 8362 89
imp 7010 8363
imp 8364 89
imp 8365 89
imp 247 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
imp 8374 1951
imp 8375 89
imp 8376 89
imp 8350 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
imp 5976 8391
imp 8392 89
imp 8349 8393
imp 8394 89
= 939 2472
imp 8395 8396
imp 3217 8397
all 8398
all 8399
spec 2478 127 2923
spec 8400 112 8401
spec 8343 17 8402
spec 8254 18 8403
mp 2511 8404 2923
= 113 0
imp 8188 8406
+ 590 127
* 59 8408
= 8409 17
imp 8410 89
imp 999 8411
imp 8412 89
imp 8413 89
imp 3585 8414
imp 8415 89
imp 8416 89
imp 8229 8417
imp 8418 89
imp 8419 89
imp 8194 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
imp 8193 8434
imp 8435 89
imp 8407 8436
imp 8437 89
imp 3609 8438
imp 2977 8439
= 1097 844
imp 8441 89
all 8442
imp 8443 89
imp 8444 191
= 2156 590
imp 8446 89
all 8447
imp 8448 89
= 8265 894
imp 1147 8317
imp 8451 89
imp 8452 89
imp 8450 8453
imp 8454 89
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 8449 8467
imp 8468 89
imp 8445 8469
imp 8470 89
imp 8259 216
imp 8314 1692
imp 8473 89
imp 8474 89
imp 8290 8475
imp 8476 89
imp 8477 89
imp 8266 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
imp 8264 8492
imp 8493 89
imp 8472 8494
imp 8495 89
imp 8471 8496
imp 3075 8497
all 8498
= 2841 369
imp 8500 89
all 8501
imp 8502 89
imp 8503 191
= 1912 1035
imp 2887 1951
imp 8506 89
imp 8507 89
imp 8505 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
imp 8519 89
all 8520
imp 8521 89
imp 6035 8522
imp 8523 89
imp 8504 8524
imp 8525 89
imp 8348 216
imp 8374 2010
imp 8528 89
imp 8529 89
imp 8350 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 5976 8544
imp 8545 89
imp 8527 8546
imp 8547 89
imp 8526 8548
imp 3217 8549
all 8550
all 8551
spec 2036 127 2923
spec 8552 112 8553
spec 8499 17 8554
spec 8440 5 8555
mp 2511 8556 2923
mp 2536 8557 2923
mp 8183 8405 8558
refl 7926
law 8560
subst 8150 7926 7922 8559 8561
subst 7925 7926 7902 8148 8562
+ 2812 7961
+ 5 8564
= 1 7924
* 6316 7969
+ 17 112
* 8568 7971
= 8569 1
+ 5 2812
+ 8571 7961
+ 17 6794
+ 8573 1
+ 6794 1
+ 17 8575
= 8574 8576
+ 112 8
= 159 8578
all 8579
spec 23 5 2923
spec 8580 2812 8581
spec 8577 7961 8582
* 5 7969
+ 8584 7970
* 17 7971
+ 8586 7972
= 8587 1
+ 8571 7970
+ 8573 7972
= 8590 8574
refl 8589
law 8592
subst 8591 7970 7961 7989 8593
+ 1 7972
= 8587 8595
= 8586 1
+ 7495 2812
+ 7974 6794
+ 1 6794
= 8599 8600
spec 53 5 2923
refl 8598
law 8603
subst 8601 7495 5 8602 8604
* 17 302
+ 7974 70
= 8606 8607
all 7479
spec 74 5 2923
spec 8609 51 8610
spec 8608 112 8611
subst 8597 8598 8571 8605 8612
refl 8585
law 8614
subst 8596 8584 8571 8613 8615
subst 8588 8589 8572 8594 8616
* 8568 1
+ 70 324
= 8618 8619
* 135 1
+ 324 59
= 8621 8622
all 8623
spec 80 5 2923
spec 8624 17 8625
spec 8620 7969 8626
subst 8570 8585 8572 8617 8627
subst 8570 8572 8565 8583 8628
* 6316 369
* 8568 632
= 8631 8618
refl 8630
law 8633
subst 8632 369 7969 8016 8634
= 7924 8251
= 113 8031
spec 15 17 2923
spec 8637 5 8638
refl 7922
law 8640
subst 8636 18 6316 8639 8641
subst 7925 8630 8567 8635 8642
subst 7925 8567 8565 8629 8643
subst 8566 7922 8565 8644 8641
+ 8571 7900
+ 8573 7919
= 8647 8574
refl 8646
law 8649
subst 8648 7900 7961 8020 8650
= 7920 8024
= 7904 1
= 7904 70
refl 2546
law 8655
subst 8654 369 7969 8016 8656
subst 8653 8584 8571 8613 8657
refl 7901
law 8659
subst 8652 2546 8571 8658 8660
subst 7921 8646 8572 8651 8661
subst 7921 8572 8565 8583 8662
subst 7921 8565 7922 8645 8663
subst 7921 7922 7902 8563 8664
mp 7903 7918 8665
mp 2547 2923 8666
intro 8667
= 7904 64
imp 2240 191
imp 2160 8670
= 1097 17
imp 8672 89
all 8673
imp 8674 89
imp 8675 191
= 25 590
imp 8677 89
all 8678
imp 8679 89
= 1033 894
imp 1147 1735
imp 8682 89
imp 8683 89
imp 8681 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
imp 8680 8698
imp 8699 89
imp 8676 8700
imp 8701 89
imp 8702 191
imp 8675 8703
all 8704
spec 1760 127 2923
spec 8705 112 8706
spec 8671 17 8707
mp 1460 8708 2923
mp 2511 8709 2923
subst 5748 17 0 8710 5756
* 0 5
= 8251 8712
= 1 17
imp 3609 191
imp 3554 8715
spec 8705 369 8706
spec 8716 5 8717
= 128 632
imp 8719 89
all 8720
imp 8721 89
imp 2939 7941
imp 2160 8723
= 1097 5
imp 8725 89
all 8726
imp 8727 89
imp 108 8728
imp 8675 8729
all 8730
spec 125 632 2923
spec 8731 112 8732
spec 8724 369 8733
mp 1460 8734 2923
spec 102 112 2923
mp 8722 8735 8736
mp 1572 8718 8737
mp 2536 8738 2923
refl 5
law 8740
subst 8714 5 0 8739 8741
* 0 632
= 8743 1
= 1 8712
spec 49 1 2923
refl 48
law 8747
subst 8745 48 0 8746 8748
* 0 7969
spec 49 7969 2923
= 8743 48
* 0 369
refl 8753
law 8754
subst 8752 369 7969 8016 8755
subst 8744 8750 0 8751 8756
subst 8744 0 48 8749 8757
subst 8713 0 5 8742 8758
subst 8669 0 17 8711 8759
mp 2547 2923 8760
intro 8761
mp 7899 8668 8762
intro 8763
dne 8764
intro 8765
intro 8766
intro 8767
gen 8768
gen 8769
gen 8770
gen 8771
gen 8772
mp 2555 7898 8773
intro 8774
imp 1765 89
= 902 5
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
= 8 435
imp 8782 89
all 8783
imp 8784 89
imp 8781 8785
spec 1316 112 2923
spec 8786 17 8787
mp 8776 8788 2923
= 7926 2546
imp 901 3436
imp 8791 89
imp 8792 89
imp 247 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
all 8802
spec 888 127 2923
= 8149 7904
* 844 127
= 8806 7910
imp 999 89
all 8808
spec 888 17 2923
* 938 435
* 127 844
= 8811 8812
= 69 193
imp 8814 89
all 8815
= 59 0
imp 8817 89
spec 198 59 2923
= 0 59
= 0 1
imp 8821 89
imp 315 8822
spec 189 0 2923
spec 8823 59 8824
= 302 148
imp 8826 89
all 8827
imp 8828 89
imp 315 8829
imp 564 8830
spec 322 5 2923
spec 8831 1 8832
imp 7835 315
spec 1726 583 2923
spec 8834 5 8835
mp 1820 8836 2923
mp 311 8833 8837
imp 6368 315
spec 1726 112 2923
spec 8839 1 8840
mp 999 8841 2923
mp 315 8838 8842
mp 319 8825 8843
= 1 69
refl 59
law 8846
subst 8845 59 0 2923 8847
mp 8820 8844 8848
intro 8849
mp 8818 8819 8850
* 903 583
* 435 938
= 8852 8853
* 8852 193
* 8853 193
= 8855 8856
* 1043 590
* 8858 193
* 583 903
* 8860 193
= 8859 8861
= 8858 8860
imp 8862 8863
* 1511 761
* 8865 193
= 8866 221
= 8865 5
imp 8867 8868
all 8869
spec 229 8852 2923
spec 8870 8853 8871
spec 8864 1 8872
* 8858 1
* 8860 1
= 8874 8875
* 8858 419
= 8877 1
* 69 583
* 903 8879
* 8853 69
* 419 590
* 1043 8882
= 8883 1
* 903 112
* 1043 127
= 8886 1
* 938 17
* 8888 5
* 8889 435
* 8885 17
* 8891 583
= 8892 1
* 5 6497
* 435 590
* 17 8895
* 5 8896
+ 8894 8897
* 8860 419
= 1 8899
= 8899 1
+ 435 8895
* 8902 3878
* 583 761
+ 583 8904
* 8905 3888
= 8906 1
* 435 3878
* 8895 3878
+ 8908 8909
* 583 3888
* 8904 3888
+ 8911 8912
= 8913 1
+ 8894 8909
* 112 583
* 17 8916
+ 8917 8912
+ 8917 1
= 8918 8919
= 8912 1
* 17 590
* 5 8922
* 435 8923
* 17 5570
* 583 8925
= 8926 1
* 435 8922
* 5 8928
* 583 5570
* 17 8930
= 8931 70
= 8930 1
* 6497 590
* 8916 1
* 112 7532
= 8935 8936
spec 6826 435 6827
spec 8937 590 8938
* 6856 590
* 583 112
* 8941 761
* 1 761
= 8942 8943
= 7532 5693
spec 66 435 2923
spec 8945 17 8946
refl 8940
law 8948
subst 8944 6856 6497 8947 8949
= 1 8942
* 8941 1
* 583 324
= 8952 8953
* 7534 1
* 590 59
= 8955 8956
all 8957
spec 86 435 2923
spec 8958 17 8959
spec 8954 590 8960
subst 8951 8940 8928 8961 8949
subst 8933 8940 8934 8950 8962
subst 8933 8934 8896 8939 8963
refl 8929
law 8965
subst 8932 8928 8896 8964 8966
* 2339 8922
= 7523 7533
spec 6805 435 6806
spec 8969 8922 8970
* 435 5
* 8972 8922
* 4959 5570
* 1 5570
= 8974 8975
spec 8945 5 8946
refl 8973
law 8978
subst 8976 8972 2339 8977 8979
= 1 8974
* 4959 1
* 583 70
= 8982 8983
spec 8958 5 8959
spec 8984 8922 8985
subst 8981 8973 8924 8986 8979
subst 8927 8973 8968 8980 8987
subst 8927 8968 8929 8971 8988
subst 8927 8929 8897 8967 8989
* 590 3878
* 435 8991
* 761 3888
* 583 8993
= 8994 7532
= 8993 1
* 590 17
* 5 8997
* 761 112
* 17 8999
= 9000 70
* 761 1
= 9002 8943
spec 66 590 2923
spec 9003 17 9004
refl 8998
law 9006
subst 9001 8997 8922 9005 9007
* 2370 17
* 17 761
* 9010 1
* 17 9002
= 9011 9012
spec 6805 590 6806
spec 9013 17 9014
* 7534 17
* 761 17
* 9017 112
= 9018 2749
spec 9003 5 9004
refl 9016
law 9021
subst 9019 7534 2370 9020 9022
= 1 9018
* 9017 1
* 761 70
= 9025 9026
* 4978 1
* 794 59
= 9028 9029
all 9030
spec 86 590 2923
spec 9031 5 9032
spec 9027 17 9033
subst 9024 9016 8991 9034 9022
subst 8996 9016 9009 9023 9035
subst 8996 9009 8998 9015 9036
subst 8996 8998 8923 9008 9037
refl 8992
law 9039
subst 8995 8991 8923 9038 9040
* 8904 1
* 583 9002
= 9042 9043
spec 8958 590 8959
spec 9044 3878 9045
subst 8921 8992 8924 9041 9046
subst 8921 8924 8897 8990 9047
refl 8915
law 9049
subst 8920 8909 8897 9048 9050
+ 1 8912
= 8913 9052
= 8911 1
* 5 6856
* 17 8941
= 9056 70
refl 9055
law 9058
subst 9057 6856 6497 8947 9059
* 2339 17
spec 8969 17 8970
* 8972 17
* 4959 112
= 9064 2749
refl 9063
law 9066
subst 9065 8972 2339 8977 9067
= 1 9064
spec 8984 17 8985
subst 9069 9063 8908 9070 9067
subst 9054 9063 9061 9068 9071
subst 9054 9061 9055 9062 9072
subst 9054 9055 8894 9060 9073
refl 8910
law 9075
subst 9053 8908 8894 9074 9076
subst 8914 8915 8898 9051 9077
* 8905 1
+ 7532 9042
= 9079 9080
* 4374 1
+ 5147 59
= 9082 9083
all 9084
spec 80 435 2923
spec 9085 8895 9086
spec 9081 3878 9087
subst 8907 8910 8898 9078 9088
* 8902 69
* 8905 419
= 9091 9079
refl 9090
law 9093
subst 9092 69 3878 6814 9094
* 1 419
= 8899 9096
= 8860 1
* 435 7491
+ 51 761
* 583 9100
= 9101 1
* 435 51
+ 9103 8895
* 583 51
+ 9105 8904
+ 1 8904
= 9106 9107
spec 53 435 2923
refl 9104
law 9110
subst 9108 9103 435 9109 9111
* 583 302
+ 9105 7532
= 9113 9114
* 590 8
+ 7534 5147
= 9116 9117
all 9118
spec 74 435 2923
spec 9119 51 9120
spec 9115 590 9121
subst 9102 9104 8902 9112 9122
= 8860 7532
= 903 1
+ 1 761
= 3082 9126
spec 15 590 2923
spec 9127 51 9128
= 1 2564
= 2564 1
+ 761 0
s 9132
= 9133 193
add0 590
law 9135
refl 7404
law 9137
subst 9134 7403 590 9136 9138
addS 590 0
law 9140
subst 9131 7404 938 9139 9141
refl 6408
law 9143
subst 9130 6408 938 9142 9144
subst 9125 6408 7491 9129 9145
refl 8853
law 9147
subst 9124 938 7491 9146 9148
subst 9098 9099 8902 9123 9149
refl 8881
law 9151
subst 9097 8853 8902 9150 9152
subst 8901 9090 8903 9095 9153
subst 8901 8903 8898 9089 9154
subst 8900 8881 8898 9155 9152
+ 3878 8923
* 9157 435
+ 3888 8925
* 9159 583
= 9160 1
* 3878 435
* 8923 435
+ 9162 9163
* 3888 583
* 8925 583
+ 9165 9166
= 9167 1
+ 8894 9163
+ 8917 9166
= 9170 8919
= 9166 1
* 8922 435
* 5 9173
* 5570 583
* 17 9175
= 9176 70
= 9175 1
* 590 435
* 17 9179
* 761 583
* 112 9181
= 9182 324
spec 9003 435 9004
refl 9180
law 9185
subst 9183 9179 8895 9184 9186
* 5570 1
* 112 9002
= 9188 9189
spec 6826 590 6827
spec 9190 435 9191
subst 9178 9180 8896 9187 9192
refl 9174
law 9194
subst 9177 9173 8896 9193 9195
* 8925 1
* 17 9188
= 9197 9198
spec 6805 8922 6806
spec 9199 435 9200
subst 9172 9174 8897 9196 9201
refl 9169
law 9203
subst 9171 9163 8897 9202 9204
+ 1 9166
= 9167 9206
spec 6801 435 6807
refl 9164
law 9209
subst 9207 9162 8894 9208 9210
subst 9168 9169 8898 9205 9211
* 9159 1
+ 6799 9197
= 9213 9214
+ 4946 5
* 9216 1
* 4946 1
+ 9218 59
= 9217 9219
all 9220
spec 80 3878 2923
spec 9221 8923 9222
spec 9215 435 9223
subst 9161 9164 8898 9212 9224
= 8892 5693
= 8891 1
+ 17 8922
* 9228 5
+ 112 5570
* 9230 17
= 9231 1
* 8922 5
+ 69 9233
* 5570 17
+ 419 9235
= 9236 1
+ 3878 9233
+ 3888 9235
= 9239 3893
= 9235 1
* 17 2370
* 112 9010
= 9243 1
* 3878 590
spec 6801 590 6807
* 69 590
* 419 761
= 9248 8943
refl 9247
law 9250
subst 9249 69 3878 6814 9251
= 1 9248
spec 6821 590 6828
subst 9253 9247 9242 9254 9251
subst 9244 9247 9245 9252 9255
subst 9244 9245 8923 9246 9256
* 17 7534
* 112 9017
= 9259 324
refl 9258
law 9261
subst 9260 7534 2370 9020 9262
spec 9190 5 9191
subst 9241 9258 9242 9263 9264
subst 9241 9242 8923 9257 9265
refl 9238
law 9267
subst 9240 9233 8923 9266 9268
+ 1 9235
= 9236 9270
refl 9234
law 9272
subst 9271 69 3878 6814 9273
subst 9237 9238 9157 9269 9274
* 9230 1
+ 324 9188
= 9276 9277
spec 7564 8922 7565
spec 9278 5 9279
subst 9232 9234 9157 9275 9280
= 8891 7429
= 8885 1
* 7491 17
* 9100 112
= 9285 1
+ 5932 8997
+ 7575 8999
= 9288 1
+ 17 8997
+ 112 8999
= 9291 113
refl 9290
law 9293
subst 9292 8997 8922 9005 9294
+ 1 8999
= 9288 9296
refl 9287
law 9298
subst 9297 5932 17 7586 9299
subst 9289 9290 9228 9295 9300
* 9100 1
+ 55 9002
= 9302 9303
spec 7598 590 7599
spec 9304 17 9305
subst 9286 9287 9228 9301 9306
= 8885 2749
refl 8888
law 9309
subst 9308 938 7491 9146 9310
subst 9283 9284 9228 9307 9311
refl 8889
law 9313
subst 9282 8888 9228 9312 9314
subst 9227 9229 9157 9281 9315
refl 8890
law 9317
subst 9226 8889 9157 9316 9318
subst 8893 9158 8898 9225 9319
subst 8893 8898 8881 9156 9320
= 1 8892
* 1511 435
s 9323
+ 9324 1
= 9325 1589
imp 9326 89
all 9327
imp 9328 89
+ 1594 9323
= 17 9330
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
imp 9329 9335
imp 9336 89
imp 9337 89
imp 1586 9338
imp 9339 89
imp 9340 89
imp 247 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
* 1476 583
s 9350
+ 9351 1
= 9352 1660
imp 9353 89
all 9354
imp 9355 89
+ 1665 9350
= 17 9357
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
imp 9356 9362
imp 9363 89
imp 9364 89
imp 1657 9365
imp 9366 89
imp 9367 89
imp 247 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
+ 938 127
= 9377 903
+ 1921 1
= 9379 903
imp 9380 89
all 9381
imp 9382 89
= 435 0
imp 9383 9384
= 2841 1043
imp 9386 89
all 9387
imp 9388 89
= 7002 1157
= 902 7117
imp 9391 89
all 9392
imp 9393 89
+ 7122 435
= 17 9395
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
imp 9394 9400
imp 9401 89
imp 9402 89
imp 7114 9403
imp 9404 89
imp 9405 89
imp 247 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
* 59 794
= 9415 17
imp 9416 89
imp 999 9417
imp 9418 89
imp 9419 89
imp 7038 9420
imp 9421 89
imp 9422 89
imp 9414 9423
imp 9424 89
imp 9425 89
imp 9390 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
imp 9389 9440
imp 9441 89
imp 9385 9442
imp 9443 89
+ 1587 1
= 9445 1043
imp 9446 89
all 9447
imp 9448 89
= 583 0
imp 9449 9450
= 3076 1511
imp 9452 89
all 9453
imp 9454 89
= 7106 1120
= 902 7223
imp 9457 89
all 9458
imp 9459 89
+ 7228 435
= 17 9461
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
imp 9460 9466
imp 9467 89
imp 9468 89
imp 7220 9469
imp 9470 89
imp 9471 89
imp 247 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
* 59 894
= 9481 17
imp 9482 89
imp 999 9483
imp 9484 89
imp 9485 89
imp 7142 9486
imp 9487 89
imp 9488 89
imp 9480 9489
imp 9490 89
imp 9491 89
imp 9456 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
imp 9455 9506
imp 9507 89
imp 9451 9508
imp 9509 89
+ 903 435
= 9511 1043
* 1157 590
s 9513
+ 9514 1
= 9515 8204
imp 9516 89
all 9517
imp 9518 89
+ 8209 9513
= 17 9520
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
imp 9519 9525
imp 9526 89
imp 9527 89
imp 8201 9528
imp 9529 89
imp 9530 89
imp 247 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
* 8885 1
* 9540 583
= 9541 8886
imp 8801 9542
imp 9376 9543
imp 9539 9544
imp 9512 9545
imp 9510 9546
+ 1658 1
= 9548 1511
imp 9549 89
all 9550
imp 9551 89
= 590 0
imp 9552 9553
= 3218 1476
imp 9555 89
all 9556
imp 9557 89
= 7212 2860
= 169 4721
imp 9560 89
all 9561
imp 9562 89
imp 9563 286
all 9564
all 9565
s 4273
* 9567 5
s 9568
= 902 9569
imp 9570 89
all 9571
imp 9572 89
* 1 9569
+ 9574 435
= 17 9575
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
imp 9573 9580
imp 9581 89
imp 9582 89
imp 9566 9583
imp 9584 89
imp 9585 89
imp 247 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
* 59 1035
= 9595 17
imp 9596 89
imp 999 9597
imp 9598 89
imp 9599 89
imp 7248 9600
imp 9601 89
imp 9602 89
imp 9594 9603
imp 9604 89
imp 9605 89
imp 9559 9606
imp 9607 89
imp 9608 89
all 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
all 9618
imp 9619 89
imp 9558 9620
imp 9621 89
imp 9554 9622
imp 9623 89
+ 1043 583
= 9625 1511
* 1120 761
s 9627
+ 9628 1
= 9629 6918
imp 9630 89
all 9631
imp 9632 89
+ 6923 9627
= 17 9634
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
imp 9633 9639
imp 9640 89
imp 9641 89
imp 6915 9642
imp 9643 89
imp 9644 89
imp 247 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
all 9651
imp 9652 89
imp 1042 5061
imp 9654 89
imp 9655 89
imp 247 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
= 2948 9323
imp 9664 9665
imp 8314 9666
imp 9653 9667
imp 9626 9668
imp 9624 9669
all 9670
+ 8202 1
= 9672 1476
imp 9673 89
all 9674
imp 9675 89
= 761 0
imp 9676 9677
= 4252 1157
imp 9679 89
all 9680
imp 9681 89
+ 2860 112
= 9683 3097
= 169 6686
imp 9685 89
all 9686
imp 9687 89
imp 9688 286
all 9689
all 9690
s 4516
* 9692 5
s 9693
= 902 9694
imp 9695 89
all 9696
imp 9697 89
* 1 9694
+ 9699 435
= 17 9700
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
imp 9698 9705
imp 9706 89
imp 9707 89
imp 9691 9708
imp 9709 89
imp 9710 89
imp 247 9711
imp 9712 89
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
= 633 9569
imp 9720 89
all 9721
imp 9722 89
+ 9574 127
= 17 9724
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
imp 9723 9729
imp 9730 89
imp 9731 89
imp 9566 9732
imp 9733 89
imp 9734 89
imp 247 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
* 59 1156
= 9744 17
imp 9745 89
imp 999 9746
imp 9747 89
imp 9748 89
imp 9743 9749
imp 9750 89
imp 9751 89
imp 9719 9752
imp 9753 89
imp 9754 89
imp 9684 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
imp 9682 9769
imp 9770 89
imp 9678 9771
imp 9772 89
+ 1511 590
= 9774 1476
imp 7835 1186
imp 6943 9776
imp 8374 9777
imp 9775 9778
imp 9773 9779
all 9780
all 9781
+ 6916 1
= 9783 1157
imp 9784 89
all 9785
imp 9786 89
= 794 0
imp 9787 9788
= 4495 1120
imp 9790 89
all 9791
imp 9792 89
+ 3097 112
= 9794 3237
s 4713
= 169 9796
imp 9797 89
all 9798
imp 9799 89
imp 9800 286
all 9801
all 9802
s 4721
* 9804 5
s 9805
= 902 9806
imp 9807 89
all 9808
imp 9809 89
* 1 9806
+ 9811 435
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
imp 247 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
= 633 9694
imp 9832 89
all 9833
imp 9834 89
+ 9699 127
= 17 9836
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
imp 9835 9841
imp 9842 89
imp 9843 89
imp 9691 9844
imp 9845 89
imp 9846 89
imp 247 9847
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
all 9853
imp 9854 89
* 59 1119
= 9856 17
imp 9857 89
imp 999 9858
imp 9859 89
imp 9860 89
imp 9855 9861
imp 9862 89
imp 9863 89
imp 9831 9864
imp 9865 89
imp 9866 89
imp 9795 9867
imp 9868 89
imp 9869 89
all 9870
imp 9871 89
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
imp 9793 9881
imp 9882 89
imp 9789 9883
imp 9884 89
imp 999 9416
imp 7038 9886
imp 9414 9887
imp 9390 9888
imp 9885 9889
all 9890
all 9891
all 9892
+ 7011 1
= 9894 1120
imp 9895 89
all 9896
imp 9897 89
imp 9898 1102
= 4702 2860
imp 9900 89
all 9901
imp 9902 89
+ 3237 112
= 9904 4273
s 6678
= 169 9906
imp 9907 89
all 9908
imp 9909 89
imp 9910 286
all 9911
all 9912
s 6686
* 9914 5
s 9915
= 902 9916
imp 9917 89
all 9918
imp 9919 89
* 1 9916
+ 9921 435
= 17 9922
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
imp 9920 9927
imp 9928 89
imp 9929 89
imp 9913 9930
imp 9931 89
imp 9932 89
imp 247 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
= 633 9806
imp 9942 89
all 9943
imp 9944 89
+ 9811 127
= 17 9946
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
imp 9945 9951
imp 9952 89
imp 9953 89
imp 9803 9954
imp 9955 89
imp 9956 89
imp 247 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
all 9963
imp 9964 89
imp 9965 1190
imp 9966 89
imp 9967 89
imp 9941 9968
imp 9969 89
imp 9970 89
imp 9905 9971
imp 9972 89
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
all 9977
imp 9978 89
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
imp 9903 9985
imp 9986 89
imp 9899 9987
imp 9988 89
imp 7142 1443
imp 9480 9990
imp 9456 9991
imp 9989 9992
all 9993
all 9994
all 9995
all 9996
+ 7115 1
= 9998 583
imp 9999 89
all 10000
imp 10001 89
imp 10002 1102
= 1104 3097
imp 10004 89
all 10005
imp 10006 89
= 1109 4516
v n23
s 10009
= 169 10010
imp 10011 89
all 10012
imp 10013 89
imp 10014 286
all 10015
all 10016
s 9796
* 10018 5
s 10019
= 902 10020
imp 10021 89
all 10022
imp 10023 89
* 1 10020
+ 10025 435
= 17 10026
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
imp 10024 10031
imp 10032 89
imp 10033 89
imp 10017 10034
imp 10035 89
imp 10036 89
imp 247 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
all 10043
imp 10044 89
imp 10045 1193
imp 10046 89
imp 10047 89
imp 10008 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
all 10060
imp 10061 89
imp 10007 10062
imp 10063 89
imp 10003 10064
imp 10065 89
= 1033 2860
imp 9594 1444
imp 10067 10068
imp 10066 10069
all 10070
all 10071
all 10072
all 10073
all 10074
spec 1453 903 2923
spec 10075 938 10076
spec 9997 435 10077
spec 9893 127 10078
spec 9782 8885 10079
spec 9671 8888 10080
spec 9547 5 10081
mp 9444 10082 2923
= 9511 1
s 8408
+ 761 435
s 10086
= 10087 193
refl 10085
law 10089
subst 10088 8408 761 2923 10090
+ 127 590
+ 51 10092
= 1 10087
= 10087 1
+ 10092 51
+ 435 761
+ 10097 51
= 10098 1
+ 127 7491
+ 435 302
+ 51 2162
= 10101 10102
+ 583 8
+ 5 1104
= 10104 10105
all 10106
spec 34 127 2923
spec 10107 51 10108
spec 10103 590 10109
+ 127 6408
+ 435 2564
= 10112 2162
refl 10111
law 10114
subst 10113 6408 7491 9129 10115
+ 10097 1
+ 435 3082
= 10117 10118
+ 4166 1
= 10120 10104
all 10121
spec 23 127 2923
spec 10122 590 10123
spec 10119 51 10124
subst 10099 10111 10100 10116 10125
subst 10099 10100 10093 10110 10126
s 10092
= 1 10098
+ 10092 0
s 10130
+ 10097 0
s 10132
= 10133 193
add0 10092
law 10135
refl 10131
law 10137
subst 10134 10130 10092 10136 10138
addS 10092 0
law 10140
subst 10099 10131 10128 10139 10141
refl 10096
law 10143
subst 10129 10096 10128 10142 10144
spec 9127 127 9128
subst 10088 8408 10092 10146 10090
subst 10095 10128 10096 10145 10147
subst 10095 10096 10093 10127 10148
subst 10094 10085 10093 10149 10090
+ 7491 127
+ 9100 435
= 10152 1
+ 51 8408
+ 51 10086
= 10155 302
refl 10154
law 10157
subst 10156 8408 10092 10146 10158
+ 9100 1
+ 51 3082
= 10160 10161
+ 7594 1
= 10163 8099
all 10164
spec 23 51 2923
spec 10165 590 10166
spec 10162 127 10167
subst 10153 10154 10093 10159 10168
+ 1 435
= 9511 10170
refl 9377
law 10172
subst 10171 938 7491 9146 10173
subst 10084 10151 10093 10169 10174
subst 10084 10093 10085 10150 10175
subst 10084 10085 903 10091 10176
mp 9378 10083 10177
= 2156 1478
imp 10179 89
all 10180
imp 10181 89
+ 1483 583
= 17 10183
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
imp 10182 10188
imp 10189 89
imp 10190 89
imp 1475 10191
imp 10192 89
imp 10193 89
imp 247 10194
imp 10195 89
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
= 736 1159
imp 10203 89
all 10204
imp 10205 89
+ 1164 112
= 17 10207
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
imp 10206 10212
imp 10213 89
imp 10214 89
imp 1155 10215
imp 10216 89
imp 10217 89
imp 247 10218
imp 10219 89
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
all 10224
imp 10225 89
* 1157 112
s 10227
+ 10228 1
= 10229 8204
imp 10230 89
all 10231
imp 10232 89
+ 8209 10227
= 17 10234
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
imp 10233 10239
imp 10240 89
imp 10241 89
imp 8201 10242
imp 10243 89
imp 10244 89
imp 247 10245
imp 10246 89
imp 10247 89
all 10248
imp 10249 89
imp 10250 89
all 10251
imp 10252 89
imp 10226 10253
spec 884 761 2923
spec 10254 112 10255
mp 10202 10256 2923
mp 9376 10178 10257
= 736 1478
imp 10259 89
all 10260
imp 10261 89
+ 1483 112
= 17 10263
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
imp 10262 10268
imp 10269 89
imp 10270 89
imp 1475 10271
imp 10272 89
imp 10273 89
imp 247 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
* 1476 112
s 10283
+ 10284 1
= 10285 1660
imp 10286 89
all 10287
imp 10288 89
+ 1665 10283
= 17 10290
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
imp 10289 10295
imp 10296 89
imp 10297 89
imp 1657 10298
imp 10299 89
imp 10300 89
imp 247 10301
imp 10302 89
imp 10303 89
all 10304
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 10282 10309
spec 884 590 2923
spec 10310 17 10311
mp 1796 10312 2923
mp 9349 10258 10313
mp 965 10314 2923
subst 9322 8890 8885 10315 9318
subst 8887 8890 8881 9321 10316
* 1043 1
= 8883 10318
= 8408 761
imp 3080 9450
imp 3148 9486
imp 10322 89
imp 10323 89
imp 3124 10324
imp 10325 89
imp 10326 89
imp 3088 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
imp 3086 10341
imp 10342 89
imp 10321 10343
imp 10344 89
imp 4180 9553
imp 4212 9600
imp 10347 89
imp 10348 89
imp 3264 10349
imp 10350 89
imp 10351 89
imp 4188 10352
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 4186 10366
imp 10367 89
imp 10346 10368
imp 10369 89
= 10086 794
= 1097 1159
imp 10372 89
all 10373
imp 10374 89
+ 1164 590
= 17 10376
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
imp 10375 10381
imp 10382 89
imp 10383 89
imp 1155 10384
imp 10385 89
imp 10386 89
imp 247 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
* 324 590
= 10396 127
imp 8801 10397
imp 10202 10398
imp 10395 10399
imp 10371 10400
imp 10370 10401
imp 4388 9677
imp 4420 9749
imp 10404 89
imp 10405 89
imp 4300 10406
imp 10407 89
imp 10408 89
imp 4396 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
all 10415
imp 10416 89
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
all 10421
imp 10422 89
imp 4394 10423
imp 10424 89
imp 10403 10425
imp 10426 89
+ 794 583
= 10428 894
= 2841 1122
imp 10430 89
all 10431
imp 10432 89
+ 1127 761
= 17 10434
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
imp 10433 10439
imp 10440 89
imp 10441 89
imp 1118 10442
imp 10443 89
imp 10444 89
imp 247 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
= 1185 435
imp 9664 10454
imp 1184 10455
imp 10453 10456
imp 10429 10457
imp 10427 10458
all 10459
imp 4629 9788
imp 4661 9861
imp 10462 89
imp 10463 89
imp 4543 10464
imp 10465 89
imp 10466 89
imp 4637 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
imp 4635 10481
imp 10482 89
imp 10461 10483
imp 10484 89
+ 894 590
= 10486 1035
imp 7835 9416
imp 3013 10488
imp 2887 10489
imp 10487 10490
imp 10485 10491
all 10492
all 10493
= 894 0
imp 6594 10495
* 59 1148
= 10497 17
imp 10498 89
imp 999 10499
imp 10500 89
imp 10501 89
imp 6626 10502
imp 10503 89
imp 10504 89
imp 4748 10505
imp 10506 89
imp 10507 89
imp 6602 10508
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
all 10520
imp 10521 89
imp 6600 10522
imp 10523 89
imp 10496 10524
imp 10525 89
imp 999 9482
imp 3148 10527
imp 3124 10528
imp 3088 10529
imp 10526 10530
all 10531
all 10532
all 10533
= 6667 1119
imp 10535 89
all 10536
imp 10537 89
imp 10538 1102
+ 1119 1
= 10540 1148
imp 10541 89
all 10542
imp 10543 89
+ 2852 112
= 10545 3089
= 633 4723
imp 10547 89
all 10548
imp 10549 89
+ 4728 127
= 17 10551
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
imp 10550 10556
imp 10557 89
imp 10558 89
imp 4720 10559
imp 10560 89
imp 10561 89
imp 247 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
imp 10570 1190
imp 10571 89
imp 10572 89
imp 6713 10573
imp 10574 89
imp 10575 89
imp 10546 10576
imp 10577 89
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
imp 10544 10590
imp 10591 89
imp 10539 10592
imp 10593 89
imp 4212 1443
imp 3264 10595
imp 4188 10596
imp 10594 10597
all 10598
all 10599
all 10600
all 10601
+ 3097 1
= 10603 583
imp 10604 89
all 10605
imp 10606 89
imp 10607 1102
= 1104 1111
imp 10609 89
all 10610
imp 10611 89
= 1109 3229
= 169 10009
imp 10614 89
all 10615
imp 10616 89
imp 10617 286
all 10618
all 10619
* 9796 5
s 10621
= 902 10622
imp 10623 89
all 10624
imp 10625 89
* 1 10622
+ 10627 435
= 17 10628
imp 10629 89
all 10630
imp 10631 89
imp 10632 89
imp 10626 10633
imp 10634 89
imp 10635 89
imp 10620 10636
imp 10637 89
imp 10638 89
imp 247 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 10647 1193
imp 10648 89
imp 10649 89
imp 10613 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
all 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
imp 10612 10664
imp 10665 89
imp 10608 10666
imp 10667 89
= 1033 1148
imp 4300 1444
imp 10669 10670
imp 10668 10671
all 10672
all 10673
all 10674
all 10675
all 10676
spec 1453 761 2923
spec 10677 590 10678
spec 10602 583 10679
spec 10534 127 10680
spec 10494 112 10681
spec 10460 17 10682
spec 10402 5 10683
mp 10345 10684 2923
mp 10320 10685 2923
mp 10202 10686 2923
mp 1796 10687 2923
mp 965 10688 2923
refl 8880
law 10690
subst 10319 8879 112 10689 10691
subst 8884 8885 8881 10317 10692
* 5 5145
* 17 8904
* 5 10695
+ 10694 10696
= 1 8883
* 9100 10694
+ 51 794
* 17 5241
* 10700 10701
= 10702 1
* 51 10694
* 761 10694
+ 10704 10705
* 51 10701
* 794 10701
+ 10707 10708
= 10709 1
+ 10694 10705
+ 10701 10708
+ 10701 1
= 10712 10713
= 10708 1
* 761 5145
* 5 10716
* 794 5241
* 17 10718
= 10719 70
= 10718 1
* 17 9181
* 794 590
* 112 10723
= 10724 324
* 794 1
* 1 794
= 10726 10727
spec 66 761 2923
spec 10728 583 10729
refl 10722
law 10731
subst 10725 9181 8904 10730 10732
* 9010 583
* 112 794
* 10735 1
* 112 10726
= 10736 10737
spec 6826 761 6827
spec 10738 583 10739
* 9017 583
* 794 112
* 10742 590
= 10743 5148
spec 10728 17 10729
refl 10741
law 10746
subst 10744 9017 9010 10745 10747
= 1 10743
* 10742 1
* 794 324
= 10750 10751
* 894 5
* 10753 1
* 894 59
= 10754 10755
all 10756
spec 86 761 2923
spec 10757 17 10758
spec 10752 583 10759
subst 10749 10741 10716 10760 10747
subst 10721 10741 10734 10748 10761
subst 10721 10734 10722 10740 10762
subst 10721 10722 10695 10733 10763
refl 10717
law 10765
subst 10720 10716 10695 10764 10766
* 2719 5145
* 17 794
* 10769 1
* 17 10726
= 10770 10771
spec 6805 761 6806
spec 10772 5145 10773
* 4966 5145
* 794 17
* 10776 5241
* 1 5241
= 10777 10778
spec 10728 5 10729
refl 10775
law 10781
subst 10779 4966 2719 10780 10782
= 1 10777
* 10776 1
* 794 70
= 10785 10786
spec 10757 5 10758
spec 10787 5145 10788
subst 10784 10775 10705 10789 10782
subst 10715 10775 10768 10783 10790
subst 10715 10768 10717 10774 10791
subst 10715 10717 10696 10767 10792
refl 10711
law 10794
subst 10714 10705 10696 10793 10795
+ 1 10708
= 10709 10797
spec 56 10694 2923
refl 10706
law 10800
subst 10798 10704 10694 10799 10801
subst 10710 10711 10697 10796 10802
* 10700 1
+ 55 10726
= 10804 10805
spec 7598 761 7599
spec 10806 10694 10807
subst 10703 10706 10697 10803 10808
* 9100 8879
* 10700 8882
= 10811 10804
= 8882 1
* 3878 583
spec 6801 583 6807
= 8882 5148
refl 8879
law 10817
subst 10816 69 3878 6814 10818
subst 10813 10814 10694 10815 10819
refl 10810
law 10821
subst 10812 8879 10694 10820 10822
* 1 8882
= 8883 10824
= 1043 1
+ 1 794
= 4182 10827
spec 15 761 2923
spec 10828 51 10829
= 1 2604
= 2604 1
+ 794 0
s 10833
= 10834 193
add0 761
law 10836
refl 9133
law 10838
subst 10835 9132 761 10837 10839
addS 761 0
law 10841
subst 10832 9133 903 10840 10842
refl 2564
law 10844
subst 10831 2564 903 10843 10845
subst 10826 2564 9100 10830 10846
subst 10825 903 9100 10847 10691
subst 8884 10810 10699 10823 10848
subst 8884 10699 10697 10809 10849
subst 10698 8880 10697 10850 10691
* 8905 3878
* 590 794
+ 590 10853
* 10854 3888
= 10855 1
* 583 3878
* 8904 3878
+ 10857 10858
* 590 3888
* 10853 3888
+ 10860 10861
= 10862 1
+ 10694 10858
+ 10701 10861
= 10865 10713
= 10861 1
* 5 9010
* 583 10868
* 17 10735
* 590 10870
= 10871 1
* 583 9010
* 5 10873
* 590 10735
* 17 10875
= 10876 70
= 10875 1
* 5145 761
spec 7543 761 7544
* 4959 761
* 4924 794
= 10882 10727
refl 10881
law 10884
subst 10883 4959 5145 5151 10885
= 1 10882
* 4924 1
* 590 324
= 10888 10889
* 4966 1
* 761 59
= 10891 10892
all 10893
spec 86 583 2923
spec 10894 17 10895
spec 10890 761 10896
subst 10887 10881 10873 10897 10885
subst 10878 10881 10879 10886 10898
subst 10878 10879 10695 10880 10899
refl 10874
law 10901
subst 10877 10873 10695 10900 10902
* 2306 9010
* 8922 1
* 17 5147
= 10905 10906
spec 6805 583 6806
spec 10907 9010 10908
* 6867 9010
* 8997 10735
* 1 10735
= 10911 10912
spec 5149 5 5150
refl 10910
law 10915
subst 10913 6867 2306 10914 10916
= 1 10911
* 8997 1
* 590 70
= 10919 10920
spec 10894 5 10895
spec 10921 9010 10922
subst 10918 10910 10869 10923 10916
subst 10872 10910 10904 10917 10924
subst 10872 10904 10874 10909 10925
subst 10872 10874 10696 10903 10926
* 761 3878
* 583 10928
* 794 3888
* 590 10930
= 10931 5147
= 10930 1
* 5 9017
* 17 10742
= 10935 70
refl 10934
law 10937
subst 10936 9017 9010 10745 10938
* 2719 17
spec 10772 17 10773
* 4966 17
* 10776 112
= 10943 2749
refl 10942
law 10945
subst 10944 4966 2719 10780 10946
= 1 10943
spec 10787 17 10788
subst 10948 10942 10928 10949 10946
subst 10933 10942 10940 10947 10950
subst 10933 10940 10934 10941 10951
subst 10933 10934 10868 10939 10952
refl 10929
law 10954
subst 10932 10928 10868 10953 10955
* 10853 1
* 590 10726
= 10957 10958
spec 10894 761 10895
spec 10959 3878 10960
subst 10867 10929 10869 10956 10961
subst 10867 10869 10696 10927 10962
refl 10864
law 10964
subst 10866 10858 10696 10963 10965
+ 1 10861
= 10862 10967
= 10860 1
* 5 4959
* 17 4924
= 10971 70
refl 10970
law 10973
subst 10972 4959 5145 5151 10974
* 2306 17
spec 10907 17 10908
* 6867 17
* 8997 112
= 10979 2749
refl 10978
law 10981
subst 10980 6867 2306 10914 10982
= 1 10979
spec 10921 17 10922
subst 10984 10978 10857 10985 10982
subst 10969 10978 10976 10983 10986
subst 10969 10976 10970 10977 10987
subst 10969 10970 10694 10975 10988
refl 10859
law 10990
subst 10968 10857 10694 10989 10991
subst 10863 10864 10697 10966 10992
* 10854 1
+ 5147 10957
= 10994 10995
* 4615 1
+ 9002 59
= 10997 10998
all 10999
spec 80 583 2923
spec 11000 8904 11001
spec 10996 3878 11002
subst 10856 10859 10697 10993 11003
* 8905 69
* 10854 419
= 11006 10994
refl 11005
law 11008
subst 11007 69 3878 6814 11009
= 8877 9096
= 8858 1
* 9100 583
* 10700 590
= 11014 1
* 51 583
+ 11016 9181
* 51 590
+ 11018 10723
= 11019 1
+ 583 9181
+ 590 10723
= 11022 2983
refl 11021
law 11024
subst 11023 9181 8904 10730 11025
+ 1 10723
= 11019 11027
spec 56 583 2923
refl 11017
law 11030
subst 11028 11016 583 11029 11031
subst 11020 11021 8905 11026 11032
spec 10806 583 10807
subst 11015 11017 8905 11033 11034
= 8858 5148
refl 8852
law 11037
subst 11036 903 9100 10847 11038
subst 11012 11013 8905 11035 11039
* 8852 69
refl 11041
law 11042
subst 11011 8852 8905 11040 11043
subst 8878 11005 10852 11010 11044
subst 8878 10852 10697 11004 11045
subst 8878 10697 8880 10851 11046
subst 8878 8880 8881 10693 11047
subst 8876 69 193 2923 11048
mp 8857 8873 11049
mp 8854 2923 11050
intro 11051
gen 11052
mp 8816 8851 11053
intro 11054
dne 11055
mp 8813 2923 11056
intro 11057
gen 11058
mp 8809 8810 11059
intro 11060
dne 11061
mp 8807 2923 11062
intro 11063
gen 11064
mp 8803 8804 11065
intro 11066
dne 11067
mp 8805 2923 11068
intro 11069
gen 11070
mp 8803 8804 11071
intro 11072
dne 11073
mp 8790 2923 11074
intro 11075
gen 11076
mp 1769 8789 11077
intro 11078
dne 11079
mp 2473 2923 11080
intro 11081
= 642 2546
imp 2091 191
imp 1460 11084
= 2156 17
imp 11086 89
all 11087
imp 11088 89
imp 11089 191
= 25 583
imp 11091 89
all 11092
imp 11093 89
= 1033 794
imp 2192 1735
imp 11096 89
imp 11097 89
imp 11095 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 11094 11112
imp 11113 89
imp 11090 11114
imp 11115 89
imp 11116 191
imp 11089 11117
all 11118
spec 1760 112 2923
spec 11119 17 11120
spec 11085 5 11121
mp 1765 11122 2923
mp 1844 11123 2923
subst 8714 5 0 11124 8741
* 632 0
* 1 369
= 11126 11127
imp 1648 191
imp 1685 1621
imp 11130 89
imp 11131 89
imp 1650 11132
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
all 11138
imp 11139 89
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
all 11144
imp 11145 89
imp 638 11146
imp 11147 89
imp 11129 11148
imp 11149 89
imp 11150 191
imp 1648 11151
= 8184 17
imp 11153 89
all 11154
imp 11155 89
imp 11156 191
= 25 844
imp 11158 89
all 11159
imp 11160 89
= 1033 1043
imp 8229 1735
imp 11163 89
imp 11164 89
imp 11162 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11161 11179
imp 11180 89
imp 11157 11181
imp 11182 89
imp 11183 191
imp 11156 11184
all 11185
spec 1760 369 2923
spec 11186 168 11187
spec 11152 1 11188
= 1644 6
imp 11190 89
all 11191
imp 11192 89
imp 8780 11193
spec 175 369 2923
spec 11194 17 11195
mp 1765 11196 2923
mp 1977 11189 11197
mp 2470 11198 2923
subst 3692 1 0 11199 3712
= 11126 1
* 0 168
= 1 8753
= 8753 1
+ 51 17
* 0 11205
spec 49 11205 2923
= 8753 48
= 369 1
+ 17 51
spec 8637 51 8638
= 1 7992
= 7992 1
+ 17 0
s 11214
= 8001 193
add0 17
law 11217
refl 11215
law 11219
subst 11216 11214 17 11218 11220
addS 17 0
law 11222
subst 11213 11215 168 11221 11223
refl 11210
law 11225
subst 11212 11210 168 11224 11226
subst 11209 11210 11205 11211 11227
refl 11202
law 11229
subst 11208 168 11205 11228 11230
subst 11204 11206 0 11207 11231
subst 11203 11202 0 11232 11230
* 7969 0
mul0 7969
law 11235
* 1 0
= 11126 11237
* 369 0
refl 11239
law 11240
subst 11238 369 7969 8016 11241
subst 11201 11234 0 11236 11242
subst 11201 0 11202 11233 11243
subst 11128 0 1 11200 11244
subst 11083 0 5 11125 11245
mp 2473 2923 11246
intro 11247
mp 8776 11082 11248
intro 11249
dne 11250
intro 11251
intro 11252
gen 11253
gen 11254
gen 11255
gen 11256
mp 2479 8775 11257
intro 11258
imp 358 350
spec 206 5 2923
spec 11260 1 11261
mp 200 11262 2923
imp 1770 443
imp 132 191
imp 11265 89
imp 11264 11266
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
spec 11269 1 2923
intro 2923
mp 2439 2923 11273
mp 117 2923 2923
intro 11275
dne 11276
intro 11277
mp 2440 11274 11278
intro 11279
mp 2443 11272 11280
intro 11281
mp 11271 2923 11282
intro 11283
gen 11284
mp 203 11263 11285
intro 11286
dne 11287
mp 2446 2923 11288
intro 11289
+ 1 0
= 11291 5
imp 204 11292
imp 108 890
imp 11294 89
imp 11293 11295
imp 11296 89
spec 2444 0 2923
+ 5 0
= 11299 1
spec 214 1 2923
spec 213 5 11301
mp 204 11302 2923
mp 108 11303 2923
add0 1
law 11305
subst 11300 1 5 11304 11306
intro 11307
mp 11293 2923 11308
refl 0
law 11310
intro 11311
mp 11294 11309 11312
intro 11313
mp 11297 11298 11314
intro 11315
mp 2446 2923 11316
intro 11317
mp 200 11290 11318
intro 11319
dne 11320
gen 11321
gen 11322
mp 2448 11259 11323
intro 11324
imp 2718 89
all 11326
imp 11327 89
imp 2436 11328
all 11329
imp 2335 89
all 11331
imp 11332 89
ind 2436
spec 11331 51 2923
spec 2368 1 2923
mp 2368 11335 11336
intro 11337
mp 11333 11334 11338
imp 2811 89
all 11340
imp 11341 89
spec 11340 7429 2923
s 8916
+ 11344 1
= 11345 2786
imp 11346 89
all 11347
imp 11348 89
+ 2791 8916
= 17 11350
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
imp 11349 11355
imp 11356 89
imp 11357 89
imp 2784 11358
imp 11359 89
imp 11360 89
imp 247 11361
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
imp 11366 89
all 11367
imp 11368 89
imp 2748 11369
imp 754 3323
all 11371
all 11372
imp 11373 832
imp 11374 89
imp 11375 89
imp 247 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 848 3323
all 11385
all 11386
= 5541 857
imp 11388 89
all 11389
imp 11390 89
+ 862 5241
= 17 11392
imp 11393 89
all 11394
imp 11395 89
imp 11396 89
imp 11391 11397
imp 11398 89
imp 11399 89
imp 11387 11400
imp 11401 89
imp 11402 89
imp 247 11403
imp 11404 89
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
all 11409
imp 11410 89
imp 11384 11411
all 11412
spec 2432 17 2923
spec 11413 5 11414
spec 11370 1 11415
mp 2399 11416 2923
mp 2429 11343 11417
intro 11418
mp 11342 2923 11419
intro 11420
gen 11421
mp 2435 2923 11422
intro 11423
dne 11424
intro 11425
gen 11426
mp 11330 11339 11427
gen 11428
mp 2438 11325 11429
intro 11430
s 8895
+ 11432 1
= 11433 5413
imp 11434 89
all 11435
imp 11436 89
+ 5418 8895
= 17 11438
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
imp 11437 11443
imp 11444 89
imp 11445 89
imp 5410 11446
imp 11447 89
imp 11448 89
imp 247 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
= 7 452
imp 11458 89
all 11459
imp 11460 89
* 1 452
+ 11462 5
= 583 11463
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
imp 11461 11468
imp 11469 89
imp 11470 266
imp 5407 11471
all 11472
all 11473
imp 11474 89
imp 11445 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
all 11481
imp 599 266
imp 3519 11483
all 11484
all 11485
imp 11486 89
imp 5490 11487
imp 11488 89
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
all 11493
imp 11494 89
= 794 763
imp 11496 89
all 11497
imp 11498 89
imp 11499 89
imp 760 11500
imp 11501 89
imp 11502 266
imp 754 11503
all 11504
all 11505
imp 11506 89
imp 750 11507
imp 11508 89
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
all 11515
all 11516
spec 786 5 2923
spec 11517 1 11518
spec 784 369 11519
spec 11495 6794 11520
s 8904
+ 11522 1
= 11523 3525
imp 11524 89
all 11525
imp 11526 89
+ 3530 8904
= 17 11528
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
imp 11527 11533
imp 11534 89
imp 11535 89
imp 5467 11536
imp 11537 89
imp 11538 89
imp 247 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
all 11545
imp 11546 89
s 10853
+ 11548 1
= 11549 5164
imp 11550 89
all 11551
imp 11552 89
+ 5169 10853
= 17 11554
imp 11555 89
all 11556
imp 11557 89
imp 11558 89
imp 11553 11559
imp 11560 89
imp 11561 89
imp 5161 11562
imp 11563 89
imp 11564 89
imp 247 11565
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
imp 11570 89
all 11571
imp 11572 89
= 112 240
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
imp 238 11578
imp 11579 89
= 435 3356
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
imp 3355 11585
imp 11586 89
imp 5869 11587
imp 3519 11588
all 11589
all 11590
= 112 11528
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
imp 11527 11596
imp 11597 89
imp 11598 89
imp 11591 11599
imp 11600 89
imp 11601 89
imp 11580 11602
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
spec 11571 5 2923
spec 11605 1 2923
s 7575
= 232 11610
imp 11611 89
all 11612
imp 11613 89
* 1 11610
+ 11615 51
= 127 11616
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
imp 11614 11621
imp 11622 89
= 302 844
imp 11624 89
all 11625
imp 11626 89
= 302 938
imp 11628 89
all 11629
imp 11630 89
* 51 127
s 11632
= 7 11633
imp 11634 89
all 11635
imp 11636 89
* 1 11633
+ 11638 5
= 435 11639
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
imp 11637 11644
imp 11645 89
= 7 5933
imp 11647 89
all 11648
imp 11649 89
+ 5938 5
= 112 11651
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
imp 11650 11656
imp 11657 89
imp 11646 11658
imp 11631 11659
spec 11473 0 2923
spec 11660 51 11661
spec 306 435 2923
mp 11627 11662 11663
mp 11623 11664 2923
mp 247 2923 11665
= 5 590
imp 11667 89
* 270 435
s 11669
= 3310 11670
imp 11671 89
all 11672
imp 11673 89
* 1 11670
+ 11675 3308
= 583 11676
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
imp 11674 11681
imp 11682 89
+ 270 1
= 11684 903
imp 11685 89
all 11686
imp 11687 89
+ 5990 1
= 11689 1043
imp 11690 89
all 11691
imp 11692 89
* 5990 583
s 11694
= 7 11695
imp 11696 89
all 11697
imp 11698 89
* 1 11695
+ 11700 5
= 590 11701
imp 11702 89
all 11703
imp 11704 89
imp 11705 89
imp 11699 11706
imp 11707 89
* 5990 127
s 11709
= 7 11710
imp 11711 89
all 11712
imp 11713 89
* 1 11710
+ 11715 5
= 435 11716
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
imp 11714 11721
imp 11722 89
imp 11708 11723
imp 11693 11724
imp 770 11470
imp 5158 11726
all 11727
spec 11728 6 2923
spec 11725 8943 11729
= 11689 6
imp 11731 89
all 11732
imp 11733 89
imp 6043 11734
spec 175 6 2923
spec 11735 590 11736
mp 969 11737 2923
mp 11688 11730 11738
= 736 794
imp 11740 89
all 11741
imp 11742 89
* 369 583
s 11744
= 7 11745
imp 11746 89
all 11747
imp 11748 89
* 1 11745
+ 11750 5
= 590 11751
imp 11752 89
all 11753
imp 11754 89
imp 11755 89
imp 11749 11756
imp 11757 89
= 3351 11695
imp 11759 89
all 11760
imp 11761 89
+ 11700 3349
= 590 11763
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
imp 11762 11768
imp 11769 89
imp 11758 11770
imp 11743 11771
* 270 590
s 11773
= 3407 11774
imp 11775 89
all 11776
imp 11777 89
* 1 11774
+ 11779 3405
= 761 11780
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
imp 11778 11785
imp 11786 89
imp 770 11787
imp 898 11788
all 11789
spec 11790 5 2923
spec 11772 1 11791
mp 969 11792 2923
all 11728
imp 1917 804
all 11795
all 11796
= 736 1043
imp 11798 89
all 11799
imp 11800 89
imp 695 11758
imp 11801 11802
imp 11797 11803
* 168 794
s 11805
= 7 11806
imp 11807 89
all 11808
imp 11809 89
* 1 11806
+ 11811 5
= 894 11812
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
imp 11810 11817
imp 11818 89
imp 11819 770
imp 1583 11820
all 11821
all 11822
imp 11470 770
imp 5158 11824
imp 11823 11825
all 11826
* 168 894
s 11828
= 7 11829
imp 11830 89
all 11831
imp 11832 89
* 1 11829
+ 11834 5
= 1035 11835
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
imp 11833 11840
imp 11841 89
imp 11842 803
imp 582 11843
all 11844
all 11845
imp 599 803
imp 811 11847
imp 11846 11848
all 11849
all 11850
* 168 1035
s 11852
= 7 11853
imp 11854 89
all 11855
imp 11856 89
* 1 11853
+ 11858 5
= 1156 11859
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
imp 11857 11864
imp 11865 89
= 894 592
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
imp 589 11871
imp 11872 89
imp 11866 11873
imp 582 11874
all 11875
all 11876
= 761 714
imp 11878 89
all 11879
imp 11880 89
imp 11881 89
imp 712 11882
imp 11883 89
imp 11884 11819
imp 811 11885
imp 11877 11886
all 11887
all 11888
all 11889
* 168 1156
s 11891
= 7 11892
imp 11893 89
all 11894
imp 11895 89
* 1 11892
+ 11897 5
= 1119 11898
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
imp 11896 11903
imp 11904 89
imp 11905 599
imp 582 11906
all 11907
all 11908
imp 818 11842
imp 811 11910
imp 11909 11911
all 11912
all 11913
all 11914
all 11915
= 1148 796
imp 11917 89
all 11918
imp 11919 89
imp 11920 89
imp 793 11921
imp 11922 89
imp 11923 599
imp 582 11924
all 11925
all 11926
= 1156 592
imp 11928 89
all 11929
imp 11930 89
imp 11931 89
imp 589 11932
imp 11933 89
imp 818 11934
imp 811 11935
imp 11927 11936
all 11937
all 11938
all 11939
all 11940
all 11941
spec 827 435 2923
spec 11942 127 11943
spec 11916 112 11944
spec 11890 17 11945
spec 11851 938 11946
spec 11827 5 11947
spec 11804 1 11948
mp 11794 11949 2923
mp 5407 11950 2923
mp 266 11951 2923
mp 11470 11793 11952
mp 11683 11739 11953
intro 11954
imp 3688 89
imp 11956 6043
imp 121 11957
spec 210 5 2923
spec 11958 590 11959
= 736 6
imp 11961 89
all 11962
imp 11963 89
imp 11964 121
spec 338 5 2923
spec 11965 590 11966
mp 5407 11967 2923
mp 3862 11960 11968
mp 11668 11969 2923
mp 969 11955 11970
mp 3322 2923 11971
intro 11972
* 17 894
s 11974
+ 11975 1
s 6
* 11977 127
s 11978
= 11976 11979
imp 11980 89
all 11981
imp 11982 89
* 1 11979
+ 11984 11974
= 435 11985
imp 11986 89
all 11987
imp 11988 89
imp 11989 89
imp 11983 11990
imp 11991 89
subst 8714 5 590 2923 8741
* 1921 127
s 11994
= 3351 11995
imp 11996 89
all 11997
imp 11998 89
* 1 11995
+ 12000 3349
= 435 12001
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
imp 11999 12006
imp 12007 89
s 8885
= 7 12009
imp 12010 89
all 12011
imp 12012 89
* 1 12009
+ 12014 5
= 127 12015
imp 12016 89
all 12017
imp 12018 89
imp 12019 89
imp 12013 12020
imp 12021 89
= 1097 12009
imp 12023 89
all 12024
imp 12025 89
+ 12014 590
= 127 12027
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
imp 12026 12032
imp 12033 89
s 8886
= 2841 12035
imp 12036 89
all 12037
imp 12038 89
* 1 12035
+ 12040 761
= 435 12041
imp 12042 89
all 12043
imp 12044 89
imp 12045 89
imp 12039 12046
imp 12047 89
= 7 12035
imp 12049 89
all 12050
imp 12051 89
+ 12040 5
= 435 12053
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
imp 12052 12058
imp 12059 89
= 590 1
imp 12060 12061
imp 12048 12062
= 169 9324
imp 12064 89
all 12065
imp 12066 89
* 1 9324
+ 12068 17
= 583 12069
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
imp 12067 12074
imp 12075 89
= 7 9324
imp 12077 89
all 12078
imp 12079 89
+ 12068 5
= 583 12081
imp 12082 89
all 12083
imp 12084 89
imp 12085 89
imp 12080 12086
imp 12087 89
imp 12088 104
imp 12076 12089
all 12090
= 169 11745
imp 12092 89
all 12093
imp 12094 89
+ 11750 17
= 590 12096
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
imp 12095 12101
imp 12102 89
imp 11758 104
imp 12103 12104
all 12105
all 12106
= 761 533
imp 12108 89
all 12109
imp 12110 89
imp 12111 89
imp 531 12112
imp 12113 89
= 761 688
imp 12115 89
all 12116
imp 12117 89
imp 12118 89
imp 687 12119
imp 12120 89
imp 12121 104
imp 12114 12122
all 12123
all 12124
all 12125
spec 701 112 2923
spec 12126 17 12127
spec 12107 590 12128
spec 12091 583 12129
spec 12063 1 12130
* 903 435
s 12132
= 1097 12133
imp 12134 89
all 12135
imp 12136 89
* 1 12133
+ 12138 590
= 583 12139
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
imp 12137 12144
imp 12145 89
= 2841 903
imp 12147 89
all 12148
imp 12149 89
= 3076 1043
imp 12151 89
all 12152
imp 12153 89
* 1043 583
s 12155
= 7 12156
imp 12157 89
all 12158
imp 12159 89
* 1 12156
+ 12161 5
= 590 12162
imp 12163 89
all 12164
imp 12165 89
imp 12166 89
imp 12160 12167
imp 12168 89
imp 12169 12060
imp 12154 12170
spec 11728 590 2923
spec 12171 583 12172
spec 92 938 2923
mp 12150 12173 12174
mp 12146 12175 2923
mp 12034 12131 12176
= 169 496
imp 12178 89
all 12179
imp 12180 89
* 1 496
+ 12182 17
= 435 12183
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
imp 12181 12188
imp 12189 89
subst 12190 5 590 2923 2923
mp 12022 12177 12191
subst 12008 583 1 12192 2923
subst 11992 590 5 11993 12193
mp 3322 2923 12194
intro 12195
mp 11668 11973 12196
intro 12197
dne 12198
intro 12199
intro 12200
gen 12201
gen 12202
mp 5410 2923 12203
mp 11445 12204 2923
intro 12205
mp 11448 11666 12206
intro 12207
mp 11451 11609 12208
intro 12209
mp 11607 11608 12210
intro 12211
intro 12212
mp 11474 2923 2923
intro 12214
intro 12215
mp 11476 2923 12216
intro 12217
dne 12218
mp 11474 12213 12219
intro 12220
mp 11445 2923 2923
intro 12222
intro 12223
mp 11476 2923 12224
intro 12225
dne 12226
mp 11445 12221 12227
intro 12228
mp 11477 12229 2923
mp 11573 2923 12230
intro 12231
gen 12232
mp 11479 2923 12233
intro 12234
dne 12235
mp 11547 2923 12236
intro 12237
gen 12238
mp 11482 11521 12239
intro 12240
dne 12241
intro 12242
mp 750 2923 2923
intro 12244
intro 12245
mp 2389 2923 12246
intro 12247
dne 12248
mp 750 12243 12249
intro 12250
mp 2388 2923 2923
intro 12252
intro 12253
mp 2389 2923 12254
intro 12255
dne 12256
mp 2388 12251 12257
intro 12258
mp 2390 2923 2923
intro 12260
intro 12261
mp 2392 2923 12262
intro 12263
dne 12264
mp 2390 12259 12265
intro 12266
mp 2392 2923 6288
intro 12268
dne 12269
mp 247 12267 12270
intro 12271
mp 2393 12272 2923
mp 11457 2923 12273
intro 12274
gen 12275
mp 2395 2923 12276
intro 12277
dne 12278
mp 5403 2923 12279
intro 12280
gen 12281
mp 2398 2923 12282
intro 12283
dne 12284
intro 12285
gen 12286
gen 12287
gen 12288
mp 2433 11431 12289
intro 12290
= 51 240
imp 12292 89
all 12293
imp 12294 89
imp 12295 89
imp 238 12296
imp 12297 89
= 51 259
imp 12299 89
all 12300
imp 12301 89
imp 12302 89
imp 257 12303
imp 12304 89
s 6492
+ 12306 1
= 12307 272
imp 12308 89
all 12309
imp 12310 89
+ 277 6492
= 51 12312
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
imp 12311 12317
imp 12318 89
imp 12305 12319
imp 251 12320
all 12321
all 12322
imp 12298 89
imp 12323 12324
imp 12325 89
imp 12326 89
imp 12298 12327
imp 12328 89
imp 12329 89
all 12330
imp 12331 89
spec 2366 51 2923
* 51 51
s 12334
= 232 12335
imp 12336 89
all 12337
imp 12338 89
* 1 12335
+ 12340 51
= 51 12341
imp 12342 89
all 12343
imp 12344 89
imp 12345 89
imp 12339 12346
imp 12347 89
* 168 51
s 12349
= 7 12350
imp 12351 89
all 12352
imp 12353 89
* 1 12350
+ 12355 5
= 51 12356
imp 12357 89
all 12358
imp 12359 89
imp 12360 89
imp 12354 12361
imp 12362 89
s 2812
+ 12364 1
* 270 51
s 12366
= 12365 12367
imp 12368 89
all 12369
imp 12370 89
* 1 12367
+ 12372 2812
= 51 12373
imp 12374 89
all 12375
imp 12376 89
imp 12377 89
imp 12371 12378
imp 12379 89
imp 12363 12380
imp 251 12381
all 12382
all 12383
imp 12348 89
imp 12384 12385
imp 12386 89
imp 12387 89
imp 12348 12388
imp 12389 89
spec 12330 51 2923
+ 231 0
= 12392 12335
spec 12337 0 2923
= 12392 1
+ 51 51
= 1 12335
= 12335 1
= 1 12396
= 12396 1
+ 51 0
s 12401
= 12402 193
add0 51
law 12404
refl 12402
law 12406
subst 12403 12401 51 12405 12407
addS 51 0
law 12409
subst 12400 12402 231 12408 12410
refl 12396
law 12412
subst 12399 12396 231 12411 12413
= 12335 193
spec 56 51 2923
refl 12335
law 12417
subst 12415 12334 51 12416 12418
subst 12398 231 12396 12414 12419
subst 12397 12335 12396 12420 12418
+ 12396 0
add0 12396
law 12423
= 12392 11291
refl 12392
law 12426
subst 12425 231 12396 12414 12427
subst 12395 12422 12396 12424 12428
subst 12395 12396 12335 12421 12429
mp 12393 12394 12430
intro 12431
mp 12339 2923 12432
* 0 12335
+ 12434 51
= 51 12435
spec 12343 0 2923
= 1 12435
= 12435 1
+ 0 51
spec 3 51 2923
+ 1 51
= 12435 12442
= 12434 1
* 0 12396
spec 49 12396 2923
= 12434 48
refl 12434
law 12448
subst 12447 12335 12396 12420 12449
subst 12444 12445 0 12446 12450
refl 12435
law 12452
subst 12443 12434 0 12451 12453
subst 12439 12440 51 12441 12454
subst 12438 12435 51 12455 12453
mp 12436 12437 12456
intro 12457
mp 12345 12433 12458
intro 12459
mp 12348 2923 12460
= 169 17
imp 12462 89
all 12463
imp 12464 89
spec 181 5 2923
= 2 17
imp 12467 89
all 12468
imp 12469 89
= 736 0
imp 12471 89
all 12472
imp 12473 89
imp 97 6043
imp 12474 12475
spec 6056 0 6057
spec 12476 5 12477
mp 251 12478 2923
spec 97 5 2923
mp 12470 12479 12480
mp 12465 12466 12481
intro 12482
dne 12483
intro 12484
intro 12485
gen 12486
gen 12487
mp 12384 2923 12488
mp 12348 12489 12460
intro 12490
mp 12387 12461 12491
intro 12492
mp 12390 12391 12493
intro 12494
mp 12332 12333 12495
intro 12496
gen 12497
mp 2369 12291 12498
intro 12499
= 5 51
= 17 51
= 633 5933
imp 12503 89
all 12504
imp 12505 89
+ 5938 127
= 112 12507
imp 12508 89
all 12509
imp 12510 89
imp 12511 89
imp 12506 12512
imp 12513 89
= 112 1
imp 11658 12515
imp 12514 12516
= 169 11610
imp 12518 89
all 12519
imp 12520 89
+ 11615 17
= 127 12522
imp 12523 89
all 12524
imp 12525 89
imp 12526 89
imp 12521 12527
imp 12528 89
= 7 11610
imp 12530 89
all 12531
imp 12532 89
+ 11615 5
= 127 12534
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
imp 12533 12539
imp 12540 89
imp 12541 104
imp 12529 12542
all 12543
= 583 533
imp 12545 89
all 12546
imp 12547 89
imp 12548 89
imp 531 12549
imp 12550 89
= 583 688
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
imp 687 12556
imp 12557 89
imp 12558 104
imp 12551 12559
all 12560
all 12561
all 12562
spec 701 5 2923
spec 12563 1 12564
spec 699 0 12565
spec 12544 17 12566
spec 12517 51 12567
mp 1329 12568 2923
mp 247 12569 2923
intro 12570
mp 1329 2923 2923
intro 12572
intro 12573
mp 2325 2923 12574
intro 12575
dne 12576
mp 1329 12571 12577
intro 12578
mp 2324 2923 2923
intro 12580
intro 12581
mp 2325 2923 12582
intro 12583
dne 12584
mp 2324 12579 12585
intro 12586
mp 2326 2923 2923
intro 12588
intro 12589
mp 2328 2923 12590
intro 12591
dne 12592
mp 2326 12587 12593
intro 12594
mp 2328 2923 6288
intro 12596
dne 12597
mp 247 12595 12598
intro 12599
mp 2329 12600 2923
mp 12502 2923 12601
intro 12602
gen 12603
mp 2331 2923 12604
intro 12605
dne 12606
mp 12501 2923 12607
intro 12608
gen 12609
mp 2334 2923 12610
intro 12611
dne 12612
intro 12613
gen 12614
gen 12615
mp 2338 12500 12616
intro 12617
imp 251 1231
= 1233 435
imp 930 1291
imp 12621 89
imp 12622 89
imp 12620 12623
imp 12624 89
imp 12625 89
all 12626
imp 12627 89
imp 12628 89
all 12629
imp 12630 89
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
all 12635
imp 12636 89
imp 12470 12637
imp 12638 89
imp 12619 12639
imp 12640 89
imp 12474 191
= 2 112
imp 12643 89
all 12644
imp 12645 89
= 1233 583
imp 1070 2270
imp 12648 89
imp 12649 89
imp 12647 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
imp 12658 89
all 12659
imp 12660 89
imp 12661 89
all 12662
imp 12663 89
imp 12646 12664
imp 12665 89
imp 12642 12666
imp 12667 89
= 5 55
imp 12668 12669
imp 301 12670
imp 3668 12671
imp 3744 2136
imp 12673 89
imp 12674 89
imp 1282 12675
imp 12676 89
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
imp 2291 2092
imp 1282 12684
imp 12683 12685
all 12686
= 1097 0
imp 12688 89
all 12689
imp 12690 89
imp 12691 191
= 2 590
imp 12693 89
all 12694
imp 12695 89
= 1233 894
imp 1147 2270
imp 12698 89
imp 12699 89
imp 12697 12700
imp 12701 89
imp 12702 89
all 12703
imp 12704 89
imp 12705 89
all 12706
imp 12707 89
imp 12708 89
all 12709
imp 12710 89
imp 12711 89
all 12712
imp 12713 89
imp 12696 12714
imp 12715 89
imp 12692 12716
imp 12717 89
imp 12718 2136
imp 12719 89
imp 12720 89
imp 1282 12721
imp 12722 89
imp 12723 89
all 12724
imp 12725 89
imp 12726 89
all 12727
imp 12728 89
imp 3657 2092
imp 1282 12730
imp 12729 12731
all 12732
all 12733
= 2841 583
imp 12735 89
all 12736
imp 12737 89
imp 12738 191
= 1104 761
imp 12740 89
all 12741
imp 12742 89
= 1109 1035
imp 2887 2113
imp 12745 89
imp 12746 89
imp 12744 12747
imp 12748 89
imp 12749 89
all 12750
imp 12751 89
imp 12752 89
all 12753
imp 12754 89
imp 12755 89
all 12756
imp 12757 89
imp 12758 89
all 12759
imp 12760 89
imp 12743 12761
imp 12762 89
imp 12739 12763
imp 12764 89
imp 12765 2136
imp 12766 89
imp 12767 89
imp 1094 12768
imp 12769 89
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
= 2156 127
imp 12777 89
all 12778
imp 12779 89
imp 12780 191
= 128 583
imp 12782 89
all 12783
imp 12784 89
= 1467 794
imp 2192 2070
imp 12787 89
imp 12788 89
imp 12786 12789
imp 12790 89
imp 12791 89
all 12792
imp 12793 89
imp 12794 89
all 12795
imp 12796 89
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
imp 12785 12803
imp 12804 89
imp 12781 12805
imp 12806 89
imp 12807 2092
imp 2066 12808
imp 12776 12809
all 12810
all 12811
all 12812
spec 2154 5 2923
spec 12813 0 12814
spec 12734 1 12815
spec 12687 51 12816
spec 12672 51 12817
mp 2302 12818 2923
mp 301 12819 2923
spec 1312 5 2923
mp 12641 12820 12821
subst 104 12334 51 12416 12822
intro 12823
gen 12824
gen 12825
mp 2305 12618 12826
intro 12827
+ 7575 1
= 12829 17
imp 12830 89
all 12831
imp 12832 89
= 113 7575
imp 12834 89
all 12835
imp 12836 89
= 128 11632
imp 12838 89
all 12839
imp 12840 89
+ 11632 1
= 12842 5
imp 12843 89
all 12844
imp 12845 89
imp 12846 706
imp 12841 12847
spec 2942 5932 2943
spec 12848 5 12849
= 17 5932
imp 12515 706
spec 110 17 2923
spec 12852 5932 12853
= 1 7575
refl 5932
law 12856
subst 12855 5932 17 7586 12857
mp 12851 12854 12858
mp 12837 12850 12859
= 7445 17
imp 12861 89
all 12862
imp 12863 89
= 12829 2812
imp 12865 89
all 12866
imp 12867 89
= 12842 6794
imp 12869 89
all 12870
imp 12871 89
= 8575 5
imp 12873 89
all 12874
imp 12875 89
imp 12876 12846
imp 12872 12877
* 51 435
+ 12879 1
= 12880 17
imp 12881 89
all 12882
imp 12883 89
= 12880 5
imp 12885 89
all 12886
imp 12887 89
imp 108 12888
imp 12884 12889
all 12890
spec 125 5932 2923
spec 12891 7429 12892
spec 12878 5 12893
= 113 112
imp 12895 89
all 12896
imp 12897 89
= 12842 69
imp 12899 89
all 12900
imp 12901 89
imp 706 12902
imp 311 12903
+ 5932 1
= 12905 148
imp 12906 89
all 12907
imp 12908 89
imp 108 12909
imp 564 12910
all 12911
all 12912
spec 157 51 2923
spec 12913 1 12914
spec 12912 17 12915
spec 12904 17 12916
mp 315 12917 8842
spec 92 17 2923
mp 12898 12918 12919
mp 12868 12894 12920
= 7429 5
= 2812 1
imp 12923 12876
spec 110 7429 2923
spec 12924 5 12925
imp 2134 2821
imp 12927 89
imp 12928 89
imp 1094 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
imp 3037 2136
imp 12938 89
imp 12939 89
imp 1820 12940
imp 12941 89
imp 12942 89
all 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
imp 2240 2092
imp 965 12949
imp 12948 12950
imp 3172 6525
imp 12952 89
imp 12953 89
imp 1538 12954
imp 12955 89
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
all 12960
imp 12961 89
imp 2134 2820
imp 1094 12963
imp 12962 12964
all 12965
imp 3037 2092
imp 1820 12967
imp 5045 12968
all 12969
all 12970
= 4252 583
imp 12972 89
all 12973
imp 12974 89
imp 12975 191
= 1104 1035
imp 12977 89
all 12978
imp 12979 89
= 1109 1148
imp 4300 2113
imp 12982 89
imp 12983 89
imp 12981 12984
imp 12985 89
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 12992 89
all 12993
imp 12994 89
imp 12995 89
all 12996
imp 12997 89
imp 12980 12998
imp 12999 89
imp 12976 13000
imp 13001 89
imp 13002 2136
imp 13003 89
imp 13004 89
imp 1094 13005
imp 13006 89
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 3831 2092
imp 2066 13014
imp 13013 13015
all 13016
all 13017
all 13018
spec 2154 127 2923
spec 13019 112 13020
spec 12971 5 13021
spec 12966 1 13022
spec 12951 17 13023
mp 12937 13024 2923
mp 999 13025 2923
mp 2511 13026 2923
subst 8714 5 7429 13027 8741
mp 12922 12926 13028
mp 12864 12921 13029
mp 12833 12860 13030
mp 117 2923 13031
intro 13032
gen 13033
mp 8809 8810 13034
intro 13035
dne 13036
intro 13037
intro 13038
gen 13039
gen 13040
gen 13041
gen 13042
mp 2257 12828 13043
intro 13044
= 64 6479
= 2156 905
imp 13047 89
all 13048
imp 13049 89
+ 910 583
= 17 13051
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
imp 13050 13056
imp 13057 89
imp 13058 89
imp 901 13059
imp 13060 89
imp 13061 89
imp 247 13062
imp 13063 89
imp 13064 89
all 13065
imp 13066 89
imp 13067 89
all 13068
imp 13069 89
imp 9664 3688
imp 1070 13071
imp 7835 104
imp 1538 13073
all 13074
spec 1441 435 2923
spec 13075 5 13076
spec 13072 112 13077
mp 1094 13078 2923
mp 13070 13079 2923
subst 8714 5 112 13080 8741
= 7481 6479
imp 1101 2480
imp 1184 2487
imp 13084 89
imp 13085 89
imp 1147 13086
imp 13087 89
imp 13088 89
imp 1110 13089
imp 13090 89
imp 13091 89
all 13092
imp 13093 89
imp 13094 89
all 13095
imp 13096 89
imp 13097 89
all 13098
imp 13099 89
imp 13100 89
all 13101
imp 13102 89
imp 1108 13103
imp 13104 89
imp 13083 13105
imp 13106 89
imp 3037 104
imp 6524 13108
imp 3080 1461
imp 3148 1544
imp 13111 89
imp 13112 89
imp 3124 13113
imp 13114 89
imp 13115 89
imp 3088 13116
imp 13117 89
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
all 13122
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
all 13128
imp 13129 89
imp 3086 13130
imp 13131 89
imp 13110 13132
imp 13133 89
imp 3172 104
imp 13134 13135
all 13136
imp 4851 1461
imp 3264 1823
imp 13139 89
imp 13140 89
imp 4857 13141
imp 13142 89
imp 13143 89
all 13144
imp 13145 89
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
imp 13152 89
all 13153
imp 13154 89
imp 4856 13155
imp 13156 89
imp 13138 13157
imp 13158 89
imp 4878 104
imp 13159 13160
all 13161
all 13162
spec 1874 583 2923
spec 13163 435 13164
spec 13137 1 13165
spec 13109 17 13166
mp 2134 13167 2923
mp 13107 13168 2923
subst 3692 1 17 13169 3712
refl 419
law 13171
subst 13082 17 1 13170 13172
subst 13046 112 5 13081 13173
subst 3919 59 419 13174 2923
intro 13175
mp 2135 2923 2923
intro 13177
intro 13178
mp 2137 2923 13179
intro 13180
dne 13181
mp 2135 13176 13182
intro 13183
mp 2134 2923 2923
intro 13185
intro 13186
mp 2137 2923 13187
intro 13188
dne 13189
mp 2134 13184 13190
intro 13191
mp 2138 2923 2923
intro 13193
intro 13194
mp 2140 2923 13195
intro 13196
dne 13197
mp 2138 13192 13198
intro 13199
mp 1094 2923 2923
intro 13201
intro 13202
mp 2140 2923 13203
intro 13204
dne 13205
mp 1094 13200 13206
intro 13207
mp 2141 13208 2923
mp 6407 2923 13209
intro 13210
gen 13211
mp 2143 2923 13212
intro 13213
dne 13214
mp 6372 2923 13215
intro 13216
gen 13217
mp 2146 2923 13218
intro 13219
dne 13220
intro 13221
intro 13222
intro 13223
gen 13224
gen 13225
gen 13226
gen 13227
gen 13228
mp 2155 13045 13229
intro 13230
spec 888 1 2923
imp 2251 89
all 13233
imp 13234 89
imp 1869 89
all 13236
= 902 17
imp 13238 89
all 13239
imp 13240 89
imp 13241 191
= 25 435
imp 13243 89
all 13244
imp 13245 89
= 1033 761
imp 1503 1735
imp 13248 89
imp 13249 89
imp 13247 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
imp 13246 13264
imp 13265 89
imp 13242 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
spec 2041 17 2923
spec 13271 5 13272
imp 2840 89
= 419 59
imp 13275 89
imp 2240 13276
imp 13277 89
imp 13278 89
imp 965 13279
imp 13280 89
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
all 13285
imp 13286 89
spec 2839 59 2923
= 902 974
imp 13289 89
all 13290
imp 13291 89
+ 979 435
= 17 13293
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
imp 13292 13298
imp 13299 89
imp 13300 89
imp 972 13301
imp 13302 89
imp 13303 89
imp 247 13304
imp 13305 89
imp 13306 89
all 13307
imp 13308 89
imp 13309 89
all 13310
imp 13311 89
= 69 70
imp 13313 89
imp 2091 13314
imp 13315 89
imp 13316 89
imp 13312 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
spec 13285 5 2923
= 59 59
imp 13324 89
imp 1869 13325
imp 13326 89
imp 13327 89
imp 1437 13328
imp 13329 89
spec 13320 1 2923
mp 1437 2923 2923
mp 1869 2923 2923
mp 13324 13333 8847
intro 13334
mp 13327 13332 13335
intro 13336
mp 13330 13331 13337
intro 13338
mp 13322 13323 13339
intro 13340
mp 13287 13288 13341
intro 13342
mp 13274 2923 13343
intro 13344
gen 13345
mp 13237 13273 13346
intro 13347
dne 13348
mp 13235 2923 13349
intro 13350
gen 13351
mp 887 13232 13352
intro 13353
dne 13354
gen 13355
gen 13356
mp 2109 13231 13357
intro 13358
= 11689 17
imp 13360 89
all 13361
imp 13362 89
imp 13363 191
= 25 369
imp 13365 89
all 13366
imp 13367 89
= 1033 844
= 902 1923
imp 13370 89
all 13371
imp 13372 89
+ 1928 435
= 17 13374
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
imp 13373 13379
imp 13380 89
imp 13381 89
imp 1920 13382
imp 13383 89
imp 13384 89
imp 247 13385
imp 13386 89
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
all 13391
imp 13392 89
imp 13393 1735
imp 13394 89
imp 13395 89
imp 13369 13396
imp 13397 89
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
all 13402
imp 13403 89
imp 13404 89
all 13405
imp 13406 89
imp 13407 89
all 13408
imp 13409 89
imp 13368 13410
imp 13411 89
imp 13364 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
all 13417
imp 2041 13418
all 13419
imp 311 191
= 25 0
imp 13422 89
all 13423
imp 13424 89
= 1033 0
= 902 234
imp 13427 89
all 13428
imp 13429 89
+ 239 435
= 17 13431
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
imp 13430 13436
imp 13437 89
imp 13438 89
imp 289 13439
imp 13440 89
imp 13441 89
imp 247 13442
imp 13443 89
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
all 13448
imp 13449 89
imp 13450 1735
imp 13451 89
imp 13452 89
imp 13426 13453
imp 13454 89
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
all 13459
imp 13460 89
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
all 13465
imp 13466 89
imp 13425 13467
imp 13468 89
imp 13421 13469
imp 13470 89
imp 13471 89
all 13472
imp 13473 89
all 13474
ind 2041
imp 315 890
imp 216 89
all 13478
imp 13479 89
= 892 0
imp 13450 1008
imp 13482 89
imp 13483 89
imp 13481 13484
imp 13485 89
imp 13486 89
all 13487
imp 13488 89
imp 13489 89
all 13490
imp 13491 89
imp 13492 89
all 13493
imp 13494 89
imp 13495 89
all 13496
imp 13497 89
imp 13480 13498
imp 13499 89
imp 13477 13500
imp 13501 89
spec 13472 0 2923
imp 315 13502
spec 1031 0 2923
spec 13504 1 13505
imp 8822 315
imp 97 13507
spec 210 0 2923
spec 13508 1 13509
spec 97 1 2923
mp 97 13510 13511
subst 191 0 1 2923 11311
mp 191 2923 13513
intro 13514
mp 8822 13512 13515
mp 315 13506 13516
mp 13502 13503 13517
intro 13518
mp 13474 2923 13519
intro 13520
imp 315 1231
imp 13450 1880
imp 13523 89
imp 13524 89
imp 13481 13525
imp 13526 89
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
all 13534
imp 13535 89
imp 13536 89
all 13537
imp 13538 89
imp 13480 13539
imp 13540 89
imp 13522 13541
imp 13542 89
spec 13472 51 2923
subst 3692 1 0 2923 3712
spec 1312 0 2923
subst 13543 0 1 13545 13546
mp 13543 13544 13547
intro 13548
mp 13474 2923 13549
intro 13550
mp 192 13521 13551
intro 13552
dne 13553
gen 13554
mp 13475 13476 13555
spec 198 1 2923
mp 192 13557 2923
= 1973 112
imp 13559 89
all 13560
imp 13561 89
imp 13562 191
= 113 632
imp 13564 89
all 13565
imp 13566 89
= 1771 938
imp 2007 1848
imp 13569 89
imp 13570 89
imp 13568 13571
imp 13572 89
imp 13573 89
all 13574
imp 13575 89
imp 13576 89
all 13577
imp 13578 89
imp 13579 89
all 13580
imp 13581 89
imp 13582 89
all 13583
imp 13584 89
imp 13567 13585
imp 13586 89
imp 13563 13587
imp 13588 89
imp 13589 89
all 13590
imp 13591 89
imp 6049 191
= 25 127
imp 13594 89
all 13595
imp 13596 89
= 1033 590
imp 1796 1735
imp 13599 89
imp 13600 89
imp 13598 13601
imp 13602 89
imp 13603 89
all 13604
imp 13605 89
imp 13606 89
all 13607
imp 13608 89
imp 13609 89
all 13610
imp 13611 89
imp 13612 89
all 13613
imp 13614 89
imp 13597 13615
imp 13616 89
imp 13593 13617
imp 13618 89
imp 13619 89
all 13620
spec 13271 1 2923
= 1644 127
imp 13623 89
all 13624
imp 13625 89
imp 13626 191
= 128 634
imp 13628 89
all 13629
imp 13630 89
= 1467 903
imp 1685 2070
imp 13633 89
imp 13634 89
imp 13632 13635
imp 13636 89
imp 13637 89
all 13638
imp 13639 89
imp 13640 89
all 13641
imp 13642 89
imp 13643 89
all 13644
imp 13645 89
imp 13646 89
all 13647
imp 13648 89
imp 13631 13649
imp 13650 89
imp 13627 13651
imp 13652 89
imp 13653 89
all 13654
imp 13655 89
= 902 369
imp 13657 89
all 13658
imp 13659 89
imp 13660 191
= 736 435
imp 13662 89
all 13663
imp 13664 89
= 1912 761
imp 1503 1951
imp 13667 89
imp 13668 89
imp 13666 13669
imp 13670 89
imp 13671 89
all 13672
imp 13673 89
imp 13674 89
all 13675
imp 13676 89
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
all 13681
imp 13682 89
imp 13665 13683
imp 13684 89
imp 13661 13685
imp 13686 89
imp 13687 89
all 13688
imp 11116 89
all 13690
imp 13691 89
spec 13692 6 2923
= 8184 435
imp 13694 89
all 13695
imp 13696 89
imp 13697 191
= 2162 844
imp 13699 89
all 13700
imp 13701 89
= 2167 1043
imp 8229 2219
imp 13704 89
imp 13705 89
imp 13703 13706
imp 13707 89
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
all 13712
imp 13713 89
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
all 13718
imp 13719 89
imp 13702 13720
imp 13721 89
imp 13698 13722
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
imp 13626 216
imp 1538 1692
imp 13729 89
imp 13730 89
imp 1685 13731
imp 13732 89
imp 13733 89
imp 13632 13734
imp 13735 89
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
imp 13631 13748
imp 13749 89
imp 13728 13750
imp 13751 89
spec 13725 8 2923
= 8184 5
imp 13754 89
all 13755
imp 13756 89
imp 13757 8151
= 8 844
imp 13759 89
all 13760
imp 13761 89
= 892 1043
imp 965 8159
imp 13764 89
imp 13765 89
imp 8229 13766
imp 13767 89
imp 13768 89
imp 13763 13769
imp 13770 89
imp 13771 89
all 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
all 13781
imp 13782 89
imp 13762 13783
imp 13784 89
imp 13758 13785
imp 13786 89
subst 5143 112 168 2923 5344
= 902 112
imp 13789 89
all 13790
imp 13791 89
imp 13792 1461
= 113 435
imp 13794 89
all 13795
imp 13796 89
= 1771 761
imp 1503 1823
imp 13799 89
imp 13800 89
imp 13798 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 13797 13815
imp 13816 89
imp 13793 13817
imp 13818 89
imp 12780 2480
imp 2192 2490
imp 13821 89
imp 13822 89
imp 12786 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
imp 13831 89
all 13832
imp 13833 89
imp 13834 89
all 13835
imp 13836 89
imp 12785 13837
imp 13838 89
imp 13820 13839
imp 13840 89
= 2156 632
imp 13842 89
all 13843
imp 13844 89
imp 13845 191
= 633 583
imp 13847 89
all 13848
imp 13849 89
= 1578 794
imp 2192 1621
imp 13852 89
imp 13853 89
imp 13851 13854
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
imp 13850 13868
imp 13869 89
imp 13846 13870
imp 13871 89
= 8184 632
imp 13873 89
all 13874
imp 13875 89
imp 13876 13422
= 633 844
imp 13878 89
all 13879
imp 13880 89
= 1578 1043
* 59 6891
= 13883 17
imp 13884 89
imp 999 13885
imp 13886 89
imp 13887 89
imp 1614 13888
imp 13889 89
imp 13890 89
imp 8229 13891
imp 13892 89
imp 13893 89
imp 13882 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
all 13906
imp 13907 89
imp 13881 13908
imp 13909 89
imp 13877 13910
imp 13911 89
imp 13872 13912
imp 13841 13913
= 1097 435
imp 13915 89
all 13916
imp 13917 89
imp 13918 1461
= 2162 590
imp 13920 89
all 13921
imp 13922 89
= 2167 894
imp 2216 1544
imp 13925 89
imp 13926 89
imp 1147 13927
imp 13928 89
imp 13929 89
imp 13924 13930
imp 13931 89
imp 13932 89
all 13933
imp 13934 89
imp 13935 89
all 13936
imp 13937 89
imp 13938 89
all 13939
imp 13940 89
imp 13941 89
all 13942
imp 13943 89
imp 13923 13944
imp 13945 89
imp 13919 13946
imp 13947 89
= 1097 634
imp 13949 89
all 13950
imp 13951 89
imp 13952 191
= 902 590
imp 13954 89
all 13955
imp 13956 89
= 3560 894
imp 1147 3588
imp 13959 89
imp 13960 89
imp 13958 13961
imp 13962 89
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
all 13967
imp 13968 89
imp 13969 89
all 13970
imp 13971 89
imp 13972 89
all 13973
imp 13974 89
imp 13957 13975
imp 13976 89
imp 13953 13977
imp 13978 89
= 8255 634
imp 13980 89
all 13981
imp 13982 89
imp 13983 216
= 902 938
imp 13985 89
all 13986
imp 13987 89
= 3560 1511
imp 3585 1692
imp 13990 89
imp 13991 89
imp 8290 13992
imp 13993 89
imp 13994 89
imp 13989 13995
imp 13996 89
imp 13997 89
all 13998
imp 13999 89
imp 14000 89
all 14001
imp 14002 89
imp 14003 89
all 14004
imp 14005 89
imp 14006 89
all 14007
imp 14008 89
imp 13988 14009
imp 14010 89
imp 13984 14011
imp 14012 89
imp 13979 14013
imp 13948 14014
all 14015
spec 8552 17 8553
spec 14016 5 14017
spec 13914 1 14018
mp 13819 14019 2923
mp 13687 14020 2923
subst 13787 168 112 13788 14021
mp 13752 13753 14022
intro 14023
mp 13727 2923 14024
intro 14025
gen 14026
mp 13689 13693 14027
intro 14028
dne 14029
mp 13656 2923 14030
intro 14031
gen 14032
mp 13621 13622 14033
intro 14034
dne 14035
mp 13592 2923 14036
intro 14037
gen 14038
mp 196 13558 14039
intro 14040
dne 14041
mp 13417 2923 14042
intro 14043
= 11684 5
imp 14045 89
all 14046
imp 14047 89
imp 14048 1231
= 8 168
imp 14050 89
all 14051
imp 14052 89
= 892 634
imp 5158 286
all 14055
all 14056
= 902 5164
imp 14058 89
all 14059
imp 14060 89
+ 5169 435
= 17 14062
imp 14063 89
all 14064
imp 14065 89
imp 14066 89
imp 14061 14067
imp 14068 89
imp 14069 89
imp 14057 14070
imp 14071 89
imp 14072 89
imp 247 14073
imp 14074 89
imp 14075 89
all 14076
imp 14077 89
imp 14078 89
all 14079
imp 14080 89
imp 14081 1880
imp 14082 89
imp 14083 89
imp 14054 14084
imp 14085 89
imp 14086 89
all 14087
imp 14088 89
imp 14089 89
all 14090
imp 14091 89
imp 14092 89
all 14093
imp 14094 89
imp 14095 89
all 14096
imp 14097 89
imp 14053 14098
imp 14099 89
imp 14049 14100
imp 14101 89
spec 13415 51 2923
= 11689 5
imp 14104 89
all 14105
imp 14106 89
imp 14107 1231
= 8 369
imp 14109 89
all 14110
imp 14111 89
= 892 844
imp 13393 1880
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
spec 1312 6 2923
subst 14134 0 1 13545 14135
mp 14102 14103 14136
intro 14137
mp 13417 2923 14138
intro 14139
mp 192 14044 14140
intro 14141
dne 14142
gen 14143
intro 14144
gen 14145
mp 13420 13556 14146
mp 2042 13359 14147
intro 14148
imp 5746 89
= 17 112
imp 14151 89
imp 12515 89
imp 14153 6053
imp 706 14154
spec 210 17 2923
spec 14155 112 14156
mp 1770 14157 8789
subst 5748 17 112 2923 5756
mp 5746 2923 14159
intro 14160
mp 14152 14158 14161
+ 632 5
= 14163 435
imp 14164 8440
+ 634 17
= 14166 583
imp 14167 8498
all 14168
+ 844 17
= 14170 590
= 8344 938
imp 14172 89
all 14173
imp 14174 89
imp 14175 216
= 1097 903
imp 14177 89
all 14178
imp 14179 89
= 6907 1476
imp 6943 1692
imp 14182 89
imp 14183 89
imp 8374 14184
imp 14185 89
imp 14186 89
imp 14181 14187
imp 14188 89
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
all 14199
imp 14200 89
imp 14180 14201
imp 14202 89
imp 14176 14203
imp 14204 89
imp 6967 14205
imp 6524 14206
imp 14171 14207
all 14208
all 14209
= 1455 761
imp 3804 1461
imp 3124 1547
imp 14213 89
imp 14214 89
imp 3810 14215
imp 14216 89
imp 14217 89
all 14218
imp 14219 89
imp 14220 89
all 14221
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
all 14227
imp 14228 89
imp 3809 14229
imp 14230 89
imp 14212 14231
imp 14232 89
= 3076 632
imp 14234 89
all 14235
imp 14236 89
imp 14237 191
= 633 794
imp 14239 89
all 14240
imp 14241 89
= 1578 1156
imp 3124 1621
imp 14244 89
imp 14245 89
imp 14243 14246
imp 14247 89
imp 14248 89
all 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
imp 14254 89
all 14255
imp 14256 89
imp 14257 89
all 14258
imp 14259 89
imp 14242 14260
imp 14261 89
imp 14238 14262
imp 14263 89
= 9379 632
imp 14265 89
all 14266
imp 14267 89
imp 14268 216
= 633 1043
imp 14270 89
all 14271
imp 14272 89
= 1578 1157
imp 9414 1695
imp 14275 89
imp 14276 89
imp 14274 14277
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
all 14289
imp 14290 89
imp 14273 14291
imp 14292 89
imp 14269 14293
imp 14294 89
imp 14264 14295
imp 14233 14296
imp 14211 14297
all 14298
all 14299
all 14300
spec 1723 127 2923
spec 14301 112 14302
spec 14210 1 14303
spec 14169 17 14304
spec 14165 5 14305
mp 1908 14306 2923
mp 2511 14307 2923
mp 2536 14308 2923
mp 8183 2923 14309
intro 14310
gen 14311
mp 1910 14162 14312
intro 14313
dne 14314
mp 2031 2923 14315
intro 14316
= 1 18
= 13 51
= 736 112
imp 14320 89
all 14321
imp 14322 89
imp 14323 1231
= 1771 583
imp 1820 1288
imp 14326 89
imp 14327 89
imp 1070 14328
imp 14329 89
imp 14330 89
imp 14325 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
all 14337
imp 14338 89
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
all 14343
imp 14344 89
imp 12898 14345
imp 14346 89
imp 14324 14347
imp 14348 89
imp 14323 1461
imp 1070 1823
imp 14351 89
imp 14352 89
imp 14325 14353
imp 14354 89
imp 14355 89
all 14356
imp 14357 89
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
imp 12898 14367
imp 14368 89
imp 14350 14369
imp 14370 89
= 633 127
imp 14372 89
all 14373
imp 14374 89
imp 14375 2480
= 128 127
imp 14377 89
all 14378
imp 14379 89
= 1467 590
imp 1796 2490
imp 14382 89
imp 14383 89
imp 14381 14384
imp 14385 89
imp 14386 89
all 14387
imp 14388 89
imp 14389 89
all 14390
imp 14391 89
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
all 14396
imp 14397 89
imp 14380 14398
imp 14399 89
imp 14376 14400
imp 14401 89
imp 14375 191
imp 1796 2070
imp 14404 89
imp 14405 89
imp 14381 14406
imp 14407 89
imp 14408 89
all 14409
imp 14410 89
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
all 14415
imp 14416 89
imp 14417 89
all 14418
imp 14419 89
imp 14380 14420
imp 14421 89
imp 14403 14422
imp 14423 89
imp 14424 3688
imp 14402 14425
= 902 435
imp 14427 89
all 14428
imp 14429 89
imp 14430 1461
= 2162 435
imp 14432 89
all 14433
imp 14434 89
= 2167 761
imp 1503 13927
imp 14437 89
imp 14438 89
imp 14436 14439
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
imp 14435 14453
imp 14454 89
imp 14431 14455
imp 14456 89
imp 14430 191
imp 1503 2219
imp 14459 89
imp 14460 89
imp 14436 14461
imp 14462 89
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
all 14467
imp 14468 89
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
all 14473
imp 14474 89
imp 14435 14475
imp 14476 89
imp 14458 14477
imp 14478 89
imp 14479 104
imp 14457 14480
all 14481
= 2156 112
imp 14483 89
all 14484
imp 14485 89
imp 14486 1461
= 113 583
imp 14488 89
all 14489
imp 14490 89
= 1771 794
imp 2192 1823
imp 14493 89
imp 14494 89
imp 14492 14495
imp 14496 89
imp 14497 89
all 14498
imp 14499 89
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
all 14507
imp 14508 89
imp 14491 14509
imp 14510 89
imp 14487 14511
imp 14512 89
imp 14486 191
imp 2192 1848
imp 14515 89
imp 14516 89
imp 14492 14517
imp 14518 89
imp 14519 89
all 14520
imp 14521 89
imp 14522 89
all 14523
imp 14524 89
imp 14525 89
all 14526
imp 14527 89
imp 14528 89
all 14529
imp 14530 89
imp 14491 14531
imp 14532 89
imp 14514 14533
imp 14534 89
imp 14535 104
imp 14513 14536
all 14537
all 14538
spec 1874 17 2923
spec 14539 17 14540
spec 14482 5 14541
spec 14426 51 14542
= 7 127
imp 14544 89
all 14545
imp 14546 89
imp 14547 2480
= 1467 127
imp 1258 2490
imp 14550 89
imp 14551 89
imp 14549 14552
imp 14553 89
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
all 14558
imp 14559 89
imp 14560 89
all 14561
imp 14562 89
imp 14563 89
all 14564
imp 14565 89
imp 706 14566
imp 14567 89
imp 14548 14568
imp 14569 89
subst 14570 112 17 2923 2923
mp 14371 14543 14571
spec 1901 17 2923
mp 14349 14572 14573
subst 8714 5 51 14574 8741
= 302 51
imp 1642 191
imp 1572 14577
spec 11119 168 11120
spec 14578 1 14579
= 7 632
imp 14581 89
all 14582
imp 14583 89
subst 5143 112 17 2923 5344
spec 92 168 2923
subst 14584 17 112 14585 14586
mp 1906 14580 14587
mp 1972 14588 2923
subst 3692 1 0 14589 3712
subst 14576 0 1 14590 12405
subst 14319 51 5 14575 14591
refl 8
law 14593
subst 14318 8 51 14592 14594
imp 14584 1231
= 1578 127
imp 1614 1288
imp 14598 89
imp 14599 89
imp 1258 14600
imp 14601 89
imp 14602 89
imp 14597 14603
imp 14604 89
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
all 14615
imp 14616 89
imp 6053 14617
imp 14618 89
imp 14596 14619
imp 14620 89
= 369 193
refl 168
law 14623
subst 14622 17 112 14585 14624
spec 1901 168 2923
subst 14621 168 369 14625 14626
subst 11150 51 8 14595 14627
mp 2031 2923 14628
intro 14629
mp 14150 14317 14630
intro 14631
dne 14632
mp 2031 2923 14633
intro 14634
= 13 0
= 2 0
= 113 369
imp 14638 89
all 14639
imp 14640 89
imp 706 8780
imp 1460 14642
imp 108 7941
imp 11089 14644
all 14645
spec 125 369 2923
spec 14646 17 14647
spec 14643 168 14648
mp 1765 14649 2923
spec 102 17 2923
mp 14641 14650 14651
mp 1906 14580 14652
mp 1972 14653 2923
subst 3692 1 0 14654 3712
add0 0
law 14656
subst 14637 0 1 14655 14657
subst 14636 0 5 11125 14658
subst 14318 8 0 14659 14594
= 1644 5
imp 14661 89
all 14662
imp 14663 89
imp 14664 890
= 8 634
imp 14666 89
all 14667
imp 14668 89
= 892 903
imp 1685 1008
imp 14671 89
imp 14672 89
imp 14670 14673
imp 14674 89
imp 14675 89
all 14676
imp 14677 89
imp 14678 89
all 14679
imp 14680 89
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
all 14685
imp 14686 89
imp 14669 14687
imp 14688 89
imp 14665 14689
imp 14690 89
imp 14664 14691
spec 1031 369 2923
spec 14692 168 14693
mp 1977 14694 11197
subst 11150 0 8 14660 14695
mp 2031 2923 14696
intro 14697
mp 8776 14635 14698
intro 14699
dne 14700
intro 14701
intro 14702
gen 14703
gen 14704
gen 14705
gen 14706
mp 2037 14149 14707
intro 14708
imp 12465 1231
= 25 17
imp 14711 89
all 14712
imp 14713 89
= 1033 435
imp 1094 1288
imp 14716 89
imp 14717 89
imp 930 14718
imp 14719 89
imp 14720 89
imp 14715 14721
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
imp 14714 14735
imp 14736 89
imp 14710 14737
imp 14738 89
* 52 51
= 14740 1
= 11299 5
= 11214 17
= 1283 5
imp 14744 14349
imp 1341 14745
imp 1437 14746
imp 1437 14747
imp 14743 14748
= 8000 112
imp 14375 1231
imp 1538 1288
imp 14752 89
imp 14753 89
imp 1796 14754
imp 14755 89
imp 14756 89
imp 14381 14757
imp 14758 89
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
all 14769
imp 14770 89
imp 14380 14771
imp 14772 89
imp 14751 14773
imp 14774 89
imp 1284 14775
imp 1341 14776
imp 2066 14777
imp 13312 14778
imp 14750 14779
all 14780
= 8002 127
imp 14430 1231
imp 2216 1288
imp 14784 89
imp 14785 89
imp 1503 14786
imp 14787 89
imp 14788 89
imp 14436 14789
imp 14790 89
imp 14791 89
all 14792
imp 14793 89
imp 14794 89
all 14795
imp 14796 89
imp 14797 89
all 14798
imp 14799 89
imp 14800 89
all 14801
imp 14802 89
imp 14435 14803
imp 14804 89
imp 14783 14805
imp 14806 89
imp 1284 14807
imp 1341 14808
imp 965 14809
imp 1258 14810
imp 14782 14811
all 14812
all 14813
= 2156 583
imp 14815 89
all 14816
imp 14817 89
imp 14818 1231
= 1104 583
imp 14820 89
all 14821
imp 14822 89
= 1109 794
imp 1184 1288
imp 14825 89
imp 14826 89
imp 2192 14827
imp 14828 89
imp 14829 89
imp 14824 14830
imp 14831 89
imp 14832 89
all 14833
imp 14834 89
imp 14835 89
all 14836
imp 14837 89
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
imp 14823 14844
imp 14845 89
imp 14819 14846
imp 14847 89
imp 1284 14848
imp 999 14849
imp 1094 14850
imp 930 14851
imp 14715 14852
all 14853
all 14854
all 14855
= 1097 590
imp 14857 89
all 14858
imp 14859 89
imp 14860 1102
= 2983 590
imp 14862 89
all 14863
imp 14864 89
= 2988 894
imp 3013 1190
imp 14867 89
imp 14868 89
imp 1147 14869
imp 14870 89
imp 14871 89
imp 14866 14872
imp 14873 89
imp 14874 89
all 14875
imp 14876 89
imp 14877 89
all 14878
imp 14879 89
imp 14880 89
all 14881
imp 14882 89
imp 14883 89
all 14884
imp 14885 89
imp 14865 14886
imp 14887 89
imp 14861 14888
imp 14889 89
imp 1096 14890
imp 999 14891
imp 1820 14892
imp 1070 14893
imp 14325 14894
all 14895
all 14896
all 14897
all 14898
imp 12738 1102
imp 2887 1193
imp 14901 89
imp 14902 89
imp 12744 14903
imp 14904 89
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
all 14909
imp 14910 89
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
all 14915
imp 14916 89
imp 12743 14917
imp 14918 89
imp 14900 14919
imp 14920 89
imp 1096 14921
imp 999 14922
imp 1094 14923
imp 1796 14924
imp 13598 14925
all 14926
all 14927
all 14928
all 14929
all 14930
spec 1225 5 2923
spec 14931 5 14932
spec 14899 51 14933
spec 14856 0 14934
spec 14814 1 14935
spec 14781 1 14936
spec 14749 51 14937
add0 5
law 14939
mp 14742 14938 14940
mp 843 14941 2923
mp 843 14942 2923
mp 301 14943 2923
* 7495 51
= 14945 1
= 14945 52
refl 14740
law 14948
subst 14947 52 1 7499 14949
subst 14946 52 1 7499 14950
mp 14741 14944 14951
mp 14739 2923 14952
intro 14953
gen 14954
mp 887 13232 14955
intro 14956
dne 14957
gen 14958
mp 1902 14709 14959
intro 14960
= 127 112
= 435 127
= 583 435
* 583 193
* 435 193
= 14965 14966
* 590 193
= 14968 14965
= 590 583
imp 14969 14970
* 761 193
= 14972 221
= 761 5
imp 14973 14974
all 14975
spec 229 583 2923
spec 14976 435 14977
spec 14971 1 14978
= 5147 7532
* 590 419
= 14981 1
* 435 69
* 69 435
* 419 583
= 14985 1
* 583 419
= 1 14987
= 14987 1
= 14987 7532
refl 14983
law 14991
subst 14990 69 3878 6814 14992
subst 14989 8908 8894 9074 14993
subst 14988 14983 8894 14994 14992
= 14985 5693
refl 14984
law 14997
subst 14996 69 3878 6814 14998
subst 14986 9162 8894 9208 14999
subst 14986 8894 14983 14995 15000
= 1 14985
imp 3080 9384
imp 3148 9420
imp 15004 89
imp 15005 89
imp 3124 15006
imp 15007 89
imp 15008 89
imp 3088 15009
imp 15010 89
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
all 15021
imp 15022 89
imp 3086 15023
imp 15024 89
imp 15003 15025
imp 15026 89
imp 4180 9450
imp 4212 9486
imp 15029 89
imp 15030 89
imp 3264 15031
imp 15032 89
imp 15033 89
imp 4188 15034
imp 15035 89
imp 15036 89
all 15037
imp 15038 89
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
all 15043
imp 15044 89
imp 15045 89
all 15046
imp 15047 89
imp 4186 15048
imp 15049 89
imp 15028 15050
imp 15051 89
* 324 583
= 15053 127
imp 8801 15054
imp 10202 15055
imp 10395 15056
imp 10371 15057
imp 15052 15058
imp 4388 9553
imp 4420 9600
imp 15061 89
imp 15062 89
imp 4300 15063
imp 15064 89
imp 15065 89
imp 4396 15066
imp 15067 89
imp 15068 89
all 15069
imp 15070 89
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
all 15075
imp 15076 89
imp 15077 89
all 15078
imp 15079 89
imp 4394 15080
imp 15081 89
imp 15060 15082
imp 15083 89
= 2948 435
imp 9664 15085
imp 1184 15086
imp 10453 15087
imp 10429 15088
imp 15084 15089
all 15090
imp 4629 9677
imp 4661 9749
imp 15093 89
imp 15094 89
imp 4543 15095
imp 15096 89
imp 15097 89
imp 4637 15098
imp 15099 89
imp 15100 89
all 15101
imp 15102 89
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
all 15107
imp 15108 89
imp 15109 89
all 15110
imp 15111 89
imp 4635 15112
imp 15113 89
imp 15092 15114
imp 15115 89
imp 3013 9776
imp 2887 15117
imp 10487 15118
imp 15116 15119
all 15120
all 15121
imp 6594 9788
imp 6626 9861
imp 15124 89
imp 15125 89
imp 4748 15126
imp 15127 89
imp 15128 89
imp 6602 15129
imp 15130 89
imp 15131 89
all 15132
imp 15133 89
imp 15134 89
all 15135
imp 15136 89
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
all 15141
imp 15142 89
imp 6600 15143
imp 15144 89
imp 15123 15145
imp 15146 89
imp 3148 9886
imp 3124 15148
imp 3088 15149
imp 15147 15150
all 15151
all 15152
all 15153
spec 10602 435 10679
spec 15154 127 15155
spec 15122 112 15156
spec 15091 17 15157
spec 15059 5 15158
mp 15027 15159 2923
mp 10320 15160 2923
mp 10202 15161 2923
mp 1796 15162 2923
mp 965 15163 2923
subst 15002 14984 112 15164 14998
subst 5144 14984 14983 15001 15165
subst 10813 112 14983 15166 10689
= 1 8882
subst 15168 8879 10694 10820 10818
= 14981 5147
* 583 69
refl 15171
law 15172
subst 15170 69 3878 6814 15173
subst 14982 10857 10694 10989 15174
subst 14982 10694 8879 15169 15175
subst 14982 8879 14983 15167 15176
subst 14980 69 193 2923 15177
mp 14967 14979 15178
mp 14964 2923 15179
intro 15180
gen 15181
mp 8816 8851 15182
intro 15183
dne 15184
mp 14963 2923 15185
intro 15186
gen 15187
mp 8809 8810 15188
intro 15189
dne 15190
mp 14962 2923 15191
intro 15192
gen 15193
mp 8803 8804 15194
intro 15195
dne 15196
mp 5746 2923 15197
intro 15198
gen 15199
mp 8803 8804 15200
intro 15201
dne 15202
mp 37 2923 15203
intro 15204
gen 15205
mp 1769 8789 15206
intro 15207
dne 15208
mp 104 2923 15209
intro 15210
spec 11085 1 11121
mp 1765 15212 2923
mp 1869 15213 2923
subst 3692 1 0 15214 3712
subst 3688 0 1 15215 11124
mp 104 2923 15216
intro 15217
mp 8776 15211 15218
intro 15219
dne 15220
intro 15221
intro 15222
gen 15223
gen 15224
gen 15225
gen 15226
mp 1875 14961 15227
intro 15228
mp 1732 2923 2923
intro 15230
intro 15231
mp 1755 2923 15232
intro 15233
dne 15234
mp 1731 15235 2923
intro 15236
intro 15237
gen 15238
gen 15239
gen 15240
mp 1761 15229 15241
intro 15242
imp 1368 315
all 15244
imp 1726 15245
all 15246
imp 1341 315
all 15248
ind 1726
spec 1343 1 2923
mp 1341 15251 2923
subst 3692 1 51 15252 3712
spec 306 0 2923
subst 315 51 1 15253 15254
intro 15255
gen 15256
mp 15249 15250 15257
imp 2781 286
all 15259
all 15260
imp 15261 2800
imp 15262 89
imp 15263 89
imp 247 15264
imp 15265 89
imp 15266 89
all 15267
imp 15268 89
imp 15269 89
all 15270
imp 15271 89
= 5 374
imp 15273 89
imp 999 15274
imp 15275 89
imp 15276 89
all 15277
imp 15278 89
imp 15272 15279
spec 1412 5 2923
spec 15280 1 15281
mp 1368 15282 2923
subst 8714 5 1403 2923 8741
= 302 369
imp 15285 89
all 15286
imp 15287 89
= 302 632
imp 15289 89
all 15290
imp 15291 89
= 302 639
imp 15293 89
all 15294
imp 15295 89
imp 315 15296
imp 15292 15297
spec 322 168 2923
spec 15298 1 15299
spec 306 17 2923
mp 15288 15300 15301
imp 999 315
spec 15303 1 2923
mp 1402 15304 2923
mp 315 15302 15305
subst 315 1403 5 15284 15306
intro 15307
mp 1404 2923 2923
intro 15309
intro 15310
mp 1406 2923 15311
intro 15312
dne 15313
mp 1404 15308 15314
intro 15315
mp 1402 2923 2923
intro 15317
intro 15318
mp 1406 2923 15319
intro 15320
dne 15321
mp 1402 15316 15322
intro 15323
mp 1407 15324 2923
mp 311 2923 15325
intro 15326
gen 15327
mp 1409 15283 15328
intro 15329
dne 15330
intro 15331
gen 15332
intro 15333
gen 15334
mp 15247 15258 15335
mp 1727 15243 15336
intro 15337
imp 8188 8151
imp 3585 8159
imp 15340 89
imp 15341 89
imp 8229 15342
imp 15343 89
imp 15344 89
imp 8194 15345
imp 15346 89
imp 15347 89
all 15348
imp 15349 89
imp 15350 89
all 15351
imp 15352 89
imp 15353 89
all 15354
imp 15355 89
imp 15356 89
all 15357
imp 15358 89
imp 8193 15359
imp 15360 89
imp 15339 15361
imp 15362 89
= 7923 0
imp 8259 15364
+ 590 583
* 59 15366
= 15367 17
imp 15368 89
imp 999 15369
imp 15370 89
imp 15371 89
imp 8314 15372
imp 15373 89
imp 15374 89
imp 8290 15375
imp 15376 89
imp 15377 89
imp 8266 15378
imp 15379 89
imp 15380 89
all 15381
imp 15382 89
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
all 15387
imp 15388 89
imp 15389 89
all 15390
imp 15391 89
imp 8264 15392
imp 15393 89
imp 15365 15394
imp 15395 89
imp 14175 13481
+ 761 590
* 59 15398
= 15399 17
imp 15400 89
imp 999 15401
imp 15402 89
imp 15403 89
imp 6943 15404
imp 15405 89
imp 15406 89
imp 8374 15407
imp 15408 89
imp 15409 89
imp 14181 15410
imp 15411 89
imp 15412 89
all 15413
imp 15414 89
imp 15415 89
all 15416
imp 15417 89
imp 15418 89
all 15419
imp 15420 89
imp 15421 89
all 15422
imp 15423 89
imp 14180 15424
imp 15425 89
imp 15397 15426
imp 15427 89
* 634 1
* 973 15429
* 15430 892
= 15431 8888
+ 12009 1
= 15433 5164
imp 15434 89
all 15435
imp 15436 89
+ 5169 8885
= 17 15438
imp 15439 89
all 15440
imp 15441 89
imp 15442 89
imp 15437 15443
imp 15444 89
imp 15445 89
imp 14057 15446
imp 15447 89
imp 15448 89
imp 247 15449
imp 15450 89
imp 15451 89
all 15452
imp 15453 89
imp 15454 89
all 15455
imp 15456 89
+ 12035 1
= 15458 1923
imp 15459 89
all 15460
imp 15461 89
+ 1928 8886
= 17 15463
imp 15464 89
all 15465
imp 15466 89
imp 15467 89
imp 15462 15468
imp 15469 89
imp 15470 89
imp 1920 15471
imp 15472 89
imp 15473 89
imp 247 15474
imp 15475 89
imp 15476 89
all 15477
imp 15478 89
imp 15479 89
all 15480
imp 15481 89
+ 844 634
= 15483 938
+ 938 844
= 15485 903
imp 1920 5229
imp 15487 89
imp 15488 89
imp 247 15489
imp 15490 89
imp 15491 89
all 15492
imp 15493 89
imp 15494 89
all 15495
imp 15496 89
* 8888 1
* 15498 1686
= 15499 8885
= 1686 0
imp 9383 15501
+ 794 761
* 59 15503
= 15504 17
imp 15505 89
imp 999 15506
imp 15507 89
imp 15508 89
imp 7038 15509
imp 15510 89
imp 15511 89
imp 9414 15512
imp 15513 89
imp 15514 89
imp 9390 15515
imp 15516 89
imp 15517 89
all 15518
imp 15519 89
imp 15520 89
all 15521
imp 15522 89
imp 15523 89
all 15524
imp 15525 89
imp 15526 89
all 15527
imp 15528 89
imp 9389 15529
imp 15530 89
imp 15502 15531
imp 15532 89
imp 15500 15533
imp 15497 15534
imp 9349 15535
imp 9376 15536
imp 15486 15537
+ 903 938
= 15539 1043
imp 1586 5271
imp 15541 89
imp 15542 89
imp 247 15543
imp 15544 89
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
all 15549
imp 15550 89
= 8154 8886
= 8153 0
imp 9449 15553
+ 894 794
* 59 15555
= 15556 17
imp 15557 89
imp 999 15558
imp 15559 89
imp 15560 89
imp 7142 15561
imp 15562 89
imp 15563 89
imp 9480 15564
imp 15565 89
imp 15566 89
imp 9456 15567
imp 15568 89
imp 15569 89
all 15570
imp 15571 89
imp 15572 89
all 15573
imp 15574 89
imp 15575 89
all 15576
imp 15577 89
imp 15578 89
all 15579
imp 15580 89
imp 9455 15581
imp 15582 89
imp 15554 15583
imp 15584 89
imp 15552 15585
imp 15551 15586
imp 3585 15587
imp 9539 15588
imp 15540 15589
all 15590
+ 1043 903
= 15592 1511
= 736 1660
imp 15594 89
all 15595
imp 15596 89
+ 1665 112
= 17 15598
imp 15599 89
all 15600
imp 15601 89
imp 15602 89
imp 15597 15603
imp 15604 89
imp 15605 89
imp 1657 15606
imp 15607 89
imp 15608 89
imp 247 15609
imp 15610 89
imp 15611 89
all 15612
imp 15613 89
imp 15614 89
all 15615
imp 15616 89
= 15366 0
imp 9552 15618
+ 1035 894
* 59 15620
= 15621 17
imp 15622 89
imp 999 15623
imp 15624 89
imp 15625 89
imp 7248 15626
imp 15627 89
imp 15628 89
imp 9594 15629
imp 15630 89
imp 15631 89
imp 9559 15632
imp 15633 89
imp 15634 89
all 15635
imp 15636 89
imp 15637 89
all 15638
imp 15639 89
imp 15640 89
all 15641
imp 15642 89
imp 15643 89
all 15644
imp 15645 89
imp 9558 15646
imp 15647 89
imp 15619 15648
imp 15649 89
imp 15368 15650
imp 15617 15651
imp 8314 15652
imp 8290 15653
imp 15593 15654
all 15655
all 15656
= 15398 0
imp 9676 15658
+ 1156 1035
* 59 15660
= 15661 17
imp 15662 89
imp 999 15663
imp 15664 89
imp 15665 89
imp 9743 15666
imp 15667 89
imp 15668 89
imp 9719 15669
imp 15670 89
imp 15671 89
imp 9684 15672
imp 15673 89
imp 15674 89
all 15675
imp 15676 89
imp 15677 89
all 15678
imp 15679 89
imp 15680 89
all 15681
imp 15682 89
imp 15683 89
all 15684
imp 15685 89
imp 9682 15686
imp 15687 89
imp 15659 15688
imp 15689 89
imp 15400 15690
imp 999 15691
imp 6943 15692
imp 8374 15693
imp 14181 15694
all 15695
all 15696
all 15697
imp 9787 1102
imp 9855 1190
imp 15700 89
imp 15701 89
imp 9831 15702
imp 15703 89
imp 15704 89
imp 9795 15705
imp 15706 89
imp 15707 89
all 15708
imp 15709 89
imp 15710 89
all 15711
imp 15712 89
imp 15713 89
all 15714
imp 15715 89
imp 15716 89
all 15717
imp 15718 89
imp 9793 15719
imp 15720 89
imp 15699 15721
imp 15722 89
imp 1096 15723
imp 999 15724
imp 7038 15725
imp 9414 15726
imp 9390 15727
all 15728
all 15729
all 15730
all 15731
= 1033 1120
= 9894 583
imp 15734 89
all 15735
imp 15736 89
imp 15737 1102
= 1104 2860
imp 15739 89
all 15740
imp 15741 89
= 1109 4273
imp 9941 1193
imp 15744 89
imp 15745 89
imp 15743 15746
imp 15747 89
imp 15748 89
all 15749
imp 15750 89
imp 15751 89
all 15752
imp 15753 89
imp 15754 89
all 15755
imp 15756 89
imp 15757 89
all 15758
imp 15759 89
imp 15742 15760
imp 15761 89
imp 15738 15762
imp 15763 89
imp 1096 15764
imp 999 15765
imp 1094 15766
imp 9480 15767
imp 15733 15768
all 15769
all 15770
all 15771
all 15772
all 15773
spec 1225 938 2923
spec 15774 844 15775
spec 15732 892 15776
spec 15698 634 15777
spec 15657 8888 15778
spec 15591 973 15779
spec 15538 15429 15780
= 15485 1
+ 844 435
s 15783
+ 938 583
s 15785
= 15786 193
refl 15784
law 15788
subst 15787 15783 590 2923 15789
+ 435 583
+ 51 15791
+ 51 15792
= 1 15786
= 15786 1
+ 15792 51
+ 583 590
+ 51 15797
+ 15798 51
= 15799 1
+ 15791 51
+ 51 15801
+ 15797 51
+ 51 15803
= 15804 302
= 15803 1
+ 435 7395
+ 583 302
+ 51 1104
= 15808 15809
+ 590 8
+ 5 2983
= 15811 15812
all 15813
spec 34 435 2923
spec 15814 51 15815
spec 15810 583 15816
+ 435 2593
+ 583 6408
= 15819 1104
refl 15818
law 15821
subst 15820 2593 7395 7401 15822
+ 15797 1
+ 583 2983
= 15824 15825
+ 4374 1
= 15827 15811
all 15828
spec 23 435 2923
spec 15829 583 15830
spec 15826 51 15831
subst 15806 15818 15807 15823 15832
subst 15806 15807 15792 15817 15833
refl 15802
law 15835
subst 15805 15801 15792 15834 15836
+ 15798 1
+ 51 15824
= 15838 15839
spec 10165 15791 10166
spec 15840 51 15841
subst 15800 15802 15793 15837 15842
s 15792
= 1 15799
+ 15792 0
s 15846
+ 15798 0
s 15848
= 15849 193
add0 15792
law 15851
refl 15847
law 15853
subst 15850 15846 15792 15852 15854
addS 15792 0
law 15856
subst 15800 15847 15844 15855 15857
refl 15796
law 15859
subst 15845 15796 15844 15858 15860
= 15785 1
+ 7395 435
+ 7491 583
= 15864 1
+ 51 8153
+ 51 15366
= 15867 302
spec 7399 435 7400
refl 15866
law 15870
subst 15868 8153 15791 15869 15871
+ 7491 1
+ 51 2983
= 15873 15874
spec 10165 583 10166
spec 15875 435 15876
subst 15865 15866 15792 15872 15877
= 15785 4894
refl 15783
law 15880
subst 15879 844 7395 7417 15881
subst 15862 15863 15792 15878 15882
subst 15787 15783 15792 15883 15789
subst 15795 15844 15796 15861 15884
subst 15795 15796 15793 15843 15885
subst 15794 15784 15793 15886 15789
+ 7395 4892
+ 7491 7395
= 15889 1
+ 583 4892
+ 51 15891
+ 590 7395
+ 51 15893
= 15894 302
= 15893 1
+ 590 302
= 15897 15874
+ 761 8
+ 5 3082
= 15899 15900
all 15901
spec 34 583 2923
spec 15902 51 15903
spec 15898 435 15904
subst 15896 15866 15792 15872 15905
refl 15892
law 15907
subst 15895 15891 15792 15906 15908
spec 15875 4892 15876
subst 15890 15892 15793 15909 15910
+ 7395 634
+ 7491 844
= 15913 15873
refl 15912
law 15915
subst 15914 634 4892 4916 15916
+ 1 844
= 15485 15918
refl 15483
law 15920
subst 15919 844 7395 7417 15921
subst 15782 15912 15888 15917 15922
subst 15782 15888 15793 15911 15923
subst 15782 15793 15784 15887 15924
subst 15782 15784 938 15790 15925
mp 15484 15781 15926
mp 9349 15927 10313
spec 7863 5 7864
mp 1820 15929 2923
mp 15482 15928 15930
* 1043 112
s 15932
+ 15933 1
= 15934 1923
imp 15935 89
all 15936
imp 15937 89
+ 1928 15932
= 17 15939
imp 15940 89
all 15941
imp 15942 89
imp 15943 89
imp 15938 15944
imp 15945 89
imp 15946 89
imp 1920 15947
imp 15948 89
imp 15949 89
imp 247 15950
imp 15951 89
imp 15952 89
all 15953
imp 15954 89
imp 15955 89
all 15956
imp 15957 89
imp 9664 15958
spec 884 435 2923
spec 15959 1 15960
mp 8801 15961 2923
mp 15457 15931 15962
* 8888 973
* 15964 1686
= 15965 1
* 5 15429
* 15967 127
* 844 15968
* 973 1
* 15970 112
* 634 15971
+ 15969 15972
* 17 973
* 15974 435
* 938 15975
* 8889 127
* 844 15977
+ 15976 15978
= 15979 1
+ 6482 5846
+ 6484 6214
= 15982 7927
= 1 761
= 1 15785
subst 15985 15783 590 2923 15881
refl 590
law 15987
subst 15984 590 15783 15986 15988
= 15982 1
+ 6497 5145
+ 17 15991
+ 17 15992
* 15784 17
* 15786 112
= 1 15995
= 15995 1
* 15793 17
+ 51 15798
* 15999 112
= 16000 1
* 15792 17
+ 5932 16002
* 15798 112
+ 7575 16004
= 16005 1
+ 17 16002
+ 112 16004
= 16008 113
= 16004 1
* 15791 17
+ 5932 16011
* 15797 112
+ 7575 16013
= 16014 1
+ 17 16011
+ 112 16013
= 16017 113
= 16013 1
+ 6856 4959
+ 8941 4924
= 16021 1
+ 6497 4959
+ 8916 4924
+ 8916 1
= 16024 16025
refl 16023
law 16027
subst 16026 4959 5145 5151 16028
= 16021 7584
refl 16020
law 16031
subst 16030 6856 6497 8947 16032
subst 16022 16023 15991 16029 16033
* 15797 1
+ 7532 5147
= 16035 16036
spec 9085 583 9086
spec 16037 17 16038
subst 16019 16020 15991 16034 16039
refl 16016
law 16041
subst 16018 16011 15991 16040 16042
+ 1 16013
= 16014 16044
refl 16012
law 16046
subst 16045 5932 17 7586 16047
subst 16015 16016 15992 16043 16048
* 15798 1
+ 55 16035
= 16050 16051
spec 7598 15791 7599
spec 16052 17 16053
subst 16010 16012 15992 16049 16054
refl 16007
law 16056
subst 16009 16002 15992 16055 16057
+ 1 16004
= 16005 16059
refl 16003
law 16061
subst 16060 5932 17 7586 16062
subst 16006 16007 15993 16058 16063
* 15999 1
+ 55 16050
= 16065 16066
spec 7598 15792 7599
spec 16067 17 16068
subst 16001 16003 15993 16064 16069
= 15995 2749
refl 15994
law 16072
subst 16071 15784 15793 15886 16073
subst 15997 15998 15993 16070 16074
subst 15996 15994 15993 16075 16073
+ 17 6497
+ 7518 16077
+ 112 8916
+ 7520 16079
= 16080 1
+ 5145 16077
+ 17 16082
+ 5241 16079
+ 112 16084
= 16085 113
= 16084 1
+ 5145 6497
+ 17 16088
+ 5241 8916
+ 112 16090
= 16091 113
+ 5241 1
+ 1 5241
= 16093 16094
spec 15 5145 2923
spec 16095 6497 16096
refl 16089
law 16098
subst 16092 16088 15991 16097 16099
+ 5241 113
+ 112 16093
= 16101 16102
* 127 761
+ 16104 8
+ 16104 1
+ 5 16106
= 16105 16107
all 16108
spec 34 5145 2923
spec 16109 17 16110
spec 16103 6497 16111
subst 16087 16089 15992 16100 16112
refl 16083
law 16114
subst 16086 16082 15992 16113 16115
+ 7520 1
= 16117 16102
+ 7560 1
= 16119 8043
all 16120
spec 23 17 2923
spec 16121 5145 16122
spec 16118 16077 16123
subst 16081 16083 15993 16116 16124
+ 7518 5846
+ 7520 6214
= 16127 16117
= 6214 1
* 4892 17
* 7395 112
= 16131 1
+ 5932 6856
+ 7575 8941
= 16134 1
+ 17 6856
+ 112 8941
= 16137 113
refl 16136
law 16139
subst 16138 6856 6497 8947 16140
+ 1 8941
= 16134 16142
refl 16133
law 16144
subst 16143 5932 17 7586 16145
subst 16135 16136 16077 16141 16146
* 7395 1
+ 55 7532
= 16148 16149
spec 7598 435 7599
spec 16150 17 16151
subst 16132 16133 16077 16147 16152
= 6214 2749
refl 5846
law 16155
subst 16154 634 4892 4916 16156
subst 16129 16130 16077 16153 16157
refl 16126
law 16159
subst 16128 5846 16077 16158 16160
+ 1 6214
= 15982 16162
refl 15981
law 16164
subst 16163 6482 7518 7607 16165
subst 15990 16126 16078 16161 16166
subst 15990 16078 15993 16125 16167
subst 15990 15993 15994 16076 16168
subst 15983 15783 590 15989 16169
* 938 1
+ 16171 15978
= 16172 15982
= 1 15975
+ 583 634
= 16175 590
imp 2981 1102
imp 2887 14869
imp 16178 89
imp 16179 89
imp 2989 16180
imp 16181 89
imp 16182 89
all 16183
imp 16184 89
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
all 16189
imp 16190 89
imp 16191 89
all 16192
imp 16193 89
imp 2987 16194
imp 16195 89
imp 16177 16196
imp 16197 89
+ 590 844
= 16199 761
* 70 435
= 16201 112
imp 15497 16202
imp 1796 16203
imp 10202 16204
imp 16200 16205
imp 15027 16206
+ 761 938
= 16208 794
= 2482 127
imp 15551 16210
imp 2216 16211
imp 10395 16212
imp 16209 16213
imp 15052 16214
all 16215
+ 794 903
= 16217 894
imp 15617 2949
imp 1184 16219
imp 1147 16220
imp 16218 16221
imp 15084 16222
all 16223
all 16224
imp 999 1186
imp 3013 16226
imp 2887 16227
imp 2989 16228
imp 15116 16229
all 16230
all 16231
all 16232
imp 6594 1102
imp 6626 1190
imp 16235 89
imp 16236 89
imp 4748 16237
imp 16238 89
imp 16239 89
imp 6602 16240
imp 16241 89
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
all 16246
imp 16247 89
imp 16248 89
all 16249
imp 16250 89
imp 16251 89
all 16252
imp 16253 89
imp 6600 16254
imp 16255 89
imp 16234 16256
imp 16257 89
imp 3148 1443
imp 3124 16259
imp 3088 16260
imp 16258 16261
all 16262
all 16263
all 16264
all 16265
imp 6671 1102
imp 6713 1193
imp 16268 89
imp 16269 89
imp 6677 16270
imp 16271 89
imp 16272 89
all 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
imp 16278 89
all 16279
imp 16280 89
imp 16281 89
all 16282
imp 16283 89
imp 6676 16284
imp 16285 89
imp 16267 16286
imp 16287 89
= 1033 1119
imp 3264 1444
imp 16289 16290
imp 16288 16291
all 16292
all 16293
all 16294
all 16295
all 16296
spec 1453 590 2923
spec 16297 583 16298
spec 16266 127 16299
spec 16233 634 16300
spec 16225 17 16301
spec 16216 5 16302
spec 16207 15429 16303
mp 16198 16304 2923
= 16199 1
subst 15985 15783 15792 15883 15881
= 16199 2983
refl 16175
law 16309
subst 16308 634 4892 4916 16310
subst 16306 15891 15792 15906 16311
subst 16306 15792 15783 16307 16312
subst 16306 15783 590 2923 16313
mp 16176 16305 16314
mp 1796 16315 2923
mp 1820 16316 2923
mp 15457 16317 15962
refl 15968
law 16319
subst 16174 15968 17 16318 16320
* 844 1
+ 6484 16322
= 16323 15982
= 1 15977
= 15783 590
imp 6901 2946
imp 6943 2953
imp 16328 89
imp 16329 89
imp 2887 16330
imp 16331 89
imp 16332 89
imp 6908 16333
imp 16334 89
imp 16335 89
all 16336
imp 16337 89
imp 16338 89
all 16339
imp 16340 89
imp 16341 89
all 16342
imp 16343 89
imp 16344 89
all 16345
imp 16346 89
imp 6906 16347
imp 16348 89
imp 16327 16349
imp 16350 89
imp 6996 1102
imp 7038 1190
imp 16353 89
imp 16354 89
imp 3124 16355
imp 16356 89
imp 16357 89
imp 7003 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
imp 16363 89
all 16364
imp 16365 89
imp 16366 89
all 16367
imp 16368 89
imp 16369 89
all 16370
imp 16371 89
imp 7001 16372
imp 16373 89
imp 16352 16374
imp 16375 89
= 15785 761
* 15498 127
= 16378 112
imp 9664 16379
imp 9349 16380
imp 10202 16381
imp 16377 16382
imp 16376 16383
imp 7100 9384
imp 7142 9420
imp 16386 89
imp 16387 89
imp 3264 16388
imp 16389 89
imp 16390 89
imp 7107 16391
imp 16392 89
imp 16393 89
all 16394
imp 16395 89
imp 16396 89
all 16397
imp 16398 89
imp 16399 89
all 16400
imp 16401 89
imp 16402 89
all 16403
imp 16404 89
imp 7105 16405
imp 16406 89
imp 16385 16407
imp 16408 89
+ 903 590
= 16410 794
= 1539 127
imp 7835 16412
imp 3585 16413
imp 10395 16414
imp 16411 16415
imp 16409 16416
all 16417
imp 7206 9450
imp 7248 9486
imp 16420 89
imp 16421 89
imp 4300 16422
imp 16423 89
imp 16424 89
imp 7213 16425
imp 16426 89
imp 16427 89
all 16428
imp 16429 89
imp 16430 89
all 16431
imp 16432 89
imp 16433 89
all 16434
imp 16435 89
imp 16436 89
all 16437
imp 16438 89
imp 7211 16439
imp 16440 89
imp 16419 16441
imp 16442 89
+ 1043 761
= 16444 894
imp 10282 2483
imp 8314 16446
imp 1147 16447
imp 16445 16448
imp 16443 16449
all 16450
all 16451
= 4495 1476
imp 16453 89
all 16454
imp 16455 89
imp 16456 9553
= 4252 1156
imp 16458 89
all 16459
imp 16460 89
= 9683 1111
imp 9743 9600
imp 16463 89
imp 16464 89
imp 4543 16465
imp 16466 89
imp 16467 89
imp 16462 16468
imp 16469 89
imp 16470 89
all 16471
imp 16472 89
imp 16473 89
all 16474
imp 16475 89
imp 16476 89
all 16477
imp 16478 89
imp 16479 89
all 16480
imp 16481 89
imp 16461 16482
imp 16483 89
imp 16457 16484
imp 16485 89
imp 999 2949
imp 6943 16487
imp 2887 16488
imp 6908 16489
imp 16486 16490
all 16491
all 16492
all 16493
= 4702 1157
imp 16495 89
all 16496
imp 16497 89
imp 16498 1102
= 4495 1119
imp 16500 89
all 16501
imp 16502 89
= 9794 2852
imp 4748 15702
imp 16505 89
imp 16506 89
imp 16504 16507
imp 16508 89
imp 16509 89
all 16510
imp 16511 89
imp 16512 89
all 16513
imp 16514 89
imp 16515 89
all 16516
imp 16517 89
imp 16518 89
all 16519
imp 16520 89
imp 16503 16521
imp 16522 89
imp 16499 16523
imp 16524 89
imp 7038 1443
imp 3124 16526
imp 7003 16527
imp 16525 16528
all 16529
all 16530
all 16531
all 16532
spec 16297 844 16298
spec 16533 112 16534
spec 16494 435 16535
spec 16452 17 16536
spec 16418 973 16537
spec 16384 1 16538
mp 16351 16539 2923
mp 16326 16540 2923
mp 1796 16541 2923
mp 15482 16542 15930
mp 8801 16543 2923
refl 15971
law 16545
subst 16325 15971 17 16544 16546
subst 16324 17 15971 16547 16165
subst 16173 17 15968 16321 16548
subst 15980 15981 8888 16170 16549
* 1 2812
* 5 2403
* 1 16552
* 435 583
* 112 16554
* 5 16555
* 1 16556
* 5 8916
* 1 16558
* 1 6492
* 127 435
* 5 16561
* 1 16562
* 127 16554
* 5 16564
* 1 16565
* 5 5377
* 1 16567
+ 16566 16568
+ 16563 16569
+ 16560 16570
+ 16559 16571
+ 16557 16572
+ 16553 16573
+ 16551 16574
= 1 15979
+ 16557 16559
+ 16553 16577
+ 16551 16578
+ 16571 16579
* 17 16554
* 5 16581
* 583 590
* 435 16583
* 17 16584
* 5 16585
+ 16586 8897
+ 16582 16587
+ 8894 16588
* 17 5377
* 5 16590
* 127 16583
* 17 16592
* 5 16593
* 127 590
* 17 16595
* 5 16596
+ 16594 16597
+ 16591 16598
+ 6795 16599
+ 16589 16600
= 16601 1
+ 16559 16570
+ 16557 16603
+ 16553 16604
+ 16551 16605
+ 16560 16606
+ 16597 16588
+ 16594 16608
+ 16591 16609
+ 6795 16610
+ 8894 16611
= 16612 1
+ 16560 16605
+ 16551 16614
+ 8894 16610
+ 6795 16616
+ 6795 1
= 16617 16618
= 16616 1
+ 16560 16604
+ 16553 16621
+ 8894 16609
+ 16591 16623
+ 16591 1
= 16624 16625
= 16623 1
+ 16560 16603
+ 16557 16628
+ 8894 16608
+ 16594 16630
+ 16594 1
= 16631 16632
+ 16597 1
+ 8894 16634
+ 8894 1
+ 16597 16636
= 16635 16637
+ 8917 8
+ 5 8919
= 16639 16640
all 16641
spec 34 16560 2923
spec 16642 16559 16643
spec 16638 16570 16644
refl 16629
law 16646
subst 16633 16628 16572 16645 16647
+ 8894 16632
+ 16594 16636
= 16649 16650
spec 16642 16557 16643
spec 16651 16603 16652
subst 16627 16629 16573 16648 16653
refl 16622
law 16655
subst 16626 16621 16573 16654 16656
+ 8894 16625
+ 16591 16636
= 16658 16659
spec 16642 16553 16643
spec 16660 16604 16661
subst 16620 16622 16574 16657 16662
refl 16615
law 16664
subst 16619 16614 16574 16663 16665
+ 8894 16618
+ 6795 16636
= 16667 16668
spec 16642 16551 16643
spec 16669 16605 16670
subst 16613 16615 16575 16666 16671
+ 16570 16579
+ 16560 16673
+ 16588 16600
+ 8894 16675
= 16676 16636
= 16675 1
+ 16559 16569
+ 16557 16679
+ 16553 16680
+ 16551 16681
+ 16563 16682
+ 16597 16587
+ 16594 16684
+ 16591 16685
+ 6795 16686
+ 16582 16687
= 16688 1
+ 16563 16681
+ 16551 16690
+ 16582 16686
+ 6795 16692
= 16693 16618
= 16692 1
+ 16563 16680
+ 16553 16696
+ 16582 16685
+ 16591 16698
= 16699 16625
= 16698 1
+ 16563 16679
+ 16557 16702
+ 16582 16684
+ 16594 16704
= 16705 16632
+ 16582 16634
+ 16582 1
+ 16597 16708
= 16707 16709
* 112 16583
* 17 16711
+ 16712 8
+ 16712 1
+ 5 16714
= 16713 16715
all 16716
spec 34 16563 2923
spec 16717 16559 16718
spec 16710 16569 16719
refl 16703
law 16721
subst 16706 16702 16603 16720 16722
+ 16582 16632
+ 16594 16708
= 16724 16725
spec 16717 16557 16718
spec 16726 16679 16727
subst 16701 16703 16604 16723 16728
refl 16697
law 16730
subst 16700 16696 16604 16729 16731
+ 16582 16625
+ 16591 16708
= 16733 16734
spec 16717 16553 16718
spec 16735 16680 16736
subst 16695 16697 16605 16732 16737
refl 16691
law 16739
subst 16694 16690 16605 16738 16740
+ 16582 16618
+ 6795 16708
= 16742 16743
spec 16717 16551 16718
spec 16744 16681 16745
subst 16689 16691 16606 16741 16746
+ 16569 16579
+ 16563 16748
+ 16587 16600
+ 16582 16750
= 16751 16708
= 16750 1
+ 16559 16568
+ 16557 16754
+ 16553 16755
+ 16551 16756
+ 16566 16757
+ 16597 8897
+ 16594 16759
+ 16591 16760
+ 6795 16761
+ 16586 16762
= 16763 1
+ 16566 16756
+ 16551 16765
+ 16586 16761
+ 6795 16767
= 16768 16618
= 16767 1
+ 16566 16755
+ 16553 16771
+ 16586 16760
+ 16591 16773
= 16774 16625
= 16773 1
+ 16566 16754
+ 16557 16777
+ 16586 16759
+ 16594 16779
= 16780 16632
+ 16586 16634
+ 16586 1
+ 16597 16783
= 16782 16784
* 590 761
* 583 16786
* 112 16787
* 17 16788
+ 16789 8
+ 16789 1
+ 5 16791
= 16790 16792
all 16793
spec 34 16566 2923
spec 16794 16559 16795
spec 16785 16568 16796
refl 16778
law 16798
subst 16781 16777 16679 16797 16799
+ 16586 16632
+ 16594 16783
= 16801 16802
spec 16794 16557 16795
spec 16803 16754 16804
subst 16776 16778 16680 16800 16805
refl 16772
law 16807
subst 16775 16771 16680 16806 16808
+ 16586 16625
+ 16591 16783
= 16810 16811
spec 16794 16553 16795
spec 16812 16755 16813
subst 16770 16772 16681 16809 16814
refl 16766
law 16816
subst 16769 16765 16681 16815 16817
+ 16586 16618
+ 6795 16783
= 16819 16820
spec 16794 16551 16795
spec 16821 16756 16822
subst 16764 16766 16682 16818 16823
+ 16568 16579
+ 16566 16825
+ 8897 16600
+ 16586 16827
= 16828 16783
= 16827 1
+ 16568 16578
+ 16551 16831
+ 8897 16599
+ 6795 16833
= 16834 16618
= 16833 1
+ 16568 16577
+ 16553 16837
+ 8897 16598
+ 16591 16839
= 16840 16625
= 16839 1
+ 16568 16559
+ 16557 16843
+ 8897 16597
+ 16594 16845
= 16846 16632
+ 8897 1
+ 1 8897
= 16848 16849
spec 15 16568 2923
spec 16850 16559 16851
refl 16844
law 16853
subst 16847 16843 16754 16852 16854
+ 8897 16632
+ 16594 16848
= 16856 16857
* 112 8904
* 17 16859
+ 16860 8
+ 16860 1
+ 5 16862
= 16861 16863
all 16864
spec 34 16568 2923
spec 16865 16557 16866
spec 16858 16559 16867
subst 16842 16844 16755 16855 16868
refl 16838
law 16870
subst 16841 16837 16755 16869 16871
+ 8897 16625
+ 16591 16848
= 16873 16874
spec 16865 16553 16866
spec 16875 16577 16876
subst 16836 16838 16756 16872 16877
refl 16832
law 16879
subst 16835 16831 16756 16878 16880
+ 8897 16618
+ 6795 16848
= 16882 16883
spec 16865 16551 16866
spec 16884 16578 16885
subst 16830 16832 16757 16881 16886
refl 16826
law 16888
subst 16829 16825 16757 16887 16889
+ 16587 1
+ 16586 16848
= 16891 16892
+ 16789 5
+ 16894 1
= 16895 16790
all 16896
spec 23 16566 2923
spec 16897 16568 16898
spec 16893 16579 16899
subst 16753 16826 16758 16890 16900
subst 16753 16758 16682 16824 16901
refl 16749
law 16903
subst 16752 16748 16682 16902 16904
+ 16588 1
+ 16582 16891
= 16906 16907
+ 16712 5
+ 16909 1
= 16910 16713
all 16911
spec 23 16563 2923
spec 16912 16569 16913
spec 16908 16579 16914
subst 16678 16749 16683 16905 16915
subst 16678 16683 16606 16747 16916
refl 16674
law 16918
subst 16677 16673 16606 16917 16919
+ 16589 1
+ 8894 16906
= 16921 16922
+ 8917 5
+ 16924 1
= 16925 16639
all 16926
spec 23 16560 2923
spec 16927 16570 16928
spec 16923 16579 16929
subst 16602 16674 16607 16920 16930
subst 16602 16607 16575 16672 16931
+ 16571 15972
+ 16589 15978
= 16934 16921
= 15978 1
+ 16551 16559
* 4892 16937
+ 6795 16597
* 7395 16939
= 16940 1
+ 16553 16557
+ 16937 16942
+ 16591 16594
+ 16939 16944
= 16945 1
+ 16559 16942
+ 16551 16947
+ 16597 16944
+ 6795 16949
= 16950 16618
= 16949 1
+ 16559 16557
+ 16553 16953
+ 16597 16594
+ 16591 16955
= 16956 16625
+ 1 16597
= 16634 16958
spec 15 16559 2923
spec 16959 16557 16960
refl 16954
law 16962
subst 16957 16953 16577 16961 16963
+ 16597 16625
+ 16591 16634
= 16965 16966
* 435 761
* 112 16968
* 17 16969
+ 16970 8
+ 16970 1
+ 5 16972
= 16971 16973
all 16974
spec 34 16559 2923
spec 16975 16553 16976
spec 16967 16557 16977
subst 16952 16954 16578 16964 16978
refl 16948
law 16980
subst 16951 16947 16578 16979 16981
+ 16939 1
+ 6795 16634
= 16983 16984
* 17 2403
+ 16986 5
+ 16987 1
+ 16986 8
= 16988 16989
all 16990
spec 23 16551 2923
spec 16991 16559 16992
spec 16985 16942 16993
subst 16946 16948 16579 16982 16994
* 51 16937
* 435 16937
+ 16996 16997
* 51 16939
* 583 16939
+ 16999 17000
= 17001 1
+ 16937 16997
+ 16939 17000
= 17004 16983
= 17000 1
* 435 16551
* 435 16559
+ 17007 17008
* 583 6795
* 583 16597
+ 17010 17011
= 17012 1
+ 16553 17008
+ 16591 17011
= 17015 16625
= 17011 1
* 435 16558
* 1 17018
* 583 16596
* 5 17020
= 17021 59
= 17020 1
* 435 8916
* 5 17024
* 583 16595
* 17 17026
= 17027 70
= 17026 1
* 2403 583
* 5377 1
* 127 7532
= 17031 17032
* 8972 1
* 435 59
= 17034 17035
all 17036
spec 86 112 2923
spec 17037 435 17038
spec 17033 583 17039
* 6840 583
* 583 127
* 17042 590
= 17043 5148
spec 8945 112 8946
refl 17041
law 17046
subst 17044 6840 2403 17045 17047
= 1 17043
* 17042 1
* 583 7481
= 17050 17051
spec 8958 112 8959
spec 17052 583 17053
subst 17049 17041 17024 17054 17047
subst 17029 17041 17030 17048 17055
subst 17029 17030 16555 17040 17056
refl 17025
law 17058
subst 17028 17024 16555 17057 17059
* 2339 8916
spec 8969 8916 8970
* 8972 8916
* 4959 16595
* 1 16595
= 17064 17065
refl 17063
law 17067
subst 17066 8972 2339 8977 17068
= 1 17064
spec 8984 8916 8985
subst 17070 17063 17018 17071 17068
subst 17023 17063 17061 17069 17072
subst 17023 17061 17025 17062 17073
subst 17023 17025 16556 17060 17074
refl 17019
law 17076
subst 17022 17018 16556 17075 17077
* 5673 16558
* 2306 1
* 5 7532
= 17080 17081
spec 85 435 7452
spec 17082 16558 17083
* 6496 16558
* 6867 16596
* 1 16596
= 17086 17087
spec 8945 1 8946
refl 17085
law 17090
subst 17088 6496 5673 17089 17091
= 1 17086
spec 8958 1 8959
spec 6870 16558 17094
subst 17093 17085 17008 17095 17091
subst 17017 17085 17079 17092 17096
subst 17017 17079 17019 17084 17097
subst 17017 17019 16557 17078 17098
refl 17014
law 17100
subst 17016 17008 16557 17099 17101
+ 1 17011
= 17012 17103
= 17010 1
* 435 2812
* 1 17106
* 583 6794
* 5 17108
= 17109 59
= 17108 1
* 5 6840
* 17 17042
= 17113 70
refl 17112
law 17115
subst 17114 6840 2403 17045 17116
* 2339 112
spec 8969 112 8970
* 8972 112
* 4959 127
= 17121 5666
refl 17120
law 17123
subst 17122 8972 2339 8977 17124
= 1 17121
spec 8984 112 8985
subst 17126 17120 17106 17127 17124
subst 17111 17120 17118 17125 17128
subst 17111 17118 17112 17119 17129
subst 17111 17112 16552 17117 17130
refl 17107
law 17132
subst 17110 17106 16552 17131 17133
* 5673 2812
spec 17082 2812 17083
* 6496 2812
* 6867 6794
* 1 6794
= 17138 17139
refl 17137
law 17141
subst 17140 6496 5673 17089 17142
= 1 17138
spec 6870 2812 17094
subst 17144 17137 17007 17145 17142
subst 17105 17137 17135 17143 17146
subst 17105 17135 17107 17136 17147
subst 17105 17107 16553 17134 17148
refl 17009
law 17150
subst 17104 17007 16553 17149 17151
subst 17013 17014 16942 17102 17152
* 583 16618
+ 17010 7532
= 17154 17155
spec 9119 16551 9120
spec 17156 16559 17157
subst 17006 17009 16942 17153 17158
refl 17003
law 17160
subst 17005 16997 16942 17159 17161
+ 1 17000
= 17001 17163
= 16999 1
* 51 16551
* 51 16559
+ 17166 17167
* 51 6795
* 51 16597
+ 17169 17170
= 17171 1
+ 16551 17167
+ 6795 17170
= 17174 16618
spec 56 16559 2923
refl 17173
law 17177
subst 17175 17167 16559 17176 17178
+ 1 17170
= 17171 17180
spec 56 16551 2923
refl 17168
law 17183
subst 17181 17166 16551 17182 17184
subst 17172 17173 16937 17179 17185
* 51 16618
+ 17169 55
= 17187 17188
* 51 8
+ 233 55
= 17190 17191
all 17192
spec 74 51 2923
spec 17193 16551 17194
spec 17189 16559 17195
subst 17165 17168 16937 17186 17196
refl 16998
law 17198
subst 17164 16996 16937 17197 17199
subst 17002 17003 16943 17162 17200
spec 16150 16937 16151
subst 16941 16998 16943 17201 17202
subst 16941 16943 16579 16995 17203
* 4892 15971
* 7395 15977
= 17206 16148
= 15977 1
* 1 2306
+ 64 17209
* 17210 112
* 9157 127
= 17212 1
* 64 112
* 17209 112
+ 17214 17215
* 8923 127
+ 6798 17217
= 17218 1
+ 16551 17215
+ 6795 17217
= 17221 16618
= 17217 1
* 2306 112
* 1 17224
* 8922 127
* 5 17226
= 17227 59
= 17226 1
* 5 8941
* 590 127
* 17 17231
= 17232 70
spec 5149 112 5150
refl 17230
law 17235
subst 17233 8941 8916 17234 17236
spec 10907 112 10908
subst 17229 17230 16558 17237 17238
refl 17225
law 17240
subst 17228 17224 16558 17239 17241
* 8923 1
* 5 10905
= 17243 17244
spec 85 2306 7452
spec 17245 112 17246
subst 17223 17225 16559 17242 17247
refl 17220
law 17249
subst 17222 17215 16559 17248 17250
+ 1 17217
= 17218 17252
* 3878 1
* 5 70
= 17254 17255
spec 85 5 7452
spec 17256 112 17257
refl 17216
law 17259
subst 17253 17214 16551 17258 17260
subst 17219 17220 16937 17251 17261
* 9157 1
+ 17254 17243
= 17263 17264
+ 3888 5
* 17266 1
+ 6799 59
= 17267 17268
all 17269
spec 80 64 2923
spec 17270 17209 17271
spec 17265 112 17272
subst 17213 17216 16937 17262 17273
= 15977 5666
= 8889 1
+ 5 2306
* 17277 1
= 9229 1
+ 59 17080
= 9234 1
+ 64 17080
= 9238 3879
= 9233 1
* 5 5693
= 9242 1
* 64 583
spec 17256 583 17257
= 9247 5148
= 70 7429
spec 66 5 2923
spec 17290 1 17291
refl 2482
law 17293
subst 17289 59 64 17292 17294
= 1 9247
spec 6805 1 6806
spec 84 583 17297
subst 17296 2482 17285 17298 17294
subst 17286 2482 17287 17295 17299
subst 17286 17287 17209 17288 17300
= 9258 70
refl 17081
law 17303
subst 17302 7532 5693 7537 17304
spec 10907 1 10908
subst 17284 17081 17285 17305 17306
subst 17284 17285 17209 17301 17307
refl 17282
law 17309
subst 17283 17080 17209 17308 17310
+ 1 9233
= 9234 17312
refl 17280
law 17314
subst 17313 59 64 17292 17315
subst 17281 17282 17210 17311 17316
* 9228 1
+ 70 10905
= 17318 17319
spec 8624 2306 8625
spec 17320 1 17321
subst 17279 17280 17210 17317 17322
= 8889 64
= 8888 1
* 7395 5
= 9284 1
+ 233 6867
= 9287 1
+ 5 6867
= 9290 25
refl 17330
law 17332
subst 17331 6867 2306 10914 17333
+ 1 8997
= 9287 17335
spec 56 5 2923
refl 17328
law 17338
subst 17336 233 5 17337 17339
subst 17329 17330 17277 17334 17340
spec 7593 5 7600
subst 17327 17328 17277 17341 17342
= 8888 7429
refl 973
law 17345
subst 17344 844 7395 7417 17346
subst 17325 17326 17277 17343 17347
refl 15970
law 17349
subst 17324 973 17277 17348 17350
subst 17276 17278 17210 17323 17351
subst 17275 15970 17210 17352 16546
subst 17208 17211 16937 17274 17353
refl 17205
law 17355
subst 17207 15971 16937 17354 17356
* 1 15977
= 15978 17358
refl 15972
law 17360
subst 17359 634 4892 4916 17361
subst 16936 17205 16938 17357 17362
subst 16936 16938 16579 17204 17363
refl 16933
law 17365
subst 16935 15972 16579 17364 17366
+ 1 15978
= 15979 17368
= 15976 1
+ 16560 16563
* 7395 17371
+ 8894 16582
* 7491 17373
= 17374 1
+ 17371 16569
+ 17373 1
+ 8894 16708
= 17377 17378
spec 16927 16563 16928
spec 17379 16569 17380
* 51 17371
* 583 17371
+ 17382 17383
* 51 17373
* 590 17373
+ 17385 17386
= 17387 1
+ 17371 17383
+ 17373 17386
= 17390 17377
= 17386 1
+ 16568 16566
spec 16850 16566 16851
* 583 16560
* 583 16563
+ 17395 17396
* 590 8894
* 590 16582
+ 17398 17399
= 17400 1
+ 16568 17396
+ 8897 17399
= 17403 16848
= 17399 1
* 583 16562
* 1 17406
* 590 16581
* 5 17408
= 17409 59
= 17408 1
* 583 16561
* 5 17412
* 590 16554
* 17 17414
= 17415 70
= 17414 1
* 583 435
* 127 17418
* 590 583
* 435 17420
= 17421 6496
spec 5149 435 5150
refl 17419
law 17424
subst 17422 17418 16554 17423 17425
* 5377 435
* 8895 1
* 435 5147
= 17428 17429
spec 6871 583 6872
spec 17430 435 17431
* 17042 435
* 9179 583
= 17434 5693
spec 5149 127 5150
refl 17433
law 17437
subst 17435 17042 5377 17436 17438
= 1 17434
* 9179 1
* 590 6496
= 17441 17442
spec 10894 127 10895
spec 17443 435 17444
subst 17440 17433 17412 17445 17438
subst 17417 17433 17427 17439 17446
subst 17417 17427 17419 17432 17447
subst 17417 17419 16564 17426 17448
refl 17413
law 17450
subst 17416 17412 16564 17449 17451
* 2306 16561
spec 10907 16561 10908
* 6867 16561
* 8997 16554
* 1 16554
= 17456 17457
refl 17455
law 17459
subst 17458 6867 2306 10914 17460
= 1 17456
spec 10921 16561 10922
subst 17462 17455 17406 17463 17460
subst 17411 17455 17453 17461 17464
subst 17411 17453 17413 17454 17465
subst 17411 17413 16565 17452 17466
refl 17407
law 17468
subst 17410 17406 16565 17467 17469
* 5693 16562
* 2370 1
* 5 5147
= 17472 17473
spec 85 583 7452
spec 17474 16562 17475
* 7532 16562
* 7534 16581
* 1 16581
= 17478 17479
refl 17477
law 17481
subst 17480 7532 5693 7537 17482
= 1 17478
spec 10894 1 10895
spec 8957 16562 17485
subst 17484 17477 17396 17486 17482
subst 17405 17477 17471 17483 17487
subst 17405 17471 17407 17476 17488
subst 17405 17407 16566 17470 17489
refl 17402
law 17491
subst 17404 17396 16566 17490 17492
+ 1 17399
= 17400 17494
= 17398 1
* 583 6492
* 1 17497
* 590 6497
* 5 17499
= 17500 59
= 17499 1
* 5 17042
= 9180 70
refl 17503
law 17505
subst 17504 17042 5377 17436 17506
* 2306 127
spec 10907 127 10908
* 6867 127
* 8997 435
= 17511 5673
refl 17510
law 17513
subst 17512 6867 2306 10914 17514
= 1 17511
spec 10921 127 10922
subst 17516 17510 17497 17517 17514
subst 17502 17510 17508 17515 17518
subst 17502 17508 17503 17509 17519
subst 17502 17503 16567 17507 17520
refl 17498
law 17522
subst 17501 17497 16567 17521 17523
* 5693 6492
spec 17474 6492 17475
* 7532 6492
* 7534 6497
* 1 6497
= 17528 17529
refl 17527
law 17531
subst 17530 7532 5693 7537 17532
= 1 17528
spec 8957 6492 17485
subst 17534 17527 17395 17535 17532
subst 17496 17527 17525 17533 17536
subst 17496 17525 17498 17526 17537
subst 17496 17498 16568 17524 17538
refl 17397
law 17540
subst 17495 17395 16568 17539 17541
subst 17401 17402 17393 17493 17542
* 590 16636
+ 17398 5147
= 17544 17545
* 761 8
+ 4966 9002
= 17547 17548
all 17549
spec 74 583 2923
spec 17550 16560 17551
spec 17546 16563 17552
subst 17392 17397 17393 17543 17553
subst 17392 17393 16569 17394 17554
refl 17389
law 17556
subst 17391 17383 16569 17555 17557
+ 1 17386
= 17387 17559
= 17385 1
* 51 16560
* 51 16563
+ 17562 17563
* 51 8894
* 51 16582
+ 17565 17566
= 17567 1
+ 16560 17563
+ 8894 17566
= 17570 16636
spec 56 16563 2923
refl 17569
law 17573
subst 17571 17563 16563 17572 17574
+ 1 17566
= 17567 17576
spec 56 16560 2923
refl 17564
law 17579
subst 17577 17562 16560 17578 17580
subst 17568 17569 17371 17575 17581
* 51 16636
+ 17565 55
= 17583 17584
spec 17193 16560 17194
spec 17585 16563 17586
subst 17561 17564 17371 17582 17587
refl 17384
law 17589
subst 17560 17382 17371 17588 17590
subst 17388 17389 17376 17558 17591
spec 7593 17371 7600
subst 17375 17384 17376 17592 17593
subst 17375 17376 16571 17381 17594
* 7395 15968
* 7491 15975
= 17597 7591
= 15975 1
* 1 2339
+ 64 17600
* 17601 127
+ 3878 10694
* 17603 435
= 17604 1
* 64 127
* 17600 127
+ 17606 17607
* 10694 435
+ 9162 17609
= 17610 1
+ 16560 17607
+ 8894 17609
= 17613 16636
= 17609 1
* 2339 127
* 1 17616
* 5145 435
* 5 17618
= 17619 59
= 17618 1
* 5 6494
* 17 17418
= 17623 70
spec 8945 127 8946
refl 17622
law 17626
subst 17624 6494 16561 17625 17627
spec 8969 127 8970
subst 17621 17622 16562 17628 17629
refl 17617
law 17631
subst 17620 17616 16562 17630 17632
* 10694 1
* 5 7523
= 17634 17635
spec 85 2339 7452
spec 17636 127 17637
subst 17615 17617 16563 17633 17638
refl 17612
law 17640
subst 17614 17607 16563 17639 17641
+ 1 17609
= 17610 17643
spec 17256 127 17257
refl 17608
law 17646
subst 17644 17606 16560 17645 17647
subst 17611 17612 17371 17642 17648
* 17603 1
+ 17254 17634
= 17650 17651
spec 17270 17600 17271
spec 17652 127 17653
subst 17605 17608 17371 17649 17654
= 15975 5673
= 15974 1
+ 1 5673
* 5 17658
* 17 17277
= 17660 1
* 5 5673
+ 59 17662
* 17 2306
+ 69 17664
= 17665 1
+ 64 17662
+ 3878 17664
= 17668 3879
= 17664 1
* 64 435
spec 17256 435 17257
= 8879 5693
refl 1539
law 17674
subst 17673 59 64 17292 17675
= 1 8879
spec 84 435 17297
subst 17677 1539 17662 17678 17675
subst 17670 1539 17671 17676 17679
subst 17670 17671 17600 17672 17680
refl 17667
law 17682
subst 17669 17662 17600 17681 17683
+ 1 17664
= 17665 17685
refl 17663
law 17687
subst 17686 59 64 17292 17688
subst 17666 17667 17601 17684 17689
spec 8609 1 8610
spec 72 5673 17691
subst 17661 17663 17601 17690 17692
= 15974 70
= 973 1
* 4892 1
= 17326 1
+ 55 6496
= 17328 1
+ 1 6496
= 17330 8
refl 17700
law 17702
subst 17701 6496 5673 17089 17703
+ 1 6867
= 17328 17705
spec 56 1 2923
refl 17698
law 17708
subst 17706 55 1 17707 17709
subst 17699 17700 17658 17704 17710
spec 16150 1 16151
subst 17697 17698 17658 17711 17712
= 973 64
refl 15429
law 17715
subst 17714 634 4892 4916 17716
subst 17695 17696 17658 17713 17717
refl 15967
law 17719
subst 17694 15429 17658 17718 17720
subst 17657 17659 17601 17693 17721
subst 17656 15967 17601 17722 16320
subst 17599 17602 17371 17655 17723
refl 17596
law 17725
subst 17598 15968 17371 17724 17726
* 1 15975
= 15976 17728
refl 15969
law 17730
subst 17729 844 7395 7417 17731
subst 17370 17596 17372 17727 17732
subst 17370 17372 16571 17595 17733
refl 15973
law 17735
subst 17369 15969 16571 17734 17736
subst 15980 16933 16580 17367 17737
subst 15980 16580 16575 16932 17738
subst 16576 15973 16575 17739 17736
* 5 16554
* 1 17741
+ 17742 17209
+ 17600 17743
+ 64 17744
+ 112 127
* 17745 17746
* 17 16583
* 5 17748
+ 17749 8923
+ 10694 17750
+ 3878 17751
+ 127 435
* 17752 17753
= 17754 1
+ 16551 16560
+ 17756 16605
+ 6795 8894
+ 17758 16610
= 17759 1
+ 17758 1
= 17761 16668
spec 16991 16560 16992
spec 17762 16605 17763
subst 17760 16615 16575 16666 17764
* 64 17746
* 17744 17746
+ 17766 17767
* 3878 17753
* 17751 17753
+ 17769 17770
= 17771 1
+ 17756 17767
+ 17758 17770
= 17774 17761
= 17770 1
+ 16553 16563
+ 17777 16680
+ 16591 16582
+ 17779 16685
= 17780 1
+ 17779 1
= 17782 16734
* 112 8895
* 17 17784
+ 17785 5
+ 17786 1
+ 17785 8
= 17787 17788
all 17789
spec 23 16553 2923
spec 17790 16563 17791
spec 17783 16680 17792
subst 17781 16697 16605 16732 17793
* 17600 17746
* 17743 17746
+ 17795 17796
* 10694 17753
* 17750 17753
+ 17798 17799
= 17800 1
+ 17777 17796
+ 17779 17799
= 17803 17782
= 17799 1
+ 16557 16566
+ 17806 16754
+ 16594 16586
+ 17808 16759
= 17809 1
+ 17808 1
= 17811 16802
* 435 16786
* 112 17813
* 17 17814
+ 17815 5
+ 17816 1
+ 17815 8
= 17817 17818
all 17819
spec 23 16557 2923
spec 17820 16566 17821
spec 17812 16754 17822
subst 17810 16778 16680 16800 17823
* 17742 17746
* 17209 17746
+ 17825 17826
* 17749 17753
* 8923 17753
+ 17828 17829
= 17830 1
+ 17806 17826
+ 17808 17829
= 17833 17811
= 17829 1
* 17209 127
+ 17215 17836
+ 17217 9163
= 17838 1
+ 16559 17836
+ 16597 9163
= 17841 16634
= 9163 1
* 1 17508
= 9174 59
= 9173 1
subst 17846 17503 16567 17507 17509
refl 17844
law 17848
subst 17845 17508 16567 17847 17849
spec 17245 127 17246
subst 17843 17844 16568 17850 17851
refl 17840
law 17853
subst 17842 17836 16568 17852 17854
+ 1 9163
= 17838 17856
refl 17837
law 17858
subst 17857 17215 16559 17248 17859
subst 17839 17840 16754 17855 17860
* 8923 128
+ 17217 17243
= 17862 17863
* 8925 8
* 8925 5
+ 17866 9197
= 17865 17867
all 17868
spec 74 17209 2923
spec 17869 112 17870
spec 17864 127 17871
subst 17835 17837 16754 17861 17872
refl 17832
law 17874
subst 17834 17826 16754 17873 17875
+ 1 17829
= 17830 17877
= 17828 1
* 17742 112
* 17742 127
+ 17880 17881
* 17749 127
* 17749 435
+ 17883 17884
= 17885 1
+ 16557 17881
+ 16594 17884
= 17888 16632
= 17884 1
* 17741 127
* 1 17891
* 17748 435
* 5 17893
= 17894 59
= 17893 1
* 16554 127
* 5 17897
* 16583 435
* 17 17899
= 17900 70
= 17899 1
* 435 5377
* 583 8895
= 17904 1
* 16561 583
* 16554 1
* 435 7532
= 17907 17908
spec 6871 435 6872
spec 17909 583 17910
* 6494 583
* 17418 590
= 17913 5148
refl 17912
law 17915
subst 17914 6494 16561 17625 17916
= 1 17913
* 17418 1
* 583 6496
= 17919 17920
spec 8958 127 8959
spec 17921 583 17922
subst 17918 17912 17903 17923 17916
subst 17905 17912 17906 17917 17924
subst 17905 17906 16564 17911 17925
* 435 17042
* 583 9179
= 17928 7532
refl 17927
law 17930
subst 17929 17042 5377 17436 17931
* 16583 1
* 583 5147
= 17933 17934
spec 8958 583 8959
spec 17935 127 17936
subst 17902 17927 17903 17932 17937
subst 17902 17903 16564 17926 17938
refl 17898
law 17940
subst 17901 17897 16564 17939 17941
* 17748 1
* 17 17933
= 17943 17944
spec 6805 16554 6806
spec 17945 127 17946
subst 17896 17898 16565 17942 17947
refl 17892
law 17949
subst 17895 17891 16565 17948 17950
* 17749 1
* 5 17943
= 17952 17953
spec 85 17741 7452
spec 17954 127 17955
subst 17890 17892 16566 17951 17956
refl 17887
law 17958
subst 17889 17881 16566 17957 17959
+ 1 17884
= 17885 17961
= 17883 1
* 17741 112
* 1 17964
* 17748 127
* 5 17966
= 17967 59
= 17966 1
* 16554 112
* 5 17970
* 16583 127
* 17 17972
= 17973 70
= 17972 1
* 435 8941
* 583 17231
= 17977 7532
refl 17976
law 17979
subst 17978 8941 8916 17234 17980
spec 17935 112 17936
subst 17975 17976 17024 17981 17982
subst 17975 17024 16555 17057 17983
refl 17971
law 17985
subst 17974 17970 16555 17984 17986
spec 17945 112 17946
subst 17969 17971 16556 17987 17988
refl 17965
law 17990
subst 17968 17964 16556 17989 17991
spec 17954 112 17955
subst 17963 17965 16557 17992 17993
refl 17882
law 17995
subst 17962 17880 16557 17994 17996
subst 17886 17887 17806 17960 17997
* 17749 128
+ 17883 17952
= 17999 18000
* 112 16786
* 17 18002
* 18003 8
* 18003 5
* 18003 1
+ 18005 18006
= 18004 18007
all 18008
spec 74 17742 2923
spec 18009 112 18010
spec 18001 127 18011
subst 17879 17882 17806 17998 18012
refl 17827
law 18014
subst 17878 17825 17806 18013 18015
subst 17831 17832 17807 17876 18016
* 17750 1
+ 17952 17243
= 18018 18019
+ 18003 5
* 18021 1
+ 18006 59
= 18022 18023
all 18024
spec 80 17742 2923
spec 18025 17209 18026
spec 18020 17746 18027
subst 17805 17827 17807 18017 18028
subst 17805 17807 16680 17824 18029
refl 17802
law 18031
subst 17804 17796 16680 18030 18032
+ 1 17799
= 17800 18034
= 17798 1
* 17600 112
+ 18037 17607
* 10694 127
+ 18039 17609
= 18040 1
+ 16553 17607
+ 16591 17609
= 18043 16625
refl 18042
law 18045
subst 18044 17607 16563 17639 18046
= 18040 17643
= 18039 1
* 1 17118
* 5145 127
* 5 18051
= 18052 59
= 18051 1
subst 18054 17112 16552 17117 17119
refl 18050
law 18056
subst 18053 17118 16552 18055 18057
spec 17636 112 17637
subst 18049 18050 16553 18058 18059
refl 18038
law 18061
subst 18048 18037 16553 18060 18062
subst 18041 18042 17777 18047 18063
* 10694 128
+ 18039 17634
= 18065 18066
* 10701 8
* 10701 5
* 10701 1
+ 18069 18070
= 18068 18071
all 18072
spec 74 17600 2923
spec 18073 112 18074
spec 18067 127 18075
subst 18036 18038 17777 18064 18076
refl 17797
law 18078
subst 18035 17795 17777 18077 18079
subst 17801 17802 17778 18033 18080
* 17751 1
+ 17634 18018
= 18082 18083
+ 10701 5
* 18085 1
+ 18070 59
= 18086 18087
all 18088
spec 80 17600 2923
spec 18089 17743 18090
spec 18084 17746 18091
subst 17776 17797 17778 18081 18092
subst 17776 17778 16605 17794 18093
refl 17773
law 18095
subst 17775 17767 16605 18094 18096
+ 1 17770
= 17771 18098
= 17769 1
+ 17214 17606
+ 6798 9162
= 18102 1
+ 16551 17606
+ 6795 9162
= 18105 16618
refl 18104
law 18107
subst 18106 17606 16560 17645 18108
+ 1 9162
= 18102 18110
refl 18101
law 18112
subst 18111 17214 16551 17258 18113
subst 18103 18104 17756 18109 18114
* 3878 128
+ 6798 17254
= 18116 18117
* 3888 8
* 3888 5
+ 18120 6799
= 18119 18121
all 18122
spec 74 64 2923
spec 18123 112 18124
spec 18118 127 18125
subst 18100 18101 17756 18115 18126
refl 17768
law 18128
subst 18099 17766 17756 18127 18129
subst 17772 17773 17757 18097 18130
* 17752 1
+ 17254 18082
= 18132 18133
spec 17270 17744 17271
spec 18134 17746 18135
subst 17755 17768 17757 18131 18136
subst 17755 17757 16575 17765 18137
* 17745 892
* 17752 1686
= 18140 18132
= 2162 10170
spec 15 127 2923
spec 18142 112 18143
refl 18139
law 18145
subst 18141 892 17746 18144 18146
* 1 1686
= 15965 18148
= 15964 1
* 17277 17658
* 9228 17277
= 18152 1
+ 17601 17743
+ 17603 1
+ 10694 1
+ 3878 18156
= 18155 18157
+ 17266 1
+ 3888 8
= 18159 18160
all 18161
spec 23 64 2923
spec 18162 17600 18163
spec 18158 17743 18164
* 2306 17658
+ 17659 18166
* 8922 17277
+ 17660 18168
= 18169 1
+ 17601 18166
+ 17603 18168
= 18172 18155
= 18168 1
+ 17209 17742
+ 8923 1
+ 1 8923
= 18176 18177
spec 15 17209 2923
spec 18178 17742 18179
* 2306 5673
+ 17080 18181
* 8922 2306
+ 9233 18183
= 18184 1
+ 17209 18181
+ 8923 18183
= 18187 18176
= 18183 1
* 5 17457
* 5 16583
* 17 18191
= 18192 1
* 64 16554
spec 17256 16554 17257
* 59 16554
* 69 16583
* 1 16583
= 18197 18198
refl 18196
law 18200
subst 18199 59 64 17292 18201
= 1 18197
spec 84 16554 17297
subst 18203 18196 18190 18204 18201
subst 18193 18196 18194 18202 18205
subst 18193 18194 17742 18195 18206
* 583 5673
* 5 18208
* 590 2306
* 17 18210
= 18211 70
= 18210 1
* 1 17418
* 5 17420
= 18215 59
refl 18214
law 18217
subst 18216 17418 16554 17423 18218
* 5693 435
spec 17474 435 17475
* 7532 435
* 7534 583
= 18223 5693
refl 18222
law 18225
subst 18224 7532 5693 7537 18226
= 1 18223
spec 8957 435 17485
subst 18228 18222 18208 18229 18226
subst 18213 18222 18220 18227 18230
subst 18213 18220 18214 18221 18231
subst 18213 18214 17457 18219 18232
refl 18209
law 18234
subst 18212 18208 17457 18233 18235
spec 10907 5673 10908
subst 18189 18209 18190 18236 18237
subst 18189 18190 17742 18207 18238
refl 18186
law 18240
subst 18188 18181 17742 18239 18241
+ 1 18183
= 18184 18243
refl 18182
law 18245
subst 18244 17080 17209 17308 18246
subst 18185 18186 18175 18242 18247
* 8922 8
+ 9233 10905
= 18249 18250
* 5570 8
* 5570 5
+ 18253 9188
= 18252 18254
all 18255
spec 74 2306 2923
spec 18256 1 18257
spec 18251 5673 18258
subst 18174 18182 18175 18248 18259
subst 18174 18175 17743 18180 18260
refl 18171
law 18262
subst 18173 18166 17743 18261 18263
+ 1 18168
= 18169 18265
refl 18167
law 18267
subst 18266 17659 17601 17693 18268
subst 18170 18171 18154 18264 18269
spec 17320 17658 17321
subst 18153 18167 18154 18270 18271
subst 18153 18154 17745 18165 18272
* 17277 15429
* 9228 973
= 18275 17318
refl 18274
law 18277
subst 18276 15429 17658 17718 18278
* 1 973
= 15964 18280
refl 15430
law 18282
subst 18281 973 17277 17348 18283
subst 18150 18274 18151 18279 18284
subst 18150 18151 17745 18273 18285
refl 15431
law 18287
subst 18149 15430 17745 18286 18288
subst 15966 18139 17747 18147 18289
subst 15966 17747 16575 18138 18290
subst 15966 16575 15973 17740 18291
subst 15966 15973 8888 16550 18292
mp 15432 15963 18293
mp 15428 2923 18294
intro 18295
gen 18296
mp 8803 8804 18297
intro 18298
dne 18299
mp 15396 2923 18300
intro 18301
gen 18302
mp 8803 8804 18303
intro 18304
dne 18305
mp 15363 2923 18306
intro 18307
gen 18308
mp 8803 8804 18309
intro 18310
dne 18311
intro 18312
intro 18313
intro 18314
gen 18315
gen 18316
gen 18317
gen 18318
gen 18319
mp 1724 15338 18320
intro 18321
mp 1211 2923 2923
intro 18323
intro 18324
mp 1213 2923 18325
intro 18326
dne 18327
spec 1106 112 2923
mp 1034 18329 2923
intro 18330
mp 1108 18328 18331
= 14984 112
= 14985 127
* 6479 590
= 18335 435
* 6494 761
= 18337 583
* 17418 794
= 18339 1
= 1 590
= 3076 1122
imp 18342 89
all 18343
imp 18344 89
+ 1127 794
= 17 18346
imp 18347 89
all 18348
imp 18349 89
imp 18350 89
imp 18345 18351
imp 18352 89
imp 18353 89
imp 1118 18354
imp 18355 89
imp 18356 89
imp 247 18357
imp 18358 89
imp 18359 89
all 18360
imp 18361 89
imp 18362 89
all 18363
imp 18364 89
= 3218 2862
imp 18366 89
all 18367
imp 18368 89
+ 2867 894
= 17 18370
imp 18371 89
all 18372
imp 18373 89
imp 18374 89
imp 18369 18375
imp 18376 89
imp 18377 89
imp 2859 18378
imp 18379 89
imp 18380 89
imp 247 18381
imp 18382 89
imp 18383 89
all 18384
imp 18385 89
imp 18386 89
all 18387
imp 18388 89
= 736 2862
imp 18390 89
all 18391
imp 18392 89
+ 2867 112
= 17 18394
imp 18395 89
all 18396
imp 18397 89
imp 18398 89
imp 18393 18399
imp 18400 89
imp 18401 89
imp 2859 18402
imp 18403 89
imp 18404 89
imp 247 18405
imp 18406 89
imp 18407 89
all 18408
imp 18409 89
imp 18410 89
all 18411
imp 18412 89
imp 18413 12061
imp 18389 18414
= 736 3099
imp 18416 89
all 18417
imp 18418 89
+ 3104 112
= 17 18420
imp 18421 89
all 18422
imp 18423 89
imp 18424 89
imp 18419 18425
imp 18426 89
imp 18427 89
imp 3096 18428
imp 18429 89
imp 18430 89
imp 247 18431
imp 18432 89
imp 18433 89
all 18434
imp 18435 89
imp 18436 89
all 18437
imp 18438 89
imp 18439 104
imp 4212 18440
all 18441
spec 1441 894 2923
spec 18442 583 18443
spec 18415 17 18444
mp 18365 18445 2923
mp 1147 18446 2923
refl 583
law 18448
subst 18341 583 17 18447 18449
* 5673 794
= 18451 112
= 1 583
= 2841 1159
imp 18454 89
all 18455
imp 18456 89
+ 1164 761
= 17 18458
imp 18459 89
all 18460
imp 18461 89
imp 18462 89
imp 18457 18463
imp 18464 89
imp 18465 89
imp 1155 18466
imp 18467 89
imp 18468 89
imp 247 18469
imp 18470 89
imp 18471 89
all 18472
imp 18473 89
imp 18474 89
all 18475
imp 18476 89
= 736 1122
imp 18478 89
all 18479
imp 18480 89
+ 1127 112
= 17 18482
imp 18483 89
all 18484
imp 18485 89
imp 18486 89
imp 18481 18487
imp 18488 89
imp 18489 89
imp 1118 18490
imp 18491 89
imp 18492 89
imp 247 18493
imp 18494 89
imp 18495 89
all 18496
imp 18497 89
imp 18498 89
all 18499
imp 18500 89
imp 18501 6481
imp 18365 18502
imp 18413 104
imp 3148 18504
all 18505
spec 1441 794 2923
spec 18506 435 18507
spec 18503 5 18508
mp 18477 18509 2923
mp 1184 18510 2923
refl 435
law 18512
subst 18453 435 5 18511 18513
* 70 794
= 18515 112
= 1097 1513
imp 18517 89
all 18518
imp 18519 89
+ 1518 590
= 17 18521
imp 18522 89
all 18523
imp 18524 89
imp 18525 89
imp 18520 18526
imp 18527 89
imp 18528 89
imp 1510 18529
imp 18530 89
imp 18531 89
imp 247 18532
imp 18533 89
imp 18534 89
all 18535
imp 18536 89
imp 18537 89
all 18538
imp 18539 89
= 2841 1478
imp 18541 89
all 18542
imp 18543 89
+ 1483 761
= 17 18545
imp 18546 89
all 18547
imp 18548 89
imp 18549 89
imp 18544 18550
imp 18551 89
imp 18552 89
imp 1475 18553
imp 18554 89
imp 18555 89
imp 247 18556
imp 18557 89
imp 18558 89
all 18559
imp 18560 89
imp 18561 89
all 18562
imp 18563 89
imp 10282 3919
imp 18564 18565
imp 10226 104
imp 1184 18567
all 18568
spec 1441 590 2923
spec 18569 127 18570
spec 18566 1 18571
mp 18540 18572 2923
= 633 7797
imp 18574 89
all 18575
imp 18576 89
+ 7802 127
= 17 18578
imp 18579 89
all 18580
imp 18581 89
imp 18582 89
imp 18577 18583
imp 18584 89
imp 18585 89
imp 7796 18586
imp 18587 89
imp 18588 89
imp 247 18589
imp 18590 89
imp 18591 89
all 18592
imp 18593 89
imp 18594 89
all 18595
imp 18596 89
+ 794 590
= 1109 18598
= 7993 9126
= 127 761
imp 18600 18601
= 10170 13
= 435 5
imp 18603 18604
all 18605
spec 46 112 2923
spec 18606 590 18607
spec 18602 794 18608
+ 894 127
= 18610 1
+ 894 761
= 1 18612
refl 18598
law 18614
subst 18613 18598 894 2923 18615
subst 18611 894 18598 18616 2923
mp 18599 18609 18617
subst 18597 112 590 18618 2923
mp 7835 18573 18619
subst 7930 127 1 18620 7956
subst 18516 1 127 18621 2923
subst 18452 5 435 18514 18622
subst 18340 17 583 18450 18623
intro 18624
mp 1186 2923 2923
intro 18626
intro 18627
mp 1188 2923 18628
intro 18629
dne 18630
mp 1186 18625 18631
intro 18632
mp 999 2923 2923
intro 18634
intro 18635
mp 1188 2923 18636
intro 18637
dne 18638
mp 999 18633 18639
intro 18640
mp 1189 2923 2923
intro 18642
intro 18643
mp 1191 2923 18644
intro 18645
dne 18646
mp 1189 18641 18647
intro 18648
mp 1184 2923 2923
intro 18650
intro 18651
mp 1191 2923 18652
intro 18653
dne 18654
mp 1184 18649 18655
intro 18656
mp 1192 2923 2923
intro 18658
intro 18659
mp 1194 2923 18660
intro 18661
dne 18662
mp 1192 18657 18663
intro 18664
mp 1147 2923 2923
intro 18666
intro 18667
mp 1194 2923 18668
intro 18669
dne 18670
mp 1147 18665 18671
intro 18672
mp 1195 2923 2923
intro 18674
intro 18675
mp 1197 2923 18676
intro 18677
dne 18678
mp 1195 18673 18679
intro 18680
mp 1110 2923 2923
intro 18682
intro 18683
mp 1197 2923 18684
intro 18685
dne 18686
mp 1110 18681 18687
intro 18688
mp 1198 18689 2923
mp 18338 2923 18690
intro 18691
gen 18692
mp 1200 2923 18693
intro 18694
dne 18695
mp 18336 2923 18696
intro 18697
gen 18698
mp 1203 2923 18699
intro 18700
dne 18701
mp 18334 2923 18702
intro 18703
gen 18704
mp 1206 2923 18705
intro 18706
dne 18707
mp 18333 2923 18708
intro 18709
gen 18710
mp 1209 18332 18711
intro 18712
dne 18713
intro 18714
intro 18715
intro 18716
intro 18717
intro 18718
gen 18719
gen 18720
gen 18721
gen 18722
gen 18723
gen 18724
gen 18725
mp 1454 18322 18726
intro 18727
imp 15261 5624
imp 18729 89
imp 18730 89
imp 247 18731
imp 18732 89
imp 18733 89
all 18734
imp 18735 89
imp 18736 89
all 18737
imp 18738 89
imp 15272 104
imp 18739 18740
all 18741
all 18742
imp 1441 18743
all 18744
imp 1341 104
imp 1282 18746
all 18747
all 18748
ind 1441
spec 1343 5 2923
mp 1282 18751 2923
subst 3688 51 1 15253 18752
intro 18753
intro 18754
gen 18755
gen 18756
mp 18749 18750 18757
= 17 374
imp 18759 89
imp 999 18760
imp 18761 89
imp 18762 89
all 18763
imp 5407 286
all 18765
all 18766
imp 18767 5451
imp 18768 89
imp 18769 89
imp 247 18770
imp 18771 89
imp 18772 89
all 18773
imp 18774 89
imp 18775 89
all 18776
imp 18777 89
= 5 642
imp 18779 89
imp 6368 18780
imp 18781 89
imp 18782 89
all 18783
imp 18784 89
imp 18778 18785
spec 1412 17 2923
spec 18786 5 18787
mp 18739 18788 2923
= 17 642
imp 18790 89
imp 6368 18791
imp 18792 89
imp 18793 89
all 18794
imp 18767 5427
imp 18796 89
imp 18797 89
imp 247 18798
imp 18799 89
imp 18800 89
all 18801
imp 18802 89
imp 18803 89
all 18804
imp 18805 89
imp 3522 5491
imp 18807 89
imp 18808 89
imp 247 18809
imp 18810 89
imp 18811 89
all 18812
imp 18813 89
imp 18814 89
all 18815
imp 18816 89
= 5 15429
imp 18818 89
imp 8801 18819
imp 18820 89
imp 18821 89
all 18822
imp 18823 89
imp 18817 18824
spec 1412 112 2923
spec 18825 5 18826
mp 18806 18827 2923
= 5846 1
mp 18790 2923 2923
intro 18830
intro 18831
mp 18792 2923 18832
intro 18833
dne 18834
subst 5748 17 642 18835 5756
= 5846 15429
imp 8801 3688
imp 930 18838
imp 9664 104
imp 1820 18840
all 18841
spec 18842 5 2923
spec 18839 1 18843
= 112 639
imp 18845 89
imp 965 18846
mp 965 2923 2923
intro 18848
intro 18849
mp 18847 2923 18850
intro 18851
dne 18852
mp 965 18844 18853
mp 6368 2923 2923
intro 18855
intro 18856
mp 18792 2923 18857
intro 18858
dne 18859
mp 6368 18854 18860
refl 639
law 18862
subst 18837 5 1 18861 18863
subst 18829 642 17 18836 18864
mp 18845 2923 2923
intro 18866
intro 18867
mp 18847 2923 18868
intro 18869
dne 18870
subst 5144 639 17 18865 18871
mp 5746 2923 18872
intro 18873
gen 18874
mp 18795 18828 18875
intro 18876
dne 18877
mp 37 2923 18878
intro 18879
gen 18880
mp 18764 18789 18881
intro 18882
dne 18883
intro 18884
intro 18885
gen 18886
gen 18887
intro 18888
gen 18889
mp 18745 18758 18890
mp 1442 18728 18891
intro 18892
imp 18764 89
= 112 642
imp 18895 89
imp 6368 18896
imp 18897 89
imp 18898 89
all 18899
imp 18900 89
= 127 15429
imp 18902 89
imp 8801 18903
imp 18904 89
imp 18905 89
all 18906
imp 18907 89
spec 18906 1 2923
= 583 278
imp 18910 89
all 18911
imp 18912 89
imp 18913 89
imp 276 18914
imp 18915 89
imp 5898 18916
imp 969 18917
all 18918
all 18919
imp 18920 5922
imp 18921 89
imp 18922 89
imp 5891 18923
imp 18924 89
imp 18925 89
all 18926
imp 18927 89
spec 6366 17 2923
= 269 5948
imp 18930 89
all 18931
imp 18932 89
+ 5953 267
= 435 18934
imp 18935 89
all 18936
imp 18937 89
imp 18938 89
imp 18933 18939
imp 18940 89
imp 818 18941
imp 1372 18942
all 18943
all 18944
imp 18945 5861
imp 18946 89
imp 18947 89
imp 5946 18948
imp 18949 89
spec 18926 5 2923
+ 7797 1
= 18952 5992
imp 18953 89
all 18954
imp 18955 89
+ 5997 2471
= 583 18957
imp 18958 89
all 18959
imp 18960 89
imp 18961 89
imp 18956 18962
imp 18963 89
imp 5989 18964
imp 5976 18965
= 269 6009
imp 18967 89
all 18968
imp 18969 89
+ 6014 267
= 590 18971
imp 18972 89
all 18973
imp 18974 89
imp 18975 89
imp 18970 18976
imp 18977 89
imp 599 18978
imp 3519 18979
all 18980
spec 18981 5 2923
spec 18966 1 18982
mp 2781 18983 6062
mp 818 18984 2923
intro 18985
intro 18986
gen 18987
gen 18988
mp 18945 2923 18989
mp 5860 18990 2923
intro 18991
mp 18947 5972 18992
intro 18993
mp 18950 18951 18994
intro 18995
mp 18928 18929 18996
intro 18997
mp 6368 2923 18998
+ 1377 1
= 19000 6080
imp 19001 89
all 19002
imp 19003 89
+ 6085 1376
= 112 19005
imp 19006 89
all 19007
imp 19008 89
imp 19009 89
imp 19004 19010
imp 19011 89
spec 6134 642 6203
mp 6105 19013 2923
+ 974 1
= 19015 6107
imp 19016 89
all 19017
imp 19018 89
+ 6112 973
= 127 19020
imp 19021 89
all 19022
imp 19023 89
imp 19024 89
imp 19019 19025
imp 19026 89
imp 6228 19027
imp 6213 19028
imp 2781 18942
all 19030
spec 19031 127 2923
spec 19029 1 19032
mp 6209 19033 6247
mp 5860 19034 2923
mp 19012 19014 19035
mp 18895 18999 19036
intro 19037
mp 18898 18909 19038
intro 19039
mp 18908 2923 19040
intro 19041
gen 19042
mp 5862 5876 19043
intro 19044
dne 19045
intro 19046
mp 1358 2923 6264
intro 19048
dne 19049
mp 1356 19047 19050
intro 19051
mp 851 2923 2923
intro 19053
intro 19054
mp 1358 2923 19055
intro 19056
dne 19057
mp 851 19052 19058
intro 19059
mp 1359 2923 2923
intro 19061
intro 19062
mp 1361 2923 19063
intro 19064
dne 19065
mp 1359 19060 19066
intro 19067
mp 1361 2923 6288
intro 19069
dne 19070
mp 247 19068 19071
intro 19072
mp 1362 19073 2923
mp 18901 2923 19074
intro 19075
gen 19076
mp 1364 2923 19077
intro 19078
dne 19079
mp 18894 2923 19080
intro 19081
gen 19082
mp 1367 2923 19083
intro 19084
dne 19085
intro 19086
gen 19087
gen 19088
mp 1413 18893 19089
intro 19090
mp 1331 2923 12574
intro 19092
dne 19093
mp 1329 12571 19094
intro 19095
mp 289 2923 2923
intro 19097
intro 19098
mp 1331 2923 19099
intro 19100
dne 19101
mp 289 19096 19102
intro 19103
mp 1332 2923 2923
intro 19105
intro 19106
mp 1334 2923 19107
intro 19108
dne 19109
mp 1332 19104 19110
intro 19111
mp 1334 2923 6288
intro 19113
dne 19114
mp 247 19112 19115
intro 19116
mp 1335 19117 2923
mp 12502 2923 19118
intro 19119
gen 19120
mp 1337 2923 19121
intro 19122
dne 19123
mp 12501 2923 19124
intro 19125
gen 19126
mp 1340 2923 19127
intro 19128
dne 19129
intro 19130
gen 19131
mp 1344 19091 19132
intro 19133
imp 204 89
spec 630 1 2923
spec 629 5 19136
mp 19135 19137 2923
mp 186 2923 19138
intro 19139
dne 19140
intro 19141
gen 19142
gen 19143
mp 1317 19134 19144
intro 19145
* 55 51
= 19147 1
+ 0 5
= 19149 5
+ 0 17
= 19151 17
= 19147 5
imp 12474 1231
imp 1070 1291
imp 19155 89
imp 19156 89
imp 12647 19157
imp 19158 89
imp 19159 89
all 19160
imp 19161 89
imp 19162 89
all 19163
imp 19164 89
imp 19165 89
all 19166
imp 19167 89
imp 19168 89
all 19169
imp 19170 89
imp 12646 19171
imp 19172 89
imp 19154 19173
imp 19174 89
imp 19153 19175
imp 1402 19176
imp 301 19177
imp 1437 19178
imp 19152 19179
= 1233 112
imp 2261 1231
imp 1796 1291
imp 19183 89
imp 19184 89
imp 2267 19185
imp 19186 89
imp 19187 89
all 19188
imp 19189 89
imp 19190 89
all 19191
imp 19192 89
imp 19193 89
all 19194
imp 19195 89
imp 19196 89
all 19197
imp 19198 89
imp 2266 19199
imp 19200 89
imp 19182 19201
imp 19202 89
imp 1284 19203
imp 999 19204
imp 1282 19205
imp 13312 19206
imp 19181 19207
all 19208
+ 0 127
= 19210 127
imp 3630 1231
imp 1503 1291
imp 19213 89
imp 19214 89
imp 3636 19215
imp 19216 89
imp 19217 89
all 19218
imp 19219 89
imp 19220 89
all 19221
imp 19222 89
imp 19223 89
all 19224
imp 19225 89
imp 19226 89
all 19227
imp 19228 89
imp 3635 19229
imp 19230 89
imp 19212 19231
imp 19232 89
imp 1284 19233
imp 6368 19234
imp 1282 19235
imp 1258 19236
imp 19211 19237
all 19238
all 19239
imp 3717 1231
imp 2192 1291
imp 19242 89
imp 19243 89
imp 3723 19244
imp 19245 89
imp 19246 89
all 19247
imp 19248 89
imp 19249 89
all 19250
imp 19251 89
imp 19252 89
all 19253
imp 19254 89
imp 19255 89
all 19256
imp 19257 89
imp 3722 19258
imp 19259 89
imp 19241 19260
imp 19261 89
imp 1284 19262
imp 999 19263
imp 1282 19264
imp 930 19265
imp 12620 19266
all 19267
all 19268
all 19269
imp 12691 1102
imp 1282 1190
imp 19272 89
imp 19273 89
imp 1147 19274
imp 19275 89
imp 19276 89
imp 12697 19277
imp 19278 89
imp 19279 89
all 19280
imp 19281 89
imp 19282 89
all 19283
imp 19284 89
imp 19285 89
all 19286
imp 19287 89
imp 19288 89
all 19289
imp 19290 89
imp 12696 19291
imp 19292 89
imp 19271 19293
imp 19294 89
imp 1096 19295
imp 999 19296
imp 1282 19297
imp 1070 19298
imp 12647 19299
all 19300
all 19301
all 19302
all 19303
spec 14931 0 14932
spec 19304 51 19305
spec 19270 5 19306
spec 19240 1 19307
spec 19209 51 19308
spec 19180 1 19309
spec 3 5 2923
mp 19150 19310 19311
mp 843 19312 2923
mp 301 19313 2923
mp 843 19314 2923
* 233 51
= 19316 1
= 19316 52
refl 19147
law 19319
subst 19318 55 1 17707 19320
subst 19317 52 1 7499 19321
mp 19148 19315 19322
mp 12641 2923 19323
intro 19324
gen 19325
mp 887 13232 19326
intro 19327
dne 19328
gen 19329
mp 1313 19146 19330
intro 19331
spec 181 583 2923
= 2841 5
imp 19334 89
all 19335
imp 19336 89
imp 3911 19337
imp 2981 19338
imp 108 7367
imp 6450 19340
all 19341
spec 125 844 2923
spec 19342 435 19343
spec 19339 583 19344
mp 1101 19345 2923
mp 1108 19346 18331
mp 14860 19333 19347
intro 19348
dne 19349
intro 19350
mp 1103 2923 19351
+ 761 583
= 19353 794
imp 9664 2950
imp 19355 89
imp 19356 89
imp 2216 19357
imp 19358 89
imp 19359 89
imp 2192 19360
imp 19361 89
imp 19362 89
imp 19354 19363
imp 19364 89
imp 19365 89
all 19366
imp 19367 89
imp 19368 89
all 19369
imp 19370 89
imp 19371 89
all 19372
imp 19373 89
spec 1208 112 2923
+ 590 435
= 19376 761
= 1097 1478
imp 19378 89
all 19379
imp 19380 89
+ 1483 590
= 17 19382
imp 19383 89
all 19384
imp 19385 89
imp 19386 89
imp 19381 19387
imp 19388 89
imp 19389 89
imp 1475 19390
imp 19391 89
imp 19392 89
imp 247 19393
imp 19394 89
imp 19395 89
all 19396
imp 19397 89
imp 19398 89
all 19399
imp 19400 89
imp 16210 89
imp 8801 19402
imp 19403 89
imp 19404 89
imp 1538 19405
imp 19406 89
imp 19407 89
imp 19401 19408
imp 19409 89
imp 19410 89
imp 19377 19411
imp 19412 89
imp 19413 89
all 19414
imp 19415 89
imp 19416 89
all 19417
imp 19418 89
spec 19372 17 2923
imp 16202 89
imp 6368 19421
imp 19422 89
imp 19423 89
imp 1070 19424
imp 19425 89
imp 19426 89
imp 6571 19427
imp 19428 89
imp 19429 89
imp 6892 19430
imp 19431 89
imp 19432 89
all 19433
imp 19434 89
spec 19417 5 2923
spec 19433 1 2923
mp 1034 2923 2923
mp 1070 2923 2923
mp 1096 18634 2923
intro 19440
mp 1617 13201 19441
intro 19442
mp 1734 19439 19443
intro 19444
mp 1737 19438 19445
intro 19446
mp 1740 19437 19447
intro 19448
mp 19435 19436 19449
intro 19450
mp 19419 19420 19451
intro 19452
mp 19374 19375 19453
intro 19454
intro 19455
mp 1211 19352 19456
intro 19457
intro 19458
intro 19459
intro 19460
intro 19461
intro 19462
gen 19463
gen 19464
gen 19465
gen 19466
gen 19467
gen 19468
gen 19469
mp 1226 19332 19470
intro 19471
mp 891 2923 11312
imp 108 6043
imp 1731 19474
spec 6056 1 6057
spec 19475 5 19476
mp 186 19477 2923
mp 204 19478 2923
mp 12465 12466 19479
intro 19480
dne 19481
intro 19482
mp 1026 19473 19483
intro 19484
intro 19485
gen 19486
gen 19487
mp 1032 19472 19488
intro 19489
imp 1368 89
all 19491
imp 19492 89
imp 888 19493
all 19494
imp 1341 89
all 19496
imp 19497 89
ind 888
spec 19496 51 2923
mp 301 19500 2923
intro 19501
mp 19498 19499 19502
imp 15272 89
all 19504
imp 19505 89
spec 19504 58 2923
s 8149
+ 19508 1
= 19509 2786
imp 19510 89
all 19511
imp 19512 89
+ 2791 8149
= 17 19514
imp 19515 89
all 19516
imp 19517 89
imp 19518 89
imp 19513 19519
imp 19520 89
imp 19521 89
imp 15261 19522
imp 19523 89
imp 19524 89
imp 247 19525
imp 19526 89
imp 19527 89
all 19528
imp 19529 89
imp 19530 89
all 19531
imp 19532 89
imp 1402 19533
spec 884 5 2923
spec 19534 1 19535
mp 843 19536 2923
mp 882 19507 19537
intro 19538
mp 19506 2923 19539
intro 19540
gen 19541
mp 887 2923 19542
intro 19543
dne 19544
intro 19545
gen 19546
mp 19495 19503 19547
mp 889 19490 19548
intro 19549
* 634 127
s 19551
+ 19552 1
= 19553 2786
imp 19554 89
all 19555
imp 19556 89
+ 2791 19551
= 17 19558
imp 19559 89
all 19560
imp 19561 89
imp 19562 89
imp 19557 19563
imp 19564 89
imp 19565 89
imp 15261 19566
imp 19567 89
imp 19568 89
imp 247 19569
imp 19570 89
imp 19571 89
all 19572
imp 19573 89
imp 19574 89
all 19575
imp 19576 89
* 844 435
s 19578
+ 19579 1
= 19580 5413
imp 19581 89
all 19582
imp 19583 89
+ 5418 19578
= 17 19585
imp 19586 89
all 19587
imp 19588 89
imp 19589 89
imp 19584 19590
imp 19591 89
imp 19592 89
imp 18767 19593
imp 19594 89
imp 19595 89
imp 247 19596
imp 19597 89
imp 19598 89
all 19599
imp 19600 89
imp 19601 89
all 19602
imp 19603 89
imp 19592 11475
imp 19605 89
imp 19606 89
all 19607
imp 19608 89
imp 19609 89
all 19610
* 369 17
spec 11495 19612 11520
* 938 583
s 19614
+ 19615 1
= 19616 3525
imp 19617 89
all 19618
imp 19619 89
+ 3530 19614
= 17 19621
imp 19622 89
all 19623
imp 19624 89
imp 19625 89
imp 19620 19626
imp 19627 89
imp 19628 89
imp 3522 19629
imp 19630 89
imp 19631 89
imp 247 19632
imp 19633 89
imp 19634 89
all 19635
imp 19636 89
imp 19637 89
all 19638
imp 19639 89
* 903 590
s 19641
+ 19642 1
= 19643 5164
imp 19644 89
all 19645
imp 19646 89
+ 5169 19641
= 17 19648
imp 19649 89
all 19650
imp 19651 89
imp 19652 89
imp 19647 19653
imp 19654 89
imp 19655 89
imp 14057 19656
imp 19657 89
imp 19658 89
imp 247 19659
imp 19660 89
imp 19661 89
all 19662
imp 19663 89
imp 19664 89
all 19665
imp 19666 89
= 435 278
imp 19668 89
all 19669
imp 19670 89
imp 19671 89
imp 276 19672
imp 19673 89
imp 5869 19674
imp 3519 19675
all 19676
all 19677
= 112 19621
imp 19679 89
all 19680
imp 19681 89
imp 19682 89
imp 19620 19683
imp 19684 89
imp 19685 89
imp 19678 19686
imp 19687 89
imp 19688 89
imp 11580 19689
imp 19690 89
imp 19691 89
all 19692
imp 19693 89
spec 19665 5 2923
spec 19692 1 2923
= 269 11670
imp 19697 89
all 19698
imp 19699 89
+ 11675 267
= 583 19701
imp 19702 89
all 19703
imp 19704 89
imp 19705 89
imp 19700 19706
imp 19707 89
spec 11725 58 11729
mp 11688 19709 11738
= 18952 11695
imp 19711 89
all 19712
imp 19713 89
+ 11700 2471
= 590 19715
imp 19716 89
all 19717
imp 19718 89
imp 19719 89
imp 19714 19720
imp 19721 89
imp 11758 19722
imp 11743 19723
= 269 11774
imp 19725 89
all 19726
imp 19727 89
+ 11779 267
= 761 19729
imp 19730 89
all 19731
imp 19732 89
imp 19733 89
imp 19728 19734
imp 19735 89
imp 770 19736
imp 898 19737
all 19738
spec 19739 5 2923
spec 19724 1 19740
mp 969 19741 2923
mp 11470 19742 11952
mp 19708 19710 19743
intro 19744
mp 969 19745 11970
mp 285 2923 19746
intro 19747
* 6 17
s 19749
+ 19750 1
= 19751 11979
imp 19752 89
all 19753
imp 19754 89
+ 11984 19749
= 435 19756
imp 19757 89
all 19758
imp 19759 89
imp 19760 89
imp 19755 19761
imp 19762 89
+ 1045 1
= 19764 11995
imp 19765 89
all 19766
imp 19767 89
+ 12000 1044
= 435 19769
imp 19770 89
all 19771
imp 19772 89
imp 19773 89
imp 19768 19774
imp 19775 89
subst 19776 583 1 12192 2923
subst 19763 590 5 11993 19777
mp 285 2923 19778
intro 19779
mp 11668 19748 19780
intro 19781
dne 19782
intro 19783
intro 19784
gen 19785
gen 19786
mp 18767 2923 19787
mp 19592 19788 2923
intro 19789
mp 19595 11666 19790
intro 19791
mp 19598 19696 19792
intro 19793
mp 19694 19695 19794
intro 19795
intro 19796
mp 19605 2923 12216
intro 19798
dne 19799
mp 11474 19797 19800
intro 19801
mp 19592 2923 2923
intro 19803
intro 19804
mp 19605 2923 19805
intro 19806
dne 19807
mp 19592 19802 19808
intro 19809
mp 19606 19810 2923
mp 19667 2923 19811
intro 19812
gen 19813
mp 19608 2923 19814
intro 19815
dne 19816
mp 19640 2923 19817
intro 19818
gen 19819
mp 19611 19613 19820
intro 19821
dne 19822
intro 19823
mp 833 2923 12246
intro 19825
dne 19826
mp 750 19824 19827
intro 19828
mp 831 2923 2923
intro 19830
intro 19831
mp 833 2923 19832
intro 19833
dne 19834
mp 831 19829 19835
intro 19836
mp 834 2923 2923
intro 19838
intro 19839
mp 836 2923 19840
intro 19841
dne 19842
mp 834 19837 19843
intro 19844
mp 836 2923 6288
intro 19846
dne 19847
mp 247 19845 19848
intro 19849
mp 837 19850 2923
mp 19604 2923 19851
intro 19852
gen 19853
mp 839 2923 19854
intro 19855
dne 19856
mp 19577 2923 19857
intro 19858
gen 19859
mp 842 2923 19860
intro 19861
dne 19862
intro 19863
gen 19864
gen 19865
mp 885 19550 19866
intro 19867
* 369 590
s 19869
= 7 19870
imp 19871 89
all 19872
imp 19873 89
* 1 19870
+ 19875 5
= 761 19876
imp 19877 89
all 19878
imp 19879 89
imp 19880 89
imp 19874 19881
imp 19882 89
imp 19883 89
all 19884
imp 803 89
all 19886
imp 19887 89
= 894 259
imp 19889 89
all 19890
imp 19891 89
imp 19892 89
imp 257 19893
imp 19894 89
imp 19895 89
all 19896
imp 19897 89
all 19898
spec 406 583 2923
spec 19899 435 19900
spec 19888 5 19901
= 169 19870
imp 19903 89
all 19904
imp 19905 89
+ 19875 17
= 761 19907
imp 19908 89
all 19909
imp 19910 89
imp 19911 89
imp 19906 19912
imp 19913 89
* 632 761
s 19915
= 7 19916
imp 19917 89
all 19918
imp 19919 89
* 1 19916
+ 19921 5
= 794 19922
imp 19923 89
all 19924
imp 19925 89
imp 19926 89
imp 19920 19927
imp 19928 89
* 632 583
s 19930
= 169 19931
imp 19932 89
all 19933
imp 19934 89
* 1 19931
+ 19936 17
= 590 19937
imp 19938 89
all 19939
imp 19940 89
imp 19941 89
imp 19935 19942
imp 19943 89
= 7 19931
imp 19945 89
all 19946
imp 19947 89
+ 19936 5
= 590 19949
imp 19950 89
all 19951
imp 19952 89
imp 19953 89
imp 19948 19954
imp 19955 89
imp 19956 104
imp 19944 19957
* 634 590
s 19959
= 169 19960
imp 19961 89
all 19962
imp 19963 89
* 1 19960
+ 19965 17
= 761 19966
imp 19967 89
all 19968
imp 19969 89
imp 19970 89
imp 19964 19971
imp 19972 89
= 7 19960
imp 19974 89
all 19975
imp 19976 89
+ 19965 5
= 761 19978
imp 19979 89
all 19980
imp 19981 89
imp 19982 89
imp 19977 19983
imp 19984 89
imp 19985 104
imp 19973 19986
all 19987
* 369 761
s 19989
= 169 19990
imp 19991 89
all 19992
imp 19993 89
* 1 19990
+ 19995 17
= 794 19996
imp 19997 89
all 19998
imp 19999 89
imp 20000 89
imp 19994 20001
imp 20002 89
= 7 19990
imp 20004 89
all 20005
imp 20006 89
+ 19995 5
= 794 20008
imp 20009 89
all 20010
imp 20011 89
imp 20012 89
imp 20007 20013
imp 20014 89
imp 20015 104
imp 20003 20016
all 20017
all 20018
= 894 533
imp 20020 89
all 20021
imp 20022 89
imp 20023 89
imp 531 20024
imp 20025 89
= 894 688
imp 20027 89
all 20028
imp 20029 89
imp 20030 89
imp 687 20031
imp 20032 89
imp 20033 104
imp 20026 20034
all 20035
all 20036
all 20037
spec 701 435 2923
spec 20038 127 20039
spec 20019 17 20040
spec 19988 1 20041
spec 19958 5 20042
imp 19929 19956
imp 1577 20044
imp 754 11820
all 20046
spec 20047 17 2923
spec 20045 1 20048
mp 1911 20049 2923
mp 19883 20050 2923
mp 5989 20043 20051
mp 6176 20052 2923
subst 19929 1 5 20053 2923
mp 19914 2923 20054
intro 20055
gen 20056
mp 19885 19902 20057
intro 20058
dne 20059
intro 20060
intro 20061
intro 20062
gen 20063
gen 20064
gen 20065
gen 20066
gen 20067
gen 20068
gen 20069
mp 828 19868 20070
intro 20071
imp 434 354
imp 315 20073
all 20074
+ 435 17
+ 20076 1
= 20077 5
imp 20078 89
all 20079
imp 20080 89
imp 20081 89
imp 20075 20082
imp 20083 89
imp 20084 89
imp 315 20085
imp 20086 89
imp 20087 89
all 20088
+ 1771 1
= 20090 5
imp 20091 89
all 20092
imp 20093 89
imp 20094 89
imp 357 20095
imp 20096 89
imp 20097 89
imp 315 20098
imp 20099 89
imp 20100 89
all 20101
imp 20102 89
spec 367 113 2923
spec 20103 5 20104
imp 803 266
imp 1372 20106
all 20107
all 20108
imp 20109 89
imp 1425 20110
imp 20111 89
imp 20112 89
all 20113
imp 20114 89
imp 20115 89
all 20116
imp 20117 89
imp 770 721
imp 754 20119
all 20120
all 20121
imp 20122 89
all 20123
imp 8785 354
imp 315 20125
all 20126
imp 803 721
imp 1372 20128
all 20129
all 20130
imp 20131 89
all 20132
imp 20133 89
imp 3901 20134
imp 20127 20135
imp 315 20136
imp 11819 721
imp 582 20138
all 20139
all 20140
imp 20141 89
all 20142
imp 20143 89
imp 3911 20144
imp 357 20145
imp 315 20146
all 20147
= 1035 592
imp 20149 89
all 20150
imp 20151 89
imp 20152 89
imp 589 20153
imp 20154 89
imp 20155 721
imp 582 20156
all 20157
all 20158
imp 20159 89
all 20160
imp 20161 89
imp 6039 20162
imp 357 20163
imp 315 20164
all 20165
all 20166
spec 734 127 2923
spec 20167 112 20168
spec 20148 17 20169
spec 20137 1 20170
mp 315 20171 2923
mp 20075 20172 2923
= 2162 20076
imp 20174 89
all 20175
imp 20176 89
= 1104 1771
imp 20178 89
all 20179
imp 20180 89
imp 20094 3901
imp 20181 20182
spec 3914 7560 3915
spec 20183 1 20184
= 7560 7560
spec 20175 5 2923
refl 7560
law 20188
mp 20186 20187 20189
intro 20190
mp 20177 20185 20191
mp 20081 20192 2923
mp 2939 20173 20193
imp 11819 266
imp 969 20195
all 20196
all 20197
imp 20198 89
imp 13300 20199
imp 20200 89
imp 20201 89
all 20202
imp 20203 89
imp 20204 89
all 20205
imp 20206 89
= 633 19508
imp 20208 89
all 20209
imp 20210 89
* 1 19508
+ 20212 127
= 5 20213
imp 20214 89
all 20215
imp 20216 89
imp 20217 89
imp 20211 20218
imp 20219 89
= 127 11463
imp 20221 89
all 20222
imp 20223 89
imp 20224 89
imp 11461 20225
imp 20226 89
= 112 11463
imp 20228 89
all 20229
imp 20230 89
imp 20231 89
imp 11461 20232
imp 20233 89
imp 20227 20234
imp 1372 20235
all 20236
all 20237
imp 20238 89
imp 20220 20239
imp 20240 89
imp 20241 89
all 20242
imp 8785 487
imp 315 20244
all 20245
imp 7946 568
imp 315 20247
all 20248
s 8806
= 169 20250
imp 20251 89
all 20252
imp 20253 89
* 1 20250
+ 20255 17
= 5 20256
imp 20257 89
all 20258
imp 20259 89
imp 20260 89
imp 20254 20261
imp 20262 89
= 435 592
imp 20264 89
all 20265
imp 20266 89
imp 20267 89
imp 589 20268
imp 20269 89
imp 20270 606
imp 969 20271
all 20272
all 20273
imp 20274 89
imp 20263 20275
imp 20276 89
imp 20277 89
all 20278
imp 20279 89
imp 350 20280
imp 20249 20281
imp 564 20282
imp 350 439
imp 315 20284
all 20285
= 5 6169
imp 20287 89
all 20288
imp 20289 89
imp 20290 89
imp 6168 20291
imp 20292 89
= 583 763
imp 20294 89
all 20295
imp 20296 89
imp 20297 89
imp 760 20298
imp 20299 89
= 112 763
imp 20301 89
all 20302
imp 20303 89
imp 20304 89
imp 760 20305
imp 20306 89
imp 20300 20307
imp 582 20308
all 20309
all 20310
imp 20311 89
imp 20293 20312
imp 20313 89
imp 20314 89
all 20315
imp 20316 89
imp 434 20317
imp 20286 20318
imp 430 20319
all 20320
spec 622 1 2923
spec 621 5 20322
spec 20321 112 20323
spec 20283 17 20324
mp 311 20325 2923
mp 20246 20326 2923
= 20090 17
imp 20328 89
all 20329
imp 20330 89
= 113 1771
imp 20332 89
all 20333
imp 20334 89
= 128 8408
imp 20336 89
all 20337
imp 20338 89
+ 8408 1
= 20340 5
imp 20341 89
all 20342
imp 20343 89
imp 20344 706
imp 20339 20345
spec 2942 20076 2943
spec 20346 5 20347
+ 17 435
= 20349 20076
spec 20333 435 2923
spec 8637 435 8638
mp 20350 20351 20352
intro 20353
mp 20335 20348 20354
mp 20331 20355 2923
mp 117 20327 20356
= 2156 940
imp 20358 89
all 20359
imp 20360 89
+ 945 583
= 17 20362
imp 20363 89
all 20364
imp 20365 89
imp 20366 89
imp 20361 20367
imp 20368 89
imp 11842 266
imp 934 20370
all 20371
all 20372
imp 20373 89
imp 20369 20374
imp 20375 89
imp 20376 89
all 20377
imp 20378 89
imp 20379 89
all 20380
imp 20381 89
spec 20380 1 2923
imp 803 20234
imp 1372 20384
all 20385
all 20386
imp 20387 89
imp 20220 20388
imp 20389 89
spec 20202 17 2923
mp 20220 2923 2923
= 435 11751
imp 20393 89
all 20394
imp 20395 89
imp 20396 89
imp 11749 20397
imp 20398 89
= 127 11751
imp 20400 89
all 20401
imp 20402 89
imp 20403 89
imp 11749 20404
imp 20405 89
imp 20399 20406
imp 6035 20407
= 435 763
imp 20409 89
all 20410
imp 20411 89
imp 20412 89
imp 760 20413
imp 20414 89
imp 20300 20415
imp 934 20416
all 20417
spec 20418 5 2923
spec 20408 1 20419
mp 1372 20420 2923
* 369 794
s 20422
= 7 20423
imp 20424 89
all 20425
imp 20426 89
* 1 20423
+ 20428 5
= 894 20429
imp 20430 89
all 20431
imp 20432 89
imp 20433 89
imp 20427 20434
imp 20435 89
imp 20436 20399
imp 6035 20437
imp 11842 20300
imp 934 20439
all 20440
spec 20441 5 2923
spec 20438 1 20442
mp 1372 20443 2923
mp 803 20444 2923
mp 20227 20421 20445
intro 20446
intro 20447
gen 20448
gen 20449
mp 20387 20392 20450
intro 20451
mp 20390 20391 20452
intro 20453
mp 20204 20383 20454
intro 20455
intro 20456
mp 20238 2923 2923
intro 20458
intro 20459
mp 20240 2923 20460
intro 20461
dne 20462
mp 20238 20457 20463
intro 20464
intro 20392
intro 20466
mp 20240 2923 20467
intro 20468
dne 20469
mp 20220 20465 20470
intro 20471
mp 20241 20472 2923
mp 20382 2923 20473
intro 20474
gen 20475
mp 20243 20357 20476
intro 20477
dne 20478
mp 20207 2923 20479
intro 20480
gen 20481
mp 20124 20194 20482
intro 20483
dne 20484
intro 20485
mp 20081 2923 2923
intro 20487
intro 20488
mp 20083 2923 20489
intro 20490
dne 20491
mp 20081 20486 20492
intro 20493
mp 20075 2923 2923
intro 20495
intro 20496
mp 20083 2923 20497
intro 20498
dne 20499
mp 20075 20494 20500
intro 20501
mp 20084 2923 2923
intro 20503
intro 20504
mp 20086 2923 20505
intro 20506
dne 20507
mp 20084 20502 20508
intro 20509
mp 315 2923 2923
intro 20511
intro 20512
mp 20086 2923 20513
intro 20514
dne 20515
mp 315 20510 20516
intro 20517
mp 20087 20518 2923
mp 20118 2923 20519
intro 20520
gen 20521
mp 20089 20105 20522
intro 20523
dne 20524
gen 20525
gen 20526
gen 20527
gen 20528
mp 787 20072 20529
intro 20530
= 169 127
imp 20532 89
all 20533
imp 20534 89
imp 770 20234
imp 20535 20536
all 20537
all 20538
imp 20539 89
all 20540
imp 20541 89
imp 350 20542
all 20543
spec 20543 5 2923
spec 92 5 2923
mp 14714 20545 20546
intro 20547
= 169 632
imp 20549 89
all 20550
imp 20551 89
imp 20552 20536
all 20553
all 20554
imp 20555 89
all 20556
imp 20557 89
imp 494 20558
imp 20543 20559
all 20560
imp 251 722
all 20562
all 20563
imp 20564 89
all 20565
imp 20566 89
imp 12470 20567
ind 20543
= 0 259
imp 20570 89
all 20571
imp 20572 89
imp 20573 89
imp 257 20574
imp 20575 89
imp 11470 20576
imp 251 20577
all 20578
all 20579
spec 20565 0 2923
mp 20580 20581 12488
intro 20582
intro 20583
mp 20568 20569 20584
mp 350 2923 2923
= 169 634
imp 20587 89
all 20588
imp 20589 89
imp 803 606
imp 20590 20591
all 20592
all 20593
imp 20594 89
all 20595
imp 20596 89
imp 11758 89
all 20598
imp 770 89
all 20600
imp 20601 89
= 794 259
imp 20603 89
all 20604
imp 20605 89
imp 20606 89
imp 257 20607
imp 20608 89
imp 20609 89
all 20610
imp 20611 89
all 20612
spec 406 435 2923
spec 20613 127 20614
spec 20602 5 20615
imp 11819 20307
imp 848 20617
all 20618
all 20619
imp 20620 89
all 20621
imp 20622 89
* 632 435
s 20624
= 169 20625
imp 20626 89
all 20627
imp 20628 89
* 1 20625
+ 20630 17
= 5 20631
imp 20632 89
all 20633
imp 20634 89
imp 20635 89
imp 20629 20636
imp 20637 89
imp 20415 20307
imp 754 20639
all 20640
all 20641
imp 20642 89
imp 20638 20643
imp 20644 89
imp 20645 89
all 20646
= 302 435
imp 20648 89
all 20649
imp 20650 89
= 59 583
imp 20652 89
all 20653
imp 20654 89
imp 8785 20655
imp 315 20656
all 20657
* 634 583
s 20659
= 169 20660
imp 20661 89
all 20662
imp 20663 89
* 1 20660
+ 20665 17
= 5 20666
imp 20667 89
all 20668
imp 20669 89
imp 20670 89
imp 20664 20671
imp 20672 89
= 583 796
imp 20674 89
all 20675
imp 20676 89
imp 20677 89
imp 793 20678
imp 20679 89
= 112 796
imp 20681 89
all 20682
imp 20683 89
imp 20684 89
imp 793 20685
imp 20686 89
imp 20680 20687
imp 1372 20688
all 20689
all 20690
imp 20691 89
imp 20673 20692
imp 20693 89
imp 20694 89
all 20695
imp 20696 89
imp 8785 20697
imp 20658 20698
imp 20651 20699
= 302 583
imp 20701 89
all 20702
imp 20703 89
= 59 590
imp 20705 89
all 20706
imp 20707 89
imp 350 20708
imp 315 20709
all 20710
= 5 19907
imp 20712 89
all 20713
imp 20714 89
imp 20715 89
imp 19906 20716
imp 20717 89
= 590 11812
imp 20719 89
all 20720
imp 20721 89
imp 20722 89
imp 11810 20723
imp 20724 89
= 112 11812
imp 20726 89
all 20727
imp 20728 89
imp 20729 89
imp 11810 20730
imp 20731 89
imp 20725 20732
imp 582 20733
all 20734
all 20735
imp 20736 89
imp 20718 20737
imp 20738 89
imp 20739 89
all 20740
imp 20741 89
imp 7946 20742
imp 20711 20743
imp 20704 20744
all 20745
= 761 592
imp 20747 89
all 20748
imp 20749 89
imp 20750 89
imp 589 20751
imp 20752 89
imp 20753 606
imp 582 20754
all 20755
all 20756
imp 20757 89
imp 578 20758
imp 20759 89
imp 20760 89
all 20761
imp 20762 89
imp 350 20763
imp 571 20764
imp 564 20765
all 20766
all 20767
spec 622 5 2923
spec 20768 112 20769
spec 20746 17 20770
spec 20700 1 20771
mp 430 20772 2923
imp 4965 20655
imp 315 20774
spec 20775 1 2923
mp 315 20776 2923
imp 2939 108
imp 13246 20778
spec 125 1 2923
spec 124 112 20780
spec 20779 435 20781
mp 434 20782 2923
mp 12785 20783 2923
mp 7946 20777 20784
intro 20785
intro 20786
gen 20787
mp 442 20773 20788
= 2983 127
imp 20790 89
all 20791
imp 20792 89
imp 6039 108
imp 3862 20794
spec 124 583 20780
spec 20795 112 20796
* 632 590
s 20798
= 7 20799
imp 20800 89
all 20801
imp 20802 89
* 1 20799
+ 20804 5
= 761 20805
imp 20806 89
all 20807
imp 20808 89
imp 20809 89
imp 20803 20810
imp 20811 89
imp 20812 4998
imp 803 5016
all 20814
= 8 894
imp 20816 89
all 20817
imp 20818 89
imp 19895 20819
all 20820
all 20821
spec 627 583 2923
spec 20822 435 20823
spec 20815 17 20824
spec 20813 1 20825
mp 11758 20826 2923
mp 4965 20797 20827
mp 20793 20828 2923
mp 434 20789 20829
imp 11842 20687
imp 2781 20831
all 20832
all 20833
imp 20834 89
all 20835
imp 20836 89
spec 20835 1 2923
= 5 435
imp 20839 89
= 736 590
imp 20841 89
all 20842
imp 20843 89
= 583 20008
imp 20845 89
all 20846
imp 20847 89
imp 20848 89
imp 20007 20849
imp 20850 89
= 127 20008
imp 20852 89
all 20853
imp 20854 89
imp 20855 89
imp 20007 20856
imp 20857 89
imp 20851 20858
imp 20844 20859
= 435 11812
imp 20861 89
all 20862
imp 20863 89
imp 20864 89
imp 11810 20865
imp 20866 89
imp 20725 20867
imp 969 20868
all 20869
spec 20870 5 2923
spec 20860 1 20871
mp 754 20872 2923
* 369 894
s 20874
= 7 20875
imp 20876 89
all 20877
imp 20878 89
* 1 20875
+ 20880 5
= 1035 20881
imp 20882 89
all 20883
imp 20884 89
imp 20885 89
imp 20879 20886
imp 20887 89
imp 20888 20851
imp 20844 20889
imp 11866 20725
imp 969 20891
all 20892
spec 20893 5 2923
spec 20890 1 20894
mp 754 20895 2923
mp 11819 20896 2923
mp 20415 20873 20897
intro 20898
spec 11958 435 11959
spec 11965 435 11966
mp 848 20901 2923
mp 11094 20900 20902
mp 20840 20903 2923
mp 754 20899 20904
mp 20307 2923 20905
intro 20906
* 6 761
s 20908
= 169 20909
imp 20910 89
all 20911
imp 20912 89
* 1 20909
+ 20914 17
= 127 20915
imp 20916 89
all 20917
imp 20918 89
imp 20919 89
imp 20913 20920
imp 20921 89
subst 8714 5 435 2923 8741
* 844 794
s 20924
= 7 20925
imp 20926 89
all 20927
imp 20928 89
* 1 20925
+ 20930 5
= 894 20931
imp 20932 89
all 20933
imp 20934 89
imp 20935 89
imp 20929 20936
imp 20937 89
* 938 761
s 20939
= 7 20940
imp 20941 89
all 20942
imp 20943 89
* 1 20940
+ 20945 5
= 127 20946
imp 20947 89
all 20948
imp 20949 89
imp 20950 89
imp 20944 20951
imp 20952 89
= 633 20925
imp 20954 89
all 20955
imp 20956 89
+ 20930 127
= 894 20958
imp 20959 89
all 20960
imp 20961 89
imp 20962 89
imp 20957 20963
imp 20964 89
* 938 894
s 20966
= 902 20967
imp 20968 89
all 20969
imp 20970 89
* 1 20967
+ 20972 435
= 1035 20973
imp 20974 89
all 20975
imp 20976 89
imp 20977 89
imp 20971 20978
imp 20979 89
= 7 20967
imp 20981 89
all 20982
imp 20983 89
+ 20972 5
= 1035 20985
imp 20986 89
all 20987
imp 20988 89
imp 20989 89
imp 20984 20990
imp 20991 89
imp 20992 5144
imp 20980 20993
* 903 1035
s 20995
= 169 20996
imp 20997 89
all 20998
imp 20999 89
* 1 20996
+ 21001 17
= 1156 21002
imp 21003 89
all 21004
imp 21005 89
imp 21006 89
imp 21000 21007
imp 21008 89
= 7 20996
imp 21010 89
all 21011
imp 21012 89
+ 21001 5
= 1156 21014
imp 21015 89
all 21016
imp 21017 89
imp 21018 89
imp 21013 21019
imp 21020 89
imp 21021 104
imp 21009 21022
all 21023
* 369 1156
s 21025
= 169 21026
imp 21027 89
all 21028
imp 21029 89
* 1 21026
+ 21031 17
= 1119 21032
imp 21033 89
all 21034
imp 21035 89
imp 21036 89
imp 21030 21037
imp 21038 89
= 7 21026
imp 21040 89
all 21041
imp 21042 89
+ 21031 5
= 1119 21044
imp 21045 89
all 21046
imp 21047 89
imp 21048 89
imp 21043 21049
imp 21050 89
imp 21051 104
imp 21039 21052
all 21053
all 21054
= 1148 533
imp 21056 89
all 21057
imp 21058 89
imp 21059 89
imp 531 21060
imp 21061 89
= 1148 688
imp 21063 89
all 21064
imp 21065 89
imp 21066 89
imp 687 21067
imp 21068 89
imp 21069 104
imp 21062 21070
all 21071
all 21072
all 21073
spec 701 794 2923
spec 21074 761 21075
spec 21055 435 21076
spec 21024 112 21077
spec 20994 1 21078
mp 20965 21079 2923
mp 20938 21080 2923
subst 20953 112 1 21081 2923
intro 21082
* 6 894
s 21084
= 169 21085
imp 21086 89
all 21087
imp 21088 89
* 1 21085
+ 21090 17
= 1035 21091
imp 21092 89
all 21093
imp 21094 89
imp 21095 89
imp 21089 21096
imp 21097 89
subst 18453 435 5 20923 18513
subst 21098 5 435 21099 2923
mp 20938 21083 21100
subst 20922 435 5 20923 21101
mp 20307 2923 21102
intro 21103
mp 20840 20907 21104
intro 21105
dne 21106
intro 21107
intro 21108
gen 21109
gen 21110
mp 20620 20838 21111
intro 21112
intro 21113
mp 20642 2923 2923
intro 21115
intro 21116
mp 20644 2923 21117
intro 21118
dne 21119
mp 20642 21114 21120
intro 21121
mp 20638 2923 2923
intro 21123
intro 21124
mp 20644 2923 21125
intro 21126
dne 21127
mp 20638 21122 21128
intro 21129
mp 20645 21130 2923
mp 20837 2923 21131
intro 21132
gen 21133
mp 20647 20830 21134
intro 21135
dne 21136
mp 20623 2923 21137
intro 21138
gen 21139
mp 20599 20616 21140
intro 21141
dne 21142
mp 20597 2923 21143
intro 21144
gen 21145
mp 20541 20586 21146
intro 21147
dne 21148
intro 21149
= 25 168
imp 21151 89
all 21152
imp 21153 89
imp 186 108
imp 21154 21155
spec 124 193 20780
spec 21156 17 21157
spec 102 1 2923
mp 102 21158 21159
mp 494 21160 2923
mp 350 21150 21161
intro 21162
intro 21163
gen 21164
mp 20561 20585 21165
mp 20544 20548 21166
intro 21167
intro 21168
intro 21169
gen 21170
gen 21171
gen 21172
gen 21173
mp 735 20531 21174
intro 21175
+ 541 5
= 21177 435
imp 21178 89
all 21179
imp 21180 89
imp 21181 89
imp 687 21182
imp 21183 89
+ 541 17
= 21185 435
imp 21186 89
all 21187
imp 21188 89
imp 21189 89
imp 531 21190
imp 21191 89
= 736 20625
imp 21193 89
all 21194
imp 21195 89
* 20625 1
+ 21197 112
= 21198 583
imp 21199 89
all 21200
imp 21201 89
imp 21202 89
imp 21196 21203
imp 21204 89
= 7 20625
imp 21206 89
all 21207
imp 21208 89
+ 21197 5
= 21210 583
imp 21211 89
all 21212
imp 21213 89
imp 21214 89
imp 21209 21215
imp 21216 89
imp 21217 3688
imp 21205 21218
* 20660 1
+ 21220 17
= 21221 590
imp 21222 89
all 21223
imp 21224 89
imp 21225 89
imp 20664 21226
imp 21227 89
= 7 20660
imp 21229 89
all 21230
imp 21231 89
+ 21220 5
= 21233 590
imp 21234 89
all 21235
imp 21236 89
imp 21237 89
imp 21232 21238
imp 21239 89
imp 21240 104
imp 21228 21241
all 21242
= 658 761
imp 21244 89
all 21245
imp 21246 89
imp 21247 89
imp 657 21248
imp 21249 89
= 375 761
imp 21251 89
all 21252
imp 21253 89
imp 21254 89
imp 373 21255
imp 21256 89
imp 21257 104
imp 21250 21258
all 21259
all 21260
spec 677 127 2923
spec 21261 252 21262
spec 21243 5 21263
spec 21219 1 21264
+ 20630 5
= 583 21266
imp 21267 89
all 21268
imp 21269 89
imp 21270 89
imp 21209 21271
imp 21272 89
imp 21273 21217
* 585 1
+ 21275 5
= 21276 590
imp 21277 89
all 21278
imp 21279 89
imp 21280 89
imp 589 21281
imp 21282 89
imp 599 21283
all 21284
= 761 259
imp 21286 89
all 21287
imp 21288 89
imp 21289 89
imp 257 21290
imp 21291 89
= 389 761
imp 21293 89
all 21294
imp 21295 89
imp 21296 89
imp 257 21297
imp 21298 89
imp 21292 21299
all 21300
all 21301
spec 682 127 2923
spec 21302 112 21303
spec 21285 17 21304
spec 21274 5 21305
mp 540 21306 2923
mp 21192 21265 21307
spec 21274 1 21305
mp 695 21309 2923
mp 21184 21308 21310
intro 21311
intro 21312
gen 21313
gen 21314
gen 21315
gen 21316
gen 21317
mp 702 21176 21318
intro 21319
mp 257 2923 2923
intro 21321
intro 21322
mp 265 2923 21323
intro 21324
dne 21325
mp 257 2923 21326
mp 263 2923 2923
intro 21328
intro 21329
mp 265 2923 21330
intro 21331
dne 21332
spec 21187 1 2923
* 499 5
+ 21335 17
= 21336 1
subst 7930 127 259 2923 7956
= 21336 42
= 541 532
spec 66 253 2923
spec 21340 1 21341
refl 389
law 21343
subst 21339 388 258 21342 21344
subst 21337 259 127 21338 21345
mp 390 21334 21346
intro 21347
mp 21189 2923 21348
intro 21349
gen 21350
mp 262 21333 21351
intro 21352
dne 21353
mp 393 21327 21354
intro 21355
intro 21356
gen 21357
gen 21358
gen 21359
gen 21360
mp 683 21320 21361
intro 21362
imp 644 89
all 21364
+ 639 17
= 640 21366
= 7993 8031
imp 21368 14962
spec 18606 17 18607
spec 21369 639 21370
+ 5846 127
= 21372 1
+ 15429 112
+ 5846 112
= 21374 21375
imp 350 3688
imp 121 21377
spec 214 5 2923
spec 21378 1 21379
= 736 634
imp 21381 89
all 21382
imp 21383 89
+ 1376 112
= 21385 583
+ 15429 127
= 21387 583
imp 21388 204
imp 21386 21389
imp 13881 21390
+ 973 127
= 21392 590
+ 16322 435
= 21394 590
imp 21395 204
imp 21393 21396
imp 13988 21397
all 21398
= 2156 903
imp 21400 89
all 21401
imp 21402 89
+ 939 435
= 21404 761
+ 16171 17
= 21406 761
imp 21407 204
imp 21405 21408
imp 21403 21409
all 21410
all 21411
+ 904 112
= 21413 794
* 903 1
+ 21415 17
= 21416 794
imp 21417 204
imp 21414 21418
imp 14273 21419
all 21420
all 21421
all 21422
= 640 894
= 643 894
imp 21425 204
imp 21424 21426
imp 638 21427
all 21428
all 21429
all 21430
all 21431
spec 652 435 2923
spec 21432 127 21433
spec 21423 17 21434
spec 21412 112 21435
spec 21399 1 21436
spec 21391 5 21437
mp 21384 21438 2923
mp 644 21439 2923
mp 641 21440 2923
mp 108 21380 21441
= 21372 583
= 21374 583
imp 21444 350
imp 21443 21445
imp 8193 21446
+ 973 435
= 21448 590
+ 16322 127
= 21450 590
imp 21451 204
imp 21449 21452
imp 8264 21453
all 21454
+ 939 583
= 21456 761
imp 21457 21408
imp 14180 21458
all 21459
all 21460
spec 21423 112 21434
spec 21461 17 21462
spec 21455 5 21463
spec 21447 1 21464
mp 638 21465 2923
mp 641 21466 2923
mp 644 21467 2923
mp 204 21442 21468
subst 8714 5 1 21469 8741
subst 3692 1 5 21470 3712
refl 21366
law 21472
subst 21376 5 1 21471 21473
= 1 21385
refl 643
law 21476
subst 21475 643 435 2923 21477
subst 6481 643 21366 21474 21478
subst 21373 435 21366 21479 2923
mp 21367 21371 21480
mp 5746 2923 21481
intro 21482
gen 21483
mp 21365 2923 21484
intro 21485
dne 21486
mp 37 2923 21487
intro 21488
gen 21489
mp 661 2923 21490
intro 21491
dne 21492
intro 21493
mp 669 2923 2923
intro 21495
intro 21496
mp 671 2923 21497
intro 21498
dne 21499
mp 669 21494 21500
intro 21501
mp 373 2923 2923
intro 21503
intro 21504
mp 671 2923 21505
intro 21506
dne 21507
mp 373 21502 21508
intro 21509
mp 672 21510 2923
intro 21511
mp 662 2923 2923
intro 21513
intro 21514
mp 664 2923 21515
intro 21516
dne 21517
mp 662 21512 21518
intro 21519
mp 657 2923 2923
intro 21521
intro 21522
mp 664 2923 21523
intro 21524
dne 21525
mp 657 21520 21526
intro 21527
mp 665 21528 2923
intro 21529
intro 21530
gen 21531
gen 21532
gen 21533
gen 21534
mp 678 21363 21535
intro 21536
s 21372
+ 21538 1
= 21539 21372
imp 21540 89
all 21541
imp 21542 89
spec 181 640 2923
+ 21385 1
= 21545 21372
imp 21546 89
all 21547
imp 21548 89
= 21539 21385
imp 21550 89
all 21551
imp 21552 89
+ 6214 435
s 21554
+ 21555 1
+ 6482 127
= 21556 21557
imp 21558 89
all 21559
imp 21560 89
+ 21557 1
= 21562 5
imp 21563 89
all 21564
imp 21565 89
= 21556 5
imp 21567 89
all 21568
imp 21569 89
imp 21566 21570
imp 21561 21571
* 938 127
+ 21573 583
s 21574
+ 21575 1
= 21576 17
imp 21577 89
all 21578
imp 21579 89
= 21576 5
imp 21581 89
all 21582
imp 21583 89
imp 108 21584
imp 21580 21585
all 21586
s 640
spec 125 21588 2923
spec 21587 643 21589
spec 21572 640 21590
+ 5846 634
+ 21592 1
= 21593 21385
imp 21594 89
all 21595
imp 21596 89
= 21539 21592
imp 21598 89
all 21599
imp 21600 89
+ 6214 844
= 21556 21602
imp 21603 89
all 21604
imp 21605 89
+ 21602 1
= 21607 5
imp 21608 89
all 21609
imp 21610 89
imp 21611 21570
imp 21606 21612
+ 639 632
spec 21587 21614 21589
spec 21613 643 21615
+ 5846 632
+ 21617 1
= 21618 21592
imp 21619 89
all 21620
imp 21621 89
= 21539 21617
imp 21623 89
all 21624
imp 21625 89
+ 6214 634
= 21556 21627
imp 21628 89
all 21629
imp 21630 89
+ 21627 1
= 21632 5
imp 21633 89
all 21634
imp 21635 89
imp 21636 21570
imp 21631 21637
+ 639 369
spec 21587 21639 21589
spec 21638 21614 21640
= 21588 21639
= 21538 1
imp 21643 21570
spec 110 21588 2923
spec 21644 21639 21645
= 1 21617
addS 639 112
law 21648
refl 21639
law 21650
subst 21647 21639 21588 21649 21651
mp 21642 21646 21652
mp 21626 21641 21653
+ 5846 1
= 21655 5846
imp 21656 89
all 21657
imp 21658 89
+ 6214 1
= 21660 6214
imp 21661 89
all 21662
imp 21663 89
+ 6214 5
= 21632 21665
imp 21666 89
all 21667
imp 21668 89
imp 8780 21669
imp 21664 21670
+ 21573 1
= 21672 21573
imp 21673 89
all 21674
imp 21675 89
+ 21573 17
+ 21677 1
+ 21573 5
= 21678 21679
imp 21680 89
all 21681
imp 21682 89
imp 108 21683
imp 21676 21684
all 21685
+ 12132 1
= 21687 112
imp 21688 89
all 21689
imp 21690 89
+ 12132 17
+ 21692 1
= 21693 135
imp 21694 89
all 21695
imp 21696 89
imp 108 21697
imp 21691 21698
all 21699
all 21700
spec 144 639 2923
spec 21701 639 21702
spec 21686 369 21703
spec 21671 632 21704
spec 92 639 2923
mp 21659 21705 21706
mp 638 21707 2923
mp 21622 21654 21708
mp 21601 21616 21709
+ 1376 1
= 21711 21385
imp 21712 89
all 21713
imp 21714 89
= 21593 1376
imp 21716 89
all 21717
imp 21718 89
= 21607 6482
imp 21720 89
all 21721
imp 21722 89
+ 6482 1
= 21724 5
imp 21725 89
all 21726
imp 21727 89
imp 21728 21611
imp 21723 21729
+ 21573 938
+ 21731 1
= 21732 17
imp 21733 89
all 21734
imp 21735 89
= 21732 5
imp 21737 89
all 21738
imp 21739 89
imp 108 21740
imp 21736 21741
all 21742
spec 125 21614 2923
spec 21743 642 21744
spec 21730 643 21745
* 634 168
+ 21747 1
= 21748 1376
imp 21749 89
all 21750
imp 21751 89
= 21593 21747
imp 21753 89
all 21754
imp 21755 89
* 844 369
= 21607 21757
imp 21758 89
all 21759
imp 21760 89
+ 21757 1
= 21762 5
imp 21763 89
all 21764
imp 21765 89
imp 21766 21611
imp 21761 21767
* 632 6
spec 21743 21769 21744
spec 21768 642 21770
= 21614 21769
= 21592 1
imp 21773 21611
spec 110 21614 2923
spec 21774 21769 21775
= 1 21747
mulS 632 5
law 21778
refl 21769
law 21780
subst 21777 21769 21614 21779 21781
mp 21772 21776 21782
mp 21756 21771 21783
= 21762 973
imp 21785 89
all 21786
imp 21787 89
imp 6043 21788
imp 6213 21789
= 1097 938
imp 21791 89
all 21792
imp 21793 89
+ 8888 1
= 21795 939
imp 21796 89
all 21797
imp 21798 89
imp 108 21799
imp 21794 21800
all 21801
* 903 17
+ 21803 1
= 21804 148
imp 21805 89
all 21806
imp 21807 89
imp 108 21808
imp 3190 21809
all 21810
all 21811
spec 157 632 2923
spec 21812 632 21813
spec 21802 6 21814
spec 21790 1 21815
mp 6209 21816 6247
mp 186 21817 2923
mp 21752 21784 21818
mp 21719 21746 21819
= 643 643
spec 21713 17 2923
mp 21821 21822 21477
intro 21823
mp 21715 21820 21824
mp 21597 21710 21825
mp 21553 21591 21826
= 643 640
= 21385 1
imp 21829 21566
spec 110 643 2923
spec 21830 640 21831
= 1 21372
refl 640
law 21834
subst 21833 640 435 2923 21835
subst 21829 435 640 21836 2923
mp 21828 21832 21837
mp 21549 21827 21838
mp 21543 21544 21839
intro 21840
mp 186 21841 19138
intro 21842
dne 21843
intro 21844
intro 21845
intro 21846
gen 21847
gen 21848
gen 21849
gen 21850
gen 21851
gen 21852
mp 653 21537 21853
intro 21854
imp 3692 89
spec 210 1 2923
spec 209 5 21857
mp 204 21858 11263
subst 3692 1 5 2923 3712
mp 104 3691 21860
mp 108 2923 21861
intro 21862
mp 21856 21859 21863
intro 21864
gen 21865
gen 21866
mp 631 21855 21867
intro 21868
+ 5 258
= 21870 127
spec 13244 258 2923
* 5 499
+ 17 21873
= 21874 1
= 25 42
spec 15 5 2923
spec 21876 258 21877
subst 21875 259 127 21338 21878
mp 21871 21872 21879
intro 21880
mp 13246 2923 21881
intro 21882
gen 21883
mp 262 21333 21884
intro 21885
dne 21886
intro 21887
gen 21888
gen 21889
gen 21890
gen 21891
mp 628 21869 21892
intro 21893
* 6 435
s 21895
* 21896 1
* 20625 17
s 21898
= 21897 21899
imp 21900 89
all 21901
imp 21902 89
imp 14547 21903
all 21904
imp 21905 89
all 21906
imp 204 439
imp 315 21908
all 21909
* 6 583
s 21911
* 21912 1
* 11745 17
s 21914
= 21913 21915
imp 21916 89
all 21917
imp 21918 89
imp 494 21919
all 21920
imp 21921 89
all 21922
imp 21923 89
imp 21910 21924
imp 430 21925
spec 513 17 2923
spec 21926 5 21927
mp 564 21928 2923
mp 571 21929 2923
+ 20630 112
= 5 21931
imp 21932 89
all 21933
imp 21934 89
imp 21935 89
imp 21196 21936
imp 21937 89
imp 770 20307
imp 754 21939
all 21940
all 21941
imp 21942 89
imp 21938 21943
imp 21944 89
imp 21945 89
all 21946
imp 21947 89
s 21335
* 498 435
+ 21950 17
* 21949 21951
+ 435 21952
= 21953 533
imp 21954 89
all 21955
imp 21956 89
imp 21957 89
imp 531 21958
imp 21959 89
* 20660 112
s 21961
* 20659 590
+ 21963 127
* 21962 21964
+ 590 21965
= 21966 592
imp 21967 89
all 21968
imp 21969 89
imp 21970 89
imp 589 21971
imp 21972 89
imp 599 21973
imp 582 21974
all 21975
all 21976
imp 21977 89
imp 21960 21978
imp 21979 89
s 388
* 252 127
+ 21982 5
* 21981 21983
+ 127 21984
spec 21946 21985 2923
= 25 498
imp 21987 89
all 21988
imp 21989 89
imp 121 11964
spec 175 5 2923
spec 21991 252 21992
= 128 498
imp 21994 89
all 21995
imp 21996 89
imp 2939 121
imp 13797 21998
all 2931
spec 125 5 2923
spec 22000 112 22001
spec 21999 252 22002
mp 13597 22003 2923
= 12842 498
imp 22005 89
all 22006
imp 22007 89
= 2162 12879
imp 22009 89
all 22010
imp 22011 89
imp 12888 2939
imp 22012 22013
= 1104 17
imp 22015 89
all 22016
imp 22017 89
imp 108 3901
imp 22018 22019
all 22020
spec 125 112 2923
spec 22021 7575 22022
spec 22014 252 22023
= 112 7575
imp 5144 2939
spec 110 112 2923
spec 22026 7575 22027
= 1 11632
spec 56 112 2923
refl 7575
law 22031
subst 22029 7575 112 22030 22032
mp 22025 22028 22033
mp 12841 22024 22034
= 12880 639
imp 22036 89
all 22037
imp 22038 89
imp 2939 22039
imp 15292 22040
= 302 634
imp 22042 89
all 22043
imp 22044 89
= 12905 1376
imp 22046 89
all 22047
imp 22048 89
imp 108 22049
imp 22045 22050
all 22051
spec 12913 168 12914
spec 22052 112 22053
spec 22041 112 22054
mp 15288 22055 15301
spec 92 112 2923
mp 14380 22056 22057
mp 22008 22035 22058
mp 21997 22004 22059
mp 21990 21993 22060
mp 531 2923 22061
* 1 21983
+ 22063 127
* 22064 253
+ 22065 5
= 21985 22066
spec 21955 22064 2923
s 541
* 22069 21951
+ 435 22070
* 1 21951
+ 22072 435
* 22073 499
+ 22074 17
= 22071 22075
s 21197
* 20624 583
+ 22078 5
* 22077 22079
+ 583 22080
* 1 22079
+ 22082 583
* 22083 20625
+ 22084 5
= 22081 22085
all 22086
s 21220
* 20659 17
+ 22089 5
* 22088 22090
+ 17 22091
* 1 22090
+ 22093 17
* 22094 20660
+ 22095 5
= 22092 22096
all 22097
all 22098
spec 526 252 2923
spec 22099 127 22100
spec 22087 5 22101
spec 22076 1 22102
mp 22067 22068 22103
intro 22104
mp 21957 22062 22105
intro 22106
mp 21960 2923 22107
= 21275 21965
imp 22109 89
all 22110
imp 22111 89
* 19870 1
= 22113 5
imp 22114 89
all 22115
imp 22116 89
= 4615 19907
imp 22118 89
all 22119
imp 22120 89
imp 22121 89
imp 19906 22122
imp 22123 89
imp 22117 22124
imp 19914 22125
+ 22078 112
* 21899 22127
= 169 19916
imp 22129 89
all 22130
imp 22131 89
+ 19921 17
= 794 22133
imp 22134 89
all 22135
imp 22136 89
imp 22137 89
imp 22132 22138
imp 22139 89
* 19916 1
= 22141 5
imp 22142 89
all 22143
imp 22144 89
+ 794 5
= 22146 22133
imp 22147 89
all 22148
imp 22149 89
imp 22150 89
imp 22132 22151
imp 22152 89
imp 22145 22153
imp 22140 22154
all 22155
= 169 20423
imp 22157 89
all 22158
imp 22159 89
+ 20428 17
= 894 22161
imp 22162 89
all 22163
imp 22164 89
imp 22165 89
imp 22160 22166
imp 22167 89
* 20423 1
= 22169 5
imp 22170 89
all 22171
imp 22172 89
+ 894 5
= 22174 22161
imp 22175 89
all 22176
imp 22177 89
imp 22178 89
imp 22160 22179
imp 22180 89
imp 22173 22181
imp 22168 22182
all 22183
all 22184
= 1035 533
imp 22186 89
all 22187
imp 22188 89
imp 22189 89
imp 531 22190
imp 22191 89
+ 1035 5
= 22193 533
imp 22194 89
all 22195
imp 22196 89
imp 22197 89
imp 531 22198
imp 22199 89
imp 545 22200
imp 22192 22201
all 22202
all 22203
all 22204
spec 559 583 2923
spec 22205 435 22206
spec 22185 5 22207
spec 22156 1 22208
spec 22126 22128 22209
mp 599 22210 2923
= 21275 21962
imp 22212 89
all 22213
imp 22214 89
* 844 590
s 22216
* 22217 127
s 22218
= 22113 22219
imp 22220 89
all 22221
imp 22222 89
* 22219 5
= 22113 22224
imp 22225 89
all 22226
imp 22227 89
imp 22223 22228
= 22141 17
imp 22230 89
all 22231
imp 22232 89
= 22141 69
imp 22234 89
all 22235
imp 22236 89
imp 22233 22237
all 22238
spec 335 21896 2923
spec 22239 21899 22240
spec 22229 22127 22241
= 7 583
imp 22243 89
all 22244
imp 22245 89
* 6 590
s 22247
* 22248 1
= 22249 22219
imp 22250 89
all 22251
imp 22252 89
imp 22246 22253
spec 22254 5 2923
mp 582 22255 2923
mp 22215 22242 22256
mp 22112 22211 22257
intro 22258
intro 22259
gen 22260
gen 22261
mp 21977 22108 22262
intro 22263
mp 21980 21986 22264
intro 22265
mp 21948 2923 22266
intro 22267
gen 22268
mp 21907 21930 22269
intro 22270
dne 22271
intro 22272
intro 22273
intro 22274
gen 22275
gen 22276
gen 22277
gen 22278
mp 623 21894 22279
intro 22280
mp 531 2923 2923
intro 22282
intro 22283
mp 539 2923 22284
intro 22285
dne 22286
mp 531 2923 22287
mp 537 2923 2923
intro 22289
intro 22290
mp 539 2923 22291
intro 22292
dne 22293
+ 583 17
= 22295 21931
imp 22296 89
all 22297
imp 22298 89
= 21197 17
imp 22300 89
all 22301
+ 20665 127
= 1467 22303
imp 22304 89
all 22305
imp 22306 89
* 8 20625
+ 22308 112
= 22295 22309
spec 22305 8 2923
* 18 20660
+ 22312 127
= 8031 22313
* 5 20625
+ 22315 112
subst 18341 583 22316 2923 18449
* 17 20660
+ 22318 127
+ 22319 1
= 22320 22313
* 20660 5
= 1 22322
refl 21197
law 22324
subst 22323 21197 17 2923 22325
subst 5748 17 21197 22326 5756
+ 22319 22322
= 22328 1
* 1 16561
+ 2339 112
+ 16562 22331
+ 5 22332
+ 5673 22333
+ 22330 22334
+ 1 22335
= 1 22313
= 22313 1
+ 16562 2339
+ 5 22339
+ 5673 22340
+ 22330 22341
+ 1 22342
+ 22343 112
+ 16581 5145
+ 17 22345
+ 2306 22346
+ 17741 22347
+ 5 22348
+ 22349 127
= 22350 1
+ 22342 112
+ 1 22352
+ 22348 127
+ 5 22354
= 22355 8
= 22354 1
+ 22341 112
+ 22330 22358
+ 22347 127
+ 17741 22360
+ 17741 1
= 22361 22362
= 22360 1
+ 22340 112
+ 5673 22365
+ 22346 127
+ 2306 22367
+ 2306 1
= 22368 22369
= 22367 1
+ 22339 112
+ 5 22372
+ 22345 127
+ 17 22374
= 22375 25
+ 22345 1
+ 5145 1
+ 16581 22378
= 22377 22379
+ 16711 5
+ 22381 1
+ 16711 8
= 22382 22383
all 22384
spec 23 16562 2923
spec 22385 2339 22386
spec 22380 112 22387
refl 22373
law 22389
subst 22376 22372 22332 22388 22390
+ 22346 1
+ 17 22377
= 22392 22393
spec 8580 22339 8581
spec 22394 112 22395
subst 22371 22373 22333 22391 22396
refl 22366
law 22398
subst 22370 22365 22333 22397 22399
+ 22347 1
+ 2306 22392
= 22401 22402
+ 8922 5
+ 22404 1
+ 8922 8
= 22405 22406
all 22407
spec 23 5673 2923
spec 22408 22340 22409
spec 22403 112 22410
subst 22364 22366 22334 22400 22411
refl 22359
law 22413
subst 22363 22358 22334 22412 22414
+ 22348 1
+ 17741 22401
= 22416 22417
+ 17748 5
+ 22419 1
+ 17748 8
= 22420 22421
all 22422
spec 23 22330 2923
spec 22423 22341 22424
spec 22418 112 22425
subst 22357 22359 22335 22415 22426
refl 22353
law 22428
subst 22356 22352 22335 22427 22429
+ 22349 1
+ 5 22416
= 22431 22432
spec 22 22342 8112
spec 22433 112 22434
subst 22351 22353 22336 22430 22435
= 22313 7993
= 22312 1
+ 16561 435
+ 51 22439
* 13 22440
+ 16554 583
+ 51 22442
* 6316 22443
= 22444 1
+ 22330 5673
+ 1 22446
+ 22447 22340
+ 17741 2306
+ 5 22449
+ 22450 22346
= 22451 1
+ 22446 22340
+ 1 22453
+ 22449 22346
+ 5 22455
= 22456 8
+ 22449 1
+ 17741 22369
= 22458 22459
spec 22423 5673 22424
spec 22460 22340 22461
refl 22454
law 22463
subst 22457 22453 22342 22462 22464
+ 22450 1
+ 5 22458
= 22466 22467
spec 22 22446 8112
spec 22468 22340 22469
subst 22452 22454 22343 22465 22470
* 1 22440
* 5 22440
+ 22472 22473
* 5 22443
* 17 22443
+ 22475 22476
= 22477 1
+ 22447 22473
+ 22450 22476
= 22480 22466
= 22476 1
* 5 22439
+ 7495 22483
* 17 22442
+ 7974 22485
= 22486 1
+ 5 22483
+ 17 22485
= 22489 25
+ 16554 1
* 17 22491
+ 16581 70
= 22492 22493
spec 8609 16561 8610
spec 22494 435 22495
refl 22488
law 22497
subst 22490 22483 22339 22496 22498
+ 1 22485
= 22486 22500
refl 22484
law 22502
subst 22501 7495 5 8602 22503
subst 22487 22488 22340 22499 22504
spec 8608 22439 8611
subst 22482 22484 22340 22505 22506
refl 22479
law 22508
subst 22481 22473 22340 22507 22509
+ 1 22476
= 22477 22511
= 22475 1
* 1 22439
+ 52 22514
* 5 22442
+ 7495 22516
= 22517 1
+ 1 22514
+ 5 22516
= 22520 8
* 5 22491
+ 17741 59
= 22522 22523
spec 73 16561 7506
spec 22524 435 22525
refl 22519
law 22527
subst 22521 22514 22446 22526 22528
+ 1 22516
= 22517 22530
refl 22515
law 22532
subst 22531 52 1 7499 22533
subst 22518 22519 22447 22529 22534
spec 7505 22439 7507
subst 22513 22515 22447 22535 22536
refl 22474
law 22538
subst 22512 22472 22447 22537 22539
subst 22478 22479 22448 22510 22540
* 6316 1
+ 59 70
= 22542 22543
spec 79 5 8071
spec 22544 22440 22545
subst 22445 22474 22448 22541 22546
subst 22445 22448 22343 22471 22547
* 13 20625
* 6316 20660
= 22550 22542
= 20660 1
+ 22439 51
+ 22442 51
= 22554 1
+ 16561 4892
+ 16554 302
+ 51 22491
= 22557 22558
+ 16583 8
+ 16583 1
+ 5 22561
= 22560 22562
all 22563
spec 34 16561 2923
spec 22564 51 22565
spec 22559 435 22566
+ 16561 4890
+ 16554 2593
= 22569 22491
refl 22568
law 22571
subst 22570 4890 4892 4897 22572
+ 22442 1
+ 16554 1104
= 22574 22575
+ 16583 5
+ 22577 1
= 22578 22560
all 22579
spec 23 16561 2923
spec 22580 435 22581
spec 22576 51 22582
subst 22555 22568 22556 22573 22583
subst 22555 22556 22440 22567 22584
s 22439
= 1 22554
+ 22439 0
s 22588
+ 22442 0
s 22590
= 22591 193
add0 22439
law 22593
refl 22589
law 22595
subst 22592 22588 22439 22594 22596
addS 22439 0
law 22598
subst 22555 22589 22586 22597 22599
refl 22553
law 22601
subst 22587 22553 22586 22600 22602
= 20660 193
= 20659 1
* 7971 435
* 4892 583
= 22607 1
+ 435 16561
spec 4895 16561 4896
+ 12879 16561
+ 11016 16554
+ 1 16554
= 22612 22613
spec 56 435 2923
refl 22611
law 22616
subst 22614 12879 435 22615 22617
= 17696 17698
spec 7598 127 7599
spec 22619 435 22620
subst 22608 22611 22609 22618 22621
subst 22608 22609 22439 22610 22622
= 20659 5693
= 634 1
spec 18142 51 18143
= 1 4890
= 4890 1
= 4903 193
add0 127
law 22630
refl 8003
law 22632
subst 22629 8002 127 22631 22633
addS 127 0
law 22635
subst 22628 8003 632 22634 22636
refl 7997
law 22638
subst 22627 7997 632 22637 22639
subst 22625 7997 7971 22626 22640
refl 20624
law 22642
subst 22624 632 7971 22641 22643
subst 22605 22606 22439 22623 22644
refl 20625
law 22646
subst 22604 20624 22439 22645 22647
subst 22552 22586 22553 22603 22648
subst 22552 22553 22440 22585 22649
refl 22549
law 22651
subst 22551 20625 22440 22650 22652
= 22312 20665
spec 21876 1 21877
refl 22308
law 22656
subst 22654 8 13 22655 22657
subst 22438 22549 22441 22653 22658
subst 22438 22441 22343 22548 22659
refl 22309
law 22661
subst 22437 22308 22343 22660 22662
subst 22338 22344 22336 22436 22663
subst 22337 22309 22336 22664 22662
+ 22333 22447
+ 5145 127
+ 16581 22667
+ 17 22668
+ 22669 22450
= 22670 1
+ 5673 22332
+ 22330 22672
+ 1 22673
+ 5 22674
+ 2306 22668
+ 17741 22676
+ 5 22677
+ 17 22678
= 22679 1
+ 5 22673
+ 1 22681
+ 17 22677
+ 5 22683
= 22684 8
= 22683 1
+ 5 22672
+ 22330 22687
+ 17 22676
+ 17741 22689
= 22690 22362
+ 17 22369
+ 2306 25
= 22692 22693
+ 5 113
= 8578 22695
all 22696
spec 34 5 2923
spec 22697 5673 22698
spec 22694 22332 22699
refl 22688
law 22701
subst 22691 22687 22334 22700 22702
+ 17 22362
+ 17741 25
= 22704 22705
spec 22697 22330 22698
spec 22706 22672 22707
subst 22686 22688 22335 22703 22708
refl 22682
law 22710
subst 22685 22681 22335 22709 22711
spec 22697 1 22698
spec 32 22673 22713
subst 22680 22682 22336 22712 22714
+ 22332 22447
+ 5 22716
+ 22668 22450
+ 17 22718
= 22719 25
= 22718 1
+ 5673 22331
+ 22330 22722
+ 1 22723
+ 16562 22724
+ 2306 22667
+ 17741 22726
+ 5 22727
+ 16581 22728
= 22729 1
+ 16562 22723
+ 1 22731
+ 16581 22727
+ 5 22733
= 22734 8
= 22733 1
+ 16562 22722
+ 22330 22737
+ 16581 22726
+ 17741 22739
= 22740 22362
+ 16581 22369
+ 16581 1
+ 2306 22743
= 22742 22744
+ 16711 1
+ 5 22746
= 22383 22747
all 22748
spec 34 16562 2923
spec 22749 5673 22750
spec 22745 22331 22751
refl 22738
law 22753
subst 22741 22737 22672 22752 22754
+ 16581 22362
+ 17741 22743
= 22756 22757
spec 22749 22330 22750
spec 22758 22722 22759
subst 22736 22738 22673 22755 22760
refl 22732
law 22762
subst 22735 22731 22673 22761 22763
+ 16581 8
+ 5 22743
= 22765 22766
spec 22749 1 22750
spec 22767 22723 22768
subst 22730 22732 22674 22764 22769
+ 22331 22447
+ 16562 22771
+ 22667 22450
+ 16581 22773
= 22774 22743
= 22773 1
+ 5673 112
+ 22330 22777
+ 1 22778
+ 2339 22779
+ 2306 127
+ 17741 22781
+ 5 22782
+ 5145 22783
= 22784 1
+ 2339 22778
+ 1 22786
+ 5145 22782
+ 5 22788
= 22789 8
= 22788 1
+ 2339 22777
+ 22330 22792
+ 5145 22781
+ 17741 22794
= 22795 22362
+ 5145 22369
+ 2306 22378
= 22797 22798
+ 5241 8
+ 5 16093
= 22800 22801
all 22802
spec 34 2339 2923
spec 22803 5673 22804
spec 22799 112 22805
refl 22793
law 22807
subst 22796 22792 22722 22806 22808
+ 5145 22362
+ 17741 22378
= 22810 22811
spec 22803 22330 22804
spec 22812 22777 22813
subst 22791 22793 22723 22809 22814
refl 22787
law 22816
subst 22790 22786 22723 22815 22817
+ 5145 8
+ 5 22378
= 22819 22820
spec 22803 1 22804
spec 22821 22778 22822
subst 22785 22787 22724 22818 22823
+ 112 22447
+ 2339 22825
+ 127 22450
+ 5145 22827
= 22828 22378
= 22827 1
+ 112 22446
+ 1 22831
+ 127 22449
+ 5 22833
= 22834 8
= 22833 1
+ 112 5673
+ 22330 22837
+ 127 2306
+ 17741 22839
= 22840 22362
spec 7994 5673 7995
refl 22838
law 22843
subst 22841 22837 22777 22842 22844
+ 127 22362
+ 17741 128
= 22846 22847
+ 435 8
+ 5 2162
= 22849 22850
all 22851
spec 34 112 2923
spec 22852 22330 22853
spec 22848 5673 22854
subst 22836 22838 22778 22845 22855
refl 22832
law 22857
subst 22835 22831 22778 22856 22858
spec 22852 1 22853
spec 8045 22446 22860
subst 22830 22832 22779 22859 22861
refl 22826
law 22863
subst 22829 22825 22779 22862 22864
+ 22667 1
+ 5145 128
= 22866 22867
+ 5241 5
+ 22869 1
= 22870 22800
all 22871
spec 23 2339 2923
spec 22872 112 22873
spec 22868 22447 22874
subst 22776 22826 22780 22865 22875
subst 22776 22780 22724 22824 22876
refl 22772
law 22878
subst 22775 22771 22724 22877 22879
+ 22668 1
+ 16581 22866
= 22881 22882
spec 22385 22331 22386
spec 22883 22447 22884
subst 22721 22772 22725 22880 22885
subst 22721 22725 22674 22770 22886
refl 22717
law 22888
subst 22720 22716 22674 22887 22889
+ 22669 1
+ 17 22881
= 22891 22892
spec 8580 22332 8581
spec 22893 22447 22894
subst 22671 22717 22675 22890 22895
subst 22671 22675 22336 22715 22896
+ 22333 21197
+ 22669 22322
= 22899 22891
= 22322 1
* 22440 1
* 22443 5
= 22903 1
* 22439 1
+ 55 22905
* 22442 5
+ 233 22907
= 22908 1
+ 1 22905
+ 5 22907
= 22911 8
= 22907 1
* 16561 1
+ 22914 6496
* 16554 5
+ 22916 6867
= 22917 1
+ 22330 6496
+ 17741 6867
= 22920 22362
refl 22919
law 22922
subst 22921 6496 5673 17089 22923
= 22917 17705
= 22916 1
* 127 5673
* 435 2306
= 22928 1
* 5666 435
* 2339 1
* 5 6496
= 22931 22932
spec 85 127 7452
spec 22933 435 22934
* 7481 435
* 8972 583
= 22937 5693
spec 6843 1 6844
refl 22936
law 22940
subst 22938 7481 5666 22939 22941
= 1 22937
spec 6871 1 6872
spec 17036 435 22944
subst 22943 22936 22927 22945 22941
subst 22929 22936 22930 22942 22946
subst 22929 22930 22330 22935 22947
* 127 6496
* 435 6867
= 22950 6496
refl 22949
law 22952
subst 22951 6496 5673 17089 22953
spec 17909 1 17910
subst 22926 22949 22927 22954 22955
subst 22926 22927 22330 22948 22956
refl 22915
law 22958
subst 22925 22914 22330 22957 22959
subst 22918 22919 22446 22924 22960
* 22442 1
+ 17907 7532
= 22962 22963
* 22577 1
+ 17933 59
= 22965 22966
all 22967
spec 80 16561 2923
spec 22968 435 22969
spec 22964 1 22970
subst 22913 22915 22446 22961 22971
refl 22910
law 22973
subst 22912 22905 22446 22972 22974
+ 1 22907
= 22908 22976
refl 22906
law 22978
subst 22977 55 1 17707 22979
subst 22909 22910 22447 22975 22980
* 22443 1
+ 55 22962
= 22982 22983
spec 7598 22439 7599
spec 22984 1 22985
subst 22904 22906 22447 22981 22986
= 22322 64
subst 22988 20625 22440 22650 22325
subst 22901 22902 22447 22987 22989
refl 22898
law 22991
subst 22900 21197 22447 22990 22992
+ 1 22322
= 22328 22994
= 22319 1
= 22319 7993
= 22318 1
= 22318 70
refl 22315
law 23000
subst 22999 20625 22440 22650 23001
subst 22998 22473 22340 22507 23002
refl 22316
law 23004
subst 22997 22315 22340 23003 23005
subst 22996 22365 22333 22397 23006
+ 22316 21197
refl 23008
law 23009
subst 22995 22316 22333 23007 23010
subst 22329 22898 22666 22993 23011
subst 22329 22666 22336 22897 23012
subst 22329 22336 22309 22665 23013
subst 22321 21197 17 22327 23014
subst 22314 22316 583 22317 23015
mp 22310 22311 23016
intro 23017
mp 22307 2923 23018
intro 23019
gen 23020
mp 22302 2923 23021
intro 23022
dne 23023
mp 22299 2923 23024
intro 23025
gen 23026
mp 536 22294 23027
intro 23028
dne 23029
mp 550 22288 23030
intro 23031
intro 23032
intro 23033
gen 23034
gen 23035
gen 23036
gen 23037
gen 23038
mp 560 22281 23039
intro 23040
+ 6479 17
* 737 23042
+ 112 23043
= 23044 1
* 1 3888
* 112 112
* 17 23047
* 1 23048
+ 5 7961
+ 23049 23050
+ 23046 23051
+ 16551 23052
+ 64 23053
* 5 23042
+ 23055 112
* 23056 632
+ 23057 17
= 1 23058
= 23058 1
+ 23049 7961
+ 23046 23061
+ 16551 23062
+ 64 23063
+ 23064 5
* 5 4946
* 127 127
* 112 23067
* 5 23068
+ 112 4946
+ 23069 23070
+ 23066 23071
+ 6795 23072
+ 3878 23073
+ 23074 17
= 23075 1
+ 23063 5
+ 64 23077
+ 23073 17
+ 3878 23079
= 23080 3879
= 23079 1
+ 23062 5
+ 16551 23083
+ 23072 17
+ 6795 23085
= 23086 16618
= 23085 1
+ 23061 5
+ 23046 23089
+ 23071 17
+ 23066 23091
+ 23066 1
= 23092 23093
= 23091 1
+ 7961 5
+ 23049 23096
+ 23070 17
+ 23069 23098
+ 23069 1
= 23099 23100
= 23098 1
+ 5 3888
+ 17 23103
+ 112 25
+ 17 113
= 23105 23106
spec 8046 5 8047
spec 23107 3888 23108
+ 17 17266
+ 4946 17
+ 112 23111
= 23112 113
= 4947 7978
spec 15 3888 2923
spec 23114 5 23115
refl 23110
law 23117
subst 23113 17266 23103 23116 23118
+ 23070 1
+ 112 4947
= 23120 23121
spec 16121 3888 16122
spec 23122 5 23123
subst 23102 23110 23104 23119 23124
subst 23102 23104 23050 23109 23125
refl 23097
law 23127
subst 23101 23096 23050 23126 23128
+ 23071 1
+ 23069 23120
= 23130 23131
* 435 435
* 127 23133
* 17 23134
+ 23135 5
+ 23136 1
+ 23135 8
= 23137 23138
all 23139
spec 23 23049 2923
spec 23140 7961 23141
spec 23132 5 23142
subst 23095 23097 23051 23129 23143
refl 23090
law 23145
subst 23094 23089 23051 23144 23146
+ 23072 1
+ 23066 23130
= 23148 23149
* 17 16561
+ 23151 5
+ 23152 1
+ 23151 8
= 23153 23154
all 23155
spec 23 23046 2923
spec 23156 23061 23157
spec 23150 5 23158
subst 23088 23090 23052 23147 23159
refl 23084
law 23161
subst 23087 23083 23052 23160 23162
+ 23073 1
+ 6795 23148
= 23164 23165
spec 16991 23062 16992
spec 23166 5 23167
subst 23082 23084 23053 23163 23168
refl 23078
law 23170
subst 23081 23077 23053 23169 23171
+ 23074 1
+ 3878 23164
= 23173 23174
spec 18162 23063 18163
spec 23175 5 23176
subst 23076 23078 23054 23172 23177
= 23058 42
= 23057 1
+ 23046 17
+ 64 23181
* 23182 7969
+ 23066 112
+ 3878 23184
* 23185 7971
= 23186 1
+ 64 16551
+ 23188 23062
+ 3878 6795
+ 23190 1
+ 3878 16618
= 23191 23192
spec 18162 16551 18163
spec 23193 23062 23194
* 64 7969
* 23181 7969
+ 23196 23197
* 3878 7971
* 23184 7971
+ 23199 23200
= 23201 1
+ 23188 23197
+ 23190 23200
= 23204 23191
= 23200 1
+ 23046 23049
+ 23207 7961
+ 23066 23069
+ 23209 1
+ 23066 23100
= 23210 23211
spec 23156 23049 23157
spec 23212 7961 23213
* 23046 7969
+ 23215 7970
* 23066 7971
+ 23217 7972
= 23218 1
+ 23207 7970
+ 23209 7972
= 23221 23210
refl 23220
law 23223
subst 23222 7970 7961 7989 23224
= 23218 8595
= 23217 1
* 23046 51
* 23046 112
+ 23228 23229
* 23066 51
* 23066 127
+ 23231 23232
= 23233 1
+ 23046 23229
+ 23066 23232
= 23236 23093
= 23232 1
* 3888 112
* 1 23239
* 4946 127
* 5 23241
= 23242 59
* 112 7481
= 9218 23244
spec 6826 112 6827
spec 23245 112 23246
refl 23240
law 23248
subst 23243 23239 23048 23247 23249
* 23066 1
* 5 9218
= 23251 23252
spec 85 3888 7452
spec 23253 112 23254
subst 23238 23240 23049 23250 23255
refl 23235
law 23257
subst 23237 23229 23049 23256 23258
+ 1 23232
= 23233 23260
spec 53 23046 2923
refl 23230
law 23263
subst 23261 23228 23046 23262 23264
subst 23234 23235 23207 23259 23265
* 23066 302
+ 23231 23251
= 23267 23268
* 23151 8
* 23151 5
* 23151 1
+ 23271 23272
= 23270 23273
all 23274
spec 74 23046 2923
spec 23275 51 23276
spec 23269 112 23277
subst 23227 23230 23207 23266 23278
refl 23216
law 23280
subst 23226 23215 23207 23279 23281
subst 23219 23220 23208 23225 23282
* 23184 1
+ 23251 324
= 23284 23285
* 23152 1
+ 23272 59
= 23287 23288
all 23289
spec 80 23046 2923
spec 23290 17 23291
spec 23286 7969 23292
subst 23206 23216 23208 23283 23293
subst 23206 23208 23062 23214 23294
refl 23203
law 23296
subst 23205 23197 23062 23295 23297
+ 1 23200
= 23201 23299
= 23199 1
* 64 51
+ 23302 17214
* 3878 51
+ 23304 6798
= 23305 1
+ 64 17214
+ 3878 6798
= 23308 3879
refl 23307
law 23310
subst 23309 17214 16551 17258 23311
+ 1 6798
= 23305 23313
spec 53 64 2923
refl 23303
law 23316
subst 23314 23302 64 23315 23317
subst 23306 23307 23188 23312 23318
* 3878 302
+ 23304 17254
= 23320 23321
spec 18123 51 18124
spec 23322 112 23323
subst 23301 23303 23188 23319 23324
refl 23198
law 23326
subst 23300 23196 23188 23325 23327
subst 23202 23203 23189 23298 23328
* 23185 1
+ 17254 23284
= 23330 23331
spec 17270 23181 17271
spec 23332 7969 23333
subst 23187 23198 23189 23329 23334
subst 23187 23189 23064 23195 23335
* 23182 369
* 23185 632
= 23338 23330
refl 23337
law 23340
subst 23339 369 7969 8016 23341
= 23057 8251
= 23056 1
+ 64 23046
+ 23345 17
+ 3878 23066
+ 23347 1
+ 3878 23093
= 23348 23349
spec 18162 23046 18163
spec 23350 17 23351
= 23056 8031
= 23055 1
* 1 23103
* 5 25
+ 3878 59
= 23356 23357
spec 73 5 7506
spec 23358 3888 23359
= 23055 59
= 23042 1
= 23042 42
refl 516
law 23364
subst 23363 419 3888 8064 23365
subst 23362 17266 23103 23116 23366
refl 519
law 23368
subst 23361 516 23103 23367 23369
subst 23354 23355 23345 23360 23370
refl 520
law 23372
subst 23353 519 23345 23371 23373
subst 23344 23346 23182 23352 23374
refl 521
law 23376
subst 23343 520 23182 23375 23377
subst 23180 23337 23183 23342 23378
subst 23180 23183 23064 23336 23379
refl 522
law 23381
subst 23179 521 23064 23380 23382
subst 23060 23065 23054 23178 23383
subst 23059 522 23054 23384 23382
+ 23049 23103
+ 23046 23386
+ 16551 23387
+ 64 23388
+ 17 23389
+ 17 4946
+ 23069 23391
+ 23066 23392
+ 6795 23393
+ 3878 23394
+ 112 23395
= 23396 1
+ 17 23388
+ 64 23398
+ 112 23394
+ 3878 23400
= 23401 3879
= 23400 1
+ 17 23387
+ 16551 23404
+ 112 23393
+ 6795 23406
= 23407 16618
= 23406 1
+ 17 23386
+ 23046 23410
+ 112 23392
+ 23066 23412
= 23413 23093
= 23412 1
+ 23049 23104
+ 112 23391
+ 23069 23417
= 23418 23100
refl 23416
law 23420
subst 23419 23104 23050 23109 23421
+ 112 23100
+ 23069 113
= 23423 23424
spec 8046 23049 8047
spec 23425 23103 23426
subst 23415 23416 23051 23422 23427
refl 23411
law 23429
subst 23414 23410 23051 23428 23430
+ 112 23093
+ 23066 113
= 23432 23433
spec 8046 23046 8047
spec 23434 23386 23435
subst 23409 23411 23052 23431 23436
refl 23405
law 23438
subst 23408 23404 23052 23437 23439
+ 112 16618
+ 6795 113
= 23441 23442
spec 8046 16551 8047
spec 23443 23387 23444
subst 23403 23405 23053 23440 23445
refl 23399
law 23447
subst 23402 23398 23053 23446 23448
+ 112 3879
+ 3878 113
= 23450 23451
spec 8046 64 8047
spec 23452 23388 23453
subst 23397 23399 23054 23449 23454
= 23044 113
= 23043 1
+ 1 2749
+ 51 23458
* 23459 23103
+ 5 6492
+ 51 23461
* 23462 23391
= 23463 1
+ 16551 23207
+ 64 23465
+ 23103 23466
+ 6795 23209
+ 3878 23468
+ 23391 23469
= 23470 1
+ 23049 3888
+ 23046 23472
+ 16551 23473
+ 64 23474
+ 5 23475
+ 23069 4946
+ 23066 23477
+ 6795 23478
+ 3878 23479
+ 17 23480
= 23481 1
+ 5 23474
+ 64 23483
+ 17 23479
+ 3878 23485
= 23486 3879
= 23485 1
+ 5 23473
+ 16551 23489
+ 17 23478
+ 6795 23491
= 23492 16618
= 23491 1
+ 5 23472
+ 23046 23495
+ 17 23477
+ 23066 23497
= 23498 23093
+ 17 23100
+ 23069 25
= 23500 23501
spec 22697 23049 22698
spec 23502 3888 23503
refl 23496
law 23505
subst 23499 23495 23386 23504 23506
+ 17 23093
+ 23066 25
= 23508 23509
spec 22697 23046 22698
spec 23510 23472 23511
subst 23494 23496 23387 23507 23512
refl 23490
law 23514
subst 23493 23489 23387 23513 23515
+ 17 16618
+ 6795 25
= 23517 23518
spec 22697 16551 22698
spec 23519 23473 23520
subst 23488 23490 23388 23516 23521
refl 23484
law 23523
subst 23487 23483 23388 23522 23524
+ 17 3879
+ 3878 25
= 23526 23527
spec 22697 64 22698
spec 23528 23474 23529
subst 23482 23484 23389 23525 23530
+ 3888 23466
+ 5 23532
+ 4946 23469
+ 17 23534
= 23535 25
= 23534 1
+ 3888 23465
+ 64 23538
+ 4946 23468
+ 3878 23540
= 23541 3879
= 23540 1
+ 3888 23207
+ 16551 23544
+ 4946 23209
+ 6795 23546
= 23547 16618
= 23546 1
+ 3888 23049
+ 23046 23550
+ 4946 23069
+ 23066 23552
= 23553 23093
spec 23114 23049 23115
refl 23551
law 23556
subst 23554 23550 23472 23555 23557
+ 4946 23093
+ 23066 4947
= 23559 23560
+ 16561 8
+ 16561 1
+ 5 23563
= 23562 23564
all 23565
spec 34 3888 2923
spec 23566 23046 23567
spec 23561 23049 23568
subst 23549 23551 23473 23558 23569
refl 23545
law 23571
subst 23548 23544 23473 23570 23572
+ 4946 16618
+ 6795 4947
= 23574 23575
spec 23566 16551 23567
spec 23576 23207 23577
subst 23543 23545 23474 23573 23578
refl 23539
law 23580
subst 23542 23538 23474 23579 23581
+ 4946 3879
+ 3878 4947
= 23583 23584
spec 23566 64 23567
spec 23585 23465 23586
subst 23537 23539 23475 23582 23587
refl 23533
law 23589
subst 23536 23532 23475 23588 23590
+ 23391 1
+ 17 4947
= 23592 23593
spec 8580 3888 8581
spec 23594 23466 23595
subst 23471 23533 23476 23591 23596
subst 23471 23476 23389 23531 23597
* 51 23103
* 23458 23103
+ 23599 23600
* 51 23391
* 23461 23391
+ 23602 23603
= 23604 1
+ 23103 23600
+ 23391 23603
= 23607 23592
= 23603 1
+ 16551 23049
+ 23345 23610
+ 6795 23069
+ 23347 23612
= 23613 1
+ 23046 23610
+ 64 23615
+ 23066 23612
+ 3878 23617
= 23618 3879
+ 23066 16618
+ 6795 23093
= 23620 23621
+ 23151 1
+ 5 23623
= 23154 23624
all 23625
spec 34 23046 2923
spec 23626 16551 23627
spec 23622 23049 23628
refl 23616
law 23630
subst 23619 23615 23465 23629 23631
spec 23350 23610 23351
subst 23614 23616 23466 23632 23633
* 2749 23103
+ 23355 23635
* 5 23391
* 6492 23391
+ 23637 23638
= 23639 1
+ 23345 23635
+ 23347 23638
= 23642 23348
= 23638 1
* 2749 5
* 2749 3888
+ 23645 23646
* 6492 4946
+ 6849 23648
= 23649 1
+ 16551 23646
+ 6795 23648
= 23652 16618
= 23648 1
* 112 3888
* 1 23655
* 127 4946
* 5 23657
= 23658 59
= 23657 1
* 419 112
* 6479 127
= 23662 5666
refl 23661
law 23664
subst 23663 419 3888 8064 23665
= 1 23662
* 6479 1
* 127 324
= 23668 23669
spec 17037 17 17038
spec 23670 112 23671
subst 23667 23661 23655 23672 23665
subst 23660 23661 23239 23666 23673
subst 23660 23239 23048 23247 23674
refl 23656
law 23676
subst 23659 23655 23048 23675 23677
* 6492 1
* 5 7481
= 23679 23680
spec 85 112 7452
spec 23681 3888 23682
subst 23654 23656 23049 23678 23683
refl 23651
law 23685
subst 23653 23646 23049 23684 23686
+ 1 23648
= 23649 23688
= 6849 1
* 1 148
= 6839 59
spec 8062 5 8063
refl 23691
law 23694
subst 23692 148 2812 23693 23695
spec 23681 5 23682
subst 23690 23691 16551 23696 23697
refl 23647
law 23699
subst 23689 23645 16551 23698 23700
subst 23650 23651 23610 23687 23701
* 6492 25
+ 6849 23679
= 23703 23704
* 6497 8
* 6497 5
+ 23707 6850
= 23706 23708
all 23709
spec 74 2749 2923
spec 23710 5 23711
spec 23705 3888 23712
subst 23644 23647 23610 23702 23713
refl 23641
law 23715
subst 23643 23635 23610 23714 23716
+ 1 23638
= 23639 23718
refl 23636
law 23720
subst 23719 23355 23345 23360 23721
subst 23640 23641 23611 23717 23722
* 23461 1
+ 59 23679
= 23724 23725
spec 79 2749 8071
spec 23726 23103 23727
subst 23609 23636 23611 23723 23728
subst 23609 23611 23466 23634 23729
refl 23606
law 23731
subst 23608 23600 23466 23730 23732
+ 1 23603
= 23604 23734
= 23602 1
* 51 3888
+ 233 23737
* 51 4946
+ 5932 23739
= 23740 1
+ 5 23737
+ 17 23739
= 23743 25
spec 56 3888 2923
refl 23742
law 23746
subst 23744 23737 3888 23745 23747
+ 1 23739
= 23740 23749
refl 23738
law 23751
subst 23750 233 5 17337 23752
subst 23741 23742 23103 23748 23753
* 51 25
+ 5932 55
= 23755 23756
spec 17193 5 17194
spec 23757 3888 23758
subst 23736 23738 23103 23754 23759
refl 23601
law 23761
subst 23735 23599 23103 23760 23762
subst 23605 23606 23467 23733 23763
* 23462 1
+ 55 23724
= 23765 23766
spec 7598 23458 7599
spec 23767 23103 23768
subst 23464 23601 23467 23764 23769
subst 23464 23467 23389 23598 23770
* 23459 516
* 23462 23042
= 23773 23765
refl 23772
law 23775
subst 23774 516 23103 23367 23776
* 1 23042
= 23043 23778
= 737 1
+ 23458 51
+ 23461 51
= 23782 1
+ 51 2749
+ 1 23784
spec 8100 2749 8102
+ 2749 51
+ 1 23787
+ 6492 51
+ 5 23789
= 23790 8
+ 6492 1
+ 1 6492
= 23792 23793
spec 15 2749 2923
spec 23794 51 23795
refl 23788
law 23797
subst 23791 23787 23784 23796 23798
+ 23461 1
+ 5 23792
= 23800 23801
spec 22 2749 8112
spec 23802 51 23803
subst 23783 23788 23785 23799 23804
subst 23783 23785 23459 23786 23805
s 23458
= 1 23782
+ 23458 0
s 23809
+ 23461 0
s 23811
= 23812 193
add0 23458
law 23814
refl 23810
law 23816
subst 23813 23809 23458 23815 23817
addS 23458 0
law 23819
subst 23783 23810 23807 23818 23820
refl 23781
law 23822
subst 23808 23781 23807 23821 23823
= 737 193
= 639 1
* 7969 1
* 7971 5
= 23828 1
+ 55 324
+ 233 6822
= 23831 1
+ 1 324
+ 5 6822
= 23834 8
spec 8062 1 8063
refl 23833
law 23837
subst 23835 324 2749 23836 23838
+ 1 6822
= 23831 23840
refl 23830
law 23842
subst 23841 55 1 17707 23843
subst 23832 23833 23458 23839 23844
* 7971 1
+ 55 7481
= 23846 23847
spec 7598 112 7599
spec 23848 1 23849
subst 23829 23830 23458 23845 23850
= 639 64
refl 374
law 23853
subst 23852 369 7969 8016 23854
subst 23826 23827 23458 23851 23855
refl 515
law 23857
subst 23825 374 23458 23856 23858
subst 23780 23807 23781 23824 23859
subst 23780 23781 23459 23806 23860
refl 517
law 23862
subst 23779 515 23459 23861 23863
subst 23457 23772 23460 23777 23864
subst 23457 23460 23389 23771 23865
refl 518
law 23867
subst 23456 517 23389 23866 23868
subst 23045 23390 23054 23455 23869
subst 23045 23054 522 23385 23870
gen 23871
gen 23872
gen 23873
gen 23874
mp 527 23041 23875
intro 23876
imp 494 21903
all 23878
imp 23879 89
all 23880
imp 23881 89
imp 204 23882
all 23883
spec 23883 1 2923
spec 92 1 2923
mp 92 23885 23886
intro 23887
imp 373 21903
all 23889
imp 23890 89
all 23891
imp 23892 89
imp 450 23893
imp 23883 23894
all 23895
imp 1230 505
all 23897
imp 23898 89
all 23899
imp 23900 89
imp 97 23901
ind 23883
* 6 112
s 23904
* 23905 1
* 253 0
s 23907
= 23906 23908
imp 23909 89
all 23910
imp 23911 89
imp 1230 23912
all 23913
spec 23899 0 2923
spec 181 1 2923
imp 97 186
imp 251 23917
all 19475
spec 125 193 2923
spec 23919 0 23920
spec 23918 1 23921
mp 1230 23922 2923
mp 97 23923 13511
mp 180 23916 23924
intro 23925
dne 23926
intro 23927
gen 23928
mp 23914 23915 23929
intro 23930
intro 23931
mp 23902 23903 23932
spec 21156 5 21157
mp 102 23934 21159
mp 450 23935 2923
mp 204 2923 23936
* 20660 17
s 23938
= 21913 23939
imp 23940 89
all 23941
imp 23942 89
imp 14584 23943
all 23944
imp 23945 89
all 23946
imp 23947 89
* 455 5
= 23949 22077
imp 23950 89
all 23951
imp 23952 89
imp 23953 89
all 23954
* 585 5
= 23956 22088
imp 23957 89
all 23958
imp 23959 89
imp 23960 89
all 23961
imp 23962 89
imp 14547 23963
imp 14380 23964
imp 20658 23965
imp 20651 23966
imp 7946 20708
imp 315 23968
all 23969
* 756 5
s 22113
= 23971 23972
imp 23973 89
all 23974
imp 23975 89
imp 23976 89
all 23977
imp 23978 89
imp 450 23979
imp 13246 23980
imp 23970 23981
imp 20704 23982
all 23983
= 302 590
imp 23985 89
all 23986
imp 23987 89
= 59 761
imp 23989 89
all 23990
imp 23991 89
imp 434 23992
imp 315 23993
all 23994
* 789 5
* 19990 1
s 23997
= 23996 23998
imp 23999 89
all 24000
imp 24001 89
imp 24002 89
all 24003
imp 24004 89
imp 450 24005
imp 446 24006
imp 23995 24007
imp 23988 24008
all 24009
all 24010
spec 471 112 2923
spec 24011 17 24012
spec 23984 17 24013
spec 23967 5 24014
mp 430 24015 2923
mp 442 24016 2923
mp 12898 24017 12919
mp 811 24018 2923
= 7 634
imp 24020 89
all 24021
imp 24022 89
* 22217 17
s 24024
= 22249 24025
imp 24026 89
all 24027
imp 24028 89
imp 24023 24029
all 24030
imp 24031 89
all 24032
imp 24033 89
= 7 844
imp 24035 89
all 24036
imp 24037 89
* 20909 1
* 20940 17
s 24040
= 24039 24041
imp 24042 89
all 24043
imp 24044 89
imp 24038 24045
all 24046
imp 24047 89
all 24048
imp 24049 89
* 127 24025
+ 24051 17
* 22217 24052
s 24053
= 22249 24054
imp 24055 89
all 24056
imp 24057 89
imp 24023 24058
all 24059
* 17 22077
+ 24061 1
spec 24048 24062 2923
* 789 1
= 24064 5
imp 24065 89
all 24066
imp 24067 89
s 22322
* 21962 24069
* 112 24069
+ 24071 5
* 20660 24072
s 24073
= 1 24054
* 22217 1
s 24076
* 127 24077
+ 24078 1
* 22217 24079
s 24080
* 22219 24077
= 24081 24082
* 20940 1
s 24084
* 5 24085
+ 24086 1
* 20940 24087
s 24088
* 20940 5
s 24090
* 24091 24085
= 24089 24092
all 24093
spec 482 20660 2923
spec 24094 112 24095
spec 24083 5 24096
refl 24074
law 24098
subst 24075 24074 24070 24097 24099
imp 5143 89
* 22219 24025
= 22249 24102
imp 24103 89
all 24104
imp 24105 89
* 20940 435
s 24107
= 24064 24108
imp 24109 89
all 24110
imp 24111 89
* 24108 5
= 24064 24113
imp 24114 89
all 24115
imp 24116 89
imp 24112 24117
= 22169 17
imp 24119 89
all 24120
imp 24121 89
= 22169 69
imp 24123 89
all 24124
imp 24125 89
imp 24122 24126
all 24127
* 193 583
s 24129
spec 335 24130 2923
spec 24128 21962 24131
spec 24118 24069 24132
= 7 435
imp 24134 89
all 24135
imp 24136 89
= 24039 24108
imp 24138 89
all 24139
imp 24140 89
imp 22246 24141
spec 24142 1 2923
spec 209 127 21857
spec 338 1 2923
spec 337 127 24145
mp 24023 24146 2923
mp 8785 24144 24147
mp 24101 24148 2923
mp 24137 24143 24149
mp 22253 24133 24150
mp 24106 2923 24151
intro 24152
* 20940 112
s 24154
* 24108 24155
= 24039 24156
imp 24157 89
all 24158
imp 24159 89
subst 3692 1 127 2923 3712
* 844 761
s 24162
* 24163 1
= 24164 5
imp 24165 89
all 24166
imp 24167 89
* 24069 21962
= 1 24102
* 22219 1
* 1 22219
= 24171 24172
spec 66 21962 2923
spec 24173 24069 24174
refl 24070
law 24176
subst 24170 24070 24169 24175 24177
* 19960 1
= 24179 24025
imp 24180 89
all 24181
imp 24182 89
= 24164 24155
imp 24184 89
all 24185
imp 24186 89
* 24155 5
= 24164 24188
imp 24189 89
all 24190
imp 24191 89
imp 24187 24192
* 938 794
s 24194
* 24195 1
= 24196 17
imp 24197 89
all 24198
imp 24199 89
= 24196 69
imp 24201 89
all 24202
imp 24203 89
imp 24200 24204
all 24205
spec 335 19931 2923
spec 24206 24069 24207
spec 24193 21962 24208
* 19931 17
= 24210 24069
spec 24181 17 2923
mp 24211 24212 2923
intro 24213
mp 24183 24209 24214
subst 24168 24169 24070 24178 24215
subst 24160 127 1 24161 24216
mp 24106 2923 24217
intro 24218
mp 24101 24153 24219
intro 24220
dne 24221
subst 24068 24070 24074 24100 24222
intro 24223
gen 24224
mp 24060 24063 24225
intro 24226
mp 24050 2923 24227
intro 24228
gen 24229
mp 23952 2923 24230
intro 24231
dne 24232
mp 24034 2923 24233
intro 24234
gen 24235
mp 23955 24019 24236
intro 24237
dne 24238
mp 23948 2923 24239
intro 24240
gen 24241
mp 23881 23937 24242
intro 24243
dne 24244
intro 24245
intro 24246
gen 24247
mp 23896 23933 24248
mp 23884 23888 24249
intro 24250
intro 24251
gen 24252
gen 24253
mp 514 23877 24254
intro 24255
s 148
* 17 24257
+ 24258 5
* 112 24259
s 24260
= 24261 1
* 17 17
* 5 24263
* 1 24264
+ 7429 3878
+ 24265 24266
+ 51 24267
s 419
* 24269 24257
= 1 24270
= 24270 1
+ 51 3878
+ 51 7429
* 24273 24274
+ 51 3888
+ 51 2812
* 24276 24277
= 24278 1
+ 24265 3878
+ 24274 24280
* 5 23048
+ 24282 3888
+ 24277 24283
= 24284 1
+ 7429 24280
+ 51 24286
+ 2812 24283
+ 51 24288
= 24289 302
+ 24282 1
+ 2812 24291
+ 24282 7445
= 24292 24293
+ 6794 8
+ 5 8575
= 24295 24296
all 24297
spec 34 7429 2923
spec 24298 24265 24299
spec 24294 3878 24300
refl 24287
law 24302
subst 24290 24286 24267 24301 24303
+ 24277 1
+ 51 7445
= 24305 24306
spec 10165 7429 10166
spec 24307 24280 24308
subst 24285 24287 24268 24304 24309
* 51 24274
* 3878 24274
+ 24311 24312
* 51 24277
* 3888 24277
+ 24314 24315
= 24316 1
+ 24274 24312
+ 24277 24315
= 24319 24305
= 24315 1
+ 3878 24265
+ 1 3888
= 3893 24323
spec 15 3878 2923
spec 24324 24265 24325
* 3878 7429
+ 23304 24327
* 3888 51
* 3888 2812
+ 24329 24330
= 24331 1
+ 3878 24327
+ 3888 24330
= 24334 3893
= 24330 1
* 1 24263
* 5 24337
* 5 23047
* 17 24339
= 24340 1
* 64 24263
spec 17256 24263 17257
* 59 24263
* 69 23047
* 1 23047
= 24345 24346
refl 24344
law 24348
subst 24347 59 64 17292 24349
= 1 24345
spec 84 24263 17297
subst 24351 24344 24338 24352 24349
subst 24341 24344 24342 24350 24353
subst 24341 24342 24265 24343 24354
* 17 7429
* 5 24356
* 112 2812
* 17 24358
= 24359 70
= 24358 1
* 7429 17
spec 7451 17 7453
* 70 17
* 148 112
= 24365 2749
refl 24364
law 24367
subst 24366 70 7429 7458 24368
= 1 24365
spec 6804 17 7463
subst 24370 24364 24356 24371 24368
subst 24361 24364 24362 24369 24372
subst 24361 24362 24337 24363 24373
refl 24357
law 24375
subst 24360 24356 24337 24374 24376
spec 6801 7429 6807
subst 24336 24357 24338 24377 24378
subst 24336 24338 24265 24355 24379
refl 24333
law 24381
subst 24335 24327 24265 24380 24382
+ 1 24330
= 24331 24384
spec 53 3878 2923
refl 24328
law 24387
subst 24385 23304 3878 24386 24388
subst 24332 24333 24322 24383 24389
* 3888 302
+ 24329 6799
= 24391 24392
* 4946 8
* 4946 5
+ 24395 9218
= 24394 24396
all 24397
spec 74 3878 2923
spec 24398 51 24399
spec 24393 7429 24400
subst 24321 24328 24322 24390 24401
subst 24321 24322 24280 24326 24402
refl 24318
law 24404
subst 24320 24312 24280 24403 24405
+ 1 24315
= 24316 24407
= 24314 1
* 51 7429
+ 12334 24410
* 51 2812
+ 12334 24412
= 24413 1
+ 51 24410
+ 51 24412
= 24416 302
spec 56 7429 2923
refl 24415
law 24419
subst 24417 24410 7429 24418 24420
+ 1 24412
= 24413 24422
refl 24411
law 24424
subst 24423 12334 51 12416 24425
subst 24414 24415 24274 24421 24426
* 51 302
+ 12334 55
= 24428 24429
spec 17193 51 17194
spec 24430 7429 24431
subst 24409 24411 24274 24427 24432
refl 24313
law 24434
subst 24408 24311 24274 24433 24435
subst 24317 24318 24281 24406 24436
* 24276 1
+ 55 6799
= 24438 24439
spec 7598 3878 7599
spec 24440 24274 24441
subst 24279 24313 24281 24437 24442
subst 24279 24281 24268 24310 24443
* 24273 473
* 24276 24257
= 24446 24438
= 24257 1
+ 7429 51
+ 1 2812
= 7445 24450
spec 15 7429 2923
spec 24451 51 24452
s 7429
+ 2812 51
= 1 24455
= 24455 1
+ 7429 0
s 24458
+ 2812 0
s 24460
= 24461 193
add0 7429
law 24463
refl 24459
law 24465
subst 24462 24458 7429 24464 24466
addS 7429 0
law 24468
subst 24457 24459 24454 24467 24469
refl 24449
law 24471
subst 24456 24449 24454 24470 24472
= 24257 193
refl 473
law 24475
subst 24474 70 7429 7458 24476
subst 24448 24454 24449 24473 24477
subst 24448 24449 24274 24453 24478
refl 24445
law 24480
subst 24447 473 24274 24479 24481
* 1 24257
= 24270 24483
= 24269 1
+ 3878 51
spec 24324 51 24325
s 3878
+ 3888 51
= 1 24489
= 24489 1
+ 3878 0
s 24492
+ 3888 0
s 24494
= 24495 193
add0 3878
law 24497
refl 24493
law 24499
subst 24496 24492 3878 24498 24500
addS 3878 0
law 24502
subst 24491 24493 24488 24501 24503
refl 24486
law 24505
subst 24490 24486 24488 24504 24506
= 24269 193
refl 478
law 24509
subst 24508 69 3878 6814 24510
subst 24485 24488 24486 24507 24511
subst 24485 24486 24273 24487 24512
refl 479
law 24514
subst 24484 478 24273 24513 24515
subst 24272 24445 24275 24482 24516
subst 24272 24275 24268 24444 24517
subst 24271 479 24268 24518 24515
+ 24267 51
+ 2812 3888
+ 24282 24521
+ 24522 51
= 24523 1
+ 51 24266
+ 24265 24525
+ 24282 302
+ 51 24291
= 24527 24528
* 17 23068
+ 24530 8
+ 24530 1
+ 5 24532
= 24531 24533
all 24534
spec 34 24265 2923
spec 24535 51 24536
spec 24529 24266 24537
+ 24266 51
+ 24265 24539
+ 24521 51
+ 24282 24541
= 24542 24291
= 24541 1
+ 7429 24273
+ 2812 302
= 24546 24306
spec 24298 51 24299
spec 24547 3878 24548
+ 7429 24486
+ 2812 24489
= 24551 7445
refl 24550
law 24553
subst 24552 24486 24273 24487 24554
+ 24521 1
+ 2812 3893
= 24556 24557
+ 6794 5
+ 24559 1
= 24560 24295
all 24561
spec 23 7429 2923
spec 24562 3878 24563
spec 24558 51 24564
subst 24544 24550 24545 24555 24565
subst 24544 24545 24525 24549 24566
refl 24540
law 24568
subst 24543 24539 24525 24567 24569
+ 24522 1
+ 24282 24556
= 24571 24572
+ 24530 5
+ 24574 1
= 24575 24531
all 24576
spec 23 24265 2923
spec 24577 24266 24578
spec 24573 51 24579
subst 24524 24540 24526 24570 24580
subst 24524 24526 24268 24538 24581
s 24267
= 1 24523
+ 24267 0
s 24585
+ 24522 0
s 24587
= 24588 193
add0 24267
law 24590
refl 24586
law 24592
subst 24589 24585 24267 24591 24593
addS 24267 0
law 24595
subst 24524 24586 24583 24594 24596
refl 24520
law 24598
subst 24584 24520 24583 24597 24599
= 24261 193
= 24260 1
* 1 3878
+ 24603 5
+ 1 24604
* 17 24605
* 5 3888
+ 24607 17
+ 5 24608
* 112 24609
= 24610 1
* 17 24604
+ 70 24612
* 112 24608
+ 148 24614
= 24615 1
+ 7429 24612
+ 2812 24614
= 24618 7445
= 24614 1
* 17 24603
+ 24621 69
* 112 24607
+ 24623 419
= 24624 1
+ 24265 69
+ 24282 419
= 24627 24291
refl 24626
law 24629
subst 24628 69 3878 6814 24630
+ 1 419
= 24624 24632
= 24623 1
* 17 3878
* 1 24635
* 5 23655
= 24637 59
= 23655 1
* 3878 17
spec 6801 17 6807
* 69 17
= 23661 2749
refl 24642
law 24644
subst 24643 69 3878 6814 24645
= 1 23661
spec 6821 17 6828
subst 24647 24642 24635 24648 24645
subst 24639 24642 24640 24646 24649
subst 24639 24640 24264 24641 24650
refl 24636
law 24652
subst 24638 24635 24264 24651 24653
* 7429 3878
spec 7451 3878 7453
* 70 3878
* 148 3888
= 24658 23046
refl 24657
law 24660
subst 24659 70 7429 7458 24661
= 1 24658
spec 6804 3878 7463
subst 24663 24657 24621 24664 24661
subst 24634 24657 24655 24662 24665
subst 24634 24655 24636 24656 24666
subst 24634 24636 24265 24654 24667
refl 24622
law 24669
subst 24633 24621 24265 24668 24670
subst 24625 24626 24280 24631 24671
+ 24607 1
* 112 24673
+ 24623 324
= 24674 24675
spec 7484 24603 7485
spec 24676 5 24677
subst 24620 24622 24280 24672 24678
refl 24617
law 24680
subst 24619 24612 24280 24679 24681
+ 1 24614
= 24615 24683
refl 24613
law 24685
subst 24684 70 7429 7458 24686
subst 24616 24617 24286 24682 24687
spec 7479 24604 7486
subst 24611 24613 24286 24688 24689
subst 24611 24286 24267 24301 24690
= 24260 324
= 24259 1
+ 24604 1
+ 24608 5
= 24695 1
+ 24603 13
+ 24607 8
+ 5 24673
= 24698 24699
* 17 4946
+ 24701 8
+ 24701 1
+ 5 24703
= 24702 24704
all 24705
spec 34 24603 2923
spec 24706 1 24707
spec 24700 5 24708
+ 24603 8
+ 24607 18
= 24711 24673
refl 24710
law 24713
subst 24712 8 13 22655 24714
+ 24608 1
+ 24607 25
= 24716 24717
+ 24701 5
+ 24719 1
= 24720 24702
all 24721
spec 23 24603 2923
spec 24722 5 24723
spec 24718 1 24724
subst 24696 24710 24697 24715 24725
subst 24696 24697 24605 24709 24726
= 24259 13
= 24258 1
* 5 24274
* 17 24277
= 24731 1
+ 5 24603
spec 21876 24603 21877
* 5 7429
+ 7495 24735
* 17 2812
+ 7974 24737
= 24738 1
+ 5 24735
+ 17 24737
= 24741 25
= 24737 1
* 64 17
spec 17256 17 17257
* 59 17
* 69 112
= 24747 2749
refl 24746
law 24749
subst 24748 59 64 17292 24750
= 1 24747
spec 84 17 17297
subst 24752 24746 24735 24753 24750
subst 24743 24746 24744 24751 24754
subst 24743 24744 24603 24745 24755
refl 24740
law 24757
subst 24742 24735 24603 24756 24758
+ 1 24737
= 24738 24760
refl 24736
law 24762
subst 24761 7495 5 8602 24763
subst 24739 24740 24733 24759 24764
spec 8608 7429 8611
subst 24732 24736 24733 24765 24766
subst 24732 24733 24604 24734 24767
= 24258 70
refl 474
law 24770
subst 24769 473 24274 24479 24771
subst 24729 24730 24604 24768 24772
refl 475
law 24774
subst 24728 474 24604 24773 24775
subst 24693 24694 24605 24727 24776
refl 476
law 24778
subst 24692 475 24605 24777 24779
subst 24602 24606 24267 24691 24780
refl 477
law 24782
subst 24601 476 24267 24781 24783
subst 24262 24583 24520 24600 24784
subst 24262 24520 24268 24582 24785
subst 24262 24268 479 24519 24786
gen 24787
gen 24788
gen 24789
mp 483 24256 24790
intro 24791
* 11745 5
* 19931 1
s 24794
= 24793 24795
imp 24796 89
all 24797
imp 24798 89
imp 24799 89
all 24800
imp 24801 89
= 58 435
imp 24803 89
all 24804
spec 20657 193 2923
spec 306 1 2923
mp 306 24806 24807
imp 706 186
imp 20535 24809
spec 23919 17 23920
spec 24810 112 24811
+ 193 5
= 24813 17
spec 492 5 2923
+ 6 17
= 24816 1
+ 51 13
+ 168 5
= 1 24819
= 24819 1
+ 11205 5
= 24822 1
+ 51 18
= 24824 302
refl 8099
law 24826
subst 24825 8 13 22655 24827
+ 11205 1
+ 51 25
= 24829 24830
spec 10165 5 10166
spec 24831 1 24832
subst 24823 8099 24818 24828 24833
= 24819 13
= 168 1
+ 5 51
spec 21876 51 21877
= 1 11210
= 11210 1
s 11299
= 11215 193
refl 24841
law 24843
subst 24842 11299 5 14940 24844
addS 5 0
law 24846
subst 24840 24841 6 24845 24847
refl 24837
law 24849
subst 24839 24837 6 24848 24850
subst 24836 24837 7594 24838 24851
refl 7
law 24853
subst 24835 6 7594 24852 24854
subst 24821 10163 24818 24834 24855
subst 24820 7 24818 24856 24854
+ 302 5
spec 10165 1 10166
spec 10164 5 24859
= 24816 42
= 6 1
spec 14 51 6330
= 1 24837
= 24837 1
s 11291
= 24841 193
refl 24866
law 24868
subst 24867 11291 1 11306 24869
addS 1 0
law 24871
subst 24865 24866 193 24870 24872
refl 12442
law 24874
subst 24864 12442 193 24873 24875
subst 24862 12442 302 24863 24876
refl 24813
law 24878
subst 24861 193 302 24877 24879
subst 24817 24858 24818 24860 24880
subst 24817 24818 7 24857 24881
subst 24817 7 17 2923 24882
mp 24814 24815 24883
intro 24884
mp 494 24812 24885
mp 1770 24886 2923
mp 14547 24808 24887
* 20799 5
s 24179
= 24889 24890
imp 24891 89
all 24892
imp 24893 89
imp 24894 89
all 24895
imp 24896 89
* 11745 1
* 11744 11744
* 11744 24899
s 24900
= 24898 24901
imp 24902 89
all 24903
= 302 11744
imp 24905 89
all 24906
imp 24907 89
spec 417 451 2923
spec 15298 435 15299
mp 15288 24910 15301
mp 20704 24911 2923
mp 24908 24909 24912
* 634 761
s 24914
* 24915 5
s 24164
= 24916 24917
imp 24918 89
all 24919
imp 24920 89
imp 24921 89
all 24922
imp 24923 89
* 632 20798
* 7926 24925
+ 24926 5
* 20799 24927
= 24928 24890
imp 24929 89
all 24930
imp 24931 89
* 369 11744
* 2471 24933
+ 24934 1
spec 24922 24935 2923
* 11745 24935
* 19931 24934
s 24938
= 24937 24939
spec 24930 24934 2923
= 24928 1
* 11745 24934
+ 24943 24898
* 20799 24926
+ 24945 24889
= 24946 1
+ 24943 24901
* 20798 20798
* 20798 24949
s 24950
+ 24945 24951
= 24952 1
* 584 24934
s 24954
+ 24943 24955
* 19869 24926
s 24957
+ 24945 24958
= 24959 1
+ 11745 584
* 24961 24934
s 24962
+ 20799 19869
* 24964 24926
s 24965
* 1 24926
s 24967
= 24966 24968
= 1 19960
= 19960 1
+ 369 168
* 24972 583
s 24973
+ 632 369
* 24975 590
s 24976
= 24977 1
+ 11744 584
s 24979
= 1 24964
+ 20799 1
+ 20798 1
s 24983
= 24982 24984
spec 11 11744 2923
spec 24985 584 24986
refl 24961
law 24988
subst 24981 24961 24980 24987 24989
= 24977 193
* 24975 1
+ 642 374
= 24992 24993
+ 634 5
* 24995 1
+ 15429 59
= 24996 24997
all 24998
spec 80 369 2923
spec 24999 168 25000
spec 24994 583 25001
refl 24974
law 25003
subst 24991 24973 24979 25002 25004
subst 24978 24980 24961 24990 25005
s 5148
= 19960 25007
s 1455
= 1 24975
addS 369 17
law 25011
refl 24972
law 25013
subst 25010 24972 25009 25012 25014
= 634 193
+ 632 112
= 1 25017
refl 1455
law 25019
subst 25018 1455 127 2923 25020
refl 632
law 25022
subst 25016 127 1455 25021 25023
subst 22625 25009 24972 25015 25024
refl 19931
law 25026
subst 25008 632 24972 25025 25027
subst 24971 24974 24961 25006 25028
subst 24970 19931 24961 25029 25027
refl 24963
law 25031
subst 24969 24961 19931 25030 25032
+ 24943 24954
s 25034
+ 24945 24957
s 25036
= 25037 193
= 1 24965
* 24964 1
* 20799 1
* 19869 1
+ 25041 25042
= 25040 25043
+ 24915 5
* 25045 1
* 24915 1
+ 25047 59
= 25046 25048
all 25049
spec 80 11745 2923
spec 25050 584 25051
spec 25044 24934 25052
refl 24962
law 25054
subst 25039 24962 25034 25053 25055
refl 25035
law 25057
subst 25038 25034 24962 25056 25058
addS 24943 24954
law 25060
subst 24960 25035 24963 25059 25061
subst 24960 24963 24939 25033 25062
+ 24945 193
= 24952 25064
= 1 24957
= 24957 1
* 168 2471
* 583 24933
* 25068 25069
* 590 24925
* 1 25071
= 25072 24950
* 369 7926
= 1 25074
= 25074 1
* 369 267
* 632 19612
= 25078 642
refl 25077
law 25080
subst 25079 267 583 2923 25081
+ 24607 2812
+ 3878 25083
+ 5 25084
= 1 25078
= 25078 1
+ 5 3878
* 7969 25088
* 7971 7961
= 25090 1
+ 25088 25083
+ 7961 1
+ 17 3893
= 25093 25094
spec 8580 3878 8581
spec 25095 25083 25096
* 51 25088
* 112 25088
+ 25098 25099
* 51 7961
* 127 7961
+ 25101 25102
= 25103 1
+ 25088 25099
+ 7961 25102
= 25106 25093
= 25102 1
+ 2812 24607
= 8575 8600
spec 15 2812 2923
spec 25110 24607 25111
* 112 3878
+ 148 25113
* 127 3888
+ 146 25115
= 25116 1
+ 2812 25113
+ 6794 25115
= 25119 8575
= 25115 1
* 5 419
* 17 6479
= 25123 70
refl 25122
law 25125
subst 25124 419 3888 8064 25126
* 2812 17
* 6794 1
* 17 7481
= 25129 25130
spec 6805 112 6806
spec 25131 17 25132
* 148 17
* 146 112
= 25135 2749
refl 25134
law 25137
subst 25136 148 2812 23693 25138
= 1 25135
* 146 1
* 127 70
= 25141 25142
spec 17037 5 17038
spec 25143 17 25144
subst 25140 25134 25113 25145 25138
subst 25121 25134 25128 25139 25146
subst 25121 25128 25122 25133 25147
subst 25121 25122 24607 25127 25148
refl 25118
law 25150
subst 25120 25113 24607 25149 25151
+ 1 25115
= 25116 25153
refl 25114
law 25155
subst 25154 148 2812 23693 25156
subst 25117 25118 25109 25152 25157
* 127 25
+ 146 7481
= 25159 25160
* 435 8
+ 8972 6496
= 25162 25163
all 25164
spec 74 112 2923
spec 25165 5 25166
spec 25161 3878 25167
subst 25108 25114 25109 25158 25168
subst 25108 25109 25083 25112 25169
refl 25105
law 25171
subst 25107 25099 25083 25170 25172
+ 1 25102
= 25103 25174
= 25101 1
* 51 3878
+ 233 25177
+ 5932 23737
= 25179 1
+ 5 25177
+ 17 23737
= 25182 25
spec 56 3878 2923
refl 25181
law 25185
subst 25183 25177 3878 25184 25186
+ 1 23737
= 25179 25188
refl 25178
law 25190
subst 25189 233 5 17337 25191
subst 25180 25181 25088 25187 25192
spec 23757 3878 23758
subst 25176 25178 25088 25193 25194
refl 25100
law 25196
subst 25175 25098 25088 25195 25197
subst 25104 25105 25092 25173 25198
spec 23848 25088 23849
subst 25091 25100 25092 25199 25200
subst 25091 25092 25085 25097 25201
* 7969 267
* 7971 19612
= 25204 23846
= 19612 1
* 11205 5
* 7969 17
= 25208 1
+ 233 69
+ 5932 419
= 25211 1
+ 5 69
+ 17 419
= 25214 25
refl 25213
law 25216
subst 25215 69 3878 6814 25217
= 25211 24632
refl 25210
law 25220
subst 25219 233 5 17337 25221
subst 25212 25213 25088 25218 25222
= 23827 23830
spec 7598 17 7599
spec 25224 5 25225
subst 25209 25210 25088 25223 25226
= 19612 7429
refl 267
law 25229
subst 25228 168 11205 11228 25230
subst 25206 25207 25088 25227 25231
refl 25203
law 25233
subst 25205 267 25088 25232 25234
* 1 19612
= 25078 25236
subst 25237 369 7969 8016 25081
subst 25087 25203 25089 25235 25238
subst 25087 25089 25085 25202 25239
subst 25086 25077 25085 25240 25081
* 11205 8571
* 7969 8573
= 25243 1
+ 3878 24607
+ 8571 25245
+ 3888 24701
+ 8573 25247
= 25248 1
+ 2812 25245
+ 5 25250
+ 6794 25247
+ 17 25252
= 25253 25
= 25252 1
+ 3878 25109
+ 6794 24701
+ 3888 25257
= 25258 3893
refl 25256
law 25260
subst 25259 25109 25083 25112 25261
+ 6794 3893
+ 3888 8575
= 25263 25264
+ 2403 8
+ 2403 1
+ 5 25267
= 25266 25268
all 25269
spec 34 2812 2923
spec 25270 3878 25271
spec 25265 24607 25272
subst 25255 25256 25084 25262 25273
refl 25251
law 25275
subst 25254 25250 25084 25274 25276
spec 8577 25245 8582
subst 25249 25251 25085 25277 25278
* 51 8571
* 17 8571
+ 25280 25281
* 51 8573
* 112 8573
+ 25283 25284
= 25285 1
+ 8571 25281
+ 8573 25284
= 25288 8574
= 25284 1
+ 69 24737
* 112 6794
+ 419 25292
= 25293 1
+ 3878 24737
+ 3888 25292
= 25296 3893
= 25292 1
* 3878 112
spec 6801 112 6807
* 419 127
= 25301 5666
refl 24747
law 25303
subst 25302 69 3878 6814 25304
= 1 25301
spec 6821 112 6828
subst 25306 24747 24737 25307 25304
subst 25298 24747 25299 25305 25308
subst 25298 25299 24607 25300 25309
refl 25295
law 25311
subst 25297 24737 24607 25310 25312
+ 1 25292
= 25293 25314
refl 25291
law 25316
subst 25315 69 3878 6814 25317
subst 25294 25295 25245 25313 25318
* 112 25
+ 419 324
= 25320 25321
spec 7484 5 7485
spec 25322 2812 25323
subst 25290 25291 25245 25319 25324
refl 25287
law 25326
subst 25289 25281 25245 25325 25327
+ 1 25284
= 25285 25329
= 25283 1
+ 233 24412
* 51 6794
+ 5932 25333
= 25334 1
+ 5 24412
+ 17 25333
= 25337 25
spec 56 2812 2923
refl 25336
law 25340
subst 25338 24412 2812 25339 25341
+ 1 25333
= 25334 25343
refl 25332
law 25345
subst 25344 233 5 17337 25346
subst 25335 25336 8571 25342 25347
spec 23757 2812 23758
subst 25331 25332 8571 25348 25349
refl 25282
law 25351
subst 25330 25280 8571 25350 25352
subst 25286 25287 25246 25328 25353
spec 25224 8571 25225
subst 25244 25282 25246 25354 25355
subst 25244 25246 25085 25279 25356
* 11205 2471
* 7969 7926
= 25359 23827
= 7926 1
* 7969 5
* 7971 17
= 25363 1
+ 233 148
+ 5932 146
= 25366 1
+ 5 148
+ 17 146
= 25369 25
refl 25368
law 25371
subst 25370 148 2812 23693 25372
+ 1 146
= 25366 25374
refl 25365
law 25376
subst 25375 233 5 17337 25377
subst 25367 25368 8571 25373 25378
spec 23848 5 23849
subst 25364 25365 8571 25379 25380
= 7926 7429
refl 2471
law 25383
subst 25382 369 7969 8016 25384
subst 25361 25362 8571 25381 25385
refl 25358
law 25387
subst 25360 2471 8571 25386 25388
* 1 7926
= 25074 25390
refl 25068
law 25392
subst 25391 168 11205 11228 25393
subst 25076 25358 25242 25389 25394
subst 25076 25242 25085 25357 25395
subst 25076 25085 25077 25241 25396
subst 25076 25077 11744 25082 25397
subst 25075 25068 11744 25398 25393
* 20798 1
= 25400 24950
= 1 25071
= 25071 1
* 583 369
* 25404 11744
* 590 632
* 25406 20798
* 1 20798
= 25407 25408
spec 5149 369 5150
refl 25405
law 25411
subst 25409 25404 11744 25410 25412
= 1 25407
* 25406 1
* 590 642
= 25415 25416
spec 10894 369 10895
spec 25417 11744 25418
subst 25414 25405 25069 25419 25412
subst 25403 25405 24899 25413 25420
refl 25069
law 25422
subst 25402 25069 24899 25421 25423
refl 24900
law 25425
subst 25401 24899 25069 25424 25426
subst 25073 11744 25068 25399 25427
* 7926 1
* 19869 25429
* 25074 5147
= 25430 25431
* 19915 59
* 639 9002
= 25433 25434
all 25435
* 5846 59
* 1376 70
= 25437 25438
all 25439
all 25440
spec 425 168 2923
spec 25441 583 25442
spec 25436 2471 25443
spec 25432 24933 25444
subst 25067 25070 24900 25428 25445
refl 24954
law 25447
subst 25066 24954 24900 25446 25448
refl 24948
law 25450
subst 25065 24900 24954 25449 25451
subst 24953 24956 24939 25063 25452
+ 24945 1
= 24946 25454
refl 24944
law 25456
subst 25455 24898 24901 2923 25457
subst 24947 24948 24939 25453 25458
+ 24926 1
* 20799 25460
+ 24945 25041
= 25461 25462
* 24915 8
+ 24916 25047
= 25464 25465
all 25466
spec 74 11745 2923
spec 25467 24934 25468
spec 25463 1 25469
subst 24942 24944 24939 25459 25470
mp 24940 24941 25471
intro 25472
mp 24932 24936 25473
intro 25474
mp 24924 2923 25475
intro 25476
gen 25477
mp 24904 24913 25478
intro 25479
dne 25480
mp 24897 2923 25481
intro 25482
gen 25483
mp 24805 24888 25484
intro 25485
dne 25486
mp 24802 2923 25487
intro 25488
gen 25489
mp 449 2923 25490
intro 25491
dne 25492
intro 25493
intro 25494
intro 25495
intro 25496
gen 25497
gen 25498
gen 25499
gen 25500
mp 472 24792 25501
intro 25502
* 6479 69
= 25504 1
* 112 83
* 112 69
* 127 25507
= 25508 1
* 112 17255
* 146 148
= 1 25511
spec 25143 70 25144
refl 421
law 25514
subst 25512 421 25510 25513 25515
= 25508 7481
= 25507 1
* 17 148
= 1 25519
= 25519 1
= 25519 70
refl 17255
law 25523
subst 25522 70 7429 7458 25524
subst 25521 24735 24603 24756 25525
subst 25520 17255 24603 25526 25524
* 17 64
= 25113 1
* 1 69
= 25122 59
refl 25530
law 25532
subst 25531 69 3878 6814 25533
* 7429 5
spec 7451 5 7453
* 70 5
= 25134 7429
refl 25537
law 25539
subst 25538 70 7429 7458 25540
= 1 25134
spec 6804 5 7463
subst 25542 25537 25528 25543 25540
subst 25529 25537 25535 25541 25544
subst 25529 25535 25530 25536 25545
subst 25529 25530 24603 25534 25546
= 25507 324
refl 83
law 25549
subst 25548 59 64 17292 25550
subst 25518 25528 24603 25547 25551
subst 25518 24603 17255 25527 25552
refl 25506
law 25554
subst 25517 83 17255 25553 25555
subst 25509 25510 421 25516 25556
spec 23670 59 23671
subst 25505 25506 421 25557 25558
gen 25559
gen 25560
gen 25561
gen 25562
mp 426 25503 25563
intro 25564
spec 408 1 2923
mp 315 25566 2923
* 17 24263
s 25568
= 1403 25569
imp 25570 89
all 25571
imp 25572 89
s 59
* 6 25574
= 25575 412
spec 25571 25574 2923
s 64
* 193 25578
* 1 1
* 1 25580
s 25581
= 25579 25582
subst 8714 5 193 2923 8741
* 6 5
s 25585
* 11977 25586
= 25587 1
+ 25580 25581
+ 25580 25589
+ 25580 25590
+ 1 25591
+ 1 25592
+ 1 25593
+ 51 25594
+ 51 25595
* 193 193
* 193 25597
s 25598
* 6 6
* 6 25600
s 25601
= 1 25602
= 25602 1
+ 25595 51
+ 410 411
+ 410 25606
+ 410 25607
+ 5 25608
+ 5 25609
+ 5 25610
+ 51 25611
+ 25612 51
= 25613 1
+ 25594 51
+ 51 25615
+ 25611 51
+ 51 25617
= 25618 302
= 25617 1
+ 51 25593
+ 1 25621
spec 8100 25593 8102
+ 25593 51
+ 1 25624
+ 25610 51
+ 5 25626
= 25627 8
= 25626 1
+ 51 25592
+ 1 25630
spec 8100 25592 8102
+ 25592 51
+ 1 25633
+ 25609 51
+ 5 25635
= 25636 8
= 25635 1
+ 51 25591
+ 1 25639
spec 8100 25591 8102
+ 25591 51
+ 1 25642
+ 25608 51
+ 5 25644
= 25645 8
= 25644 1
+ 51 25590
+ 25580 25648
+ 410 302
+ 410 1
+ 51 25651
= 25650 25652
+ 24263 8
+ 24263 1
+ 5 25655
= 25654 25656
all 25657
spec 34 25580 2923
spec 25658 51 25659
spec 25653 25590 25660
+ 25590 51
+ 25580 25662
+ 25607 51
+ 410 25664
= 25665 25651
= 25664 1
+ 51 25589
+ 25580 25668
spec 25653 25589 25660
+ 25589 51
+ 25580 25671
+ 25606 51
+ 410 25673
= 25674 25651
= 25673 1
+ 51 25581
+ 25580 25677
spec 25653 25581 25660
+ 25581 51
+ 25580 25680
+ 411 51
+ 410 25682
= 25683 25651
+ 411 1
+ 1 411
= 25685 25686
spec 15 25581 2923
spec 25687 51 25688
refl 25681
law 25690
subst 25684 25680 25677 25689 25691
+ 25606 1
+ 410 25685
= 25693 25694
+ 24263 5
+ 25696 1
= 25697 25654
all 25698
spec 23 25580 2923
spec 25699 25581 25700
spec 25695 51 25701
subst 25676 25681 25678 25692 25702
subst 25676 25678 25668 25679 25703
refl 25672
law 25705
subst 25675 25671 25668 25704 25706
+ 25607 1
+ 410 25693
= 25708 25709
spec 25699 25589 25700
spec 25710 51 25711
subst 25667 25672 25669 25707 25712
subst 25667 25669 25648 25670 25713
refl 25663
law 25715
subst 25666 25662 25648 25714 25716
+ 25608 1
+ 410 25708
= 25718 25719
spec 25699 25590 25700
spec 25720 51 25721
subst 25647 25663 25649 25717 25722
subst 25647 25649 25639 25661 25723
refl 25643
law 25725
subst 25646 25642 25639 25724 25726
+ 25609 1
+ 5 25718
= 25728 25729
spec 22 25591 8112
spec 25730 51 25731
subst 25638 25643 25640 25727 25732
subst 25638 25640 25630 25641 25733
refl 25634
law 25735
subst 25637 25633 25630 25734 25736
+ 25610 1
+ 5 25728
= 25738 25739
spec 22 25592 8112
spec 25740 51 25741
subst 25629 25634 25631 25737 25742
subst 25629 25631 25621 25632 25743
refl 25625
law 25745
subst 25628 25624 25621 25744 25746
+ 25611 1
+ 5 25738
= 25748 25749
spec 22 25593 8112
spec 25750 51 25751
subst 25620 25625 25622 25747 25752
subst 25620 25622 25595 25623 25753
refl 25616
law 25755
subst 25619 25615 25595 25754 25756
+ 25612 1
+ 51 25748
= 25758 25759
spec 10165 25594 10166
spec 25760 51 25761
subst 25614 25616 25596 25757 25762
s 25595
= 1 25613
+ 25595 0
s 25766
+ 25612 0
s 25768
= 25769 193
add0 25595
law 25771
refl 25767
law 25773
subst 25770 25766 25595 25772 25774
addS 25595 0
law 25776
subst 25614 25767 25764 25775 25777
refl 25605
law 25779
subst 25765 25605 25764 25778 25780
= 25602 193
= 25601 1
+ 1 25580
+ 1 25784
+ 51 25785
* 302 25786
+ 5 410
+ 5 25788
+ 51 25789
* 7594 25790
= 25791 1
+ 1 25590
+ 25786 25793
+ 5 25607
+ 25790 25795
= 25796 1
+ 25785 25793
+ 51 25798
+ 25789 25795
+ 51 25800
= 25801 302
= 25800 1
+ 25784 25793
+ 1 25804
+ 25788 25795
+ 5 25806
= 25807 8
= 25806 1
+ 25580 25793
+ 1 25810
+ 410 25795
+ 5 25812
= 25813 8
+ 410 8
+ 5 25651
= 25815 25816
spec 25658 1 25659
spec 25817 25590 25818
refl 25811
law 25820
subst 25814 25810 25592 25819 25821
+ 25788 1
= 25823 25816
spec 22 25580 8112
spec 25824 25793 25825
subst 25809 25811 25593 25822 25826
refl 25805
law 25828
subst 25808 25804 25593 25827 25829
+ 25789 1
+ 5 25823
= 25831 25832
spec 22 25784 8112
spec 25833 25793 25834
subst 25803 25805 25594 25830 25835
refl 25799
law 25837
subst 25802 25798 25594 25836 25838
+ 25790 1
+ 51 25831
= 25840 25841
spec 10165 25785 10166
spec 25842 25793 25843
subst 25797 25799 25595 25839 25844
* 51 25786
* 1 25786
+ 25846 25847
* 51 25790
* 5 25790
+ 25849 25850
= 25851 1
+ 25786 25847
+ 25790 25850
= 25854 25840
= 25850 1
* 1 25785
+ 52 25857
* 5 25789
+ 7495 25859
= 25860 1
+ 1 25857
+ 5 25859
= 25863 8
= 25859 1
* 1 25784
+ 25580 25866
* 5 25788
+ 410 25868
= 25869 25651
* 5 8
+ 410 59
= 25871 25872
spec 73 1 7506
spec 25873 25580 25874
refl 25867
law 25876
subst 25870 25866 25589 25875 25877
spec 25873 25784 25874
subst 25865 25867 25590 25878 25879
refl 25862
law 25881
subst 25864 25857 25590 25880 25882
+ 1 25859
= 25860 25884
refl 25858
law 25886
subst 25885 52 1 7499 25887
subst 25861 25862 25793 25883 25888
spec 7505 25785 7507
subst 25856 25858 25793 25889 25890
refl 25853
law 25892
subst 25855 25847 25793 25891 25893
+ 1 25850
= 25851 25895
= 25849 1
* 51 25785
+ 12334 25898
* 51 25789
+ 12334 25900
= 25901 1
+ 51 25898
+ 51 25900
= 25904 302
= 25900 1
* 51 25784
+ 55 25907
* 51 25788
+ 233 25909
= 25910 1
+ 1 25907
+ 5 25909
= 25913 8
= 25909 1
* 51 25580
+ 55 25916
* 51 410
+ 233 25918
= 25919 1
+ 1 25916
+ 5 25918
= 25922 8
spec 56 25580 2923
refl 25921
law 25925
subst 25923 25916 25580 25924 25926
+ 1 25918
= 25919 25928
refl 25917
law 25930
subst 25929 55 1 17707 25931
subst 25920 25921 25784 25927 25932
spec 17193 1 17194
spec 17192 25580 25934
subst 25915 25917 25784 25933 25935
refl 25912
law 25937
subst 25914 25907 25784 25936 25938
+ 1 25909
= 25910 25940
refl 25908
law 25942
subst 25941 55 1 17707 25943
subst 25911 25912 25785 25939 25944
spec 17192 25784 25934
subst 25906 25908 25785 25945 25946
refl 25903
law 25948
subst 25905 25898 25785 25947 25949
+ 1 25900
= 25901 25951
refl 25899
law 25953
subst 25952 12334 51 12416 25954
subst 25902 25903 25786 25950 25955
spec 24430 25785 24431
subst 25897 25899 25786 25956 25957
refl 25848
law 25959
subst 25896 25846 25786 25958 25960
subst 25852 25853 25794 25894 25961
spec 7598 1 7599
spec 7597 25786 25963
subst 25792 25848 25794 25962 25964
subst 25792 25794 25595 25845 25965
* 302 25597
* 7594 25600
= 25968 7595
= 25600 1
* 302 302
* 7594 7594
= 25972 1
+ 302 25784
spec 10164 25784 24859
* 1 302
+ 24428 25976
* 51 7594
* 5 7594
+ 25978 25979
= 25980 1
+ 302 25976
+ 7594 25979
= 25983 10163
= 25979 1
+ 52 25580
+ 7495 410
+ 1 410
= 25987 25988
refl 25986
law 25990
subst 25989 52 1 7499 25991
spec 7505 1 7507
subst 25985 25986 25784 25992 25993
refl 25982
law 25995
subst 25984 25976 25784 25994 25996
+ 1 25979
= 25980 25998
= 25978 1
+ 12334 233
= 26001 1
+ 51 55
+ 51 233
= 26004 302
refl 26003
law 26006
subst 26005 55 1 17707 26007
+ 1 233
= 26001 26009
refl 24429
law 26011
subst 26010 12334 51 12416 26012
subst 26002 26003 302 26008 26013
spec 24430 1 24431
subst 26000 24429 302 26014 26015
refl 25977
law 26017
subst 25999 24428 302 26016 26018
subst 25981 25982 25974 25997 26019
spec 7597 302 25963
subst 25973 25977 25974 26020 26021
subst 25973 25974 25786 25975 26022
* 302 193
* 7594 6
= 26025 7595
refl 26024
law 26027
subst 26026 193 302 24877 26028
* 1 6
= 25600 26030
refl 25597
law 26032
subst 26031 193 302 24877 26033
subst 25970 26024 25971 26029 26034
subst 25970 25971 25786 26023 26035
refl 25967
law 26037
subst 25969 25597 25786 26036 26038
* 1 25600
= 25601 26040
refl 25598
law 26042
subst 26041 193 302 24877 26043
subst 25783 25967 25787 26039 26044
subst 25783 25787 25595 25966 26045
refl 25599
law 26047
subst 25782 25598 25595 26046 26048
subst 25604 25764 25605 25781 26049
subst 25604 25605 25596 25763 26050
subst 25603 25599 25596 26051 26048
+ 51 302
+ 51 25784
* 26053 26054
+ 51 7594
+ 51 25788
* 26056 26057
= 26058 1
+ 1 25793
+ 51 26060
+ 26054 26061
+ 5 25795
+ 51 26063
+ 26057 26064
= 26065 1
+ 25784 26061
+ 51 26067
+ 25788 26064
+ 51 26069
= 26070 302
= 26069 1
+ 25580 26061
+ 1 26073
+ 410 26064
+ 5 26075
= 26076 8
= 26075 1
+ 25580 26060
+ 51 26079
+ 410 26063
+ 51 26081
= 26082 302
= 26081 1
spec 25817 25793 25818
subst 26084 25811 25593 25822 26085
refl 26080
law 26087
subst 26083 26079 25593 26086 26088
spec 25653 26060 25660
subst 26078 26080 25621 26089 26090
refl 26074
law 26092
subst 26077 26073 25621 26091 26093
spec 25824 26061 25825
subst 26072 26074 25622 26094 26095
subst 26072 25622 25595 25623 26096
refl 26068
law 26098
subst 26071 26067 25595 26097 26099
+ 26057 1
+ 51 25823
= 26101 26102
spec 10165 25784 10166
spec 26103 26061 26104
subst 26066 26068 25596 26100 26105
* 51 26054
* 302 26054
+ 26107 26108
* 51 26057
* 7594 26057
+ 26110 26111
= 26112 1
+ 26054 26108
+ 26057 26111
= 26115 26101
= 26111 1
+ 1 25589
+ 26054 26118
+ 5 25606
+ 26057 26120
= 26121 1
+ 25784 26118
+ 51 26123
+ 25788 26120
+ 51 26125
= 26126 302
= 26125 1
+ 25580 26118
+ 1 26129
+ 410 26120
+ 5 26131
= 26132 8
spec 25817 25589 25818
refl 26130
law 26135
subst 26133 26129 25793 26134 26136
spec 25824 26118 25825
subst 26128 26130 26060 26137 26138
refl 26124
law 26140
subst 26127 26123 26060 26139 26141
spec 26103 26118 26104
subst 26122 26124 26061 26142 26143
* 1 26054
+ 26107 26145
* 5 26057
+ 26110 26147
= 26148 1
+ 26054 26145
+ 26057 26147
= 26151 26101
= 26147 1
+ 52 25866
+ 7495 25868
= 26155 1
+ 1 25866
+ 5 25868
= 26158 8
refl 26157
law 26160
subst 26159 25866 25589 25875 26161
+ 1 25868
= 26155 26163
refl 26154
law 26165
subst 26164 52 1 7499 26166
subst 26156 26157 26118 26162 26167
spec 7505 25784 7507
subst 26153 26154 26118 26168 26169
refl 26150
law 26171
subst 26152 26145 26118 26170 26172
+ 1 26147
= 26148 26174
= 26110 1
+ 12334 25907
+ 12334 25909
= 26178 1
+ 51 25907
+ 51 25909
= 26181 302
refl 26180
law 26183
subst 26182 25907 25784 25936 26184
= 26178 25940
refl 26177
law 26187
subst 26186 12334 51 12416 26188
subst 26179 26180 26054 26185 26189
spec 24430 25784 24431
subst 26176 26177 26054 26190 26191
refl 26146
law 26193
subst 26175 26107 26054 26192 26194
subst 26149 26150 26119 26173 26195
spec 7597 26054 25963
subst 26117 26146 26119 26196 26197
subst 26117 26119 26061 26144 26198
refl 26114
law 26200
subst 26116 26108 26061 26199 26201
+ 1 26111
= 26112 26203
refl 26109
law 26205
subst 26204 26107 26054 26192 26206
subst 26113 26114 26062 26202 26207
* 26056 1
+ 55 7595
= 26209 26210
spec 7598 302 7599
spec 26211 26054 26212
subst 26059 26109 26062 26208 26213
subst 26059 26062 25596 26106 26214
* 193 1
s 26216
* 26053 26217
* 26056 25586
= 26219 26209
= 25586 1
+ 25784 51
+ 25788 51
= 26223 1
+ 51 25580
+ 1 26225
spec 8100 25580 8102
+ 25580 51
+ 1 26228
+ 410 51
+ 5 26230
= 26231 8
= 25651 25988
spec 15 25580 2923
spec 26233 51 26234
refl 26229
law 26236
subst 26232 26228 26225 26235 26237
spec 25824 51 25825
subst 26224 26229 26226 26238 26239
subst 26224 26226 26054 26227 26240
s 25784
= 1 26223
+ 25784 0
s 26244
+ 25788 0
s 26246
= 26247 193
add0 25784
law 26249
refl 26245
law 26251
subst 26248 26244 25784 26250 26252
addS 25784 0
law 26254
subst 26224 26245 26242 26253 26255
refl 26222
law 26257
subst 26243 26222 26242 26256 26258
= 25586 193
= 25585 1
* 302 1
* 7594 5
= 26263 1
+ 55 25580
+ 233 410
= 26266 25988
refl 26265
law 26268
subst 26267 55 1 17707 26269
spec 7597 1 25963
subst 26264 26265 25784 26270 26271
= 25585 64
refl 26216
law 26274
subst 26273 193 302 24877 26275
subst 26261 26262 25784 26272 26276
refl 26217
law 26278
subst 26260 26216 25784 26277 26279
subst 26221 26242 26222 26259 26280
subst 26221 26222 26054 26241 26281
refl 26218
law 26283
subst 26220 26217 26054 26282 26284
* 1 25586
= 25587 26286
s 193
= 11977 1
+ 302 51
+ 7594 51
= 26291 1
+ 51 12442
+ 51 24837
= 26294 302
refl 26293
law 26296
subst 26295 12442 302 24863 26297
spec 10164 51 24859
subst 26292 26293 26053 26298 26299
s 302
= 1 26291
+ 302 0
s 26303
+ 7594 0
s 26305
= 26306 193
add0 302
law 26308
refl 26304
law 26310
subst 26307 26303 302 26309 26311
addS 302 0
law 26313
subst 26292 26304 26301 26312 26314
refl 26290
law 26316
subst 26302 26290 26301 26315 26317
= 11977 193
refl 26288
law 26320
subst 26319 193 302 24877 26321
subst 26289 26301 26290 26318 26322
subst 26289 26290 26053 26300 26323
* 26288 26217
refl 26325
law 26326
subst 26287 26288 26053 26324 26327
subst 25588 26218 26055 26285 26328
subst 25588 26055 25596 26215 26329
subst 25588 25596 25599 26052 26330
subst 25583 193 5 25584 26331
mp 25576 25577 26332
intro 26333
mp 25573 2923 26334
intro 26335
gen 26336
mp 196 25567 26337
intro 26338
dne 26339
intro 26340
gen 26341
mp 418 25565 26342
intro 26343
spec 8823 1 8824
mp 315 26345 2923
mp 8821 26346 13545
intro 26347
mp 192 13557 26348
intro 26349
gen 26350
mp 409 26344 26351
intro 26352
imp 396 89
all 26354
= 21177 17
imp 26356 89
all 26357
imp 26358 89
imp 26359 89
imp 687 26360
imp 26361 89
imp 26362 89
all 26363
imp 26364 89
* 193 5
spec 386 26366 2923
spec 26365 17 26367
imp 695 89
all 26369
imp 26370 89
spec 26369 1 2923
imp 21184 695
* 452 1
+ 26374 5
= 26375 583
imp 26376 89
all 26377
imp 26378 89
imp 26379 89
imp 11461 26380
imp 26381 89
imp 26382 11470
all 26383
= 389 590
imp 26385 89
all 26386
imp 26387 89
imp 26388 89
imp 257 26389
imp 26390 89
= 590 259
imp 26392 89
all 26393
imp 26394 89
imp 26395 89
imp 257 26396
imp 26397 89
imp 26391 26398
all 26399
all 26400
spec 400 112 2923
spec 26401 17 26402
spec 26384 5 26403
spec 26373 1 26404
mp 396 26405 2923
mp 266 26372 26406
intro 26407
mp 26371 2923 26408
intro 26409
gen 26410
mp 26355 26368 26411
intro 26412
dne 26413
gen 26414
gen 26415
gen 26416
mp 407 26353 26417
intro 26418
mp 395 2923 21323
intro 26420
dne 26421
mp 257 2923 26422
mp 393 2923 2923
intro 26424
intro 26425
mp 395 2923 26426
intro 26427
dne 26428
spec 535 1 2923
= 1 21336
subst 26431 389 127 2923 21344
subst 3919 389 259 21345 26432
mp 260 26430 26433
intro 26434
mp 537 2923 26435
intro 26436
gen 26437
mp 392 26429 26438
intro 26439
dne 26440
mp 263 26423 26441
intro 26442
intro 26443
gen 26444
gen 26445
gen 26446
gen 26447
mp 401 26419 26448
intro 26449
= 375 168
imp 26451 89
all 26452
imp 26453 89
imp 26454 89
imp 373 26455
imp 26456 89
imp 26457 89
all 26458
imp 26459 89
imp 385 26460
all 26461
= 7 168
imp 26463 89
all 26464
imp 26465 89
+ 1403 5
= 26467 0
imp 26468 89
all 26469
imp 26470 89
imp 26471 89
imp 26466 26472
imp 26473 89
imp 26474 89
all 26475
imp 26476 89
ind 385
+ 58 0
= 26479 0
imp 26480 89
all 26481
imp 26482 89
imp 26483 89
imp 306 26484
imp 26485 89
spec 26475 0 2923
mp 306 2923 24807
* 193 0
+ 26489 0
= 26490 0
spec 26481 0 2923
* 6 0
+ 26493 0
= 26494 1
mul0 193
law 26496
add0 26489
law 26498
subst 26495 26489 0 26497 26499
mp 26491 26492 26500
intro 26501
mp 26483 26488 26502
intro 26503
mp 26486 26487 26504
intro 26505
mp 26477 26478 26506
+ 642 5
= 26508 369
imp 26509 89
all 26510
imp 26511 89
imp 26512 89
imp 14584 26513
imp 26514 89
imp 26515 89
all 26516
imp 26517 89
mp 379 2923 2923
intro 26519
intro 26520
mp 381 2923 26521
intro 26522
dne 26523
+ 15429 5
= 26525 632
imp 26526 89
all 26527
imp 26528 89
imp 26529 89
imp 24023 26530
imp 26531 89
imp 26532 89
all 26533
imp 26534 89
= 6 369
imp 26536 89
= 11684 632
imp 26538 89
all 26539
imp 26540 89
+ 642 168
= 26542 369
imp 26543 89
all 26544
imp 26545 89
imp 26546 89
imp 26541 26547
imp 26548 89
spec 26533 6 2923
imp 24836 89
imp 26551 14107
imp 6043 26552
spec 210 6 2923
spec 26553 369 26554
mp 20552 26555 2923
mp 26537 26556 2923
mp 26541 2923 26557
+ 374 6
= 26559 168
spec 26544 1 2923
+ 639 168
= 26562 1
s 375
s 21366
= 26565 193
refl 26564
law 26567
subst 26566 375 17 2923 26568
addS 374 5
law 26570
subst 26563 26564 168 26569 26571
mp 26560 26561 26572
intro 26573
mp 26546 26558 26574
intro 26575
mp 26549 26550 26576
intro 26577
mp 26535 2923 26578
intro 26579
+ 642 0
= 26581 369
imp 26582 89
all 26583
imp 26584 89
imp 26585 89
imp 15292 26586
imp 26587 89
spec 26533 0 2923
spec 306 112 2923
mp 15292 2923 26590
* 369 193
+ 26592 0
= 26593 168
spec 26583 193 2923
+ 21769 0
= 26596 1
+ 374 369
= 21614 1
+ 64 1
+ 64 168
= 26600 26601
= 1 632
= 1 168
refl 6
law 26605
subst 26604 6 369 2923 26606
refl 369
law 26608
subst 26603 369 6 26607 26609
+ 58 6
refl 26611
law 26612
subst 26602 6 369 26610 26613
subst 26599 26559 168 26572 26614
mulS 369 1
law 26616
add0 26592
law 26618
subst 26597 26592 26598 26617 26619
subst 26597 26598 168 26615 26620
mp 26594 26595 26621
intro 26622
mp 26585 26591 26623
intro 26624
mp 26588 26589 26625
intro 26626
mp 26535 2923 26627
intro 26628
mp 26537 26580 26629
intro 26630
dne 26631
mp 26535 2923 26632
intro 26633
gen 26634
mp 378 26524 26635
intro 26636
dne 26637
intro 26638
mp 381 2923 21505
intro 26640
dne 26641
mp 373 26639 26642
mp 26518 2923 26643
intro 26644
gen 26645
mp 384 2923 26646
intro 26647
dne 26648
intro 26649
gen 26650
mp 26462 26507 26651
gen 26652
mp 387 26450 26653
intro 26654
imp 14112 354
imp 315 26656
all 26657
imp 26658 358
imp 26659 89
imp 26660 89
imp 315 26661
imp 26662 89
imp 26663 89
all 26664
imp 26665 89
imp 366 26666
all 26667
imp 13480 354
imp 315 26669
all 26670
imp 26671 200
imp 26672 89
imp 26673 89
imp 315 26674
imp 26675 89
imp 26676 89
all 26677
imp 26678 89
ind 366
= 59 168
imp 26681 89
all 26682
imp 26683 89
imp 13480 26684
imp 315 26685
all 26686
imp 102 89
imp 26687 26688
imp 26689 89
imp 26690 89
imp 306 26691
imp 26692 89
spec 26677 193 2923
= 302 0
imp 26695 89
all 26696
imp 26697 89
spec 181 0 2923
imp 108 315
imp 311 26700
all 26701
spec 125 51 2923
spec 26702 1 26703
spec 26701 0 26704
mp 315 26705 2923
mp 13480 26706 2923
mp 26698 26699 26707
intro 26708
dne 26709
intro 26710
intro 26711
gen 26712
mp 26687 2923 26713
mp 102 26714 21159
intro 26715
mp 26690 26488 26716
intro 26717
mp 26693 26694 26718
intro 26719
mp 26679 26680 26720
= 8 632
imp 26722 89
all 26723
imp 26724 89
imp 26725 354
imp 315 26726
all 26727
imp 26728 6324
imp 26729 89
imp 26730 89
imp 315 26731
imp 26732 89
imp 26733 89
all 26734
imp 26735 89
* 5 168
= 302 26737
imp 26738 89
all 26739
imp 26740 89
= 59 7900
imp 26742 89
all 26743
imp 26744 89
imp 14112 26745
imp 315 26746
all 26747
= 113 26737
imp 26749 89
all 26750
imp 26751 89
imp 26752 89
imp 26748 26753
imp 26754 89
imp 26755 89
imp 26741 26756
imp 26757 89
spec 26734 26030 2923
= 302 168
imp 26760 89
all 26761
imp 26762 89
spec 322 1 2923
spec 321 6 26764
mp 315 26765 2923
spec 306 5 2923
mp 26763 26766 26767
mp 26741 2923 26768
imp 26604 89
= 70 112
imp 26771 89
all 26772
imp 26773 89
= 70 148
imp 26775 89
all 26776
imp 26777 89
imp 26774 26778
spec 335 1 2923
spec 334 5 26780
spec 26779 168 26781
imp 434 487
imp 315 26783
spec 26784 1 2923
mp 315 26785 2923
spec 337 17 24145
spec 209 168 21857
mp 14112 26788 2923
mp 26770 26789 2923
mp 373 26787 26790
mp 350 26786 26791
mp 354 26782 26792
mp 26745 2923 26793
intro 26794
= 64 26737
spec 26743 5 2923
= 7429 7900
subst 3692 1 168 2923 3712
= 374 11127
spec 66 168 2923
spec 26800 5 26801
subst 26798 168 1 26799 26802
mp 26796 26797 26803
intro 26804
mp 26745 2923 26805
intro 26806
mp 26770 26795 26807
intro 26808
dne 26809
intro 26810
intro 26811
gen 26812
mp 26748 2923 26813
= 8 26737
imp 26815 89
all 26816
imp 26817 89
spec 2931 26030 2944
mp 121 26819 2923
spec 345 1 2923
spec 344 6 26821
mp 26763 26822 26767
mp 26818 26820 26823
mp 26752 26814 26824
intro 26825
mp 26755 26769 26826
intro 26827
mp 26758 26759 26828
intro 26829
intro 26830
mp 121 2923 2923
intro 26832
intro 26833
mp 359 2923 26834
intro 26835
dne 26836
mp 121 26831 26837
intro 26838
mp 357 2923 2923
intro 26840
intro 26841
mp 359 2923 26842
intro 26843
dne 26844
mp 357 26839 26845
intro 26846
mp 360 2923 2923
intro 26848
intro 26849
mp 362 2923 26850
intro 26851
dne 26852
mp 360 26847 26853
intro 26854
mp 362 2923 20513
intro 26856
dne 26857
mp 315 26855 26858
intro 26859
mp 363 26860 2923
mp 26736 2923 26861
intro 26862
gen 26863
mp 365 2923 26864
intro 26865
dne 26866
intro 26867
gen 26868
mp 26668 26721 26869
gen 26870
mp 368 26655 26871
intro 26872
+ 7974 1
= 26874 69
imp 26875 89
all 26876
imp 26877 89
= 25 7974
imp 26879 89
all 26880
imp 26881 89
= 113 7976
imp 26883 89
all 26884
imp 26885 89
+ 7976 1
= 26887 5
imp 26888 89
all 26889
imp 26890 89
imp 26891 121
imp 26886 26892
spec 22000 7495 22001
spec 26893 59 26894
= 5 7495
spec 3689 7495 3690
= 1 7974
refl 7495
law 26899
subst 26898 7495 5 8602 26900
mp 26896 26897 26901
mp 26882 26895 26902
= 26887 148
imp 26904 89
all 26905
imp 26906 89
imp 315 26907
imp 12898 26908
= 147 6822
imp 26910 89
all 26911
imp 26912 89
imp 108 26913
imp 14380 26914
all 26915
= 2162 112
imp 26917 89
all 26918
imp 26919 89
+ 6856 1
= 26921 148
imp 26922 89
all 26923
imp 26924 89
imp 108 26925
imp 26920 26926
all 26927
all 26928
spec 157 5 2923
spec 26929 5 26930
spec 26916 51 26931
spec 26909 1 26932
mp 14714 26933 20546
mp 315 26934 2923
mp 26878 26903 26935
intro 26936
gen 26937
gen 26938
mp 346 26873 26939
intro 26940
+ 11210 1
= 26942 24837
imp 26943 89
all 26944
imp 26945 89
= 16119 18
imp 26947 89
all 26948
imp 26949 89
imp 26950 2929
all 26951
spec 166 5 2923
spec 26952 1 26953
spec 164 51 26954
= 169 24837
imp 26956 89
all 26957
imp 26958 89
= 26942 168
imp 26960 89
all 26961
imp 26962 89
+ 7992 1
= 26964 369
imp 26965 89
all 26966
imp 26967 89
= 26964 5
imp 26969 89
all 26970
imp 26971 89
imp 6043 26972
imp 26968 26973
+ 7997 1
= 26975 17
imp 26976 89
all 26977
imp 26978 89
= 26975 5
imp 26980 89
all 26981
imp 26982 89
imp 108 26983
imp 26979 26984
all 26985
spec 125 24837 2923
spec 26986 6 26987
spec 26974 12442 26988
= 24837 6
imp 24840 26972
spec 110 24837 2923
spec 26991 6 26992
subst 26604 6 7594 24852 26606
subst 24840 7594 6 26994 24838
mp 26990 26993 26995
mp 26963 26989 26996
= 7 24837
imp 26998 89
all 26999
imp 27000 89
= 736 168
imp 27002 89
all 27003
imp 27004 89
imp 186 6043
imp 27005 27006
spec 6056 193 6057
spec 27007 12442 27008
mp 173 27009 2923
= 193 12442
imp 24862 186
spec 110 193 2923
spec 27012 12442 27013
subst 24864 12442 302 24863 24875
subst 24862 302 12442 27015 24877
mp 27011 27014 27016
mp 27001 27010 27017
mp 26959 26997 27018
mp 26946 26955 27019
intro 27020
gen 27021
gen 27022
mp 339 26941 27023
intro 27024
= 7481 419
imp 27026 89
all 27027
imp 27028 89
* 112 64
= 27030 69
spec 27027 64 2923
= 6836 1
* 324 5
= 6855 7429
refl 27034
law 27036
subst 27035 324 17 2923 27037
= 1 6855
spec 17037 1 17038
spec 6825 5 27040
subst 27039 27034 27030 27041 27037
subst 27033 27034 69 27038 27042
mp 27031 27032 27043
intro 27044
mp 27029 2923 27045
intro 27046
gen 27047
mp 327 2923 27048
intro 27049
dne 27050
intro 27051
gen 27052
gen 27053
gen 27054
mp 336 27025 27055
intro 27056
+ 12334 1
= 27058 69
imp 27059 89
all 27060
imp 27061 89
= 302 12334
imp 27063 89
all 27064
imp 27065 89
= 27058 5
imp 27067 89
all 27068
imp 27069 89
imp 27070 315
imp 27066 27071
spec 26702 12334 26703
spec 27072 59 27073
= 51 12334
= 51 1
imp 27076 315
spec 110 51 2923
spec 27077 12334 27078
= 1 12334
refl 12334
law 27081
subst 27080 12334 51 12416 27082
mp 27075 27079 27083
mp 27066 27074 27084
= 27058 148
imp 27086 89
all 27087
imp 27088 89
imp 315 27089
imp 564 27090
= 12905 6822
imp 27092 89
all 27093
imp 27094 89
imp 108 27095
imp 430 27096
all 27097
spec 12913 5 12914
spec 27098 51 27099
spec 27091 1 27100
mp 311 27101 2923
mp 315 27102 2923
mp 27062 27085 27103
intro 27104
intro 27105
gen 27106
gen 27107
mp 323 27057 27108
intro 27109
imp 97 306
spec 175 0 2923
spec 27111 1 27112
mp 97 27113 13511
gen 27114
mp 307 27110 27115
intro 27116
= 51 278
imp 27118 89
all 27119
imp 27120 89
imp 27121 89
imp 276 27122
imp 27123 89
imp 12305 27124
imp 251 27125
all 27126
all 27127
imp 27128 12324
imp 27129 89
imp 27130 89
imp 12298 27131
imp 27132 89
imp 27133 89
all 27134
imp 27135 89
spec 299 51 2923
= 269 12367
imp 27138 89
all 27139
imp 27140 89
+ 12372 267
= 51 27142
imp 27143 89
all 27144
imp 27145 89
imp 27146 89
imp 27141 27147
imp 27148 89
imp 12363 27149
imp 251 27150
all 27151
all 27152
imp 27153 12385
imp 27154 89
imp 27155 89
imp 12348 27156
imp 27157 89
spec 27134 51 2923
mp 27153 2923 12488
mp 12348 27160 12460
intro 27161
mp 27155 12461 27162
intro 27163
mp 27158 27159 27164
intro 27165
mp 27136 27137 27166
intro 27167
mp 301 27117 27168
intro 27169
= 221 220
* 112 193
= 220 27172
imp 27173 14151
imp 1770 27174
= 27172 221
= 112 5
imp 27176 27177
imp 2929 27178
all 27179
spec 226 5 2923
spec 27180 17 27181
spec 27175 1 27182
mp 446 27183 6328
* 112 6
= 1 27185
refl 220
law 27187
subst 27186 220 221 2923 27188
mp 27171 27184 27189
subst 8714 5 17 27190 8741
mp 37 2923 27191
intro 27192
= 27172 220
imp 27194 5746
imp 132 27195
* 127 193
= 27197 221
= 127 5
imp 27198 27199
imp 2935 27200
all 27201
spec 226 17 2923
spec 27202 5 27203
spec 27196 1 27204
mp 117 27205 2923
mp 222 27206 2923
mp 37 2923 27207
intro 27208
mp 6313 27193 27209
intro 27210
dne 27211
intro 27212
gen 27213
gen 27214
gen 27215
mp 230 27170 27216
intro 27217
= 26030 0
= 127 128
= 1 8002
refl 8000
law 27222
subst 27221 8000 112 8006 27223
subst 27220 0 1 13545 27224
subst 5144 113 17 2923 27225
intro 27226
= 26600 0
= 3879 0
imp 27229 191
spec 218 64 2923
spec 27230 1 27231
+ 3878 5
= 27233 1
= 1 26737
mulS 1 5
law 27236
refl 26030
law 27238
subst 27235 26030 26600 27237 27239
subst 27234 26030 0 2923 27240
mp 27228 27232 27241
mp 191 27227 27242
intro 27243
+ 27185 26030
+ 27185 0
= 27245 27246
+ 1 26737
= 27248 11291
= 26737 0
imp 27249 27250
+ 1 7900
= 27252 13
= 7900 5
imp 27253 27254
all 27255
spec 46 26030 2923
spec 27256 0 27257
spec 27251 27185 27258
* 127 168
+ 27260 26737
= 27261 1
* 113 6
* 7560 168
= 27264 1
* 17 6
* 112 168
= 27267 1
+ 27260 0
= 1 27269
add0 27185
law 27271
refl 27246
law 27273
subst 27270 27246 27185 27272 27274
= 1 27260
refl 27185
law 27277
subst 27276 27185 27266 2923 27278
subst 27268 27185 27246 27275 27279
= 27264 2472
refl 27263
law 27282
subst 27281 113 17 2923 27283
subst 27265 27266 27246 27280 27284
+ 2812 112
+ 64 27286
+ 1 27287
= 1 27264
* 8031 7594
* 8034 11205
= 27291 1
+ 1 64
+ 27293 27286
+ 25088 1
+ 5 3879
= 27295 27296
spec 22 64 8112
spec 27297 27286 27298
* 1 7594
* 112 7594
+ 27300 27301
* 5 11205
* 127 11205
+ 27303 27304
= 27305 1
+ 27293 27301
+ 25088 27304
= 27308 27295
= 27304 1
+ 112 2812
spec 7994 2812 7995
+ 7976 148
* 127 51
+ 27314 146
= 27315 1
+ 112 148
+ 127 146
= 27318 128
refl 27317
law 27320
subst 27319 148 2812 23693 27321
= 27315 25374
spec 53 112 2923
refl 27313
law 27325
subst 27323 7976 112 27324 27326
subst 27316 27317 27311 27322 27327
* 127 302
+ 27314 7481
= 27329 27330
spec 25165 51 25166
spec 27331 5 27332
subst 27310 27313 27311 27328 27333
subst 27310 27311 27286 27312 27334
refl 27307
law 27336
subst 27309 27301 27286 27335 27337
+ 1 27304
= 27305 27339
= 27303 1
+ 52 64
+ 7495 3878
+ 1 3878
= 27343 27344
refl 27342
law 27346
subst 27345 52 1 7499 27347
spec 7505 5 7507
subst 27341 27342 27293 27348 27349
refl 27302
law 27351
subst 27340 27300 27293 27350 27352
subst 27306 27307 27294 27338 27353
spec 8070 7594 8072
subst 27292 27302 27294 27354 27355
subst 27292 27294 27288 27299 27356
* 8031 6
* 8034 168
= 27359 8068
refl 27358
law 27361
subst 27360 6 7594 24852 27362
subst 27281 113 8031 8136 27283
subst 27265 27358 27290 27363 27364
subst 27265 27290 27288 27357 27365
subst 27289 27263 27288 27366 27283
+ 27286 27293
+ 6794 127
+ 27369 25088
= 27370 1
+ 64 112
+ 1 27372
+ 2812 27373
+ 3878 127
+ 5 27375
+ 6794 27376
= 27377 1
+ 2812 27372
+ 1 27379
+ 6794 27375
+ 5 27381
= 27382 8
+ 6794 3879
+ 3878 8575
= 27384 27385
spec 25270 64 25271
spec 27386 112 27387
refl 27380
law 27389
subst 27383 27379 27287 27388 27390
spec 25270 1 25271
spec 24297 27372 27392
subst 27378 27380 27288 27391 27393
+ 112 27293
+ 2812 27395
+ 127 25088
+ 6794 27397
= 27398 8575
= 27397 1
+ 112 64
+ 1 27401
+ 127 3878
+ 5 27403
= 27404 8
spec 7994 64 7995
refl 27402
law 27407
subst 27405 27401 27372 27406 27408
spec 8045 64 22860
subst 27400 27402 27373 27409 27410
refl 27396
law 27412
subst 27399 27395 27373 27411 27413
+ 27369 1
+ 6794 128
= 27415 27416
+ 2403 5
+ 27418 1
= 27419 25266
all 27420
spec 23 2812 2923
spec 27421 112 27422
spec 27417 27293 27423
subst 27371 27396 27374 27414 27424
subst 27371 27374 27288 27394 27425
+ 27286 26030
+ 27369 26737
= 27428 27415
= 26737 1
= 26737 59
subst 27431 6 7594 24852 27239
subst 27430 27300 27293 27350 27432
refl 27427
law 27434
subst 27429 26030 27293 27433 27435
= 27261 27248
= 27260 1
= 27260 7481
subst 27439 6 7594 24852 27278
subst 27438 27301 27286 27335 27440
refl 27245
law 27442
subst 27437 27185 27286 27441 27443
subst 27262 27427 27368 27436 27444
subst 27262 27368 27288 27426 27445
subst 27262 27288 27263 27367 27446
subst 27262 27263 27246 27285 27447
mp 27247 27259 27448
mp 27219 27244 27449
mp 5746 2923 27450
intro 27451
gen 27452
mp 116 2923 27453
intro 27454
dne 27455
intro 27456
intro 27457
gen 27458
gen 27459
gen 27460
mp 227 27218 27461
intro 27462
+ 5 193
= 27464 0
= 193 0
imp 27465 27466
imp 217 27467
all 27468
= 11291 0
imp 27470 890
ind 217
mp 27471 27472 11312
= 9 0
nz 8
law 27475
s 18
= 27477 1
+ 17 6
= 1 27479
addS 5 1
law 27481
refl 27464
law 27483
subst 27480 27464 9 27482 27484
subst 27478 27464 0 2923 27485
mp 27474 27476 27486
intro 27487
dne 27488
intro 27489
intro 27490
gen 27491
mp 27469 27473 27492
gen 27493
mp 219 27463 27494
intro 27495
spec 11958 1 11959
mp 108 27497 2923
mp 187 27498 2923
mp 186 19477 27499
mp 204 27500 2923
mp 12465 12466 27501
intro 27502
dne 27503
intro 27504
intro 27505
gen 27506
gen 27507
mp 215 27496 27508
intro 27509
spec 1763 1 2923
= 14163 1
= 1 133
refl 135
law 27514
subst 27513 135 17 2923 27515
subst 5748 17 135 27516 5756
= 14163 128
+ 112 193
+ 127 6
= 1 27520
= 27520 1
+ 112 302
+ 127 7594
= 27524 1
+ 51 113
+ 51 7560
= 27527 302
refl 27526
law 27529
subst 27528 113 8031 8136 27530
+ 127 302
+ 51 128
= 27532 27533
spec 22852 51 22853
spec 27534 1 27535
subst 27525 27526 8032 27531 27536
= 27520 128
refl 27519
law 27539
subst 27538 193 302 24877 27540
subst 27522 27523 8032 27537 27541
subst 27521 27519 8032 27542 27540
+ 7969 1
+ 7971 5
= 27545 1
+ 7971 1
= 27547 27533
spec 10165 112 10166
spec 27548 1 27549
subst 27546 27526 8032 27531 27550
= 14163 13
refl 736
law 27553
subst 27552 369 7969 8016 27554
subst 27512 27544 8032 27551 27555
subst 27512 8032 27519 27543 27556
subst 27518 193 5 25584 27557
subst 27512 135 17 27517 27558
mp 1728 27511 27559
intro 27560
mp 1765 2923 27561
intro 27562
gen 27563
mp 196 13558 27564
intro 27565
dne 27566
mp 1731 2923 27567
intro 27568
= 112 113
= 1 8000
refl 11214
law 27572
subst 27571 11214 17 11218 27573
subst 27570 0 1 13545 27574
subst 12515 25 5 2923 27575
mp 37 2923 27576
intro 27577
dne 27578
mp 1731 2923 27579
intro 27580
mp 192 27569 27581
intro 27582
dne 27583
mp 1731 2923 27584
intro 27585
gen 27586
mp 107 2923 27587
intro 27588
dne 27589
intro 27590
intro 27591
gen 27592
gen 27593
mp 211 27510 27594
intro 27595
imp 1314 14053
all 27597
imp 206 27598
all 27599
imp 97 89
imp 27601 13480
all 27602
ind 206
mp 97 2923 13511
intro 27605
dne 27606
intro 27607
gen 27608
mp 27603 27604 27609
spec 175 1 2923
spec 174 17 27611
spec 6325 1 2923
= 633 6
imp 27614 89
all 27615
imp 27616 89
imp 706 27617
spec 175 17 2923
spec 27618 1 27619
mp 121 27620 2923
subst 6053 193 5 25584 27621
mp 1731 2923 27622
intro 27623
mp 358 27613 27624
mp 350 27612 27625
subst 26725 193 5 25584 27626
mp 13368 2923 27627
intro 27628
gen 27629
mp 196 13558 27630
intro 27631
dne 27632
mp 14053 2923 27633
intro 27634
spec 97 6 2923
subst 14112 0 1 13545 27636
mp 14053 2923 27637
intro 27638
mp 192 27635 27639
intro 27640
dne 27641
intro 27642
gen 27643
intro 27644
gen 27645
mp 27600 27610 27646
mp 207 27596 27647
intro 27648
imp 27466 89
= 6 193
imp 27651 89
all 27652
imp 27653 89
imp 27650 27654
imp 198 27655
all 27656
imp 890 89
= 0 193
imp 27659 89
all 27660
imp 27661 89
imp 27658 27662
ind 198
mp 890 2923 11311
intro 27665
dne 27666
intro 27667
mp 27663 27664 27668
= 193 193
spec 27652 1 2923
refl 193
law 27672
mp 27670 27671 27673
intro 27674
intro 27675
intro 27676
gen 27677
mp 27657 27669 27678
mp 199 27649 27679
intro 27680
spec 110 1 2923
spec 109 5 27682
subst 8714 5 1 2923 8741
mp 3692 27683 27684
mp 204 19478 27685
mp 12465 12466 27686
intro 27687
intro 27688
gen 27689
gen 27690
mp 190 27681 27691
intro 27692
nz 1
law 27694
= 27464 11299
+ 1 6
= 27697 11291
= 6 0
imp 27698 27699
+ 1 168
= 27701 13
= 168 5
imp 27702 27703
all 27704
spec 46 193 2923
spec 27705 0 27706
spec 27700 5 27707
= 27479 1
= 1 11214
refl 11299
law 27711
subst 27710 11299 5 14940 27712
subst 24821 5 11299 27713 2923
+ 17 7594
= 27715 1
+ 17 302
= 27717 24830
spec 22697 51 22698
spec 27718 1 27719
subst 27716 8099 24818 24828 27720
= 27479 25
subst 27722 193 302 24877 27484
subst 27709 8098 24818 27721 27723
subst 27709 24818 7 24857 27724
subst 27709 7 11299 27714 27725
mp 27696 27708 27726
mp 27466 27695 27727
mp 89 2923 27728
intro 27729
gen 27730
mp 179 2923 27731
intro 27732
dne 27733
intro 27734
gen 27735
mp 182 27693 27736
intro 27737
spec 27003 1 2923
+ 369 5
= 27740 193
= 1 135
refl 25
law 27743
subst 27742 25 5 2923 27744
subst 8714 5 25 27745 8741
= 27740 1
+ 51 42
s 25
s 135
= 1 27750
= 27750 1
+ 42 51
+ 5 112
+ 27754 51
= 27755 1
+ 1 11205
spec 8100 17 8102
+ 1 11210
+ 5 7992
= 27760 8
refl 27759
law 27762
subst 27761 11210 11205 11211 27763
+ 27754 1
= 27765 22695
spec 22 17 8112
spec 27766 51 27767
subst 27756 27759 27757 27764 27768
subst 27756 27757 27748 27758 27769
s 42
= 1 27755
+ 42 0
s 27773
+ 27754 0
s 27775
= 27776 193
add0 42
law 27778
refl 27774
law 27780
subst 27777 27773 42 27779 27781
addS 42 0
law 27783
subst 27756 27774 27771 27782 27784
refl 27753
law 27786
subst 27772 27753 27771 27785 27787
= 27750 193
spec 8637 1 8638
refl 27749
law 27791
subst 27789 25 42 27790 27792
subst 27752 27771 27753 27788 27793
subst 27752 27753 27748 27770 27794
subst 27751 27749 27748 27795 27792
+ 7969 5
= 27797 1
+ 51 135
= 27799 302
refl 24830
law 27801
subst 27800 25 42 27790 27802
= 27544 27526
spec 10165 17 10166
spec 27804 1 27805
subst 27798 24830 27748 27803 27806
= 27740 13
refl 169
law 27809
subst 27808 168 11205 11228 27810
subst 27747 24829 27748 27807 27811
subst 27747 27748 27749 27796 27812
subst 27741 25 5 27746 27813
mp 170 27739 27814
intro 27815
mp 27005 2923 27816
intro 27817
gen 27818
mp 107 2923 27819
intro 27820
dne 27821
intro 27822
gen 27823
gen 27824
mp 176 27738 27825
intro 27826
spec 130 1 2923
+ 113 5
= 27829 18
= 16119 113
= 7560 112
imp 27831 27832
= 20077 8
= 20076 5
imp 27834 27835
all 27836
spec 40 113 2923
spec 27837 17 27838
spec 27833 5 27839
+ 7560 17
= 27841 1
+ 1 27754
+ 133 5
= 1 27844
= 27844 1
+ 17 127
+ 27847 5
= 27848 1
+ 5 8031
spec 32 112 22713
+ 17 7560
= 27852 25
refl 22695
law 27854
subst 27853 113 8031 8136 27855
+ 27847 1
+ 17 128
= 27857 27858
spec 8580 112 8581
spec 27859 1 27860
subst 27849 22695 27850 27856 27861
subst 27849 27850 27843 27851 27862
= 27844 13
spec 7994 5 7995
refl 159
law 27866
subst 27864 135 27754 27865 27867
subst 27846 27765 27843 27863 27868
subst 27845 159 27843 27869 27867
+ 8031 5
+ 8034 17
= 27872 1
+ 1 135
+ 5 133
= 27875 8
refl 27874
law 27877
subst 27876 135 27754 27865 27878
spec 8111 5 8113
subst 27873 27874 27843 27879 27880
= 27841 42
refl 27829
law 27883
subst 27882 113 8031 8136 27884
subst 27842 27871 27843 27881 27885
subst 27842 27843 159 27870 27886
subst 27842 159 18 2923 27887
mp 27830 27840 27888
mp 114 27828 27889
intro 27890
mp 132 2923 27891
intro 27892
gen 27893
mp 162 2923 27894
intro 27895
dne 27896
intro 27897
gen 27898
gen 27899
gen 27900
mp 167 27827 27901
intro 27902
+ 6840 1
= 27904 146
imp 27905 89
all 27906
imp 27907 89
+ 17042 1
= 27909 6840
imp 27910 89
all 27911
imp 27912 89
+ 2812 7481
+ 6840 27914
= 27915 146
spec 27911 27914 2923
+ 6794 64
+ 17042 27918
= 27919 2749
= 1 22295
refl 546
law 27922
subst 27921 546 127 2923 27923
subst 7930 127 546 27924 7956
* 22295 5
+ 6794 27926
+ 17042 27927
* 22295 1
= 27928 27929
subst 7931 113 17 2923 7953
subst 5748 17 113 27931 5756
= 27928 1
+ 2812 2403
+ 5673 27934
+ 64 27935
* 546 113
* 22295 7560
= 1 27938
= 27938 1
+ 5 435
* 27941 8031
+ 17 583
* 27943 8034
= 27944 1
+ 64 2812
+ 5673 2403
+ 27946 27947
+ 3878 6794
+ 2306 5377
+ 27949 27950
= 27951 1
+ 2812 27947
+ 64 27953
+ 6794 27950
+ 3878 27955
= 27956 3879
+ 6794 22369
+ 2306 8575
= 27958 27959
spec 25270 5673 25271
spec 27960 2403 27961
refl 27954
law 27963
subst 27957 27953 27935 27962 27964
+ 27949 1
= 27966 27385
spec 18162 2812 18163
spec 27967 27947 27968
subst 27952 27954 27936 27965 27969
* 5 8031
* 435 8031
+ 27971 27972
* 17 8034
* 583 8034
+ 27974 27975
= 27976 1
+ 27946 27972
+ 27949 27975
= 27979 27966
= 27975 1
+ 6496 6840
+ 6867 17042
= 27983 1
+ 5673 6840
+ 2306 17042
= 27986 22369
refl 27985
law 27988
subst 27987 6840 2403 17045 27989
+ 1 17042
= 27983 27991
refl 27982
law 27993
subst 27992 6496 5673 17089 27994
subst 27984 27985 27947 27990 27995
* 583 8
+ 6867 7532
= 27997 27998
spec 9119 1 9120
spec 27999 112 28000
subst 27981 27982 27947 27996 28001
refl 27978
law 28003
subst 27980 27972 27947 28002 28004
+ 1 27975
= 27976 28006
= 27974 1
+ 59 2812
+ 69 6794
= 28010 8600
refl 28009
law 28012
subst 28011 59 64 17292 28013
spec 72 112 17691
subst 28008 28009 27946 28014 28015
refl 27973
law 28017
subst 28007 27971 27946 28016 28018
subst 27977 27978 27948 28005 28019
* 27943 1
+ 70 7532
= 28021 28022
spec 8624 435 8625
spec 28023 8031 28024
subst 27945 27973 27948 28020 28025
subst 27945 27948 27936 27970 28026
* 27941 113
* 27943 7560
= 28029 28021
refl 28028
law 28031
subst 28030 113 8031 8136 28032
* 1 7560
= 27938 28034
spec 4895 5 4896
refl 27937
law 28037
subst 28035 546 27941 28036 28038
subst 27940 28028 27942 28033 28039
subst 27940 27942 27936 28027 28040
subst 27939 27937 27936 28041 28038
+ 5673 2812
+ 64 28043
+ 2403 28044
+ 2306 6794
+ 3878 28046
+ 5377 28047
= 28048 1
+ 2403 28043
+ 64 28050
+ 5377 28046
+ 3878 28052
= 28053 3879
= 28052 1
+ 2403 2812
+ 5673 28056
+ 5377 6794
+ 2306 28058
= 28059 22369
+ 5377 1
+ 1 5377
= 28061 28062
spec 15 2403 2923
spec 28063 2812 28064
refl 28057
law 28066
subst 28060 28056 27934 28065 28067
+ 5377 22369
+ 2306 28061
= 28069 28070
+ 8895 8
+ 8895 1
+ 5 28073
= 28072 28074
all 28075
spec 34 2403 2923
spec 28076 5673 28077
spec 28071 2812 28078
subst 28055 28057 27935 28068 28079
refl 28051
law 28081
subst 28054 28050 27935 28080 28082
+ 5377 3879
+ 3878 28061
= 28084 28085
spec 28076 64 28077
spec 28086 28043 28087
subst 28049 28051 27936 28083 28088
* 546 1
+ 2812 28090
+ 2403 28091
+ 5377 27927
= 28093 28061
= 27927 1
+ 64 5673
+ 2812 28096
+ 3878 2306
+ 6794 28098
= 28099 1
+ 2812 5673
+ 64 28101
+ 6794 2306
+ 3878 28103
= 28104 3879
spec 25110 5673 25111
refl 28102
law 28107
subst 28105 28101 28043 28106 28108
spec 27386 5673 27387
subst 28100 28102 28044 28109 28110
= 27927 8575
= 27926 1
* 27941 1
* 27943 5
= 28115 1
+ 59 6496
+ 69 6867
= 28118 1
+ 64 6496
+ 3878 6867
= 28121 3879
refl 28120
law 28123
subst 28122 6496 5673 17089 28124
= 28118 17705
refl 28117
law 28127
subst 28126 59 64 17292 28128
subst 28119 28120 28096 28125 28129
spec 28023 1 28024
subst 28116 28117 28096 28130 28131
= 27926 64
refl 28090
law 28134
subst 28133 546 27941 28036 28135
subst 28113 28114 28096 28132 28136
refl 28091
law 28138
subst 28112 28090 28096 28137 28139
subst 28095 28097 28044 28111 28140
refl 28092
law 28142
subst 28094 28091 28044 28141 28143
+ 1 27927
= 27928 28145
+ 6840 28091
refl 28147
law 28148
subst 28146 6840 2403 17045 28149
subst 27933 28092 28045 28144 28150
subst 27933 28045 27936 28089 28151
subst 27933 27936 27937 28042 28152
subst 27930 113 17 27932 28153
subst 27920 546 127 27925 28154
mp 27916 27917 28155
intro 28156
mp 27913 2923 28157
intro 28158
gen 28159
mp 116 2923 28160
intro 28161
dne 28162
mp 27908 2923 28163
intro 28164
gen 28165
mp 131 2923 28166
intro 28167
dne 28168
intro 28169
intro 28170
gen 28171
gen 28172
gen 28173
gen 28174
mp 158 27903 28175
intro 28176
+ 1033 1
= 28178 133
imp 28179 89
all 28180
imp 28181 89
+ 6891 1
= 28183 1033
imp 28184 89
all 28185
imp 28186 89
+ 1033 8
= 28188 133
spec 28185 8 2923
+ 6891 18
= 28191 8031
+ 22295 1
= 28191 28193
= 28191 1
+ 112 435
+ 5 28196
+ 1 28197
+ 546 113
+ 22295 7560
= 1 28200
= 28200 1
+ 27941 8031
+ 27943 8034
= 28204 1
+ 1 28196
+ 5 28206
spec 32 28196 22713
+ 435 8031
+ 5 28209
+ 583 8034
+ 17 28211
= 28212 25
= 28211 1
+ 1 1033
+ 5 6891
= 28216 8
spec 4895 112 4896
refl 28215
law 28219
subst 28217 1033 28196 28218 28220
spec 15814 1 15815
spec 10106 112 28222
subst 28214 28215 28206 28221 28223
refl 28210
law 28225
subst 28213 28209 28206 28224 28226
+ 27943 1
+ 17 1104
= 28228 28229
spec 8580 435 8581
spec 28230 8031 28231
subst 28205 28210 28207 28227 28232
subst 28205 28207 28198 28208 28233
+ 27941 113
+ 27943 7560
= 28236 28228
refl 28235
law 28238
subst 28237 113 8031 8136 28239
+ 1 7560
= 28200 28241
refl 28199
law 28243
subst 28242 546 27941 28036 28244
subst 28202 28235 28203 28240 28245
subst 28202 28203 28198 28234 28246
subst 28201 28199 28198 28247 28244
+ 28196 13
+ 127 583
+ 28250 6316
= 28251 1
+ 1 27941
+ 112 28253
+ 5 27943
+ 127 28255
= 28256 1
+ 112 27941
+ 1 28258
+ 127 27943
+ 5 28260
= 28261 8
+ 127 25
= 28263 27858
spec 22852 5 22853
spec 28264 435 28265
refl 28259
law 28267
subst 28262 28258 28197 28266 28268
spec 8045 27941 22860
subst 28257 28259 28198 28269 28270
+ 435 13
+ 112 28272
+ 583 6316
+ 127 28274
= 28275 128
= 28274 1
+ 1 546
+ 5 22295
= 28279 8
refl 28278
law 28281
subst 28280 546 27941 28036 28282
spec 10106 5 28222
subst 28277 28278 28253 28283 28284
refl 28273
law 28286
subst 28276 28272 28253 28285 28287
+ 28250 1
+ 127 1104
= 28289 28290
+ 546 1
= 28292 22849
all 28293
spec 23 112 2923
spec 28294 435 28295
spec 28291 13 28296
subst 28252 28273 28254 28288 28297
subst 28252 28254 28198 28271 28298
+ 28196 8
+ 28250 18
= 28301 28289
refl 28300
law 28303
subst 28302 8 13 22655 28304
+ 1 18
= 28191 28306
refl 28188
law 28308
subst 28307 1033 28196 28218 28309
subst 28195 28300 28249 28305 28310
subst 28195 28249 28198 28299 28311
subst 28195 28198 28199 28248 28312
subst 28194 113 17 27932 28313
subst 28192 546 127 27925 28314
mp 28189 28190 28315
intro 28316
mp 28187 2923 28317
intro 28318
gen 28319
mp 116 2923 28320
intro 28321
dne 28322
mp 28182 2923 28323
intro 28324
gen 28325
mp 131 2923 28326
intro 28327
dne 28328
intro 28329
intro 28330
gen 28331
gen 28332
gen 28333
gen 28334
mp 145 28177 28335
intro 28336
= 8043 17
spec 26918 8 2923
+ 435 18
= 28340 1
= 28340 13
= 1 20076
subst 28343 7560 112 2923 20189
subst 5143 112 7560 28344 5344
+ 1 8034
+ 20076 5
= 1 28347
= 28347 1
+ 20349 5
= 28350 1
+ 5 7993
spec 32 127 22713
+ 17 546
= 28354 25
spec 18142 1 18143
refl 8044
law 28357
subst 28355 128 7993 28356 28358
+ 20349 1
+ 17 2162
= 28360 28361
spec 8580 127 8581
spec 28362 1 28363
subst 28351 8044 28352 28359 28364
subst 28351 28352 28346 28353 28365
= 28347 13
spec 18142 5 18143
refl 16119
law 28369
subst 28367 7560 8034 28368 28370
subst 28349 8110 28346 28366 28371
subst 28348 16119 28346 28372 28370
+ 127 13
+ 435 6316
= 28375 1
+ 5 20076
= 28377 8
refl 28241
law 28379
subst 28378 7560 8034 28368 28380
spec 10107 1 10108
spec 22851 5 28382
subst 28376 28241 28346 28381 28383
= 28340 2162
refl 8043
law 28386
subst 28385 8 13 22655 28387
subst 28341 28374 28346 28384 28388
subst 28341 28346 16119 28373 28389
subst 28342 7560 112 28345 28390
subst 28341 113 17 27932 28391
mp 28338 28339 28392
intro 28393
mp 26920 2923 28394
intro 28395
gen 28396
mp 116 2923 28397
intro 28398
dne 28399
mp 2929 2923 28400
intro 28401
gen 28402
mp 116 2923 28403
intro 28404
dne 28405
intro 28406
intro 28407
gen 28408
gen 28409
gen 28410
mp 126 28337 28411
intro 28412
spec 106 0 2923
= 11214 1
subst 28415 5 1 2923 14940
mp 11300 28414 28416
intro 28417
intro 28418
gen 28419
gen 28420
mp 111 28413 28421
intro 28422
= 12442 193
spec 100 51 2923
= 1 6
subst 28426 193 302 24877 27673
subst 24865 302 193 28427 24863
mp 28424 28425 28428
intro 28429
gen 28430
mp 103 28423 28431
intro 28432
spec 95 1 2923
spec 3 1 2923
mp 3 28434 28435
intro 28436
gen 28437
mp 98 28433 28438
intro 28439
= 11291 1
spec 90 0 2923
mp 28441 28442 11306
intro 28443
gen 28444
mp 93 28440 28445
intro 28446
* 69 193
* 17 221
= 28448 28449
imp 84 28450
all 28451
* 5 11237
= 1000 28453
ind 84
* 69 0
= 28456 1
* 5 0
* 17 0
= 28459 70
= 1 28458
mul0 1
law 28462
refl 11237
law 28464
subst 28461 11237 0 28463 28465
refl 28458
law 28467
subst 28460 0 11237 28466 28468
= 1 28459
mul0 5
law 28471
subst 28470 28458 0 28472 28468
subst 8821 28458 28453 28469 28473
mul0 59
law 28475
subst 28457 0 28453 28474 28476
mp 28454 28455 28477
* 419 6
= 28479 1
+ 82 69
* 419 5
+ 28482 419
= 28483 1
+ 83 69
+ 25507 419
= 28486 1
+ 59 5
* 17 28488
+ 69 17
* 112 28490
= 28491 324
= 1 27266
mulS 5 1
law 28494
refl 221
law 28496
subst 28493 221 28488 28495 28497
refl 28489
law 28499
subst 28492 28488 221 28498 28500
= 1 28491
+ 69 1
* 112 28503
+ 25507 324
= 28504 28505
spec 7484 59 7485
spec 28506 5 28507
subst 28502 28489 28485 28508 28500
subst 28487 28489 28449 28501 28509
= 28483 24632
refl 28481
law 28512
subst 28511 82 83 2923 28513
subst 28484 28485 28449 28510 28514
mulS 69 1
law 28516
subst 28480 28481 28449 28515 28517
intro 28518
gen 28519
mp 28452 28478 28520
gen 28521
gen 28522
mp 87 28447 28523
intro 28524
* 7923 5
= 28526 1
* 1 18
* 5 7923
= 28529 1
+ 7429 64
+ 2812 3878
= 28532 1
+ 70 64
+ 148 3878
= 28535 7906
spec 66 1 2923
spec 65 5 28537
refl 28534
law 28539
subst 28536 64 59 28538 28540
= 28532 27344
spec 65 17 28537
refl 28531
law 28544
subst 28542 7429 70 28543 28545
subst 28533 28534 77 28541 28546
* 5 113
+ 2812 59
= 28548 28549
spec 73 17 7506
spec 28550 5 28551
subst 28530 28531 77 28547 28552
* 7923 1
* 1 7923
= 28554 28555
spec 66 18 2923
spec 28556 1 28557
subst 28527 28528 77 28553 28558
gen 28559
gen 28560
gen 28561
mp 81 28525 28562
intro 28563
* 17 27464
+ 69 220
= 28565 28566
imp 72 28567
all 28568
* 5 11291
+ 59 28458
= 28570 28571
ind 72
* 17 11299
= 28574 1
= 69 1
+ 59 0
+ 69 0
= 28578 28503
refl 28577
law 28580
subst 28579 0 28458 28473 28581
= 1 28578
add0 59
law 28584
subst 28583 28577 59 28585 28581
subst 28576 28577 28571 28582 28586
= 28574 70
refl 28570
law 28589
subst 28588 11291 1 11306 28590
subst 28575 59 28571 28587 28591
mp 28572 28573 28592
* 112 27479
= 28594 1
* 17 9
* 112 27477
= 28597 1
+ 68 17
* 112 18
+ 28600 112
= 28601 1
+ 71 17
+ 419 148
+ 28604 112
= 28605 1
+ 70 17
+ 69 28607
+ 148 112
+ 419 28609
= 28610 4977
mulS 17 1
law 28612
subst 27186 220 28607 28613 27188
refl 28608
law 28615
subst 28611 28607 220 28614 28616
+ 28604 1
+ 419 7906
= 28618 28619
+ 6479 5
+ 28621 1
+ 6479 8
= 28622 28623
all 28624
spec 23 69 2923
spec 28625 70 28626
spec 28620 17 28627
subst 28606 28608 28566 28617 28628
= 28601 8031
refl 28599
law 28631
subst 28630 68 71 2923 28632
subst 28602 28603 28566 28629 28633
mulS 17 8
law 28635
subst 28598 28599 28566 28634 28636
= 28594 324
refl 28565
law 28639
subst 28638 27464 9 27482 28640
subst 28595 28596 28566 28637 28641
intro 28642
gen 28643
mp 28569 28593 28644
gen 28645
gen 28646
mp 75 28564 28647
intro 28648
= 221 26366
imp 65 28650
all 28651
= 11237 48
ind 65
= 28458 1
subst 28655 0 48 8749 28463
mp 28653 28654 28656
= 27266 1
= 28490 1
+ 64 5
= 1 19749
spec 62 1 2923
spec 61 5 28662
refl 26366
law 28664
subst 28661 26366 28660 28663 28665
= 28490 42
refl 28488
law 28668
subst 28667 59 64 2923 28669
subst 28659 28660 26366 28666 28670
subst 28658 28488 26366 28671 28495
intro 28672
gen 28673
mp 28652 28657 28674
gen 28675
mp 67 28649 28676
intro 28677
* 6 193
+ 221 193
= 28679 28680
imp 61 28681
all 28682
+ 11237 0
= 26489 28684
ind 61
= 26493 1
+ 28458 0
= 1 28688
add0 11237
law 28690
refl 28684
law 28692
subst 28689 28684 11237 28691 28693
subst 8821 11237 28684 28694 28466
subst 28687 0 28684 28695 26497
mp 28685 28686 28696
* 168 6
= 28698 1
+ 267 168
= 28700 1
+ 60 6
+ 69 5
+ 28703 168
= 28704 1
+ 60 5
s 28706
+ 28703 17
s 28708
= 28709 1
+ 28488 1
s 28711
+ 28490 5
s 28713
= 28714 1
+ 28488 193
+ 28490 6
= 28717 27697
refl 28716
law 28719
subst 28718 28488 221 28498 28720
= 1 28717
addS 28488 1
law 28723
subst 28722 28716 28712 28724 28720
subst 28715 28716 28680 28721 28725
= 28709 193
+ 28703 1
+ 28503 5
= 28728 28729
+ 516 1
+ 4977 5
= 28731 28732
all 28733
spec 29 59 2923
spec 28734 1 28735
spec 28730 5 28736
refl 28707
law 28738
subst 28727 28706 28711 28737 28739
subst 28710 28712 28680 28726 28740
addS 60 5
law 28742
subst 28705 28707 28680 28741 28743
= 28700 27701
subst 28745 58 60 2923 26613
subst 28701 28702 28680 28744 28746
mulS 6 1
law 28748
subst 28699 26611 28680 28747 28749
intro 28750
gen 28751
mp 28683 28697 28752
gen 28753
mp 63 28678 28754
intro 28755
* 51 193
= 28757 193
imp 56 28758
all 28759
* 51 0
= 28761 0
ind 56
mul0 51
law 28764
mp 28762 28763 28765
* 51 6
= 28767 1
+ 55 51
+ 233 51
= 28770 1
+ 55 0
s 28772
+ 233 0
s 28774
= 28775 1
s 55
= 234 193
refl 28777
law 28779
subst 28778 55 1 2923 28780
= 28775 193
add0 55
law 28783
refl 28773
law 28785
subst 28782 28772 55 28784 28786
subst 28776 28777 193 28781 28787
addS 55 0
law 28789
subst 28771 28773 193 28788 28790
mulS 51 1
law 28792
subst 28768 28769 193 28791 28793
intro 28794
gen 28795
mp 28760 28766 28796
mp 57 28756 28797
intro 28798
= 7495 1
+ 11237 1
+ 28458 5
= 28802 1
= 28802 13
refl 28801
law 28805
subst 28804 11237 0 28463 28806
subst 28803 2 1 28435 28807
mulS 1 0
law 28809
subst 28800 28801 1 28808 28810
gen 28811
mp 54 28799 28812
intro 28813
* 0 193
= 28815 0
imp 49 28816
all 28817
* 0 0
= 28819 0
ind 49
mul0 0
law 28822
mp 28820 28821 28823
* 0 6
= 28825 1
+ 48 0
+ 8712 0
= 28828 1
add0 48
law 28830
subst 28829 48 0 2923 28831
mulS 0 1
law 28833
subst 28826 28827 0 28832 28834
intro 28835
gen 28836
mp 28818 28824 28837
mp 50 28814 28838
intro 28839
= 113 25
imp 28841 5746
= 128 8
imp 28843 27199
all 28844
spec 40 17 2923
spec 28845 5 28846
spec 28842 1 28847
= 135 1
= 27754 1
subst 28850 13 8 6331 2923
subst 28849 42 8 28851 27790
mp 36 28848 28852
intro 28853
gen 28854
gen 28855
gen 28856
mp 47 28840 28857
intro 28858
+ 17 193
= 28860 27464
imp 28861 37
imp 38 28862
all 28863
= 11299 11291
imp 28865 104
ind 38
subst 28415 11291 1 11306 2923
subst 3688 11299 1 28868 27713
intro 28869
mp 28866 28867 28870
= 27749 9
inj 25 8
law 28873
+ 112 6
= 28875 1
subst 28876 27464 9 27482 2923
= 1 28875
addS 17 1
law 28879
refl 28860
law 28881
subst 28878 28860 27749 28880 28882
subst 27752 28860 9 28877 28883
mp 28872 28874 28884
mp 36 2923 28885
intro 28886
intro 28887
gen 28888
mp 28864 28871 28889
gen 28890
gen 28891
mp 41 28859 28892
intro 28893
+ 112 18
= 28895 1
+ 7923 5
= 28897 1
+ 6316 1
+ 8568 1
= 28900 23106
spec 8580 17 8581
spec 28901 1 28902
= 28897 13
refl 19
law 28905
subst 28904 18 6316 8639 28906
subst 28898 28899 31 28903 28907
= 1 28897
+ 7923 1
= 28910 23105
spec 16121 5 16122
spec 28911 1 28912
subst 28909 19 20 28913 28906
subst 28896 19 31 28908 28914
gen 28915
gen 28916
gen 28917
mp 35 28894 28918
intro 28919
+ 17 13
+ 135 17
= 1 28922
spec 16121 1 16122
spec 8579 5 28924
refl 26
law 28926
subst 28923 26 28921 28925 28927
= 28895 113
refl 20
law 28930
subst 28929 8 13 22655 28931
subst 28896 28921 26 28928 28932
subst 28898 20 26 28933 28913
gen 28934
gen 28935
gen 28936
mp 30 28920 28937
intro 28938
+ 18 193
+ 17 27464
= 28940 28941
imp 21 28942
all 28943
+ 8 0
+ 5 11291
= 28945 28946
ind 21
+ 18 0
= 28949 1
= 18 25
= 1 11299
refl 11291
law 28953
subst 28952 11291 1 11306 28954
subst 28951 1 11291 28955 14594
add0 8
law 28957
subst 28950 8 28946 28956 28958
mp 28947 28948 28959
+ 7923 6
= 28961 1
s 19
s 28897
= 28964 1
s 20
s 28895
= 28967 1
+ 17 9
+ 112 27477
= 28970 113
refl 28969
law 28972
subst 28971 9 27464 27485 28973
= 1 28970
addS 17 8
law 28976
subst 28975 28969 28966 28977 28973
subst 28968 28969 28941 28974 28978
= 28964 193
refl 28963
law 28981
subst 28980 19 20 2923 28982
subst 28965 28966 28941 28979 28983
addS 18 1
law 28985
subst 28962 28963 28941 28984 28986
intro 28987
gen 28988
mp 28944 28960 28989
gen 28990
gen 28991
mp 24 28939 28992
intro 28993
= 27464 24813
imp 14 28995
all 28996
= 11291 2
ind 14
= 1 19149
refl 2
law 29001
subst 29000 2 1 28435 29002
subst 11300 1 2 29003 11306
mp 28998 28999 29004
s 13
= 1 24816
spec 11 1 2923
spec 10 5 29008
subst 29007 24813 29006 29009 24879
= 27477 193
refl 9
law 29012
subst 29011 8 13 2923 29013
subst 27478 29006 24813 29010 29014
subst 27709 9 24813 29015 27482
intro 29016
gen 29017
mp 28997 29005 29018
gen 29019
mp 16 28994 29020
intro 29021
+ 6 193
s 27464
= 29023 29024
imp 10 29025
all 29026
+ 193 0
= 29028 24866
ind 10
+ 6 0
= 29031 1
subst 27651 1 11291 28955 27673
add0 193
law 29034
subst 29032 193 24866 29033 29035
mp 29029 29030 29036
+ 168 6
= 29038 1
s 7
s 24819
= 29041 1
s 9
s 27477
= 29044 193
refl 29043
law 29046
subst 29045 9 27464 27485 29047
= 29041 193
refl 29040
law 29050
subst 29049 7 9 2923 29051
subst 29042 29043 29024 29048 29052
addS 6 1
law 29054
subst 29039 29040 29024 29053 29055
intro 29056
gen 29057
mp 29027 29037 29058
gen 29059
mp 12 29022 29060
intro 29061
+ 0 193
= 29063 193
imp 3 29064
all 29065
+ 0 0
= 29067 0
ind 3
mp 29068 29069 14657
+ 0 6
= 29071 1
s 2
s 19149
= 29074 193
refl 29073
law 29076
subst 29075 2 1 2923 29077
addS 0 1
law 29079
subst 29072 29073 193 29078 29080
intro 29081
gen 29082
mp 29066 29070 29083
mp 4 29062 29084"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 3
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 4
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 3 result14
    (link Peanis.Theory.pa target part14.rest 4 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n2 + n4) = n3)))))))) :=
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
