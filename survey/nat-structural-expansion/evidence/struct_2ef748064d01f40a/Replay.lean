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
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
s 10
+ 11 1
* 10 3
s 13
= 12 14
imp 15 5
all 16
imp 17 5
* 1 14
+ 19 10
= 0 20
imp 21 5
all 22
imp 23 5
imp 24 5
imp 18 25
imp 26 5
s 0
+ 28 1
v n8
= 29 30
imp 31 5
all 32
imp 33 5
s 3
+ 35 1
v n3
* 28 37
s 38
= 36 39
imp 40 5
all 41
imp 42 5
v n4
* 1 39
+ 45 3
= 44 46
imp 47 5
all 48
imp 49 5
imp 50 5
imp 43 51
imp 52 5
* 3 30
s 54
+ 55 1
s 28
* 57 37
s 58
= 56 59
imp 60 5
all 61
imp 62 5
* 1 59
+ 64 54
= 44 65
imp 66 5
all 67
imp 68 5
imp 69 5
imp 63 70
imp 71 5
imp 53 72
imp 34 73
all 74
all 75
s 44
+ 77 1
v n6
s 79
* 80 3
s 81
= 78 82
imp 83 5
all 84
imp 85 5
* 1 82
+ 87 44
= 0 88
imp 89 5
all 90
imp 91 5
imp 92 5
imp 86 93
imp 94 5
imp 95 5
imp 76 96
imp 97 5
imp 98 5
imp 27 99
imp 100 5
imp 101 5
all 102
imp 103 5
imp 104 5
all 105
imp 106 5
v n7
= 29 108
imp 109 5
all 110
imp 111 5
* 3 108
s 113
+ 114 1
= 115 59
imp 116 5
all 117
imp 118 5
+ 64 113
= 44 120
imp 121 5
all 122
imp 123 5
imp 124 5
imp 119 125
imp 126 5
imp 53 127
imp 112 128
all 129
all 130
s 37
+ 132 1
v n5
s 134
* 135 3
s 136
= 133 137
imp 138 5
all 139
imp 140 5
* 1 137
+ 142 37
= 0 143
imp 144 5
all 145
imp 146 5
imp 147 5
imp 141 148
imp 149 5
imp 150 5
imp 131 151
imp 152 5
imp 153 5
imp 27 154
imp 155 5
imp 156 5
all 157
imp 158 5
imp 159 5
all 160
imp 161 5
imp 162 8
imp 107 163
all 164
all 165
imp 8 166
all 167
all 168"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
* 5 569
s 894
+ 895 1
= 896 258
imp 897 89
all 898
imp 899 89
+ 263 894
= 127 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 900 906
imp 907 89
imp 251 908
imp 236 909
all 910
all 911
= 722 219
imp 913 89
all 914
imp 915 89
+ 224 112
= 17 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 916 922
imp 923 89
imp 924 89
imp 912 925
imp 926 89
imp 927 89
imp 232 928
imp 929 89
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
= 1 51
imp 936 937
all 938
all 939
= 722 859
imp 941 89
all 942
imp 943 89
+ 864 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 853 953
imp 954 89
imp 955 89
imp 232 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 169 576
imp 965 89
all 966
imp 967 89
* 5 747
s 969
+ 970 1
= 971 258
imp 972 89
all 973
imp 974 89
+ 263 969
= 127 976
imp 977 89
all 978
imp 979 89
imp 980 89
imp 975 981
imp 982 89
imp 251 983
imp 968 984
all 985
all 986
* 620 5
s 988
= 722 989
imp 990 89
all 991
imp 992 89
* 1 989
+ 994 112
= 17 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 993 1000
imp 1001 89
imp 1002 89
imp 987 1003
imp 1004 89
imp 1005 89
imp 232 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
* 1 112
= 5 1015
imp 1016 89
imp 1014 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 964 1022
all 1023
all 1024
all 1025
* 5 780
s 1027
+ 1028 1
= 1029 258
imp 1030 89
all 1031
imp 1032 89
+ 263 1027
= 127 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1033 1039
imp 1040 89
imp 251 1041
imp 968 1042
all 1043
all 1044
= 619 989
imp 1046 89
all 1047
imp 1048 89
+ 994 127
= 17 1050
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
imp 1049 1055
imp 1056 89
imp 1057 89
imp 1045 1058
imp 1059 89
imp 1060 89
imp 232 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 1014 108
imp 1069 1070
all 1071
all 1072
all 1073
imp 108 1074
all 1075
all 1076
= 70 5
imp 1078 89
all 1079
imp 1080 89
imp 192 108
imp 1081 1082
all 1083
all 1084
imp 987 1058
imp 1086 89
imp 1087 89
imp 232 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1014 104
imp 1096 1097
all 1098
all 1099
all 1100
all 1101
imp 740 1042
all 1103
all 1104
imp 1105 834
imp 1106 89
imp 1107 89
imp 232 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
+ 747 569
= 169 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 1042
all 1122
all 1123
* 252 112
s 1125
+ 1126 1
+ 569 127
s 1128
* 1129 5
s 1130
= 1127 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 1125
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
imp 1144 89
imp 1124 1145
imp 1146 89
imp 1147 89
imp 232 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1116 1156
all 1157
all 1158
imp 845 1159
all 1160
all 1161
all 1162
= 169 747
imp 1164 89
all 1165
imp 1166 89
imp 1167 1042
all 1168
all 1169
* 846 5
s 1171
= 619 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 127
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 89
imp 1170 1186
imp 1187 89
imp 1188 89
imp 232 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1045 1003
imp 1198 89
imp 1199 89
imp 232 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 1081
imp 1197 1209
imp 132 1210
all 1211
all 1212
all 1213
all 1214
all 1215
imp 845 302
all 1217
all 1218
imp 302 1219
all 1220
= 289 252
imp 1222 89
all 1223
imp 1224 89
imp 1208 108
imp 1197 1226
imp 132 1227
imp 1225 1228
all 1229
all 1230
all 1231
all 1232
all 1233
= 169 780
imp 1235 89
all 1236
imp 1237 89
imp 1238 984
all 1239
all 1240
s 576
* 1242 5
s 1243
= 722 1244
imp 1245 89
all 1246
imp 1247 89
* 1 1244
+ 1249 112
= 17 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 1248 1255
imp 1256 89
imp 1257 89
imp 1241 1258
imp 1259 89
imp 1260 89
imp 232 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
all 1270
imp 1116 89
all 1272
imp 1273 89
hyp
spec 892 17 1275
spec 1274 112 1276
= 128 17
imp 1278 89
all 1279
imp 1280 89
imp 108 692
imp 1281 1282
+ 252 1
= 1284 17
imp 1285 89
all 1286
imp 1287 89
= 1284 5
imp 1289 89
all 1290
imp 1291 89
imp 108 1292
imp 1288 1293
all 1294
spec 125 17 1275
spec 1295 1 1296
spec 1283 5 1297
imp 1238 1042
all 1299
all 1300
+ 620 1
= 1302 1244
imp 1303 89
all 1304
imp 1305 89
+ 1249 252
= 17 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 1314 89
imp 1301 1315
imp 1316 89
imp 1317 89
imp 232 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
v n10
= 169 1327
imp 1328 89
all 1329
imp 1330 89
* 5 1327
s 1332
+ 1333 1
= 1334 258
imp 1335 89
all 1336
imp 1337 89
+ 263 1332
= 127 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 1338 1344
imp 1345 89
imp 251 1346
imp 1331 1347
all 1348
all 1349
+ 846 1
s 747
* 1352 5
s 1353
= 1351 1354
imp 1355 89
all 1356
imp 1357 89
* 1 1354
+ 1359 569
= 17 1360
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
imp 1358 1365
imp 1366 89
imp 1367 89
imp 1350 1368
imp 1369 89
imp 1370 89
imp 232 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1331 1042
all 1380
all 1381
= 722 1354
imp 1383 89
all 1384
imp 1385 89
+ 1359 112
= 17 1387
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1386 1392
imp 1393 89
imp 1394 89
imp 1382 1395
imp 1396 89
imp 1397 89
imp 232 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
imp 1406 692
imp 1379 1407
v n11
= 169 1409
imp 1410 89
all 1411
imp 1412 89
* 5 1409
s 1414
+ 1415 1
= 1416 258
imp 1417 89
all 1418
imp 1419 89
+ 263 1414
= 127 1421
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 1420 1426
imp 1427 89
imp 251 1428
imp 1413 1429
all 1430
all 1431
s 780
* 1433 5
s 1434
= 619 1435
imp 1436 89
all 1437
imp 1438 89
* 1 1435
+ 1440 127
= 17 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
imp 1439 1446
imp 1447 89
imp 1448 89
imp 1432 1449
imp 1450 89
imp 1451 89
imp 232 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1413 1347
all 1461
all 1462
= 722 1435
imp 1464 89
all 1465
imp 1466 89
+ 1440 112
= 17 1468
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 1467 1473
imp 1474 89
imp 1475 89
imp 1463 1476
imp 1477 89
imp 1478 89
imp 232 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 1487 108
imp 1460 1488
all 1489
v n12
* 5 1491
s 1492
+ 1493 1
= 1494 258
imp 1495 89
all 1496
imp 1497 89
+ 263 1492
= 127 1499
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1498 1504
imp 1505 89
imp 251 1506
imp 968 1507
all 1508
all 1509
imp 1510 1058
imp 1511 89
imp 1512 89
imp 232 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 968 1429
all 1522
all 1523
imp 1524 1003
imp 1525 89
imp 1526 89
imp 232 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 108
imp 1521 1536
all 1537
all 1538
= 1284 127
imp 1540 89
all 1541
imp 1542 89
+ 569 1
= 1544 5
imp 1545 89
all 1546
imp 1547 89
v n13
* 5 1549
s 1550
+ 1551 1
= 1552 258
imp 1553 89
all 1554
imp 1555 89
+ 263 1550
= 127 1557
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 1556 1562
imp 1563 89
imp 251 1564
imp 968 1565
all 1566
all 1567
imp 1568 1058
imp 1569 89
imp 1570 89
imp 232 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1579 1070
all 1580
all 1581
all 1582
imp 1548 1583
spec 1076 127 1275
spec 1584 112 1585
mp 1543 1586 1275
spec 1539 127 1587
spec 1490 17 1588
spec 1408 1 1589
mp 1326 1590 1275
mp 1269 1591 1275
mp 121 1298 1592
= 112 0
imp 1594 89
imp 1167 984
all 1596
all 1597
imp 1598 1186
imp 1599 89
imp 1600 89
imp 232 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
= 1544 252
imp 1610 89
all 1611
imp 1612 89
= 619 1354
imp 1614 89
all 1615
imp 1616 89
+ 1359 127
= 17 1618
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1617 1623
imp 1624 89
imp 1625 89
imp 1382 1626
imp 1627 89
imp 1628 89
imp 232 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1301 1258
imp 1638 89
imp 1639 89
imp 232 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1648 108
imp 1637 1649
imp 1613 1650
imp 1225 1651
= 289 569
imp 1653 89
all 1654
imp 1655 89
+ 576 1
= 1657 569
imp 1658 89
all 1659
imp 1660 89
imp 1463 1449
imp 1662 89
imp 1663 89
imp 232 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1350 1395
imp 1673 89
imp 1674 89
imp 232 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 108
imp 1672 1684
imp 1661 1685
imp 1656 1686
all 1687
= 289 576
imp 1689 89
all 1690
imp 1691 89
+ 747 1
= 1693 112
imp 1694 89
all 1695
imp 1696 89
= 169 1491
imp 1698 89
all 1699
imp 1700 89
imp 1701 1429
all 1702
all 1703
s 1327
* 1705 5
s 1706
= 619 1707
imp 1708 89
all 1709
imp 1710 89
* 1 1707
+ 1712 127
= 17 1713
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
imp 1711 1718
imp 1719 89
imp 1720 89
imp 1704 1721
imp 1722 89
imp 1723 89
imp 232 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 1536
imp 1697 1733
imp 1692 1734
all 1735
all 1736
= 289 747
imp 1738 89
all 1739
imp 1740 89
imp 1167 1507
all 1742
all 1743
imp 1744 1186
imp 1745 89
imp 1746 89
imp 232 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1510 1003
imp 1756 89
imp 1757 89
imp 232 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 108
imp 1755 1767
imp 132 1768
imp 1741 1769
all 1770
all 1771
all 1772
spec 1233 112 1275
spec 1773 127 1774
spec 1737 112 1775
spec 1688 1 1776
spec 1652 5 1777
= 0 112
imp 1779 89
= 2 127
imp 1781 89
all 1782
imp 1783 89
= 0 1
imp 1785 89
imp 1786 302
imp 97 1787
spec 210 0 1275
spec 1788 112 1789
spec 97 112 1275
mp 1784 1790 1791
refl 0
law 1793
subst 191 0 112 1275 1794
mp 1594 1275 1795
intro 1796
mp 1780 1792 1797
mp 417 1778 1798
mp 1543 1799 1275
mp 1269 1800 1275
mp 1609 1801 1275
mp 204 1275 1802
intro 1803
= 1 5
spec 110 1 1275
spec 109 5 1806
= 722 1172
imp 1808 89
all 1809
imp 1810 89
+ 1177 112
= 17 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
imp 1811 1817
imp 1818 89
imp 1819 89
imp 1598 1820
imp 1821 89
imp 1822 89
imp 232 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
= 619 1244
imp 1832 89
all 1833
imp 1834 89
+ 1249 127
= 17 1836
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 1835 1841
imp 1842 89
imp 1843 89
imp 1301 1844
imp 1845 89
imp 1846 89
imp 232 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1648 104
imp 1855 1856
imp 1350 1626
imp 1858 89
imp 1859 89
imp 232 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1683 104
imp 1868 1869
all 1870
imp 1524 1058
imp 1872 89
imp 1873 89
imp 232 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1535 104
imp 1882 1883
all 1884
all 1885
spec 1101 112 1275
spec 1886 112 1887
spec 1871 1 1888
spec 1857 5 1889
imp 568 1042
all 1891
all 1892
* 356 5
s 1894
= 619 1895
imp 1896 89
all 1897
imp 1898 89
* 1 1895
+ 1900 127
= 17 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1899 1906
imp 1907 89
imp 1908 89
imp 1893 1909
imp 1910 89
imp 1911 89
imp 232 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
= 128 252
imp 1921 89
all 1922
imp 1923 89
= 8 569
imp 1925 89
all 1926
imp 1927 89
= 252 1
imp 1928 1929
imp 1548 1930
spec 214 127 1275
spec 1931 112 1932
mp 1543 1933 1275
= 1 127
refl 112
law 1936
subst 1935 112 0 1275 1937
spec 97 127 1275
subst 1928 0 112 1938 1939
mp 1924 1934 1940
subst 1920 127 112 1941 1275
mp 1831 1890 1942
mp 1609 1943 1275
mp 1805 1807 1944
mp 204 1275 1945
intro 1946
mp 1595 1804 1947
intro 1948
dne 1949
mp 204 1593 1950
mp 117 1275 1951
intro 1952
gen 1953
mp 1271 1277 1954
intro 1955
dne 1956
intro 1957
intro 1958
gen 1959
gen 1960
intro 1961
gen 1962
gen 1963
intro 1964
= 311 5
imp 1966 89
all 1967
imp 1968 89
imp 192 121
imp 1969 1970
spec 1084 5 1275
spec 1971 1 1972
imp 1238 1347
all 1974
all 1975
imp 1976 1315
imp 1977 89
imp 1978 89
imp 232 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1167 1347
all 1988
all 1989
imp 1990 1820
imp 1991 89
imp 1992 89
imp 232 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 1969
imp 1987 2002
imp 1543 2003
imp 1331 1429
all 2005
all 2006
imp 2007 1626
imp 2008 89
imp 2009 89
imp 232 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 1238 1429
all 2019
all 2020
imp 2021 1258
imp 2022 89
imp 2023 89
imp 232 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2032 1081
imp 2018 2033
imp 1613 2034
all 2035
= 1657 112
imp 2037 89
all 2038
imp 2039 89
imp 1413 1507
all 2041
all 2042
imp 2043 1449
imp 2044 89
imp 2045 89
imp 232 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 1766 1081
imp 2054 2055
imp 2040 2056
all 2057
all 2058
imp 1167 1565
all 2060
all 2061
imp 2062 1186
imp 2063 89
imp 2064 89
imp 232 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 1568 1003
imp 2074 89
imp 2075 89
imp 232 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 1081
imp 2073 2085
imp 132 2086
all 2087
all 2088
all 2089
spec 1215 127 1275
spec 2090 112 2091
spec 2059 17 2092
spec 2036 5 2093
spec 2004 1 2094
mp 132 2095 1275
mp 1197 2096 1275
mp 1208 2097 1275
mp 1081 1973 2098
imp 302 1786
spec 189 0 1275
spec 2100 1 2101
imp 2001 302
imp 740 1429
all 2104
all 2105
imp 2106 834
imp 2107 89
imp 2108 89
imp 232 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 302
all 2118
spec 1220 127 1275
mp 1225 2120 1275
spec 2119 17 2121
spec 2103 1 2122
mp 1208 2123 1275
mp 302 2102 2124
refl 1
law 2126
subst 1805 1 0 1275 2127
mp 1785 2125 2128
intro 2129
mp 192 2099 2130
intro 2131
intro 2132
intro 2133
intro 2134
gen 2135
gen 2136
gen 2137
gen 2138
gen 2139
mp 1234 1965 2140
intro 2141
imp 964 302
all 2143
imp 1218 2144
all 2145
imp 936 302
all 2147
ind 1218
imp 236 830
all 2150
all 2151
imp 2152 925
imp 2153 89
imp 2154 89
imp 232 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 937
spec 939 5 1275
spec 2164 1 2165
mp 936 2166 1275
subst 1805 1 51 2167 2127
spec 92 51 1275
subst 302 51 1 2168 2169
intro 2170
gen 2171
mp 2148 2149 2172
= 169 1242
imp 2174 89
all 2175
imp 2176 89
imp 2177 984
all 2178
all 2179
s 620
* 2181 5
s 2182
= 722 2183
imp 2184 89
all 2185
imp 2186 89
* 1 2183
+ 2188 112
= 17 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 2187 2194
imp 2195 89
imp 2196 89
imp 2180 2197
imp 2198 89
imp 2199 89
imp 232 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 1170 1820
imp 2209 89
imp 2210 89
imp 232 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
* 1 127
= 5 2220
imp 2221 89
imp 2219 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2208 2227
imp 850 1042
all 2229
all 2230
imp 2231 953
imp 2232 89
imp 2233 89
imp 232 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 968 1347
all 2243
all 2244
imp 2245 1003
imp 2246 89
imp 2247 89
imp 232 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
* 1 252
= 5 2257
imp 2258 89
imp 2256 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2242 2264
all 2265
spec 1025 17 1275
spec 2266 5 2267
spec 2228 1 2268
mp 964 2269 1275
= 1 17
mp 1016 1275 1275
intro 2272
intro 2273
mp 1018 1275 2274
intro 2275
dne 2276
refl 5
law 2278
subst 2271 5 1015 2277 2279
spec 309 1 1275
spec 308 112 2281
imp 2219 302
spec 2283 1 1275
mp 1014 1275 1275
intro 2285
intro 2286
mp 1018 1275 2287
intro 2288
dne 2289
mp 1014 2284 2290
mp 302 2282 2291
mp 417 2292 1275
subst 302 1015 5 2280 2293
mp 298 1275 2294
intro 2295
gen 2296
mp 1021 2270 2297
intro 2298
dne 2299
intro 2300
gen 2301
intro 2302
gen 2303
mp 2146 2173 2304
intro 2305
gen 2306
mp 1221 2142 2307
intro 2308
imp 2117 89
all 2310
imp 740 1507
all 2312
all 2313
imp 2314 834
imp 2315 89
imp 2316 89
imp 232 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
spec 892 252 1275
spec 2328 1 2329
* 127 1
= 2331 112
imp 2332 89
all 2333
imp 2334 89
* 252 1
= 2336 5
imp 2337 89
all 2338
imp 2339 89
imp 2021 1315
imp 2341 89
imp 2342 89
imp 232 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
* 569 112
s 2352
+ 2353 1
= 2354 1244
imp 2355 89
all 2356
imp 2357 89
+ 1249 2352
= 17 2359
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 2358 2364
imp 2365 89
imp 2366 89
imp 2021 2367
imp 2368 89
imp 2369 89
imp 232 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 1331 1507
all 2379
all 2380
* 576 127
s 2382
+ 2383 1
= 2384 1354
imp 2385 89
all 2386
imp 2387 89
+ 1359 2382
= 17 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2388 2394
imp 2395 89
imp 2396 89
imp 2381 2397
imp 2398 89
imp 2399 89
imp 232 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2381 1395
imp 2409 89
imp 2410 89
imp 232 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
* 127 5
= 2420 1
imp 2419 2421
imp 2408 2422
imp 1413 1565
all 2424
all 2425
imp 2426 1449
imp 2427 89
imp 2428 89
imp 232 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2426 1476
imp 2438 89
imp 2439 89
imp 232 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 104
imp 2437 2449
all 2450
v n14
* 5 2452
s 2453
+ 2454 1
= 2455 258
imp 2456 89
all 2457
imp 2458 89
+ 263 2453
= 127 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2459 2465
imp 2466 89
imp 251 2467
imp 968 2468
all 2469
all 2470
imp 2471 1058
imp 2472 89
imp 2473 89
imp 232 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2471 1003
imp 2483 89
imp 2484 89
imp 232 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 104
imp 2482 2494
all 2495
all 2496
spec 1101 569 1275
spec 2497 127 2498
spec 2451 311 2499
spec 2423 17 2500
imp 568 1507
all 2502
all 2503
= 2384 1895
imp 2505 89
all 2506
imp 2507 89
+ 1900 2382
= 17 2509
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 2508 2514
imp 2515 89
imp 2516 89
imp 2504 2517
imp 2518 89
imp 2519 89
imp 232 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
+ 1409 576
= 169 2529
imp 2530 89
all 2531
imp 2532 89
imp 2533 1507
all 2534
all 2535
* 576 112
s 2537
+ 2538 1
+ 780 252
s 2540
* 2541 5
s 2542
= 2539 2543
imp 2544 89
all 2545
imp 2546 89
* 1 2543
+ 2548 2537
= 17 2549
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 2547 2554
imp 2555 89
imp 2556 89
imp 2536 2557
imp 2558 89
imp 2559 89
imp 232 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 1766 2568
imp 740 1565
all 2570
all 2571
imp 2572 834
imp 2573 89
imp 2574 89
imp 232 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
+ 1491 569
= 169 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 1565
all 2589
all 2590
* 747 112
s 2592
+ 2593 1
+ 1327 127
s 2595
* 2596 5
s 2597
= 2594 2598
imp 2599 89
all 2600
imp 2601 89
* 1 2598
+ 2603 2592
= 17 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2602 2609
imp 2610 89
imp 2611 89
imp 2591 2612
imp 2613 89
imp 2614 89
imp 232 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2583 2623
all 2624
imp 2007 1368
imp 2626 89
imp 2627 89
imp 232 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2043 1476
imp 2637 89
imp 2638 89
imp 232 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 740 2468
all 2648
all 2649
imp 2650 834
imp 2651 89
imp 2652 89
imp 232 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
+ 1549 569
= 169 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 2468
all 2667
all 2668
+ 1409 127
s 2670
* 2671 5
s 2672
= 1127 2673
imp 2674 89
all 2675
imp 2676 89
* 1 2673
+ 2678 1125
= 17 2679
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
imp 2677 2684
imp 2685 89
imp 2686 89
imp 2669 2687
imp 2688 89
imp 2689 89
imp 232 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2661 2698
all 2699
all 2700
imp 2647 2701
v n15
* 5 2703
s 2704
+ 2705 1
= 2706 258
imp 2707 89
all 2708
imp 2709 89
+ 263 2704
= 127 2711
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
imp 2710 2716
imp 2717 89
imp 251 2718
imp 740 2719
all 2720
all 2721
imp 2722 834
imp 2723 89
imp 2724 89
imp 232 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 1121 2719
all 2734
all 2735
imp 2736 1145
imp 2737 89
imp 2738 89
imp 232 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2733 2747
all 2748
all 2749
imp 2583 2750
all 2751
spec 1162 569 1275
spec 2752 252 2753
spec 2702 112 2754
mp 2636 2755 1275
spec 2625 5 2756
spec 2569 1 2757
mp 2117 2758 1275
subst 2528 532 127 1275 2759
mp 2378 2501 2760
mp 2351 2761 1275
= 311 311
= 2331 2420
imp 2764 89
spec 2765 1 1275
refl 311
law 2767
mp 2763 2766 2768
intro 2769
subst 2340 311 17 2762 2770
mp 2335 1275 2771
intro 2772
gen 2773
mp 2311 2330 2774
intro 2775
dne 2776
mp 315 1275 2777
intro 2778
gen 2779
mp 131 1275 2780
intro 2781
dne 2782
intro 2783
intro 2784
intro 2785
gen 2786
gen 2787
gen 2788
gen 2789
gen 2790
mp 1216 2309 2791
intro 2792
+ 747 846
= 169 2794
imp 2795 89
all 2796
imp 2797 89
imp 2798 1042
all 2799
all 2800
+ 569 618
s 2802
* 2803 5
s 2804
= 1127 2805
imp 2806 89
all 2807
imp 2808 89
* 1 2805
+ 2810 1125
= 17 2811
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
imp 2809 2816
imp 2817 89
imp 2818 89
imp 2801 2819
imp 2820 89
imp 2821 89
imp 232 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2242 2830
all 2831
imp 1158 2832
all 2833
imp 236 984
all 2835
all 2836
imp 2837 925
imp 2838 89
imp 2839 89
imp 232 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
+ 576 0
= 169 2849
imp 2850 89
all 2851
imp 2852 89
imp 2853 984
all 2854
all 2855
* 127 112
s 2857
+ 2858 1
+ 252 0
s 2860
* 2861 5
s 2862
= 2859 2863
imp 2864 89
all 2865
imp 2866 89
* 1 2863
+ 2868 2857
= 17 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2867 2874
imp 2875 89
imp 2876 89
imp 2856 2877
imp 2878 89
imp 2879 89
imp 232 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2848 2888
all 2889
ind 1158
+ 747 0
= 169 2892
imp 2893 89
all 2894
imp 2895 89
imp 2896 1042
all 2897
all 2898
+ 569 0
s 2900
* 2901 5
s 2902
= 722 2903
imp 2904 89
all 2905
imp 2906 89
* 1 2903
+ 2908 112
= 17 2909
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 2907 2914
imp 2915 89
imp 2916 89
imp 2899 2917
imp 2918 89
imp 2919 89
imp 232 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
= 1 69
= 70 17
imp 236 1042
all 2931
all 2932
imp 2933 925
imp 2934 89
imp 2935 89
imp 232 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 937
spec 939 112 1275
spec 2945 1 2946
mp 2848 2947 1275
subst 1805 1 51 2948 2127
spec 53 5 1275
subst 2930 51 1 2949 2950
refl 59
law 2952
subst 2929 59 5 2951 2953
= 1302 1895
imp 2955 89
all 2956
imp 2957 89
+ 1900 252
= 17 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 2958 2964
imp 2965 89
imp 2966 89
imp 1893 2967
imp 2968 89
imp 2969 89
imp 232 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
+ 17 0
+ 112 0
= 1 2980
add0 17
law 2982
refl 2979
law 2984
subst 2981 2979 17 2983 2985
subst 2978 17 2979 2986 1275
subst 2928 5 59 2954 2987
intro 2988
gen 2989
mp 2890 2891 2990
imp 2177 1347
all 2992
all 2993
imp 2994 2197
imp 2995 89
imp 2996 89
imp 232 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 1167 1429
all 3006
all 3007
imp 3008 1820
imp 3009 89
imp 3010 89
imp 232 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
* 1 569
= 5 3020
imp 3021 89
imp 3019 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3005 3027
imp 850 1429
all 3029
all 3030
imp 3031 953
imp 3032 89
imp 3033 89
imp 232 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
* 1 576
= 5 3043
imp 3044 89
imp 1766 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3042 3050
all 3051
spec 1025 127 1275
spec 3052 5 3053
spec 3028 1 3054
mp 2242 3055 1275
+ 780 1242
= 169 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 1347
all 3062
all 3063
* 569 127
s 3065
+ 3066 1
+ 576 620
s 3068
* 3069 5
s 3070
= 3067 3071
imp 3072 89
all 3073
imp 3074 89
* 1 3071
+ 3076 3065
= 17 3077
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
imp 3075 3082
imp 3083 89
imp 3084 89
imp 3064 3085
imp 3086 89
imp 3087 89
imp 232 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
+ 1327 1352
= 169 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 1429
all 3102
all 3103
s 2794
* 3105 5
s 3106
= 722 3107
imp 3108 89
all 3109
imp 3110 89
* 1 3107
+ 3112 112
= 17 3113
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
imp 3111 3118
imp 3119 89
imp 3120 89
imp 3104 3121
imp 3122 89
imp 3123 89
imp 232 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
* 311 252
* 2420 569
= 3134 1
* 112 2257
* 127 894
= 3137 2331
subst 2271 5 2257 1275 2279
refl 3136
law 3140
subst 3138 2257 5 3139 3141
* 1 854
= 1 3137
= 3137 1
* 1015 252
* 5 127
* 3147 1
* 5 2331
= 3148 3149
spec 86 1 1275
spec 85 112 3151
spec 3150 252 3152
= 3134 3020
= 2331 2220
spec 66 112 1275
spec 3155 1 3156
refl 3133
law 3158
subst 3154 311 1015 3157 3159
= 1 3134
* 2420 1
* 127 59
= 3162 3163
* 252 5
* 3165 1
* 252 59
= 3166 3167
all 3168
spec 86 112 1275
spec 3169 1 3170
spec 3164 252 3171
subst 3161 3133 3136 3172 3159
subst 3145 3133 3146 3160 3173
subst 3145 3146 3143 3153 3174
subst 3144 3136 3143 3175 3141
subst 3135 3146 3143 3153 3160
subst 3135 3143 3136 3176 3177
subst 3135 3136 148 3142 3178
imp 568 1429
all 3180
all 3181
* 2382 780
s 3183
+ 3184 1
= 3185 1895
imp 3186 89
all 3187
imp 3188 89
+ 1900 3183
= 17 3190
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 3189 3195
imp 3196 89
imp 3197 89
imp 3182 3198
imp 3199 89
imp 3200 89
imp 232 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
s 133
+ 127 168
+ 252 112
s 3212
= 3213 1
+ 17 127
+ 51 3215
+ 252 356
= 1 3217
= 3217 1
+ 51 17
+ 127 3220
+ 51 112
+ 252 3222
= 3223 1
+ 51 133
+ 51 3212
= 3226 289
+ 1 252
= 1284 3228
spec 15 127 1275
spec 3229 17 3230
refl 3225
law 3232
subst 3227 133 3215 3231 3233
+ 252 289
+ 51 1284
= 3235 3236
+ 569 8
+ 5 1544
= 3238 3239
all 3240
spec 34 127 1275
spec 3241 51 3242
spec 3237 17 3243
subst 3224 3225 3216 3234 3244
= 3217 1284
= 356 1
+ 17 51
+ 1 112
= 113 3249
spec 15 17 1275
spec 3250 51 3251
+ 112 51
= 1 3253
= 3253 1
s 2979
s 2980
= 3257 193
refl 3256
law 3259
subst 3258 2979 17 2983 3260
addS 17 0
law 3262
subst 3255 3256 168 3261 3263
refl 3248
law 3265
subst 3254 3248 168 3264 3266
subst 3247 3248 3220 3252 3267
refl 3211
law 3269
subst 3246 168 3220 3268 3270
subst 3219 3221 3216 3245 3271
subst 3218 3211 3216 3272 3270
+ 3215 51
+ 112 252
+ 3275 51
= 3276 1
+ 51 127
+ 17 3278
+ 112 289
+ 51 113
= 3280 3281
+ 127 8
+ 5 128
= 3283 3284
all 3285
spec 34 17 1275
spec 3286 51 3287
spec 3282 127 3288
+ 127 51
+ 17 3290
+ 252 51
+ 112 3292
= 3293 113
spec 3229 51 3230
refl 3291
law 3296
subst 3294 3290 3278 3295 3297
+ 3275 1
+ 112 1284
= 3299 3300
+ 127 5
+ 3302 1
= 3303 3283
all 3304
spec 23 17 1275
spec 3305 127 3306
spec 3301 51 3307
subst 3277 3291 3279 3298 3308
subst 3277 3279 3216 3289 3309
s 3215
= 1 3276
+ 3215 0
s 3313
+ 3275 0
s 3315
= 3316 193
add0 3215
law 3318
refl 3314
law 3320
subst 3317 3313 3215 3319 3321
addS 3215 0
law 3323
subst 3277 3314 3311 3322 3324
refl 3274
law 3326
subst 3312 3274 3311 3325 3327
= 3213 193
refl 3210
law 3330
subst 3329 133 3215 3231 3331
subst 3214 3311 3274 3328 3332
subst 3214 3274 3216 3310 3333
subst 3214 3216 3211 3273 3334
+ 780 576
= 169 3336
imp 3337 89
all 3338
imp 3339 89
imp 3340 1347
all 3341
all 3342
+ 576 252
s 3344
* 3345 5
s 3346
= 2354 3347
imp 3348 89
all 3349
imp 3350 89
* 1 3347
+ 3352 2352
= 17 3353
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 3351 3358
imp 3359 89
imp 3360 89
imp 3343 3361
imp 3362 89
imp 3363 89
imp 232 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
+ 1327 747
= 169 3373
imp 3374 89
all 3375
imp 3376 89
imp 3377 1429
all 3378
all 3379
s 1117
* 3381 5
s 3382
= 722 3383
imp 3384 89
all 3385
imp 3386 89
* 1 3383
+ 3388 112
= 17 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 3387 3394
imp 3395 89
imp 3396 89
imp 3380 3397
imp 3398 89
imp 3399 89
imp 232 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
s 3373
= 169 3409
imp 3410 89
all 3411
imp 3412 89
imp 3413 1429
all 3414
all 3415
* 112 780
s 3417
+ 3418 1
s 3381
* 3420 5
s 3421
= 3419 3422
imp 3423 89
all 3424
imp 3425 89
* 1 3422
+ 3427 3417
= 17 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 3426 3433
imp 3434 89
imp 3435 89
imp 3416 3436
imp 3437 89
imp 3438 89
imp 232 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3408 3447
imp 850 1507
all 3449
all 3450
* 112 1327
s 3452
+ 3453 1
= 3454 859
imp 3455 89
all 3456
imp 3457 89
+ 864 3452
= 17 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 3458 3464
imp 3465 89
imp 3466 89
imp 3451 3467
imp 3468 89
imp 3469 89
imp 232 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 2325 3478
all 3479
spec 887 252 1275
spec 3480 133 3481
spec 3448 311 3482
= 2539 3383
imp 3484 89
all 3485
imp 3486 89
+ 3388 2537
= 17 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 3487 3493
imp 3494 89
imp 3495 89
imp 3380 3496
imp 3497 89
imp 3498 89
imp 232 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3019 3507
spec 3508 1 1275
mp 2256 3509 1275
mp 3372 3483 3510
subst 3209 3210 3211 3335 3511
subst 3132 3133 148 3179 3512
intro 3513
mp 2258 1275 1275
intro 3515
intro 3516
mp 2260 1275 3517
intro 3518
dne 3519
mp 2258 3514 3520
intro 3521
mp 2256 1275 1275
intro 3523
intro 3524
mp 2260 1275 3525
intro 3526
dne 3527
mp 2256 3522 3528
intro 3529
mp 2261 3530 1275
mp 3096 1275 3531
intro 3532
gen 3533
mp 2263 3056 3534
intro 3535
dne 3536
intro 3537
gen 3538
intro 3539
gen 3540
mp 2834 2991 3541
intro 3542
gen 3543
gen 3544
gen 3545
mp 1163 2793 3546
intro 3547
= 619 2183
imp 3549 89
all 3550
imp 3551 89
+ 2188 127
= 17 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 3552 3558
imp 3559 89
imp 3560 89
imp 2180 3561
imp 3562 89
imp 3563 89
imp 232 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 2208 104
imp 3572 3573
all 3574
all 3575
imp 1100 3576
all 3577
= 619 219
imp 3579 89
all 3580
imp 3581 89
+ 224 127
= 17 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3582 3588
imp 3589 89
imp 3590 89
imp 2152 3591
imp 3592 89
imp 3593 89
imp 232 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 2163 104
imp 3602 3603
all 3604
all 3605
ind 1100
= 17 1
imp 2848 937
spec 939 17 1275
spec 3609 1 3610
mp 2163 3611 1275
subst 1805 1 51 3612 2127
spec 3609 5 3610
mp 3602 3614 1275
subst 3608 51 1 3613 3615
intro 3616
intro 3617
gen 3618
gen 3619
mp 3606 3607 3620
= 17 2220
imp 3622 89
imp 2219 3623
imp 3624 89
imp 3625 89
all 3626
= 169 1352
imp 3628 89
all 3629
imp 3630 89
imp 3631 1042
all 3632
all 3633
s 846
* 3635 5
s 3636
= 722 3637
imp 3638 89
all 3639
imp 3640 89
* 1 3637
+ 3642 112
= 17 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 3641 3648
imp 3649 89
imp 3650 89
imp 3634 3651
imp 3652 89
imp 3653 89
imp 232 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 1976 1258
imp 3663 89
imp 3664 89
imp 232 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 2259
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3662 3678
imp 850 1347
all 3680
all 3681
imp 3682 953
imp 3683 89
imp 3684 89
imp 232 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 1535 3022
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3693 3698
all 3699
spec 1025 112 1275
spec 3700 17 3701
spec 3679 5 3702
mp 3572 3703 1275
= 17 2257
imp 3705 89
imp 3673 3706
imp 3707 89
imp 3708 89
all 3709
= 619 3637
imp 3711 89
all 3712
imp 3713 89
+ 3642 127
= 17 3715
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 3714 3720
imp 3721 89
imp 3722 89
imp 3634 3723
imp 3724 89
imp 3725 89
imp 232 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
= 169 1433
imp 3735 89
all 3736
imp 3737 89
imp 3738 1347
all 3739
all 3740
s 1242
* 3742 5
s 3743
= 722 3744
imp 3745 89
all 3746
imp 3747 89
* 1 3744
+ 3749 112
= 17 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3748 3755
imp 3756 89
imp 3757 89
imp 3741 3758
imp 3759 89
imp 3760 89
imp 232 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 2007 1395
imp 3770 89
imp 3771 89
imp 232 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 3022
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3769 3785
spec 3052 112 3053
spec 3786 5 3787
mp 3734 3788 1275
= 112 17
= 127 1
* 17 569
= 3792 1
= 1 112
mp 3705 1275 1275
intro 3795
intro 3796
mp 3707 1275 3797
intro 3798
dne 3799
refl 17
law 3801
subst 3794 17 2257 3800 3802
= 3792 3020
imp 1976 1844
imp 3805 89
imp 3806 89
imp 232 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
= 1302 1354
imp 3816 89
all 3817
imp 3818 89
+ 1359 252
= 17 3820
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
imp 3819 3825
imp 3826 89
imp 3827 89
imp 2007 3828
imp 3829 89
imp 3830 89
imp 232 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3780 3608
imp 3839 3840
imp 2647 104
imp 2054 3842
all 3843
spec 3844 5 1275
spec 3841 1 3845
= 112 253
imp 3847 89
imp 3815 3848
mp 3815 1275 1275
intro 3850
intro 3851
mp 3849 1275 3852
intro 3853
dne 3854
mp 3815 3846 3855
mp 3673 1275 1275
intro 3857
intro 3858
mp 3707 1275 3859
intro 3860
dne 3861
mp 3673 3856 3862
refl 253
law 3864
subst 3804 5 1 3863 3865
subst 3793 2257 17 3803 3866
mp 3847 1275 1275
intro 3868
intro 3869
mp 3849 1275 3870
intro 3871
dne 3872
subst 3791 253 17 3867 3873
mp 3790 1275 3874
intro 3875
gen 3876
mp 3710 3789 3877
intro 3878
dne 3879
mp 37 1275 3880
intro 3881
gen 3882
mp 3627 3704 3883
intro 3884
dne 3885
intro 3886
intro 3887
gen 3888
gen 3889
intro 3890
gen 3891
mp 3578 3621 3892
gen 3893
mp 1102 3548 3894
intro 3895
+ 148 1
= 3897 17
imp 3898 89
all 3899
imp 3900 89
= 113 148
imp 3902 89
all 3903
imp 3904 89
= 128 146
imp 3906 89
all 3907
imp 3908 89
= 147 5
imp 3910 89
all 3911
imp 3912 89
imp 3913 692
imp 3909 3914
spec 1295 70 1296
spec 3915 5 3916
= 128 2420
imp 3918 89
all 3919
imp 3920 89
imp 302 3921
spec 332 17 1275
spec 3922 1 3923
spec 1788 1 1789
spec 97 1 1275
mp 97 3925 3926
subst 191 0 1 1275 1794
mp 191 1275 3928
intro 3929
mp 1786 3927 3930
mp 302 3924 3931
mp 3905 3917 3932
= 148 1
imp 3934 3913
spec 110 70 1275
spec 3935 5 3936
mp 1078 3937 1275
mp 3901 3933 3938
intro 3939
= 5 0
* 17 0
mul0 17
law 3943
= 148 311
refl 70
law 3946
subst 3945 1 0 1275 3947
subst 3934 3942 0 3944 3948
= 1 148
subst 3950 70 5 1275 3947
subst 3608 70 0 3949 3951
mp 3941 1275 3952
intro 3953
mp 192 3940 3954
mp 117 1275 3955
intro 3956
gen 3957
mp 1080 1275 3958
intro 3959
dne 3960
intro 3961
intro 3962
gen 3963
gen 3964
mp 1085 3896 3965
intro 3966
imp 2177 1042
all 3968
all 3969
imp 3970 3561
imp 3971 89
imp 3972 89
imp 232 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 2208 108
imp 3981 3982
all 3983
all 3984
imp 1073 3985
all 3986
imp 2837 3591
imp 3988 89
imp 3989 89
imp 232 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 2163 108
imp 3998 3999
all 4000
all 4001
ind 1073
imp 3608 121
spec 110 5 1275
spec 4004 1 4005
spec 2945 5 2946
mp 3998 4007 1275
subst 2271 5 51 4008 2279
= 51 1
refl 51
law 4011
subst 4010 51 1 3613 4012
subst 1805 51 5 4009 4013
mp 104 4006 4014
intro 4015
intro 4016
gen 4017
gen 4018
mp 4002 4003 4019
imp 2001 3706
imp 4021 89
imp 4022 89
all 4023
imp 3631 1347
all 4025
all 4026
imp 4027 3651
imp 4028 89
imp 4029 89
imp 232 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 2032 3022
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4038 4043
spec 3052 17 3053
spec 4044 5 4045
mp 3981 4046 1275
* 17 576
+ 4048 1
= 4049 112
imp 4050 89
all 4051
imp 4052 89
= 128 4048
imp 4054 89
all 4055
imp 4056 89
* 112 747
= 1284 4058
imp 4059 89
all 4060
imp 4061 89
+ 4058 1
= 4063 5
imp 4064 89
all 4065
imp 4066 89
imp 4067 1292
imp 4062 4068
= 1544 17
imp 4070 89
all 4071
imp 4072 89
imp 108 1548
imp 4073 4074
all 4075
spec 125 112 1275
spec 4076 894 4077
spec 4069 17 4078
= 112 894
imp 3791 1292
spec 110 112 1275
spec 4081 894 4082
mp 4080 4083 1275
mp 4057 4079 4084
+ 894 1
= 4086 112
imp 4087 89
all 4088
imp 4089 89
= 4049 894
imp 4091 89
all 4092
imp 4093 89
= 4063 4048
imp 4095 89
all 4096
imp 4097 89
= 4049 5
imp 4099 89
all 4100
imp 4101 89
imp 4102 4067
imp 4098 4103
* 127 780
+ 4105 1
= 4106 17
imp 4107 89
all 4108
imp 4109 89
= 4106 5
imp 4111 89
all 4112
imp 4113 89
imp 108 4114
imp 4110 4115
all 4116
spec 125 894 1275
spec 4117 2257 4118
spec 4104 17 4119
= 1693 5
imp 4121 89
all 4122
imp 4123 89
= 4063 69
imp 4125 89
all 4126
imp 4127 89
imp 4124 4128
imp 117 4129
= 1284 112
imp 4131 89
all 4132
imp 4133 89
* 252 17
+ 4135 1
= 4136 148
imp 4137 89
all 4138
imp 4139 89
imp 108 4140
imp 4134 4141
all 4142
all 4143
spec 157 5 1275
spec 4144 1 4145
spec 155 569 4146
spec 4130 252 4147
imp 2021 1844
imp 4149 89
imp 4150 89
imp 232 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 2381 3828
imp 4160 89
imp 4161 89
imp 232 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 3780 121
imp 4170 4171
imp 2647 108
imp 2437 4173
all 4174
spec 4175 5 1275
spec 4172 1 4176
mp 4159 4177 1275
mp 3673 4178 1275
mp 108 4148 4179
mp 1661 4180 1275
mp 4094 4120 4181
= 2257 17
= 894 1
imp 4184 4102
spec 110 2257 1275
spec 4185 17 4186
subst 3794 17 2257 1275 3802
mp 4183 4187 4188
mp 4090 4182 4189
mp 4053 4085 4190
intro 4191
mp 3705 4192 3800
intro 4193
mp 3673 4194 3862
intro 4195
mp 3708 4196 1275
mp 132 1275 4197
intro 4198
gen 4199
mp 3710 3789 4200
intro 4201
dne 4202
intro 4203
mp 4021 1275 3797
intro 4205
dne 4206
mp 3705 4204 4207
intro 4208
mp 2001 1275 1275
intro 4210
intro 4211
mp 4021 1275 4212
intro 4213
dne 4214
mp 2001 4209 4215
intro 4216
mp 4022 4217 1275
mp 117 1275 4218
intro 4219
gen 4220
mp 4024 4047 4221
intro 4222
dne 4223
intro 4224
intro 4225
gen 4226
gen 4227
intro 4228
gen 4229
mp 3987 4020 4230
intro 4231
gen 4232
gen 4233
mp 1077 3967 4234
intro 4235
imp 3627 89
= 112 2257
imp 4238 89
imp 3673 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
* 620 17
s 4245
= 7 4246
imp 4247 89
all 4248
imp 4249 89
* 1 4246
+ 4251 5
= 112 4252
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
imp 4250 4257
imp 4258 89
imp 4259 89
all 4260
= 252 244
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
imp 242 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
all 4271
spec 393 5 1275
spec 4272 1 4273
spec 391 112 4274
= 127 3020
imp 4276 89
imp 3780 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
spec 4280 1 1275
= 127 225
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
imp 223 4288
imp 4289 89
= 569 244
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
imp 242 4295
imp 4296 89
= 569 1034
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 1033 4302
imp 4303 89
imp 4297 4304
imp 1167 4305
all 4306
all 4307
= 169 1172
imp 4309 89
all 4310
imp 4311 89
+ 1177 17
= 127 4313
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
imp 4312 4318
imp 4319 89
imp 4320 89
imp 4308 4321
imp 4322 89
imp 4323 89
imp 4290 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
spec 3671 17 1275
* 51 17
s 4331
= 217 4332
imp 4333 89
all 4334
imp 4335 89
* 1 4332
+ 4337 51
= 112 4338
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
imp 4336 4343
imp 4344 89
* 256 127
s 4346
= 971 4347
imp 4348 89
all 4349
imp 4350 89
* 1 4347
+ 4352 969
= 252 4353
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 4351 4358
imp 4359 89
imp 804 4360
imp 968 4361
all 4362
all 4363
imp 4364 4260
imp 4365 89
imp 4366 89
imp 4345 4367
imp 4368 89
spec 4327 5 1275
mp 4345 1275 1275
= 722 1352
imp 4372 89
all 4373
imp 4374 89
= 7 441
imp 4376 89
all 4377
imp 4378 89
* 1 441
+ 4380 5
= 569 4381
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 4379 4386
imp 4387 89
s 356
* 4389 252
s 4390
= 1029 4391
imp 4392 89
all 4393
imp 4394 89
* 1 4391
+ 4396 1027
= 569 4397
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 4395 4402
imp 4403 89
imp 4388 4404
imp 4375 4405
* 256 569
s 4407
= 1334 4408
imp 4409 89
all 4410
imp 4411 89
* 1 4408
+ 4413 1332
= 576 4414
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
imp 4412 4419
imp 4420 89
imp 585 4421
imp 3738 4422
all 4423
spec 4424 5 1275
spec 4406 1 4425
= 1657 1242
imp 4427 89
all 4428
imp 4429 89
= 722 747
imp 4431 89
all 4432
imp 4433 89
= 722 5
imp 4435 89
all 4436
imp 4437 89
imp 4124 4438
imp 4434 4439
= 619 17
imp 4441 89
all 4442
imp 4443 89
= 619 5
imp 4445 89
all 4446
imp 4447 89
imp 108 4448
imp 4444 4449
all 4450
spec 125 6 1275
spec 4451 569 4452
spec 4440 846 4453
mp 968 4454 1275
spec 102 569 1275
mp 4430 4455 4456
mp 2177 4426 4457
mp 804 4458 1275
intro 4459
intro 4460
gen 4461
gen 4462
mp 4364 1275 4463
mp 4259 4464 1275
intro 4465
mp 4366 4371 4466
intro 4467
mp 4369 4370 4468
intro 4469
mp 4329 4330 4470
intro 4471
mp 3673 1275 4472
* 2181 17
s 4474
= 896 4475
imp 4476 89
all 4477
imp 4478 89
* 1 4475
+ 4480 894
= 112 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 4479 4486
imp 4487 89
= 619 4475
imp 4489 89
all 4490
imp 4491 89
+ 4480 127
= 112 4493
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 4492 4498
imp 4499 89
* 3635 112
s 4501
= 1302 4502
imp 4503 89
all 4504
imp 4505 89
* 1 4502
+ 4507 252
= 127 4508
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 4506 4513
imp 4514 89
= 7 4502
imp 4516 89
all 4517
imp 4518 89
+ 4507 5
= 127 4520
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
imp 4519 4525
imp 4526 89
imp 4527 3791
imp 4515 4528
* 3742 127
s 4530
= 169 4531
imp 4532 89
all 4533
imp 4534 89
* 1 4531
+ 4536 17
= 252 4537
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
imp 4535 4542
imp 4543 89
= 7 4531
imp 4545 89
all 4546
imp 4547 89
+ 4536 5
= 252 4549
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
imp 4548 4554
imp 4555 89
imp 4556 104
imp 4544 4557
all 4558
= 169 441
imp 4560 89
all 4561
imp 4562 89
+ 4380 17
= 569 4564
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 4563 4569
imp 4570 89
imp 4388 104
imp 4571 4572
all 4573
all 4574
= 576 519
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
imp 517 4580
imp 4581 89
= 576 674
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
imp 673 4587
imp 4588 89
imp 4589 104
imp 4582 4590
all 4591
all 4592
all 4593
spec 687 17 1275
spec 4594 5 4595
spec 4575 618 4596
spec 4559 112 4597
spec 4529 2257 4598
mp 4500 4599 1275
= 1302 620
imp 4601 89
all 4602
imp 4603 89
= 1351 846
imp 4605 89
all 4606
imp 4607 89
* 846 112
s 4609
= 7 4610
imp 4611 89
all 4612
imp 4613 89
* 1 4610
+ 4615 5
= 127 4616
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
imp 4614 4621
imp 4622 89
= 817 4502
imp 4624 89
all 4625
imp 4626 89
+ 4507 815
= 127 4628
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 4627 4633
imp 4634 89
imp 4623 4635
imp 4608 4636
imp 2177 4361
all 4638
spec 4639 127 1275
spec 4637 1 4640
spec 92 618 1275
mp 4604 4641 4642
mp 4259 4643 1275
mp 4488 4600 4644
mp 4238 4473 4645
intro 4646
mp 4241 4283 4647
intro 4648
mp 4282 1275 4649
intro 4650
gen 4651
mp 4261 4275 4652
intro 4653
dne 4654
intro 4655
mp 952 1275 1275
intro 4657
intro 4658
mp 954 1275 4659
intro 4660
dne 4661
mp 952 4656 4662
intro 4663
mp 853 1275 1275
intro 4665
intro 4666
mp 954 1275 4667
intro 4668
dne 4669
mp 853 4664 4670
intro 4671
mp 955 1275 1275
intro 4673
intro 4674
mp 957 1275 4675
intro 4676
dne 4677
mp 955 4672 4678
intro 4679
mp 232 1275 1275
intro 4681
intro 4682
mp 957 1275 4683
intro 4684
dne 4685
mp 232 4680 4686
intro 4687
mp 958 4688 1275
mp 4244 1275 4689
intro 4690
gen 4691
mp 960 1275 4692
intro 4693
dne 4694
mp 4237 1275 4695
intro 4696
gen 4697
mp 963 1275 4698
intro 4699
dne 4700
intro 4701
gen 4702
gen 4703
gen 4704
mp 1026 4236 4705
intro 4706
= 5 51
= 17 51
= 619 4332
imp 4710 89
all 4711
imp 4712 89
+ 4337 127
= 112 4714
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 4713 4719
imp 4720 89
= 7 4332
imp 4722 89
all 4723
imp 4724 89
+ 4337 5
= 112 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4725 4731
imp 4732 89
= 112 1
imp 4733 4734
imp 4721 4735
* 51 112
s 4737
= 169 4738
imp 4739 89
all 4740
imp 4741 89
* 1 4738
+ 4743 17
= 127 4744
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 4742 4749
imp 4750 89
= 7 4738
imp 4752 89
all 4753
imp 4754 89
+ 4743 5
= 127 4756
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 4755 4761
imp 4762 89
imp 4763 104
imp 4751 4764
all 4765
= 569 519
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
imp 517 4771
imp 4772 89
= 569 674
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 673 4778
imp 4779 89
imp 4780 104
imp 4773 4781
all 4782
all 4783
all 4784
spec 687 5 1275
spec 4785 1 4786
spec 685 0 4787
spec 4766 17 4788
spec 4736 51 4789
mp 924 4790 1275
mp 232 4791 1275
intro 4792
mp 924 1275 1275
intro 4794
intro 4795
mp 926 1275 4796
intro 4797
dne 4798
mp 924 4793 4799
intro 4800
mp 912 1275 1275
intro 4802
intro 4803
mp 926 1275 4804
intro 4805
dne 4806
mp 912 4801 4807
intro 4808
mp 927 1275 1275
intro 4810
intro 4811
mp 929 1275 4812
intro 4813
dne 4814
mp 927 4809 4815
intro 4816
mp 929 1275 4683
intro 4818
dne 4819
mp 232 4817 4820
intro 4821
mp 930 4822 1275
mp 4709 1275 4823
intro 4824
gen 4825
mp 932 1275 4826
intro 4827
dne 4828
mp 4708 1275 4829
intro 4830
gen 4831
mp 935 1275 4832
intro 4833
dne 4834
intro 4835
gen 4836
gen 4837
mp 940 4707 4838
intro 4839
imp 964 89
all 4841
imp 4842 89
imp 891 4843
all 4844
imp 936 89
all 4846
imp 4847 89
ind 891
spec 4846 51 1275
spec 287 1 1275
mp 287 4850 4851
intro 4852
mp 4848 4849 4853
imp 2208 89
all 4855
imp 4856 89
* 1 17
spec 4855 4858 1275
* 112 569
s 4860
+ 4861 1
= 4862 2183
imp 4863 89
all 4864
imp 4865 89
+ 2188 4860
= 17 4867
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 4866 4872
imp 4873 89
imp 4874 89
imp 2180 4875
imp 4876 89
imp 4877 89
imp 232 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 1014 4886
* 112 576
s 4888
+ 4889 1
= 4890 859
imp 4891 89
all 4892
imp 4893 89
+ 864 4888
= 17 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 4894 4900
imp 4901 89
imp 4902 89
imp 2231 4903
imp 4904 89
imp 4905 89
imp 232 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 1116 4914
all 4915
spec 887 17 1275
spec 4916 5 4917
spec 4887 1 4918
mp 845 4919 1275
mp 884 4859 4920
intro 4921
mp 4857 1275 4922
intro 4923
gen 4924
mp 890 1275 4925
intro 4926
dne 4927
intro 4928
gen 4929
mp 4845 4854 4930
gen 4931
mp 893 4840 4932
intro 4933
* 127 569
s 4935
+ 4936 1
= 4937 2183
imp 4938 89
all 4939
imp 4940 89
+ 2188 4935
= 17 4942
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
imp 4941 4947
imp 4948 89
imp 4949 89
imp 2180 4950
imp 4951 89
imp 4952 89
imp 232 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
* 252 576
s 4962
+ 4963 1
= 4964 3637
imp 4965 89
all 4966
imp 4967 89
+ 3642 4962
= 17 4969
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
imp 4968 4974
imp 4975 89
imp 4976 89
imp 3634 4977
imp 4978 89
imp 4979 89
imp 232 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
= 7 438
imp 4989 89
all 4990
imp 4991 89
* 1 438
+ 4993 5
= 569 4994
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
imp 4992 4999
imp 5000 89
imp 5001 251
imp 3631 5002
all 5003
all 5004
imp 5005 89
imp 4976 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
all 5012
imp 585 251
imp 3738 5014
all 5015
all 5016
imp 5017 89
imp 3757 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
* 17 127
= 780 749
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
imp 746 5032
imp 5033 89
imp 5034 251
imp 740 5035
all 5036
all 5037
imp 5038 89
imp 736 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
all 5047
all 5048
spec 772 5 1275
spec 5049 1 5050
spec 770 356 5051
spec 5026 5027 5052
* 569 747
s 5054
+ 5055 1
= 5056 3744
imp 5057 89
all 5058
imp 5059 89
+ 3749 5054
= 17 5061
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
imp 5060 5066
imp 5067 89
imp 5068 89
imp 3741 5069
imp 5070 89
imp 5071 89
imp 232 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
= 169 1705
imp 5081 89
all 5082
imp 5083 89
imp 5084 1429
all 5085
all 5086
* 576 780
s 5088
+ 5089 1
s 1352
* 5091 5
s 5092
= 5090 5093
imp 5094 89
all 5095
imp 5096 89
* 1 5093
+ 5098 5088
= 17 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5097 5104
imp 5105 89
imp 5106 89
imp 5087 5107
imp 5108 89
imp 5109 89
imp 232 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
= 112 225
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 223 5123
imp 5124 89
= 252 1339
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 1338 5130
imp 5131 89
imp 4268 5132
imp 3738 5133
all 5134
all 5135
= 112 5061
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
imp 5060 5141
imp 5142 89
imp 5143 89
imp 5136 5144
imp 5145 89
imp 5146 89
imp 5125 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
spec 5116 5 1275
spec 5150 1 1275
= 217 4738
imp 5155 89
all 5156
imp 5157 89
+ 4743 51
= 127 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
imp 5158 5164
imp 5165 89
= 289 846
imp 5167 89
all 5168
imp 5169 89
= 289 1242
imp 5171 89
all 5172
imp 5173 89
* 51 127
s 5175
= 7 5176
imp 5177 89
all 5178
imp 5179 89
* 1 5176
+ 5181 5
= 252 5182
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 5180 5187
imp 5188 89
imp 5189 4733
imp 5174 5190
spec 5004 0 1275
spec 5191 51 5192
spec 293 252 1275
mp 5170 5193 5194
mp 5166 5195 1275
mp 232 1275 5196
= 5 576
imp 5198 89
* 256 252
s 5200
= 1029 5201
imp 5202 89
all 5203
imp 5204 89
* 1 5201
+ 5206 1027
= 569 5207
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
imp 5205 5212
imp 5213 89
+ 256 1
= 5215 1352
imp 5216 89
all 5217
imp 5218 89
+ 4389 1
= 5220 1433
imp 5221 89
all 5222
imp 5223 89
* 4389 569
s 5225
= 7 5226
imp 5227 89
all 5228
imp 5229 89
* 1 5226
+ 5231 5
= 576 5232
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
imp 5230 5237
imp 5238 89
* 4389 127
s 5240
= 7 5241
imp 5242 89
all 5243
imp 5244 89
* 1 5241
+ 5246 5
= 252 5247
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
imp 5245 5252
imp 5253 89
imp 5239 5254
imp 5224 5255
* 1 747
imp 756 5001
imp 5084 5258
all 5259
spec 5260 6 1275
spec 5256 5257 5261
= 5220 6
imp 5263 89
all 5264
imp 5265 89
imp 4438 5266
spec 175 6 1275
spec 5267 576 5268
mp 1167 5269 1275
mp 5219 5262 5270
= 722 780
imp 5272 89
all 5273
imp 5274 89
* 356 569
s 5276
= 7 5277
imp 5278 89
all 5279
imp 5280 89
* 1 5277
+ 5282 5
= 576 5283
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
imp 5281 5288
imp 5289 89
= 1334 5226
imp 5291 89
all 5292
imp 5293 89
+ 5231 1332
= 576 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
imp 5294 5300
imp 5301 89
imp 5290 5302
imp 5275 5303
* 256 576
s 5305
= 1416 5306
imp 5307 89
all 5308
imp 5309 89
* 1 5306
+ 5311 1414
= 747 5312
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 5310 5317
imp 5318 89
imp 756 5319
imp 1331 5320
all 5321
spec 5322 5 1275
spec 5304 1 5323
mp 1167 5324 1275
all 5260
s 1409
= 169 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 790
all 5332
all 5333
= 722 1433
imp 5335 89
all 5336
imp 5337 89
imp 681 5290
imp 5338 5339
imp 5334 5340
s 1491
= 169 5342
imp 5343 89
all 5344
imp 5345 89
* 168 780
s 5347
= 7 5348
imp 5349 89
all 5350
imp 5351 89
* 1 5348
+ 5353 5
= 1327 5354
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
imp 5352 5359
imp 5360 89
imp 5361 756
imp 5346 5362
all 5363
all 5364
imp 5001 756
imp 5084 5366
imp 5365 5367
all 5368
* 168 1327
s 5370
= 7 5371
imp 5372 89
all 5373
imp 5374 89
* 1 5371
+ 5376 5
= 1409 5377
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
imp 5375 5382
imp 5383 89
imp 5384 789
imp 568 5385
all 5386
all 5387
imp 585 789
imp 797 5389
imp 5388 5390
all 5391
all 5392
* 168 1409
s 5394
= 7 5395
imp 5396 89
all 5397
imp 5398 89
* 1 5395
+ 5400 5
= 1491 5401
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
imp 5399 5406
imp 5407 89
= 1327 578
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
imp 575 5413
imp 5414 89
imp 5408 5415
imp 568 5416
all 5417
all 5418
= 747 700
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 698 5424
imp 5425 89
imp 5426 5361
imp 797 5427
imp 5419 5428
all 5429
all 5430
all 5431
* 168 1491
s 5433
= 7 5434
imp 5435 89
all 5436
imp 5437 89
* 1 5434
+ 5439 5
= 1549 5440
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 5438 5445
imp 5446 89
imp 5447 585
imp 568 5448
all 5449
all 5450
imp 804 5384
imp 797 5452
imp 5451 5453
all 5454
all 5455
all 5456
all 5457
= 2452 782
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
imp 779 5463
imp 5464 89
imp 5465 585
imp 568 5466
all 5467
all 5468
= 1491 578
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
imp 575 5474
imp 5475 89
imp 804 5476
imp 797 5477
imp 5469 5478
all 5479
all 5480
all 5481
all 5482
all 5483
spec 813 252 1275
spec 5484 127 5485
spec 5458 112 5486
spec 5432 17 5487
spec 5393 1242 5488
spec 5369 5 5489
spec 5341 1 5490
mp 5326 5491 1275
mp 3631 5492 1275
mp 251 5493 1275
mp 5001 5325 5494
mp 5214 5271 5495
intro 5496
= 25 747
imp 5498 89
all 5499
imp 5500 89
imp 3608 89
imp 5502 4438
imp 121 5503
spec 210 5 1275
spec 5504 576 5505
= 722 6
imp 5507 89
all 5508
imp 5509 89
imp 5510 121
spec 325 5 1275
spec 5511 576 5512
mp 3631 5513 1275
mp 5501 5506 5514
mp 5199 5515 1275
mp 1167 5497 5516
mp 1041 1275 5517
intro 5518
* 17 1327
s 5520
+ 5521 1
s 6
* 5523 127
s 5524
= 5522 5525
imp 5526 89
all 5527
imp 5528 89
* 1 5525
+ 5530 5520
= 252 5531
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 5529 5536
imp 5537 89
subst 2271 5 576 1275 2279
s 1433
* 5540 127
s 5541
= 1334 5542
imp 5543 89
all 5544
imp 5545 89
* 1 5542
+ 5547 1332
= 252 5548
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
imp 5546 5553
imp 5554 89
* 1352 112
s 5556
= 7 5557
imp 5558 89
all 5559
imp 5560 89
* 1 5557
+ 5562 5
= 127 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 5561 5568
imp 5569 89
+ 1242 1
= 5571 5557
imp 5572 89
all 5573
imp 5574 89
+ 5562 576
= 127 5576
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
imp 5575 5581
imp 5582 89
+ 1352 1
* 1433 127
s 5585
= 5584 5586
imp 5587 89
all 5588
imp 5589 89
* 1 5586
+ 5591 747
= 252 5592
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
imp 5590 5597
imp 5598 89
= 7 5586
imp 5600 89
all 5601
imp 5602 89
+ 5591 5
= 252 5604
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 5603 5609
imp 5610 89
= 576 1
imp 5611 5612
imp 5599 5613
* 1705 252
s 5615
= 169 5616
imp 5617 89
all 5618
imp 5619 89
* 1 5616
+ 5621 17
= 569 5622
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 5620 5627
imp 5628 89
= 7 5616
imp 5630 89
all 5631
imp 5632 89
+ 5621 5
= 569 5634
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
imp 5633 5639
imp 5640 89
imp 5641 104
imp 5629 5642
all 5643
= 169 5277
imp 5645 89
all 5646
imp 5647 89
+ 5282 17
= 576 5649
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
imp 5648 5654
imp 5655 89
imp 5290 104
imp 5656 5657
all 5658
all 5659
= 747 519
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
imp 517 5665
imp 5666 89
= 747 674
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 673 5672
imp 5673 89
imp 5674 104
imp 5667 5675
all 5676
all 5677
all 5678
spec 687 112 1275
spec 5679 17 5680
spec 5660 576 5681
spec 5644 569 5682
spec 5614 1 5683
* 1352 252
s 5685
= 5571 5686
imp 5687 89
all 5688
imp 5689 89
* 1 5686
+ 5691 576
= 569 5692
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 5690 5697
imp 5698 89
= 5584 1352
imp 5700 89
all 5701
imp 5702 89
+ 1433 1
= 5704 1433
imp 5705 89
all 5706
imp 5707 89
* 1433 569
s 5709
= 7 5710
imp 5711 89
all 5712
imp 5713 89
* 1 5710
+ 5715 5
= 576 5716
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 5714 5721
imp 5722 89
imp 5723 5611
imp 5708 5724
spec 5260 576 1275
spec 5725 569 5726
spec 92 1242 1275
mp 5703 5727 5728
mp 5699 5729 1275
mp 5583 5684 5730
= 169 482
imp 5732 89
all 5733
imp 5734 89
* 1 482
+ 5736 17
= 252 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 5735 5742
imp 5743 89
subst 5744 5 576 1275 1275
mp 5570 5731 5745
subst 5555 569 1 5746 1275
subst 5538 576 5 5539 5747
mp 1041 1275 5748
intro 5749
mp 5199 5519 5750
intro 5751
dne 5752
intro 5753
intro 5754
gen 5755
gen 5756
mp 3634 1275 5757
mp 4976 5758 1275
intro 5759
mp 4979 5197 5760
intro 5761
mp 4982 5154 5762
intro 5763
mp 5152 5153 5764
intro 5765
intro 5766
mp 5005 1275 1275
intro 5768
intro 5769
mp 5007 1275 5770
intro 5771
dne 5772
mp 5005 5767 5773
intro 5774
mp 4976 1275 1275
intro 5776
intro 5777
mp 5007 1275 5778
intro 5779
dne 5780
mp 4976 5775 5781
intro 5782
mp 5008 5783 1275
mp 5118 1275 5784
intro 5785
gen 5786
mp 5010 1275 5787
intro 5788
dne 5789
mp 5080 1275 5790
intro 5791
gen 5792
mp 5013 5053 5793
intro 5794
dne 5795
intro 5796
mp 736 1275 1275
intro 5798
intro 5799
mp 835 1275 5800
intro 5801
dne 5802
mp 736 5797 5803
intro 5804
mp 833 1275 1275
intro 5806
intro 5807
mp 835 1275 5808
intro 5809
dne 5810
mp 833 5805 5811
intro 5812
mp 836 1275 1275
intro 5814
intro 5815
mp 838 1275 5816
intro 5817
dne 5818
mp 836 5813 5819
intro 5820
mp 838 1275 4683
intro 5822
dne 5823
mp 232 5821 5824
intro 5825
mp 839 5826 1275
mp 4988 1275 5827
intro 5828
gen 5829
mp 841 1275 5830
intro 5831
dne 5832
mp 4961 1275 5833
intro 5834
gen 5835
mp 844 1275 5836
intro 5837
dne 5838
intro 5839
gen 5840
gen 5841
gen 5842
mp 888 4934 5843
intro 5844
* 356 576
s 5846
= 7 5847
imp 5848 89
all 5849
imp 5850 89
* 1 5847
+ 5852 5
= 747 5853
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
imp 5851 5858
imp 5859 89
imp 5860 89
all 5861
imp 789 89
all 5863
imp 5864 89
= 1327 244
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
imp 242 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
all 5875
spec 393 569 1275
spec 5876 252 5877
spec 5865 5 5878
= 169 5847
imp 5880 89
all 5881
imp 5882 89
+ 5852 17
= 747 5884
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
imp 5883 5889
imp 5890 89
* 618 747
s 5892
= 7 5893
imp 5894 89
all 5895
imp 5896 89
* 1 5893
+ 5898 5
= 780 5899
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 5897 5904
imp 5905 89
* 618 569
s 5907
= 169 5908
imp 5909 89
all 5910
imp 5911 89
* 1 5908
+ 5913 17
= 576 5914
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 5912 5919
imp 5920 89
= 7 5908
imp 5922 89
all 5923
imp 5924 89
+ 5913 5
= 576 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 5925 5931
imp 5932 89
imp 5933 104
imp 5921 5934
* 620 576
s 5936
= 169 5937
imp 5938 89
all 5939
imp 5940 89
* 1 5937
+ 5942 17
= 747 5943
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 5941 5948
imp 5949 89
= 7 5937
imp 5951 89
all 5952
imp 5953 89
+ 5942 5
= 747 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5954 5960
imp 5961 89
imp 5962 104
imp 5950 5963
all 5964
* 356 747
s 5966
= 169 5967
imp 5968 89
all 5969
imp 5970 89
* 1 5967
+ 5972 17
= 780 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 5971 5978
imp 5979 89
= 7 5967
imp 5981 89
all 5982
imp 5983 89
+ 5972 5
= 780 5985
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
imp 5984 5990
imp 5991 89
imp 5992 104
imp 5980 5993
all 5994
all 5995
= 1327 519
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
imp 517 6001
imp 6002 89
= 1327 674
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 673 6008
imp 6009 89
imp 6010 104
imp 6003 6011
all 6012
all 6013
all 6014
spec 687 252 1275
spec 6015 127 6016
spec 5996 17 6017
spec 5965 1 6018
spec 5935 5 6019
= 722 127
imp 6021 89
all 6022
imp 6023 89
= 619 252
imp 6025 89
all 6026
imp 6027 89
imp 5906 5933
imp 6028 6029
imp 740 5362
all 6031
spec 6032 17 1275
spec 6030 1 6033
mp 6024 6034 1275
mp 5860 6035 1275
mp 4388 6020 6036
mp 4571 6037 1275
subst 5906 1 5 6038 1275
mp 5891 1275 6039
intro 6040
gen 6041
mp 5862 5879 6042
intro 6043
dne 6044
intro 6045
intro 6046
intro 6047
gen 6048
gen 6049
gen 6050
gen 6051
gen 6052
gen 6053
gen 6054
mp 814 5845 6055
intro 6056
imp 421 341
imp 302 6058
all 6059
+ 252 17
+ 6061 1
= 6062 5
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
imp 6060 6067
imp 6068 89
imp 6069 89
imp 302 6070
imp 6071 89
imp 6072 89
all 6073
+ 569 112
+ 6075 1
= 6076 5
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 344 6081
imp 6082 89
imp 6083 89
imp 302 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
spec 354 113 1275
spec 6089 5 6090
imp 789 251
imp 968 6092
all 6093
all 6094
imp 6095 89
imp 1057 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 756 707
imp 740 6105
all 6106
all 6107
imp 6108 89
all 6109
= 8 252
imp 6111 89
all 6112
imp 6113 89
imp 6114 341
imp 302 6115
all 6116
imp 789 707
imp 968 6118
all 6119
all 6120
imp 6121 89
all 6122
imp 6123 89
imp 1548 6124
imp 6117 6125
imp 302 6126
= 1657 5
imp 6128 89
all 6129
imp 6130 89
imp 5361 707
imp 568 6132
all 6133
all 6134
imp 6135 89
all 6136
imp 6137 89
imp 6131 6138
imp 344 6139
imp 302 6140
all 6141
= 1409 578
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 575 6147
imp 6148 89
imp 6149 707
imp 568 6150
all 6151
all 6152
imp 6153 89
all 6154
imp 6155 89
imp 4124 6156
imp 344 6157
imp 302 6158
all 6159
all 6160
spec 720 127 1275
spec 6161 112 6162
spec 6142 17 6163
spec 6127 1 6164
mp 302 6165 1275
mp 6060 6166 1275
= 1284 6061
imp 6168 89
all 6169
imp 6170 89
= 1544 6075
imp 6172 89
all 6173
imp 6174 89
imp 6080 1548
imp 6175 6176
= 1657 17
imp 6178 89
all 6179
imp 6180 89
imp 108 6131
imp 6181 6182
all 6183
spec 125 127 1275
spec 6184 3302 6185
spec 6177 1 6186
= 3302 3302
spec 6169 5 1275
refl 3302
law 6190
mp 6188 6189 6191
intro 6192
mp 6171 6187 6193
mp 6066 6194 1275
mp 1292 6167 6195
= 1302 1172
imp 6197 89
all 6198
imp 6199 89
+ 1177 252
= 17 6201
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 6200 6206
imp 6207 89
imp 5361 251
imp 1167 6209
all 6210
all 6211
imp 6212 89
imp 6208 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
* 620 112
s 6222
= 619 6223
imp 6224 89
all 6225
imp 6226 89
* 1 6223
+ 6228 127
= 5 6229
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
imp 6227 6234
imp 6235 89
= 127 4994
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
imp 4992 6241
imp 6242 89
= 112 4994
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 4992 6248
imp 6249 89
imp 6243 6250
imp 968 6251
all 6252
all 6253
imp 6254 89
imp 6236 6255
imp 6256 89
imp 6257 89
all 6258
imp 6114 473
imp 302 6260
all 6261
imp 1928 554
imp 302 6263
all 6264
* 846 127
s 6266
= 169 6267
imp 6268 89
all 6269
imp 6270 89
* 1 6267
+ 6272 17
= 5 6273
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
imp 6271 6278
imp 6279 89
= 252 578
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
imp 575 6285
imp 6286 89
imp 6287 592
imp 1167 6288
all 6289
all 6290
imp 6291 89
imp 6280 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 337 6297
imp 6265 6298
imp 550 6299
imp 337 425
imp 302 6301
all 6302
= 5 4564
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
imp 4563 6308
imp 6309 89
= 569 749
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
imp 746 6315
imp 6316 89
= 112 749
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
imp 746 6322
imp 6323 89
imp 6317 6324
imp 568 6325
all 6326
all 6327
imp 6328 89
imp 6310 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 421 6334
imp 6303 6335
imp 417 6336
all 6337
spec 608 1 1275
spec 607 5 6339
spec 6338 112 6340
spec 6300 17 6341
mp 298 6342 1275
mp 6262 6343 1275
= 6076 17
imp 6345 89
all 6346
imp 6347 89
= 113 6075
imp 6349 89
all 6350
imp 6351 89
+ 576 127
= 128 6353
imp 6354 89
all 6355
imp 6356 89
+ 6353 1
= 6358 5
imp 6359 89
all 6360
imp 6361 89
imp 6362 692
imp 6357 6363
spec 1295 6061 1296
spec 6364 5 6365
+ 17 252
= 6367 6061
spec 6350 252 1275
spec 3250 252 3251
mp 6368 6369 6370
intro 6371
mp 6352 6366 6372
mp 6348 6373 1275
mp 117 6344 6374
= 1351 1244
imp 6376 89
all 6377
imp 6378 89
+ 1249 569
= 17 6380
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
imp 6379 6385
imp 6386 89
imp 5384 251
imp 1238 6388
all 6389
all 6390
imp 6391 89
imp 6387 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
spec 6398 1 1275
imp 789 6250
imp 968 6402
all 6403
all 6404
imp 6405 89
imp 6236 6406
imp 6407 89
spec 6216 17 1275
mp 6236 1275 1275
= 252 5283
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 5281 6415
imp 6416 89
= 127 5283
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
imp 5281 6422
imp 6423 89
imp 6417 6424
imp 4434 6425
= 252 749
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
imp 746 6431
imp 6432 89
imp 6317 6433
imp 1238 6434
all 6435
spec 6436 5 1275
spec 6426 1 6437
mp 968 6438 1275
* 356 780
s 6440
= 7 6441
imp 6442 89
all 6443
imp 6444 89
* 1 6441
+ 6446 5
= 1327 6447
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
imp 6445 6452
imp 6453 89
imp 6454 6417
imp 4434 6455
imp 5384 6317
imp 1238 6457
all 6458
spec 6459 5 1275
spec 6456 1 6460
mp 968 6461 1275
mp 789 6462 1275
mp 6243 6439 6463
intro 6464
intro 6465
gen 6466
gen 6467
mp 6405 6410 6468
intro 6469
mp 6408 6409 6470
intro 6471
mp 6218 6401 6472
intro 6473
intro 6474
mp 6254 1275 1275
intro 6476
intro 6477
mp 6256 1275 6478
intro 6479
dne 6480
mp 6254 6475 6481
intro 6482
intro 6410
intro 6484
mp 6256 1275 6485
intro 6486
dne 6487
mp 6236 6483 6488
intro 6489
mp 6257 6490 1275
mp 6400 1275 6491
intro 6492
gen 6493
mp 6259 6375 6494
intro 6495
dne 6496
mp 6221 1275 6497
intro 6498
gen 6499
mp 6110 6196 6500
intro 6501
dne 6502
intro 6503
mp 6066 1275 1275
intro 6505
intro 6506
mp 6068 1275 6507
intro 6508
dne 6509
mp 6066 6504 6510
intro 6511
mp 6060 1275 1275
intro 6513
intro 6514
mp 6068 1275 6515
intro 6516
dne 6517
mp 6060 6512 6518
intro 6519
mp 6069 1275 1275
intro 6521
intro 6522
mp 6071 1275 6523
intro 6524
dne 6525
mp 6069 6520 6526
intro 6527
mp 302 1275 1275
intro 6529
intro 6530
mp 6071 1275 6531
intro 6532
dne 6533
mp 302 6528 6534
intro 6535
mp 6072 6536 1275
mp 6104 1275 6537
intro 6538
gen 6539
mp 6074 6091 6540
intro 6541
dne 6542
gen 6543
gen 6544
gen 6545
gen 6546
mp 773 6057 6547
intro 6548
= 169 127
imp 6550 89
all 6551
imp 6552 89
imp 756 6250
imp 6553 6554
all 6555
all 6556
imp 6557 89
all 6558
imp 6559 89
imp 337 6560
all 6561
= 25 17
imp 6563 89
all 6564
imp 6565 89
spec 6561 5 1275
spec 92 5 1275
mp 6566 6567 6568
intro 6569
= 169 618
imp 6571 89
all 6572
imp 6573 89
imp 6574 6554
all 6575
all 6576
imp 6577 89
all 6578
imp 6579 89
imp 480 6580
imp 6561 6581
all 6582
= 2 17
imp 6584 89
all 6585
imp 6586 89
imp 236 708
all 6588
all 6589
imp 6590 89
all 6591
imp 6592 89
imp 6587 6593
ind 6561
= 0 244
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
imp 242 6600
imp 6601 89
imp 5001 6602
imp 236 6603
all 6604
all 6605
spec 6591 0 1275
= 169 17
imp 6608 89
all 6609
imp 6610 89
spec 181 5 1275
= 722 0
imp 6613 89
all 6614
imp 6615 89
imp 97 4438
imp 6616 6617
spec 4451 0 4452
spec 6618 5 6619
mp 236 6620 1275
spec 97 5 1275
mp 6587 6621 6622
mp 6611 6612 6623
intro 6624
dne 6625
intro 6626
intro 6627
gen 6628
gen 6629
mp 6606 6607 6630
intro 6631
intro 6632
mp 6594 6595 6633
mp 337 1275 1275
= 169 620
imp 6636 89
all 6637
imp 6638 89
imp 789 592
imp 6639 6640
all 6641
all 6642
imp 6643 89
all 6644
imp 6645 89
imp 5290 89
all 6647
imp 756 89
all 6649
imp 6650 89
= 780 244
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
imp 242 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
all 6661
spec 393 252 1275
spec 6662 127 6663
spec 6651 5 6664
imp 5361 6324
imp 850 6666
all 6667
all 6668
imp 6669 89
all 6670
imp 6671 89
* 618 252
s 6673
= 169 6674
imp 6675 89
all 6676
imp 6677 89
* 1 6674
+ 6679 17
= 5 6680
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
imp 6678 6685
imp 6686 89
imp 6433 6324
imp 740 6688
all 6689
all 6690
imp 6691 89
imp 6687 6692
imp 6693 89
imp 6694 89
all 6695
= 59 569
imp 6697 89
all 6698
imp 6699 89
imp 6114 6700
imp 302 6701
all 6702
* 620 569
s 6704
= 169 6705
imp 6706 89
all 6707
imp 6708 89
* 1 6705
+ 6710 17
= 5 6711
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 6709 6716
imp 6717 89
= 569 782
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
imp 779 6723
imp 6724 89
= 112 782
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 779 6730
imp 6731 89
imp 6725 6732
imp 968 6733
all 6734
all 6735
imp 6736 89
imp 6718 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6114 6742
imp 6703 6743
imp 1225 6744
= 59 576
imp 6746 89
all 6747
imp 6748 89
imp 337 6749
imp 302 6750
all 6751
= 5 5884
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
imp 5883 6757
imp 6758 89
= 576 5354
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 5352 6764
imp 6765 89
= 112 5354
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
imp 5352 6771
imp 6772 89
imp 6766 6773
imp 568 6774
all 6775
all 6776
imp 6777 89
imp 6759 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 1928 6783
imp 6752 6784
imp 1656 6785
all 6786
= 747 578
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
imp 575 6792
imp 6793 89
imp 6794 592
imp 568 6795
all 6796
all 6797
imp 6798 89
imp 564 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 337 6804
imp 557 6805
imp 550 6806
all 6807
all 6808
spec 608 5 1275
spec 6809 112 6810
spec 6787 17 6811
spec 6745 1 6812
mp 417 6813 1275
= 8 576
imp 6815 89
all 6816
imp 6817 89
imp 6818 6700
imp 302 6819
spec 6820 1 1275
mp 302 6821 1275
= 128 569
imp 6823 89
all 6824
imp 6825 89
= 25 252
imp 6827 89
all 6828
imp 6829 89
imp 1292 108
imp 6830 6831
spec 125 1 1275
spec 124 112 6833
spec 6832 252 6834
mp 421 6835 1275
mp 6826 6836 1275
mp 1928 6822 6837
intro 6838
intro 6839
gen 6840
mp 428 6814 6841
= 1657 127
imp 6843 89
all 6844
imp 6845 89
imp 4124 108
imp 5501 6847
spec 124 569 6833
spec 6848 112 6849
* 618 576
s 6851
= 7 6852
imp 6853 89
all 6854
imp 6855 89
* 1 6852
+ 6857 5
= 747 6858
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 6856 6863
imp 6864 89
= 8 747
imp 6866 89
all 6867
imp 6868 89
imp 6865 6869
= 8 780
imp 6871 89
all 6872
imp 6873 89
imp 789 6874
all 6875
= 8 1327
imp 6877 89
all 6878
imp 6879 89
imp 5872 6880
all 6881
all 6882
spec 613 569 1275
spec 6883 252 6884
spec 6876 17 6885
spec 6870 1 6886
mp 5290 6887 1275
mp 6818 6850 6888
mp 6846 6889 1275
mp 421 6842 6890
imp 5384 6732
imp 2177 6892
all 6893
all 6894
imp 6895 89
all 6896
imp 6897 89
spec 6896 1 1275
= 5 252
imp 6900 89
= 722 576
imp 6902 89
all 6903
imp 6904 89
= 569 5985
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
imp 5984 6910
imp 6911 89
= 127 5985
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
imp 5984 6917
imp 6918 89
imp 6912 6919
imp 6905 6920
= 252 5354
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 5352 6926
imp 6927 89
imp 6766 6928
imp 1167 6929
all 6930
spec 6931 5 1275
spec 6921 1 6932
mp 740 6933 1275
* 356 1327
s 6935
= 7 6936
imp 6937 89
all 6938
imp 6939 89
* 1 6936
+ 6941 5
= 1409 6942
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
imp 6940 6947
imp 6948 89
imp 6949 6912
imp 6905 6950
imp 5408 6766
imp 1167 6952
all 6953
spec 6954 5 1275
spec 6951 1 6955
mp 740 6956 1275
mp 5361 6957 1275
mp 6433 6934 6958
intro 6959
= 25 569
imp 6961 89
all 6962
imp 6963 89
spec 5504 252 5505
spec 5511 252 5512
mp 850 6966 1275
mp 6964 6965 6967
mp 6901 6968 1275
mp 740 6960 6969
mp 6324 1275 6970
intro 6971
* 6 747
s 6973
= 169 6974
imp 6975 89
all 6976
imp 6977 89
* 1 6974
+ 6979 17
= 127 6980
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
imp 6978 6985
imp 6986 89
subst 2271 5 252 1275 2279
* 846 780
s 6989
= 7 6990
imp 6991 89
all 6992
imp 6993 89
* 1 6990
+ 6995 5
= 1327 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6994 7001
imp 7002 89
* 1242 747
s 7004
= 7 7005
imp 7006 89
all 7007
imp 7008 89
* 1 7005
+ 7010 5
= 127 7011
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
imp 7009 7016
imp 7017 89
= 619 6990
imp 7019 89
all 7020
imp 7021 89
+ 6995 127
= 1327 7023
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
imp 7022 7028
imp 7029 89
* 1242 1327
s 7031
= 1302 7032
imp 7033 89
all 7034
imp 7035 89
* 1 7032
+ 7037 252
= 1409 7038
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 7036 7043
imp 7044 89
= 7 7032
imp 7046 89
all 7047
imp 7048 89
+ 7037 5
= 1409 7050
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
imp 7049 7055
imp 7056 89
imp 7057 3791
imp 7045 7058
* 1352 1409
s 7060
= 169 7061
imp 7062 89
all 7063
imp 7064 89
* 1 7061
+ 7066 17
= 1491 7067
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
imp 7065 7072
imp 7073 89
= 7 7061
imp 7075 89
all 7076
imp 7077 89
+ 7066 5
= 1491 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 7078 7084
imp 7085 89
imp 7086 104
imp 7074 7087
all 7088
* 356 1491
s 7090
= 169 7091
imp 7092 89
all 7093
imp 7094 89
* 1 7091
+ 7096 17
= 1549 7097
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
imp 7095 7102
imp 7103 89
= 7 7091
imp 7105 89
all 7106
imp 7107 89
+ 7096 5
= 1549 7109
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 7108 7114
imp 7115 89
imp 7116 104
imp 7104 7117
all 7118
all 7119
= 2452 519
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 517 7125
imp 7126 89
= 2452 674
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
imp 673 7132
imp 7133 89
imp 7134 104
imp 7127 7135
all 7136
all 7137
all 7138
spec 687 780 1275
spec 7139 747 7140
spec 7120 252 7141
spec 7089 112 7142
spec 7059 1 7143
mp 7030 7144 1275
mp 7003 7145 1275
subst 7018 112 1 7146 1275
intro 7147
* 6 1327
s 7149
= 169 7150
imp 7151 89
all 7152
imp 7153 89
* 1 7150
+ 7155 17
= 1409 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7154 7161
imp 7162 89
= 1 569
refl 252
law 7165
subst 7164 252 5 6988 7166
subst 7163 5 252 7167 1275
mp 7003 7148 7168
subst 6987 252 5 6988 7169
mp 6324 1275 7170
intro 7171
mp 6901 6972 7172
intro 7173
dne 7174
intro 7175
intro 7176
gen 7177
gen 7178
mp 6669 6899 7179
intro 7180
intro 7181
mp 6691 1275 1275
intro 7183
intro 7184
mp 6693 1275 7185
intro 7186
dne 7187
mp 6691 7182 7188
intro 7189
mp 6687 1275 1275
intro 7191
intro 7192
mp 6693 1275 7193
intro 7194
dne 7195
mp 6687 7190 7196
intro 7197
mp 6694 7198 1275
mp 6898 1275 7199
intro 7200
gen 7201
mp 6696 6891 7202
intro 7203
dne 7204
mp 6672 1275 7205
intro 7206
gen 7207
mp 6648 6665 7208
intro 7209
dne 7210
mp 6646 1275 7211
intro 7212
gen 7213
mp 6559 6635 7214
intro 7215
dne 7216
intro 7217
= 25 168
imp 7219 89
all 7220
imp 7221 89
imp 186 108
imp 7222 7223
spec 124 193 6833
spec 7224 17 7225
spec 102 1 1275
mp 102 7226 7227
mp 480 7228 1275
mp 337 7218 7229
intro 7230
intro 7231
gen 7232
mp 6583 6634 7233
mp 6562 6570 7234
intro 7235
intro 7236
intro 7237
gen 7238
gen 7239
gen 7240
gen 7241
mp 721 6549 7242
intro 7243
+ 527 5
= 7245 252
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
imp 673 7250
imp 7251 89
+ 527 17
= 7253 252
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
imp 517 7258
imp 7259 89
= 722 6674
imp 7261 89
all 7262
imp 7263 89
* 6674 1
+ 7265 112
= 7266 569
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 7264 7271
imp 7272 89
= 7 6674
imp 7274 89
all 7275
imp 7276 89
+ 7265 5
= 7278 569
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 7277 7283
imp 7284 89
imp 7285 3608
imp 7273 7286
* 6705 1
+ 7288 17
= 7289 576
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
imp 6709 7294
imp 7295 89
= 7 6705
imp 7297 89
all 7298
imp 7299 89
+ 7288 5
= 7301 576
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
imp 7300 7306
imp 7307 89
imp 7308 104
imp 7296 7309
all 7310
= 644 747
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
imp 643 7316
imp 7317 89
= 362 747
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
imp 360 7323
imp 7324 89
imp 7325 104
imp 7318 7326
all 7327
all 7328
spec 663 127 1275
spec 7329 237 7330
spec 7311 5 7331
spec 7287 1 7332
+ 6679 5
= 569 7334
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 7277 7339
imp 7340 89
imp 7341 7285
* 571 1
+ 7343 5
= 7344 576
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
imp 575 7349
imp 7350 89
imp 585 7351
all 7352
= 747 244
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 242 7358
imp 7359 89
= 376 747
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
imp 242 7365
imp 7366 89
imp 7360 7367
all 7368
all 7369
spec 668 127 1275
spec 7370 112 7371
spec 7353 17 7372
spec 7342 5 7373
mp 526 7374 1275
mp 7260 7333 7375
spec 7342 1 7373
mp 681 7377 1275
mp 7252 7376 7378
intro 7379
intro 7380
gen 7381
gen 7382
gen 7383
gen 7384
gen 7385
mp 688 7244 7386
intro 7387
mp 242 1275 1275
intro 7389
intro 7390
mp 250 1275 7391
intro 7392
dne 7393
mp 242 1275 7394
mp 248 1275 1275
intro 7396
intro 7397
mp 250 1275 7398
intro 7399
dne 7400
spec 7255 1 1275
* 485 5
+ 7403 17
= 7404 1
= 1 252
refl 127
law 7407
subst 7406 127 244 1275 7408
= 7404 42
= 527 518
spec 66 238 1275
spec 7411 1 7412
refl 376
law 7414
subst 7410 375 243 7413 7415
subst 7405 244 127 7409 7416
mp 377 7402 7417
intro 7418
mp 7257 1275 7419
intro 7420
gen 7421
mp 247 7401 7422
intro 7423
dne 7424
mp 380 7395 7425
intro 7426
intro 7427
gen 7428
gen 7429
gen 7430
gen 7431
mp 669 7388 7432
intro 7433
imp 630 89
all 7435
+ 625 17
= 626 7437
+ 1 127
= 7439 3249
= 127 112
imp 7440 7441
= 3228 13
= 252 5
imp 7443 7444
all 7445
spec 46 112 1275
spec 7446 17 7447
spec 7442 625 7448
+ 4245 127
= 7450 1
= 569 1
* 620 1
+ 7453 112
+ 4245 112
= 7454 7455
imp 337 3608
imp 121 7457
spec 214 5 1275
spec 7458 1 7459
= 722 620
imp 7461 89
all 7462
imp 7463 89
= 619 846
imp 7465 89
all 7466
imp 7467 89
+ 988 112
= 7469 569
+ 7453 127
= 7471 569
imp 7472 204
imp 7470 7473
imp 7468 7474
= 1302 1242
imp 7476 89
all 7477
imp 7478 89
+ 1171 127
= 7480 576
* 846 1
+ 7482 252
= 7483 576
imp 7484 204
imp 7481 7485
imp 7479 7486
all 7487
= 1351 1352
imp 7489 89
all 7490
imp 7491 89
+ 1243 252
= 7493 747
* 1242 1
+ 7495 17
= 7496 747
imp 7497 204
imp 7494 7498
imp 7492 7499
all 7500
all 7501
= 619 1433
imp 7503 89
all 7504
imp 7505 89
+ 1353 112
= 7507 780
* 1352 1
+ 7509 17
= 7510 780
imp 7511 204
imp 7508 7512
imp 7506 7513
all 7514
all 7515
all 7516
= 626 1327
= 629 1327
imp 7519 204
imp 7518 7520
imp 624 7521
all 7522
all 7523
all 7524
all 7525
spec 638 252 1275
spec 7526 127 7527
spec 7517 17 7528
spec 7502 112 7529
spec 7488 1 7530
spec 7475 5 7531
mp 7464 7532 1275
mp 630 7533 1275
mp 627 7534 1275
mp 108 7460 7535
= 1302 846
imp 7537 89
all 7538
imp 7539 89
= 7450 569
= 7454 569
imp 7542 337
imp 7541 7543
imp 7540 7544
= 1351 1242
imp 7546 89
all 7547
imp 7548 89
+ 1171 252
= 7550 576
+ 7482 127
= 7552 576
imp 7553 204
imp 7551 7554
imp 7549 7555
all 7556
= 5571 1352
imp 7558 89
all 7559
imp 7560 89
+ 1243 569
= 7562 747
imp 7563 7498
imp 7561 7564
all 7565
all 7566
spec 7517 112 7528
spec 7567 17 7568
spec 7557 5 7569
spec 7545 1 7570
mp 624 7571 1275
mp 627 7572 1275
mp 630 7573 1275
mp 204 7536 7574
subst 2271 5 1 7575 2279
subst 1805 1 5 7576 2127
refl 7437
law 7578
subst 7456 5 1 7577 7579
= 1 7469
refl 629
law 7582
subst 7581 629 252 1275 7583
subst 7452 629 7437 7580 7584
subst 7451 252 7437 7585 1275
mp 7438 7449 7586
mp 3790 1275 7587
intro 7588
gen 7589
mp 7436 1275 7590
intro 7591
dne 7592
mp 37 1275 7593
intro 7594
gen 7595
mp 647 1275 7596
intro 7597
dne 7598
intro 7599
mp 655 1275 1275
intro 7601
intro 7602
mp 657 1275 7603
intro 7604
dne 7605
mp 655 7600 7606
intro 7607
mp 360 1275 1275
intro 7609
intro 7610
mp 657 1275 7611
intro 7612
dne 7613
mp 360 7608 7614
intro 7615
mp 658 7616 1275
intro 7617
mp 648 1275 1275
intro 7619
intro 7620
mp 650 1275 7621
intro 7622
dne 7623
mp 648 7618 7624
intro 7625
mp 643 1275 1275
intro 7627
intro 7628
mp 650 1275 7629
intro 7630
dne 7631
mp 643 7626 7632
intro 7633
mp 651 7634 1275
intro 7635
intro 7636
gen 7637
gen 7638
gen 7639
gen 7640
mp 664 7434 7641
intro 7642
s 7450
+ 7644 1
= 7645 7450
imp 7646 89
all 7647
imp 7648 89
spec 181 626 1275
+ 7469 1
= 7651 7450
imp 7652 89
all 7653
imp 7654 89
= 7645 7469
imp 7656 89
all 7657
imp 7658 89
+ 4609 252
s 7660
+ 7661 1
* 846 17
+ 7663 127
= 7662 7664
imp 7665 89
all 7666
imp 7667 89
+ 7664 1
= 7669 5
imp 7670 89
all 7671
imp 7672 89
= 7662 5
imp 7674 89
all 7675
imp 7676 89
imp 7673 7677
imp 7668 7678
* 1242 127
+ 7680 569
s 7681
+ 7682 1
= 7683 17
imp 7684 89
all 7685
imp 7686 89
= 7683 5
imp 7688 89
all 7689
imp 7690 89
imp 108 7691
imp 7687 7692
all 7693
s 626
spec 125 7695 1275
spec 7694 629 7696
spec 7679 626 7697
+ 4245 620
+ 7699 1
= 7700 7469
imp 7701 89
all 7702
imp 7703 89
= 7645 7699
imp 7705 89
all 7706
imp 7707 89
+ 4609 846
= 7662 7709
imp 7710 89
all 7711
imp 7712 89
+ 7709 1
= 7714 5
imp 7715 89
all 7716
imp 7717 89
imp 7718 7677
imp 7713 7719
+ 625 618
spec 7694 7721 7696
spec 7720 629 7722
+ 4245 618
+ 7724 1
= 7725 7699
imp 7726 89
all 7727
imp 7728 89
= 7645 7724
imp 7730 89
all 7731
imp 7732 89
+ 4609 620
= 7662 7734
imp 7735 89
all 7736
imp 7737 89
+ 7734 1
= 7739 5
imp 7740 89
all 7741
imp 7742 89
imp 7743 7677
imp 7738 7744
+ 625 356
spec 7694 7746 7696
spec 7745 7721 7747
= 7695 7746
= 7644 1
imp 7750 7677
spec 110 7695 1275
spec 7751 7746 7752
= 1 7724
addS 625 112
law 7755
refl 7746
law 7757
subst 7754 7746 7695 7756 7758
mp 7749 7753 7759
mp 7733 7748 7760
+ 4245 1
= 7762 4245
imp 7763 89
all 7764
imp 7765 89
+ 4609 1
= 7767 4609
imp 7768 89
all 7769
imp 7770 89
= 1302 5
imp 7772 89
all 7773
imp 7774 89
+ 4609 5
= 7739 7776
imp 7777 89
all 7778
imp 7779 89
imp 7775 7780
imp 7771 7781
+ 7680 1
= 7783 7680
imp 7784 89
all 7785
imp 7786 89
+ 7680 17
+ 7788 1
+ 7680 5
= 7789 7790
imp 7791 89
all 7792
imp 7793 89
imp 108 7794
imp 7787 7795
all 7796
+ 5685 1
= 7798 112
imp 7799 89
all 7800
imp 7801 89
+ 5685 17
+ 7803 1
= 7804 135
imp 7805 89
all 7806
imp 7807 89
imp 108 7808
imp 7802 7809
all 7810
all 7811
spec 144 625 1275
spec 7812 625 7813
spec 7797 356 7814
spec 7782 618 7815
spec 92 625 1275
mp 7766 7816 7817
mp 624 7818 1275
mp 7729 7761 7819
mp 7708 7723 7820
+ 988 1
= 7822 7469
imp 7823 89
all 7824
imp 7825 89
= 7700 988
imp 7827 89
all 7828
imp 7829 89
= 7714 7663
imp 7831 89
all 7832
imp 7833 89
+ 7663 1
= 7835 5
imp 7836 89
all 7837
imp 7838 89
imp 7839 7718
imp 7834 7840
+ 7680 1242
+ 7842 1
= 7843 17
imp 7844 89
all 7845
imp 7846 89
= 7843 5
imp 7848 89
all 7849
imp 7850 89
imp 108 7851
imp 7847 7852
all 7853
spec 125 7721 1275
spec 7854 628 7855
spec 7841 629 7856
* 620 168
+ 7858 1
= 7859 988
imp 7860 89
all 7861
imp 7862 89
= 7700 7858
imp 7864 89
all 7865
imp 7866 89
* 846 356
= 7714 7868
imp 7869 89
all 7870
imp 7871 89
+ 7868 1
= 7873 5
imp 7874 89
all 7875
imp 7876 89
imp 7877 7718
imp 7872 7878
* 618 6
spec 7854 7880 7855
spec 7879 628 7881
= 7721 7880
= 7699 1
imp 7884 7718
spec 110 7721 1275
spec 7885 7880 7886
= 1 7858
mulS 618 5
law 7889
refl 7880
law 7891
subst 7888 7880 7721 7890 7892
mp 7883 7887 7893
mp 7867 7882 7894
= 7873 1171
imp 7896 89
all 7897
imp 7898 89
imp 4438 7899
imp 4608 7900
= 5571 1242
imp 7902 89
all 7903
imp 7904 89
* 1242 17
+ 7906 1
= 7907 1243
imp 7908 89
all 7909
imp 7910 89
imp 108 7911
imp 7905 7912
all 7913
= 5584 112
imp 7915 89
all 7916
imp 7917 89
* 1352 17
+ 7919 1
= 7920 148
imp 7921 89
all 7922
imp 7923 89
imp 108 7924
imp 7918 7925
all 7926
all 7927
spec 157 618 1275
spec 7928 618 7929
spec 7914 6 7930
spec 7901 1 7931
mp 4604 7932 4642
mp 186 7933 1275
mp 7863 7895 7934
mp 7830 7857 7935
= 629 629
spec 7824 17 1275
mp 7937 7938 7583
intro 7939
mp 7826 7936 7940
mp 7704 7821 7941
mp 7659 7698 7942
= 629 626
= 7469 1
imp 7945 7673
spec 110 629 1275
spec 7946 626 7947
= 1 7450
refl 626
law 7950
subst 7949 626 252 1275 7951
subst 7945 252 626 7952 1275
mp 7944 7948 7953
mp 7655 7943 7954
mp 7649 7650 7955
intro 7956
imp 204 89
spec 616 1 1275
spec 615 5 7959
mp 7958 7960 1275
mp 186 7957 7961
intro 7962
dne 7963
intro 7964
intro 7965
intro 7966
gen 7967
gen 7968
gen 7969
gen 7970
gen 7971
gen 7972
mp 639 7643 7973
intro 7974
imp 1805 89
spec 210 1 1275
spec 209 5 7977
imp 345 337
spec 206 5 1275
spec 7979 1 7980
mp 200 7981 1275
mp 204 7978 7982
subst 1805 1 5 1275 2127
mp 104 4006 7984
mp 108 1275 7985
intro 7986
mp 7976 7983 7987
intro 7988
gen 7989
gen 7990
mp 617 7975 7991
intro 7992
+ 5 243
= 7994 127
spec 6828 243 1275
* 5 485
+ 17 7997
= 7998 1
= 25 42
spec 15 5 1275
spec 8000 243 8001
subst 7999 244 127 7409 8002
mp 7995 7996 8003
intro 8004
mp 6830 1275 8005
intro 8006
gen 8007
mp 247 7401 8008
intro 8009
dne 8010
intro 8011
gen 8012
gen 8013
gen 8014
gen 8015
mp 614 7993 8016
intro 8017
= 7 127
imp 8019 89
all 8020
imp 8021 89
* 6 252
s 8023
* 8024 1
* 6674 17
s 8026
= 8025 8027
imp 8028 89
all 8029
imp 8030 89
imp 8022 8031
all 8032
imp 8033 89
all 8034
imp 204 425
imp 302 8036
all 8037
* 6 569
s 8039
* 8040 1
* 5277 17
s 8042
= 8041 8043
imp 8044 89
all 8045
imp 8046 89
imp 480 8047
all 8048
imp 8049 89
all 8050
imp 8051 89
imp 8038 8052
imp 417 8053
spec 499 17 1275
spec 8054 5 8055
mp 550 8056 1275
mp 557 8057 1275
+ 6679 112
= 5 8059
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
imp 7264 8064
imp 8065 89
imp 756 6324
imp 740 8067
all 8068
all 8069
imp 8070 89
imp 8066 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
s 7403
* 484 252
+ 8078 17
* 8077 8079
+ 252 8080
= 8081 519
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 517 8086
imp 8087 89
* 6705 112
s 8089
* 6704 576
+ 8091 127
* 8090 8092
+ 576 8093
= 8094 578
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
imp 575 8099
imp 8100 89
imp 585 8101
imp 568 8102
all 8103
all 8104
imp 8105 89
imp 8088 8106
imp 8107 89
s 375
* 237 127
+ 8110 5
* 8109 8111
+ 127 8112
spec 8074 8113 1275
= 25 484
imp 8115 89
all 8116
imp 8117 89
imp 121 5510
spec 175 5 1275
spec 8119 237 8120
= 128 484
imp 8122 89
all 8123
imp 8124 89
= 25 127
imp 8126 89
all 8127
imp 8128 89
= 113 252
imp 8130 89
all 8131
imp 8132 89
imp 1292 121
imp 8133 8134
all 1283
spec 125 5 1275
spec 8136 112 8137
spec 8135 237 8138
mp 8129 8139 1275
+ 5175 1
= 8141 484
imp 8142 89
all 8143
imp 8144 89
= 128 5175
imp 8146 89
all 8147
imp 8148 89
* 51 252
= 1284 8150
imp 8151 89
all 8152
imp 8153 89
+ 8150 1
= 8155 5
imp 8156 89
all 8157
imp 8158 89
imp 8159 1292
imp 8154 8160
spec 4076 4737 4077
spec 8161 237 8162
= 112 4737
spec 4081 4737 4082
= 1 5175
spec 56 112 1275
refl 4737
law 8168
subst 8166 4737 112 8167 8169
mp 8164 8165 8170
mp 8149 8163 8171
= 128 127
imp 8173 89
all 8174
imp 8175 89
= 289 356
imp 8177 89
all 8178
imp 8179 89
= 289 618
imp 8181 89
all 8182
imp 8183 89
= 8155 625
imp 8185 89
all 8186
imp 8187 89
imp 1292 8188
imp 8184 8189
= 289 620
imp 8191 89
all 8192
imp 8193 89
+ 4331 1
= 8195 988
imp 8196 89
all 8197
imp 8198 89
imp 108 8199
imp 8194 8200
all 8201
= 8195 148
imp 8203 89
all 8204
imp 8205 89
imp 108 8206
imp 550 8207
all 8208
all 8209
spec 157 51 1275
spec 8210 168 8211
spec 8202 112 8212
spec 8190 112 8213
spec 293 17 1275
mp 8180 8214 8215
spec 92 112 1275
mp 8176 8216 8217
mp 8145 8172 8218
mp 8125 8140 8219
mp 8118 8121 8220
mp 517 1275 8221
* 1 8111
+ 8223 127
* 8224 238
+ 8225 5
= 8113 8226
spec 8083 8224 1275
s 527
* 8229 8079
+ 252 8230
* 1 8079
+ 8232 252
* 8233 485
+ 8234 17
= 8231 8235
s 7265
* 6673 569
+ 8238 5
* 8237 8239
+ 569 8240
* 1 8239
+ 8242 569
* 8243 6674
+ 8244 5
= 8241 8245
all 8246
s 7288
* 6704 17
+ 8249 5
* 8248 8250
+ 17 8251
* 1 8250
+ 8253 17
* 8254 6705
+ 8255 5
= 8252 8256
all 8257
all 8258
spec 512 237 1275
spec 8259 127 8260
spec 8247 5 8261
spec 8236 1 8262
mp 8227 8228 8263
intro 8264
mp 8085 8222 8265
intro 8266
mp 8088 1275 8267
= 7343 8093
imp 8269 89
all 8270
imp 8271 89
* 5847 1
= 8273 5
imp 8274 89
all 8275
imp 8276 89
+ 747 5
= 8278 5884
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
imp 5883 8283
imp 8284 89
imp 8277 8285
imp 5891 8286
+ 8238 112
* 8027 8288
= 169 5893
imp 8290 89
all 8291
imp 8292 89
+ 5898 17
= 780 8294
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
imp 8293 8299
imp 8300 89
* 5893 1
= 8302 5
imp 8303 89
all 8304
imp 8305 89
+ 780 5
= 8307 8294
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
imp 8293 8312
imp 8313 89
imp 8306 8314
imp 8301 8315
all 8316
= 169 6441
imp 8318 89
all 8319
imp 8320 89
+ 6446 17
= 1327 8322
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
imp 8321 8327
imp 8328 89
* 6441 1
= 8330 5
imp 8331 89
all 8332
imp 8333 89
+ 1327 5
= 8335 8322
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 8321 8340
imp 8341 89
imp 8334 8342
imp 8329 8343
all 8344
all 8345
= 1409 519
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
imp 517 8351
imp 8352 89
+ 1409 5
= 8354 519
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
imp 517 8359
imp 8360 89
imp 531 8361
imp 8353 8362
all 8363
all 8364
all 8365
spec 545 569 1275
spec 8366 252 8367
spec 8346 5 8368
spec 8317 1 8369
spec 8287 8289 8370
mp 585 8371 1275
= 7343 8090
imp 8373 89
all 8374
imp 8375 89
* 846 576
s 8377
* 8378 127
s 8379
= 8273 8380
imp 8381 89
all 8382
imp 8383 89
* 8380 5
= 8273 8385
imp 8386 89
all 8387
imp 8388 89
imp 8384 8389
= 8302 17
imp 8391 89
all 8392
imp 8393 89
= 8302 69
imp 8395 89
all 8396
imp 8397 89
imp 8394 8398
all 8399
spec 322 8024 1275
spec 8400 8027 8401
spec 8390 8288 8402
= 7 569
imp 8404 89
all 8405
imp 8406 89
* 6 576
s 8408
* 8409 1
= 8410 8380
imp 8411 89
all 8412
imp 8413 89
imp 8407 8414
spec 8415 5 1275
mp 568 8416 1275
mp 8376 8403 8417
mp 8272 8372 8418
intro 8419
intro 8420
gen 8421
gen 8422
mp 8105 8268 8423
intro 8424
mp 8108 8114 8425
intro 8426
mp 8076 1275 8427
intro 8428
gen 8429
mp 8035 8058 8430
intro 8431
dne 8432
intro 8433
intro 8434
intro 8435
gen 8436
gen 8437
gen 8438
gen 8439
mp 609 8018 8440
intro 8441
mp 517 1275 1275
intro 8443
intro 8444
mp 525 1275 8445
intro 8446
dne 8447
mp 517 1275 8448
mp 523 1275 1275
intro 8450
intro 8451
mp 525 1275 8452
intro 8453
dne 8454
+ 569 17
= 8456 8059
imp 8457 89
all 8458
imp 8459 89
= 7265 17
imp 8461 89
all 8462
+ 576 112
+ 6710 127
= 8464 8465
imp 8466 89
all 8467
imp 8468 89
* 8 6674
+ 8470 112
= 8456 8471
spec 8467 8 1275
* 18 6705
+ 8474 127
= 3249 8475
* 5 6674
+ 8477 112
= 1 576
refl 569
law 8480
subst 8479 569 8478 1275 8481
* 17 6705
+ 8483 127
+ 8484 1
= 8485 8475
* 6705 5
= 1 8487
refl 7265
law 8489
subst 8488 7265 17 1275 8490
subst 3794 17 7265 8491 3802
+ 8484 8487
= 8493 1
* 127 252
* 1 8495
* 5 8495
+ 253 112
+ 8497 8498
+ 5 8499
+ 2257 8500
+ 8496 8501
+ 1 8502
= 1 8475
= 8475 1
+ 8497 253
+ 5 8506
+ 2257 8507
+ 8496 8508
+ 1 8509
+ 8510 112
* 252 569
* 5 8512
* 17 8512
+ 8514 3792
+ 17 8515
+ 894 8516
+ 8513 8517
+ 5 8518
+ 8519 127
= 8520 1
+ 8509 112
+ 1 8522
+ 8518 127
+ 5 8524
= 8525 8
= 8524 1
+ 8508 112
+ 8496 8528
+ 8517 127
+ 8513 8530
+ 8513 1
= 8531 8532
= 8530 1
+ 8507 112
+ 2257 8535
+ 8516 127
+ 894 8537
= 8538 4086
= 8537 1
+ 8506 112
+ 5 8541
+ 8515 127
+ 17 8543
= 8544 25
+ 8515 1
+ 3792 1
+ 8514 8547
= 8546 8548
* 569 576
* 112 8550
+ 8551 5
+ 8552 1
+ 8551 8
= 8553 8554
all 8555
spec 23 8497 1275
spec 8556 253 8557
spec 8549 112 8558
refl 8542
law 8560
subst 8545 8541 8499 8559 8561
+ 8516 1
+ 17 8546
= 8563 8564
+ 112 8
= 159 8566
all 8567
spec 23 5 1275
spec 8568 8506 8569
spec 8565 112 8570
subst 8540 8542 8500 8562 8571
refl 8536
law 8573
subst 8539 8535 8500 8572 8574
+ 8517 1
+ 894 8563
= 8576 8577
+ 4048 5
+ 8579 1
+ 4048 8
= 8580 8581
all 8582
spec 23 2257 1275
spec 8583 8507 8584
spec 8578 112 8585
subst 8534 8536 8501 8575 8586
refl 8529
law 8588
subst 8533 8528 8501 8587 8589
+ 8518 1
+ 8513 8576
= 8591 8592
* 17 8550
+ 8594 5
+ 8595 1
+ 8594 8
= 8596 8597
all 8598
spec 23 8496 1275
spec 8599 8508 8600
spec 8593 112 8601
subst 8527 8529 8502 8590 8602
refl 8523
law 8604
subst 8526 8522 8502 8603 8605
+ 8519 1
+ 5 8591
= 8607 8608
spec 23 1 1275
spec 22 8509 8610
spec 8609 112 8611
subst 8521 8523 8503 8606 8612
= 8475 7439
= 8474 1
+ 8495 252
+ 51 8616
* 13 8617
+ 5 17
+ 8512 569
+ 51 8620
* 8619 8621
= 8622 1
+ 8496 2257
+ 1 8624
+ 8625 8507
+ 8513 894
+ 5 8627
+ 8628 8516
= 8629 1
+ 8624 8507
+ 1 8631
+ 8627 8516
+ 5 8633
= 8634 8
+ 8627 1
+ 8513 4086
= 8636 8637
spec 8599 2257 8600
spec 8638 8507 8639
refl 8632
law 8641
subst 8635 8631 8509 8640 8642
+ 8628 1
+ 5 8636
= 8644 8645
spec 22 8624 8610
spec 8646 8507 8647
subst 8630 8632 8510 8643 8648
* 1 8617
* 5 8617
+ 8650 8651
* 5 8621
* 17 8621
+ 8653 8654
= 8655 1
+ 8625 8651
+ 8628 8654
= 8658 8644
= 8654 1
* 5 51
* 5 8616
+ 8661 8662
* 17 51
* 17 8620
+ 8664 8665
= 8666 1
+ 5 8662
+ 17 8665
= 8669 25
+ 8512 1
* 17 8671
+ 8514 70
= 8672 8673
* 112 8
+ 148 311
= 8675 8676
all 8677
spec 74 5 1275
spec 8678 8495 8679
spec 8674 252 8680
refl 8668
law 8682
subst 8670 8662 8506 8681 8683
+ 1 8665
= 8666 8685
refl 8663
law 8687
subst 8686 8661 5 2950 8688
subst 8667 8668 8507 8684 8689
* 17 289
+ 8664 70
= 8691 8692
spec 8678 51 8679
spec 8693 8616 8694
subst 8660 8663 8507 8690 8695
refl 8657
law 8697
subst 8659 8651 8507 8696 8698
+ 1 8654
= 8655 8700
= 8653 1
* 1 8616
+ 52 8703
* 5 8620
+ 8661 8705
= 8706 1
+ 1 8703
+ 5 8705
= 8709 8
* 5 8671
+ 8513 59
= 8711 8712
spec 74 1 1275
spec 73 8495 8714
spec 8713 252 8715
refl 8708
law 8717
subst 8710 8703 8624 8716 8718
+ 1 8705
= 8706 8720
spec 53 1 1275
refl 8704
law 8723
subst 8721 52 1 8722 8724
subst 8707 8708 8625 8719 8725
* 5 289
+ 8661 59
= 8727 8728
spec 73 51 8714
spec 8729 8616 8730
subst 8702 8704 8625 8726 8731
refl 8652
law 8733
subst 8701 8650 8625 8732 8734
subst 8656 8657 8626 8699 8735
* 8619 1
+ 59 70
= 8737 8738
spec 80 1 1275
spec 79 5 8740
spec 8739 8617 8741
subst 8623 8652 8626 8736 8742
subst 8623 8626 8510 8649 8743
* 13 6674
* 8619 6705
= 8746 8737
= 6705 1
+ 8616 51
+ 8620 51
= 8750 1
+ 51 252
+ 8495 8752
+ 8512 289
+ 51 8671
= 8754 8755
+ 8550 8
+ 8550 1
+ 5 8758
= 8757 8759
all 8760
spec 34 8495 1275
spec 8761 51 8762
spec 8756 252 8763
+ 8495 3292
+ 569 51
+ 8512 8766
= 8767 8671
+ 1 569
= 1544 8769
spec 15 252 1275
spec 8770 51 8771
refl 8765
law 8773
subst 8768 3292 8752 8772 8774
+ 8620 1
+ 8512 1544
= 8776 8777
+ 8550 5
+ 8779 1
= 8780 8757
all 8781
spec 23 8495 1275
spec 8782 252 8783
spec 8778 51 8784
subst 8751 8765 8753 8775 8785
subst 8751 8753 8617 8764 8786
s 8616
= 1 8750
+ 8616 0
s 8790
+ 8620 0
s 8792
= 8793 193
add0 8616
law 8795
refl 8791
law 8797
subst 8794 8790 8616 8796 8798
addS 8616 0
law 8800
subst 8751 8791 8788 8799 8801
refl 8749
law 8803
subst 8789 8749 8788 8802 8804
= 6705 193
= 6704 1
* 3278 252
* 8752 569
= 8809 1
+ 252 8495
spec 8770 8495 8771
+ 8150 8495
* 51 569
+ 8814 8512
+ 1 8512
= 8815 8816
spec 56 252 1275
refl 8813
law 8819
subst 8817 8150 252 8818 8820
* 8752 1
+ 55 2336
= 8822 8823
+ 51 5
* 8825 1
+ 55 59
= 8826 8827
all 8828
spec 80 51 1275
spec 8829 127 8830
spec 8824 252 8831
subst 8810 8813 8811 8821 8832
subst 8810 8811 8616 8812 8833
= 6704 3020
= 620 1
= 1 3292
= 3292 1
+ 127 0
s 8839
= 2861 193
add0 127
law 8842
refl 8840
law 8844
subst 8841 8839 127 8843 8845
addS 127 0
law 8847
subst 8838 8840 618 8846 8848
refl 3290
law 8850
subst 8837 3290 618 8849 8851
subst 8836 3290 3278 3295 8852
refl 6673
law 8854
subst 8835 618 3278 8853 8855
subst 8807 8808 8616 8834 8856
refl 6674
law 8858
subst 8806 6673 8616 8857 8859
subst 8748 8788 8749 8805 8860
subst 8748 8749 8617 8787 8861
refl 8745
law 8863
subst 8747 6674 8617 8862 8864
= 8474 6710
spec 8000 1 8001
refl 8470
law 8868
subst 8866 8 13 8867 8869
subst 8615 8745 8618 8865 8870
subst 8615 8618 8510 8744 8871
refl 8471
law 8873
subst 8614 8470 8510 8872 8874
subst 8505 8511 8503 8613 8875
subst 8504 8471 8503 8876 8874
+ 8500 8625
+ 3792 127
+ 8514 8879
+ 17 8880
+ 8881 8628
= 8882 1
+ 2257 8499
+ 8496 8884
+ 1 8885
+ 5 8886
+ 894 8880
+ 8513 8888
+ 5 8889
+ 17 8890
= 8891 1
+ 5 8885
+ 1 8893
+ 17 8889
+ 5 8895
= 8896 8
= 8895 1
+ 5 8884
+ 8496 8899
+ 17 8888
+ 8513 8901
= 8902 8532
+ 17 4086
+ 894 25
= 8904 8905
+ 5 113
= 8566 8907
all 8908
spec 34 5 1275
spec 8909 2257 8910
spec 8906 8499 8911
refl 8900
law 8913
subst 8903 8899 8501 8912 8914
+ 17 8532
+ 8513 25
= 8916 8917
spec 8909 8496 8910
spec 8918 8884 8919
subst 8898 8900 8502 8915 8920
refl 8894
law 8922
subst 8897 8893 8502 8921 8923
spec 8909 1 8910
spec 32 8885 8925
subst 8892 8894 8503 8924 8926
+ 8499 8625
+ 5 8928
+ 8880 8628
+ 17 8930
= 8931 25
= 8930 1
+ 2257 8498
+ 8496 8934
+ 1 8935
+ 8497 8936
+ 894 8879
+ 8513 8938
+ 5 8939
+ 8514 8940
= 8941 1
+ 8497 8935
+ 1 8943
+ 8514 8939
+ 5 8945
= 8946 8
= 8945 1
+ 8497 8934
+ 8496 8949
+ 8514 8938
+ 8513 8951
= 8952 8532
+ 8514 4086
+ 8514 1
+ 894 8955
= 8954 8956
+ 8551 1
+ 5 8958
= 8554 8959
all 8960
spec 34 8497 1275
spec 8961 2257 8962
spec 8957 8498 8963
refl 8950
law 8965
subst 8953 8949 8884 8964 8966
+ 8514 8532
+ 8513 8955
= 8968 8969
spec 8961 8496 8962
spec 8970 8934 8971
subst 8948 8950 8885 8967 8972
refl 8944
law 8974
subst 8947 8943 8885 8973 8975
+ 8514 8
+ 5 8955
= 8977 8978
spec 8961 1 8962
spec 8979 8935 8980
subst 8942 8944 8886 8976 8981
+ 8498 8625
+ 8497 8983
+ 8879 8628
+ 8514 8985
= 8986 8955
= 8985 1
+ 2257 112
+ 8496 8989
+ 1 8990
+ 253 8991
+ 894 127
+ 8513 8993
+ 5 8994
+ 3792 8995
= 8996 1
+ 253 8990
+ 1 8998
+ 3792 8994
+ 5 9000
= 9001 8
= 9000 1
+ 253 8989
+ 8496 9004
+ 3792 8993
+ 8513 9006
= 9007 8532
+ 3792 4086
+ 894 8547
= 9009 9010
+ 4888 8
+ 4888 1
+ 5 9013
= 9012 9014
all 9015
spec 34 253 1275
spec 9016 2257 9017
spec 9011 112 9018
refl 9005
law 9020
subst 9008 9004 8934 9019 9021
+ 3792 8532
+ 8513 8547
= 9023 9024
spec 9016 8496 9017
spec 9025 8989 9026
subst 9003 9005 8935 9022 9027
refl 8999
law 9029
subst 9002 8998 8935 9028 9030
+ 3792 8
+ 5 8547
= 9032 9033
spec 9016 1 9017
spec 9034 8990 9035
subst 8997 8999 8936 9031 9036
+ 112 8625
+ 253 9038
+ 127 8628
+ 3792 9040
= 9041 8547
= 9040 1
+ 112 8624
+ 1 9044
+ 127 8627
+ 5 9046
= 9047 8
= 9046 1
+ 112 2257
+ 8496 9050
+ 127 894
+ 8513 9052
= 9053 8532
= 128 7439
spec 15 112 1275
spec 9055 2257 9056
refl 9051
law 9058
subst 9054 9050 8989 9057 9059
+ 127 8532
+ 8513 128
= 9061 9062
+ 252 8
+ 5 1284
= 9064 9065
all 9066
spec 34 112 1275
spec 9067 8496 9068
spec 9063 2257 9069
subst 9049 9051 8990 9060 9070
refl 9045
law 9072
subst 9048 9044 8990 9071 9073
spec 9067 1 9068
spec 3285 8624 9075
subst 9043 9045 8991 9074 9076
refl 9039
law 9078
subst 9042 9038 8991 9077 9079
+ 8879 1
+ 3792 128
= 9081 9082
+ 4888 5
+ 9084 1
= 9085 9012
all 9086
spec 23 253 1275
spec 9087 112 9088
spec 9083 8625 9089
subst 8988 9039 8992 9080 9090
subst 8988 8992 8936 9037 9091
refl 8984
law 9093
subst 8987 8983 8936 9092 9094
+ 8880 1
+ 8514 9081
= 9096 9097
spec 8556 8498 8557
spec 9098 8625 9099
subst 8933 8984 8937 9095 9100
subst 8933 8937 8886 8982 9101
refl 8929
law 9103
subst 8932 8928 8886 9102 9104
+ 8881 1
+ 17 9096
= 9106 9107
spec 8568 8499 8569
spec 9108 8625 9109
subst 8883 8929 8887 9105 9110
subst 8883 8887 8503 8927 9111
+ 8500 7265
+ 8881 8487
= 9114 9106
= 8487 1
* 8617 1
* 8621 5
= 9118 1
* 8616 1
+ 55 9120
* 8620 5
+ 218 9122
= 9123 1
+ 1 9120
+ 5 9122
= 9126 8
= 9122 1
* 8495 1
+ 9129 2336
* 8512 5
* 569 5
+ 9131 9132
= 9133 1
+ 8496 2336
+ 8513 9132
= 9136 8532
* 569 1
= 9138 3020
spec 66 252 1275
spec 9139 1 9140
refl 9135
law 9142
subst 9137 2336 2257 9141 9143
+ 1 9132
= 9133 9145
= 9131 1
* 127 2257
* 252 894
= 9149 1
* 2220 252
* 253 1
* 5 2336
= 9152 9153
spec 85 127 3151
spec 9154 252 9155
* 2331 252
* 3165 569
= 9158 3020
= 2336 2257
spec 66 127 1275
spec 9160 1 9161
refl 9157
law 9163
subst 9159 2331 2220 9162 9164
= 1 9158
* 9132 1
* 569 59
= 9167 9168
all 9169
spec 86 127 1275
spec 9170 1 9171
spec 3168 252 9172
subst 9166 9157 9148 9173 9164
subst 9150 9157 9151 9165 9174
subst 9150 9151 8496 9156 9175
* 127 2336
* 252 9132
= 9178 2336
refl 9177
law 9180
subst 9179 2336 2257 9141 9181
* 8512 1
* 252 9138
= 9183 9184
spec 9170 252 9171
spec 9185 1 9186
subst 9147 9177 9148 9182 9187
subst 9147 9148 8496 9176 9188
refl 9130
law 9190
subst 9146 9129 8496 9189 9191
subst 9134 9135 8624 9144 9192
* 8620 1
+ 9183 9138
= 9194 9195
* 8779 1
* 8550 1
+ 9198 59
= 9197 9199
all 9200
spec 80 8495 1275
spec 9201 252 9202
spec 9196 1 9203
subst 9128 9130 8624 9193 9204
refl 9125
law 9206
subst 9127 9120 8624 9205 9207
+ 1 9122
= 9123 9209
spec 56 1 1275
refl 9121
law 9212
subst 9210 55 1 9211 9213
subst 9124 9125 8625 9208 9214
* 8621 1
+ 55 9194
= 9216 9217
spec 8829 8616 8830
spec 9218 1 9219
subst 9119 9121 8625 9215 9220
= 8487 64
subst 9222 6674 8617 8862 8490
subst 9116 9117 8625 9221 9223
refl 9113
law 9225
subst 9115 7265 8625 9224 9226
+ 1 8487
= 8493 9228
= 8484 1
= 8484 7439
= 8483 1
= 8483 70
refl 8477
law 9234
subst 9233 6674 8617 8862 9235
subst 9232 8651 8507 8696 9236
refl 8478
law 9238
subst 9231 8477 8507 9237 9239
subst 9230 8535 8500 8572 9240
+ 8478 7265
refl 9242
law 9243
subst 9229 8478 8500 9241 9244
subst 8494 9113 8878 9227 9245
subst 8494 8878 8503 9112 9246
subst 8494 8503 8471 8877 9247
subst 8486 7265 17 8492 9248
subst 8476 8478 569 8482 9249
mp 8472 8473 9250
intro 9251
mp 8469 1275 9252
intro 9253
gen 9254
mp 8463 1275 9255
intro 9256
dne 9257
mp 8460 1275 9258
intro 9259
gen 9260
mp 522 8455 9261
intro 9262
dne 9263
mp 536 8449 9264
intro 9265
intro 9266
intro 9267
gen 9268
gen 9269
gen 9270
gen 9271
gen 9272
mp 546 8442 9273
intro 9274
+ 2857 17
* 723 9276
+ 112 9277
= 9278 1
* 5 112
* 1 9280
* 17 112
* 1 9282
* 112 112
* 17 9284
* 1 9285
+ 17 9282
+ 5 9287
+ 9286 9288
+ 9283 9289
+ 9281 9290
+ 64 9291
* 5 9276
+ 9293 112
* 9294 618
+ 9295 17
= 1 9296
= 9296 1
+ 9286 9287
+ 9283 9299
+ 9281 9300
+ 64 9301
+ 9302 5
* 5 17
* 5 5027
* 112 127
* 5 9306
* 127 127
* 112 9308
* 5 9309
+ 112 9306
+ 9310 9311
+ 9307 9312
+ 9305 9313
+ 9304 9314
+ 9315 17
= 9316 1
+ 9301 5
+ 64 9318
+ 9314 17
+ 9304 9320
+ 9304 1
= 9321 9322
= 9320 1
+ 9300 5
+ 9281 9325
+ 9313 17
+ 9305 9327
+ 9305 1
= 9328 9329
= 9327 1
+ 9299 5
+ 9283 9332
+ 9312 17
+ 9307 9334
+ 9307 1
= 9335 9336
= 9334 1
+ 9287 5
+ 9286 9339
+ 9311 17
+ 9310 9341
+ 9310 1
= 9342 9343
= 9341 1
+ 5 9282
+ 17 9346
+ 112 25
+ 17 113
= 9348 9349
spec 3286 5 3287
spec 9350 9282 9351
+ 9282 5
+ 17 9353
+ 9306 17
+ 112 9355
= 9356 113
+ 9306 1
+ 1 9306
= 9358 9359
spec 15 9282 1275
spec 9360 5 9361
refl 9354
law 9363
subst 9357 9353 9346 9362 9364
+ 9311 1
+ 112 9358
= 9366 9367
spec 3305 9282 3306
spec 9368 5 9369
subst 9345 9354 9347 9365 9370
subst 9345 9347 9288 9352 9371
refl 9340
law 9373
subst 9344 9339 9288 9372 9374
+ 9312 1
+ 9310 9366
= 9376 9377
* 252 252
* 127 9379
* 17 9380
+ 9381 5
+ 9382 1
+ 9381 8
= 9383 9384
all 9385
spec 23 9286 1275
spec 9386 9287 9387
spec 9378 5 9388
subst 9338 9340 9289 9375 9389
refl 9333
law 9391
subst 9337 9332 9289 9390 9392
+ 9313 1
+ 9307 9376
= 9394 9395
* 17 8495
+ 9397 5
+ 9398 1
+ 9397 8
= 9399 9400
all 9401
spec 23 9283 1275
spec 9402 9299 9403
spec 9396 5 9404
subst 9331 9333 9290 9393 9405
refl 9326
law 9407
subst 9330 9325 9290 9406 9408
+ 9314 1
+ 9305 9394
= 9410 9411
* 17 854
+ 9413 5
+ 9414 1
+ 9413 8
= 9415 9416
all 9417
spec 23 9281 1275
spec 9418 9300 9419
spec 9412 5 9420
subst 9324 9326 9291 9409 9421
refl 9319
law 9423
subst 9323 9318 9291 9422 9424
+ 9315 1
+ 9304 9410
= 9426 9427
+ 9353 1
+ 9282 8
= 9429 9430
all 9431
spec 23 64 1275
spec 9432 9301 9433
spec 9428 5 9434
subst 9317 9319 9292 9425 9435
= 9296 42
= 9295 1
+ 9283 17
+ 64 9439
* 9440 3222
+ 9307 112
+ 9304 9442
* 9443 3278
= 9444 1
+ 64 9281
+ 9446 9300
+ 9304 9305
+ 9448 1
+ 9304 9329
= 9449 9450
spec 9432 9281 9433
spec 9451 9300 9452
* 64 3222
* 9439 3222
+ 9454 9455
* 9304 3278
* 9442 3278
+ 9457 9458
= 9459 1
+ 9446 9455
+ 9448 9458
= 9462 9449
= 9458 1
+ 9283 9286
+ 9465 9287
+ 9307 9310
+ 9467 1
+ 9307 9343
= 9468 9469
spec 9402 9286 9403
spec 9470 9287 9471
* 9283 3222
* 17 3222
+ 9473 9474
* 9307 3278
* 112 3278
+ 9476 9477
= 9478 1
+ 9465 9474
+ 9467 9477
= 9481 9468
= 9477 1
+ 8664 9282
* 112 51
+ 9485 9306
= 9486 9359
spec 53 17 1275
refl 9484
law 9489
subst 9487 8664 17 9488 9490
* 112 289
+ 9485 311
= 9492 9493
* 127 8
+ 2420 2331
= 9495 9496
all 9497
spec 74 17 1275
spec 9498 51 9499
spec 9494 112 9500
subst 9483 9484 9287 9491 9501
refl 9480
law 9503
subst 9482 9474 9287 9502 9504
+ 1 9477
= 9478 9506
= 9476 1
* 9283 51
* 9283 112
+ 9509 9510
* 9307 51
* 9307 127
+ 9512 9513
= 9514 1
+ 9283 9510
+ 9307 9513
= 9517 9336
= 9513 1
* 9282 112
* 1 9520
* 9306 127
* 5 9522
= 9523 59
* 9306 1
* 112 2331
= 9525 9526
all 3164
spec 86 17 1275
spec 9528 112 9529
spec 9527 112 9530
refl 9521
law 9532
subst 9524 9520 9285 9531 9533
* 9307 1
* 5 9525
= 9535 9536
spec 85 9282 3151
spec 9537 112 9538
subst 9519 9521 9286 9534 9539
refl 9516
law 9541
subst 9518 9510 9286 9540 9542
+ 1 9513
= 9514 9544
spec 53 9283 1275
refl 9511
law 9547
subst 9545 9509 9283 9546 9548
subst 9515 9516 9465 9543 9549
* 9307 289
+ 9512 9535
= 9551 9552
* 9397 8
* 9397 5
* 9397 1
+ 9555 9556
= 9554 9557
all 9558
spec 74 9283 1275
spec 9559 51 9560
spec 9553 112 9561
subst 9508 9511 9465 9550 9562
refl 9475
law 9564
subst 9507 9473 9465 9563 9565
subst 9479 9480 9466 9505 9566
* 9442 1
+ 9535 311
= 9568 9569
* 9398 1
+ 9556 59
= 9571 9572
all 9573
spec 80 9283 1275
spec 9574 17 9575
spec 9570 3222 9576
subst 9464 9475 9466 9567 9577
subst 9464 9466 9300 9472 9578
refl 9461
law 9580
subst 9463 9455 9300 9579 9581
+ 1 9458
= 9459 9583
= 9457 1
* 64 51
* 64 112
+ 9586 9587
* 9304 51
* 9304 127
+ 9589 9590
= 9591 1
+ 64 9587
+ 9304 9590
= 9594 9322
* 9304 1
* 5 70
= 9596 9597
spec 85 5 3151
spec 9598 112 9599
refl 9593
law 9601
subst 9595 9587 9281 9600 9602
+ 1 9590
= 9591 9604
spec 53 64 1275
refl 9588
law 9607
subst 9605 9586 64 9606 9608
subst 9592 9593 9446 9603 9609
* 9304 289
+ 9589 9596
= 9611 9612
* 9282 8
* 9282 5
* 9282 1
+ 9615 9616
= 9614 9617
all 9618
spec 74 64 1275
spec 9619 51 9620
spec 9613 112 9621
subst 9585 9588 9446 9610 9622
refl 9456
law 9624
subst 9584 9454 9446 9623 9625
subst 9460 9461 9447 9582 9626
* 9443 1
+ 9596 9568
= 9628 9629
* 9353 1
+ 9616 59
= 9631 9632
all 9633
spec 80 64 1275
spec 9634 9439 9635
spec 9630 3222 9636
subst 9445 9456 9447 9627 9637
subst 9445 9447 9302 9453 9638
* 9440 356
* 9443 618
= 9641 9628
= 618 1
spec 9055 51 9056
= 1 3290
= 3290 1
= 8840 193
add0 112
law 9648
refl 3257
law 9650
subst 9647 2980 112 9649 9651
addS 112 0
law 9653
subst 9646 3257 356 9652 9654
refl 3253
law 9656
subst 9645 3253 356 9655 9657
subst 9643 3253 3222 9644 9658
refl 9640
law 9660
subst 9642 356 3222 9659 9661
* 1 618
= 9295 9663
= 9294 1
+ 64 9283
+ 9666 17
+ 9304 9307
+ 9668 1
+ 9304 9336
= 9669 9670
spec 9432 9283 9433
spec 9671 17 9672
= 9294 3249
= 9293 1
* 1 9346
* 5 25
+ 9304 59
= 9677 9678
spec 73 5 8714
spec 9679 9282 9680
= 9293 59
= 9276 1
= 9276 42
spec 3155 17 3156
refl 502
law 9686
subst 9684 406 9282 9685 9687
subst 9683 9353 9346 9362 9688
refl 505
law 9690
subst 9682 502 9346 9689 9691
subst 9675 9676 9666 9681 9692
refl 506
law 9694
subst 9674 505 9666 9693 9695
subst 9665 9667 9440 9673 9696
refl 507
law 9698
subst 9664 506 9440 9697 9699
subst 9438 9640 9441 9662 9700
subst 9438 9441 9302 9639 9701
refl 508
law 9703
subst 9437 507 9302 9702 9704
subst 9298 9303 9292 9436 9705
subst 9297 508 9292 9706 9704
+ 9286 9346
+ 9283 9708
+ 9281 9709
+ 64 9710
+ 17 9711
+ 17 9306
+ 9310 9713
+ 9307 9714
+ 9305 9715
+ 9304 9716
+ 112 9717
= 9718 1
+ 17 9710
+ 64 9720
+ 112 9716
+ 9304 9722
= 9723 9322
= 9722 1
+ 17 9709
+ 9281 9726
+ 112 9715
+ 9305 9728
= 9729 9329
= 9728 1
+ 17 9708
+ 9283 9732
+ 112 9714
+ 9307 9734
= 9735 9336
= 9734 1
+ 9286 9347
+ 112 9713
+ 9310 9739
= 9740 9343
refl 9738
law 9742
subst 9741 9347 9288 9352 9743
+ 112 9343
+ 9310 113
= 9745 9746
spec 3286 9286 3287
spec 9747 9346 9748
subst 9737 9738 9289 9744 9749
refl 9733
law 9751
subst 9736 9732 9289 9750 9752
+ 112 9336
+ 9307 113
= 9754 9755
spec 3286 9283 3287
spec 9756 9708 9757
subst 9731 9733 9290 9753 9758
refl 9727
law 9760
subst 9730 9726 9290 9759 9761
+ 112 9329
+ 9305 113
= 9763 9764
spec 3286 9281 3287
spec 9765 9709 9766
subst 9725 9727 9291 9762 9767
refl 9721
law 9769
subst 9724 9720 9291 9768 9770
+ 112 9322
+ 9304 113
= 9772 9773
spec 3286 64 3287
spec 9774 9710 9775
subst 9719 9721 9292 9771 9776
= 9278 113
= 9277 1
+ 1 1015
+ 51 9780
* 9781 9346
+ 5 3147
+ 51 9783
* 9784 9713
= 9785 1
+ 9281 9465
+ 64 9787
+ 9346 9788
+ 9305 9467
+ 9304 9790
+ 9713 9791
= 9792 1
+ 9286 9282
+ 9283 9794
+ 9281 9795
+ 64 9796
+ 5 9797
+ 9310 9306
+ 9307 9799
+ 9305 9800
+ 9304 9801
+ 17 9802
= 9803 1
+ 5 9796
+ 64 9805
+ 17 9801
+ 9304 9807
= 9808 9322
= 9807 1
+ 5 9795
+ 9281 9811
+ 17 9800
+ 9305 9813
= 9814 9329
= 9813 1
+ 5 9794
+ 9283 9817
+ 17 9799
+ 9307 9819
= 9820 9336
+ 17 9343
+ 9310 25
= 9822 9823
spec 8909 9286 8910
spec 9824 9282 9825
refl 9818
law 9827
subst 9821 9817 9708 9826 9828
+ 17 9336
+ 9307 25
= 9830 9831
spec 8909 9283 8910
spec 9832 9794 9833
subst 9816 9818 9709 9829 9834
refl 9812
law 9836
subst 9815 9811 9709 9835 9837
+ 17 9329
+ 9305 25
= 9839 9840
spec 8909 9281 8910
spec 9841 9795 9842
subst 9810 9812 9710 9838 9843
refl 9806
law 9845
subst 9809 9805 9710 9844 9846
+ 17 9322
+ 9304 25
= 9848 9849
spec 8909 64 8910
spec 9850 9796 9851
subst 9804 9806 9711 9847 9852
+ 9282 9788
+ 5 9854
+ 9306 9791
+ 17 9856
= 9857 25
= 9856 1
+ 9282 9787
+ 64 9860
+ 9306 9790
+ 9304 9862
= 9863 9322
= 9862 1
+ 9282 9465
+ 9281 9866
+ 9306 9467
+ 9305 9868
= 9869 9329
= 9868 1
+ 9282 9286
+ 9283 9872
+ 9306 9310
+ 9307 9874
= 9875 9336
spec 9360 9286 9361
refl 9873
law 9878
subst 9876 9872 9794 9877 9879
+ 9306 9336
+ 9307 9358
= 9881 9882
+ 8495 8
+ 8495 1
+ 5 9885
= 9884 9886
all 9887
spec 34 9282 1275
spec 9888 9283 9889
spec 9883 9286 9890
subst 9871 9873 9795 9880 9891
refl 9867
law 9893
subst 9870 9866 9795 9892 9894
+ 9306 9329
+ 9305 9358
= 9896 9897
spec 9888 9281 9889
spec 9898 9465 9899
subst 9865 9867 9796 9895 9900
refl 9861
law 9902
subst 9864 9860 9796 9901 9903
+ 9306 9322
+ 9304 9358
= 9905 9906
spec 9888 64 9889
spec 9907 9787 9908
subst 9859 9861 9797 9904 9909
refl 9855
law 9911
subst 9858 9854 9797 9910 9912
+ 9713 1
+ 17 9358
= 9914 9915
spec 8568 9282 8569
spec 9916 9788 9917
subst 9793 9855 9798 9913 9918
subst 9793 9798 9711 9853 9919
* 51 9346
* 9780 9346
+ 9921 9922
* 51 9713
* 9783 9713
+ 9924 9925
= 9926 1
+ 9346 9922
+ 9713 9925
= 9929 9914
= 9925 1
+ 9281 9286
+ 9666 9932
+ 9305 9310
+ 9668 9934
= 9935 1
+ 9283 9932
+ 64 9937
+ 9307 9934
+ 9304 9939
= 9940 9322
+ 9307 9329
+ 9305 9336
= 9942 9943
+ 9397 1
+ 5 9945
= 9400 9946
all 9947
spec 34 9283 1275
spec 9948 9281 9949
spec 9944 9286 9950
refl 9938
law 9952
subst 9941 9937 9787 9951 9953
spec 9671 9932 9672
subst 9936 9938 9788 9954 9955
* 1015 9346
+ 9676 9957
* 5 9713
* 3147 9713
+ 9959 9960
= 9961 1
+ 9666 9957
+ 9668 9960
= 9964 9669
= 9960 1
* 1015 5
* 1015 9282
+ 9967 9968
* 3147 17
* 3147 9306
+ 9970 9971
= 9972 1
+ 9281 9968
+ 9305 9971
= 9975 9329
= 9971 1
* 112 9282
* 1 9978
* 127 9306
* 5 9980
= 9981 59
= 9980 1
* 406 112
* 2857 127
= 9985 2220
refl 9984
law 9987
subst 9986 406 9282 9685 9988
= 1 9985
* 2857 1
* 127 311
= 9991 9992
spec 3169 17 3170
spec 9993 112 9994
subst 9990 9984 9978 9995 9988
subst 9983 9984 9520 9989 9996
subst 9983 9520 9285 9531 9997
refl 9979
law 9999
subst 9982 9978 9285 9998 10000
spec 3150 9282 3152
subst 9977 9979 9286 10001 10002
refl 9974
law 10004
subst 9976 9968 9286 10003 10005
+ 1 9971
= 9972 10007
= 9970 1
* 1 148
* 5 146
= 10011 59
spec 3155 5 3156
refl 10010
law 10014
subst 10012 148 9280 10013 10015
spec 3150 5 3152
subst 10009 10010 9281 10016 10017
refl 9969
law 10019
subst 10008 9967 9281 10018 10020
subst 9973 9974 9932 10006 10021
* 3147 25
+ 9970 3148
= 10023 10024
* 17 252
* 10026 8
* 10026 5
* 10026 1
+ 10028 10029
= 10027 10030
all 10031
spec 74 1015 1275
spec 10032 5 10033
spec 10025 9282 10034
subst 9966 9969 9932 10022 10035
refl 9963
law 10037
subst 9965 9957 9932 10036 10038
+ 1 9960
= 9961 10040
refl 9958
law 10042
subst 10041 9676 9666 9681 10043
subst 9962 9963 9933 10039 10044
* 9783 1
+ 59 3148
= 10046 10047
spec 79 1015 8740
spec 10048 9346 10049
subst 9931 9958 9933 10045 10050
subst 9931 9933 9788 9956 10051
refl 9928
law 10053
subst 9930 9922 9788 10052 10054
+ 1 9925
= 9926 10056
= 9924 1
* 51 9282
+ 218 10059
* 51 9306
+ 4331 10061
= 10062 1
+ 5 10059
+ 17 10061
= 10065 25
spec 56 9282 1275
refl 10064
law 10068
subst 10066 10059 9282 10067 10069
+ 1 10061
= 10062 10071
spec 56 5 1275
refl 10060
law 10074
subst 10072 218 5 10073 10075
subst 10063 10064 9346 10070 10076
* 51 25
+ 4331 55
= 10078 10079
* 51 8
+ 218 55
= 10081 10082
all 10083
spec 74 51 1275
spec 10084 5 10085
spec 10080 9282 10086
subst 10058 10060 9346 10077 10087
refl 9923
law 10089
subst 10057 9921 9346 10088 10090
subst 9927 9928 9789 10055 10091
* 9784 1
+ 55 10046
= 10093 10094
spec 8829 9780 8830
spec 10095 9346 10096
subst 9786 9923 9789 10092 10097
subst 9786 9789 9711 9920 10098
* 9781 502
* 9784 9276
= 10101 10093
refl 10100
law 10103
subst 10102 502 9346 9689 10104
* 1 9276
= 9277 10106
= 723 1
+ 9780 51
+ 9783 51
= 10110 1
+ 51 1015
+ 1 10112
+ 5 289
+ 51 8
= 10114 10115
spec 34 1 1275
spec 33 51 10117
spec 10116 1015 10118
+ 1015 51
+ 1 10120
+ 3147 51
+ 5 10122
= 10123 8
+ 3147 1
+ 1 3147
= 10125 10126
spec 15 1015 1275
spec 10127 51 10128
refl 10121
law 10130
subst 10124 10120 10112 10129 10131
+ 9783 1
+ 5 10125
= 10133 10134
spec 22 1015 8610
spec 10135 51 10136
subst 10111 10121 10113 10132 10137
subst 10111 10113 9781 10119 10138
s 9780
= 1 10110
+ 9780 0
s 10142
+ 9783 0
s 10144
= 10145 193
add0 9780
law 10147
refl 10143
law 10149
subst 10146 10142 9780 10148 10150
addS 9780 0
law 10152
subst 10111 10143 10140 10151 10153
refl 10109
law 10155
subst 10141 10109 10140 10154 10156
= 723 193
= 625 1
* 3222 1
* 3278 5
= 10161 1
+ 55 311
+ 218 2420
= 10164 1
+ 1 311
+ 5 2420
= 10167 8
refl 10166
law 10169
subst 10168 311 1015 3157 10170
+ 1 2420
= 10164 10172
refl 10163
law 10174
subst 10173 55 1 9211 10175
subst 10165 10166 9780 10171 10176
* 3278 1
+ 55 2331
= 10178 10179
spec 8829 112 8830
spec 10180 1 10181
subst 10162 10163 9780 10177 10182
= 625 64
refl 361
law 10185
subst 10184 356 3222 9659 10186
subst 10159 10160 9780 10183 10187
refl 501
law 10189
subst 10158 361 9780 10188 10190
subst 10108 10140 10109 10157 10191
subst 10108 10109 9781 10139 10192
refl 503
law 10194
subst 10107 501 9781 10193 10195
subst 9779 10100 9782 10105 10196
subst 9779 9782 9711 10099 10197
refl 504
law 10199
subst 9778 503 9711 10198 10200
subst 9279 9712 9292 9777 10201
subst 9279 9292 508 9707 10202
gen 10203
gen 10204
gen 10205
gen 10206
mp 513 9275 10207
intro 10208
imp 480 8031
all 10210
imp 10211 89
all 10212
imp 10213 89
imp 204 10214
all 10215
spec 10215 1 1275
spec 92 1 1275
mp 92 10217 10218
intro 10219
imp 360 8031
all 10221
imp 10222 89
all 10223
imp 10224 89
imp 436 10225
imp 10215 10226
all 10227
= 7 0
imp 10229 89
all 10230
imp 10231 89
imp 10232 491
all 10233
imp 10234 89
all 10235
imp 10236 89
imp 97 10237
ind 10215
* 6 112
s 10240
* 10241 1
* 238 0
s 10243
= 10242 10244
imp 10245 89
all 10246
imp 10247 89
imp 10232 10248
all 10249
spec 10235 0 1275
spec 181 1 1275
imp 97 186
imp 236 10253
= 722 17
imp 10255 89
all 10256
imp 10257 89
imp 108 4438
imp 10258 10259
all 10260
spec 125 193 1275
spec 10261 0 10262
spec 10254 1 10263
mp 10232 10264 1275
mp 97 10265 3926
mp 180 10252 10266
intro 10267
dne 10268
intro 10269
gen 10270
mp 10250 10251 10271
intro 10272
intro 10273
mp 10238 10239 10274
spec 7224 5 7225
mp 102 10276 7227
mp 436 10277 1275
mp 204 1275 10278
= 7 618
imp 10280 89
all 10281
imp 10282 89
* 6705 17
s 10284
= 8041 10285
imp 10286 89
all 10287
imp 10288 89
imp 10283 10289
all 10290
imp 10291 89
all 10292
imp 10293 89
* 441 5
= 10295 8237
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
all 10300
= 113 112
imp 10302 89
all 10303
imp 10304 89
* 571 5
= 10306 8248
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
all 10311
imp 10312 89
imp 8022 10313
imp 8176 10314
imp 6703 10315
imp 1225 10316
imp 1928 6749
imp 302 10318
all 10319
* 742 5
s 8273
= 10321 10322
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 436 10329
imp 6830 10330
imp 10320 10331
imp 1656 10332
all 10333
= 59 747
imp 10335 89
all 10336
imp 10337 89
imp 421 10338
imp 302 10339
all 10340
* 775 5
* 5967 1
s 10343
= 10342 10344
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 436 10351
imp 432 10352
imp 10341 10353
imp 1692 10354
all 10355
all 10356
spec 457 112 1275
spec 10357 17 10358
spec 10334 17 10359
spec 10317 5 10360
mp 417 10361 1275
mp 428 10362 1275
spec 92 17 1275
mp 10305 10363 10364
mp 797 10365 1275
= 7 620
imp 10367 89
all 10368
imp 10369 89
* 8378 17
s 10371
= 8410 10372
imp 10373 89
all 10374
imp 10375 89
imp 10370 10376
all 10377
imp 10378 89
all 10379
imp 10380 89
= 7 846
imp 10382 89
all 10383
imp 10384 89
* 6974 1
* 7005 17
s 10387
= 10386 10388
imp 10389 89
all 10390
imp 10391 89
imp 10385 10392
all 10393
imp 10394 89
all 10395
imp 10396 89
* 127 10372
+ 10398 17
* 8378 10399
s 10400
= 8410 10401
imp 10402 89
all 10403
imp 10404 89
imp 10370 10405
all 10406
* 17 8237
+ 10408 1
spec 10395 10409 1275
* 775 1
= 10411 5
imp 10412 89
all 10413
imp 10414 89
s 8487
* 8090 10416
* 112 10416
+ 10418 5
* 6705 10419
s 10420
= 1 10401
* 8378 1
s 10423
* 127 10424
+ 10425 1
* 8378 10426
s 10427
* 8380 10424
= 10428 10429
* 7005 1
s 10431
* 5 10432
+ 10433 1
* 7005 10434
s 10435
* 7005 5
s 10437
* 10438 10432
= 10436 10439
all 10440
spec 468 6705 1275
spec 10441 112 10442
spec 10430 5 10443
refl 10421
law 10445
subst 10422 10421 10417 10444 10446
imp 1935 89
* 8380 10372
= 8410 10449
imp 10450 89
all 10451
imp 10452 89
* 7005 252
s 10454
= 10411 10455
imp 10456 89
all 10457
imp 10458 89
* 10455 5
= 10411 10460
imp 10461 89
all 10462
imp 10463 89
imp 10459 10464
= 8330 17
imp 10466 89
all 10467
imp 10468 89
= 8330 69
imp 10470 89
all 10471
imp 10472 89
imp 10469 10473
all 10474
* 193 569
s 10476
spec 322 10477 1275
spec 10475 8090 10478
spec 10465 10416 10479
= 7 252
imp 10481 89
all 10482
imp 10483 89
= 10386 10455
imp 10485 89
all 10486
imp 10487 89
imp 8407 10488
spec 10489 1 1275
spec 209 127 7977
spec 325 1 1275
spec 324 127 10492
mp 10370 10493 1275
mp 6114 10491 10494
mp 10448 10495 1275
mp 10484 10490 10496
mp 8414 10480 10497
mp 10453 1275 10498
intro 10499
* 7005 112
s 10501
* 10455 10502
= 10386 10503
imp 10504 89
all 10505
imp 10506 89
subst 1805 1 127 1275 2127
* 846 747
s 10509
* 10510 1
= 10511 5
imp 10512 89
all 10513
imp 10514 89
* 10416 8090
= 1 10449
* 8380 1
* 1 8380
= 10518 10519
spec 66 8090 1275
spec 10520 10416 10521
refl 10417
law 10523
subst 10517 10417 10516 10522 10524
* 5937 1
= 10526 10372
imp 10527 89
all 10528
imp 10529 89
= 10511 10502
imp 10531 89
all 10532
imp 10533 89
* 10502 5
= 10511 10535
imp 10536 89
all 10537
imp 10538 89
imp 10534 10539
* 1242 780
s 10541
* 10542 1
= 10543 17
imp 10544 89
all 10545
imp 10546 89
= 10543 69
imp 10548 89
all 10549
imp 10550 89
imp 10547 10551
all 10552
spec 322 5908 1275
spec 10553 10416 10554
spec 10540 8090 10555
* 5908 17
= 10557 10416
spec 10528 17 1275
mp 10558 10559 1275
intro 10560
mp 10530 10556 10561
subst 10515 10516 10417 10525 10562
subst 10507 127 1 10508 10563
mp 10453 1275 10564
intro 10565
mp 10448 10500 10566
intro 10567
dne 10568
subst 10415 10417 10421 10447 10569
intro 10570
gen 10571
mp 10407 10410 10572
intro 10573
mp 10397 1275 10574
intro 10575
gen 10576
mp 10298 1275 10577
intro 10578
dne 10579
mp 10381 1275 10580
intro 10581
gen 10582
mp 10301 10366 10583
intro 10584
dne 10585
mp 10294 1275 10586
intro 10587
gen 10588
mp 10213 10279 10589
intro 10590
dne 10591
intro 10592
intro 10593
gen 10594
mp 10228 10275 10595
mp 10216 10220 10596
intro 10597
intro 10598
gen 10599
gen 10600
mp 500 10209 10601
intro 10602
s 148
* 17 10604
+ 10605 5
* 112 10606
s 10607
= 10608 1
* 17 17
* 5 10610
* 1 10611
+ 4858 9304
+ 10612 10613
+ 51 10614
s 406
* 10616 10604
= 1 10617
= 10617 1
+ 51 9304
+ 51 4858
* 10620 10621
+ 51 9282
+ 51 9280
* 10623 10624
= 10625 1
+ 10612 9304
+ 10621 10627
* 5 9285
+ 10629 9282
+ 10624 10630
= 10631 1
+ 4858 10627
+ 51 10633
+ 9280 10630
+ 51 10635
= 10636 289
+ 10629 1
+ 9280 10638
+ 9280 1
+ 10629 10640
= 10639 10641
+ 5027 8
+ 5027 1
+ 5 10644
= 10643 10645
all 10646
spec 34 4858 1275
spec 10647 10612 10648
spec 10642 9304 10649
refl 10634
law 10651
subst 10637 10633 10614 10650 10652
+ 10624 1
+ 51 10640
= 10654 10655
+ 8825 1
= 10657 10115
all 10658
spec 23 51 1275
spec 10659 4858 10660
spec 10656 10627 10661
subst 10632 10634 10615 10653 10662
* 51 10621
* 9304 10621
+ 10664 10665
* 51 10624
* 9282 10624
+ 10667 10668
= 10669 1
+ 10621 10665
+ 10624 10668
= 10672 10654
= 10668 1
+ 9304 10612
+ 9282 1
+ 1 9282
= 10676 10677
spec 15 9304 1275
spec 10678 10612 10679
* 9304 4858
+ 9589 10681
* 9282 51
* 9282 9280
+ 10683 10684
= 10685 1
+ 9304 10681
+ 9282 10684
= 10688 10676
= 10684 1
* 1 10610
* 5 10691
* 5 9284
* 17 10693
= 10694 1
* 64 10610
spec 9598 10610 9599
* 59 10610
* 69 9284
* 1 9284
= 10699 10700
= 70 4858
spec 66 5 1275
spec 10702 1 10703
refl 10698
law 10705
subst 10701 59 64 10704 10706
= 1 10699
* 148 1
* 112 59
= 10709 10710
all 10711
spec 86 5 1275
spec 10712 1 10713
spec 84 10610 10714
subst 10708 10698 10692 10715 10706
subst 10695 10698 10696 10707 10716
subst 10695 10696 10612 10697 10717
* 17 4858
* 5 10719
* 112 9280
* 17 10721
= 10722 70
= 10721 1
* 4858 17
* 9280 1
* 5 311
= 10726 10727
spec 85 17 3151
spec 10728 17 10729
* 70 17
* 148 112
= 10732 1015
= 311 1015
spec 66 17 1275
spec 10734 1 10735
refl 10731
law 10737
subst 10733 70 4858 10736 10738
= 1 10732
spec 9528 1 9529
spec 10711 17 10741
subst 10740 10731 10719 10742 10738
subst 10724 10731 10725 10739 10743
subst 10724 10725 10691 10730 10744
refl 10720
law 10746
subst 10723 10719 10691 10745 10747
* 17 311
= 9616 10749
spec 10712 17 10713
spec 10750 4858 10751
subst 10690 10720 10692 10748 10752
subst 10690 10692 10612 10718 10753
refl 10687
law 10755
subst 10689 10681 10612 10754 10756
+ 1 10684
= 10685 10758
spec 53 9304 1275
refl 10682
law 10761
subst 10759 9589 9304 10760 10762
subst 10686 10687 10675 10757 10763
* 9282 289
+ 10683 9616
= 10765 10766
* 9306 8
* 9306 5
+ 10769 9525
= 10768 10770
all 10771
spec 74 9304 1275
spec 10772 51 10773
spec 10767 4858 10774
subst 10674 10682 10675 10764 10775
subst 10674 10675 10627 10680 10776
refl 10671
law 10778
subst 10673 10665 10627 10777 10779
+ 1 10668
= 10669 10781
= 10667 1
* 51 51
* 51 4858
+ 10784 10785
* 51 9280
+ 10784 10787
= 10788 1
+ 51 10785
+ 51 10787
= 10791 289
spec 56 4858 1275
refl 10790
law 10794
subst 10792 10785 4858 10793 10795
+ 1 10787
= 10788 10797
spec 56 51 1275
refl 10786
law 10800
subst 10798 10784 51 10799 10801
subst 10789 10790 10621 10796 10802
* 51 289
+ 10784 55
= 10804 10805
spec 10084 51 10085
spec 10806 4858 10807
subst 10783 10786 10621 10803 10808
refl 10666
law 10810
subst 10782 10664 10621 10809 10811
subst 10670 10671 10628 10780 10812
* 10623 1
+ 55 9616
= 10814 10815
spec 8829 9304 8830
spec 10816 10621 10817
subst 10626 10666 10628 10813 10818
subst 10626 10628 10615 10663 10819
* 10620 459
* 10623 10604
= 10822 10814
= 10604 1
+ 4858 51
+ 1 9280
= 10640 10826
spec 15 4858 1275
spec 10827 51 10828
s 4858
+ 9280 51
= 1 10831
= 10831 1
+ 4858 0
s 10834
+ 9280 0
s 10836
= 10837 193
add0 4858
law 10839
refl 10835
law 10841
subst 10838 10834 4858 10840 10842
addS 4858 0
law 10844
subst 10833 10835 10830 10843 10845
refl 10825
law 10847
subst 10832 10825 10830 10846 10848
= 10604 193
refl 459
law 10851
subst 10850 70 4858 10736 10852
subst 10824 10830 10825 10849 10853
subst 10824 10825 10621 10829 10854
refl 10821
law 10856
subst 10823 459 10621 10855 10857
* 1 10604
= 10617 10859
= 10616 1
+ 9304 51
spec 10678 51 10679
s 9304
+ 9282 51
= 1 10865
= 10865 1
+ 9304 0
s 10868
+ 9282 0
s 10870
= 10871 193
add0 9304
law 10873
refl 10869
law 10875
subst 10872 10868 9304 10874 10876
addS 9304 0
law 10878
subst 10867 10869 10864 10877 10879
refl 10862
law 10881
subst 10866 10862 10864 10880 10882
= 10616 193
spec 10734 5 10735
refl 464
law 10886
subst 10884 69 9304 10885 10887
subst 10861 10864 10862 10883 10888
subst 10861 10862 10620 10863 10889
refl 465
law 10891
subst 10860 464 10620 10890 10892
subst 10619 10821 10622 10858 10893
subst 10619 10622 10615 10820 10894
subst 10618 465 10615 10895 10892
+ 10614 51
+ 9280 9282
+ 10629 10898
+ 10899 51
= 10900 1
+ 51 10613
+ 10612 10902
+ 10629 289
+ 51 10638
= 10904 10905
* 17 9309
+ 10907 8
+ 10907 1
+ 5 10909
= 10908 10910
all 10911
spec 34 10612 1275
spec 10912 51 10913
spec 10906 10613 10914
+ 10613 51
+ 10612 10916
+ 10898 51
+ 10629 10918
= 10919 10638
= 10918 1
+ 4858 10620
+ 9280 289
= 10923 10655
spec 10647 51 10648
spec 10924 9304 10925
+ 4858 10862
+ 9280 10865
= 10928 10640
refl 10927
law 10930
subst 10929 10862 10620 10863 10931
+ 10898 1
+ 9280 10676
= 10933 10934
+ 5027 5
+ 10936 1
= 10937 10643
all 10938
spec 23 4858 1275
spec 10939 9304 10940
spec 10935 51 10941
subst 10921 10927 10922 10932 10942
subst 10921 10922 10902 10926 10943
refl 10917
law 10945
subst 10920 10916 10902 10944 10946
+ 10899 1
+ 10629 10933
= 10948 10949
+ 10907 5
+ 10951 1
= 10952 10908
all 10953
spec 23 10612 1275
spec 10954 10613 10955
spec 10950 51 10956
subst 10901 10917 10903 10947 10957
subst 10901 10903 10615 10915 10958
s 10614
= 1 10900
+ 10614 0
s 10962
+ 10899 0
s 10964
= 10965 193
add0 10614
law 10967
refl 10963
law 10969
subst 10966 10962 10614 10968 10970
addS 10614 0
law 10972
subst 10901 10963 10960 10971 10973
refl 10897
law 10975
subst 10961 10897 10960 10974 10976
= 10608 193
= 10607 1
* 1 9304
+ 10980 5
+ 1 10981
* 17 10982
* 5 9282
+ 10984 17
+ 5 10985
* 112 10986
= 10987 1
* 17 10981
+ 70 10989
* 112 10985
+ 148 10991
= 10992 1
+ 4858 10989
+ 9280 10991
= 10995 10640
= 10991 1
* 17 10980
+ 10998 69
* 112 10984
+ 11000 406
= 11001 1
+ 10612 69
+ 10629 406
= 11004 10638
refl 11003
law 11006
subst 11005 69 9304 10885 11007
+ 1 406
= 11001 11009
= 11000 1
* 17 9304
* 1 11012
* 5 9978
= 11014 59
= 9978 1
* 9304 17
spec 10750 17 10751
* 69 17
= 9984 1015
refl 11019
law 11021
subst 11020 69 9304 10885 11022
= 1 9984
* 406 1
* 112 70
= 11025 11026
spec 9528 5 9529
spec 11027 17 11028
subst 11024 11019 11012 11029 11022
subst 11016 11019 11017 11023 11030
subst 11016 11017 10611 11018 11031
refl 11013
law 11033
subst 11015 11012 10611 11032 11034
* 4858 9304
spec 10728 9304 10729
* 70 9304
* 148 9282
= 11039 9283
refl 11038
law 11041
subst 11040 70 4858 10736 11042
= 1 11039
spec 10711 9304 10741
subst 11044 11038 10998 11045 11042
subst 11011 11038 11036 11043 11046
subst 11011 11036 11013 11037 11047
subst 11011 11013 10612 11035 11048
refl 10999
law 11050
subst 11010 10998 10612 11049 11051
subst 11002 11003 10627 11008 11052
+ 10984 1
* 112 11054
+ 11000 311
= 11055 11056
spec 9498 10980 9499
spec 11057 5 11058
subst 10997 10999 10627 11053 11059
refl 10994
law 11061
subst 10996 10989 10627 11060 11062
+ 1 10991
= 10992 11064
refl 10990
law 11066
subst 11065 70 4858 10736 11067
subst 10993 10994 10633 11063 11068
spec 9498 1 9499
spec 8677 10981 11070
subst 10988 10990 10633 11069 11071
subst 10988 10633 10614 10650 11072
= 10607 311
= 10606 1
+ 10981 1
+ 10985 5
= 11077 1
+ 10980 13
+ 10984 8
+ 5 11054
= 11080 11081
* 17 9306
+ 11083 8
+ 11083 1
+ 5 11085
= 11084 11086
all 11087
spec 34 10980 1275
spec 11088 1 11089
spec 11082 5 11090
+ 10980 8
+ 10984 18
= 11093 11054
refl 11092
law 11095
subst 11094 8 13 8867 11096
+ 10985 1
+ 10984 25
= 11098 11099
+ 11083 5
+ 11101 1
= 11102 11084
all 11103
spec 23 10980 1275
spec 11104 5 11105
spec 11100 1 11106
subst 11078 11092 11079 11097 11107
subst 11078 11079 10982 11091 11108
= 10606 13
= 10605 1
* 5 10621
* 17 10624
= 11113 1
+ 5 10980
spec 8000 10980 8001
* 5 4858
+ 8661 11117
* 17 9280
+ 8664 11119
= 11120 1
+ 5 11117
+ 17 11119
= 11123 25
= 11119 1
* 64 17
spec 9598 17 9599
* 59 17
* 69 112
= 11129 1015
refl 11128
law 11131
subst 11130 59 64 10704 11132
= 1 11129
spec 84 17 10714
subst 11134 11128 11117 11135 11132
subst 11125 11128 11126 11133 11136
subst 11125 11126 10980 11127 11137
refl 11122
law 11139
subst 11124 11117 10980 11138 11140
+ 1 11119
= 11120 11142
refl 11118
law 11144
subst 11143 8661 5 2950 11145
subst 11121 11122 11115 11141 11146
spec 8693 4858 8694
subst 11114 11118 11115 11147 11148
subst 11114 11115 10981 11116 11149
= 10605 70
refl 460
law 11152
subst 11151 459 10621 10855 11153
subst 11111 11112 10981 11150 11154
refl 461
law 11156
subst 11110 460 10981 11155 11157
subst 11075 11076 10982 11109 11158
refl 462
law 11160
subst 11074 461 10982 11159 11161
subst 10979 10983 10614 11073 11162
refl 463
law 11164
subst 10978 462 10614 11163 11165
subst 10609 10960 10897 10977 11166
subst 10609 10897 10615 10959 11167
subst 10609 10615 465 10896 11168
gen 11169
gen 11170
gen 11171
mp 469 10603 11172
intro 11173
* 5277 5
* 5908 1
s 11176
= 11175 11177
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
all 11182
imp 11183 89
= 58 252
imp 11185 89
all 11186
spec 6702 193 1275
spec 293 1 1275
mp 293 11188 11189
= 113 127
imp 11191 89
all 11192
imp 11193 89
imp 692 186
imp 6553 11195
spec 10261 17 10262
spec 11196 112 11197
+ 193 5
= 11199 17
spec 478 5 1275
+ 6 17
= 11202 1
+ 51 13
+ 168 5
= 1 11205
= 11205 1
+ 3220 5
= 11208 1
+ 51 18
= 11210 289
refl 10115
law 11212
subst 11211 8 13 8867 11213
+ 3220 1
+ 51 25
= 11215 11216
spec 10659 5 10660
spec 11217 1 11218
subst 11209 10115 11204 11214 11219
= 11205 13
= 168 1
+ 5 51
spec 8000 51 8001
= 1 3248
= 3248 1
+ 5 0
s 11227
= 3256 193
add0 5
law 11230
refl 11228
law 11232
subst 11229 11227 5 11231 11233
addS 5 0
law 11235
subst 11226 11228 6 11234 11236
refl 11223
law 11238
subst 11225 11223 6 11237 11239
subst 11222 11223 8825 11224 11240
refl 7
law 11242
subst 11221 6 8825 11241 11243
subst 11207 10657 11204 11220 11244
subst 11206 7 11204 11245 11243
+ 289 5
spec 10659 1 10660
spec 10658 5 11248
= 11202 42
= 6 1
+ 1 51
spec 15 1 1275
spec 14 51 11253
= 1 11223
= 11223 1
+ 1 0
s 11257
= 11228 193
add0 1
law 11260
refl 11258
law 11262
subst 11259 11257 1 11261 11263
addS 1 0
law 11265
subst 11256 11258 193 11264 11266
refl 11252
law 11268
subst 11255 11252 193 11267 11269
subst 11251 11252 289 11254 11270
refl 11199
law 11272
subst 11250 193 289 11271 11273
subst 11203 11247 11204 11249 11274
subst 11203 11204 7 11246 11275
subst 11203 7 17 1275 11276
mp 11200 11201 11277
intro 11278
mp 480 11198 11279
mp 11194 11280 1275
mp 8022 11190 11281
* 6852 5
s 10526
= 11283 11284
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
all 11289
imp 11290 89
* 5277 1
* 5276 5276
* 5276 11293
s 11294
= 11292 11295
imp 11296 89
all 11297
= 289 5276
imp 11299 89
all 11300
imp 11301 89
spec 404 437 1275
= 289 625
imp 11304 89
all 11305
imp 11306 89
imp 302 11307
imp 8184 11308
spec 309 168 1275
spec 11309 252 11310
mp 8180 11311 8215
mp 1656 11312 1275
mp 11302 11303 11313
* 620 747
s 11315
* 11316 5
s 10511
= 11317 11318
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
* 618 17
* 618 6851
* 11326 11327
+ 11328 5
* 6852 11329
= 11330 11284
imp 11331 89
all 11332
imp 11333 89
* 356 5276
* 1894 11335
+ 11336 1
spec 11323 11337 1275
* 5277 11337
* 5908 11336
s 11340
= 11339 11341
spec 11332 11336 1275
= 11330 1
* 5277 11336
+ 11345 11292
* 6852 11328
+ 11347 11283
= 11348 1
+ 11345 11295
* 6851 6851
* 6851 11351
s 11352
+ 11347 11353
= 11354 1
* 570 11336
s 11356
+ 11345 11357
* 5846 11328
s 11359
+ 11347 11360
= 11361 1
+ 5277 570
* 11363 11336
s 11364
+ 6852 5846
* 11366 11328
s 11367
* 1 11328
s 11369
= 11368 11370
= 1 5937
= 5937 1
+ 356 168
* 11374 569
s 11375
+ 618 356
* 11377 576
s 11378
= 11379 1
+ 5276 570
s 11381
= 1 11366
+ 6852 1
+ 6851 1
s 11385
= 11384 11386
spec 11 5276 1275
spec 11387 570 11388
refl 11363
law 11390
subst 11383 11363 11382 11389 11391
= 11379 193
* 11377 1
+ 628 361
= 11394 11395
+ 620 5
* 11397 1
+ 7453 59
= 11398 11399
all 11400
spec 80 356 1275
spec 11401 168 11402
spec 11396 569 11403
refl 11376
law 11405
subst 11393 11375 11381 11404 11406
subst 11380 11382 11363 11392 11407
s 3043
= 5937 11409
+ 356 17
s 11411
= 1 11377
addS 356 17
law 11414
refl 11374
law 11416
subst 11413 11374 11412 11415 11417
= 620 193
+ 618 112
= 1 11420
refl 11411
law 11422
subst 11421 11411 127 1275 11423
refl 618
law 11425
subst 11419 127 11411 11424 11426
subst 8836 11412 11374 11418 11427
refl 5908
law 11429
subst 11410 618 11374 11428 11430
subst 11373 11376 11363 11408 11431
subst 11372 5908 11363 11432 11430
refl 11365
law 11434
subst 11371 11363 5908 11433 11435
+ 11345 11356
s 11437
+ 11347 11359
s 11439
= 11440 193
= 1 11367
* 11366 1
* 6852 1
* 5846 1
+ 11444 11445
= 11443 11446
+ 11316 5
* 11448 1
* 11316 1
+ 11450 59
= 11449 11451
all 11452
spec 80 5277 1275
spec 11453 570 11454
spec 11447 11336 11455
refl 11364
law 11457
subst 11442 11364 11437 11456 11458
refl 11438
law 11460
subst 11441 11437 11364 11459 11461
addS 11345 11356
law 11463
subst 11362 11438 11365 11462 11464
subst 11362 11365 11341 11436 11465
+ 11347 193
= 11354 11467
= 1 11359
= 11359 1
* 168 1894
* 569 11335
* 11471 11472
* 576 11327
* 1 11474
= 11475 11352
* 356 11326
= 1 11477
= 11477 1
* 168 5
* 356 11480
* 356 17
* 618 11482
= 11483 628
refl 11481
law 11485
subst 11484 11480 569 1275 11486
+ 10984 9280
+ 9304 11488
+ 5 11489
= 1 11483
= 11483 1
+ 5 9304
* 3222 11493
* 3278 9287
= 11495 1
+ 11493 11488
+ 9287 1
+ 17 10676
= 11498 11499
spec 8568 9304 8569
spec 11500 11488 11501
* 51 11493
* 112 11493
+ 11503 11504
* 51 9287
* 127 9287
+ 11506 11507
= 11508 1
+ 11493 11504
+ 9287 11507
= 11511 11498
= 11507 1
+ 9280 10984
+ 1 5027
= 10644 11515
spec 15 9280 1275
spec 11516 10984 11517
* 112 9304
+ 148 11519
* 127 9282
+ 146 11521
= 11522 1
+ 9280 11519
+ 5027 11521
= 11525 10644
= 11521 1
* 5 406
* 17 2857
= 11529 70
refl 11528
law 11531
subst 11530 406 9282 9685 11532
* 9280 17
* 5027 1
* 17 2331
= 11535 11536
spec 10712 112 10713
spec 11537 17 11538
* 148 17
* 146 112
= 11541 1015
refl 11540
law 11543
subst 11542 148 9280 10013 11544
= 1 11541
* 146 1
* 127 70
= 11547 11548
spec 3169 5 3170
spec 11549 17 11550
subst 11546 11540 11519 11551 11544
subst 11527 11540 11534 11545 11552
subst 11527 11534 11528 11539 11553
subst 11527 11528 10984 11533 11554
refl 11524
law 11556
subst 11526 11519 10984 11555 11557
+ 1 11521
= 11522 11559
refl 11520
law 11561
subst 11560 148 9280 10013 11562
subst 11523 11524 11514 11558 11563
* 127 25
+ 146 2331
= 11565 11566
* 252 8
+ 3165 2336
= 11568 11569
all 11570
spec 74 112 1275
spec 11571 5 11572
spec 11567 9304 11573
subst 11513 11520 11514 11564 11574
subst 11513 11514 11488 11518 11575
refl 11510
law 11577
subst 11512 11504 11488 11576 11578
+ 1 11507
= 11508 11580
= 11506 1
* 51 9304
+ 218 11583
+ 4331 10059
= 11585 1
+ 5 11583
+ 17 10059
= 11588 25
spec 56 9304 1275
refl 11587
law 11591
subst 11589 11583 9304 11590 11592
+ 1 10059
= 11585 11594
refl 11584
law 11596
subst 11595 218 5 10073 11597
subst 11586 11587 11493 11593 11598
spec 10080 9304 10086
subst 11582 11584 11493 11599 11600
refl 11505
law 11602
subst 11581 11503 11493 11601 11603
subst 11509 11510 11497 11579 11604
spec 10180 11493 10181
subst 11496 11505 11497 11605 11606
subst 11496 11497 11490 11502 11607
* 3222 11480
* 3278 11482
= 11610 10178
= 11482 1
* 3220 5
* 3222 17
= 11614 1
+ 218 69
+ 4331 406
= 11617 1
+ 5 69
+ 17 406
= 11620 25
refl 11619
law 11622
subst 11621 69 9304 10885 11623
= 11617 11009
refl 11616
law 11626
subst 11625 218 5 10073 11627
subst 11618 11619 11493 11624 11628
= 10160 10163
spec 8829 17 8830
spec 11630 5 11631
subst 11615 11616 11493 11629 11632
= 11482 4858
refl 11480
law 11635
subst 11634 168 3220 3268 11636
subst 11612 11613 11493 11633 11637
refl 11609
law 11639
subst 11611 11480 11493 11638 11640
* 1 11482
= 11483 11642
subst 11643 356 3222 9659 11486
subst 11492 11609 11494 11641 11644
subst 11492 11494 11490 11608 11645
subst 11491 11481 11490 11646 11486
+ 5 9280
* 3220 11648
+ 17 5027
* 3222 11650
= 11651 1
+ 9304 10984
+ 11648 11653
+ 9282 11083
+ 11650 11655
= 11656 1
+ 9280 11653
+ 5 11658
+ 5027 11655
+ 17 11660
= 11661 25
= 11660 1
+ 9304 11514
+ 5027 11083
+ 9282 11665
= 11666 10676
refl 11664
law 11668
subst 11667 11514 11488 11518 11669
+ 5027 10676
+ 9282 10644
= 11671 11672
+ 854 8
+ 854 1
+ 5 11675
= 11674 11676
all 11677
spec 34 9280 1275
spec 11678 9304 11679
spec 11673 10984 11680
subst 11663 11664 11489 11670 11681
refl 11659
law 11683
subst 11662 11658 11489 11682 11684
+ 11650 1
+ 17 10644
= 11686 11687
spec 8568 9280 8569
spec 11688 11653 11689
subst 11657 11659 11490 11685 11690
* 51 11648
* 17 11648
+ 11692 11693
* 51 11650
* 112 11650
+ 11695 11696
= 11697 1
+ 11648 11693
+ 11650 11696
= 11700 11686
= 11696 1
+ 69 11119
* 112 5027
+ 406 11704
= 11705 1
+ 9304 11119
+ 9282 11704
= 11708 10676
= 11704 1
* 9304 112
spec 10750 112 10751
* 406 127
= 11713 2220
refl 11129
law 11715
subst 11714 69 9304 10885 11716
= 1 11713
spec 11027 112 11028
subst 11718 11129 11119 11719 11716
subst 11710 11129 11711 11717 11720
subst 11710 11711 10984 11712 11721
refl 11707
law 11723
subst 11709 11119 10984 11722 11724
+ 1 11704
= 11705 11726
refl 11703
law 11728
subst 11727 69 9304 10885 11729
subst 11706 11707 11653 11725 11730
* 112 25
+ 406 311
= 11732 11733
spec 9498 5 9499
spec 11734 9280 11735
subst 11702 11703 11653 11731 11736
refl 11699
law 11738
subst 11701 11693 11653 11737 11739
+ 1 11696
= 11697 11741
= 11695 1
+ 218 10787
* 51 5027
+ 4331 11745
= 11746 1
+ 5 10787
+ 17 11745
= 11749 25
spec 56 9280 1275
refl 11748
law 11752
subst 11750 10787 9280 11751 11753
+ 1 11745
= 11746 11755
refl 11744
law 11757
subst 11756 218 5 10073 11758
subst 11747 11748 11648 11754 11759
spec 10080 9280 10086
subst 11743 11744 11648 11760 11761
refl 11694
law 11763
subst 11742 11692 11648 11762 11764
subst 11698 11699 11654 11740 11765
spec 11630 11648 11631
subst 11652 11694 11654 11766 11767
subst 11652 11654 11490 11691 11768
* 3220 1894
* 3222 11326
= 11771 10160
= 11326 1
* 3222 5
* 3278 17
= 11775 1
+ 218 148
+ 4331 146
= 11778 1
+ 5 148
+ 17 146
= 11781 25
refl 11780
law 11783
subst 11782 148 9280 10013 11784
+ 1 146
= 11778 11786
refl 11777
law 11788
subst 11787 218 5 10073 11789
subst 11779 11780 11648 11785 11790
spec 10180 5 10181
subst 11776 11777 11648 11791 11792
= 11326 4858
refl 1894
law 11795
subst 11794 356 3222 9659 11796
subst 11773 11774 11648 11793 11797
refl 11770
law 11799
subst 11772 1894 11648 11798 11800
* 1 11326
= 11477 11802
refl 11471
law 11804
subst 11803 168 3220 3268 11805
subst 11479 11770 11649 11801 11806
subst 11479 11649 11490 11769 11807
subst 11479 11490 11481 11647 11808
subst 11479 11481 5276 11487 11809
subst 11478 11471 5276 11810 11805
* 6851 1
= 11812 11352
= 1 11474
= 11474 1
* 569 356
* 11816 5276
* 576 618
* 11818 6851
* 1 6851
= 11819 11820
* 576 1
= 11822 3043
spec 66 569 1275
spec 11823 356 11824
refl 11817
law 11826
subst 11821 11816 5276 11825 11827
= 1 11819
* 11818 1
* 576 628
= 11830 11831
* 747 5
* 11833 1
* 747 59
= 11834 11835
all 11836
spec 86 569 1275
spec 11837 356 11838
spec 11832 5276 11839
subst 11829 11817 11472 11840 11827
subst 11815 11817 11293 11828 11841
refl 11472
law 11843
subst 11814 11472 11293 11842 11844
refl 11294
law 11846
subst 11813 11293 11472 11845 11847
subst 11476 5276 11471 11811 11848
* 11326 1
* 5846 11850
* 11477 11822
= 11851 11852
* 5892 59
* 747 1
* 625 11855
= 11854 11856
all 11857
* 4245 59
* 988 70
= 11859 11860
all 11861
all 11862
spec 412 168 1275
spec 11863 569 11864
spec 11858 1894 11865
spec 11853 11335 11866
subst 11470 11473 11294 11849 11867
refl 11356
law 11869
subst 11469 11356 11294 11868 11870
refl 11350
law 11872
subst 11468 11294 11356 11871 11873
subst 11355 11358 11341 11466 11874
+ 11347 1
= 11348 11876
refl 11346
law 11878
subst 11877 11292 11295 1275 11879
subst 11349 11350 11341 11875 11880
+ 11328 1
* 6852 11882
+ 11347 11444
= 11883 11884
* 11316 8
+ 11317 11450
= 11886 11887
all 11888
spec 74 5277 1275
spec 11889 11336 11890
spec 11885 1 11891
subst 11344 11346 11341 11881 11892
mp 11342 11343 11893
intro 11894
mp 11334 11338 11895
intro 11896
mp 11325 1275 11897
intro 11898
gen 11899
mp 11298 11314 11900
intro 11901
dne 11902
mp 11291 1275 11903
intro 11904
gen 11905
mp 11187 11282 11906
intro 11907
dne 11908
mp 11184 1275 11909
intro 11910
gen 11911
mp 435 1275 11912
intro 11913
dne 11914
intro 11915
intro 11916
intro 11917
intro 11918
gen 11919
gen 11920
gen 11921
gen 11922
mp 458 11174 11923
intro 11924
* 2857 69
= 11926 1
* 112 83
* 112 69
* 127 11929
= 11930 1
* 112 9597
* 146 148
= 1 11933
spec 11549 70 11550
refl 408
law 11936
subst 11934 408 11932 11935 11937
= 11930 2331
= 11929 1
* 17 148
= 1 11941
= 11941 1
= 11941 70
refl 9597
law 11945
subst 11944 70 4858 10736 11946
subst 11943 11117 10980 11138 11947
subst 11942 9597 10980 11948 11946
* 17 64
= 11519 1
* 1 69
= 11528 59
refl 11952
law 11954
subst 11953 69 9304 10885 11955
* 4858 5
spec 10728 5 10729
* 70 5
= 11540 4858
refl 11959
law 11961
subst 11960 70 4858 10736 11962
= 1 11540
spec 10711 5 10741
subst 11964 11959 11950 11965 11962
subst 11951 11959 11957 11963 11966
subst 11951 11957 11952 11958 11967
subst 11951 11952 10980 11956 11968
= 11929 311
refl 83
law 11971
subst 11970 59 64 10704 11972
subst 11940 11950 10980 11969 11973
subst 11940 10980 9597 11949 11974
refl 11928
law 11976
subst 11939 83 9597 11975 11977
subst 11931 11932 408 11938 11978
spec 9993 59 9994
subst 11927 11928 408 11979 11980
gen 11981
gen 11982
gen 11983
gen 11984
mp 413 11925 11985
intro 11986
spec 395 1 1275
mp 302 11988 1275
* 168 1
* 17 10610
s 11991
= 11990 11992
imp 11993 89
all 11994
imp 11995 89
s 59
* 6 11997
= 11998 399
spec 11994 11997 1275
s 64
* 193 12001
* 1 1
* 1 12003
s 12004
= 12002 12005
subst 2271 5 193 1275 2279
* 6 5
s 12008
* 5523 12009
= 12010 1
+ 12003 12004
+ 12003 12012
+ 12003 12013
+ 1 12014
+ 1 12015
+ 1 12016
+ 51 12017
+ 51 12018
* 193 193
* 193 12020
s 12021
* 6 6
* 6 12023
s 12024
= 1 12025
= 12025 1
+ 12018 51
+ 397 398
+ 397 12029
+ 397 12030
+ 5 12031
+ 5 12032
+ 5 12033
+ 51 12034
+ 12035 51
= 12036 1
+ 12017 51
+ 51 12038
+ 12034 51
+ 51 12040
= 12041 289
= 12040 1
+ 51 12016
+ 1 12044
spec 10116 12016 10118
+ 12016 51
+ 1 12047
+ 12033 51
+ 5 12049
= 12050 8
= 12049 1
+ 51 12015
+ 1 12053
spec 10116 12015 10118
+ 12015 51
+ 1 12056
+ 12032 51
+ 5 12058
= 12059 8
= 12058 1
+ 51 12014
+ 1 12062
spec 10116 12014 10118
+ 12014 51
+ 1 12065
+ 12031 51
+ 5 12067
= 12068 8
= 12067 1
+ 51 12013
+ 12003 12071
+ 397 289
+ 397 1
+ 51 12074
= 12073 12075
+ 10610 8
+ 10610 1
+ 5 12078
= 12077 12079
all 12080
spec 34 12003 1275
spec 12081 51 12082
spec 12076 12013 12083
+ 12013 51
+ 12003 12085
+ 12030 51
+ 397 12087
= 12088 12074
= 12087 1
+ 51 12012
+ 12003 12091
spec 12076 12012 12083
+ 12012 51
+ 12003 12094
+ 12029 51
+ 397 12096
= 12097 12074
= 12096 1
+ 51 12004
+ 12003 12100
spec 12076 12004 12083
+ 12004 51
+ 12003 12103
+ 398 51
+ 397 12105
= 12106 12074
+ 398 1
+ 1 398
= 12108 12109
spec 15 12004 1275
spec 12110 51 12111
refl 12104
law 12113
subst 12107 12103 12100 12112 12114
+ 12029 1
+ 397 12108
= 12116 12117
+ 10610 5
+ 12119 1
= 12120 12077
all 12121
spec 23 12003 1275
spec 12122 12004 12123
spec 12118 51 12124
subst 12099 12104 12101 12115 12125
subst 12099 12101 12091 12102 12126
refl 12095
law 12128
subst 12098 12094 12091 12127 12129
+ 12030 1
+ 397 12116
= 12131 12132
spec 12122 12012 12123
spec 12133 51 12134
subst 12090 12095 12092 12130 12135
subst 12090 12092 12071 12093 12136
refl 12086
law 12138
subst 12089 12085 12071 12137 12139
+ 12031 1
+ 397 12131
= 12141 12142
spec 12122 12013 12123
spec 12143 51 12144
subst 12070 12086 12072 12140 12145
subst 12070 12072 12062 12084 12146
refl 12066
law 12148
subst 12069 12065 12062 12147 12149
+ 12032 1
+ 5 12141
= 12151 12152
spec 22 12014 8610
spec 12153 51 12154
subst 12061 12066 12063 12150 12155
subst 12061 12063 12053 12064 12156
refl 12057
law 12158
subst 12060 12056 12053 12157 12159
+ 12033 1
+ 5 12151
= 12161 12162
spec 22 12015 8610
spec 12163 51 12164
subst 12052 12057 12054 12160 12165
subst 12052 12054 12044 12055 12166
refl 12048
law 12168
subst 12051 12047 12044 12167 12169
+ 12034 1
+ 5 12161
= 12171 12172
spec 22 12016 8610
spec 12173 51 12174
subst 12043 12048 12045 12170 12175
subst 12043 12045 12018 12046 12176
refl 12039
law 12178
subst 12042 12038 12018 12177 12179
+ 12035 1
+ 51 12171
= 12181 12182
spec 10659 12017 10660
spec 12183 51 12184
subst 12037 12039 12019 12180 12185
s 12018
= 1 12036
+ 12018 0
s 12189
+ 12035 0
s 12191
= 12192 193
add0 12018
law 12194
refl 12190
law 12196
subst 12193 12189 12018 12195 12197
addS 12018 0
law 12199
subst 12037 12190 12187 12198 12200
refl 12028
law 12202
subst 12188 12028 12187 12201 12203
= 12025 193
= 12024 1
+ 1 12003
+ 1 12207
+ 51 12208
* 289 12209
+ 5 397
+ 5 12211
+ 51 12212
* 8825 12213
= 12214 1
+ 1 12013
+ 12209 12216
+ 5 12030
+ 12213 12218
= 12219 1
+ 12208 12216
+ 51 12221
+ 12212 12218
+ 51 12223
= 12224 289
= 12223 1
+ 12207 12216
+ 1 12227
+ 12211 12218
+ 5 12229
= 12230 8
= 12229 1
+ 12003 12216
+ 1 12233
+ 397 12218
+ 5 12235
= 12236 8
+ 397 8
+ 5 12074
= 12238 12239
spec 12081 1 12082
spec 12240 12013 12241
refl 12234
law 12243
subst 12237 12233 12015 12242 12244
+ 12211 1
= 12246 12239
spec 22 12003 8610
spec 12247 12216 12248
subst 12232 12234 12016 12245 12249
refl 12228
law 12251
subst 12231 12227 12016 12250 12252
+ 12212 1
+ 5 12246
= 12254 12255
spec 22 12207 8610
spec 12256 12216 12257
subst 12226 12228 12017 12253 12258
refl 12222
law 12260
subst 12225 12221 12017 12259 12261
+ 12213 1
+ 51 12254
= 12263 12264
spec 10659 12208 10660
spec 12265 12216 12266
subst 12220 12222 12018 12262 12267
* 51 12209
* 1 12209
+ 12269 12270
* 51 12213
* 5 12213
+ 12272 12273
= 12274 1
+ 12209 12270
+ 12213 12273
= 12277 12263
= 12273 1
* 1 12208
+ 52 12280
* 5 12212
+ 8661 12282
= 12283 1
+ 1 12280
+ 5 12282
= 12286 8
= 12282 1
* 1 12207
+ 12003 12289
* 5 12211
+ 397 12291
= 12292 12074
* 5 8
+ 397 59
= 12294 12295
spec 73 1 8714
spec 12296 12003 12297
refl 12290
law 12299
subst 12293 12289 12012 12298 12300
spec 12296 12207 12297
subst 12288 12290 12013 12301 12302
refl 12285
law 12304
subst 12287 12280 12013 12303 12305
+ 1 12282
= 12283 12307
refl 12281
law 12309
subst 12308 52 1 8722 12310
subst 12284 12285 12216 12306 12311
spec 8729 12208 8730
subst 12279 12281 12216 12312 12313
refl 12276
law 12315
subst 12278 12270 12216 12314 12316
+ 1 12273
= 12274 12318
= 12272 1
* 51 12208
+ 10784 12321
* 51 12212
+ 10784 12323
= 12324 1
+ 51 12321
+ 51 12323
= 12327 289
= 12323 1
* 51 12207
+ 55 12330
* 51 12211
+ 218 12332
= 12333 1
+ 1 12330
+ 5 12332
= 12336 8
= 12332 1
* 51 12003
+ 55 12339
* 51 397
+ 218 12341
= 12342 1
+ 1 12339
+ 5 12341
= 12345 8
spec 56 12003 1275
refl 12344
law 12348
subst 12346 12339 12003 12347 12349
+ 1 12341
= 12342 12351
refl 12340
law 12353
subst 12352 55 1 9211 12354
subst 12343 12344 12207 12350 12355
spec 10084 1 10085
spec 10083 12003 12357
subst 12338 12340 12207 12356 12358
refl 12335
law 12360
subst 12337 12330 12207 12359 12361
+ 1 12332
= 12333 12363
refl 12331
law 12365
subst 12364 55 1 9211 12366
subst 12334 12335 12208 12362 12367
spec 10083 12207 12357
subst 12329 12331 12208 12368 12369
refl 12326
law 12371
subst 12328 12321 12208 12370 12372
+ 1 12323
= 12324 12374
refl 12322
law 12376
subst 12375 10784 51 10799 12377
subst 12325 12326 12209 12373 12378
spec 10806 12208 10807
subst 12320 12322 12209 12379 12380
refl 12271
law 12382
subst 12319 12269 12209 12381 12383
subst 12275 12276 12217 12317 12384
spec 8829 1 8830
spec 8828 12209 12386
subst 12215 12271 12217 12385 12387
subst 12215 12217 12018 12268 12388
* 289 12020
* 8825 12023
= 12391 8826
= 12023 1
* 289 289
* 8825 8825
= 12395 1
+ 289 12207
spec 10658 12207 11248
* 1 289
+ 10804 12399
* 51 8825
* 5 8825
+ 12401 12402
= 12403 1
+ 289 12399
+ 8825 12402
= 12406 10657
= 12402 1
+ 52 12003
+ 8661 397
+ 1 397
= 12410 12411
refl 12409
law 12413
subst 12412 52 1 8722 12414
spec 8729 1 8730
subst 12408 12409 12207 12415 12416
refl 12405
law 12418
subst 12407 12399 12207 12417 12419
+ 1 12402
= 12403 12421
= 12401 1
+ 10784 218
= 12424 1
+ 51 55
+ 51 218
= 12427 289
refl 12426
law 12429
subst 12428 55 1 9211 12430
+ 1 218
= 12424 12432
refl 10805
law 12434
subst 12433 10784 51 10799 12435
subst 12425 12426 289 12431 12436
spec 10806 1 10807
subst 12423 10805 289 12437 12438
refl 12400
law 12440
subst 12422 10804 289 12439 12441
subst 12404 12405 12397 12420 12442
spec 8828 289 12386
subst 12396 12400 12397 12443 12444
subst 12396 12397 12209 12398 12445
* 289 193
* 8825 6
= 12448 8826
refl 12447
law 12450
subst 12449 193 289 11271 12451
* 1 6
= 12023 12453
refl 12020
law 12455
subst 12454 193 289 11271 12456
subst 12393 12447 12394 12452 12457
subst 12393 12394 12209 12446 12458
refl 12390
law 12460
subst 12392 12020 12209 12459 12461
* 1 12023
= 12024 12463
refl 12021
law 12465
subst 12464 193 289 11271 12466
subst 12206 12390 12210 12462 12467
subst 12206 12210 12018 12389 12468
refl 12022
law 12470
subst 12205 12021 12018 12469 12471
subst 12027 12187 12028 12204 12472
subst 12027 12028 12019 12186 12473
subst 12026 12022 12019 12474 12471
+ 51 289
+ 51 12207
* 12476 12477
+ 51 8825
+ 51 12211
* 12479 12480
= 12481 1
+ 1 12216
+ 51 12483
+ 12477 12484
+ 5 12218
+ 51 12486
+ 12480 12487
= 12488 1
+ 12207 12484
+ 51 12490
+ 12211 12487
+ 51 12492
= 12493 289
= 12492 1
+ 12003 12484
+ 1 12496
+ 397 12487
+ 5 12498
= 12499 8
= 12498 1
+ 12003 12483
+ 51 12502
+ 397 12486
+ 51 12504
= 12505 289
= 12504 1
spec 12240 12216 12241
subst 12507 12234 12016 12245 12508
refl 12503
law 12510
subst 12506 12502 12016 12509 12511
spec 12076 12483 12083
subst 12501 12503 12044 12512 12513
refl 12497
law 12515
subst 12500 12496 12044 12514 12516
spec 12247 12484 12248
subst 12495 12497 12045 12517 12518
subst 12495 12045 12018 12046 12519
refl 12491
law 12521
subst 12494 12490 12018 12520 12522
+ 12480 1
+ 51 12246
= 12524 12525
spec 10659 12207 10660
spec 12526 12484 12527
subst 12489 12491 12019 12523 12528
* 51 12477
* 289 12477
+ 12530 12531
* 51 12480
* 8825 12480
+ 12533 12534
= 12535 1
+ 12477 12531
+ 12480 12534
= 12538 12524
= 12534 1
+ 1 12012
+ 12477 12541
+ 5 12029
+ 12480 12543
= 12544 1
+ 12207 12541
+ 51 12546
+ 12211 12543
+ 51 12548
= 12549 289
= 12548 1
+ 12003 12541
+ 1 12552
+ 397 12543
+ 5 12554
= 12555 8
spec 12240 12012 12241
refl 12553
law 12558
subst 12556 12552 12216 12557 12559
spec 12247 12541 12248
subst 12551 12553 12483 12560 12561
refl 12547
law 12563
subst 12550 12546 12483 12562 12564
spec 12526 12541 12527
subst 12545 12547 12484 12565 12566
* 1 12477
+ 12530 12568
* 5 12480
+ 12533 12570
= 12571 1
+ 12477 12568
+ 12480 12570
= 12574 12524
= 12570 1
+ 52 12289
+ 8661 12291
= 12578 1
+ 1 12289
+ 5 12291
= 12581 8
refl 12580
law 12583
subst 12582 12289 12012 12298 12584
+ 1 12291
= 12578 12586
refl 12577
law 12588
subst 12587 52 1 8722 12589
subst 12579 12580 12541 12585 12590
spec 8729 12207 8730
subst 12576 12577 12541 12591 12592
refl 12573
law 12594
subst 12575 12568 12541 12593 12595
+ 1 12570
= 12571 12597
= 12533 1
+ 10784 12330
+ 10784 12332
= 12601 1
+ 51 12330
+ 51 12332
= 12604 289
refl 12603
law 12606
subst 12605 12330 12207 12359 12607
= 12601 12363
refl 12600
law 12610
subst 12609 10784 51 10799 12611
subst 12602 12603 12477 12608 12612
spec 10806 12207 10807
subst 12599 12600 12477 12613 12614
refl 12569
law 12616
subst 12598 12530 12477 12615 12617
subst 12572 12573 12542 12596 12618
spec 8828 12477 12386
subst 12540 12569 12542 12619 12620
subst 12540 12542 12484 12567 12621
refl 12537
law 12623
subst 12539 12531 12484 12622 12624
+ 1 12534
= 12535 12626
refl 12532
law 12628
subst 12627 12530 12477 12615 12629
subst 12536 12537 12485 12625 12630
* 12479 1
+ 55 8826
= 12632 12633
spec 8829 289 8830
spec 12634 12477 12635
subst 12482 12532 12485 12631 12636
subst 12482 12485 12019 12529 12637
* 193 1
s 12639
* 12476 12640
* 12479 12009
= 12642 12632
= 12009 1
+ 12207 51
+ 12211 51
= 12646 1
+ 51 12003
+ 1 12648
spec 10116 12003 10118
+ 12003 51
+ 1 12651
+ 397 51
+ 5 12653
= 12654 8
= 12074 12411
spec 15 12003 1275
spec 12656 51 12657
refl 12652
law 12659
subst 12655 12651 12648 12658 12660
spec 12247 51 12248
subst 12647 12652 12649 12661 12662
subst 12647 12649 12477 12650 12663
s 12207
= 1 12646
+ 12207 0
s 12667
+ 12211 0
s 12669
= 12670 193
add0 12207
law 12672
refl 12668
law 12674
subst 12671 12667 12207 12673 12675
addS 12207 0
law 12677
subst 12647 12668 12665 12676 12678
refl 12645
law 12680
subst 12666 12645 12665 12679 12681
= 12009 193
= 12008 1
* 289 1
* 8825 5
= 12686 1
+ 55 12003
+ 218 397
= 12689 12411
refl 12688
law 12691
subst 12690 55 1 9211 12692
spec 8828 1 12386
subst 12687 12688 12207 12693 12694
= 12008 64
refl 12639
law 12697
subst 12696 193 289 11271 12698
subst 12684 12685 12207 12695 12699
refl 12640
law 12701
subst 12683 12639 12207 12700 12702
subst 12644 12665 12645 12682 12703
subst 12644 12645 12477 12664 12704
refl 12641
law 12706
subst 12643 12640 12477 12705 12707
* 1 12009
= 12010 12709
s 193
= 5523 1
+ 289 51
+ 8825 51
= 12714 1
+ 51 11252
+ 51 11223
= 12717 289
refl 12716
law 12719
subst 12718 11252 289 11254 12720
spec 10658 51 11248
subst 12715 12716 12476 12721 12722
s 289
= 1 12714
+ 289 0
s 12726
+ 8825 0
s 12728
= 12729 193
add0 289
law 12731
refl 12727
law 12733
subst 12730 12726 289 12732 12734
addS 289 0
law 12736
subst 12715 12727 12724 12735 12737
refl 12713
law 12739
subst 12725 12713 12724 12738 12740
= 5523 193
refl 12711
law 12743
subst 12742 193 289 11271 12744
subst 12712 12724 12713 12741 12745
subst 12712 12713 12476 12723 12746
* 12711 12640
refl 12748
law 12749
subst 12710 12711 12476 12747 12750
subst 12011 12641 12478 12708 12751
subst 12011 12478 12019 12638 12752
subst 12011 12019 12022 12475 12753
subst 12006 193 5 12007 12754
mp 11999 12000 12755
intro 12756
mp 11996 1275 12757
intro 12758
gen 12759
mp 196 11989 12760
intro 12761
dne 12762
intro 12763
gen 12764
mp 405 11987 12765
intro 12766
spec 198 1 1275
mp 302 2102 1275
mp 1785 12769 2128
intro 12770
mp 192 12768 12771
intro 12772
gen 12773
mp 396 12767 12774
intro 12775
imp 383 89
all 12777
= 7245 17
imp 12779 89
all 12780
imp 12781 89
imp 12782 89
imp 673 12783
imp 12784 89
imp 12785 89
all 12786
imp 12787 89
* 193 5
spec 373 12789 1275
spec 12788 17 12790
imp 681 89
all 12792
imp 12793 89
spec 12792 1 1275
imp 7252 681
* 438 1
+ 12797 5
= 12798 569
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
imp 4992 12803
imp 12804 89
imp 12805 5001
all 12806
= 376 576
imp 12808 89
all 12809
imp 12810 89
imp 12811 89
imp 242 12812
imp 12813 89
= 576 244
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
imp 242 12819
imp 12820 89
imp 12814 12821
all 12822
all 12823
spec 387 112 1275
spec 12824 17 12825
spec 12807 5 12826
spec 12796 1 12827
mp 383 12828 1275
mp 251 12795 12829
intro 12830
mp 12794 1275 12831
intro 12832
gen 12833
mp 12778 12791 12834
intro 12835
dne 12836
gen 12837
gen 12838
gen 12839
mp 394 12776 12840
intro 12841
mp 382 1275 7391
intro 12843
dne 12844
mp 242 1275 12845
mp 380 1275 1275
intro 12847
intro 12848
mp 382 1275 12849
intro 12850
dne 12851
spec 521 1 1275
= 1 7404
subst 12854 376 127 1275 7415
subst 1929 376 244 7416 12855
mp 245 12853 12856
intro 12857
mp 523 1275 12858
intro 12859
gen 12860
mp 379 12852 12861
intro 12862
dne 12863
mp 248 12846 12864
intro 12865
intro 12866
gen 12867
gen 12868
gen 12869
gen 12870
mp 388 12842 12871
intro 12872
= 362 168
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
imp 360 12878
imp 12879 89
imp 12880 89
all 12881
imp 12882 89
imp 372 12883
all 12884
= 7 168
imp 12886 89
all 12887
imp 12888 89
+ 11990 5
= 12890 0
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
imp 12889 12895
imp 12896 89
imp 12897 89
all 12898
imp 12899 89
ind 372
+ 58 0
= 12902 0
imp 12903 89
all 12904
imp 12905 89
imp 12906 89
imp 293 12907
imp 12908 89
spec 12898 0 1275
mp 293 1275 11189
* 193 0
+ 12912 0
= 12913 0
spec 12904 0 1275
* 6 0
+ 12916 0
= 12917 1
mul0 193
law 12919
add0 12912
law 12921
subst 12918 12912 0 12920 12922
mp 12914 12915 12923
intro 12924
mp 12906 12911 12925
intro 12926
mp 12909 12910 12927
intro 12928
mp 12900 12901 12929
+ 628 5
= 12931 356
imp 12932 89
all 12933
imp 12934 89
imp 12935 89
imp 10283 12936
imp 12937 89
imp 12938 89
all 12939
imp 12940 89
mp 366 1275 1275
intro 12942
intro 12943
mp 368 1275 12944
intro 12945
dne 12946
+ 7453 5
= 12948 618
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
imp 10370 12953
imp 12954 89
imp 12955 89
all 12956
imp 12957 89
= 6 356
imp 12959 89
= 5215 618
imp 12961 89
all 12962
imp 12963 89
+ 628 168
= 12965 356
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
imp 12964 12970
imp 12971 89
spec 12956 6 1275
imp 11222 89
= 5220 5
imp 12975 89
all 12976
imp 12977 89
imp 12974 12978
imp 4438 12979
spec 210 6 1275
spec 12980 356 12981
mp 6574 12982 1275
mp 12960 12983 1275
mp 12964 1275 12984
+ 361 6
= 12986 168
spec 12967 1 1275
+ 625 168
= 12989 1
s 362
s 7437
= 12992 193
refl 12991
law 12994
subst 12993 362 17 1275 12995
addS 361 5
law 12997
subst 12990 12991 168 12996 12998
mp 12987 12988 12999
intro 13000
mp 12969 12985 13001
intro 13002
mp 12972 12973 13003
intro 13004
mp 12958 1275 13005
intro 13006
+ 628 0
= 13008 356
imp 13009 89
all 13010
imp 13011 89
imp 13012 89
imp 8184 13013
imp 13014 89
spec 12956 0 1275
spec 293 112 1275
mp 8184 1275 13017
* 356 193
+ 13019 0
= 13020 168
spec 13010 193 1275
+ 7880 0
= 13023 1
+ 361 356
= 7721 1
+ 64 1
+ 64 168
= 13027 13028
= 1 618
= 1 168
refl 6
law 13032
subst 13031 6 356 1275 13033
refl 356
law 13035
subst 13030 356 6 13034 13036
+ 58 6
refl 13038
law 13039
subst 13029 6 356 13037 13040
subst 13026 12986 168 12999 13041
mulS 356 1
law 13043
add0 13019
law 13045
subst 13024 13019 13025 13044 13046
subst 13024 13025 168 13042 13047
mp 13021 13022 13048
intro 13049
mp 13012 13018 13050
intro 13051
mp 13015 13016 13052
intro 13053
mp 12958 1275 13054
intro 13055
mp 12960 13007 13056
intro 13057
dne 13058
mp 12958 1275 13059
intro 13060
gen 13061
mp 365 12947 13062
intro 13063
dne 13064
intro 13065
mp 368 1275 7611
intro 13067
dne 13068
mp 360 13066 13069
mp 12941 1275 13070
intro 13071
gen 13072
mp 371 1275 13073
intro 13074
dne 13075
intro 13076
gen 13077
mp 12885 12930 13078
gen 13079
mp 374 12873 13080
intro 13081
= 8 356
imp 13083 89
all 13084
imp 13085 89
imp 13086 341
imp 302 13087
all 13088
imp 13089 345
imp 13090 89
imp 13091 89
imp 302 13092
imp 13093 89
imp 13094 89
all 13095
imp 13096 89
imp 353 13097
all 13098
= 8 0
imp 13100 89
all 13101
imp 13102 89
imp 13103 341
imp 302 13104
all 13105
imp 13106 200
imp 13107 89
imp 13108 89
imp 302 13109
imp 13110 89
imp 13111 89
all 13112
imp 13113 89
ind 353
= 59 168
imp 13116 89
all 13117
imp 13118 89
imp 13103 13119
imp 302 13120
all 13121
imp 102 89
imp 13122 13123
imp 13124 89
imp 13125 89
imp 293 13126
imp 13127 89
spec 13112 193 1275
= 289 0
imp 13130 89
all 13131
imp 13132 89
spec 181 0 1275
imp 108 302
imp 298 13135
all 13136
spec 125 51 1275
spec 13137 1 13138
spec 13136 0 13139
mp 302 13140 1275
mp 13103 13141 1275
mp 13133 13134 13142
intro 13143
dne 13144
intro 13145
intro 13146
gen 13147
mp 13122 1275 13148
mp 102 13149 7227
intro 13150
mp 13125 12911 13151
intro 13152
mp 13128 13129 13153
intro 13154
mp 13114 13115 13155
= 8 618
imp 13157 89
all 13158
imp 13159 89
imp 13160 341
imp 302 13161
all 13162
imp 692 89
imp 13163 13164
imp 13165 89
imp 13166 89
imp 302 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
* 5 168
= 289 13173
imp 13174 89
all 13175
imp 13176 89
* 17 356
= 59 13178
imp 13179 89
all 13180
imp 13181 89
imp 13086 13182
imp 302 13183
all 13184
= 113 13173
imp 13186 89
all 13187
imp 13188 89
imp 13189 89
imp 13185 13190
imp 13191 89
imp 13192 89
imp 13177 13193
imp 13194 89
spec 13170 12453 1275
= 289 168
imp 13197 89
all 13198
imp 13199 89
spec 308 6 2281
mp 302 13201 1275
spec 293 5 1275
mp 13200 13202 13203
mp 13177 1275 13204
imp 13031 89
= 70 112
imp 13207 89
all 13208
imp 13209 89
= 70 148
imp 13211 89
all 13212
imp 13213 89
imp 13210 13214
spec 322 1 1275
spec 321 5 13216
spec 13215 168 13217
imp 421 473
imp 302 13219
spec 13220 1 1275
mp 302 13221 1275
spec 324 17 10492
spec 209 168 7977
mp 13086 13224 1275
mp 13206 13225 1275
mp 360 13223 13226
mp 337 13222 13227
mp 341 13218 13228
mp 13182 1275 13229
intro 13230
= 64 13173
spec 13180 5 1275
= 4858 13178
subst 1805 1 168 1275 2127
* 1 356
= 361 13236
spec 66 168 1275
spec 13237 5 13238
subst 13234 168 1 13235 13239
mp 13232 13233 13240
intro 13241
mp 13182 1275 13242
intro 13243
mp 13206 13231 13244
intro 13245
dne 13246
intro 13247
intro 13248
gen 13249
mp 13185 1275 13250
= 8 13173
imp 13252 89
all 13253
imp 13254 89
spec 1283 12453 1297
mp 121 13256 1275
spec 332 1 1275
spec 331 6 13258
mp 13200 13259 13203
mp 13255 13257 13260
mp 13189 13251 13261
intro 13262
mp 13192 13205 13263
intro 13264
mp 13195 13196 13265
intro 13266
intro 13267
mp 121 1275 1275
intro 13269
intro 13270
mp 346 1275 13271
intro 13272
dne 13273
mp 121 13268 13274
intro 13275
mp 344 1275 1275
intro 13277
intro 13278
mp 346 1275 13279
intro 13280
dne 13281
mp 344 13276 13282
intro 13283
mp 347 1275 1275
intro 13285
intro 13286
mp 349 1275 13287
intro 13288
dne 13289
mp 347 13284 13290
intro 13291
mp 349 1275 6531
intro 13293
dne 13294
mp 302 13292 13295
intro 13296
mp 350 13297 1275
mp 13172 1275 13298
intro 13299
gen 13300
mp 352 1275 13301
intro 13302
dne 13303
intro 13304
gen 13305
mp 13099 13156 13306
gen 13307
mp 355 13082 13308
intro 13309
+ 8664 1
= 13311 69
imp 13312 89
all 13313
imp 13314 89
= 25 8664
imp 13316 89
all 13317
imp 13318 89
= 113 9485
imp 13320 89
all 13321
imp 13322 89
+ 9485 1
= 13324 5
imp 13325 89
all 13326
imp 13327 89
imp 13328 121
imp 13323 13329
spec 8136 8661 8137
spec 13330 59 13331
= 5 8661
spec 4004 8661 4005
= 1 8664
refl 8661
law 13336
subst 13335 8661 5 2950 13337
mp 13333 13334 13338
mp 13319 13332 13339
= 13324 148
imp 13341 89
all 13342
imp 13343 89
imp 302 13344
imp 10305 13345
= 147 2420
imp 13347 89
all 13348
imp 13349 89
imp 108 13350
imp 8176 13351
all 13352
spec 4144 5 4145
spec 13353 51 13354
spec 13346 1 13355
mp 6566 13356 6568
mp 302 13357 1275
mp 13315 13340 13358
intro 13359
gen 13360
gen 13361
mp 333 13310 13362
intro 13363
+ 3248 1
= 13365 11223
imp 13366 89
all 13367
imp 13368 89
= 3303 18
imp 13370 89
all 13371
imp 13372 89
imp 13373 1281
all 13374
spec 166 5 1275
spec 13375 1 13376
spec 164 51 13377
= 169 11223
imp 13379 89
all 13380
imp 13381 89
= 13365 168
imp 13383 89
all 13384
imp 13385 89
+ 3253 1
= 13387 356
imp 13388 89
all 13389
imp 13390 89
= 13387 5
imp 13392 89
all 13393
imp 13394 89
imp 4438 13395
imp 13391 13396
+ 3290 1
= 13398 17
imp 13399 89
all 13400
imp 13401 89
= 13398 5
imp 13403 89
all 13404
imp 13405 89
imp 108 13406
imp 13402 13407
all 13408
spec 125 11223 1275
spec 13409 6 13410
spec 13397 11252 13411
= 11223 6
imp 11226 13395
spec 110 11223 1275
spec 13414 6 13415
subst 13031 6 8825 11241 13033
subst 11226 8825 6 13417 11224
mp 13413 13416 13418
mp 13386 13412 13419
= 7 11223
imp 13421 89
all 13422
imp 13423 89
= 722 168
imp 13425 89
all 13426
imp 13427 89
imp 186 4438
imp 13428 13429
spec 4451 193 4452
spec 13430 11252 13431
mp 173 13432 1275
= 193 11252
imp 11251 186
spec 110 193 1275
spec 13435 11252 13436
subst 11255 11252 289 11254 11269
subst 11251 289 11252 13438 11271
mp 13434 13437 13439
mp 13424 13433 13440
mp 13382 13420 13441
mp 13369 13378 13442
intro 13443
gen 13444
gen 13445
mp 326 13364 13446
intro 13447
= 2331 406
imp 13449 89
all 13450
imp 13451 89
* 112 64
= 13453 69
spec 13450 64 1275
* 127 9304
= 13456 1
* 311 5
* 2420 17
= 13459 4858
refl 13458
law 13461
subst 13460 311 17 1275 13462
= 1 13459
spec 3164 5 3171
subst 13464 13458 13453 13465 13462
subst 13457 13458 69 13463 13466
mp 13454 13455 13467
intro 13468
mp 13452 1275 13469
intro 13470
gen 13471
mp 314 1275 13472
intro 13473
dne 13474
intro 13475
gen 13476
gen 13477
gen 13478
mp 323 13448 13479
intro 13480
+ 10784 1
= 13482 69
imp 13483 89
all 13484
imp 13485 89
= 289 10784
imp 13487 89
all 13488
imp 13489 89
= 13482 5
imp 13491 89
all 13492
imp 13493 89
imp 13494 302
imp 13490 13495
spec 13137 10784 13138
spec 13496 59 13497
= 51 10784
imp 4010 302
spec 110 51 1275
spec 13500 10784 13501
= 1 10784
refl 10784
law 13504
subst 13503 10784 51 10799 13505
mp 13499 13502 13506
mp 13490 13498 13507
= 13482 148
imp 13509 89
all 13510
imp 13511 89
imp 302 13512
imp 550 13513
= 8195 2420
imp 13515 89
all 13516
imp 13517 89
imp 108 13518
imp 417 13519
all 13520
spec 8210 5 8211
spec 13521 51 13522
spec 13514 1 13523
mp 298 13524 1275
mp 302 13525 1275
mp 13486 13508 13526
intro 13527
intro 13528
gen 13529
gen 13530
mp 310 13481 13531
intro 13532
imp 97 293
spec 175 0 1275
spec 13534 1 13535
mp 97 13536 3926
gen 13537
mp 294 13533 13538
intro 13539
= 51 225
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
imp 223 13545
imp 13546 89
= 51 244
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
imp 242 13552
imp 13553 89
s 3147
+ 13555 1
= 13556 258
imp 13557 89
all 13558
imp 13559 89
+ 263 3147
= 51 13561
imp 13562 89
all 13563
imp 13564 89
imp 13565 89
imp 13560 13566
imp 13567 89
imp 13554 13568
imp 236 13569
all 13570
all 13571
imp 13547 89
imp 13572 13573
imp 13574 89
imp 13575 89
imp 13547 13576
imp 13577 89
imp 13578 89
all 13579
imp 13580 89
spec 285 51 1275
s 10784
= 217 13583
imp 13584 89
all 13585
imp 13586 89
* 1 13583
+ 13588 51
= 51 13589
imp 13590 89
all 13591
imp 13592 89
imp 13593 89
imp 13587 13594
imp 13595 89
* 168 51
s 13597
= 7 13598
imp 13599 89
all 13600
imp 13601 89
* 1 13598
+ 13603 5
= 51 13604
imp 13605 89
all 13606
imp 13607 89
imp 13608 89
imp 13602 13609
imp 13610 89
s 9280
+ 13612 1
* 256 51
s 13614
= 13613 13615
imp 13616 89
all 13617
imp 13618 89
* 1 13615
+ 13620 9280
= 51 13621
imp 13622 89
all 13623
imp 13624 89
imp 13625 89
imp 13619 13626
imp 13627 89
imp 13611 13628
imp 236 13629
all 13630
all 13631
imp 13596 89
imp 13632 13633
imp 13634 89
imp 13635 89
imp 13596 13636
imp 13637 89
spec 13579 51 1275
+ 216 0
= 13640 13583
spec 13585 0 1275
= 13640 1
+ 51 51
= 1 13583
= 13583 1
= 1 13644
= 13644 1
+ 51 0
s 13649
= 13650 193
add0 51
law 13652
refl 13650
law 13654
subst 13651 13649 51 13653 13655
addS 51 0
law 13657
subst 13648 13650 216 13656 13658
refl 13644
law 13660
subst 13647 13644 216 13659 13661
= 13583 193
refl 13583
law 13664
subst 13663 10784 51 10799 13665
subst 13646 216 13644 13662 13666
subst 13645 13583 13644 13667 13665
+ 13644 0
add0 13644
law 13670
= 13640 11257
refl 13640
law 13673
subst 13672 216 13644 13662 13674
subst 13643 13669 13644 13671 13675
subst 13643 13644 13583 13668 13676
mp 13641 13642 13677
intro 13678
mp 13587 1275 13679
* 0 13583
+ 13681 51
= 51 13682
spec 13591 0 1275
= 1 13682
= 13682 1
+ 0 51
spec 3 51 1275
= 13682 11252
= 13681 1
* 0 13644
spec 49 13644 1275
= 13681 48
refl 13681
law 13694
subst 13693 13583 13644 13667 13695
subst 13690 13691 0 13692 13696
refl 13682
law 13698
subst 13689 13681 0 13697 13699
subst 13686 13687 51 13688 13700
subst 13685 13682 51 13701 13699
mp 13683 13684 13702
intro 13703
mp 13593 13680 13704
intro 13705
mp 13596 1275 13706
mp 13632 1275 6630
mp 13596 13708 13706
intro 13709
mp 13635 13707 13710
intro 13711
mp 13638 13639 13712
intro 13713
mp 13581 13582 13714
intro 13715
gen 13716
mp 288 13540 13717
intro 13718
spec 4451 1 4452
spec 10260 5 13720
spec 5504 1 5505
mp 108 13722 1275
mp 187 13723 1275
mp 186 13721 13724
mp 204 13725 1275
mp 6611 6612 13726
intro 13727
dne 13728
intro 13729
intro 13730
gen 13731
gen 13732
mp 215 13719 13733
intro 13734
mp 192 12768 1275
= 619 112
imp 13737 89
all 13738
imp 13739 89
spec 13738 1 1275
+ 618 5
= 13742 1
= 1 133
refl 135
law 13745
subst 13744 135 17 1275 13746
subst 3794 17 135 13747 3802
= 13742 128
+ 51 3249
+ 112 193
+ 127 6
= 1 13752
= 13752 1
+ 127 8825
= 13755 1
+ 51 3302
= 13757 289
spec 9055 1 9056
refl 3281
law 13760
subst 13758 113 3249 13759 13761
+ 127 289
+ 51 128
= 13763 13764
spec 9067 51 9068
spec 13765 1 13766
subst 13756 3281 13750 13762 13767
= 13752 128
refl 13751
law 13770
subst 13769 193 289 11271 13771
subst 13754 3280 13750 13768 13772
subst 13753 13751 13750 13773 13771
+ 3222 1
+ 3278 5
= 13776 1
+ 3278 1
= 13778 13764
spec 10659 112 10660
spec 13779 1 13780
subst 13777 3281 13750 13762 13781
= 13742 13
refl 722
law 13784
subst 13783 356 3222 9659 13785
subst 13743 13775 13750 13782 13786
subst 13743 13750 13751 13774 13787
subst 13749 193 5 12007 13788
subst 13743 135 17 13748 13789
mp 10255 13741 13790
intro 13791
mp 13740 1275 13792
intro 13793
gen 13794
mp 196 13736 13795
intro 13796
dne 13797
mp 10258 1275 13798
intro 13799
= 112 113
subst 13801 0 1 2128 2986
subst 4734 25 5 1275 13802
mp 37 1275 13803
intro 13804
dne 13805
mp 10258 1275 13806
intro 13807
mp 192 13800 13808
intro 13809
dne 13810
mp 10258 1275 13811
intro 13812
gen 13813
mp 107 1275 13814
intro 13815
dne 13816
intro 13817
intro 13818
gen 13819
gen 13820
mp 211 13735 13821
intro 13822
imp 186 89
= 8 168
imp 13825 89
all 13826
imp 13827 89
imp 13824 13828
all 13829
imp 206 13830
all 13831
imp 97 89
imp 13833 13103
all 13834
ind 206
mp 97 1275 3926
intro 13837
dne 13838
intro 13839
gen 13840
mp 13835 13836 13841
= 25 356
imp 13843 89
all 13844
imp 13845 89
spec 175 1 1275
spec 174 17 13847
imp 13164 421
spec 13849 1 1275
= 619 6
imp 13851 89
all 13852
imp 13853 89
imp 692 13854
spec 175 17 1275
spec 13855 1 13856
mp 121 13857 1275
subst 4448 193 5 12007 13858
mp 10258 1275 13859
intro 13860
mp 345 13850 13861
mp 337 13848 13862
subst 13160 193 5 12007 13863
mp 13846 1275 13864
intro 13865
gen 13866
mp 196 13736 13867
intro 13868
dne 13869
mp 13828 1275 13870
intro 13871
spec 97 6 1275
subst 13086 0 1 2128 13873
mp 13828 1275 13874
intro 13875
mp 192 13872 13876
intro 13877
dne 13878
intro 13879
gen 13880
intro 13881
gen 13882
mp 13832 13842 13883
mp 207 13823 13884
intro 13885
= 193 0
imp 13887 89
= 6 193
imp 13889 89
all 13890
imp 13891 89
imp 13888 13892
imp 198 13893
all 13894
= 0 0
imp 13896 89
= 0 193
imp 13898 89
all 13899
imp 13900 89
imp 13897 13901
ind 198
mp 13896 1275 1794
intro 13904
dne 13905
intro 13906
mp 13902 13903 13907
= 193 193
spec 13890 1 1275
refl 193
law 13911
mp 13909 13910 13912
intro 13913
intro 13914
intro 13915
gen 13916
mp 13895 13908 13917
mp 199 13886 13918
intro 13919
mp 186 13721 1275
subst 2271 5 1 1275 2279
mp 1805 1807 13922
mp 204 13921 13923
mp 6611 6612 13924
intro 13925
intro 13926
gen 13927
gen 13928
mp 190 13920 13929
intro 13930
nz 1
law 13932
+ 5 193
= 13934 11227
+ 1 6
= 13936 11257
= 6 0
imp 13937 13938
+ 1 168
= 13940 13
= 168 5
imp 13941 13942
all 13943
spec 46 193 1275
spec 13944 0 13945
spec 13939 5 13946
+ 17 6
= 13948 1
= 1 2979
refl 11227
law 13951
subst 13950 11227 5 11231 13952
subst 11207 5 11227 13953 1275
+ 17 8825
= 13955 1
+ 17 289
= 13957 11216
spec 8909 51 8910
spec 13958 1 13959
subst 13956 10115 11204 11214 13960
= 13948 25
refl 13934
law 13963
subst 13962 193 289 11271 13964
subst 13949 10114 11204 13961 13965
subst 13949 11204 7 11246 13966
subst 13949 7 11227 13954 13967
mp 13935 13947 13968
mp 13887 13933 13969
mp 89 1275 13970
intro 13971
gen 13972
mp 179 1275 13973
intro 13974
dne 13975
intro 13976
gen 13977
mp 182 13931 13978
intro 13979
spec 13426 1 1275
+ 356 5
= 13982 193
= 1 135
refl 25
law 13985
subst 13984 25 5 1275 13986
subst 2271 5 25 13987 2279
= 13982 1
+ 51 42
s 25
s 135
= 1 13992
= 13992 1
+ 42 51
+ 5 112
+ 13996 51
= 13997 1
+ 1 3220
spec 10116 17 10118
+ 1 3248
+ 5 3253
= 14002 8
refl 14001
law 14004
subst 14003 3248 3220 3252 14005
+ 13996 1
= 14007 8907
spec 22 17 8610
spec 14008 51 14009
subst 13998 14001 13999 14006 14010
subst 13998 13999 13990 14000 14011
s 42
= 1 13997
+ 42 0
s 14015
+ 13996 0
s 14017
= 14018 193
add0 42
law 14020
refl 14016
law 14022
subst 14019 14015 42 14021 14023
addS 42 0
law 14025
subst 13998 14016 14013 14024 14026
refl 13995
law 14028
subst 14014 13995 14013 14027 14029
= 13992 193
spec 3250 1 3251
refl 13991
law 14033
subst 14031 25 42 14032 14034
subst 13994 14013 13995 14030 14035
subst 13994 13995 13990 14012 14036
subst 13993 13991 13990 14037 14034
+ 3222 5
= 14039 1
+ 51 135
= 14041 289
refl 11216
law 14043
subst 14042 25 42 14032 14044
= 13775 3281
spec 10659 17 10660
spec 14046 1 14047
subst 14040 11216 13990 14045 14048
= 13982 13
refl 169
law 14051
subst 14050 168 3220 3268 14052
subst 13989 11215 13990 14049 14053
subst 13989 13990 13991 14038 14054
subst 13983 25 5 13988 14055
mp 170 13981 14056
intro 14057
mp 13428 1275 14058
intro 14059
gen 14060
mp 107 1275 14061
intro 14062
dne 14063
intro 14064
gen 14065
gen 14066
mp 176 13980 14067
intro 14068
spec 130 1 1275
+ 113 5
= 14071 18
= 3303 113
= 3302 112
imp 14073 14074
= 6062 8
= 6061 5
imp 14076 14077
all 14078
spec 40 113 1275
spec 14079 17 14080
spec 14075 5 14081
+ 3302 17
= 14083 1
+ 1 13996
+ 133 5
= 1 14086
= 14086 1
+ 3215 5
= 14089 1
+ 5 3249
spec 32 112 8925
+ 17 3302
= 14093 25
refl 8907
law 14095
subst 14094 113 3249 13759 14096
+ 3215 1
+ 17 128
= 14098 14099
spec 8568 112 8569
spec 14100 1 14101
subst 14090 8907 14091 14097 14102
subst 14090 14091 14085 14092 14103
= 14086 13
spec 9055 5 9056
refl 159
law 14107
subst 14105 135 13996 14106 14108
subst 14088 14007 14085 14104 14109
subst 14087 159 14085 14110 14108
+ 3249 5
+ 5 127
+ 14113 17
= 14114 1
+ 1 135
+ 5 133
= 14117 8
refl 14116
law 14119
subst 14118 135 13996 14106 14120
+ 14113 1
= 14122 3284
spec 22 112 8610
spec 14123 5 14124
subst 14115 14116 14085 14121 14125
= 14083 42
refl 14071
law 14128
subst 14127 113 3249 13759 14129
subst 14084 14112 14085 14126 14130
subst 14084 14085 159 14111 14131
subst 14084 159 18 1275 14132
mp 14072 14082 14133
mp 114 14070 14134
intro 14135
mp 132 1275 14136
intro 14137
gen 14138
mp 162 1275 14139
intro 14140
dne 14141
intro 14142
gen 14143
gen 14144
gen 14145
mp 167 14069 14146
intro 14147
+ 1125 1
= 14149 146
imp 14150 89
all 14151
imp 14152 89
+ 3065 1
= 14154 1125
imp 14155 89
all 14156
imp 14157 89
+ 9280 2331
+ 1125 14159
= 14160 146
spec 14156 14159 1275
+ 5027 64
+ 3065 14163
= 14164 1015
= 1 8456
refl 532
law 14167
subst 14166 532 127 1275 14168
subst 7406 127 532 14169 7408
* 8456 5
+ 5027 14171
+ 3065 14172
* 8456 1
= 14173 14174
= 1 3302
refl 113
law 14177
subst 14176 113 17 1275 14178
subst 3794 17 113 14179 3802
= 14173 1
+ 9280 854
+ 2257 14182
+ 64 14183
* 532 113
* 8456 3302
= 1 14186
= 14186 1
+ 5 252
* 14189 3249
+ 17 569
* 14191 14113
= 14192 1
+ 64 9280
+ 2257 854
+ 14194 14195
+ 9304 5027
+ 894 4935
+ 14197 14198
= 14199 1
+ 9280 14195
+ 64 14201
+ 5027 14198
+ 9304 14203
= 14204 9322
+ 5027 4086
+ 894 10644
= 14206 14207
spec 11678 2257 11679
spec 14208 854 14209
refl 14202
law 14211
subst 14205 14201 14183 14210 14212
+ 14197 1
+ 9304 10644
= 14214 14215
spec 9432 9280 9433
spec 14216 14195 14217
subst 14200 14202 14184 14213 14218
* 5 3249
* 252 3249
+ 14220 14221
* 17 14113
* 569 14113
+ 14223 14224
= 14225 1
+ 14194 14221
+ 14197 14224
= 14228 14214
= 14224 1
+ 2336 1125
+ 9132 3065
= 14232 1
+ 2257 1125
+ 894 3065
= 14235 4086
spec 9139 112 9140
refl 14234
law 14238
subst 14236 1125 854 14237 14239
+ 1 3065
= 14232 14241
refl 14231
law 14243
subst 14242 2336 2257 9141 14244
subst 14233 14234 14195 14240 14245
* 569 8
+ 9132 9138
= 14247 14248
* 576 8
* 576 5
+ 14251 11822
= 14250 14252
all 14253
spec 74 252 1275
spec 14254 1 14255
spec 14249 112 14256
subst 14230 14231 14195 14246 14257
refl 14227
law 14259
subst 14229 14221 14195 14258 14260
+ 1 14224
= 14225 14262
= 14223 1
+ 59 9280
+ 69 5027
= 14266 11515
refl 14265
law 14268
subst 14267 59 64 10704 14269
spec 8678 1 8679
spec 72 112 14271
subst 14264 14265 14194 14270 14272
refl 14222
law 14274
subst 14263 14220 14194 14273 14275
subst 14226 14227 14196 14261 14276
* 14191 1
+ 70 9138
= 14278 14279
* 135 1
+ 311 59
= 14281 14282
all 14283
spec 80 5 1275
spec 14284 252 14285
spec 14280 3249 14286
subst 14193 14222 14196 14277 14287
subst 14193 14196 14184 14219 14288
* 14189 113
* 14191 3302
= 14291 14278
refl 14290
law 14293
subst 14292 113 3249 13759 14294
* 1 3302
= 14186 14296
spec 8770 5 8771
refl 14185
law 14299
subst 14297 532 14189 14298 14300
subst 14188 14290 14190 14295 14301
subst 14188 14190 14184 14289 14302
subst 14187 14185 14184 14303 14300
+ 2257 9280
+ 64 14305
+ 854 14306
+ 894 5027
+ 9304 14308
+ 4935 14309
= 14310 1
+ 854 14305
+ 64 14312
+ 4935 14308
+ 9304 14314
= 14315 9322
= 14314 1
+ 854 9280
+ 2257 14318
+ 4935 5027
+ 894 14320
= 14321 4086
+ 4935 1
+ 1 4935
= 14323 14324
spec 15 854 1275
spec 14325 9280 14326
refl 14319
law 14328
subst 14322 14318 14182 14327 14329
+ 4935 4086
+ 894 14323
= 14331 14332
+ 4962 8
+ 4962 1
+ 5 14335
= 14334 14336
all 14337
spec 34 854 1275
spec 14338 2257 14339
spec 14333 9280 14340
subst 14317 14319 14183 14330 14341
refl 14313
law 14343
subst 14316 14312 14183 14342 14344
+ 4935 9322
+ 9304 14323
= 14346 14347
spec 14338 64 14339
spec 14348 14305 14349
subst 14311 14313 14184 14345 14350
* 532 1
+ 9280 14352
+ 854 14353
+ 4935 14172
= 14355 14323
= 14172 1
+ 64 2257
+ 9280 14358
+ 9304 894
+ 5027 14360
= 14361 1
+ 9280 2257
+ 64 14363
+ 5027 894
+ 9304 14365
= 14366 9322
spec 11516 2257 11517
refl 14364
law 14369
subst 14367 14363 14305 14368 14370
+ 5027 9322
= 14372 14215
spec 11678 64 11679
spec 14373 2257 14374
subst 14362 14364 14306 14371 14375
= 14172 10644
= 14171 1
* 14189 1
* 14191 5
= 14380 1
+ 59 2336
+ 69 9132
= 14383 1
+ 64 2336
+ 9304 9132
= 14386 9322
refl 14385
law 14388
subst 14387 2336 2257 9141 14389
= 14383 9145
refl 14382
law 14392
subst 14391 59 64 10704 14393
subst 14384 14385 14358 14390 14394
spec 14280 1 14286
subst 14381 14382 14358 14395 14396
= 14171 64
refl 14352
law 14399
subst 14398 532 14189 14298 14400
subst 14378 14379 14358 14397 14401
refl 14353
law 14403
subst 14377 14352 14358 14402 14404
subst 14357 14359 14306 14376 14405
refl 14354
law 14407
subst 14356 14353 14306 14406 14408
+ 1 14172
= 14173 14410
+ 1125 14353
refl 14412
law 14413
subst 14411 1125 854 14237 14414
subst 14181 14354 14307 14409 14415
subst 14181 14307 14184 14351 14416
subst 14181 14184 14185 14304 14417
subst 14175 113 17 14180 14418
subst 14165 532 127 14170 14419
mp 14161 14162 14420
intro 14421
mp 14158 1275 14422
intro 14423
gen 14424
mp 116 1275 14425
intro 14426
dne 14427
mp 14153 1275 14428
intro 14429
gen 14430
mp 131 1275 14431
intro 14432
dne 14433
intro 14434
intro 14435
gen 14436
gen 14437
gen 14438
gen 14439
mp 158 14148 14440
intro 14441
+ 3212 1
= 14443 133
imp 14444 89
all 14445
imp 14446 89
+ 1128 1
= 14448 3212
imp 14449 89
all 14450
imp 14451 89
+ 3212 8
= 14453 133
spec 14450 8 1275
+ 1128 18
= 14456 3249
+ 8456 1
= 14456 14458
= 14456 1
+ 5 3275
+ 1 14461
+ 532 113
+ 8456 3302
= 1 14464
= 14464 1
+ 14189 3249
+ 14191 14113
= 14468 1
+ 1 3275
+ 5 14470
spec 32 3275 8925
+ 252 3249
+ 5 14473
+ 569 14113
+ 17 14475
= 14476 25
= 14475 1
+ 1 3212
+ 5 1128
= 14480 8
spec 8770 112 8771
refl 14479
law 14483
subst 14481 3212 3275 14482 14484
+ 576 8
+ 5 1657
= 14486 14487
all 14488
spec 34 252 1275
spec 14489 1 14490
spec 3240 112 14491
subst 14478 14479 14470 14485 14492
refl 14474
law 14494
subst 14477 14473 14470 14493 14495
+ 14191 1
+ 17 1544
= 14497 14498
spec 8568 252 8569
spec 14499 3249 14500
subst 14469 14474 14471 14496 14501
subst 14469 14471 14462 14472 14502
+ 14189 113
+ 14191 3302
= 14505 14497
refl 14504
law 14507
subst 14506 113 3249 13759 14508
+ 1 3302
= 14464 14510
refl 14463
law 14512
subst 14511 532 14189 14298 14513
subst 14466 14504 14467 14509 14514
subst 14466 14467 14462 14503 14515
subst 14465 14463 14462 14516 14513
+ 3275 13
+ 127 569
+ 14519 8619
= 14520 1
+ 1 14189
+ 112 14522
+ 5 14191
+ 127 14524
= 14525 1
+ 112 14189
+ 1 14527
+ 127 14191
+ 5 14529
= 14530 8
+ 127 25
= 14532 14099
spec 9067 5 9068
spec 14533 252 14534
refl 14528
law 14536
subst 14531 14527 14461 14535 14537
spec 3285 14189 9075
subst 14526 14528 14462 14538 14539
+ 252 13
+ 112 14541
+ 569 8619
+ 127 14543
= 14544 128
= 14543 1
+ 1 532
+ 5 8456
= 14548 8
refl 14547
law 14550
subst 14549 532 14189 14298 14551
spec 3240 5 14491
subst 14546 14547 14522 14552 14553
refl 14542
law 14555
subst 14545 14541 14522 14554 14556
+ 14519 1
+ 127 1544
= 14558 14559
+ 532 1
= 14561 9064
all 14562
spec 23 112 1275
spec 14563 252 14564
spec 14560 13 14565
subst 14521 14542 14523 14557 14566
subst 14521 14523 14462 14540 14567
+ 3275 8
+ 14519 18
= 14570 14558
refl 14569
law 14572
subst 14571 8 13 8867 14573
+ 1 18
= 14456 14575
refl 14453
law 14577
subst 14576 3212 3275 14482 14578
subst 14460 14569 14518 14574 14579
subst 14460 14518 14462 14568 14580
subst 14460 14462 14463 14517 14581
subst 14459 113 17 14180 14582
subst 14457 532 127 14170 14583
mp 14454 14455 14584
intro 14585
mp 14452 1275 14586
intro 14587
gen 14588
mp 116 1275 14589
intro 14590
dne 14591
mp 14447 1275 14592
intro 14593
gen 14594
mp 131 1275 14595
intro 14596
dne 14597
intro 14598
intro 14599
gen 14600
gen 14601
gen 14602
gen 14603
mp 145 14442 14604
intro 14605
= 3283 17
spec 4132 8 1275
+ 252 18
= 14609 1
= 14609 13
= 1 6061
subst 14612 3302 112 1275 6191
subst 1935 112 3302 14613 1937
+ 1 14113
+ 6061 5
= 1 14616
= 14616 1
+ 6367 5
= 14619 1
+ 5 7439
spec 32 127 8925
+ 17 532
= 14623 25
spec 3229 1 3230
refl 3284
law 14626
subst 14624 128 7439 14625 14627
+ 6367 1
+ 17 1284
= 14629 14630
spec 8568 127 8569
spec 14631 1 14632
subst 14620 3284 14621 14628 14633
subst 14620 14621 14615 14622 14634
= 14616 13
spec 3229 5 3230
refl 3303
law 14638
subst 14636 3302 14113 14637 14639
subst 14618 14122 14615 14635 14640
subst 14617 3303 14615 14641 14639
+ 127 13
+ 252 8619
= 14644 1
+ 5 6061
= 14646 8
refl 14510
law 14648
subst 14647 3302 14113 14637 14649
spec 3241 1 3242
spec 9066 5 14651
subst 14645 14510 14615 14650 14652
= 14609 1284
refl 3283
law 14655
subst 14654 8 13 8867 14656
subst 14610 14643 14615 14653 14657
subst 14610 14615 3303 14642 14658
subst 14611 3302 112 14614 14659
subst 14610 113 17 14180 14660
mp 14607 14608 14661
intro 14662
mp 4134 1275 14663
intro 14664
gen 14665
mp 116 1275 14666
intro 14667
dne 14668
mp 1281 1275 14669
intro 14670
gen 14671
mp 116 1275 14672
intro 14673
dne 14674
intro 14675
intro 14676
gen 14677
gen 14678
gen 14679
mp 126 14606 14680
intro 14681
= 11227 1
spec 106 0 1275
= 2979 1
subst 14685 5 1 1275 11231
mp 14683 14684 14686
intro 14687
intro 14688
gen 14689
gen 14690
mp 111 14682 14691
intro 14692
= 11252 193
spec 100 51 1275
= 1 6
subst 14696 193 289 11271 13912
subst 11256 289 193 14697 11254
mp 14694 14695 14698
intro 14699
gen 14700
mp 103 14693 14701
intro 14702
spec 95 1 1275
spec 3 1 1275
mp 3 14704 14705
intro 14706
gen 14707
mp 98 14703 14708
intro 14709
= 11257 1
spec 90 0 1275
mp 14711 14712 11261
intro 14713
gen 14714
mp 93 14710 14715
intro 14716
* 69 193
* 5 193
* 17 14719
= 14718 14720
imp 84 14721
all 14722
* 59 0
* 1 0
* 5 14725
= 14724 14726
ind 84
* 69 0
= 14729 1
* 5 0
= 3942 70
= 1 14731
mul0 1
law 14734
refl 14725
law 14736
subst 14733 14725 0 14735 14737
refl 14731
law 14739
subst 14732 0 14725 14738 14740
= 1 3942
mul0 5
law 14743
subst 14742 14731 0 14744 14740
subst 1785 14731 14726 14741 14745
mul0 59
law 14747
subst 14730 0 14726 14746 14748
mp 14727 14728 14749
* 406 6
= 14751 1
+ 82 69
* 406 5
+ 14754 406
= 14755 1
+ 83 69
+ 11929 406
= 14758 1
+ 59 5
* 17 14760
+ 69 17
* 112 14762
= 14763 311
* 17 6
= 1 14765
mulS 5 1
law 14767
refl 14719
law 14769
subst 14766 14719 14760 14768 14770
refl 14761
law 14772
subst 14764 14760 14719 14771 14773
= 1 14763
+ 69 1
* 112 14776
+ 11929 311
= 14777 14778
spec 9498 59 9499
spec 14779 5 14780
subst 14775 14761 14757 14781 14773
subst 14759 14761 14720 14774 14782
= 14755 11009
refl 14753
law 14785
subst 14784 82 83 1275 14786
subst 14756 14757 14720 14783 14787
mulS 69 1
law 14789
subst 14752 14753 14720 14788 14790
intro 14791
gen 14792
mp 14723 14750 14793
gen 14794
gen 14795
mp 87 14717 14796
intro 14797
+ 112 17
* 14799 5
= 14800 1
* 1 18
* 5 14799
= 14803 1
+ 4858 64
+ 9280 9304
= 14806 1
+ 70 64
+ 148 9304
= 14809 3897
spec 66 1 1275
spec 65 5 14811
refl 14808
law 14813
subst 14810 64 59 14812 14814
+ 1 9304
= 14806 14816
spec 65 17 14811
refl 14805
law 14819
subst 14817 4858 70 14818 14820
subst 14807 14808 77 14815 14821
* 5 113
+ 9280 59
= 14823 14824
spec 73 17 8714
spec 14825 5 14826
subst 14804 14805 77 14822 14827
* 14799 1
* 1 14799
= 14829 14830
spec 66 18 1275
spec 14831 1 14832
subst 14801 14802 77 14828 14833
gen 14834
gen 14835
gen 14836
mp 81 14798 14837
intro 14838
* 17 13934
* 17 193
+ 69 14841
= 14840 14842
imp 72 14843
all 14844
* 5 11257
+ 59 14731
= 14846 14847
ind 72
* 17 11227
= 14850 1
= 69 1
+ 59 0
+ 69 0
= 14854 14776
refl 14853
law 14856
subst 14855 0 14731 14745 14857
= 1 14854
add0 59
law 14860
subst 14859 14853 59 14861 14857
subst 14852 14853 14847 14858 14862
= 14850 70
refl 14846
law 14865
subst 14864 11257 1 11261 14866
subst 14851 59 14847 14863 14867
mp 14848 14849 14868
* 112 13948
= 14870 1
* 17 9
s 18
* 112 14873
= 14874 1
+ 68 17
* 112 18
+ 14877 112
= 14878 1
+ 71 17
+ 406 148
+ 14881 112
= 14882 1
+ 70 17
+ 69 14884
+ 148 112
+ 406 14886
+ 406 1
= 14887 14888
* 112 6
= 1 14890
mulS 17 1
law 14892
refl 14841
law 14894
subst 14891 14841 14884 14893 14895
refl 14885
law 14897
subst 14889 14884 14841 14896 14898
+ 14881 1
+ 406 3897
= 14900 14901
+ 2857 5
+ 14903 1
+ 2857 8
= 14904 14905
all 14906
spec 23 69 1275
spec 14907 70 14908
spec 14902 17 14909
subst 14883 14885 14842 14899 14910
= 14878 3249
refl 14876
law 14913
subst 14912 68 71 1275 14914
subst 14879 14880 14842 14911 14915
mulS 17 8
law 14917
subst 14875 14876 14842 14916 14918
= 14870 311
addS 5 1
law 14921
refl 14840
law 14923
subst 14920 13934 9 14922 14924
subst 14871 14872 14842 14919 14925
intro 14926
gen 14927
mp 14845 14869 14928
gen 14929
gen 14930
mp 75 14839 14931
intro 14932
= 14719 12789
imp 65 14934
all 14935
= 14725 48
ind 65
= 14731 1
* 0 5
= 1 14940
spec 49 1 1275
refl 48
law 14943
subst 14941 48 0 14942 14944
subst 14939 0 48 14945 14735
mp 14937 14938 14946
= 14765 1
= 14762 1
+ 64 5
* 6 17
= 1 14951
spec 62 1 1275
spec 61 5 14953
refl 12789
law 14955
subst 14952 12789 14950 14954 14956
= 14762 42
refl 14760
law 14959
subst 14958 59 64 1275 14960
subst 14949 14950 12789 14957 14961
subst 14948 14760 12789 14962 14768
intro 14963
gen 14964
mp 14936 14947 14965
gen 14966
mp 67 14933 14967
intro 14968
* 6 193
+ 14719 193
= 14970 14971
imp 61 14972
all 14973
+ 14725 0
= 12912 14975
ind 61
= 12916 1
+ 14731 0
= 1 14979
add0 14725
law 14981
refl 14975
law 14983
subst 14980 14975 14725 14982 14984
subst 1785 14725 14975 14985 14738
subst 14978 0 14975 14986 12920
mp 14976 14977 14987
* 168 6
= 14989 1
+ 11480 168
= 14991 1
+ 60 6
+ 69 5
+ 14994 168
= 14995 1
+ 60 5
s 14997
+ 14994 17
s 14999
= 15000 1
+ 14760 1
s 15002
+ 14762 5
s 15004
= 15005 1
+ 14760 193
+ 14762 6
= 15008 13936
refl 15007
law 15010
subst 15009 14760 14719 14771 15011
= 1 15008
addS 14760 1
law 15014
subst 15013 15007 15003 15015 15011
subst 15006 15007 14971 15012 15016
= 15000 193
+ 14994 1
+ 14776 5
= 15019 15020
+ 502 1
+ 14888 5
= 15022 15023
all 15024
spec 29 59 1275
spec 15025 1 15026
spec 15021 5 15027
refl 14998
law 15029
subst 15018 14997 15002 15028 15030
subst 15001 15003 14971 15017 15031
addS 60 5
law 15033
subst 14996 14998 14971 15032 15034
= 14991 13940
subst 15036 58 60 1275 13040
subst 14992 14993 14971 15035 15037
mulS 6 1
law 15039
subst 14990 13038 14971 15038 15040
intro 15041
gen 15042
mp 14974 14988 15043
gen 15044
mp 63 14969 15045
intro 15046
* 51 193
= 15048 193
imp 56 15049
all 15050
* 51 0
= 15052 0
ind 56
mul0 51
law 15055
mp 15053 15054 15056
* 51 6
= 15058 1
+ 55 51
+ 218 51
= 15061 1
+ 55 0
s 15063
+ 218 0
s 15065
= 15066 1
s 55
= 219 193
refl 15068
law 15070
subst 15069 55 1 1275 15071
= 15066 193
add0 55
law 15074
refl 15064
law 15076
subst 15073 15063 55 15075 15077
subst 15067 15068 193 15072 15078
addS 55 0
law 15080
subst 15062 15064 193 15079 15081
mulS 51 1
law 15083
subst 15059 15060 193 15082 15084
intro 15085
gen 15086
mp 15051 15057 15087
mp 57 15047 15088
intro 15089
= 8661 1
+ 14725 1
+ 14731 5
= 15093 1
= 15093 13
refl 15092
law 15096
subst 15095 14725 0 14735 15097
subst 15094 2 1 14705 15098
mulS 1 0
law 15100
subst 15091 15092 1 15099 15101
gen 15102
mp 54 15090 15103
intro 15104
* 0 193
= 15106 0
imp 49 15107
all 15108
* 0 0
= 15110 0
ind 49
mul0 0
law 15113
mp 15111 15112 15114
* 0 6
= 15116 1
+ 48 0
+ 14940 0
= 15119 1
add0 48
law 15121
subst 15120 48 0 1275 15122
mulS 0 1
law 15124
subst 15117 15118 0 15123 15125
intro 15126
gen 15127
mp 15109 15115 15128
mp 50 15105 15129
intro 15130
= 113 25
imp 15132 3790
= 128 8
= 127 5
imp 15134 15135
all 15136
spec 40 17 1275
spec 15137 5 15138
spec 15133 1 15139
= 135 1
= 13996 1
spec 14 5 11253
subst 15142 13 8 15143 1275
subst 15141 42 8 15144 14032
mp 36 15140 15145
intro 15146
gen 15147
gen 15148
gen 15149
mp 47 15131 15150
intro 15151
+ 17 193
= 15153 13934
imp 15154 37
imp 38 15155
all 15156
= 11227 11257
imp 15158 104
ind 38
subst 14685 11257 1 11261 1275
subst 3608 11227 1 15161 13953
intro 15162
mp 15159 15160 15163
= 13991 9
inj 25 8
law 15166
+ 112 6
= 15168 1
subst 15169 13934 9 14922 1275
= 1 15168
addS 17 1
law 15172
refl 15153
law 15174
subst 15171 15153 13991 15173 15175
subst 13994 15153 9 15170 15176
mp 15165 15167 15177
mp 36 1275 15178
intro 15179
intro 15180
gen 15181
mp 15157 15164 15182
gen 15183
gen 15184
mp 41 15152 15185
intro 15186
+ 112 18
= 15188 1
+ 14799 5
= 15190 1
+ 8619 1
+ 17 112
+ 15193 1
= 15194 9349
spec 8568 17 8569
spec 15195 1 15196
= 15190 13
spec 3250 5 3251
refl 19
law 15200
subst 15198 18 8619 15199 15201
subst 15191 15192 31 15197 15202
= 1 15190
+ 14799 1
= 15205 9348
spec 3305 5 3306
spec 15206 1 15207
subst 15204 19 20 15208 15201
subst 15189 19 31 15203 15209
gen 15210
gen 15211
gen 15212
mp 35 15187 15213
intro 15214
+ 17 13
+ 135 17
= 1 15217
spec 3305 1 3306
spec 8567 5 15219
refl 26
law 15221
subst 15218 26 15216 15220 15222
= 15188 113
refl 20
law 15225
subst 15224 8 13 8867 15226
subst 15189 15216 26 15223 15227
subst 15191 20 26 15228 15208
gen 15229
gen 15230
gen 15231
mp 30 15215 15232
intro 15233
+ 18 193
+ 17 13934
= 15235 15236
imp 21 15237
all 15238
+ 8 0
+ 5 11257
= 15240 15241
ind 21
+ 18 0
= 15244 1
= 18 25
= 1 11227
refl 11257
law 15248
subst 15247 11257 1 11261 15249
refl 8
law 15251
subst 15246 1 11257 15250 15252
add0 8
law 15254
subst 15245 8 15241 15253 15255
mp 15242 15243 15256
+ 14799 6
= 15258 1
s 19
s 15190
= 15261 1
s 20
s 15188
= 15264 1
+ 17 9
+ 112 14873
= 15267 113
= 1 13948
subst 15269 13934 9 14922 13964
refl 15266
law 15271
subst 15268 9 13934 15270 15272
= 1 15267
addS 17 8
law 15275
subst 15274 15266 15263 15276 15272
subst 15265 15266 15236 15273 15277
= 15261 193
refl 15260
law 15280
subst 15279 19 20 1275 15281
subst 15262 15263 15236 15278 15282
addS 18 1
law 15284
subst 15259 15260 15236 15283 15285
intro 15286
gen 15287
mp 15239 15257 15288
gen 15289
gen 15290
mp 24 15234 15291
intro 15292
= 13934 11199
imp 14 15294
all 15295
= 11257 2
ind 14
+ 0 5
= 1 15299
refl 2
law 15301
subst 15300 2 1 14705 15302
subst 14683 1 2 15303 11261
mp 15297 15298 15304
= 14873 1
s 13
= 1 11202
spec 11 1 1275
spec 10 5 15309
subst 15308 11199 15307 15310 11273
= 14873 193
refl 9
law 15313
subst 15312 8 13 1275 15314
subst 15306 15307 11199 15311 15315
subst 13949 9 11199 15316 14922
intro 15317
gen 15318
mp 15296 15305 15319
gen 15320
mp 16 15293 15321
intro 15322
+ 6 193
s 13934
= 15324 15325
imp 10 15326
all 15327
+ 193 0
= 15329 11258
ind 10
+ 6 0
= 15332 1
subst 13889 1 11257 15250 13912
add0 193
law 15335
subst 15333 193 11258 15334 15336
mp 15330 15331 15337
+ 168 6
= 15339 1
s 7
s 11205
= 15342 1
s 9
s 14873
= 15345 193
refl 15344
law 15347
subst 15346 9 13934 15270 15348
= 15342 193
refl 15341
law 15351
subst 15350 7 9 1275 15352
subst 15343 15344 15325 15349 15353
addS 6 1
law 15355
subst 15340 15341 15325 15354 15356
intro 15357
gen 15358
mp 15328 15338 15359
gen 15360
mp 12 15323 15361
intro 15362
+ 0 193
= 15364 193
imp 3 15365
all 15366
+ 0 0
= 15368 0
ind 3
add0 0
law 15371
mp 15369 15370 15372
+ 0 6
= 15374 1
s 2
s 15299
= 15377 193
refl 15376
law 15379
subst 15378 2 1 1275 15380
addS 0 1
law 15382
subst 15375 15376 193 15381 15383
intro 15384
gen 15385
mp 15367 15373 15386
mp 4 15363 15387"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 4 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) :=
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
